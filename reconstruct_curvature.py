#!/usr/bin/env python3
"""Independent synthetic test using real fields, masked samples and FFTs.

Usage: python reconstruct_curvature.py 7 14 21 28 42
Requires NumPy. No certificates, generated Lean code or external data are read.
"""
import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[v] = '1'
import sys
import numpy as np


def schedules(n):
    # Sensor 0 is value, 1..3 first partials, 4..6 diagonal second
    # partials, 7..9 mixed partials in the order xy, xz, yz.
    def base(labels):
        return [(r,0) for r in range(7)] + [(r,j) for j in (1,2,3) for r in labels]
    g = np.array([1,2,3])
    yield 'full',g,base((0,1,2,4)) + [(0,j) for j in range(4,10)]
    if n==7:
        yield 'small',g,base((0,1,2)) + [(0,j) for j in range(4,10)]
    g = np.array([1,1,1])
    yield 'simple',g,base((0,1,4)) + [(r,j) for j in range(7,10) for r in (1,4)]
    yield 'best',g,base((0,1,4)) + [(r,j) for j in range(7,10)
                                   for r in ((0,4) if j==9 else (1,4))]
    yield 'sensitive',g,base((0,1,2)) + [(r,j) for j in range(7,10)
                                        for r in ((0,1) if j==9 else (1,2))]


def synthesize(n,seed):
    rng = np.random.default_rng(seed)
    axis = np.arange(1-n,n,dtype=np.int64)
    k = np.stack(np.meshgrid(axis,axis,axis,indexing='ij'),axis=-1).reshape(-1,3)
    k = k[4*(k*k).sum(1)<3*n*n]
    assert np.array_equal(k,-k[::-1])
    s = k/n
    amp = rng.standard_normal(len(k))+1j*rng.standard_normal(len(k))
    amp += amp[::-1].conj()
    amp /= np.linalg.norm(amp)
    # Synthesize every derivative before selecting any of the sites.
    samples = np.zeros((10,n,n,n),dtype=np.float64)
    deriv = [(),(0,),(1,),(2,),(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
    for j,d in enumerate(deriv):
        co = np.zeros((n,n,n),dtype=complex)
        values = amp.copy()
        for i in d:
            values *= 2j*np.pi*s[:,i]
        np.add.at(co,tuple(k.T%n),values)
        field = np.fft.ifftn(co)*n**3
        assert np.max(abs(field.imag))<2.e-10
        samples[j] = field.real
    return k,amp,samples,rng.uniform(-1,n,size=(8,3))


def observe(samples,n,g,rows):
    label = np.einsum('i...,i->...',np.indices((n,n,n)),g)%7
    mask = np.zeros(samples.shape,dtype=bool)
    for r,j in rows:
        mask[j,label==r] = True
    y = np.where(mask,samples,np.nan)
    assert np.isfinite(y).sum()==len(rows)*n**3//7
    # Retain exactly one slice of reciprocal representatives.
    data = np.zeros((len(rows),n//7,n,n),complex)
    for i,(r,j) in enumerate(rows):
        order = 0 if j==0 else 1 if j<=3 else 2
        v = np.where(label==r,y[j],0.)/(2j*np.pi)**order
        data[i] = np.fft.fftn(v)[:n//7]*7/n**3
    assert np.isfinite(data).all()
    return data


def recover(k,n,g,rows,data):
    # No access to the original coefficients or to discarded sample streams.
    phase = (k[:,0]%n)//(n//7)
    base = (k-phase[:,None]*g[None,:]*(n//7))%n
    assert (base[:,0]<n//7).all()
    key = (base[:,0]*n+base[:,1])*n+base[:,2]
    p = key.argsort()
    batches = np.split(p,np.flatnonzero(np.diff(key[p]))+1)
    assert len(batches)==n**3//7
    out = np.zeros(len(k),dtype=complex)
    worst = largest = 0
    condition = gain = 0.
    for ids in batches:
        # Assemble columns independently of the measurement implementation.
        z = np.exp(2j*np.pi*phase[ids]/7)
        x,y,w = (k[ids]/n).T
        powers = [np.ones(len(ids)),x,y,w,x*x,y*y,w*w,x*y,x*w,y*w]
        A = np.vstack([z**r*powers[j] for r,j in rows])
        target = data[(slice(None),*base[ids[0]])]
        coeff,_,rank,sv = np.linalg.lstsq(A,target,rcond=None)
        assert rank==len(ids)
        out[ids] = coeff
        if len(ids)>worst:
            largest,worst = 0,len(ids)
        if len(ids)==worst:
            largest += 1
        condition = max(condition,sv[0]/sv[-1])
        gain = max(gain,np.sqrt(7)/sv[-1])
        if len(rows)==len(ids):
            assert np.linalg.matrix_rank(A[:-1])==len(ids)-1
    return out,worst,largest,gain,condition


def check(n,seed=20261222):
    if n%7 or n<7:
        raise ValueError('Use positive multiples of seven')
    k,amp,samples,points = synthesize(n,seed)
    for name,g,rows in schedules(n):
        data = observe(samples,n,g,rows)
        out,worst,largest,gain,condition = recover(k,n,g,rows,data)
        assert worst<=len(rows)
        if name=='full':
            assert worst==(22 if n==7 else 25) and gain<25
        elif name=='simple':
            assert gain<35.481
        elif name=='best':
            assert gain<35.476
        error = np.linalg.norm(out-amp)/np.linalg.norm(amp)
        off = max(abs(np.exp(2j*np.pi*((k/n)@q))@(out-amp)) for q in points)
        assert error<1e-10 and off<1e-10
        print(f'{name},{n},{len(k)},{len(rows)*n**3//7},{n**3//7},{worst},{largest},'
              f'{error:.7g},{off:.7g},{gain:.7g},{condition:.7g}',flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    print('design,N,modes,readings,systems,max_columns,largest_blocks,relative_error,'
          'offgrid_error,max_gain,max_block_condition')
    for n in list(map(int,sys.argv[1:])) or [7,14,21,28,42]:
        check(n)
