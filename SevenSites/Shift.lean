module

public import SevenSites.Groups
public import Mathlib.Tactic.FinCases

/-!
# Changing the reference frequency

All rows at a site have a common phase factor. Subtracting the frequency
origin changes a first derivative by a multiple of the height. It changes
a mixed derivative by a linear combination of the two first derivatives
and the height. Each required lower-order row is available at the same site.
-/

@[expose] public section

namespace SevenSites.Diagonal

theorem Possible.nonneg {v : V} (h : Possible v) : 0 ≤ v.1 := by
  have ha := h.2.2
  have hb : v.2.1 ≤ 12 := by
    by_contra! hu
    have hu' : 13 ≤ v.2.1 := by omega
    nlinarith [sq_nonneg v.1,sq_nonneg v.2.2]
  have hc : v.2.2 ≤ 12 := by
    by_contra! hu
    have hu' : 13 ≤ v.2.2 := by omega
    nlinarith [sq_nonneg v.1,sq_nonneg v.2.1]
  have hd := h.1
  omega

private theorem phase_move (a : Freq) (v : V) (hv : Possible v) (r : K) :
    phase (move a v) (r.val,0,0) =
      phase a (r.val,0,0) * zeta ^ (r.val * v.1.toNat) := by
  unfold phase dot3 atGrid move
  rw [← cis_zeta, ← cis_add]
  congr 1
  have hu : (v.1.toNat:ℝ) = v.1 := by exact_mod_cast Int.toNat_of_nonneg hv.nonneg
  push_cast
  rw [hu]
  ring

noncomputable section

/-- A row of moments after recentering at a. -/
def obs (T : Finset ℕ) (q : ℕ → V) (b : ℕ → ℂ) (r : K) (u : V → ℂ) : ℂ :=
  ∑ j ∈ T, u (q j) * zeta ^ (r.val * (q j).1.toNat) * b j

def originOp (a : Freq) (op : Sensor) (v : V) := applyAt op (stretch (move a v))

theorem group_row {s : Finset Freq} {b : Freq → ℂ} {f a : Freq} {q : ℕ → V}
    {T : Finset ℕ} (ht : ∀ i ∈ T, Possible (q i))
    (hi : Set.InjOn (position q a) ↑T) (he : T.image (position q a) = cohort s f)
    (op : Sensor) (r : K) (hr : ∀ n : Site, Label n r → readings s b op n = 0) :
    obs T q (b ∘ position q a) r (originOp a op) = 0 := by
  have h := isolate s f r (fun g => applyAt op (stretch g) * b g) hr
    (r.val,0,0) ⟨0,by simp⟩
  rw [← he, Finset.sum_image hi] at h
  have h0 : phase a (r.val,0,0) ≠ 0 := cis_ne _
  apply (mul_eq_zero.mp (show phase a (r.val,0,0) *
    obs T q (b ∘ position q a) r (originOp a op) = 0 from ?_)).resolve_left h0
  rw [obs, Finset.mul_sum]
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro i hi'
  simp only [originOp,Function.comp_apply,position]
  rw [phase_move a _ (ht i hi') r]
  ring

def oneV (_ : V) : ℂ := 1
def xx (v : V) : ℂ := v.1
def yy (v : V) : ℂ := v.2.1
def zz (v : V) : ℂ := v.2.2

private theorem affine {T : Finset ℕ} {q : ℕ → V} {b : ℕ → ℂ} {r : K}
    {U L : V → ℂ} {a : ℂ} (h0 : obs T q b r oneV = 0)
    (h : obs T q b r U = 0) (e : ∀ v, U v = L v + a) : obs T q b r L = 0 := by
  have hu : obs T q b r U = obs T q b r L + a * obs T q b r oneV := by
    unfold obs
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [e]
    unfold oneV
    ring
  simpa only [h0,mul_zero,add_zero,h] using hu.symm

private theorem bilinear {T : Finset ℕ} {q : ℕ → V} {b : ℕ → ℂ} {r : K}
    {U L M : V → ℂ} {a c : ℂ} (h0 : obs T q b r oneV = 0)
    (hl : obs T q b r L = 0) (hm : obs T q b r M = 0) (h : obs T q b r U = 0)
    (e : ∀ v, U v = (L v + a)*(M v + c)) :
    obs T q b r (fun v => L v * M v) = 0 := by
  have hu : obs T q b r U = obs T q b r (fun v => L v * M v) +
      c * obs T q b r L + a * obs T q b r M + a*c * obs T q b r oneV := by
    unfold obs
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [e]
    unfold oneV
    ring
  simpa only [h,hl,hm,h0,mul_zero,add_zero] using hu.symm

def G : Finset K := {0,1,4}
def H : Finset K := {1,4}

structure LocalData (L : Sensor → K → ℂ) : Prop where
  height : ∀ r, L val0 r = 0
  x : ∀ r ∈ G, L dx r = 0
  y : ∀ r ∈ G, L dy r = 0
  z : ∀ r ∈ G, L dz r = 0
  xy : ∀ r ∈ H, L dxy r = 0
  xz : ∀ r ∈ H, L dzx r = 0
  yz : ∀ r ∈ H, L dyz r = 0

theorem shifted {T : Finset ℕ} {q : ℕ → V} {b : ℕ → ℂ} {a : Freq}
    (h : LocalData (fun op r => obs T q b r (originOp a op))) :
    ∀ r : Row, ∑ i ∈ T, entry r.val (q i) * b i = 0 := by
  have h0 (r : K) : obs T q b r oneV = 0 := h.height r
  have hx (r : K) (hr : r ∈ G) : obs T q b r xx = 0 := by
    apply affine (a := 7 * (a.1 : ℂ)) (h0 r) (h.x r hr)
    intro v
    simp [originOp,applyAt,stretch,move,dx,xx]
    ring
  have hy (r : K) (hr : r ∈ G) : obs T q b r yy = 0 := by
    apply affine (a := 7 * (a.2.1 : ℂ)) (h0 r) (h.y r hr)
    intro v
    simp [originOp,applyAt,stretch,move,dy,yy]
    ring
  have hz (r : K) (hr : r ∈ G) : obs T q b r zz = 0 := by
    apply affine (a := 7 * (a.2.2 : ℂ)) (h0 r) (h.z r hr)
    intro v
    simp [originOp,applyAt,stretch,move,dz,zz]
    ring
  have sub : H ⊆ G := by decide
  have hxy (r : K) (hr : r ∈ H) : obs T q b r (fun v => xx v * yy v) = 0 := by
    apply bilinear (a := 7 * (a.1 : ℂ)) (c := 7 * (a.2.1 : ℂ))
      (h0 r) (hx r (sub hr)) (hy r (sub hr)) (h.xy r hr)
    intro v
    simp [originOp,applyAt,stretch,move,dxy,xx,yy]
    ring
  have hxz (r : K) (hr : r ∈ H) : obs T q b r (fun v => xx v * zz v) = 0 := by
    apply bilinear (a := 7 * (a.1 : ℂ)) (c := 7 * (a.2.2 : ℂ))
      (h0 r) (hx r (sub hr)) (hz r (sub hr)) (h.xz r hr)
    intro v
    simp [originOp,applyAt,stretch,move,dzx,xx,zz]
    ring
  have hyz (r : K) (hr : r ∈ H) : obs T q b r (fun v => yy v * zz v) = 0 := by
    apply bilinear (a := 7 * (a.2.1 : ℂ)) (c := 7 * (a.2.2 : ℂ))
      (h0 r) (hy r (sub hr)) (hz r (sub hr)) (h.yz r hr)
    intro v
    simp [originOp,applyAt,stretch,move,dyz,yy,zz]
    ring
  intro r
  fin_cases r
  · simpa [entry,weight,exponent,site,obs,oneV] using h0 0
  · simpa [entry,weight,exponent,site,obs,oneV] using h0 1
  · simpa [entry,weight,exponent,site,obs,oneV] using h0 2
  · simpa [entry,weight,exponent,site,obs,oneV] using h0 3
  · simpa [entry,weight,exponent,site,obs,oneV] using h0 4
  · simpa [entry,weight,exponent,site,obs,oneV] using h0 5
  · simpa [entry,weight,exponent,site,obs,oneV] using h0 6
  · simpa [entry,weight,exponent,site,obs,xx] using hx 0 (by decide)
  · simpa [entry,weight,exponent,site,obs,yy] using hy 0 (by decide)
  · simpa [entry,weight,exponent,site,obs,zz] using hz 0 (by decide)
  · simpa [entry,weight,exponent,site,obs,xx] using hx 1 (by decide)
  · simpa [entry,weight,exponent,site,obs,yy] using hy 1 (by decide)
  · simpa [entry,weight,exponent,site,obs,zz] using hz 1 (by decide)
  · simpa [entry,weight,exponent,site,obs,xx] using hx 4 (by decide)
  · simpa [entry,weight,exponent,site,obs,yy] using hy 4 (by decide)
  · simpa [entry,weight,exponent,site,obs,zz] using hz 4 (by decide)
  · simpa [entry,weight,exponent,site,obs,xx,yy] using hxy 1 (by decide)
  · simpa [entry,weight,exponent,site,obs,xx,zz] using hxz 1 (by decide)
  · simpa [entry,weight,exponent,site,obs,yy,zz] using hyz 1 (by decide)
  · simpa [entry,weight,exponent,site,obs,xx,yy] using hxy 4 (by decide)
  · simpa [entry,weight,exponent,site,obs,xx,zz] using hxz 4 (by decide)
  · simpa [entry,weight,exponent,site,obs,yy,zz] using hyz 4 (by decide)

end
end SevenSites.Diagonal
