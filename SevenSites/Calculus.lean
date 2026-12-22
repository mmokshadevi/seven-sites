module

public import SevenSites.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Ordinary plane waves and their real directional derivatives

This file returns to cycles per grid step. The partial derivative is
Lean's derivative of a one-variable restriction along a coordinate line.
-/

@[expose] public section

namespace SevenSites
noncomputable section

abbrev Point := ℝ × ℝ × ℝ
def ex : Point := (1,0,0)
def ey : Point := (0,1,0)
def ez : Point := (0,0,1)

def dot3 (f : Freq) (x : Point) : ℝ := f.1*x.1 + f.2.1*x.2.1 + f.2.2*x.2.2

def along (x v : Point) (t : ℝ) : Point :=
  (x.1 + t*v.1, x.2.1 + t*v.2.1, x.2.2 + t*v.2.2)

def atGrid (n : Site) : Point := (n.1, n.2.1, n.2.2)

def D (v : Point) (F : Point → ℂ) (x : Point) : ℂ :=
  deriv (fun t : ℝ => F (along x v t)) 0

def field (s : Finset Freq) (b : Freq → ℂ) (x : Point) : ℂ :=
  ∑ f ∈ s, b f * cis (dot3 f x)

def factor : ℂ := 2 * Real.pi * Complex.I

theorem factor_ne : factor ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem wave_derivative (f : Freq) (x v : Point) :
    HasDerivAt (fun t : ℝ => cis (dot3 f (along x v t)))
      (factor * dot3 f v * cis (dot3 f x)) 0 := by
  have he : (fun t : ℝ => dot3 f (along x v t)) =
      (fun t => dot3 f x + t * dot3 f v) := by
    funext t
    unfold dot3 along
    ring
  have hh : HasDerivAt (fun t : ℝ => dot3 f (along x v t)) (dot3 f v) 0 := by
    rw [he]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (dot3 f v)).const_add (dot3 f x))
  have hd := (hh.ofReal_comp.mul_const factor).cexp
  have hx : along x v 0 = x := by simp [along]
  rw [hx] at hd
  simpa only [cis, factor, mul_assoc, mul_comm, mul_left_comm] using hd

theorem field_derivative (s : Finset Freq) (b : Freq → ℂ) (v : Point) :
    D v (field s b) = field s (fun f => factor * dot3 f v * b f) := by
  funext x
  have hw (f : Freq) (_ : f ∈ s) :
      HasDerivAt (fun t : ℝ => b f * cis (dot3 f (along x v t)))
        (factor * dot3 f v * b f * cis (dot3 f x)) 0 := by
    convert (wave_derivative f x v).const_mul (b f) using 1
    ring
  exact (HasDerivAt.fun_sum hw).deriv

def stretch (f : Freq) : Freq := (7*f.1, 7*f.2.1, 7*f.2.2)
def shrink (f : Freq) : Freq := (f.1/7, f.2.1/7, f.2.2/7)

theorem shrink_stretch (f : Freq) : shrink (stretch f) = f := by
  simp [shrink,stretch]

theorem stretch_inj : Function.Injective stretch :=
  Function.LeftInverse.injective (f := stretch) (g := shrink) shrink_stretch

def Ball (f : Freq) : Prop := f.1^2 + f.2.1^2 + f.2.2^2 < 3/4

theorem stretch_ball {f : Freq} (h : Ball f) : InBall (stretch f) := by
  unfold Ball at h
  simp only [InBall,stretch]
  linarith

def readings (s : Finset Freq) (b : Freq → ℂ) (op : Sensor) (n : Site) : ℂ :=
  ∑ f ∈ s, applyAt op (stretch f) * b f * cis (dot3 f (atGrid n))

theorem rescale (s : Finset Freq) (b : Freq → ℂ) :
    readSpectrum (s.image stretch) (fun f => b (shrink f)) = readings s b := by
  funext op n
  unfold readSpectrum readings
  rw [Finset.sum_image stretch_inj.injOn]
  apply Finset.sum_congr rfl
  intro f _
  simp only [shrink_stretch]
  have hw : wave (stretch f) n = cis (dot3 f (atGrid n)) := by
    unfold wave stretch dot3 atGrid
    congr 1
    ring
  rw [hw]

theorem value_read (s : Finset Freq) (b : Freq → ℂ) (n : Site) :
    field s b (atGrid n) = readings s b val0 n := by
  simp [field, readings, applyAt, val0]

theorem slope_read (s : Finset Freq) (b : Freq → ℂ) (n : Site) (v : Point)
    (op : Sensor) (link : ∀ f, applyAt op (stretch f) = 7 * (dot3 f v : ℂ)) :
    D v (field s b) (atGrid n) = (factor/7) * readings s b op n := by
  rw [field_derivative, readings, field, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [link f]
  ring

theorem curve_read (s : Finset Freq) (b : Freq → ℂ) (n : Site) (u v : Point)
    (op : Sensor) (link : ∀ f, applyAt op (stretch f) = 49 * (dot3 f u : ℂ) * dot3 f v) :
    D u (D v (field s b)) (atGrid n) = (factor/7)^2 * readings s b op n := by
  rw [field_derivative, field_derivative, readings, field, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [link f]
  ring

end
end SevenSites
