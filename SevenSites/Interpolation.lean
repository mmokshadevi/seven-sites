module

public import SevenSites.Geometry
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.LinearCombination

/-!
# Recover one first moment from value and derivative conditions

The four gradient labels may be chosen arbitrarily provided they include
label zero. The interpolation step is stated for arbitrary label counts.
-/

@[expose] public section

namespace SevenSites

open Polynomial Finset
noncomputable section

def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

theorem primitive : IsPrimitiveRoot zeta 7 := by
  simpa [zeta] using Complex.isPrimitiveRoot_exp 7 (by decide)

theorem zeta_ne : zeta ≠ 0 := primitive.ne_zero (by decide)

/-- Unnormalized finite Fourier row for one of the seven labels. -/
def readRow (b : K → ℂ) (r : K) : ℂ :=
  ∑ k : K, b k * zeta ^ (r.val * k.val)

theorem row_zero (b : K → ℂ) : readRow b 0 = ∑ k : K, b k := by
  simp [readRow]

private theorem mod_power {z : ℂ} (h : z ^ 7 = 1) (n : ℕ) :
    z ^ (n % 7) = z ^ n := by
  calc z ^ (n % 7) = z ^ (n % 7 + 7 * (n / 7)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
       _ = z ^ n := by rw [Nat.mod_add_div]

private theorem slot_power (a : Axis) {g inv : ℕ} (hi : (inv * g) % 7 = 1)
    (r k : K) :
    ((zeta ^ inv) ^ r.val) ^ slot a g k =
      ((zeta ^ inv) ^ r.val) ^ a.offset * zeta ^ (r.val * k.val) := by
  have hc : ((zeta ^ inv) ^ r.val)^7 = 1 := by
    rw [pow_right_comm, pow_right_comm zeta inv 7, primitive.pow_eq_one, one_pow, one_pow]
  have h : (zeta ^ inv) ^ g = zeta := by
    rw [← pow_mul, ← mod_power primitive.pow_eq_one (inv*g), hi, pow_one]
  rw [slot, mod_power hc, pow_add, pow_mul _ g, pow_right_comm _ r.val g, h, pow_mul]

private theorem nodes_injective {g inv : ℕ} (hi : (inv * g) % 7 = 1) :
    Function.Injective (fun r : K => (zeta ^ inv) ^ r.val) := by
  have h : (zeta ^ inv) ^ g = zeta := by
    rw [← pow_mul, ← mod_power primitive.pow_eq_one (inv*g), hi, pow_one]
  intro i j hij
  have h1 := congrArg (fun x : ℂ => x ^ g) hij
  change ((zeta ^ inv) ^ i.val)^g = ((zeta ^ inv) ^ j.val)^g at h1
  rw [pow_right_comm _ i.val g, pow_right_comm _ j.val g, h] at h1
  exact Fin.ext (primitive.pow_inj i.isLt j.isLt h1)

theorem slot_injective (a : Axis) {g inv : ℕ} (hi : (inv * g) % 7 = 1) :
    Function.Injective (slot a g) := by
  intro i j hij
  have h := slot_power a hi 1 i
  rw [hij, slot_power a hi 1 j] at h
  have hn : ((zeta ^ inv) ^ (1 : K).val) ^ a.offset ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ zeta_ne))
  have hh : zeta ^ j.val = zeta ^ i.val := by simpa using mul_left_cancel₀ hn h
  exact Fin.ext (primitive.pow_inj i.isLt j.isLt hh.symm)

/-- Divide by the root at one. The derivative condition makes it a root again. -/
theorem repeated_root (p : ℂ[X]) (A : Finset K) (h0 : 0 ∈ A)
    (w : K → ℂ) (hwi : Function.Injective w) (hw : w 0 = 1)
    (hval : ∀ r ∈ A, p.eval (w r) = 0)
    (hder : p.derivative.eval 1 = 0) (hd : p.natDegree ≤ A.card) :
    p = 0 := by
  classical
  have h1 : p.IsRoot 1 := by
    change p.eval 1 = 0
    rw [← hw]
    exact hval 0 h0
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h1
  by_cases hq0 : q = 0
  · rw [hq, hq0, mul_zero]
  have hdeg : q.natDegree < A.card := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C] at hd
    omega
  have hq1 : q.eval 1 = 0 := by
    rw [hq, derivative_mul, derivative_X_sub_C] at hder
    simpa using hder
  have hev : ∀ r : (↥A), q.eval (w r.val) = 0 := by
    intro r
    by_cases hr : w r.val = 1
    · rw [hr, hq1]
    have h := hval r.val r.property
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hr)
  have he : q = 0 := q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun r : (↥A) => w r.val) (fun _ _ h => Subtype.ext (hwi h)) hev (by simpa)
  contradiction

private def poly (b : K → ℂ) (s : K → ℕ) (t : ℕ) : ℂ[X] :=
  ∑ k : K, C (b k) * X ^ (s k - t)

private theorem extract {b : K → ℂ} {s : K → ℕ} {t : ℕ}
    (hs : Function.Injective s) (ht : ∀ k, b k ≠ 0 → t ≤ s k)
    (hp : poly b s t = 0) : ∀ k, b k = 0 := by
  classical
  intro k
  by_contra hb
  have e : (poly b s t).coeff (s k - t) = 0 := by rw [hp, coeff_zero]
  rw [poly, finsetSum_coeff, sum_eq_single_of_mem k (mem_univ _)] at e
  · apply hb
    simpa [coeff_C_mul_X_pow] using e
  · intro j _ hj
    rw [coeff_C_mul_X_pow]
    by_cases hz : b j = 0
    · simp [hz]
    have hne : s k - t ≠ s j - t := by
      intro he
      have hk := ht k hb
      have hh := ht j hz
      exact hj (hs (by omega))
    rw [ite_eq_right hne]

/-- Heights at all seven labels recover the seven masses. -/
theorem solve_all (b : K → ℂ) (hs : ∀ r, readRow b r = 0) : ∀ k, b k = 0 := by
  apply extract (s := fun k : K => k.val) (t := 0)
    (fun _ _ h => Fin.ext h) (fun _ _ => Nat.zero_le _)
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun r : K => zeta ^ r.val) (fun i j h => Fin.ext (primitive.pow_inj i.isLt j.isLt h))
  · intro r
    rw [poly, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.sub_zero, ← pow_mul]
    exact hs r
  · have hd : (poly b (fun k : K => k.val) 0).natDegree ≤ 6 := by
      unfold poly
      apply natDegree_sum_le_of_forall_le
      intro k _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by exact Nat.le_of_lt_succ k.isLt)
    rw [Fintype.card_fin]
    omega

private theorem eval_poly (a : Axis) {g inv : ℕ} (hi : (inv * g) % 7 = 1)
    (b : K → ℂ) (t : ℕ) (ht : ∀ k, b k ≠ 0 → t ≤ slot a g k) (r : K)
    (hs : readRow b r = 0) :
    (poly b (slot a g) t).eval ((zeta ^ inv) ^ r.val) = 0 := by
  let z := (zeta ^ inv) ^ r.val
  have hn : z ^ t ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ zeta_ne))
  apply (mul_eq_zero.mp (show z ^ t * (poly b (slot a g) t).eval z = 0 from ?_)).resolve_left hn
  calc z ^ t * (poly b (slot a g) t).eval z = z ^ a.offset * readRow b r := by
        rw [poly, eval_finsetSum, readRow, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [eval_mul, eval_C, eval_pow, eval_X]
        by_cases hb : b k = 0
        · simp [hb]
        have e : z^t * z^(slot a g k - t) = z^a.offset * zeta^(r.val*k.val) := by
          rw [← pow_add, Nat.add_sub_of_le (ht k hb)]
          exact slot_power a hi r k
        linear_combination b k * e
       _ = 0 := by rw [hs, mul_zero]

/-- Diagonal data have the affine weights `2 x - 7` once the mass vanishes. -/
def diag (a : Axis) (g : ℕ) (b : K → ℂ) : ℂ :=
  ∑ k : K, (2 * (pos a g k : ℂ) - 7) * b k

private theorem deriv_poly (a : Axis) (g : ℕ) (b : K → ℂ) (t : ℕ)
    (ht : ∀ k, b k ≠ 0 → t ≤ slot a g k) (hs : readRow b 0 = 0)
    (hd : diag a g b = 0) : (poly b (slot a g) t).derivative.eval 1 = 0 := by
  have h : diag a g b = 2 * (poly b (slot a g) t).derivative.eval 1 +
      (2*((a.frac : ℂ)+t)-7) * readRow b 0 := by
    rw [diag, poly, derivative_sum, eval_finsetSum, row_zero, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    by_cases hb : b k = 0
    · simp [hb]
    rw [Nat.cast_sub (ht k hb), pos, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  rw [hd, hs, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

/-- A zero Fourier row at every chosen label plus the diagonal at zero
kills any sequence whose active slots span at most the number of labels. -/
theorem solve_first (a : Axis) {g inv : ℕ} (hi : (inv * g) % 7 = 1)
    (A : Finset K) (h0 : 0 ∈ A) (b : K → ℂ)
    (span : ∀ k l, b k ≠ 0 → b l ≠ 0 → slot a g l ≤ slot a g k + A.card)
    (hs : ∀ r ∈ A, readRow b r = 0) (hd : diag a g b = 0) :
    ∀ k, b k = 0 := by
  classical
  by_cases hz : ∀ k, b k = 0
  · exact hz
  obtain ⟨i,hi'⟩ := Classical.not_forall.mp hz
  let T := Finset.univ.filter (fun k => b k ≠ 0)
  have hT : T.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image T (slot a g) hT
  let t := slot a g j
  have ht : ∀ k, b k ≠ 0 → t ≤ slot a g k :=
    fun k hk => hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩)
  apply extract (slot_injective a hi) ht
  apply repeated_root _ A h0 _ (nodes_injective hi) (by simp)
  · exact fun r hr => eval_poly a hi b t ht r (hs r hr)
  · exact deriv_poly a g b t ht (hs 0 h0) hd
  · unfold poly
    apply natDegree_sum_le_of_forall_le
    intro k _
    by_cases hb : b k = 0
    · simp [hb]
    have hu := span j k (mem_filter.mp hj).2 hb
    exact (natDegree_C_mul_X_pow_le _ _).trans (by unfold t; omega)

end
end SevenSites
