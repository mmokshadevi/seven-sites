module

public import SevenSites.Sampling
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Checking a complex Fourier system by reduction to 29 elements

A nonzero minor in the finite field suffices. The direction of this
implication matters. A vanishing determinant after reduction alone
would say nothing conclusive about singularity over the complex numbers.
-/

@[expose] public section

namespace SevenSites.Diagonal
open Polynomial Matrix

abbrev V := ℤ × ℤ × ℤ
abbrev F := ZMod 29
local instance prime29 : Fact (Nat.Prime 29) := ⟨by decide⟩
abbrev Row := Fin 22

private theorem root29 : IsPrimitiveRoot (7 : F) 7 := by
  apply (IsPrimitiveRoot.iff (by decide : 0 < 7)).mpr
  constructor
  · decide
  · intro l hl hu
    interval_cases l <;> decide

private theorem transfer (p : ℤ[X]) (h : aeval zeta p = 0) : aeval (7 : F) p = 0 := by
  have hd := minpoly.isIntegrallyClosed_dvd (primitive.isIntegral (by decide)) h
  rw [← cyclotomic_eq_minpoly primitive (by decide)] at hd
  obtain ⟨q,hq⟩ := hd
  have hh : aeval (7 : F) (cyclotomic 7 ℤ) = 0 := by
    rw [aeval_def, ← eval_map, map_cyclotomic]
    exact root29.isRoot_cyclotomic (by decide)
  rw [hq,map_mul,hh,zero_mul]

/-- Row labels for heights 0..6, slopes at 0,1,4 and mixed entries at 1,4. -/
def site (r : ℕ) : ℕ :=
  if r < 7 then r else if r < 10 then 0 else if r < 13 then 1 else
    if r < 16 then 4 else if r < 19 then 1 else 4

def weight (r : ℕ) (v : V) : ℤ :=
  if r < 7 then 1 else
    let j := (r-7) % 3
    if r < 16 then (if j == 0 then v.1 else if j == 1 then v.2.1 else v.2.2)
    else (if j == 0 then v.1*v.2.1 else if j == 1 then v.1*v.2.2 else v.2.1*v.2.2)

def exponent (r : ℕ) (v : V) : ℕ := site r * v.1.toNat

noncomputable def entry (r : ℕ) (v : V) : ℂ :=
  (weight r v : ℂ) * zeta ^ exponent r v

/-- Each row of the candidate left inverse uses 22 base-32 digits. -/
def digit (u r : ℕ) := u / 32^r % 32

def reduced (v : V) (r : ℕ) : ℕ :=
  (weight r v * (7 : ℤ) ^ exponent r v % 29).toNat

def total (u : ℕ) (v : V) : ℕ → ℕ
  | 0 => 0
  | n+1 => total u v n + digit u n * reduced v n

noncomputable def testPoly (u : ℕ) (v : V) (n : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.range n, monomial (exponent r v) ((digit u r : ℤ) * weight r v)

private theorem mod_int (x : ℤ) : (((x%29).toNat : ℕ) : F) = (x : F) := by
  have hh : (x%29) + 29 * (x/29) = x := Int.emod_add_mul_ediv _ _
  have hx : ((x%29).toNat : ℤ) + 29 * (x/29) = x := by omega
  have hu := congrArg (fun t : ℤ => (t : F)) hx
  push_cast at hu
  have h29 : (29 : F) = 0 := by decide
  rw [h29,zero_mul,add_zero] at hu
  exact hu

theorem poly_reduced (u : ℕ) (v : V) (n : ℕ) :
    aeval (7 : F) (testPoly u v n) = ((total u v n % 29 : ℕ) : F) := by
  have hm (a : ℕ) : ((a % 29 : ℕ) : F) = (a : F) := by
    simp
  rw [hm]
  induction n with
  | zero => simp [testPoly,total]
  | succ n ih =>
    unfold testPoly at ih ⊢
    rw [Finset.sum_range_succ,map_add,ih,aeval_monomial,total,Nat.cast_add,Nat.cast_mul,
      reduced,mod_int]
    simp
    ring

theorem poly_complex (u : ℕ) (v : V) :
    aeval zeta (testPoly u v 22) = ∑ r : Row, (digit u r.val : ℂ) * entry r.val v := by
  rw [testPoly,map_sum,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro r _
  rw [aeval_monomial]
  simp [entry,mul_assoc]

/-- No nonzero coefficient vector on these column indices has all 22 rows zero. -/
def Independent (q : ℕ → V) (P : Finset ℕ) : Prop :=
  ∀ c : ℕ → ℂ, (∀ r : Row, ∑ j ∈ P, entry r.val (q j) * c j = 0) →
    ∀ j ∈ P, c j = 0

theorem certify_matrix (q : ℕ → V) (P : Finset ℕ) (u : ↥P → ℕ)
    (h : ∀ i j : ↥P, total (u i) (q j) 22 % 29 = if i.val = j.val then 1 else 0) :
    Independent q P := by
  let M : Matrix (↥P) (↥P) ℤ[X] := Matrix.of (fun i j => testPoly (u i) (q j) 22)
  have he : (aeval (7 : F)).mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change aeval (7 : F) (testPoly (u i) (q j) 22) = _
    rw [poly_reduced, h]
    simp
  have hd : ((aeval zeta).mapMatrix M).det ≠ 0 := by
    rw [← AlgHom.map_det]
    intro hz
    have ha := transfer M.det hz
    rw [AlgHom.map_det,he,det_one] at ha
    exact one_ne_zero ha
  intro c hc
  have hh : ((aeval zeta).mapMatrix M) *ᵥ (fun i => c i.val) = 0 := by
    funext i
    change (∑ j : ↥P, aeval zeta (testPoly (u i) (q j) 22) * c j.val) = 0
    simp_rw [poly_complex,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    rw [← Finset.mul_sum,Finset.univ_eq_attach,
      Finset.sum_attach P (fun j => entry r.val (q j) * c j), hc r, mul_zero]
  have hk : (fun i : ↥P => c i.val) = 0 :=
    Matrix.mulVec_injective_of_det_ne_zero hd (hh.trans (Matrix.mulVec_zero _).symm)
  exact fun j hj => congrFun hk ⟨j,hj⟩

abbrev ProofRows := List (ℕ × ℕ)

def columns (B : ProofRows) : Finset ℕ := (B.map Prod.fst).toFinset

def checks (q : ℕ → V) (B : ProofRows) : Bool :=
  B.all fun x => B.all fun y =>
    total x.2 (q y.1) 22 % 29 == (if x.1 == y.1 then 1 else 0)

/-- Boolean checker soundness. A generator may propose any data. -/
theorem checked (q : ℕ → V) (B : ProofRows) (h : checks q B = true) :
    Independent q (columns B) := by
  have hj (i : ↥(columns B)) : ∃ t, (i.val,t) ∈ B := by
    obtain ⟨⟨j,t⟩,ht,hj⟩ := List.mem_map.mp (List.mem_toFinset.mp i.property)
    exact ⟨t,by simpa using hj ▸ ht⟩
  let u (i : ↥(columns B)) := Classical.choose (hj i)
  have hu (i : ↥(columns B)) : (i.val,u i) ∈ B := Classical.choose_spec (hj i)
  apply certify_matrix q (columns B) u
  intro i j
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h _ (hu i)) _ (hu j)
  simpa using hh

end SevenSites.Diagonal
