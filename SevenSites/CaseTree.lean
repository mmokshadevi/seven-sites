module

public import SevenSites.Exclusion
public import Mathlib.Data.List.GetD

/-!
# Verifying a complete case split

A branch either tests membership of one frequency, excludes a point
with a weighted-distance certificate, or ends at a verified matrix.
The search procedure that generated the tree need not be trusted.
-/

@[expose] public section

namespace SevenSites.Diagonal

inductive Tree where
  | leaf (index : ℕ)
  | ask (i : ℕ) (absent present : Tree)
  | cut (proof : Ban) (rest : Tree)

/-- Upper mask P bounds all possible vertices. Lower mask M identifies
vertices whose presence has been established on the current branch. -/
def checkTree (q : ℕ → V) (masks : List ℕ) : Tree → ℕ → ℕ → Bool
  | .leaf t, P, _ => decide (t < masks.length) && (P &&& masks.getD t 0 == P)
  | .ask i l r, P, M =>
      checkTree q masks l (P ^^^ 2^i) M && checkTree q masks r P (M ||| 2^i)
  | .cut e t, P, M => e.valid q M && checkTree q masks t (P ^^^ 2^e.drop) M

private theorem omit_bit {S : Finset ℕ} {P i : ℕ} (h : Covered S P) (hi : i ∉ S) :
    Covered S (P ^^^ 2^i) := by
  intro j hj
  have hn : i ≠ j := by rintro rfl; contradiction
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h j hj]
  simp [hn]

private theorem add_bit {S : Finset ℕ} {M i : ℕ} (h : Required S M) (hi : i ∈ S) :
    Required S (M ||| 2^i) := by
  intro j hj
  rw [Nat.testBit_or,Nat.testBit_two_pow] at hj
  rcases Bool.or_eq_true_iff.mp hj with b|b
  · exact h j b
  · exact of_decide_eq_true b ▸ hi

theorem tree_sound {q : ℕ → V} {masks : List ℕ} (verified : Verified q masks)
    (t : Tree) {P M : ℕ} (h : checkTree q masks t P M = true)
    (S : Finset ℕ) (x : Point) (hf : Fits q S x) (hp : Covered S P) (hm : Required S M) :
    Independent q S := by
  induction t generalizing P M with
  | leaf u =>
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨hl,he⟩ := h
    rw [List.getD_eq_getElem _ _ hl] at he
    apply verified _ (List.getElem_mem hl) S
    intro j hj
    have hh := congrArg (fun a : ℕ => a.testBit j) he
    simpa only [Nat.testBit_and,hp j hj,Bool.true_and] using hh
  | ask i l r il ir =>
    rw [checkTree,Bool.and_eq_true] at h
    by_cases hi : i ∈ S
    · exact ir h.2 hp (add_bit hm hi)
    · exact il h.1 (omit_bit hp hi) hm
  | cut e t ih =>
    rw [checkTree,Bool.and_eq_true] at h
    exact ih h.2 (omit_bit hp (Ban.absent h.1 hm hf)) hm

theorem all_cases {q : ℕ → V} {masks : List ℕ} (verified : Verified q masks)
    (t : Tree) (n : ℕ) (h : checkTree q masks t (2^n-1) 1 = true)
    (S : Finset ℕ) (x : Point) (hf : Fits q S x) (hz : 0 ∈ S)
    (hbound : ∀ i ∈ S, i < n) :
    Independent q S := by
  apply tree_sound verified t h S x hf
  · intro j hj
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (hbound j hj)
  · intro j hj
    change (2^0 : ℕ).testBit j = true at hj
    rw [Nat.testBit_two_pow] at hj
    exact of_decide_eq_true hj ▸ hz

end SevenSites.Diagonal
