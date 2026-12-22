module

public import SevenSites.Modular
public import Mathlib.Data.Nat.Bitwise

/-!
# Reusing a rank certificate for any subset of its columns

Masks use bit i for vertex i. This file connects the finite tables to
ordinary mathematical independence of a family of complex columns.
-/

@[expose] public section

namespace SevenSites.Diagonal

def Covered (S : Finset ℕ) (M : ℕ) : Prop := ∀ j ∈ S, M.testBit j = true

def Verified (q : ℕ → V) (masks : List ℕ) : Prop :=
  ∀ M ∈ masks, ∀ S : Finset ℕ, Covered S M → Independent q S

theorem Independent.subset {q : ℕ → V} {P S : Finset ℕ} (h : Independent q P)
    (hs : S ⊆ P) : Independent q S := by
  intro c hc
  let d : ℕ → ℂ := fun i => if i ∈ S then c i else 0
  have hd (r : Row) : ∑ j ∈ P, entry r.val (q j) * d j = 0 := by
    rw [← Finset.sum_subset hs (fun j _ hj => by simp [d,hj])]
    have he : ∑ j ∈ S, entry r.val (q j) * d j =
        ∑ j ∈ S, entry r.val (q j) * c j :=
      Finset.sum_congr rfl (fun j hj => by simp [d,hj])
    exact he.trans (hc r)
  intro j hj
  simpa [d,hj] using h d hd j (hs hj)

def mask : ProofRows → ℕ
  | [] => 0
  | x :: xs => 2^x.1 ||| mask xs

theorem of_bit (B : ProofRows) (j : ℕ) (h : (mask B).testBit j = true) :
    j ∈ columns B := by
  induction B with
  | nil => simp [mask] at h
  | cons a t ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow] at h
    simp only [columns,List.map_cons,List.toFinset_cons,Finset.mem_insert]
    rcases Bool.or_eq_true_iff.mp h with e|e
    · exact Or.inl (of_decide_eq_true e).symm
    · exact Or.inr (ih e)

theorem Verified.append {q : ℕ → V} {a b : List ℕ} (ha : Verified q a)
    (hb : Verified q b) : Verified q (a ++ b) := by
  intro m hm
  rcases List.mem_append.mp hm with h|h
  · exact ha m h
  · exact hb m h

def batch (q : ℕ → V) : List ℕ → List ProofRows → Bool
  | [], [] => true
  | m::ms, r::rs => (mask r == m) && checks q r && batch q ms rs
  | _, _ => false

theorem batch_ok {q : ℕ → V} {masks : List ℕ} {proofs : List ProofRows}
    (h : batch q masks proofs = true) : Verified q masks := by
  induction masks generalizing proofs with
  | nil => simp [Verified]
  | cons m ms ih =>
    cases proofs with
    | nil => simp [batch] at h
    | cons r rs =>
      simp only [batch,Bool.and_eq_true,beq_iff_eq] at h
      intro c hc S hs
      rcases List.mem_cons.mp hc with he|he
      · subst c
        apply (checked q r h.1.2).subset
        intro j hj
        apply of_bit
        rw [h.1.1]
        exact hs j hj
      · exact ih h.2 c he S hs

end SevenSites.Diagonal
