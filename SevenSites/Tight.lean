module

public import SevenSites.Block
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A block with 25 columns

The coordinates of each candidate are computed in units of 1/14. We
certify the strict ball test, the count, and the rank obstruction for
an arbitrary complex linear map on this coefficient space.
-/

@[expose] public section

namespace SevenSites

abbrev Column := K × Bool × Bool × Bool

def numerator (o g : ℕ) (k : K) (i : Bool) : ℤ :=
  (2 : ℤ) * ↑((o + g*k.val) % 7) + 1 - (if i then 14 else 0)

def cost (t : Column) : ℤ :=
  (numerator 0 1 t.1 t.2.1)^2 + (numerator 3 2 t.1 t.2.2.1)^2 +
    (numerator 4 3 t.1 t.2.2.2)^2

def witness : Finset Column :=
  Finset.univ.filter (fun t => cost t < 147)

theorem count_witness : witness.card = 25 := by decide

theorem margin_witness : ∀ t ∈ witness, cost t ≤ 131 := by decide

noncomputable def center (o : ℕ) : Axis := ⟨o, 1/2, by norm_num, by norm_num⟩

theorem center_coord (o g : ℕ) (k : K) (i : Bool) :
    (numerator o g k i : ℝ) = 2 * coord (pos (center o) g k) i := by
  have lift (n : ℕ) (u : Bool) :
      (((2 : ℤ) * n + 1 - (if u then 14 else 0) : ℤ) : ℝ) = 2 * coord (n + 1/2) u := by
    cases u <;> simp [coord] <;> ring
  exact lift ((o + g*k.val) % 7) i

theorem witness_inside (t : Column) (ht : t ∈ witness) :
    4 * (coord (pos (center 0) 1 t.1) t.2.1 ^ 2 +
         coord (pos (center 3) 2 t.1) t.2.2.1 ^ 2 +
         coord (pos (center 4) 3 t.1) t.2.2.2 ^ 2) < 147 := by
  have hh : (cost t : ℝ) ≤ 131 := by exact_mod_cast margin_witness t ht
  unfold cost at hh
  push_cast at hh
  simp only [center_coord] at hh
  linarith

theorem realize_witness (b : (↥witness) → ℂ) :
    ∃ p : Block, Inside p (center 0) (center 3) (center 4) 1 2 3 ∧
      ∀ t : (↥witness), p t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2 = b t := by
  let p : Block := fun k i j m =>
    if h : (k,i,j,m) ∈ witness then b ⟨(k,i,j,m),h⟩ else 0
  refine ⟨p, ?_, ?_⟩
  · intro k i j m h
    by_cases hw : (k,i,j,m) ∈ witness
    · exact witness_inside (k,i,j,m) hw
    · exact False.elim (h (by unfold p; rw [dite_eq_right hw]))
  · rintro ⟨⟨k,i,j,m⟩,h⟩
    exact dite_eq_left h

/-- Any linear measurement map with strictly fewer than 25 complex rows
on these 25 allowed columns has a nonzero kernel. -/
theorem too_few {n : ℕ} (h : n < 25)
    (L : ((↥witness) → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : L.ker ≠ ⊥ := by
  apply LinearMap.ker_ne_bot_of_finrank_lt
  simpa only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe, count_witness]

end SevenSites
