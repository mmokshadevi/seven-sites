module

public import SevenSites.Characters

/-!
# From samples on the infinite grid to one seven-column Fourier row

A multiplier is a function of the actual scaled frequency. For example
the multiplier x*y represents a mixed derivative with its constant
Fourier normalization removed.
-/

@[expose] public section

namespace SevenSites
noncomputable section

def freq (a : Origin) (k : K) (i j m : Bool) : Freq :=
  (coord (pos a.x 1 k) i, coord (pos a.y 2 k) j, coord (pos a.z 3 k) m)

private theorem step (a : Axis) (g : ℕ) (k : K) (i : Bool) :
    ∃ t : ℤ, coord (pos a g k) i = base a + (g : ℝ) * k.val + 7*t := by
  let d := (a.offset + g*k.val) / 7
  have hu : (slot a g k : ℝ) + 7 * d = a.offset + (g : ℝ) * k.val := by
    exact_mod_cast Nat.mod_add_div (a.offset + g*k.val) 7
  cases i
  · refine ⟨-(d : ℤ), ?_⟩
    simp [coord, pos, base]
    linarith
  · refine ⟨-(d : ℤ)-1, ?_⟩
    simp [coord, pos, base]
    linarith

theorem cis_zeta (d : ℕ) : cis ((d : ℝ)/7) = zeta ^ d := by
  rw [cis, zeta, ← Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

/-- All aliases in a label class have the indicated common phase
and the discrete seventh-root multiplier. -/
theorem wave_on_label (a : Origin) (k : K) (i j m : Bool) (n : Site)
    (r : K) (hn : Label n r) :
    wave (freq a k i j m) n = charAt a n * zeta ^ (r.val * k.val) := by
  obtain ⟨u,hx⟩ := step a.x 1 k i
  obtain ⟨v,hy⟩ := step a.y 2 k j
  obtain ⟨w,hz⟩ := step a.z 3 k m
  obtain ⟨t,ht⟩ := hn
  have ht' : (n.1 : ℝ) + 2 * n.2.1 + 3 * n.2.2 = r.val + 7 * (t : ℝ) := by
    exact_mod_cast ht
  let L : ℤ := u * n.1 + v * n.2.1 + w * n.2.2 + t * k.val
  unfold charAt wave
  rw [← cis_zeta, ← cis_add]
  conv_rhs => rw [← mul_one (cis _), ← cis_int L, ← cis_add]
  congr 1
  simp only [freq, hx, hy, hz]
  unfold L
  push_cast
  linear_combination ((k.val : ℝ)/7) * ht'

abbrev Sensor := ℝ → ℝ → ℝ → ℂ

def applyAt (op : Sensor) (f : Freq) := op f.1 f.2.1 f.2.2

def weigh (op : Sensor) (x y z : ℝ) (p : Packet) : Packet :=
  fun i j m => op (coord x i) (coord y j) (coord z m) * p i j m

def moment (a : Origin) (p : Block) (op : Sensor) (k : K) : ℂ :=
  mass (weigh op (pos a.x 1 k) (pos a.y 2 k) (pos a.z 3 k) (p k))

/-- A direct sum of the actual waves, with the indicated sensor multiplier. -/
def sample (s : Finset Origin) (p : Origin → Block) (op : Sensor) (n : Site) : ℂ :=
  ∑ a ∈ s, ∑ k : K, ∑ i : Bool, ∑ j : Bool, ∑ m : Bool,
    applyAt op (freq a k i j m) * p a k i j m * wave (freq a k i j m) n

theorem folding (s : Finset Origin) (p : Origin → Block) (op : Sensor)
    (n : Site) (r : K) (hn : Label n r) :
    sample s p op n = ∑ a ∈ s, charAt a n * readRow (moment a (p a) op) r := by
  unfold sample readRow
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have ph (i j m : Bool) := wave_on_label a k i j m n r hn
  simp only [Fintype.sum_bool, ph]
  simp only [moment, mass, side, edge, weigh, applyAt, freq]
  ring

theorem rows_of_samples (s : Finset Origin) (p : Origin → Block) (op : Sensor)
    (r : K) (h : ∀ n : Site, Label n r → sample s p op n = 0) :
    ∀ a ∈ s, readRow (moment a (p a) op) r = 0 := by
  apply characters_independent s r (fun a => readRow (moment a (p a) op) r)
  intro n hn
  rw [← folding s p op n r hn]
  exact h n hn

end
end SevenSites
