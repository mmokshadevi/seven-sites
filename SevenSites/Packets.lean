module

public import SevenSites.Geometry
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Eight possible aliases at one residue

A Boolean records whether we subtract seven from a coordinate. This index
convention is fixed even at a tie. We do not assume any shell classification
or down-set property of the nonzero coefficients.
-/

@[expose] public section

namespace SevenSites

abbrev Packet := Bool → Bool → Bool → ℂ

noncomputable section

def rot (p : Packet) : Packet := fun i j k => p k i j
def edge (p : Packet) (i j : Bool) : ℂ := p i j false + p i j true
def side (p : Packet) (i : Bool) : ℂ := edge p i false + edge p i true
def mass (p : Packet) : ℂ := side p false + side p true
def first (p : Packet) (x : ℝ) : ℂ := x * side p false + (x-7 : ℂ) * side p true
def pure2 (p : Packet) (x : ℝ) : ℂ := (x : ℂ)^2 * side p false + (x-7 : ℂ)^2 * side p true

def mixed (p : Packet) (x y : ℝ) : ℂ :=
  (x : ℂ)*y*edge p false false + (x-7 : ℂ)*y*edge p true false +
  (x : ℂ)*(y-7 : ℂ)*edge p false true + (x-7 : ℂ)*(y-7 : ℂ)*edge p true true

def coord (x : ℝ) (i : Bool) : ℝ := if i then x-7 else x

/-- All occupied columns lie in the open frequency ball. -/
def Allowed (p : Packet) (x y z : ℝ) : Prop :=
  ∀ i j k, p i j k ≠ 0 →
    4 * (coord x i ^ 2 + coord y j ^ 2 + coord z k ^ 2) < 147

theorem Allowed.rotate {p : Packet} {x y z : ℝ} (h : Allowed p x y z) :
    Allowed (rot p) y z x := by
  intro i j k hne
  linarith only [h k i j hne]

theorem mass_rot (p : Packet) : mass (rot p) = mass p := by
  unfold mass side edge rot
  ring

theorem side_rot (p : Packet) (j : Bool) :
    side (rot p) j = edge p false j + edge p true j := by
  unfold side edge rot
  ring

theorem pure2_zero_mass (p : Packet) (x : ℝ) (h : mass p = 0) :
    pure2 p x = (2 * (x : ℂ) - 7) * first p x := by
  unfold pure2 first
  unfold mass at h
  linear_combination ((x : ℂ) * (7 - x)) * h

theorem both_sides {p : Packet} {x : ℝ} (h : mass p = 0) (hx : first p x ≠ 0) :
    ∀ i, side p i ≠ 0 := by
  unfold first at hx
  unfold mass at h
  rintro (_|_) hz <;> apply hx
  · linear_combination ((x : ℂ)-7) * h + 7 * hz
  · linear_combination (x : ℂ) * h - 7 * hz

theorem zero_sides {p : Packet} {x : ℝ} (h : mass p = 0) (hx : first p x = 0) :
    ∀ i, side p i = 0 := by
  unfold first at hx
  unfold mass at h
  rintro (_|_)
  · linear_combination (1/7 : ℂ) * hx - (((x : ℂ)-7)/7) * h
  · linear_combination ((x : ℂ)/7) * h - (1/7 : ℂ) * hx

/-- With both first moments zero, all edge sums are signed copies
of the same residual. -/
theorem alternating {p : Packet} (hx : ∀ i, side p i = 0)
    (hy : ∀ j, side (rot p) j = 0) (i j : Bool) :
    edge p i j = if i = j then edge p true true else -edge p true true := by
  have a := hx false
  have b := hx true
  unfold side at a b
  have c := hy true
  rw [side_rot] at c
  cases i <;> cases j <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
  · linear_combination a - c
  · linear_combination c
  · linear_combination b

theorem mixed_zero_first {p : Packet} (x y : ℝ) (hx : ∀ i, side p i = 0)
    (hy : ∀ j, side (rot p) j = 0) :
    mixed p x y = 49 * edge p true true := by
  unfold mixed
  rw [alternating hx hy false false, alternating hx hy false true, alternating hx hy true false]
  simp
  ring

private def outside (x : ℝ) : Bool := decide (x ≤ 7-x)

private theorem outside_sq (x : ℝ) : coord x (outside x) ^ 2 = hi x ^ 2 := by
  unfold coord outside hi
  by_cases h : x ≤ 7-x
  · simp [h]
    ring
  · simp [h, max_eq_left (le_of_not_ge h)]

private theorem lo_sq {x : ℝ} (hx : 0 ≤ x ∧ x < 7) (i : Bool) :
    lo x ^ 2 ≤ coord x i ^ 2 := by
  have hl : 0 ≤ lo x := le_min hx.1 (by linarith [hx.2])
  have ha : lo x ≤ x := min_le_left _ _
  have hb : lo x ≤ 7-x := min_le_right _ _
  cases i <;> simp [coord] <;> nlinarith

theorem single_active {p : Packet} {x y z : ℝ} (h : Allowed p x y z)
    (hy : 0 ≤ y ∧ y < 7) (hz : 0 ≤ z ∧ z < 7) (hm : mass p = 0)
    (hx : first p x ≠ 0) : Single x y z := by
  have hne : ∃ j k, p (outside x) j k ≠ 0 := by
    by_contra! h0
    exact both_sides hm hx (outside x) (by simp [side, edge, h0])
  obtain ⟨j,k,hjk⟩ := hne
  have ha := h _ j k hjk
  rw [outside_sq] at ha
  unfold Single
  linarith only [ha, lo_sq hy j, lo_sq hz k]

theorem double_active {p : Packet} {x y z : ℝ} (h : Allowed p x y z)
    (hz : 0 ≤ z ∧ z < 7) (hm : mass p = 0) (hx : first p x = 0)
    (hy : first (rot p) y = 0) (hxy : mixed p x y ≠ 0) : Double x y z := by
  have sx := zero_sides hm hx
  have sy := zero_sides ((mass_rot p).trans hm) hy
  rw [mixed_zero_first x y sx sy] at hxy
  have hu : edge p true true ≠ 0 := by intro hh; exact hxy (by rw [hh, mul_zero])
  have he : edge p (outside x) (outside y) ≠ 0 := by
    rw [alternating sx sy]
    split <;> simp [hu]
  have hne : ∃ k, p (outside x) (outside y) k ≠ 0 := by
    by_contra! h0
    exact he (by simp [edge, h0])
  obtain ⟨k,hk⟩ := hne
  have ha := h _ _ k hk
  rw [outside_sq, outside_sq] at ha
  unfold Double
  linarith only [ha, lo_sq hz k]

theorem zero_edges {p : Packet} {x y : ℝ} (hm : mass p = 0) (hx : first p x = 0)
    (hy : first (rot p) y = 0) (hxy : mixed p x y = 0) :
    ∀ i j, edge p i j = 0 := by
  have sx := zero_sides hm hx
  have sy := zero_sides ((mass_rot p).trans hm) hy
  rw [mixed_zero_first x y sx sy] at hxy
  have hu : edge p true true = 0 := (mul_eq_zero.mp hxy).resolve_left (by norm_num)
  intro i j
  rw [alternating sx sy, hu, neg_zero, ite_self]

private theorem no_outer {p : Packet} {x y z : ℝ} (h : Allowed p x y z) :
    p (outside x) (outside y) (outside z) = 0 := by
  by_contra hne
  have ha := h _ _ _ hne
  rw [outside_sq, outside_sq, outside_sq] at ha
  have big (r : ℝ) : 49 ≤ 4 * hi r ^ 2 := by
    have hu : 7 ≤ 2 * hi r := by
      unfold hi
      linarith [le_max_left r (7-r), le_max_right r (7-r)]
    nlinarith
  linarith only [ha, big x, big y, big z]

private theorem zero_pair (f : Bool → ℂ) (h : f false + f true = 0)
    {i : Bool} (hi : f i = 0) (j : Bool) : f j = 0 := by
  cases i <;> cases j <;> simp_all

theorem packet_unique {p : Packet} {x y z : ℝ} (ha : Allowed p x y z)
    (hm : mass p = 0) (hx : first p x = 0) (hy : first (rot p) y = 0)
    (hz : first (rot (rot p)) z = 0) (hxy : mixed p x y = 0)
    (hyz : mixed (rot p) y z = 0) (hzx : mixed (rot (rot p)) z x = 0) :
    ∀ i j k, p i j k = 0 := by
  have zm := (mass_rot p).trans hm
  have ex := zero_edges zm hy hz hyz
  have ey := zero_edges ((mass_rot (rot p)).trans zm) hz hx hzx
  have ez := zero_edges hm hx hy hxy
  intro i j k
  have h1 := zero_pair (fun t => p t (outside y) (outside z))
    (ex (outside y) (outside z)) (i := outside x) (no_outer ha) i
  have h2 := zero_pair (fun t => p i t (outside z))
    (ey (outside z) i) (i := outside y) h1 j
  exact zero_pair (p i j) (ez i j) (i := outside z) h2 k

end
end SevenSites
