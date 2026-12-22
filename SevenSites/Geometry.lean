module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Geometry of one seven-point Fourier orbit

All coordinates are multiplied by seven. The ball condition becomes
`4 * (x^2 + y^2 + z^2) < 147`. Each coordinate has a common *real*
fractional part on the entire orbit. Only the arithmetic of its integer
slots is finite. No discretization of those real parts is used here.
-/

@[expose] public section

namespace SevenSites

abbrev K := Fin 7

/-- Write a residue as an integer slot plus a common real remainder. -/
structure Axis where
  offset : ℕ
  frac : ℝ
  nonneg : 0 ≤ frac
  lt_one : frac < 1

def slot (a : Axis) (g : ℕ) (k : K) : ℕ := (a.offset + g * k.val) % 7

theorem slot_lt (a : Axis) (g : ℕ) (k : K) : slot a g k < 7 :=
  Nat.mod_lt _ (by decide)

noncomputable def pos (a : Axis) (g : ℕ) (k : K) : ℝ := slot a g k + a.frac

theorem pos_bounds (a : Axis) (g : ℕ) (k : K) : 0 ≤ pos a g k ∧ pos a g k < 7 := by
  have hs : (slot a g k : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ (slot_lt a g k)
  unfold pos
  constructor
  · exact add_nonneg (by positivity) a.nonneg
  · linarith [a.lt_one]

/-- Shortest distance between two slots, on a circle of circumference seven. -/
def gap (i j : ℕ) : ℕ :=
  if i ≤ j then min (j - i) (7 - (j - i)) else min (i - j) (7 - (i - j))

private theorem shift_gap (a i j : ℕ) :
    gap ((a+i)%7) ((a+j)%7) = gap (i%7) (j%7) := by
  have finite : ∀ b u v : K,
      gap ((b.val+u.val)%7) ((b.val+v.val)%7) = gap u.val v.val := by decide
  rw [Nat.add_mod a i, Nat.add_mod a j]
  exact finite ⟨a%7, Nat.mod_lt _ (by decide)⟩ ⟨i%7, Nat.mod_lt _ (by decide)⟩
    ⟨j%7, Nat.mod_lt _ (by decide)⟩

noncomputable def distSlot (a : Axis) (g : ℕ) (k l : K) : ℝ :=
  gap (slot a g k) (slot a g l)

/-- Every nonzero step gives the distances 1, 2, 3 in some order. -/
structure Good (d e f : ℝ) : Prop where
  x : 1 ≤ d
  y : 1 ≤ e
  z : 1 ≤ f
  xy : 3 ≤ d + e
  yz : 3 ≤ e + f
  zx : 3 ≤ f + d
  ss : d^2 + e^2 + f^2 = 14

theorem Good.rotate {d e f} (h : Good d e f) : Good e f d :=
  ⟨h.y, h.z, h.x, h.yz, h.zx, h.xy, by linarith [h.ss]⟩

private def raw (g : ℕ) (k l : K) : ℕ := gap ((g*k.val)%7) ((g*l.val)%7)

theorem orbit_distances (a b c : Axis) {k l : K} (h : k ≠ l) :
    Good (distSlot a 1 k l) (distSlot b 2 k l) (distSlot c 3 k l) := by
  have finite : ∀ i j : K, i ≠ j →
      1 ≤ raw 1 i j ∧ 1 ≤ raw 2 i j ∧ 1 ≤ raw 3 i j ∧
      3 ≤ raw 1 i j + raw 2 i j ∧ 3 ≤ raw 2 i j + raw 3 i j ∧
      3 ≤ raw 3 i j + raw 1 i j ∧
      (raw 1 i j)^2 + (raw 2 i j)^2 + (raw 3 i j)^2 = 14 := by decide
  simp only [distSlot, slot, shift_gap]
  change Good (raw 1 k l : ℝ) (raw 2 k l : ℝ) (raw 3 k l : ℝ)
  obtain ⟨u,v,w,r,s,t,q⟩ := finite k l h
  constructor
  · exact_mod_cast u
  · exact_mod_cast v
  · exact_mod_cast w
  · exact_mod_cast r
  · exact_mod_cast s
  · exact_mod_cast t
  · exact_mod_cast q

theorem gap_le (a : Axis) (g : ℕ) (k l : K) :
    distSlot a g k l ≤ |pos a g k - pos a g l| ∧
    distSlot a g k l + |pos a g k - pos a g l| ≤ 7 := by
  have hi := slot_lt a g k
  have hj := slot_lt a g l
  unfold pos distSlot
  rw [add_sub_add_right_eq_sub]
  rcases le_or_gt (slot a g k) (slot a g l) with h | h
  · have hh : (slot a g k : ℝ) ≤ (slot a g l : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr hh), neg_sub, ← Nat.cast_sub h]
    unfold gap
    rw [ite_eq_left h]
    constructor <;> norm_cast <;> omega
  · have hh : (slot a g l : ℝ) ≤ (slot a g k : ℝ) := by exact_mod_cast h.le
    rw [abs_of_nonneg (sub_nonneg.mpr hh), ← Nat.cast_sub h.le]
    unfold gap
    rw [ite_eq_right h.not_ge]
    constructor <;> norm_cast <;> omega

/-- Magnitudes of the nearer and the farther choices in one coordinate. -/
noncomputable def lo (x : ℝ) := min x (7-x)
noncomputable def hi (x : ℝ) := max x (7-x)

private theorem pair_square {a b d : ℝ} (hd : 0 ≤ d) (h : d ≤ a + b) :
    d^2 ≤ 2*(a^2 + b^2) := by
  nlinarith only [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ a+b+d)]

theorem lo_bound (a : Axis) (g : ℕ) (k l : K) :
    (distSlot a g k l)^2 ≤ 2*((lo (pos a g k))^2 + (lo (pos a g l))^2) := by
  apply pair_square (by unfold distSlot; positivity)
  obtain ⟨hd, hw⟩ := gap_le a g k l
  obtain ⟨hu, _⟩ := pos_bounds a g k
  obtain ⟨hv, _⟩ := pos_bounds a g l
  have hm := le_abs_self (pos a g k - pos a g l)
  have hn := neg_le_abs (pos a g k - pos a g l)
  unfold lo
  simp only [min_def]
  rcases le_total (pos a g k) (pos a g l) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd
    split <;> split <;> linarith [ (pos_bounds a g l).2 ]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    split <;> split <;> linarith [ (pos_bounds a g k).2 ]

theorem hi_bound (a : Axis) (g : ℕ) (k l : K) :
    (7 + distSlot a g k l)^2 ≤ 2*((hi (pos a g k))^2 + (hi (pos a g l))^2) := by
  apply pair_square (by unfold distSlot; positivity)
  have h := (gap_le a g k l).1
  unfold hi
  rcases le_total (pos a g k) (pos a g l) with h' | h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
    linarith [le_max_right (pos a g k) (7 - pos a g k), le_max_left (pos a g l) (7 - pos a g l)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
    linarith [le_max_left (pos a g k) (7 - pos a g k), le_max_right (pos a g l) (7 - pos a g l)]

/-- These inequalities express which switches of a nearest alias are possible. -/
def Single (x y z : ℝ) : Prop := 4 * (hi x ^ 2 + lo y ^ 2 + lo z ^ 2) < 147
def Double (x y z : ℝ) : Prop := 4 * (hi x ^ 2 + hi y ^ 2 + lo z ^ 2) < 147

private theorem single_arith {x x' y y' z z' d e f : ℝ}
    (good : Good d e f) (hw : d + |x-x'| ≤ 7)
    (hy : e^2 ≤ 2*(lo y ^ 2 + lo y' ^ 2))
    (hz : f^2 ≤ 2*(lo z ^ 2 + lo z' ^ 2))
    (hk : Single x y z) (hl : Single x' y' z') : x' - x < 5 := by
  by_contra! h
  have hd : d ≤ 2 := by linarith [neg_le_abs (x - x')]
  have h2 : d^2 ≤ 4 := by nlinarith [good.x]
  have hx : 12 ≤ hi x + hi x' := by
    unfold hi
    linarith [le_max_right x (7 - x), le_max_left x' (7 - x')]
  have px := pair_square (by norm_num : (0:ℝ) ≤ 12) hx
  unfold Single at hk hl
  linarith only [hk, hl, hy, hz, good.ss, h2, px]

/-- Every pair of active x-slots is separated by at most four steps. -/
theorem single_span (a b c : Axis) (i j m : ℕ) {k l : K}
    (good : k ≠ l → Good (distSlot a i k l) (distSlot b j k l) (distSlot c m k l))
    (hk : Single (pos a i k) (pos b j k) (pos c m k))
    (hl : Single (pos a i l) (pos b j l) (pos c m l)) :
    slot a i l ≤ slot a i k + 4 := by
  by_cases h : k = l
  · subst l; omega
  have p := single_arith (good h) (gap_le a i k l).2 (lo_bound b j k l)
    (lo_bound c m k l) hk hl
  unfold pos at p
  have u : (slot a i l : ℝ) < slot a i k + 5 := by linarith
  have v : slot a i l < slot a i k + 5 := by exact_mod_cast u
  omega

/-- Two active xy-squares in one orbit must be at the same slot. -/
theorem double_unique (a b c : Axis) (i j m : ℕ) {k l : K}
    (good : k ≠ l → Good (distSlot a i k l) (distSlot b j k l) (distSlot c m k l))
    (hk : Double (pos a i k) (pos b j k) (pos c m k))
    (hl : Double (pos a i l) (pos b j l) (pos c m l)) :
    k = l := by
  by_contra h
  have hh := good h
  unfold Double at hk hl
  linarith only [hi_bound a i k l, hi_bound b j k l, lo_bound c m k l,
    hk, hl, hh.xy, hh.ss]

end SevenSites
