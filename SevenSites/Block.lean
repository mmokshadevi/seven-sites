module

public import SevenSites.Packets
public import SevenSites.Interpolation

/-!
# The seven-site theorem, one real Fourier orbit at a time

A column is indexed by a slot `k` and three choices of whether to subtract
seven. We multiply frequencies by seven, so derivative rows differ from
physical Fourier multipliers by fixed nonzero scale factors.

This file proves injectivity on every allowed set of columns. It does not
assume a finite grid of possible orbit origins.
-/

@[expose] public section

namespace SevenSites
noncomputable section

abbrev Block := K → Packet

def turn (p : Block) : Block := fun k => rot (p k)

def Inside (p : Block) (a b c : Axis) (i j m : ℕ) : Prop :=
  ∀ k, Allowed (p k) (pos a i k) (pos b j k) (pos c m k)

def Separated (a b c : Axis) (i j m : ℕ) : Prop :=
  ∀ k l, k ≠ l → Good (distSlot a i k l) (distSlot b j k l) (distSlot c m k l)

theorem Inside.rotate {p : Block} {a b c : Axis} {i j m : ℕ}
    (h : Inside p a b c i j m) : Inside (turn p) b c a j m i :=
  fun k => (h k).rotate

theorem Separated.rotate {a b c : Axis} {i j m : ℕ}
    (h : Separated a b c i j m) : Separated b c a j m i :=
  fun k l hne => (h k l hne).rotate

def MassZero (p : Block) : Prop := ∀ k, mass (p k) = 0

theorem MassZero.rotate {p : Block} (h : MassZero p) : MassZero (turn p) :=
  fun k => (mass_rot _).trans (h k)

def slope (p : Block) (a : Axis) (i : ℕ) : K → ℂ :=
  fun k => first (p k) (pos a i k)

def SlopesZero (p : Block) (a : Axis) (i : ℕ) : Prop :=
  ∀ k, slope p a i k = 0

def cross (p : Block) (a b : Axis) (i j : ℕ) : K → ℂ :=
  fun k => mixed (p k) (pos a i k) (pos b j k)

/-- The first derivative on A and the matching pure second derivative at zero. -/
structure AxisData (p : Block) (a : Axis) (i : ℕ) (A : Finset K) : Prop where
  gradients : ∀ r ∈ A, readRow (slope p a i) r = 0
  diagonal : readRow (fun k => pure2 (p k) (pos a i k)) 0 = 0

/-- All 7 + 3 |A| + 6 folded readings, expressed as zero equations. -/
structure ZeroData (p : Block) (a b c : Axis) (A : Finset K) : Prop where
  heights : ∀ r, readRow (fun k => mass (p k)) r = 0
  x : AxisData p a 1 A
  y : AxisData (turn p) b 2 A
  z : AxisData (turn (turn p)) c 3 A
  xy : readRow (cross p a b 1 2) 0 = 0
  yz : readRow (cross (turn p) b c 2 3) 0 = 0
  zx : readRow (cross (turn (turn p)) c a 3 1) 0 = 0

theorem first_unique {p : Block} {a b c : Axis} {i j m inv : ℕ} {A : Finset K}
    (hin : Inside p a b c i j m) (hg : Separated a b c i j m) (hi : (inv*i)%7 = 1)
    (h0 : 0 ∈ A) (hn : 4 ≤ A.card) (hm : MassZero p) (h : AxisData p a i A) :
    SlopesZero p a i := by
  apply solve_first a hi A h0 _ _ h.gradients
  · have hh := h.diagonal
    rw [row_zero] at hh
    unfold diag
    apply Eq.trans _ hh
    apply Finset.sum_congr rfl
    intro k _
    exact (pure2_zero_mass _ _ (hm k)).symm
  · intro k l hk hl
    have hu := single_active (hin k) (pos_bounds b j k) (pos_bounds c m k) (hm k) hk
    have hv := single_active (hin l) (pos_bounds b j l) (pos_bounds c m l) (hm l) hl
    have hh := single_span a b c i j m (hg k l) hu hv
    omega

theorem cross_unique {p : Block} {a b c : Axis} {i j m : ℕ}
    (hin : Inside p a b c i j m) (hg : Separated a b c i j m)
    (hm : MassZero p) (hx : SlopesZero p a i) (hy : SlopesZero (turn p) b j)
    (h : readRow (cross p a b i j) 0 = 0) : ∀ k, cross p a b i j k = 0 := by
  intro k
  by_contra hk
  apply hk
  rw [row_zero] at h
  have act (l : K) (hl : cross p a b i j l ≠ 0) :=
    double_active (hin l) (pos_bounds c m l) (hm l) (hx l) (hy l) hl
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)] at h
  · exact h
  · intro l _ hl
    by_contra hn
    exact hl (double_unique a b c i j m (hg l k) (act l hn) (act k hk))

/-- Main result. All coefficients in the open ball vanish if the sampled
rows vanish. The orbit shifts have arbitrary real fractional parts. -/
theorem block_unique (a b c : Axis) (p : Block) (A : Finset K)
    (h0 : 0 ∈ A) (hn : 4 ≤ A.card) (hin : Inside p a b c 1 2 3)
    (h : ZeroData p a b c A) :
    ∀ k i j m, p k i j m = 0 := by
  have hs : Separated a b c 1 2 3 := fun _ _ hne => orbit_distances a b c hne
  have hm : MassZero p := solve_all _ h.heights
  have hx := first_unique (inv := 1) hin hs (by decide) h0 hn hm h.x
  have hy := first_unique (inv := 4) hin.rotate hs.rotate (by decide) h0 hn hm.rotate h.y
  have hz := first_unique (inv := 5) hin.rotate.rotate hs.rotate.rotate (by decide)
    h0 hn hm.rotate.rotate h.z
  have hxy := cross_unique hin hs hm hx hy h.xy
  have hyz := cross_unique hin.rotate hs.rotate hm.rotate hy hz h.yz
  have hzx := cross_unique hin.rotate.rotate hs.rotate.rotate hm.rotate.rotate hz hx h.zx
  exact fun k => packet_unique (hin k) (hm k) (hx k) (hy k) (hz k) (hxy k) (hyz k) (hzx k)

def squares : Finset K := {0, 1, 2, 4}

theorem twenty_five (a b c : Axis) (p : Block)
    (hin : Inside p a b c 1 2 3) (h : ZeroData p a b c squares) :
    ∀ k i j m, p k i j m = 0 :=
  block_unique a b c p squares (by decide) (by decide) hin h

end
end SevenSites
