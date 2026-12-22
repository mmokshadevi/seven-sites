module

public import SevenSites.Sampling
public import Mathlib.Tactic.FinCases

/-!
# Obstructions for all index-seven lattice directions

The only external data here are proposed offsets with denominator 28.
For every nonzero triple modulo seven Lean itself counts the distinct
admissible integer numerators in the translated group. Every choice
of generator is tested, so no classification by symmetry is assumed.
-/

@[expose] public section

namespace SevenSites.Periods

abbrev Gen := K × K × K

/-- A proposed common offset in units of 1/28 for each triple. -/
def start (g : Gen) : Site :=
  ([
    (0,0,0),(10,14,0),(10,14,0),(10,14,0),(10,14,0),(10,14,0),(10,14,0),
    (10,0,14),(14,2,14),(12,0,0),(12,0,0),(12,0,0),(12,0,0),(14,2,10),
    (10,0,14),(12,0,0),(14,2,14),(12,0,0),(12,0,0),(14,2,10),(12,0,0),
    (10,0,14),(12,0,0),(12,0,0),(14,2,14),(14,2,10),(12,0,0),(12,0,0),
    (10,0,14),(12,0,0),(12,0,0),(14,2,10),(14,2,14),(12,0,0),(12,0,0),
    (10,0,14),(12,0,0),(14,2,10),(12,0,0),(12,0,0),(14,2,14),(12,0,0),
    (10,0,14),(14,2,10),(12,0,0),(12,0,0),(12,0,0),(12,0,0),(14,2,14),
    (0,10,14),(2,14,14),(0,12,0),(0,12,0),(0,12,0),(0,12,0),(2,14,10),
    (2,14,14),(0,14,14),(1,1,22),(1,1,21),(1,1,7),(1,1,6),(0,14,14),
    (0,0,12),(1,22,1),(7,1,1),(2,14,18),(2,14,10),(7,1,27),(1,22,27),
    (0,0,12),(1,21,1),(2,18,14),(6,1,1),(6,1,27),(2,18,14),(1,21,27),
    (0,0,12),(1,7,1),(2,10,14),(6,27,1),(6,27,27),(2,10,14),(1,7,27),
    (0,0,12),(1,6,1),(7,27,1),(2,14,18),(2,14,10),(7,27,27),(1,6,27),
    (2,10,14),(0,14,14),(1,27,22),(1,27,21),(1,27,7),(1,27,6),(0,14,14),
    (0,10,14),(0,12,0),(2,14,14),(0,12,0),(0,12,0),(2,14,10),(0,12,0),
    (0,0,12),(6,27,27),(1,7,1),(2,10,14),(2,10,14),(1,7,27),(6,27,1),
    (2,14,14),(1,1,7),(0,14,14),(1,1,6),(1,1,22),(0,14,14),(1,1,21),
    (0,0,12),(2,14,10),(1,6,1),(7,27,27),(7,27,1),(1,6,27),(2,14,18),
    (0,0,12),(2,14,10),(1,22,1),(7,1,27),(7,1,1),(1,22,27),(2,14,18),
    (2,10,14),(1,27,7),(0,14,14),(1,27,6),(1,27,22),(0,14,14),(1,27,21),
    (0,0,12),(6,1,27),(1,21,1),(2,18,14),(2,18,14),(1,21,27),(6,1,1),
    (0,10,14),(0,12,0),(0,12,0),(2,14,14),(2,14,10),(0,12,0),(0,12,0),
    (0,0,12),(7,27,27),(2,14,18),(1,6,1),(1,6,27),(2,14,10),(7,27,1),
    (0,0,12),(2,18,14),(6,1,1),(1,21,1),(1,21,27),(6,1,27),(2,18,14),
    (2,14,14),(1,1,6),(1,1,21),(0,14,14),(0,14,14),(1,1,7),(1,1,22),
    (2,10,14),(1,27,6),(1,27,21),(0,14,14),(0,14,14),(1,27,7),(1,27,22),
    (0,0,12),(2,10,14),(6,27,1),(1,7,1),(1,7,27),(6,27,27),(2,10,14),
    (0,0,12),(7,1,27),(2,14,18),(1,22,1),(1,22,27),(2,14,10),(7,1,1),
    (0,10,14),(0,12,0),(0,12,0),(2,14,10),(2,14,14),(0,12,0),(0,12,0),
    (0,0,12),(7,1,1),(2,14,10),(1,22,27),(1,22,1),(2,14,18),(7,1,27),
    (0,0,12),(2,10,14),(6,27,27),(1,7,27),(1,7,1),(6,27,1),(2,10,14),
    (2,10,14),(1,27,22),(1,27,7),(0,14,14),(0,14,14),(1,27,21),(1,27,6),
    (2,14,14),(1,1,22),(1,1,7),(0,14,14),(0,14,14),(1,1,21),(1,1,6),
    (0,0,12),(2,18,14),(6,1,27),(1,21,27),(1,21,1),(6,1,1),(2,18,14),
    (0,0,12),(7,27,1),(2,14,10),(1,6,27),(1,6,1),(2,14,18),(7,27,27),
    (0,10,14),(0,12,0),(2,14,10),(0,12,0),(0,12,0),(2,14,14),(0,12,0),
    (0,0,12),(6,1,1),(1,21,27),(2,18,14),(2,18,14),(1,21,1),(6,1,27),
    (2,10,14),(1,27,21),(0,14,14),(1,27,22),(1,27,6),(0,14,14),(1,27,7),
    (0,0,12),(2,14,18),(1,22,27),(7,1,1),(7,1,27),(1,22,1),(2,14,10),
    (0,0,12),(2,14,18),(1,6,27),(7,27,1),(7,27,27),(1,6,1),(2,14,10),
    (2,14,14),(1,1,21),(0,14,14),(1,1,22),(1,1,6),(0,14,14),(1,1,7),
    (0,0,12),(6,27,1),(1,7,27),(2,10,14),(2,10,14),(1,7,1),(6,27,27),
    (0,10,14),(2,14,10),(0,12,0),(0,12,0),(0,12,0),(0,12,0),(2,14,14),
    (2,10,14),(0,14,14),(1,27,6),(1,27,7),(1,27,21),(1,27,22),(0,14,14),
    (0,0,12),(1,6,27),(7,27,27),(2,14,10),(2,14,18),(7,27,1),(1,6,1),
    (0,0,12),(1,7,27),(2,10,14),(6,27,27),(6,27,1),(2,10,14),(1,7,1),
    (0,0,12),(1,21,27),(2,18,14),(6,1,27),(6,1,1),(2,18,14),(1,21,1),
    (0,0,12),(1,22,27),(7,1,27),(2,14,10),(2,14,18),(7,1,1),(1,22,1),
    (2,14,14),(0,14,14),(1,1,6),(1,1,7),(1,1,21),(1,1,22),(0,14,14)
  ] : List Site).getD (49*g.1.val + 7*g.2.1.val + g.2.2.val) (0,0,0)

def component (s : ℤ) (g k : K) (i : Bool) : ℤ :=
  (s+4*g.val*k.val)%28 - if i then 28 else 0

def raw (g : Gen) (u : Column) : Site :=
  (component (start g).1 g.1 u.1 u.2.1,
   component (start g).2.1 g.2.1 u.1 u.2.2.1,
   component (start g).2.2 g.2.2 u.1 u.2.2.2)

def score (v : Site) : ℤ := v.1^2 + v.2.1^2 + v.2.2^2

def points (g : Gen) : Finset Site :=
  (Finset.univ.filter (fun t => score (raw g t) < 588)).image (raw g)

def size (k : K) := min k.val (7-k.val)

def threshold (g : Gen) : ℕ :=
  if size g.1 == size g.2.1 && size g.1 == size g.2.2 then 22 else 23

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def Enough (a b : K) : Prop :=
  ∀ c : K, (a,b,c) ≠ ((0,0,0) : Gen) → threshold (a,b,c) ≤ (points (a,b,c)).card

private theorem t00 : Enough 0 0 := by unfold Enough; decide +kernel
private theorem t01 : Enough 0 1 := by unfold Enough; decide +kernel
private theorem t02 : Enough 0 2 := by unfold Enough; decide +kernel
private theorem t03 : Enough 0 3 := by unfold Enough; decide +kernel
private theorem t04 : Enough 0 4 := by unfold Enough; decide +kernel
private theorem t05 : Enough 0 5 := by unfold Enough; decide +kernel
private theorem t06 : Enough 0 6 := by unfold Enough; decide +kernel
private theorem t10 : Enough 1 0 := by unfold Enough; decide +kernel
private theorem t11 : Enough 1 1 := by unfold Enough; decide +kernel
private theorem t12 : Enough 1 2 := by unfold Enough; decide +kernel
private theorem t13 : Enough 1 3 := by unfold Enough; decide +kernel
private theorem t14 : Enough 1 4 := by unfold Enough; decide +kernel
private theorem t15 : Enough 1 5 := by unfold Enough; decide +kernel
private theorem t16 : Enough 1 6 := by unfold Enough; decide +kernel
private theorem t20 : Enough 2 0 := by unfold Enough; decide +kernel
private theorem t21 : Enough 2 1 := by unfold Enough; decide +kernel
private theorem t22 : Enough 2 2 := by unfold Enough; decide +kernel
private theorem t23 : Enough 2 3 := by unfold Enough; decide +kernel
private theorem t24 : Enough 2 4 := by unfold Enough; decide +kernel
private theorem t25 : Enough 2 5 := by unfold Enough; decide +kernel
private theorem t26 : Enough 2 6 := by unfold Enough; decide +kernel
private theorem t30 : Enough 3 0 := by unfold Enough; decide +kernel
private theorem t31 : Enough 3 1 := by unfold Enough; decide +kernel
private theorem t32 : Enough 3 2 := by unfold Enough; decide +kernel
private theorem t33 : Enough 3 3 := by unfold Enough; decide +kernel
private theorem t34 : Enough 3 4 := by unfold Enough; decide +kernel
private theorem t35 : Enough 3 5 := by unfold Enough; decide +kernel
private theorem t36 : Enough 3 6 := by unfold Enough; decide +kernel
private theorem t40 : Enough 4 0 := by unfold Enough; decide +kernel
private theorem t41 : Enough 4 1 := by unfold Enough; decide +kernel
private theorem t42 : Enough 4 2 := by unfold Enough; decide +kernel
private theorem t43 : Enough 4 3 := by unfold Enough; decide +kernel
private theorem t44 : Enough 4 4 := by unfold Enough; decide +kernel
private theorem t45 : Enough 4 5 := by unfold Enough; decide +kernel
private theorem t46 : Enough 4 6 := by unfold Enough; decide +kernel
private theorem t50 : Enough 5 0 := by unfold Enough; decide +kernel
private theorem t51 : Enough 5 1 := by unfold Enough; decide +kernel
private theorem t52 : Enough 5 2 := by unfold Enough; decide +kernel
private theorem t53 : Enough 5 3 := by unfold Enough; decide +kernel
private theorem t54 : Enough 5 4 := by unfold Enough; decide +kernel
private theorem t55 : Enough 5 5 := by unfold Enough; decide +kernel
private theorem t56 : Enough 5 6 := by unfold Enough; decide +kernel
private theorem t60 : Enough 6 0 := by unfold Enough; decide +kernel
private theorem t61 : Enough 6 1 := by unfold Enough; decide +kernel
private theorem t62 : Enough 6 2 := by unfold Enough; decide +kernel
private theorem t63 : Enough 6 3 := by unfold Enough; decide +kernel
private theorem t64 : Enough 6 4 := by unfold Enough; decide +kernel
private theorem t65 : Enough 6 5 := by unfold Enough; decide +kernel
private theorem t66 : Enough 6 6 := by unfold Enough; decide +kernel

/-- Only triples whose wrapped magnitudes coincide can attain 22. -/
theorem obstruction_table : ∀ a b c : K, (a,b,c) ≠ ((0,0,0) : Gen) →
    threshold (a,b,c) ≤ (points (a,b,c)).card := by
  intro a b
  fin_cases a <;> fin_cases b
  · exact t00
  · exact t01
  · exact t02
  · exact t03
  · exact t04
  · exact t05
  · exact t06
  · exact t10
  · exact t11
  · exact t12
  · exact t13
  · exact t14
  · exact t15
  · exact t16
  · exact t20
  · exact t21
  · exact t22
  · exact t23
  · exact t24
  · exact t25
  · exact t26
  · exact t30
  · exact t31
  · exact t32
  · exact t33
  · exact t34
  · exact t35
  · exact t36
  · exact t40
  · exact t41
  · exact t42
  · exact t43
  · exact t44
  · exact t45
  · exact t46
  · exact t50
  · exact t51
  · exact t52
  · exact t53
  · exact t54
  · exact t55
  · exact t56
  · exact t60
  · exact t61
  · exact t62
  · exact t63
  · exact t64
  · exact t65
  · exact t66

theorem obstruction (g : Gen) (h : g ≠ (0,0,0)) : 22 ≤ (points g).card := by
  have hh := obstruction_table g.1 g.2.1 g.2.2 h
  have ht : 22 ≤ threshold g := by unfold threshold; split <;> decide
  exact le_trans ht hh

end SevenSites.Periods
