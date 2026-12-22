module

public import SevenSites.Block

/-!
# Separating finite sets of frequency orbits on an actual lattice

The period lattice is the kernel of (1,2,3) modulo seven. Its characters
are distinguished using the three period vectors (7,0,0), (-2,1,0) and
(-3,0,1). The argument below annihilates one character at a time.
-/

@[expose] public section

namespace SevenSites
noncomputable section

abbrev Site := ℤ × ℤ × ℤ
abbrev Freq := ℝ × ℝ × ℝ

/-- Site n has label r. This formulation also covers negative coordinates. -/
def Label (n : Site) (r : K) : Prop :=
  ∃ t : ℤ, n.1 + 2*n.2.1 + 3*n.2.2 = r.val + 7*t

theorem Label.shift {n m : Site} {r : K} (hn : Label n r) (hm : Label m 0) :
    Label (n+m) r := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hm
  refine ⟨i+j, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add]
  norm_num at hj
  omega

/-- One complete set of representatives for the reciprocal lattice.
In these units the three coordinates lie in [0,1), [0,7), [0,7). -/
structure Origin where
  x : Axis
  y : Axis
  z : Axis
  x0 : x.offset = 0
  y7 : y.offset < 7
  z7 : z.offset < 7

def base (a : Axis) : ℝ := a.offset + a.frac

theorem base_bounds (a : Axis) (ha : a.offset < 7) : 0 ≤ base a ∧ base a < 7 := by
  have hh : (a.offset : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ ha
  unfold base
  exact ⟨add_nonneg (by positivity) a.nonneg, by linarith [a.lt_one]⟩

theorem origin_x (a : Origin) : 0 ≤ base a.x ∧ base a.x < 1 := by
  simpa only [base, a.x0, Nat.cast_zero, zero_add] using And.intro a.x.nonneg a.x.lt_one

theorem axis_eq {a b : Axis} (he : base a = base b) : a = b := by
  unfold base at he
  have ho : a.offset = b.offset := by
    have h1 : (a.offset : ℝ) < (b.offset : ℝ) + 1 := by linarith [a.nonneg,b.lt_one]
    have h2 : (b.offset : ℝ) < (a.offset : ℝ) + 1 := by linarith [b.nonneg,a.lt_one]
    have m1 : a.offset < b.offset + 1 := by exact_mod_cast h1
    have m2 : b.offset < a.offset + 1 := by exact_mod_cast h2
    omega
  have hf : a.frac = b.frac := by rw [ho] at he; exact add_left_cancel he
  cases a; cases b
  simp_all

def cis (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

theorem cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem cis_int (m : ℤ) : cis m = 1 := by
  rw [cis, Complex.ofReal_intCast]
  exact Complex.exp_eq_one_iff.mpr ⟨m,rfl⟩

private theorem cis_separates {x y : ℝ} (he : cis x = cis y)
    (hp : x < y+1) (hm : y < x+1) : x = y := by
  obtain ⟨m,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [← add_mul] at h
  have he' : x = y + (m : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_intCast]
    exact mul_right_cancel₀ hn h
  have h1 : (m : ℝ) < 1 := by linarith
  have h2 : (-1:ℝ) < m := by linarith
  have h3 : m < 1 := by exact_mod_cast h1
  have h4 : -1 < m := by exact_mod_cast h2
  have hz : m = 0 := by omega
  simpa [hz] using he'

/-- Frequency coordinates are seven times their values in cycles per step. -/
def wave (f : Freq) (n : Site) : ℂ :=
  cis ((f.1 * n.1 + f.2.1 * n.2.1 + f.2.2 * n.2.2) / 7)

def charAt (a : Origin) : Site → ℂ := wave (base a.x, base a.y, base a.z)

theorem char_ne (a : Origin) (n : Site) : charAt a n ≠ 0 := cis_ne _

theorem char_add (a : Origin) (n m : Site) :
    charAt a (n+m) = charAt a n * charAt a m := by
  unfold charAt wave
  rw [← cis_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem separate (a b : Origin)
    (h : ∀ m : Site, Label m 0 → charAt a m = charAt b m) : a = b := by
  have he := h (7,0,0) ⟨1,by norm_num⟩
  have hf := h (-2,1,0) ⟨0,by norm_num⟩
  have hg := h (-3,0,1) ⟨0,by norm_num⟩
  norm_num [charAt, wave] at he hf hg
  have hx : base a.x = base b.x := by
    have hh := cis_separates he (by linarith [(origin_x a).2, (origin_x b).1])
      (by linarith [(origin_x b).2, (origin_x a).1])
    linarith
  have hy : base a.y = base b.y := by
    obtain ⟨ua,va⟩ := base_bounds a.y a.y7
    obtain ⟨ub,vb⟩ := base_bounds b.y b.y7
    have hh := cis_separates hf (by linarith) (by linarith)
    linarith
  have hz : base a.z = base b.z := by
    obtain ⟨ua,va⟩ := base_bounds a.z a.z7
    obtain ⟨ub,vb⟩ := base_bounds b.z b.z7
    have hh := cis_separates hg (by linarith) (by linarith)
    linarith
  have ex := axis_eq hx
  have ey := axis_eq hy
  have ez := axis_eq hz
  cases a; cases b
  simp_all

/-- Finite distinct lattice characters are independent on every coset. -/
theorem characters_independent (s : Finset Origin) (r : K) (w : Origin → ℂ)
    (h : ∀ n : Site, Label n r → ∑ a ∈ s, charAt a n * w a = 0) :
    ∀ a ∈ s, w a = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    have diff (m : Site) (hm : Label m 0) :
        ∀ b ∈ s, (charAt b m - charAt a m) * w b = 0 := by
      apply ih (fun b => (charAt b m - charAt a m) * w b)
      intro n hn
      have h1 := h (n+m) (hn.shift hm)
      have h2 := h n hn
      rw [Finset.sum_insert ha, char_add] at h1
      rw [Finset.sum_insert ha] at h2
      calc
        _ = (∑ b ∈ s, charAt b (n+m) * w b) - charAt a m * ∑ b ∈ s, charAt b n * w b := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro b _
          rw [char_add]
          ring
        _ = 0 := by linear_combination h1 - charAt a m * h2
    have hz : ∀ b ∈ s, w b = 0 := by
      intro b hb
      by_contra hne
      have e : b = a := separate b a (fun m hm =>
        sub_eq_zero.mp ((mul_eq_zero.mp (diff m hm b hb)).resolve_right hne))
      exact ha (e ▸ hb)
    have hv := h ((r.val : ℤ),0,0) ⟨0,by simp⟩
    rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun b hb => by rw [hz b hb, mul_zero]),
      add_zero] at hv
    have he := (mul_eq_zero.mp hv).resolve_left (char_ne a _)
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact he
    · exact hz b hb'

end
end SevenSites
