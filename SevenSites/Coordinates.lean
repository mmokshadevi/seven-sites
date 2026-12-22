module

public import SevenSites.CaseTree

/-!
# An exact finite universe for one diagonal-lattice orbit

Take an occupied frequency f of minimum key. A second frequency g with
the same character on the period lattice differs by v/7, where v is an
integer triple with all three coordinates congruent modulo seven.
Its squared length is less than 147 and its key is nonnegative.
-/

@[expose] public section

namespace SevenSites.Diagonal

def Label (n : Site) (r : K) : Prop :=
  ∃ t : ℤ, n.1 + n.2.1 + n.2.2 = r.val + 7*t

theorem Label.shift {n m : Site} {r : K} (hn : Label n r) (hm : Label m 0) :
    Label (n+m) r := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hm
  refine ⟨i+j, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add]
  norm_num at hj
  omega

noncomputable def phase (f : Freq) (n : Site) : ℂ := cis (dot3 f (atGrid n))

theorem phase_add (f : Freq) (n m : Site) :
    phase f (n+m) = phase f n * phase f m := by
  unfold phase dot3 atGrid
  rw [← cis_add]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

def Same (f g : Freq) : Prop :=
  ∀ n : Site, Label n 0 → phase f n = phase g n

noncomputable def key (f : Freq) : ℝ := 10000*f.1 + 100*f.2.1 + f.2.2

noncomputable def move (f : Freq) (v : V) : Freq :=
  (f.1+v.1/7, f.2.1+v.2.1/7, f.2.2+v.2.2/7)

def Congruent (v : V) : Prop := (v.2.1-v.1)%7 = 0 ∧ (v.2.2-v.1)%7 = 0

def Possible (v : V) : Prop :=
  0 ≤ 10000*v.1+100*v.2.1+v.2.2 ∧ Congruent v ∧
  v.1^2 + v.2.1^2 + v.2.2^2 < 147

instance (v : V) : Decidable (Possible v) := by
  unfold Possible Congruent
  infer_instance

private theorem phase_int {f g : Freq} {n : Site} (h : phase f n = phase g n) :
    ∃ t : ℤ, dot3 g (atGrid n) = dot3 f (atGrid n) + t := by
  obtain ⟨t,ht⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.symm
  refine ⟨t,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_add, Complex.ofReal_intCast]
  rw [← add_mul] at ht
  exact mul_right_cancel₀ factor_ne ht

theorem Same.displacement {f g : Freq} (h : Same f g) :
    ∃ v : V, Congruent v ∧ move f v = g := by
  obtain ⟨u,hx⟩ := phase_int (h (7,0,0) ⟨1,by norm_num⟩)
  obtain ⟨v,hy⟩ := phase_int (h (-1,1,0) ⟨0,by norm_num⟩)
  obtain ⟨w,hz⟩ := phase_int (h (-1,0,1) ⟨0,by norm_num⟩)
  norm_num [dot3,atGrid] at hx hy hz
  refine ⟨(u,u+7*v,u+7*w), ?_, ?_⟩
  · simp only [Congruent]
    constructor <;> omega
  · apply Prod.ext
    · simp only [move]; linarith
    · apply Prod.ext <;> simp only [move] <;> push_cast <;> linarith

theorem displacement_bound {f : Freq} {v : V} (hf : Ball f) (hg : Ball (move f v))
    (hk : key f ≤ key (move f v)) (hc : Congruent v) : Possible v := by
  refine ⟨?_, hc, ?_⟩
  · have hh : (0:ℝ) ≤ 10000*(v.1:ℝ)+100*v.2.1+v.2.2 := by
      unfold key move at hk
      linarith
    exact_mod_cast hh
  · have hh : (v.1:ℝ)^2 + (v.2.1:ℝ)^2 + (v.2.2:ℝ)^2 < 147 := by
      unfold Ball at hf hg
      unfold move at hg
      linarith only [hf,hg,sq_nonneg (14*f.1+(v.1:ℝ)),
        sq_nonneg (14*f.2.1+(v.2.1:ℝ)),sq_nonneg (14*f.2.2+(v.2.2:ℝ))]
    exact_mod_cast hh

/-- Bounded integer enumeration. The test only decides a finite proposition. -/
def complete (q : ℕ → V) : Bool :=
  (List.range 13).all fun i => (List.range 25).all fun j => (List.range 25).all fun k =>
    let v : V := (i, (j:ℤ)-12, (k:ℤ)-12)
    if Possible v then (List.range 82).any (fun n => q n == v) else true

theorem table_covers {q : ℕ → V} (h : complete q = true) {v : V} (hp : Possible v) :
    ∃ n : ℕ, n < 82 ∧ q n = v := by
  rcases v with ⟨x,y,z⟩
  change 0 ≤ 10000*x + 100*y + z ∧ _ ∧ x^2+y^2+z^2 < 147 at hp
  have small (a : ℤ) (ha : a^2 < 147) : -12 ≤ a ∧ a ≤ 12 := by
    constructor <;> by_contra! hh
    · have h1 : a ≤ -13 := by omega
      nlinarith
    · have h1 : a ≥ 13 := by omega
      nlinarith
  obtain ⟨hx,hx'⟩ := small x (by linarith [hp.2.2,sq_nonneg y,sq_nonneg z])
  obtain ⟨hy,hy'⟩ := small y (by linarith [hp.2.2,sq_nonneg x,sq_nonneg z])
  obtain ⟨hz,hz'⟩ := small z (by linarith [hp.2.2,sq_nonneg x,sq_nonneg y])
  have hx0 : 0 ≤ x := by omega
  unfold complete at h
  have hi := List.all_eq_true.mp h x.toNat (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hi (y+12).toNat (List.mem_range.mpr (by omega))
  have hk := List.all_eq_true.mp hj (z+12).toNat (List.mem_range.mpr (by omega))
  have ux : (x.toNat:ℤ) = x := by omega
  have uy : ((y+12).toNat:ℤ)-12 = y := by omega
  have uz : ((z+12).toNat:ℤ)-12 = z := by omega
  simp only [ux,uy,uz,ite_eq_left (show Possible (x,y,z) from hp),List.any_eq_true,
    List.mem_range,beq_iff_eq] at hk
  exact hk

noncomputable def originScaled (f : Freq) : Point := (7*f.1,7*f.2.1,7*f.2.2)

theorem fits_of_ball {f : Freq} {v : V} (h : Ball (move f v)) :
    4 * rad v (originScaled f) < 147 := by
  unfold Ball move at h
  unfold rad originScaled
  linarith

end SevenSites.Diagonal
