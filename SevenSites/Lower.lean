module

public import SevenSites.Sampling

/-!
# Sharpness for repeated linear readings on the stated period lattice

The witness waves have a common character under every period translation.
A measurement on their span is an arbitrary linear map on the coefficients.
Repeating the measurement at translated sites only rescales its output.
-/

@[expose] public section

namespace SevenSites
noncomputable section

abbrev W := ↥witness
def anchor : Origin := ⟨center 0,center 3,center 4,rfl,by decide,by decide⟩

def sharpFreq (t : W) : Freq := shrink (decode (anchor,t.val))

theorem sharp_ball (t : W) : Ball (sharpFreq t) := by
  have hh : InBall (decode (anchor,t.val)) := witness_inside t.val t.property
  unfold Ball sharpFreq shrink
  unfold InBall at hh
  linarith

private theorem coord_eq {x y : ℝ} (hx : 0 ≤ x ∧ x < 7) (hy : 0 ≤ y ∧ y < 7)
    {i j : Bool} (he : coord x i = coord y j) : x = y ∧ i = j := by
  cases i <;> cases j <;> simp [coord] at he ⊢ <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem same_column {a : Origin} {k l : K} {i j m u v w : Bool}
    (h : freq a k i j m = freq a l u v w) : (k,i,j,m) = (l,u,v,w) := by
  obtain ⟨hx,hyz⟩ := Prod.mk.inj h
  obtain ⟨hy,hz⟩ := Prod.mk.inj hyz
  obtain ⟨ex,hi⟩ := coord_eq (pos_bounds a.x 1 k) (pos_bounds a.x 1 l) hx
  obtain ⟨_,hj⟩ := coord_eq (pos_bounds a.y 2 k) (pos_bounds a.y 2 l) hy
  obtain ⟨_,hm⟩ := coord_eq (pos_bounds a.z 3 k) (pos_bounds a.z 3 l) hz
  unfold pos at ex
  have he : slot a.x 1 k = slot a.x 1 l := by exact_mod_cast add_right_cancel ex
  have hk := slot_injective a.x (g := 1) (inv := 1) (by decide) he
  rw [hi,hj,hm,hk]

theorem sharp_injective : Function.Injective sharpFreq := by
  intro t u he
  have hinj : Function.Injective shrink := by
    apply Function.LeftInverse.injective (g := stretch)
    intro f
    rcases f with ⟨x,y,z⟩
    simp [shrink,stretch]
    constructor
    · ring
    constructor <;> ring
  exact Subtype.ext (same_column (a := anchor) (hinj he))

theorem sharp_phase (t : W) (n : Site) (hn : Label n 0) :
    cis (dot3 (sharpFreq t) (atGrid n)) = charAt anchor n := by
  have h := wave_on_label anchor t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2 n 0 hn
  simp only [Fin.val_zero, zero_mul, pow_zero, mul_one] at h
  have hre (f : Freq) : cis (dot3 (shrink f) (atGrid n)) = wave f n := by
    unfold dot3 shrink atGrid wave
    congr 1
    ring
  exact (hre _).trans h

def witnessField (b : W → ℂ) (x : Point) : ℂ :=
  ∑ t : W, b t * cis (dot3 (sharpFreq t) x)

def translateCoeffs (b : W → ℂ) (n : Site) (t : W) : ℂ :=
  cis (dot3 (sharpFreq t) (atGrid n)) * b t

theorem translate_field (b : W → ℂ) (n : Site) (x : Point) :
    witnessField (translateCoeffs b n) x = witnessField b (x + atGrid n) := by
  unfold witnessField
  apply Finset.sum_congr rfl
  intro t _
  have he : dot3 (sharpFreq t) (x + atGrid n) =
      dot3 (sharpFreq t) x + dot3 (sharpFreq t) (atGrid n) := by
    simp only [dot3,Prod.fst_add,Prod.snd_add]
    ring
  rw [he,cis_add,translateCoeffs]
  ring

theorem witness_nonzero {b : W → ℂ} (hb : b ≠ 0) : witnessField b ≠ 0 := by
  classical
  intro he
  let s := Finset.univ.image sharpFreq
  let c := Function.extend sharpFreq b (fun _ => 0)
  have hc : ∀ t : W, c (sharpFreq t) = b t := sharp_injective.extend_apply b _
  have hg : field s c = witnessField b := by
    funext x
    unfold field s
    rw [Finset.sum_image sharp_injective.injOn]
    simp only [hc,witnessField]
  have hel : ∀ f ∈ s, Ball f := by
    intro f hf
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hf
    exact sharp_ball t
  have hz : ZeroSamples (field s c) squares := by
    rw [hg,he]
    constructor <;> intros <;> simp [D]
  apply hb
  funext t
  exact (hc t).symm.trans (seven_sites s c hel hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

/-- For any fixed list of fewer than 25 linear functionals on the witness
space there is a nonzero field annihilated by all their lattice translates. -/
theorem sharp_lower {n : ℕ} (hn : n < 25) (L : (W → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    ∃ b : W → ℂ, witnessField b ≠ 0 ∧
      ∀ m : Site, Label m 0 → L (translateCoeffs b m) = 0 := by
  obtain ⟨b,hb,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (too_few hn L)
  refine ⟨b,witness_nonzero hne, ?_⟩
  intro m hm
  have he : translateCoeffs b m = charAt anchor m • b := by
    funext t
    rw [translateCoeffs, sharp_phase t m hm]
    rfl
  rw [he, map_smul, LinearMap.mem_ker.mp hb, smul_zero]

end
end SevenSites
