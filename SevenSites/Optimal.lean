module

public import SevenSites.Index

/-!
# No index-seven direction permits fewer than twenty-two repeated rows

The input linear map is arbitrary on the space of witness coefficients.
Each period translation multiplies every witness wave by the same scalar.
The spectrum, distinctness, phase relation, and nonzero field are checked
for every nonzero generator triple.
-/

@[expose] public section

namespace SevenSites.Periods
noncomputable section

def period (g : Gen) (n : Site) : Prop :=
  ∃ k : ℤ, (g.1.val:ℤ)*n.1 + (g.2.1.val:ℤ)*n.2.1 + (g.2.2.val:ℤ)*n.2.2 = 7*k

def divide (v : Site) : Freq := (v.1/28, v.2.1/28, v.2.2/28)

theorem divide_inj : Function.Injective divide := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  simpa [divide] using h

theorem in_ball {g : Gen} {v : Site} (h : v ∈ points g) : Ball (divide v) := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
  have hh : score (raw g t) < 588 := (Finset.mem_filter.mp ht).2
  have hu : (score (raw g t) : ℝ) < 588 := by exact_mod_cast hh
  unfold score at hu
  push_cast at hu
  unfold Ball divide
  linarith

private theorem component_eq (s : ℤ) (g k : K) (i : Bool) :
    ∃ b : ℤ, (component s g k i : ℝ) = s + 4*(g.val:ℝ)*k.val - 28*b := by
  let a := s + 4*(g.val : ℤ)*k.val
  have h : (component s g k i : ℤ) = s + 4*(g.val:ℤ)*k.val -
      28*(a/28 + if i then 1 else 0) := by
    have hu := Int.emod_add_mul_ediv a 28
    unfold component
    unfold a at *
    split <;> omega
  exact ⟨a/28 + if i then 1 else 0, by exact_mod_cast h⟩

theorem common_phase {g : Gen} {v : Site} (hv : v ∈ points g) (n : Site) (hn : period g n) :
    cis (dot3 (divide v) (atGrid n)) = cis (dot3 (divide (start g)) (atGrid n)) := by
  obtain ⟨k,hk⟩ := hn
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨u,hx⟩ := component_eq (start g).1 g.1 t.1 t.2.1
  obtain ⟨v,hy⟩ := component_eq (start g).2.1 g.2.1 t.1 t.2.2.1
  obtain ⟨w,hz⟩ := component_eq (start g).2.2 g.2.2 t.1 t.2.2.2
  let z : ℤ := t.1.val*k - u*n.1 - v*n.2.1 - w*n.2.2
  have he : (g.1.val:ℝ)*n.1 + (g.2.1.val:ℝ)*n.2.1 + (g.2.2.val:ℝ)*n.2.2 = 7*(k:ℝ) := by
    exact_mod_cast hk
  conv_rhs => rw [← mul_one (cis _), ← cis_int z, ← cis_add]
  congr 1
  simp only [dot3,divide,atGrid,raw,hx,hy,hz]
  unfold z
  push_cast
  linear_combination ((t.1.val:ℝ)/7) * he

abbrev Coeff (g : Gen) := (↥(points g)) → ℂ

def synth {g : Gen} (b : Coeff g) (x : Point) : ℂ :=
  ∑ t : ↥(points g), b t * cis (dot3 (divide t.val) x)

def translate {g : Gen} (b : Coeff g) (n : Site) : Coeff g :=
  fun t => cis (dot3 (divide t.val) (atGrid n)) * b t

theorem synthesis_translation {g : Gen} (b : Coeff g) (n : Site) (x : Point) :
    synth (translate b n) x = synth b (x + atGrid n) := by
  unfold synth
  apply Finset.sum_congr rfl
  intro t _
  have he : dot3 (divide t.val) (x + atGrid n) =
      dot3 (divide t.val) x + dot3 (divide t.val) (atGrid n) := by
    simp only [dot3,Prod.fst_add,Prod.snd_add]
    ring
  rw [he,cis_add,translate]
  ring

theorem synth_nonzero {g : Gen} {b : Coeff g} (hb : b ≠ 0) : synth b ≠ 0 := by
  classical
  intro he
  let f (t : ↥(points g)) := divide t.val
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (divide_inj h)
  let s := Finset.univ.image f
  let c := Function.extend f b (fun _ => 0)
  have hc : ∀ t, c (f t) = b t := hi.extend_apply b _
  have hu : field s c = synth b := by
    funext x
    unfold field s
    rw [Finset.sum_image hi.injOn]
    simp only [hc,synth,f]
  have hel : ∀ y ∈ s, Ball y := by
    intro y hy
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact in_ball t.property
  have hz : ZeroSamples (field s c) squares := by
    rw [hu,he]
    constructor <;> intros <;> simp [D]
  apply hb
  funext t
  exact (hc t).symm.trans (seven_sites s c hel hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem index_seven_lower (g : Gen) (hg : g ≠ (0,0,0)) {m : ℕ} (hm : m < 22)
    (L : Coeff g →ₗ[ℂ] (Fin m → ℂ)) :
    ∃ b : Coeff g, synth b ≠ 0 ∧ ∀ n : Site, period g n → L (translate b n) = 0 := by
  have he : L.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Coeff,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using
      lt_of_lt_of_le hm (obstruction g hg)
  obtain ⟨b,hb,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  refine ⟨b,synth_nonzero hne, ?_⟩
  intro n hn
  have hh : translate b n = cis (dot3 (divide (start g)) (atGrid n)) • b := by
    funext t
    rw [translate,common_phase t.property n hn]
    rfl
  rw [hh,map_smul,LinearMap.mem_ker.mp hb,smul_zero]

end
end SevenSites.Periods
