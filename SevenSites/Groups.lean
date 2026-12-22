module

public import SevenSites.Coordinates

/-!
# Grouping an arbitrary finite spectrum by its phase on the period lattice

No common denominator of the frequencies is assumed.
-/

@[expose] public section

namespace SevenSites.Diagonal
open Finset
open scoped Classical

noncomputable def cohort (s : Finset Freq) (f : Freq) := s.filter (Same f)

theorem mem_cohort {f g : Freq} {s : Finset Freq} :
    g ∈ cohort s f ↔ g ∈ s ∧ Same f g := mem_filter

theorem self_mem {f : Freq} {s : Finset Freq} (h : f ∈ s) : f ∈ cohort s f :=
  mem_cohort.mpr ⟨h,fun _ _ => rfl⟩

/-- Eliminate a frequency outside the required class by a translated difference. -/
theorem isolate (s : Finset Freq) (f : Freq) (r : K) (w : Freq → ℂ)
    (h : ∀ n : Site, Label n r → ∑ g ∈ s, w g * phase g n = 0) :
    ∀ n : Site, Label n r → ∑ g ∈ cohort s f, w g * phase g n = 0 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases ha : ∀ g ∈ s, Same f g
    · have he : cohort s f = s := filter_true_of_mem ha
      rw [he]
      exact h
    obtain ⟨g,hg,hn⟩ := Classical.not_forall.mp ha |>.imp fun _ h' =>
      Classical.not_imp.mp h'
    unfold Same at hn
    obtain ⟨m,hm,hd⟩ := Classical.not_forall.mp hn |>.imp fun _ h' =>
      Classical.not_imp.mp h'
    let d (u : Freq) := (phase u m - phase g m) * w u
    have hu (n : Site) (h0 : Label n r) : ∑ v ∈ s.erase g, d v * phase v n = 0 := by
      have h1 := h (n+m) (h0.shift hm)
      have h2 := h n h0
      calc
        _ = ∑ v ∈ s, d v * phase v n := by
          apply sum_subset (erase_subset _ _)
          intro v hv hne
          have he : v = g := by
            by_contra ht
            exact hne (mem_erase.mpr ⟨ht,hv⟩)
          simp [he,d]
        _ = (∑ v ∈ s, w v * phase v (n+m)) - phase g m * ∑ v ∈ s, w v * phase v n := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply sum_congr rfl
          intro v _
          rw [phase_add]
          unfold d
          ring
        _ = 0 := by rw [h1,h2,mul_zero,sub_zero]
    intro n h0
    have h3 := ih (s.erase g) (erase_ssubset hg) d hu n h0
    have he : cohort (s.erase g) f = cohort s f := by
      ext v
      simp only [mem_cohort,mem_erase]
      constructor
      · exact fun h => ⟨h.1.2,h.2⟩
      · exact fun h => ⟨⟨fun e => hn (e ▸ h.2),h.1⟩,h.2⟩
    rw [he] at h3
    have hz : (phase f m - phase g m) * ∑ u ∈ cohort s f, w u * phase u n = 0 := by
      rw [Finset.mul_sum]
      apply Eq.trans _ h3
      apply sum_congr rfl
      intro u hv
      unfold d
      rw [(mem_cohort.mp hv).2 m hm,mul_assoc]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hd)

noncomputable def position (q : ℕ → V) (f : Freq) (i : ℕ) := move f (q i)

theorem indexed (q : ℕ → V) (hq : complete q = true) (h0 : q 0 = (0,0,0))
    (s : Finset Freq) (f : Freq) (hf : f ∈ s) (hin : ∀ g ∈ s, Ball g) :
    ∃ (a : Freq) (T : Finset ℕ), 0 ∈ T ∧ (∀ i ∈ T, i < 82) ∧
      Fits q T (originScaled a) ∧ (∀ i ∈ T, Possible (q i)) ∧
      Set.InjOn (position q a) ↑T ∧ T.image (position q a) = cohort s f := by
  let G := cohort s f
  obtain ⟨a,ha,hkey⟩ := exists_min_image G key ⟨f,self_mem hf⟩
  have ha0 := hin a (mem_cohort.mp ha).1
  have same (g : Freq) (hg : g ∈ G) : Same a g :=
    fun m hm => ((mem_cohort.mp ha).2 m hm).symm.trans ((mem_cohort.mp hg).2 m hm)
  have he (g : ↥G) : ∃ i : ℕ, i < 82 ∧ position q a i = g.val ∧
      Possible (q i) ∧ (g.val = a → i = 0) := by
    by_cases hg : g.val = a
    · refine ⟨0, by decide, ?_, ?_, fun _ => rfl⟩
      · simp [hg,position,h0,move]
      · rw [h0]; decide
    obtain ⟨v,hv,hr⟩ := (same _ g.property).displacement
    have hp := displacement_bound ha0 (v := v) (hr.symm ▸ hin _ (mem_cohort.mp g.property).1)
      (by rw [hr]; exact hkey g.val g.property) hv
    obtain ⟨i,hi,hu⟩ := table_covers hq hp
    exact ⟨i,hi,by unfold position; rw [hu,hr],hu.symm ▸ hp,fun h => (hg h).elim⟩
  choose enc hs using he
  let T := G.attach.image enc
  have ht (i : ℕ) (hi : i ∈ T) : ∃ g : ↥G, enc g = i := by
    obtain ⟨g,_,h⟩ := mem_image.mp hi
    exact ⟨g,h⟩
  refine ⟨a,T,?_,?_,?_,?_,?_,?_⟩
  · have hh := (hs ⟨a,ha⟩).2.2.2 rfl
    exact mem_image.mpr ⟨⟨a,ha⟩,mem_attach _ _,hh⟩
  · intro i hi
    obtain ⟨g,rfl⟩ := ht i hi
    exact (hs g).1
  · intro i hi
    obtain ⟨g,rfl⟩ := ht i hi
    apply fits_of_ball
    change Ball (position q a (enc g))
    rw [(hs g).2.1]
    exact hin _ (mem_cohort.mp g.property).1
  · intro i hi
    obtain ⟨g,rfl⟩ := ht i hi
    exact (hs g).2.2.1
  · intro i hi j hj hij
    obtain ⟨g,rfl⟩ := ht i hi
    obtain ⟨u,rfl⟩ := ht j hj
    rw [(hs g).2.1,(hs u).2.1] at hij
    exact congrArg enc (Subtype.ext hij)
  · ext g
    constructor
    · intro hg
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      obtain ⟨u,rfl⟩ := ht i hi
      rw [(hs u).2.1]
      exact u.property
    · intro hg
      let g' : ↥G := ⟨g,hg⟩
      exact mem_image.mpr ⟨enc g',mem_image_of_mem _ (mem_attach _ _),(hs g').2.1⟩

end SevenSites.Diagonal
