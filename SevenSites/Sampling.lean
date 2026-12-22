module

public import SevenSites.Calculus

/-!
# Seven sites, twenty-five readings

The main theorem `SevenSites.seven_sites` uses frequencies in cycles per
grid step. It starts with a finite sum of complex exponentials and uses
ordinary directional derivatives of the resulting function on ℝ³.
-/

@[expose] public section

namespace SevenSites
noncomputable section

/-- Zero height everywhere, zero gradient on A, and zero symmetric Hessian
on label zero. The definition of Label is x + 2y + 3z congruent to r mod 7. -/
structure ZeroSamples (F : Point → ℂ) (A : Finset K) : Prop where
  height : ∀ n : Site, F (atGrid n) = 0
  x : ∀ n : Site, ∀ r ∈ A, Label n r → D ex F (atGrid n) = 0
  y : ∀ n : Site, ∀ r ∈ A, Label n r → D ey F (atGrid n) = 0
  z : ∀ n : Site, ∀ r ∈ A, Label n r → D ez F (atGrid n) = 0
  xx : ∀ n : Site, Label n 0 → D ex (D ex F) (atGrid n) = 0
  yy : ∀ n : Site, Label n 0 → D ey (D ey F) (atGrid n) = 0
  zz : ∀ n : Site, Label n 0 → D ez (D ez F) (atGrid n) = 0
  xy : ∀ n : Site, Label n 0 → D ex (D ey F) (atGrid n) = 0
  yz : ∀ n : Site, Label n 0 → D ey (D ez F) (atGrid n) = 0
  zx : ∀ n : Site, Label n 0 → D ez (D ex F) (atGrid n) = 0

theorem to_readings (s : Finset Freq) (b : Freq → ℂ) (A : Finset K)
    (h : ZeroSamples (field s b) A) : Observed (readings s b) A := by
  have hn : factor / 7 ≠ 0 := div_ne_zero factor_ne (by norm_num)
  have hn2 : (factor / 7)^2 ≠ 0 := pow_ne_zero _ hn
  constructor
  · intro n _ _
    rw [← value_read]
    exact h.height n
  · intro n r hr hl
    have hh := h.x n r hr hl
    rw [slope_read s b n ex dx (by intro f; simp [applyAt,dx,stretch,dot3,ex])] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn
  · intro n r hr hl
    have hh := h.y n r hr hl
    rw [slope_read s b n ey dy (by intro f; simp [applyAt,dy,stretch,dot3,ey])] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn
  · intro n r hr hl
    have hh := h.z n r hr hl
    rw [slope_read s b n ez dz (by intro f; simp [applyAt,dz,stretch,dot3,ez])] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn
  · intro n hl
    have hh := h.xx n hl
    rw [curve_read s b n ex ex dxx (by intro f; simp [applyAt,dxx,stretch,dot3,ex]; ring)] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn2
  · intro n hl
    have hh := h.yy n hl
    rw [curve_read s b n ey ey dyy (by intro f; simp [applyAt,dyy,stretch,dot3,ey]; ring)] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn2
  · intro n hl
    have hh := h.zz n hl
    rw [curve_read s b n ez ez dzz (by intro f; simp [applyAt,dzz,stretch,dot3,ez]; ring)] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn2
  · intro n hl
    have hh := h.xy n hl
    rw [curve_read s b n ex ey dxy (by intro f; simp [applyAt,dxy,stretch,dot3,ex,ey]; ring)] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn2
  · intro n hl
    have hh := h.yz n hl
    rw [curve_read s b n ey ez dyz (by intro f; simp [applyAt,dyz,stretch,dot3,ey,ez]; ring)] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn2
  · intro n hl
    have hh := h.zx n hl
    rw [curve_read s b n ez ex dzx (by intro f; simp [applyAt,dzx,stretch,dot3,ez,ex]; ring)] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn2

/-- Any four or more gradient labels including the Hessian label work. -/
theorem arbitrary_labels (s : Finset Freq) (b : Freq → ℂ) (A : Finset K)
    (h0 : 0 ∈ A) (hn : 4 ≤ A.card)
    (hin : ∀ f ∈ s, Ball f) (h : ZeroSamples (field s b) A) :
    ∀ f ∈ s, b f = 0 := by
  have hr := to_readings s b A h
  rw [← rescale] at hr
  have h7 : ∀ f ∈ s.image stretch, InBall f := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact stretch_ball (hin g hg)
  intro f hf
  have hzero := spectrum_unique _ _ A h0 hn h7 hr (stretch f) (Finset.mem_image_of_mem _ hf)
  simpa only [shrink_stretch] using hzero

/-- Main finite-sum result in physical units. Apply it to a difference
of two signals to obtain uniqueness from the prescribed readings. -/
theorem seven_sites (s : Finset Freq) (b : Freq → ℂ)
    (hin : ∀ f ∈ s, f.1^2 + f.2.1^2 + f.2.2^2 < 3/4)
    (h : ZeroSamples (field s b) {0, 1, 2, 4}) :
    ∀ f ∈ s, b f = 0 :=
  arbitrary_labels s b squares (by decide) (by decide) hin h

end
end SevenSites
