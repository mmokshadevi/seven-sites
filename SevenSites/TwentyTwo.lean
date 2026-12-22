module

public import SevenSites.Coverage
public import SevenSites.Shift

/-!
# Twenty-two Cartesian readings on seven labels

Use the remainder of x + y + z modulo seven. Record heights everywhere,
all slopes on labels 0, 1, 4 and mixed second derivatives on labels 1, 4.
No diagonal second derivative is required.
-/

@[expose] public section

namespace SevenSites.Diagonal

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem complete_vector : complete vector = true := by decide +kernel

/-- Zero data for the proposed 22 readings. -/
structure ZeroSamples (F : Point → ℂ) : Prop where
  height : ∀ n : Site, F (atGrid n) = 0
  x : ∀ n : Site, ∀ r ∈ G, Label n r → D ex F (atGrid n) = 0
  y : ∀ n : Site, ∀ r ∈ G, Label n r → D ey F (atGrid n) = 0
  z : ∀ n : Site, ∀ r ∈ G, Label n r → D ez F (atGrid n) = 0
  xy : ∀ n : Site, ∀ r ∈ H, Label n r → D ex (D ey F) (atGrid n) = 0
  xz : ∀ n : Site, ∀ r ∈ H, Label n r → D ez (D ex F) (atGrid n) = 0
  yz : ∀ n : Site, ∀ r ∈ H, Label n r → D ey (D ez F) (atGrid n) = 0

def Vanishes (s : Finset Freq) (b : Freq → ℂ) (op : Sensor) (r : K) : Prop :=
  ∀ n : Site, Label n r → readings s b op n = 0

theorem normalized {s : Finset Freq} {b : Freq → ℂ} (h : ZeroSamples (field s b)) :
    (∀ r, Vanishes s b val0 r) ∧
    (∀ r ∈ G, Vanishes s b dx r ∧ Vanishes s b dy r ∧ Vanishes s b dz r) ∧
    (∀ r ∈ H, Vanishes s b dxy r ∧ Vanishes s b dzx r ∧ Vanishes s b dyz r) := by
  have hn : factor / 7 ≠ 0 := div_ne_zero factor_ne (by norm_num)
  have hn2 : (factor / 7)^2 ≠ 0 := pow_ne_zero _ hn
  refine ⟨?_,?_,?_⟩
  · intro _ n _
    rw [← value_read]
    exact h.height n
  · intro r hr
    refine ⟨?_,?_,?_⟩
    · intro n hl
      have hh := h.x n r hr hl
      rw [slope_read s b n ex dx (by intro f; simp [applyAt,dx,stretch,dot3,ex])] at hh
      exact (mul_eq_zero.mp hh).resolve_left hn
    · intro n hl
      have hh := h.y n r hr hl
      rw [slope_read s b n ey dy (by intro f; simp [applyAt,dy,stretch,dot3,ey])] at hh
      exact (mul_eq_zero.mp hh).resolve_left hn
    · intro n hl
      have hh := h.z n r hr hl
      rw [slope_read s b n ez dz (by intro f; simp [applyAt,dz,stretch,dot3,ez])] at hh
      exact (mul_eq_zero.mp hh).resolve_left hn
  · intro r hr
    refine ⟨?_,?_,?_⟩
    · intro n hl
      have hh := h.xy n r hr hl
      rw [curve_read s b n ex ey dxy (by intro f; simp [applyAt,dxy,stretch,dot3,ex,ey]; ring)] at hh
      exact (mul_eq_zero.mp hh).resolve_left hn2
    · intro n hl
      have hh := h.xz n r hr hl
      rw [curve_read s b n ez ex dzx (by intro f; simp [applyAt,dzx,stretch,dot3,ez,ex]; ring)] at hh
      exact (mul_eq_zero.mp hh).resolve_left hn2
    · intro n hl
      have hh := h.yz n r hr hl
      rw [curve_read s b n ey ez dyz (by intro f; simp [applyAt,dyz,stretch,dot3,ey,ez]; ring)] at hh
      exact (mul_eq_zero.mp hh).resolve_left hn2

/-- Main 22-reading theorem. No assumptions about rationality, common
periods or separation of the real frequencies occur in this statement. -/
theorem twenty_two (s : Finset Freq) (b : Freq → ℂ)
    (hin : ∀ f ∈ s, f.1^2 + f.2.1^2 + f.2.2^2 < 3/4)
    (h : ZeroSamples (field s b)) :
    ∀ f ∈ s, b f = 0 := by
  obtain ⟨height,grad,curv⟩ := normalized h
  intro f hf
  obtain ⟨a,T,hz,hbound,hfit,hpos,hinj,he⟩ :=
    indexed vector complete_vector (by decide) s f hf hin
  have rows : LocalData (fun op r => obs T vector (b ∘ position vector a) r (originOp a op)) := by
    constructor
    · exact fun r => group_row hpos hinj he _ _ (height r)
    · exact fun r hr => group_row hpos hinj he _ _ (grad r hr).1
    · exact fun r hr => group_row hpos hinj he _ _ (grad r hr).2.1
    · exact fun r hr => group_row hpos hinj he _ _ (grad r hr).2.2
    · exact fun r hr => group_row hpos hinj he _ _ (curv r hr).1
    · exact fun r hr => group_row hpos hinj he _ _ (curv r hr).2.1
    · exact fun r hr => group_row hpos hinj he _ _ (curv r hr).2.2
  have hzero := finite_certificate T _ hfit hz hbound (b ∘ position vector a) (shifted rows)
  have hmem := self_mem hf
  rw [← he] at hmem
  obtain ⟨i,hi,hf'⟩ := Finset.mem_image.mp hmem
  rw [← hf']
  exact hzero i hi

end SevenSites.Diagonal
