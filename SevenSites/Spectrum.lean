module

public import SevenSites.Readings
public import SevenSites.Tight

/-!
# No assumption about how the input spectrum is organized

Start with any finite set of real frequency triples in the ball. We index
each of them by an orbit, an integer slot and three Booleans. A right
inverse to the decoding map is sufficient. The encoder then cannot put
two distinct frequencies in the same column.
-/

@[expose] public section

namespace SevenSites
noncomputable section
open Finset

def InBall (f : Freq) := 4 * (f.1^2 + f.2.1^2 + f.2.2^2) < 147

def readSpectrum (s : Finset Freq) (b : Freq → ℂ) (op : Sensor) (n : Site) : ℂ :=
  ∑ f ∈ s, applyAt op f * b f * wave f n

abbrev Address := Origin × Column

def decode (u : Address) : Freq :=
  freq u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

private theorem split_one {x : ℝ} (h : x^2 < 49) :
    ∃ (k : K) (d : ℝ) (i : Bool), 0 ≤ d ∧ d < 1 ∧ coord (k.val + d) i = x := by
  have hh : ∃ (y : ℝ) (i : Bool), 0 ≤ y ∧ y < 7 ∧ coord y i = x := by
    by_cases hx : 0 ≤ x
    · exact ⟨x, false, hx, by nlinarith, rfl⟩
    · exact ⟨x+7, true, by nlinarith, by linarith, by simp [coord]⟩
  obtain ⟨y,i,hy,hu,hc⟩ := hh
  have hl := Nat.floor_le hy
  have ht := Nat.lt_floor_add_one y
  have hk : ⌊y⌋₊ < 7 := by
    have hh : (⌊y⌋₊ : ℝ) < 7 := lt_of_le_of_lt hl hu
    exact_mod_cast hh
  refine ⟨⟨⌊y⌋₊, hk⟩, y - ⌊y⌋₊, i, sub_nonneg.mpr hl, by linarith, ?_⟩
  simpa only [add_sub_cancel] using hc

/-- Every real frequency strictly inside the ball has at least one address. -/
theorem encode_exists {f : Freq} (h : InBall f) : ∃ t : Address, decode t = f := by
  rcases f with ⟨x,y,z⟩
  change 4*(x^2 + y^2 + z^2) < 147 at h
  obtain ⟨k,d,i,hd,hd',hx⟩ := split_one (x := x) (by nlinarith [sq_nonneg y,sq_nonneg z])
  obtain ⟨l,e,j,he,he',hy⟩ := split_one (x := y) (by nlinarith [sq_nonneg x,sq_nonneg z])
  obtain ⟨n,f,m,hf,hf',hz⟩ := split_one (x := z) (by nlinarith [sq_nonneg x,sq_nonneg y])
  let a : Axis := ⟨0,d,hd,hd'⟩
  let b : Axis := ⟨(l.val+14-2*k.val)%7,e,he,he'⟩
  let c : Axis := ⟨(n.val+21-3*k.val)%7,f,hf,hf'⟩
  let u : Origin := ⟨a,b,c,rfl,Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  have sa : slot a 1 k = k.val := by simp [a,slot,Nat.mod_eq_of_lt k.isLt]
  have sb : slot b 2 k = l.val := by simp only [slot,b]; omega
  have sc : slot c 3 k = n.val := by simp only [slot,c]; omega
  refine ⟨(u,k,i,j,m), ?_⟩
  change (coord (pos a 1 k) i,coord (pos b 2 k) j,coord (pos c 3 k) m) = (x,y,z)
  unfold pos
  rw [sa,sb,sc]
  exact Prod.ext hx (Prod.ext hy hz)

private theorem group_spectrum (s : Finset Freq) (b : Freq → ℂ)
    (hin : ∀ f ∈ s, InBall f) :
    ∃ (S : Finset Origin) (p : Origin → Block),
      (∀ a ∈ S, Inside (p a) a.x a.y a.z 1 2 3) ∧
      readSpectrum s b = sample S p ∧
      ((∀ a ∈ S, ∀ k i j m, p a k i j m = 0) → ∀ f ∈ s, b f = 0) := by
  classical
  have rep (f : ↥s) : ∃ t : Address, decode t = f.val := encode_exists (hin _ f.property)
  let enc (f : ↥s) := Classical.choose (rep f)
  have he (f : ↥s) : decode (enc f) = f.val := Classical.choose_spec (rep f)
  have inj : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    rw [← he f, ← he g, h]
  let T := s.attach.image enc
  let S := T.image Prod.fst
  let p : Origin → Block := fun a k i j m =>
    if (a,k,i,j,m) ∈ T then b (decode (a,k,i,j,m)) else 0
  have inside (t : Address) (ht : t ∈ T) : InBall (decode t) := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp ht
    rw [he]
    exact hin f.val f.property
  refine ⟨S, p, ?_, ?_, ?_⟩
  · intro a _ k i j m h
    by_cases ht : (a,k,i,j,m) ∈ T
    · exact inside (a,k,i,j,m) ht
    · exact False.elim (h (ite_eq_right ht))
  · funext op n
    let F (t : Address) :=
      applyAt op (decode t) * p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 * wave (decode t) n
    have sub : T ⊆ S ×ˢ (univ : Finset Column) :=
      fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht, mem_univ _⟩
    calc
      readSpectrum s b op n = ∑ t ∈ T, F t := by
        unfold T
        rw [sum_image inj.injOn]
        unfold readSpectrum
        rw [← sum_attach]
        apply sum_congr rfl
        intro f hf
        have hmem : enc f ∈ T := mem_image_of_mem _ hf
        change _ = applyAt op (decode (enc f)) *
          (if enc f ∈ T then b (decode (enc f)) else 0) * wave (decode (enc f)) n
        rw [ite_eq_left hmem,he]
      _ = ∑ t ∈ S ×ˢ (univ : Finset Column), F t := by
        apply sum_subset sub
        rintro ⟨a,k,i,j,m⟩ _ ht
        simp only [F,p,ite_eq_right ht,mul_zero,zero_mul]
      _ = sample S p op n := by
        rw [sum_product]
        simp only [Fintype.sum_prod_type, F, sample, decode]
  · intro hp f hf
    let t := enc ⟨f,hf⟩
    have ht : t ∈ T := mem_image_of_mem _ (mem_attach _ _)
    have ht' : t.1 ∈ S := mem_image_of_mem _ ht
    have hh := hp t.1 ht' t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
    change (if t ∈ T then b (decode t) else 0) = 0 at hh
    rw [ite_eq_left ht] at hh
    have he' : decode t = f := he ⟨f,hf⟩
    rwa [he'] at hh

/-- Any finite real spectrum in the open ball, with complex coefficients.
The sensor values are their normalized Fourier sums at actual integer sites. -/
theorem spectrum_unique (s : Finset Freq) (b : Freq → ℂ) (A : Finset K)
    (h0 : 0 ∈ A) (hn : 4 ≤ A.card)
    (hin : ∀ f ∈ s, InBall f) (h : Observed (readSpectrum s b) A) :
    ∀ f ∈ s, b f = 0 := by
  obtain ⟨S,p,hS,he,hp⟩ := group_spectrum s b hin
  rw [he] at h
  exact hp (finite_orbits S p A h0 hn hS h)

end
end SevenSites
