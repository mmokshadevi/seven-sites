module

public import SevenSites.Catalog

/-!
# Certificates excluding a small group of frequencies

If four points are all in an open ball of radius R, the weighted sum of
squared pair distances is strictly smaller than R² times the square of
the sum of the weights. This follows by discarding a squared norm.
Repeated points are allowed. The center is arbitrary and real.
-/

@[expose] public section

namespace SevenSites.Diagonal

def sqSep (p q : V) : ℤ :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2

noncomputable def rad (v : V) (x : Point) : ℝ :=
  (v.1+x.1)^2+(v.2.1+x.2.1)^2+(v.2.2+x.2.2)^2

def Fits (q : ℕ → V) (S : Finset ℕ) (x : Point) : Prop :=
  ∀ i ∈ S, 4 * rad (q i) x < 147

def energy (a b c d : ℤ) (i j k l : V) : ℤ :=
  a*b*sqSep i j + a*c*sqSep i k + a*d*sqSep i l +
  b*c*sqSep j k + b*d*sqSep j l + c*d*sqSep k l

private theorem variance (a b c d : ℝ) (u v w y : ℝ) (x : ℝ) :
    a*b*(u-v)^2 + a*c*(u-w)^2 + a*d*(u-y)^2 +
    b*c*(v-w)^2 + b*d*(v-y)^2 + c*d*(w-y)^2 ≤
    (a+b+c+d)*(a*(u+x)^2+b*(v+x)^2+c*(w+x)^2+d*(y+x)^2) := by
  apply sub_nonneg.mp
  convert sq_nonneg (a*(u+x)+b*(v+x)+c*(w+x)+d*(y+x)) using 1
  ring

theorem energy_bound (a b c d : ℤ) (i j k l : V) (x : Point) :
    (energy a b c d i j k l : ℝ) ≤
    ((a:ℝ)+b+c+d)*(a*rad i x+b*rad j x+c*rad k x+d*rad l x) := by
  have h1 := variance a b c d i.1 j.1 k.1 l.1 x.1
  have h2 := variance a b c d i.2.1 j.2.1 k.2.1 l.2.1 x.2.1
  have h3 := variance a b c d i.2.2 j.2.2 k.2.2 l.2.2 x.2.2
  unfold energy sqSep rad
  push_cast
  linarith only [h1,h2,h3]

theorem strict_bound {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {i j k l : V} {x : Point} (hi : 4*rad i x < 147) (hj : 4*rad j x < 147)
    (hk : 4*rad k x < 147) (hl : 4*rad l x < 147) :
    4 * energy a b c d i j k l < 147 * (a+b+c+d)^2 := by
  have h : 4*((a:ℝ)*rad i x + b*rad j x + c*rad k x + d*rad l x) <
      147*((a:ℝ)+b+c+d) := by
    linarith only [mul_lt_mul_of_pos_left hi (show 0 < (a:ℝ) by exact_mod_cast ha),
      mul_lt_mul_of_pos_left hj (show 0 < (b:ℝ) by exact_mod_cast hb),
      mul_lt_mul_of_pos_left hk (show 0 < (c:ℝ) by exact_mod_cast hc),
      mul_lt_mul_of_pos_left hl (show 0 < (d:ℝ) by exact_mod_cast hd)]
  have hw := mul_lt_mul_of_pos_left h (show 0 < (a:ℝ)+b+c+d by positivity)
  have he : 4*(energy a b c d i j k l : ℝ) < 147*((a:ℝ)+b+c+d)^2 := by
    linarith only [hw,energy_bound a b c d i j k l x]
  exact_mod_cast he

structure Ban where
  drop : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Required (S : Finset ℕ) (M : ℕ) : Prop :=
  ∀ i, M.testBit i = true → i ∈ S

def Ban.valid (t : Ban) (q : ℕ → V) (M : ℕ) : Bool :=
  let v := energy t.a t.b t.c t.d (q t.drop) (q t.j) (q t.k) (q t.l)
  M.testBit t.j && M.testBit t.k && M.testBit t.l &&
    decide (0 < t.a ∧ 0 < t.b ∧ 0 < t.c ∧ 0 < t.d ∧ 147*(t.a+t.b+t.c+t.d)^2 ≤ 4*v)

theorem Ban.absent {t : Ban} {q : ℕ → V} {M : ℕ} {S : Finset ℕ} {x : Point}
    (h : t.valid q M = true) (hr : Required S M) (hf : Fits q S x) :
    t.drop ∉ S := by
  simp only [Ban.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj,hk⟩,hl⟩,ha,hb,hc,hd,hv⟩ := h
  intro hi
  exact (not_lt.mpr hv) (strict_bound ha hb hc hd (hf _ hi) (hf _ (hr _ hj))
    (hf _ (hr _ hk)) (hf _ (hr _ hl)))

end SevenSites.Diagonal
