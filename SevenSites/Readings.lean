module

public import SevenSites.Folding

/-!
# The sampling rule for an arbitrary finite collection of orbits

Sensors below are the constant, linear and quadratic Fourier multipliers.
-/

@[expose] public section

namespace SevenSites
noncomputable section

def val0 : Sensor := fun _ _ _ => 1
def dx : Sensor := fun x _ _ => x
def dy : Sensor := fun _ y _ => y
def dz : Sensor := fun _ _ z => z
def dxx : Sensor := fun x _ _ => (x : ℂ)^2
def dyy : Sensor := fun _ y _ => (y : ℂ)^2
def dzz : Sensor := fun _ _ z => (z : ℂ)^2
def dxy : Sensor := fun x y _ => (x : ℂ)*y
def dyz : Sensor := fun _ y z => (y : ℂ)*z
def dzx : Sensor := fun x _ z => (z : ℂ)*x

/-- The actual observation schedule on sites of the infinite grid.
A multiplier is zero where its corresponding derivative is zero. -/
structure Observed (read : Sensor → Site → ℂ) (A : Finset K) : Prop where
  height : ∀ n r, Label n r → read val0 n = 0
  x : ∀ n r, r ∈ A → Label n r → read dx n = 0
  y : ∀ n r, r ∈ A → Label n r → read dy n = 0
  z : ∀ n r, r ∈ A → Label n r → read dz n = 0
  xx : ∀ n, Label n 0 → read dxx n = 0
  yy : ∀ n, Label n 0 → read dyy n = 0
  zz : ∀ n, Label n 0 → read dzz n = 0
  xy : ∀ n, Label n 0 → read dxy n = 0
  yz : ∀ n, Label n 0 → read dyz n = 0
  zx : ∀ n, Label n 0 → read dzx n = 0

private theorem moment_val0 (a : Origin) (p : Block) :
    moment a p val0 = fun k => mass (p k) := by
  funext k
  simp only [moment, val0, mass, side, edge, weigh]
  simp

private theorem moment_dx (a : Origin) (p : Block) :
    moment a p dx = slope p a.x 1 := by
  funext k
  simp only [moment, dx, slope, first, mass, side, edge, weigh]
  simp [coord]
  ring

private theorem moment_dy (a : Origin) (p : Block) :
    moment a p dy = slope (turn p) a.y 2 := by
  funext k
  simp only [moment, dy, slope, first, turn, rot, mass, side, edge, weigh]
  simp [coord]
  ring

private theorem moment_dz (a : Origin) (p : Block) :
    moment a p dz = slope (turn (turn p)) a.z 3 := by
  funext k
  simp only [moment, dz, slope, first, turn, rot, mass, side, edge, weigh]
  simp [coord]
  ring

private theorem moment_dxx (a : Origin) (p : Block) :
    moment a p dxx = fun k => pure2 (p k) (pos a.x 1 k) := by
  funext k
  simp only [moment, dxx, pure2, mass, side, edge, weigh]
  simp [coord]
  ring

private theorem moment_dyy (a : Origin) (p : Block) :
    moment a p dyy = fun k => pure2 (turn p k) (pos a.y 2 k) := by
  funext k
  simp only [moment, dyy, pure2, turn, rot, mass, side, edge, weigh]
  simp [coord]
  ring

private theorem moment_dzz (a : Origin) (p : Block) :
    moment a p dzz = fun k => pure2 (turn (turn p) k) (pos a.z 3 k) := by
  funext k
  simp only [moment, dzz, pure2, turn, rot, mass, side, edge, weigh]
  simp [coord]
  ring

private theorem moment_dxy (a : Origin) (p : Block) :
    moment a p dxy = cross p a.x a.y 1 2 := by
  funext k
  simp only [moment, dxy, cross, mixed, mass, side, edge, weigh]
  simp [coord]
  ring

private theorem moment_dyz (a : Origin) (p : Block) :
    moment a p dyz = cross (turn p) a.y a.z 2 3 := by
  funext k
  simp only [moment, dyz, cross, mixed, turn, rot, mass, side, edge, weigh]
  simp [coord]
  ring

private theorem moment_dzx (a : Origin) (p : Block) :
    moment a p dzx = cross (turn (turn p)) a.z a.x 3 1 := by
  funext k
  simp only [moment, dzx, cross, mixed, turn, rot, mass, side, edge, weigh]
  simp [coord]
  ring

/-- The physical layout gives exactly the rows assumed by the block theorem. -/
theorem orbit_equations {s : Finset Origin} {p : Origin → Block} {A : Finset K}
    (h : Observed (sample s p) A) {a : Origin} (ha : a ∈ s) :
    ZeroData (p a) a.x a.y a.z A := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro r
    simpa only [moment_val0] using
      rows_of_samples s p val0 r (fun n => h.height n r) a ha
  · intro r hr
    simpa only [moment_dx] using
      rows_of_samples s p dx r (fun n => h.x n r hr) a ha
  · simpa only [moment_dxx] using
      rows_of_samples s p dxx 0 h.xx a ha
  · intro r hr
    simpa only [moment_dy] using
      rows_of_samples s p dy r (fun n => h.y n r hr) a ha
  · simpa only [moment_dyy] using
      rows_of_samples s p dyy 0 h.yy a ha
  · intro r hr
    simpa only [moment_dz] using
      rows_of_samples s p dz r (fun n => h.z n r hr) a ha
  · simpa only [moment_dzz] using
      rows_of_samples s p dzz 0 h.zz a ha
  · simpa only [moment_dxy] using
      rows_of_samples s p dxy 0 h.xy a ha
  · simpa only [moment_dyz] using
      rows_of_samples s p dyz 0 h.yz a ha
  · simpa only [moment_dzx] using
      rows_of_samples s p dzx 0 h.zx a ha

theorem finite_orbits (s : Finset Origin) (p : Origin → Block) (A : Finset K)
    (h0 : 0 ∈ A) (hn : 4 ≤ A.card)
    (hin : ∀ a ∈ s, Inside (p a) a.x a.y a.z 1 2 3)
    (h : Observed (sample s p) A) :
    ∀ a ∈ s, ∀ k i j m, p a k i j m = 0 := by
  intro a ha
  exact block_unique a.x a.y a.z (p a) A h0 hn (hin a ha) (orbit_equations h ha)

end
end SevenSites
