import SandpilePercolationBall.Percolation.Reveal
import SandpilePercolationBall.Percolation.BondSupplyCompact
import SandpilePercolationBall.Green.LocalGradientScale

/-!
# The reveal and the hypotheses of the cancellation estimate

Take a large integer `D`, a center `o'`, a deterministic set `A' ⊆ Q_{D²}(o')` and a direction `e`.
The *candidate* bonds are the bonds `(x, e)` with `x` in the mesh `A' ∩ d₀ ℤ^d`,
`d₀ = ⌈D^{0.04}⌉`. All other bonds are revealed. A candidate is retained when its endpoints are
joined by an open path of length at most `B` that avoids the candidates, and the other candidates
are revealed. This fixes the infinite cluster `V`. The retained candidates with an endpoint
outside `V` are revealed as well. The remaining bonds are the unrevealed bonds
(`RevealData.unrevealed`), whose states are independent Bernoulli bits. The configuration `ω₀` is
the *reference*, and `RevealData.completion x` is the configuration with the bits `x`.

The cancellation estimate, compare Lemma 8.8, bounds `condChar p ω₀ Π F` for
`F = T ⟨f, v · Φ⟩` under three hypotheses.

* `RevealData.Regular`: the regularity of the reference, a list of conditions on `ω₀` in the box
  `Q_{D² + 3 D}(o')`. The Green function normalized at infinity is symmetric and satisfies (2.4),
  all scales `s ≥ P_D = (log D)^{C_P}` are good at every vertex of `V` in the box, the cubes of all
  large sizes are pre-good and the connectivity thresholds are at most `P_D` at every vertex of the
  box. Near every point of `Q_{2 D²}(o')`, within sup-distance `D^{0.16}`, and for every
  neighborhood `U_a` of the supply data, there is an open mesh bond in `V` with a bypass of length
  at most `B` and drop in `U_a`.
* `RevealData.SignalWitness`: a bond with a large drop. For a neutral charge `f` on `V` with
  potential `u = G f` on the reference, `Q_{D^{0.84}}(x_*) ⊆ A'`, `u` is harmonic there, an open
  bond at `x_*` has drop at least `W / P_D`, and the drops are at most `P_D W` on the open bonds
  there and on all the unrevealed bonds. Compare (8.6).
* The range `D^{100 d} ≤ T W ≤ exp ((log D)^{1.9})` of the frequency `T` times the size `W` of
  the drop.

The supply data `SupplyData` are of the kind provided by Lemma 8.2: finitely many balls
`U_a = B(ζ_a, r_a)` of drops of the harmonic coordinates, unit normals `n_a`, and a constant
`c > 0` such that the pair form `ξᵀ (I - d n nᵀ) ξ' > c` of (7.2) on `U_a` for `n` near `±n_a`, and
such that for every pair of unit vectors some `U_a` gives both pairings fixed signs and size at
least `c`.
-/

open Filter Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The mesh spacing `d₀ = ⌈D^{0.04}⌉`. -/
noncomputable def meshSpacing (D : ℕ) : ℕ := ⌈(D : ℝ) ^ (0.04 : ℝ)⌉₊

/-- The polylogarithmic threshold `P_D = (log D)^{C_P}`. -/
noncomputable def polylogThreshold (CP : ℝ) (D : ℕ) : ℝ := Real.log D ^ CP

/-- The data of a reveal: the scale `D`, the center `o'`, the set `A' ⊆ Q_{D²}(o')`, the
direction `dir` of the candidate bonds, the bypass length `B`, and a reference completion `ω₀`. -/
structure RevealData (d : ℕ) where
  /-- The scale. -/
  D : ℕ
  /-- The center. -/
  o' : Site d
  /-- The set carrying the candidates. -/
  A' : Finset (Site d)
  subset_cube : ∀ x ∈ A', x ∈ latticeCube o' (D ^ 2)
  /-- The direction of the candidate bonds. -/
  dir : Fin d
  /-- The length of the bypasses. -/
  B : ℕ
  /-- The reference completion. -/
  ω₀ : Config d

namespace RevealData

variable (rd : RevealData d)

open Classical in
/-- The mesh `A' ∩ d₀ ℤ^d`. -/
noncomputable def meshSites : Finset (Site d) :=
  rd.A'.filter fun x => ∀ i, (meshSpacing rd.D : ℤ) ∣ x i

/-- The candidate bonds `(x, dir)`, `x ∈ A' ∩ d₀ ℤ^d`. -/
noncomputable def candidates : Finset (Bond d) :=
  rd.meshSites.image fun x => (x, rd.dir)

/-- The unrevealed bonds: the retained candidates in the infinite cluster. -/
noncomputable def unrevealed : Finset (Bond d) :=
  retainedBondsInCluster rd.candidates rd.B rd.ω₀

/-- The completion of the reveal with the unrevealed bits `x`. -/
noncomputable def completion (x : rd.unrevealed → Bool) : Config d :=
  overwrite rd.ω₀ rd.unrevealed x

end RevealData

/-- **The supply data**: balls `U_a = B(ζ_a, r_a)`, `a < N`, of drops of the harmonic
coordinates, unit normals `n_a` and a constant `c > 0`, such that `ξᵀ (I - d n nᵀ) ξ' > c` for
`ξ, ξ' ∈ U_a` and `n` within `c` of `n_a` or `-n_a`, and such that for all unit vectors `v, w` some
`U_a` gives `⟪v, ·⟫` and `⟪w, ·⟫` fixed signs and absolute values at least `c`. -/
structure SupplyData (d : ℕ) where
  /-- The number of neighborhoods. -/
  N : ℕ
  /-- The centers of the neighborhoods. -/
  ζ : Fin N → Space d
  /-- The radii of the neighborhoods. -/
  r : Fin N → ℝ
  /-- The chosen normals. -/
  n₀ : Fin N → Space d
  /-- The constant. -/
  c : ℝ
  c_pos : 0 < c
  norm_n₀ : ∀ a, ‖n₀ a‖ = 1
  pairForm_gt : ∀ a, ∀ ξ ∈ ball (ζ a) (r a), ∀ ξ' ∈ ball (ζ a) (r a), ∀ n : Space d,
    (dist n (n₀ a) < c ∨ dist n (-n₀ a) < c) → c < pairForm ξ ξ' n
  fixedSign : ∀ v w : Space d, ‖v‖ = 1 → ‖w‖ = 1 → ∃ a,
    ((∀ ξ ∈ ball (ζ a) (r a), c ≤ ⟪v, ξ⟫) ∨ (∀ ξ ∈ ball (ζ a) (r a), ⟪v, ξ⟫ ≤ -c)) ∧
      ((∀ ξ ∈ ball (ζ a) (r a), c ≤ ⟪w, ξ⟫) ∨ (∀ ξ ∈ ball (ζ a) (r a), ⟪w, ξ⟫ ≤ -c))

namespace RevealData

variable (rd : RevealData d)

/-- **The regularity of the reference.** With `P = (log D)^{C_P}` and `Q = Q_{D² + 3 D}(o')`:
* `g` is the Green function of `ω₀` normalized at infinity, symmetric on `V`, and there are
  thresholds `T` with the estimate (2.4) such that all scales `s ≥ P` are good at every vertex of
  `V ∩ Q`;
* every vertex of `Q` has pre-good cubes of all large sizes and connectivity threshold at most `P`;
* near every point `p` of `Q_{2 D²}(o')` and for every neighborhood `U_a` of the supply data,
  there is a mesh vertex `x ∈ d₀ ℤ^d` with `|x - p|_∞ ≤ D^{0.16}` such that the bond `(x, dir)` is
  open, `x ∈ V`, the bond has a bypass of length at most `B`, and its drop lies in `U_a`. -/
structure Regular (sd : SupplyData d) (g : Site d → Site d → ℝ) (a θ C₀ Cg CP : ℝ) : Prop where
  normalized : IsNormalizedGreenFunction d a rd.ω₀ g
  symm : ∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x
  green : ∃ T : Site d → ℝ, HasGreenAsymptotics d a Cg rd.ω₀ g T ∧
    ∀ z ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D), z ∈ infiniteCluster rd.ω₀ →
      ∀ s ≥ polylogThreshold CP rd.D, IsGoodScale rd.ω₀ θ C₀ T z s
  preGood : ∀ z ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D), ∀ᶠ N in atTop, IsPreGoodCube rd.ω₀ z N
  connThreshold_le : ∀ z ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D),
    (connThreshold rd.ω₀ z : ℝ) ≤ polylogThreshold CP rd.D
  supply : ∀ (b : Fin sd.N) (p : Space d), (∀ i, |p i - rd.o' i| ≤ 2 * (rd.D : ℝ) ^ 2) →
    ∃ x : Site d, (∀ i, |(x i : ℝ) - p i| ≤ (rd.D : ℝ) ^ (0.16 : ℝ)) ∧
      (∀ i, (meshSpacing rd.D : ℤ) ∣ x i) ∧ rd.ω₀ (x, rd.dir) = true ∧
      x ∈ infiniteCluster rd.ω₀ ∧ HasBypass rd.ω₀ (x, rd.dir) rd.B ∧
      liftDrop rd.ω₀ (x, rd.dir) ∈ ball (sd.ζ b) (sd.r b)

/-- **A bond with a large drop.** For the potential `u = ∑_{y ∈ S} g(·, y) f y` of a neutral
charge `f` carried by `S ⊆ V`, with `P = (log D)^{C_P}` and the cube `Q = Q_{D^{0.84}}(x_*)`:
`x_* ∈ V`, `Q ⊆ A'`, `u` is harmonic on `V ∩ Q`, some open bond `(x_*, i)` with `x_* + eᵢ ∈ V`
has `|D u| ≥ W / P`, and `|D u| ≤ P W` on the open bonds with both endpoints in `Q` and on all
the unrevealed bonds, `W > 0`. -/
structure SignalWitness (CP : ℝ) (g : Site d → Site d → ℝ) (S : Finset (Site d))
    (f : Site d → ℝ) (W : ℝ) (xs : Site d) : Prop where
  pos : 0 < W
  subset : ∀ y ∈ S, y ∈ infiniteCluster rd.ω₀
  neutral : ∑ y ∈ S, f y = 0
  mem : xs ∈ infiniteCluster rd.ω₀
  cube_subset : ∀ z ∈ latticeCube xs ⌈(rd.D : ℝ) ^ (0.84 : ℝ)⌉₊, z ∈ rd.A'
  harmonic : ∀ z ∈ latticeCube xs ⌈(rd.D : ℝ) ^ (0.84 : ℝ)⌉₊, z ∈ infiniteCluster rd.ω₀ →
    laplacian rd.ω₀ (fun z => ∑ y ∈ S, g z y * f y) z = 0
  witness : ∃ i : Fin d, rd.ω₀ (xs, i) = true ∧ xs + unitVec i ∈ infiniteCluster rd.ω₀ ∧
    W / polylogThreshold CP rd.D ≤ |bondDiff (fun z => ∑ y ∈ S, g z y * f y) (xs, i)|
  drop_le_open : ∀ e : Bond d, rd.ω₀ e = true →
    e.1 ∈ latticeCube xs ⌈(rd.D : ℝ) ^ (0.84 : ℝ)⌉₊ →
    e.1 + unitVec e.2 ∈ latticeCube xs ⌈(rd.D : ℝ) ^ (0.84 : ℝ)⌉₊ →
    |bondDiff (fun z => ∑ y ∈ S, g z y * f y) e| ≤ polylogThreshold CP rd.D * W
  drop_le_unrevealed : ∀ e ∈ rd.unrevealed,
    |bondDiff (fun z => ∑ y ∈ S, g z y * f y) e| ≤ polylogThreshold CP rd.D * W

end RevealData

/-- The real number `F = T ⟨f, v · Φ⟩ = T ∑_{y ∈ S} f y ⟪v, Φ y⟫` for a charge `f` carried by
`S`. -/
noncomputable def linearPhase (T : ℝ) (v : Space d) (S : Finset (Site d)) (f : Site d → ℝ)
    (Φ : Site d → Space d) : ℝ :=
  T * ∑ y ∈ S, f y * ⟪v, Φ y⟫

end SandpileBall
