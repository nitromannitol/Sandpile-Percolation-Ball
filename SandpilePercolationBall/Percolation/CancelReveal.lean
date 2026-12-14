import SandpilePercolationBall.Percolation.Reveal
import SandpilePercolationBall.Percolation.BondSupplyCompact
import SandpilePercolationBall.Green.LocalGradientScale

/-!
# The reveal of Section 5 and the hypotheses of the estimate `(cancel)`

Section 5 of the proof, "The conditional estimate". Take a large integer `D`, a centre `o'`, a
deterministic set `A' ⊆ Q_{D²}(o')` and a direction `e`. The *candidate* bonds are the bonds
`(x, e)` with `x` in the mesh `A' ∩ d₀ ℤ^d`, `d₀ = ⌈D^{0.04}⌉`. All other bonds are revealed; a
candidate is retained when its endpoints are joined by an open path of length at most `B` avoiding
the candidates, and the others are revealed. This fixes the infinite cluster `V`. The retained
candidates with an endpoint outside `V` are revealed as well. The remaining bits, on
`RevealData.unrevealed`, are independent Bernoulli bits; the configuration `ω₀` is a completion of
the reveal (the *reference*), and `RevealData.completion x` is the completion with the bits `x`.

The estimate `(cancel)` bounds `condChar p ω₀ Π F` for `F = T ⟨f, v · Φ⟩` under three
hypotheses.

* `RevealData.Regular`: the regularity of the reference, a finite list of conditions on `ω₀` in
  the box `Q_{D² + 3 D}(o')`: the normalized Green function is symmetric with the asymptotics
  `(dg)` and all scales `s ≥ P_D = (log D)^{C_P}` are good at every site of `V` in the box;
  pre-good cubes of all large sizes and connectivity thresholds at most `P_D` at every site of the
  cube; and the supply of bonds: near every point of `Q_{2 D²}(o')`, within sup-distance
  `D^{0.16}`, and for every neighbourhood `U_a` of the supply data, an open mesh bond in `V` with
  a bypass of length at most `B` and lift increment in `U_a`.
* `RevealData.SignalWitness`: the display `(signal)` for a neutral pole `f` on `V` with potential
  `u = G f` on the reference: `Q_{D^{0.84}}(x_*) ⊆ A'`, `u` harmonic there, an open bond at `x_*`
  with drop at least `W / P_D`, and drops at most `P_D W` on the open bonds there and on all the
  unrevealed bonds.
* The band `D^{100 d} ≤ T W ≤ exp ((log D)^{1.9})`.

The supply data (`SupplyData`) are the output of step F4(b), `exists_supply_neighbourhoods`:
finitely many balls `U_a = B(ζ_a, r_a)` of lift increments, unit normals `n_a`, and a constant
`c > 0` such that `ξᵀ (I - d n nᵀ) ξ' > c` on `U_a` for `n` near `±n_a`, and such that for every
pair of unit vectors some `U_a` gives both pairings fixed signs and size at least `c`.

## Main definitions

* `SandpileBall.meshSpacing`, `SandpileBall.polylogThreshold`: `d₀ = ⌈D^{0.04}⌉`,
  `P_D = (log D)^{C_P}`.
* `SandpileBall.RevealData`, `RevealData.candidates`, `RevealData.unrevealed`,
  `RevealData.completion`: the reveal.
* `SandpileBall.SupplyData`: the neighbourhoods of the supply of bonds.
* `SandpileBall.RevealData.Regular`: the regularity of the reference.
* `SandpileBall.RevealData.SignalWitness`: the display `(signal)`.
* `SandpileBall.linearPhase`: `F = T ⟨f, v · Φ⟩`.
-/

open Filter Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The mesh spacing `d₀ = ⌈D^{0.04}⌉`. -/
noncomputable def meshSpacing (D : ℕ) : ℕ := ⌈(D : ℝ) ^ (0.04 : ℝ)⌉₊

/-- The polylogarithmic threshold `P_D = (log D)^{C_P}`. -/
noncomputable def polylogThreshold (CP : ℝ) (D : ℕ) : ℝ := Real.log D ^ CP

/-- The data of a reveal: the scale `D`, the centre `o'`, the set `A' ⊆ Q_{D²}(o')`, the
direction `dir` of the candidate bonds, the bypass length `B`, and a reference completion `ω₀`. -/
structure RevealData (d : ℕ) where
  /-- The scale. -/
  D : ℕ
  /-- The centre. -/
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

/-- **The supply data** of step F4(b): balls `U_a = B(ζ_a, r_a)`, `a < N`, of lift increments,
unit normals `n_a` and a constant `c > 0`, such that `ξᵀ (I - d n nᵀ) ξ' > c` for `ξ, ξ' ∈ U_a`
and `n` within `c` of `n_a` or `-n_a`, and such that for all unit vectors `v, w` some `U_a` gives
`⟪v, ·⟫` and `⟪w, ·⟫` fixed signs and absolute values at least `c`. -/
structure SupplyData (d : ℕ) where
  /-- The number of neighbourhoods. -/
  N : ℕ
  /-- The centres of the neighbourhoods. -/
  ζ : Fin N → Space d
  /-- The radii of the neighbourhoods. -/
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

/-- **The regularity of the reference.** With `P = (log D)^{C_P}` and the box
`Q = Q_{D² + 3 D}(o')` of the band regularity:
* `g` is the normalized Green function of `ω₀`, symmetric on `V`, and there are thresholds `T`
  with the asymptotics `(dg)` such that all scales `s ≥ P` are good at every site of `V ∩ Q`;
* every site of `Q` has pre-good cubes of all large sizes and connectivity threshold at most `P`;
* near every point `p` of `Q_{2 D²}(o')` and for every neighbourhood `U_a` of the supply data,
  there is a mesh site `x ∈ d₀ ℤ^d` with `|x - p|_∞ ≤ D^{0.16}` such that the bond `(x, dir)` is
  open, `x ∈ V`, the bond has a bypass of length at most `B`, and its lift increment lies in
  `U_a`. -/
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

/-- **The display `(signal)`.** For the potential `u = ∑_{y ∈ S} g(·, y) f y` of a neutral pole
`f` carried by `S ⊆ V`, with `P = (log D)^{C_P}` and the cube `Q = Q_{D^{0.84}}(x_*)`:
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

/-- The phase `F = T ⟨f, v · Φ⟩ = T ∑_{y ∈ S} f y ⟪v, Φ y⟫` of a pole `f` carried by `S`. -/
noncomputable def linearPhase (T : ℝ) (v : Space d) (S : Finset (Site d)) (f : Site d → ℝ)
    (Φ : Site d → Space d) : ℝ :=
  T * ∑ y ∈ S, f y * ⟪v, Φ y⟫

end SandpileBall
