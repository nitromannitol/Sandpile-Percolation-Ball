import SandpilePercolationBall.Percolation.PatternTest
import SandpilePercolationBall.Percolation.DensityAt
import SandpilePercolationBall.Green.Asymptotics

/-!
# Regular tiles: the tile tests

Fix exponents `B ∈ ℕ` and `μ > 0` (in the manuscript `B = 100 (d + 1)` and `μ` small), a
conductivity `a`, a constant `C_g` and random scales `M(y)` for the Green function estimate `(dg)`,
and a density `θ` with a constant `C₀` for the density estimate (ii). For a scale `s ∈ ℕ` and a
center `c`, a *good completion* is a configuration `ω'` such that

* a Green function of the infinite cluster of `ω'` normalized at infinity exists, and every such
  Green function satisfies `(dg)` with constant `C_g` beyond the thresholds `max (M(y), 1)`;
* for every center, all large cubes are pre-good;
* at every site `y` of the cube `Q_{2 s^B}(c)`, the Green scale `M(y)` and the connectivity
  threshold `T(y)` are at most `s^μ`, and the density estimate holds at `y` at every scale
  `t ≥ s^μ` (tests supported in the scaled ball of radius `10`).

The *tile test* at scale `s` asks that the pattern of the configuration in the cube `Q_{4 s^B}(c)`
(bonds, and local labels on `Q_{2 s^B}(c)`) admits a good completion, also after closing any
single bond, and that the labels at the sizes `4 s^B` and `4 (2s)^B` agree on `Q_{2 s^B}(c)`. It
is determined by the bonds of `bondsNear c (4 (2s)^B)`, hence it is an event. A tile of side `l`
and center `c` is *regular* when the tile tests pass at all the scales `s_j = 2^j l`, `j ≥ 0`.

On a regular tile the labels are consistent to infinity: at every level `j`, the local labels at
the size `4 s_j^B` are the memberships in the infinite cluster on `Q_{2 s_j^B}(c)`, and every
good completion of the test at level `j` has the same infinite cluster as the configuration on
`Q_{2 s_j^B}(c)`.

## Main definitions

* `TileParams d`: the parameters `a, C_g, M, θ, C₀, B, μ`.
* `GoodCompletion P s c ω'`: `ω'` is a good completion at scale `s` about `c`.
* `tileTest P s c ω`: the tile test at scale `s` about `c`.
* `IsRegularTile P l c ω`: the tile tests pass at all scales `2^j l`.

## Main statements

* `dependsOn_tileTest`, `measurableSet_tileTest`: locality and measurability.
* `IsRegularTile.localLabel_iff_mem_infiniteCluster_scale`,
  `IsRegularTile.localLabel_iff_mem_infiniteCluster`: true labels on regular tiles.
* `IsRegularTile.mem_infiniteCluster_iff_of_localLabel_iff`,
  `IsRegularTile.exists_goodCompletion`: completions see the infinite cluster.
-/

open MeasureTheory Filter

namespace SandpileBall

variable {d : ℕ}

/-- The parameters of the tile tests: the conductivity `a`, the constant `C_g` and the random
scales `M(y)` of the Green function estimate `(dg)`, the density `θ` and the constant `C₀` of the
density estimate, and the exponents `B` (radii `s^B`) and `μ` (thresholds `s^μ`). -/
structure TileParams (d : ℕ) where
  /-- The conductivity normalizing the Green functions. -/
  a : ℝ
  /-- The constant of `(dg)`. -/
  Cg : ℝ
  /-- The random scales of `(dg)`. -/
  M : Site d → Config d → ℝ
  /-- The density of the infinite cluster. -/
  θ : ℝ
  /-- The constant of the density estimate. -/
  C₀ : ℝ
  /-- The exponent of the radii `s^B`. -/
  B : ℕ
  /-- The exponent of the thresholds `s^μ`. -/
  μ : ℝ

/-- A *good completion* at scale `s` about the center `c`: a normalized Green function exists and
every normalized Green function satisfies `(dg)` with constant `C_g` beyond the thresholds
`max (M(y), 1)`; for every center all large cubes are pre-good; and at every site `y` of the cube
of center `c` and size `2 s^B`, `M(y) ≤ s^μ`, the connectivity threshold is at most `s^μ`, and the
density estimate holds at every scale `t ≥ s^μ`. -/
def GoodCompletion (P : TileParams d) (s : ℕ) (c : Site d) (ω : Config d) : Prop :=
  (∃ g, IsNormalizedGreenFunction d P.a ω g) ∧
    (∀ g, IsNormalizedGreenFunction d P.a ω g →
      HasGreenAsymptotics d P.a P.Cg ω g fun y => max (P.M y ω) 1) ∧
    (∀ z, ∀ᶠ N in atTop, IsPreGoodCube ω z N) ∧
    ∀ y ∈ latticeCube c (2 * s ^ P.B), P.M y ω ≤ (s : ℝ) ^ P.μ ∧
      (connThreshold ω y : ℝ) ≤ (s : ℝ) ^ P.μ ∧
      ∀ t ≥ (s : ℝ) ^ P.μ, HasDensityAt ω P.θ 10 P.C₀ y t

/-- The *tile test* at scale `s` about the center `c`: the pattern test for good completions at
scale `s`, with inner size `2 s^B` and size `4 s^B`, passes for `ω` and after closing any single
bond, and the labels at the sizes `4 s^B` and `4 (2s)^B` agree on the cube of size `2 s^B`. -/
def tileTest (P : TileParams d) (s : ℕ) (c : Site d) (ω : Config d) : Prop :=
  patternTestWithDeletions {ω' | GoodCompletion P s c ω'} c (2 * s ^ P.B) (4 * s ^ P.B) ω ∧
    labelsAgree c (2 * s ^ P.B) (4 * s ^ P.B) (4 * (2 * s) ^ P.B) ω

/-- A tile of side `l` and center `c` is *regular* when the tile tests pass at all the scales
`2^j l`. -/
def IsRegularTile (P : TileParams d) (l : ℕ) (c : Site d) (ω : Config d) : Prop :=
  ∀ j : ℕ, tileTest P (2 ^ j * l) c ω

/-! ### Locality -/

/-- **Locality.** The tile test at scale `s` about `c` only depends on the bonds of
`bondsNear c (4 (2s)^B)`. -/
theorem dependsOn_tileTest (P : TileParams d) (s : ℕ) (c : Site d) :
    DependsOn (tileTest P s c) (bondsNear c ((4 * (2 * s) ^ P.B : ℕ) : ℝ)) := by
  intro ω ω' h
  have hle : 4 * s ^ P.B ≤ 4 * (2 * s) ^ P.B :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)
  have h' : ∀ b ∈ bondsNear c ((4 * s ^ P.B : ℕ) : ℝ), ω b = ω' b :=
    fun b hb => h b (bondsNear_mono (by exact_mod_cast hle) hb)
  exact propext (and_congr (dependsOn_patternTestWithDeletions _ c _ _ h').to_iff
    (dependsOn_labelsAgree c _ hle h).to_iff)

/-- The tile test is an event. -/
theorem measurableSet_tileTest (P : TileParams d) (s : ℕ) (c : Site d) :
    MeasurableSet {ω | tileTest P s c ω} :=
  measurableSet_of_local (finite_bondsNear_natCast c _) fun _ _ h =>
    (dependsOn_tileTest P s c h).to_iff

/-! ### True labels on regular tiles -/

/-- Agreement of labels on a cube passes to smaller cubes. -/
theorem labelsAgree.mono {c : Site d} {r r' R R' : ℕ} {ω : Config d}
    (h : labelsAgree c r' R R' ω) (hr : r ≤ r') : labelsAgree c r R R' ω :=
  fun x hx => h x (latticeCube_mono hr hx)

lemma two_mul_two_pow_mul (j l : ℕ) : 2 * (2 ^ j * l) = 2 ^ (j + 1) * l := by ring

/-- The scales `2^j l` increase with `j`. -/
lemma two_pow_mul_le_two_pow_mul (l : ℕ) {j k : ℕ} (h : j ≤ k) : 2 ^ j * l ≤ 2 ^ k * l :=
  Nat.mul_le_mul_right l (Nat.pow_le_pow_right (by norm_num) h)

namespace IsRegularTile

variable {P : TileParams d} {l : ℕ} {c : Site d} {ω : Config d}

/-- **True labels on a regular tile.** On a regular tile with `l, B > 0`, at every level `j`, the
local labels at the cube of size `4 s_j^B`, `s_j = 2^j l`, are the memberships in the infinite
cluster on the cube of size `2 s_j^B`. -/
theorem localLabel_iff_mem_infiniteCluster_scale (h : IsRegularTile P l c ω) (hl : 0 < l)
    (hB : 0 < P.B) (j : ℕ) {x : Site d} (hx : x ∈ latticeCube c (2 * (2 ^ j * l) ^ P.B)) :
    localLabel ω c (4 * (2 ^ j * l) ^ P.B) x ↔ x ∈ infiniteCluster ω := by
  refine localLabel_iff_mem_infiniteCluster_of_labelsAgree
    (R := fun k => 4 * (2 ^ (j + k) * l) ^ P.B) (fun N => ⟨N, ?_⟩) (fun k => ?_) hx
  · calc N ≤ 2 ^ N := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (j + N) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ (j + N) * l := Nat.le_mul_of_pos_right _ hl
      _ ≤ (2 ^ (j + N) * l) ^ P.B := Nat.le_self_pow hB.ne' _
      _ ≤ 4 * (2 ^ (j + N) * l) ^ P.B := Nat.le_mul_of_pos_left _ (by norm_num)
  · have h₁ := (h (j + k)).2
    rw [two_mul_two_pow_mul] at h₁
    exact h₁.mono (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (two_pow_mul_le_two_pow_mul l (by omega)) _))

/-- **True labels on a regular tile.** On a regular tile with `l, B > 0`, the local labels at the
cube of size `4 l^B` are the memberships in the infinite cluster on the cube of size `2 l^B`. -/
theorem localLabel_iff_mem_infiniteCluster (h : IsRegularTile P l c ω) (hl : 0 < l)
    (hB : 0 < P.B) {x : Site d} (hx : x ∈ latticeCube c (2 * l ^ P.B)) :
    localLabel ω c (4 * l ^ P.B) x ↔ x ∈ infiniteCluster ω := by
  have := h.localLabel_iff_mem_infiniteCluster_scale hl hB 0 (x := x)
  simp only [pow_zero, one_mul] at this
  exact this hx

/-- **Completions on a regular tile.** On a regular tile with `l, B > 0`, a configuration whose
infinite cluster meets the cube of size `2 s_j^B`, `s_j = 2^j l`, in the sites labelled at the
size `4 s_j^B` (as every good completion of the tile test at level `j`) has the same infinite
cluster as `ω` on this cube. -/
theorem mem_infiniteCluster_iff_of_localLabel_iff (h : IsRegularTile P l c ω) (hl : 0 < l)
    (hB : 0 < P.B) (j : ℕ) {ω' : Config d}
    (hlab : ∀ x ∈ latticeCube c (2 * (2 ^ j * l) ^ P.B),
      (localLabel ω c (4 * (2 ^ j * l) ^ P.B) x ↔ x ∈ infiniteCluster ω'))
    {x : Site d} (hx : x ∈ latticeCube c (2 * (2 ^ j * l) ^ P.B)) :
    x ∈ infiniteCluster ω' ↔ x ∈ infiniteCluster ω :=
  (hlab x hx).symm.trans (h.localLabel_iff_mem_infiniteCluster_scale hl hB j hx)

/-- **Completions on a regular tile.** On a regular tile with `l, B > 0`, at every level `j` there
is a good completion at scale `s_j = 2^j l` with the bonds of `ω` in `bondsNear c (4 s_j^B)` and
the infinite cluster of `ω` on the cube of size `2 s_j^B`. -/
theorem exists_goodCompletion (h : IsRegularTile P l c ω) (hl : 0 < l) (hB : 0 < P.B) (j : ℕ) :
    ∃ ω', GoodCompletion P (2 ^ j * l) c ω' ∧
      (∀ b ∈ bondsNear c ((4 * (2 ^ j * l) ^ P.B : ℕ) : ℝ), ω' b = ω b) ∧
      ∀ x ∈ latticeCube c (2 * (2 ^ j * l) ^ P.B),
        (x ∈ infiniteCluster ω' ↔ x ∈ infiniteCluster ω) := by
  obtain ⟨ω', hω', hb, hlab⟩ := (h j).1.1
  exact ⟨ω', hω', hb, fun x hx => h.mem_infiniteCluster_iff_of_localLabel_iff hl hB j hlab hx⟩

end IsRegularTile

end SandpileBall
