import SandpilePercolationBall.LocalDensity.PassRegularProb
import SandpilePercolationBall.LocalDensity.PassRegularNumeric
import SandpilePercolationBall.LocalDensity.NoTwoOriginals
import SandpilePercolationBall.LocalDensity.StationaryThresholdTail

/-!
# Some annulus passes, for regular configurations

We take as good configurations (`passGood`) those regular in the box `Q_{2D}(z)` with scale
`T₀ = D^τ` and cube size `⌊D^{α₁}⌋`. For large `D` they satisfy the bounds of every annulus, and
the other configurations have probability at most `exp(-(log D)²)`. Hence the probability that
the charge lies in the infinite cluster, its Green potential is not finitely supported, and every
annulus fails is at most `exp(-(1/2) (log D)²) + exp(-(log D)²)`
(`exists_passing_layer_green_regular`). The bounds for the Green function are those of Dario
and Gu.

## Main definitions

* `passGood p a C_g M Φ z τ α₁ D`: the good configurations at scale `D`.

## Main statements

* `eventually_passGood_subset`: good configurations satisfy the bounds of every annulus.
* `eventually_measureReal_irregular_le`: the irregular configurations are rare.
* `exists_passing_layer_green_regular`: some annulus passes for the Green potential.
-/

open Filter Topology MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- The *good configurations at scale `D`* about `z`: those regular in the box `Q_{2D}(z)`, with
scale `D^τ`, cube size `⌊D^{α₁}⌋` and connectivity bound `(⌊D / ⌈log D⌉⌋ - 2) / 16 - 1`. -/
def passGood (p : unitInterval) (a Cg : ℝ) (M : Site d → Config d → ℝ)
    (Φ : Config d → Site d → Space d) (z : Site d) (τ α₁ : ℝ) (D : ℕ) : Set (Config d) :=
  {ω | IsPassRegular p a Cg M Φ z (2 * D) ((D : ℝ) ^ τ) ⌊(D : ℝ) ^ α₁⌋₊
    ((layerStep D - 2) / 16 - 1) ω}

/-- **Good configurations satisfy the bounds of every annulus.** For `0 < τ < γ`, `βₑ ≥ 0`,
`8 (τ + βₑ) < α₁` and large `D`, every configuration in `passGood` satisfies `LayerInputs` and
`LiftInputs` in every annulus `k < K`. -/
theorem eventually_passGood_subset (hd : 2 ≤ d) {p : unitInterval} {a : ℝ} (ha : 0 < a)
    (hθ : 0 < percolationProbability d p) (Cg : ℝ) (M : Site d → Config d → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ τ α₁ βₑ : ℝ}, 0 < τ → τ < γ → 0 ≤ βₑ → 8 * (τ + βₑ) < α₁ →
      ∀ᶠ D : ℕ in atTop, ∀ P : PassData d, P.a = a → P.C = Cg →
        P.good = passGood p a Cg M P.Φ P.z τ α₁ D → P.ρB = ⌊(D : ℝ) ^ α₁⌋₊ →
        P.ℓB = (2 * ⌊(D : ℝ) ^ α₁⌋₊ + 1) ^ d →
        ∀ ω ∈ P.good, ∀ k < numLayers D,
          P.LayerInputs γ D k ω ∧ P.LiftInputs ((D : ℝ) ^ τ) C βₑ ⌊(D : ℝ) ^ α₁⌋₊ D k ω := by
  obtain ⟨C, K, T₁, hC, -, -, hdet⟩ := exists_isPassRegular_layerInputs hd ha hθ Cg M
  refine ⟨C, hC, ?_⟩
  intro γ τ α₁ βₑ hτ hτγ hβₑ₀ hβₑ
  filter_upwards [eventually_passRegular_numeric (α := α₁ + 1) (K := K) (T₁ := T₁) hτ hτγ
    hβₑ₀ (by linarith) hβₑ] with D hD
  obtain ⟨h₁, -, h₃, h₄, h₅, -, h₇, h₈⟩ := hD
  intro P hPa hPC hgood hρ hℓ ω hω k hk
  rw [hgood] at hω
  exact hdet P γ βₑ _ D _ _ k hPa hPC hρ hℓ h₇ hk h₈ h₁ h₃ h₄ h₅ ω hω

/-- **The irregular configurations are rare.** Under the estimates of Dario and Gu and the density
tail, for large `D` and uniformly in the center and the charge,
`ℙ(irregular P γ D) ≤ exp(-(log D)²)` when the good configurations are `passGood`. -/
theorem eventually_measureReal_irregular_le (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∃ (Cg c : ℝ) (M : Site d → Config d → ℝ), 0 < Cg ∧ 0 < c ∧
      (∀ (y : Site d) (R : ℝ), 0 ≤ R →
        (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg)) ∧
      (∀ᵐ ω ∂(percolation d p),
        (∃ g, IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g) ∧
        ∀ g, IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
          HasGreenAsymptotics d (homogenizedConductivity d p κ) Cg ω g
            (fun y => max (M y ω) 1)) ∧
      ∀ {γ τ α₁ : ℝ}, 0 < τ → τ < γ → 8 * τ < α₁ →
      ∀ᶠ D : ℕ in atTop, ∀ P : PassData d, P.a = homogenizedConductivity d p κ → P.C = Cg →
        P.good = passGood p (homogenizedConductivity d p κ) Cg M P.Φ P.z τ α₁ D →
        P.ρB = ⌊(D : ℝ) ^ α₁⌋₊ → P.ℓB = (2 * ⌊(D : ℝ) ^ α₁⌋₊ + 1) ^ d →
        (∀ᵐ ω ∂(percolation d p), ∃ z' : Site d, IsCoordinateLift ω z' (P.Φ ω)) →
        (percolation d p).real (P.irregular γ D) ≤ Real.exp (-(Real.log D ^ 2)) := by
  obtain ⟨Cg, c, M, hCg, hc, hMtail, hMae⟩ := exists_greenThreshold hd hgreen
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  set a := homogenizedConductivity d p κ with ha_def
  have ha : 0 < a := mul_pos hθ hκ
  obtain ⟨A, b, hA, hb, hprob⟩ :=
    exists_measureReal_not_isPassRegular_le hd hp₁ hκ hgood hdens hgreen hCg hc hMtail hMae
  obtain ⟨C, K, T₁, -, -, -, hdet⟩ := exists_isPassRegular_layerInputs hd ha hθ Cg M
  refine ⟨Cg, c, M, hCg, hc, hMtail, hMae, ?_⟩
  intro γ τ α₁ hτ hτγ hα₁
  filter_upwards [eventually_passRegular_numeric (α := α₁ + 1) (βₑ := 0) (K := K) (T₁ := T₁) hτ
      hτγ le_rfl (by linarith) (by linarith),
    eventually_passRegular_tail d hτ (by linarith) hA hb]
    with D hD htail
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -, h₇, h₈⟩ := hD
  intro P hPa hPC hgoodP hρ hℓ hΦ
  have hsub : P.irregular γ D ⊆ {ω | ¬ IsPassRegular p a Cg M P.Φ P.z (2 * D) ((D : ℝ) ^ τ)
      ⌊(D : ℝ) ^ α₁⌋₊ ((layerStep D - 2) / 16 - 1) ω} := by
    intro ω hω hreg
    refine hω ⟨hgoodP ▸ hreg, fun k hk => ?_⟩
    exact (hdet P γ 0 _ D _ _ k hPa hPC hρ hℓ h₇ hk h₈ h₁ h₃ h₄ h₅ ω hreg).1
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact (hprob P.Φ hΦ P.z (2 * D) _ _ _ h₂.le).trans htail

/-- **Some annulus passes for the Green potential.** Under the estimates of Dario and Gu and the
density tail, for large `D` the probability that the charge lies in the infinite cluster, the
Green potential of the neutral integer charge `f` is not finitely supported, and every annulus
fails is at most `exp(-(1/2) (log D)²) + exp(-(log D)²)`. -/
theorem exists_passing_layer_green_regular (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ)
    {γ β₀ α τ α₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 10) (hβ : γ * (d - 1) < β₀)
    (hα : 2 * d * α < 2 / 5) (hτ : 0 < τ) (hτγ : τ < γ) (hα₁ : α₁ < α)
    (hτβ : 8 * (τ + β₀) < α₁) :
    ∃ (Cg : ℝ) (M : Site d → Config d → ℝ), 0 < Cg ∧ ∀ᶠ D : ℕ in atTop,
      ∀ (P : PassData d) (fZ : Site d → ℤ) (g : Config d → Site d → Site d → ℝ),
      P.a = homogenizedConductivity d p κ → P.C = Cg →
      P.good = passGood p (homogenizedConductivity d p κ) Cg M P.Φ P.z τ α₁ D →
      P.ρB = ⌊(D : ℝ) ^ α₁⌋₊ → P.ℓB = (2 * ⌊(D : ℝ) ^ α₁⌋₊ + 1) ^ d →
      (∀ᵐ ω ∂(percolation d p), ∃ z' : Site d, IsCoordinateLift ω z' (P.Φ ω)) →
      P.S.Nonempty → (∀ x ∈ P.S, x ∈ latticeCube P.z (D / 4)) → (∀ x, P.f x = fZ x) →
      (percolation d p).real {ω | (P.S : Set (Site d)) ⊆ infiniteCluster ω ∧
        IsNormalizedGreenFunction d P.a ω (g ω) ∧
        (Function.support (fun x => ∑ y ∈ P.S, g ω x y * (fZ y : ℝ)) ∩
          infiniteCluster ω).Infinite ∧
        ∀ k < numLayers D, LayerFails ω P.z D k (fun x => ∑ y ∈ P.S, g ω x y * (fZ y : ℝ))} ≤
        Real.exp (-(1 / 2) * Real.log D ^ 2) + Real.exp (-(Real.log D ^ 2)) := by
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  have hd1 : (1 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hβ₀ : 0 < β₀ := lt_of_le_of_lt (mul_nonneg hγ.le (by linarith)) hβ
  obtain ⟨Cg, c, M, hCg, -, -, -, hirr⟩ :=
    eventually_measureReal_irregular_le hd hp₁ hκ hgood hdens hgreen
  obtain ⟨C, -, hsubset⟩ := eventually_passGood_subset hd ha hθ Cg M
  set βₑ := β₀ + (α₁ - 8 * (τ + β₀)) / 16 with hβₑ
  have hβ₀ₑ : β₀ < βₑ := by linarith
  have hβₑ8 : 8 * (τ + βₑ) < α₁ := by linarith
  refine ⟨Cg, M, hCg, ?_⟩
  filter_upwards [PassData.exists_passing_layer_green' hd (C := C) hγ hγ₁ hβ hα hβ₀ₑ hτ.le
      (by linarith) p hp₁,
    hirr (α₁ := α₁) hτ hτγ (by linarith), hsubset hτ hτγ (by linarith) hβₑ8,
    eventually_passRegular_numeric (α := α) (βₑ := βₑ) (K := 0) (T₁ := 0) hτ hτγ (by linarith)
      hα₁ hβₑ8]
    with D hpass hirrD hsubD hD
  obtain ⟨-, h₂, h₃, -, -, h₆, -, -⟩ := hD
  intro P fZ g hPa hPC hgoodP hρ hℓ hΦ hSne hSD hPf
  have hρ₁ : 1 ≤ ⌊(D : ℝ) ^ α₁⌋₊ := by
    have : (1 : ℝ) ≤ ⌊(D : ℝ) ^ α₁⌋₊ := by linarith
    exact_mod_cast this
  exact hpass P fZ g (hPa ▸ ha) hSne hSD hPf h₂ le_rfl hρ.le hρ₁ h₆
    (fun ω hω k hk => (hsubD P hPa hPC hgoodP hρ hℓ ω hω k hk).2)
    (hirrD P hPa hPC hgoodP hρ hℓ hΦ)

end SandpileBall
