import SandpilePercolationBall.LocalDensity.NoTwoOriginalsCore
import SandpilePercolationBall.LocalDensity.NoTwoOriginalsNumeric
import SandpilePercolationBall.LocalDensity.PassLayerIterate

/-!
# No two originals, and some layer passes

Section 6 of the proof, uniqueness of the original after deleting one chosen bond, and `(pass)`.

If every completion for the layer `k` has the lift inputs (`PassData.LiftInputs`), then for `D`
large there are no two originals in the layer `k`: given two completions with flux choices of the
same class whose closed configurations agree near `Q_{b_k}(z)`, take as reference the one with the
smaller `A`; `false_of_two_originals` rules out distinct choices. The numeric conditions hold for
`D` large (`eventually_noTwoOriginals_numeric`): with `q = ⌈D^α⌉` and a lift threshold
`1 < T₀ ≤ D^τ`, `T₀ ≤ D^τ ≤ D^α ≤ q`, `K₀ T₀² ≲ D^{2τ} ≤ D^{α - β₀} ≤ q D^{-β₀}` and
`K₀ ≲ D^{α/8} ≤ q^{1/8}`.

Requiring the lift inputs of the good configurations then removes the hypothesis of no two
originals from `exists_passing_layer`: the completions are good.

## Main statements

* `PassData.noTwoOriginals_of_forall_liftInputs`: no two originals in the layer `k`, under the
  numeric conditions, when every completion has the lift inputs.
* `PassData.eventually_noTwoOriginals`: the same for `D` large.
* `PassData.exists_passing_layer'`: `(pass)` when the good configurations have the lift inputs.
* `PassData.exists_passing_layer_green'`: the same for the Green potential.
-/

open Filter Topology MeasureTheory

namespace SandpileBall

variable {d : ℕ}

namespace PassData

variable (P : PassData d)

/-- **No two originals.** Under the numeric hypotheses of `false_of_two_originals`, if every
completion for the layer `k` has the lift inputs, then there are no two originals in the layer
`k`: the reference is the completion with the smaller `A`. -/
theorem noTwoOriginals_of_forall_liftInputs (hd : 2 ≤ d) {γ β₀ α βₑ T₀ C : ℝ} {D k ρE : ℕ}
    (hD : 2 ≤ D) (hs : 3 < layerStep D) (hk : k < numLayers D)
    (hSD : ∀ x ∈ P.S, x ∈ latticeCube P.z D) (hρB : P.ρB ≤ ρE) (hρE : 1 ≤ ρE)
    (hρq : ρE + 2 ≤ classSpacing α D)
    (hqm : classSpacing α D ≤ (layerHi D k - layerLo D k) / 32) (hT₀ : 1 < T₀)
    (hTq : T₀ ≤ classSpacing α D) (hβₑ : 4 * d * (D : ℝ) ^ (-βₑ) ≤ (D : ℝ) ^ (-β₀))
    (hβ₁ : (D : ℝ) ^ (-1 : ℝ) ≤ (D : ℝ) ^ (-β₀) / (2 * d))
    (hTβ : 48 * d * (4 * C ^ 3 + 8 * C ^ 2 + C + 1) * T₀ ^ 2 ≤
      classSpacing α D * (D : ℝ) ^ (-β₀))
    (hq8 : 24 * (4 * C ^ 3 + 8 * C ^ 2 + C + 1) ≤ (classSpacing α D : ℝ) ^ (1 / 8 : ℝ))
    (hlarge : (13 + 2 * (4 * d)) * ((1 + 2 * C) * (7 * d) + (1 + C) / 2 * (7 * d) ^ 2) *
      7 ^ d * (16 * d) < D)
    (hlift : ∀ ω, P.IsLayerCompletion γ D k ω → P.LiftInputs T₀ C βₑ ρE D k ω) :
    P.NoTwoOriginals γ β₀ α D k := by
  intro ω₁ ω₂ j₁ j₂ hc₁ hc₂ hf₁ hf₂ hκ hclose
  by_contra hne
  rcases le_total (annulusMax ω₁ P.z (layerMid D k) (layerHi D k)
      (killedPotential ω₁ (cubeSites ω₁ P.z (layerHi D k)) P.f))
    (annulusMax ω₂ P.z (layerMid D k) (layerHi D k)
      (killedPotential ω₂ (cubeSites ω₂ P.z (layerHi D k)) P.f)) with hA | hA
  · exact P.false_of_two_originals hd hD hs hk hSD hρB hρE hρq hqm hT₀ hTq hβₑ hβ₁ hTβ hq8
      hlarge hc₁ hc₂ (hlift _ hc₁) (hlift _ hc₂) hf₁ hf₂ hκ hclose hne hA
  · exact P.false_of_two_originals hd hD hs hk hSD hρB hρE hρq hqm hT₀ hTq hβₑ hβ₁ hTβ hq8
      hlarge hc₂ hc₁ (hlift _ hc₂) (hlift _ hc₁) hf₂ hf₁ hκ.symm
      (fun b hb => (hclose b hb).symm) (Ne.symm hne) hA

/-- **No two originals at scale `D`.** Let `d ≥ 2`, `0 < α < 1`, `0 ≤ β₀ < βₑ`, `τ ≥ 0` and
`2 τ + β₀ < α`. For `D` large, for a layer `k < K`, poles in `Q_D(z)`, a lift threshold
`1 < T₀ ≤ D^τ` and an extension radius `ρ_E` with `ρ_B ≤ ρ_E`, `1 ≤ ρ_E` and
`ρ_E + 2 ≤ ⌈D^α⌉`, if every completion for the layer `k` has the lift inputs, then there are no
two originals in the layer `k`. -/
theorem eventually_noTwoOriginals (hd : 2 ≤ d) {γ β₀ α βₑ τ C : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hβ₀ : 0 ≤ β₀) (hβₑ : β₀ < βₑ) (hτ : 0 ≤ τ) (hτα : 2 * τ + β₀ < α) :
    ∀ᶠ D : ℕ in atTop, ∀ (P : PassData d) {k ρE : ℕ} {T₀ : ℝ}, k < numLayers D →
      (∀ x ∈ P.S, x ∈ latticeCube P.z D) → 1 < T₀ → T₀ ≤ (D : ℝ) ^ τ → P.ρB ≤ ρE →
      1 ≤ ρE → ρE + 2 ≤ classSpacing α D →
      (∀ ω, P.IsLayerCompletion γ D k ω → P.LiftInputs T₀ C βₑ ρE D k ω) →
      P.NoTwoOriginals γ β₀ α D k := by
  set K₀ := 4 * C ^ 3 + 8 * C ^ 2 + C + 1 with hK₀
  filter_upwards [eventually_noTwoOriginals_numeric d (K := 48 * d * |K₀|)
    (L := (13 + 2 * (4 * d)) * ((1 + 2 * C) * (7 * d) + (1 + C) / 2 * (7 * d) ^ 2) * 7 ^ d *
      (16 * d)) hα hα₁ hβₑ hτ hτα (by omega)]
    with D ⟨hD, hs, hqs, hβₑD, hβ₁, hKD, hK8, hL⟩
  intro P k ρE T₀ hk hSD hT₁ hT hρB hρE hρq hlift
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hDq : (D : ℝ) ^ α ≤ classSpacing α D := Nat.le_ceil _
  have hDα : (D : ℝ) ^ τ ≤ (D : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have hKK : 24 * K₀ ≤ 48 * d * |K₀| := by
    have h := mul_le_mul_of_nonneg_left (le_abs_self K₀) (by positivity : (0 : ℝ) ≤ 48 * d)
    have h' := mul_le_mul_of_nonneg_right (by linarith : (24 : ℝ) ≤ 48 * d) (abs_nonneg K₀)
    linarith [le_abs_self K₀]
  refine P.noTwoOriginals_of_forall_liftInputs hd hD hs hk hSD hρB hρE hρq
    (by rw [layerHi_sub_layerLo]; exact hqs) hT₁ ((hT.trans hDα).trans hDq) hβₑD hβ₁ ?_
    (hKK.trans (hK8.trans (Real.rpow_le_rpow (by positivity) hDq (by norm_num)))) hL hlift
  have hT0 : 0 ≤ T₀ := by linarith
  have h₁ : 48 * d * K₀ * T₀ ^ 2 ≤ 48 * d * |K₀| * T₀ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self K₀) (by positivity))
      (sq_nonneg T₀)
  have h₂ : 48 * d * |K₀| * T₀ ^ 2 ≤ 48 * d * |K₀| * ((D : ℝ) ^ τ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0 hT 2) (by positivity)
  have h₃ : (D : ℝ) ^ α * (D : ℝ) ^ (-β₀) ≤ classSpacing α D * (D : ℝ) ^ (-β₀) :=
    mul_le_mul_of_nonneg_right hDq (Real.rpow_nonneg (by positivity) _)
  linarith

/-- **Some layer passes, given the lift inputs.** Let `d ≥ 2`, `0 < γ < 1/10`,
`γ (d - 1) < β₀ < βₑ`, `τ ≥ 0`, `2 τ + β₀ < α`, `2 d α < 2/5` and `p < 1`. For `D` large, for
data with `a > 0` and nonempty poles in `Q_D(z)`, a lift threshold `1 < T₀ ≤ D^τ` and an
extension radius `ρ_E` with `ρ_B ≤ ρ_E`, `1 ≤ ρ_E` and `ρ_E + 2 ≤ ⌈D^α⌉`, such that every good
configuration has the lift inputs in every layer, the probability that the poles lie in the
infinite cluster and every layer fails, for a solution `u` of `L u = f` on the infinite cluster
tending to zero at infinity, is at most `exp(-(1/2) (log D)²) + P(irregular)`. -/
theorem exists_passing_layer' (hd : 2 ≤ d) {γ β₀ α βₑ τ C : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 10)
    (hβ : γ * (d - 1) < β₀) (hα₁ : 2 * d * α < 2 / 5) (hβₑ : β₀ < βₑ) (hτ : 0 ≤ τ)
    (hτα : 2 * τ + β₀ < α) (p : unitInterval) (hp₁ : (p : ℝ) < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ (P : PassData d) {T₀ : ℝ} {ρE : ℕ}, 0 < P.a → P.S.Nonempty →
      (∀ x ∈ P.S, x ∈ latticeCube P.z D) → 1 < T₀ → T₀ ≤ (D : ℝ) ^ τ → P.ρB ≤ ρE →
      1 ≤ ρE → ρE + 2 ≤ classSpacing α D →
      (∀ ω ∈ P.good, ∀ k < numLayers D, P.LiftInputs T₀ C βₑ ρE D k ω) →
      (percolation d p).real {ω | (P.S : Set (Site d)) ⊆ infiniteCluster ω ∧
        ∃ u : Site d → ℝ, (∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x) ∧
          Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0) ∧
          ∀ k < numLayers D, LayerFails ω P.z D k u} ≤
        Real.exp (-(1 / 2) * Real.log D ^ 2) + (percolation d p).real (P.irregular γ D) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ₀ : 0 ≤ β₀ := by
    have := mul_nonneg hγ.le (by linarith : (0 : ℝ) ≤ d - 1)
    linarith
  have hα : 0 < α := by linarith
  have hα₁' : α < 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 2 * d) hα.le
    linarith
  filter_upwards [exists_passing_layer hd hγ hγ₁ hβ hα.le hα₁ p hp₁,
    eventually_noTwoOriginals hd (γ := γ) (C := C) hα hα₁' hβ₀ hβₑ hτ hτα] with D hpass hno
  intro P T₀ ρE ha hSne hSD hT₁ hT hρB hρE hρq hlift
  exact hpass P ha hSne hSD fun k hk =>
    hno P hk hSD hT₁ hT hρB hρE hρq fun ω hω => hlift ω hω.1 k hk

/-- **Some layer passes for the Green potential, given the lift inputs.** Under the hypotheses of
`exists_passing_layer'`, with poles in `Q_{D/4}(z)`, a neutral integer charge `f`, `g ω` a
function of the configurations and `u = ∑_{y ∈ S} g(·, y) f(y)`: if the irregular configurations
have probability at most `ε_reg`, then the probability that the poles lie in the infinite
cluster, `g ω` is the Green function normalized at infinity, `u` is not finitely supported on the
infinite cluster, and every layer fails, is at most `exp(-(1/2) (log D)²) + ε_reg`. -/
theorem exists_passing_layer_green' (hd : 2 ≤ d) {γ β₀ α βₑ τ C : ℝ} (hγ : 0 < γ)
    (hγ₁ : γ < 1 / 10) (hβ : γ * (d - 1) < β₀) (hα₁ : 2 * d * α < 2 / 5) (hβₑ : β₀ < βₑ)
    (hτ : 0 ≤ τ) (hτα : 2 * τ + β₀ < α) (p : unitInterval) (hp₁ : (p : ℝ) < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ (P : PassData d) (fZ : Site d → ℤ)
      (g : Config d → Site d → Site d → ℝ) {εreg T₀ : ℝ} {ρE : ℕ}, 0 < P.a → P.S.Nonempty →
      (∀ x ∈ P.S, x ∈ latticeCube P.z (D / 4)) → (∀ x, P.f x = fZ x) → 1 < T₀ →
      T₀ ≤ (D : ℝ) ^ τ → P.ρB ≤ ρE → 1 ≤ ρE → ρE + 2 ≤ classSpacing α D →
      (∀ ω ∈ P.good, ∀ k < numLayers D, P.LiftInputs T₀ C βₑ ρE D k ω) →
      (percolation d p).real (P.irregular γ D) ≤ εreg →
      (percolation d p).real {ω | (P.S : Set (Site d)) ⊆ infiniteCluster ω ∧
        IsNormalizedGreenFunction d P.a ω (g ω) ∧
        (Function.support (fun x => ∑ y ∈ P.S, g ω x y * (fZ y : ℝ)) ∩
          infiniteCluster ω).Infinite ∧
        ∀ k < numLayers D, LayerFails ω P.z D k (fun x => ∑ y ∈ P.S, g ω x y * (fZ y : ℝ))} ≤
        Real.exp (-(1 / 2) * Real.log D ^ 2) + εreg := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ₀ : 0 ≤ β₀ := by
    have := mul_nonneg hγ.le (by linarith : (0 : ℝ) ≤ d - 1)
    linarith
  have hα : 0 < α := by linarith
  have hα₁' : α < 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 2 * d) hα.le
    linarith
  filter_upwards [exists_passing_layer_green hd hγ hγ₁ hβ hα.le hα₁ p hp₁,
    eventually_noTwoOriginals hd (γ := γ) (C := C) hα hα₁' hβ₀ hβₑ hτ hτα] with D hpass hno
  intro P fZ g εreg T₀ ρE ha hSne hSD hPf hT₁ hT hρB hρE hρq hlift hreg
  have hSD' : ∀ x ∈ P.S, x ∈ latticeCube P.z D :=
    fun x hx => latticeCube_mono (Nat.div_le_self D 4) (hSD x hx)
  exact hpass P fZ g ha hSne hSD hPf (fun k hk =>
    hno P hk hSD' hT₁ hT hρB hρE hρq fun ω hω => hlift ω hω.1 k hk) hreg

end PassData

end SandpileBall
