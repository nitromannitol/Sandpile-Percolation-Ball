import SandpilePercolationBall.LocalDensity.NoTwoOriginalsCore
import SandpilePercolationBall.LocalDensity.NoTwoOriginalsNumeric
import SandpilePercolationBall.LocalDensity.PassLayerIterate

/-!
# Closing the chosen bond is injective, and some annulus passes

Cut the radii from `D` to `2 D` into annuli, as in `PassLayer`. We show that, for large `D`, two
configurations compatible with the conditioning cannot agree near `Q_{b_k}(z)` after closing
chosen bonds of the same class, unless the two bonds coincide. This uses the estimates on the
harmonic coordinates in `PassData.LiftInputs`. It follows that for some annulus the maximum of
`|u|` outside cubes decays at most polynomially, with high probability, when the good
configurations satisfy these estimates.

## Main statements

* `PassData.noTwoOriginals_of_forall_liftInputs`, `PassData.eventually_noTwoOriginals`: the
  injectivity.
* `PassData.exists_passing_layer'`, `PassData.exists_passing_layer_green'`: the bound on the
  probability that every annulus fails.
-/

open Filter Topology MeasureTheory

namespace SandpileBall

variable {d : ℕ}

namespace PassData

variable (P : PassData d)

/-- **The injectivity** (`NoTwoOriginals`). Under the numeric hypotheses of
`false_of_two_originals`,
assume that every configuration compatible with the conditioning in the annulus `k` satisfies
`LiftInputs`. The proof compares with the configuration whose maximum `A` is smaller. -/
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

/-- **The injectivity at large `D`.** If every configuration compatible with the conditioning in
the annulus `k` satisfies `LiftInputs`, then `NoTwoOriginals` holds there. -/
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

/-- **Some annulus passes.** If every good configuration satisfies `LiftInputs` in every annulus,
then for large `D` the probability that the charge lies in the infinite cluster and every annulus
fails, for a solution `u` of `-Δ u = f` on the infinite cluster tending to zero at infinity, is at
most `exp(-(1/2) (log D)²) + P(irregular)`. -/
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

/-- **Some annulus passes for the Green potential.** The bound of `exists_passing_layer'` for
`u = ∑_{y ∈ S} g(·, y) f(y)`, where `g` is the Green function normalized at infinity and `u` is not
finitely supported on the infinite cluster. -/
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
