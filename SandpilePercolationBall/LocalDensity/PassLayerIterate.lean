import SandpilePercolationBall.LocalDensity.PassLayerChoices
import SandpilePercolationBall.LocalDensity.DetLower

/-!
# Some annulus passes

Outside an event of small probability, some annulus `(a, b]` between the radii `D` and `2 D`
satisfies `M(b) ≥ D^{-J} M(r)`: the maximum outside cubes decays at most polynomially there.

The event of the annulus `k` does not depend on the bonds of the later half annuli, and its
conditional probability given the bonds outside `S_k` is at most `D^{-1/2}`, if `NoTwoOriginals`
holds. Hence all `K ≥ log D` events occur with probability at most `exp(-(1/2) (log D)²)`. A regular
configuration in which every annulus fails lies in all of them.

## Main statements

* `PassData.exists_passing_layer`: the probability that every annulus fails, for a solution of
  `-Δ u = f` tending to zero, is at most `exp(-(1/2) (log D)²) + P(irregular)`.
* `PassData.exists_passing_layer_green`: the same for the Green potential of a neutral charge.
-/

open Filter Topology MeasureTheory

namespace SandpileBall

variable {d : ℕ}

namespace PassData

/-- **Some annulus passes.** For large `D`, if `NoTwoOriginals` holds in every annulus, the
probability that `S` lies in the infinite cluster and every annulus fails, for a solution `u` of
`-Δ u = f` on the infinite cluster tending to zero at infinity, is at most
`exp(-(1/2) (log D)²) + P(irregular)`. -/
theorem exists_passing_layer (hd : 2 ≤ d) {γ β₀ α : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 10)
    (hβ : γ * (d - 1) < β₀) (hα : 0 ≤ α) (hα₁ : 2 * d * α < 2 / 5) (p : unitInterval)
    (hp₁ : (p : ℝ) < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ P : PassData d, 0 < P.a → P.S.Nonempty →
      (∀ x ∈ P.S, x ∈ latticeCube P.z D) →
      (∀ k < numLayers D, P.NoTwoOriginals γ β₀ α D k) →
      (percolation d p).real {ω | (P.S : Set (Site d)) ⊆ infiniteCluster ω ∧
        ∃ u : Site d → ℝ, (∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x) ∧
          Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0) ∧
          ∀ k < numLayers D, LayerFails ω P.z D k u} ≤
        Real.exp (-(1 / 2) * Real.log D ^ 2) + (percolation d p).real (P.irregular γ D) := by
  filter_upwards [eventually_revealAverage_layerEvent_le hd hγ hγ₁ hβ hα hα₁ p.2.1 hp₁,
    eventually_layerWidth, eventually_ge_atTop 1] with D hlayer ⟨hs, _⟩ hD1
  intro P ha hSne hSD huniq
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hK : 1 * Real.log D ≤ numLayers D := by
    rw [one_mul]
    exact log_le_numLayers D
  have hall := measureReal_biInter_range_le_exp_add p (S := fun k => layerBits P.z D k)
    (F := fun k => P.layerEvent γ D k) (fun k _ => P.measurableSet_layerEvent γ D k)
    (fun j k hjk _ => P.dependsOn_layerEvent_compl_layerBits γ (by omega) hjk) hD hK ∅
    (fun k hk ω _ _ => hlayer P hk ha hSne hSD (huniq k hk) ω)
  rw [measureReal_empty, add_zero] at hall
  have hsub : {ω | (P.S : Set (Site d)) ⊆ infiniteCluster ω ∧
      ∃ u : Site d → ℝ, (∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x) ∧
        Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0) ∧
        ∀ k < numLayers D, LayerFails ω P.z D k u} ⊆
      (⋂ k ∈ Finset.range (numLayers D), P.layerEvent γ D k) ∪ P.irregular γ D := by
    rintro ω ⟨hSV, u, hu, hu0, hfail⟩
    by_cases hreg : ω ∈ P.irregular γ D
    · exact Or.inr hreg
    · exact Or.inl (P.mem_biInter_layerEvent hreg hSV hu hu0 hfail)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- **Some annulus passes, for the Green potential.** The bound of `exists_passing_layer` for
`u = ∑_{y ∈ S} g(·, y) f(y)`, where `g` is the Green function normalized at infinity, `f` is a
neutral integer charge carried in `Q_{D/4}(z)` and `u` is not finitely supported on the infinite
cluster. -/
theorem exists_passing_layer_green (hd : 2 ≤ d) {γ β₀ α : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 10)
    (hβ : γ * (d - 1) < β₀) (hα : 0 ≤ α) (hα₁ : 2 * d * α < 2 / 5) (p : unitInterval)
    (hp₁ : (p : ℝ) < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ (P : PassData d) (fZ : Site d → ℤ)
      (g : Config d → Site d → Site d → ℝ) {εreg : ℝ}, 0 < P.a → P.S.Nonempty →
      (∀ x ∈ P.S, x ∈ latticeCube P.z (D / 4)) → (∀ x, P.f x = fZ x) →
      (∀ k < numLayers D, P.NoTwoOriginals γ β₀ α D k) →
      (percolation d p).real (P.irregular γ D) ≤ εreg →
      (percolation d p).real {ω | (P.S : Set (Site d)) ⊆ infiniteCluster ω ∧
        IsNormalizedGreenFunction d P.a ω (g ω) ∧
        (Function.support (fun x => ∑ y ∈ P.S, g ω x y * (fZ y : ℝ)) ∩
          infiniteCluster ω).Infinite ∧
        ∀ k < numLayers D, LayerFails ω P.z D k (fun x => ∑ y ∈ P.S, g ω x y * (fZ y : ℝ))} ≤
        Real.exp (-(1 / 2) * Real.log D ^ 2) + εreg := by
  filter_upwards [exists_passing_layer hd hγ hγ₁ hβ hα hα₁ p hp₁] with D hpass
  intro P fZ g εreg ha hSne hSD hPf huniq hreg
  have hneutral : ∑ y ∈ P.S, fZ y = 0 := by
    have h := P.neutral
    simp only [hPf] at h
    exact_mod_cast h
  refine (measureReal_mono fun ω hω => ?_).trans ((hpass P ha hSne
    (fun x hx => latticeCube_mono (Nat.div_le_self D 4) (hSD x hx)) huniq).trans
    (by linarith))
  obtain ⟨hSV, hg, -, hfail⟩ := hω
  obtain ⟨hu0, hu⟩ := hg.tendsto_and_laplacian_sum_mul_intCast hd hSV hneutral
  refine ⟨hSV, _, fun x hx => ?_, hu0, hfail⟩
  rw [hu x hx]
  by_cases hxS : x ∈ P.S
  · simp only [hxS, ↓reduceIte, hPf]
  · simp only [hxS, ↓reduceIte, Int.cast_zero, P.f_eq_zero x hxS]

end PassData

end SandpileBall
