import SandpilePercolationBall.LocalDensity.ListMajIndicator
import SandpilePercolationBall.LocalDensity.ListMajSignal
import SandpilePercolationBall.LocalDensity.ListCatch

/-!
# The majorants of the list events

Section 7 of the source (S2–S3 of the blueprint). Every configuration `ω₀` of the list event of an
admissible label at a large scale `n` carries the majorants `listMajorant`: their constant terms
are `2 μ_z(B_z(η / 2)) ≤ 2 q`, their coefficients sum to at most `J`, they bound the indicator of
the list event on every completion of the reveal, and for every choice of frequencies not all
zero the hypotheses of (finiteF) hold on `ω₀`, with the constant
`C = max 3 (C_tan + 1) + C_slope + G`, `G` a bound on the gradient of the paraboloid and on its
Lipschitz constant on `B̄_ρ(X₀)`, and `c = c_* / 2`.

## Main statements

* `listMajorantsProperty_of`: the majorants of the list events, for `d ≥ 2`, `a > 0`, `K ≥ 5`,
  `A ≥ 1` and regularity events with the properties of `RegularityInput`.
* `listMajorantsProperty`: the same for the environment `listEnvOf` of Proposition `test`.
-/

open MeasureTheory Filter Topology Finset Metric

namespace SandpileBall

variable {d : ℕ}

/-- **The majorants of the list events.** Let `d ≥ 2`, `a > 0`, `K ≥ 5`, `A ≥ 1`, and let the
regularity events have the properties of `RegularityInput`. Then every configuration of the list
event of an admissible label at a large scale carries majorants. -/
theorem listMajorantsProperty_of {p : unitInterval} {Γ : ListEnv d} (hd : 2 ≤ d) (ha : 0 < Γ.a)
    (hK : 5 ≤ Γ.K) (hA : 1 ≤ Γ.A) (hreg : RegularityInput d p Γ.Reg) :
    ListMajorantsProperty p Γ := by
  intro Θ hΘ
  obtain ⟨G, hG0, hGb, hGl⟩ := exists_gradient_paraboloid_le hΘ.harmonic Γ.κ Θ.X₀ Θ.ρ Θ.t
  obtain ⟨Creg, k, hregD⟩ := hreg.exists_regularAt
  obtain ⟨D₀, hsig⟩ := exists_listSignal Γ Creg k
  set C := max 3 (Θ.Ctan + 1) + Θ.C + G with hC_def
  have hC3 : 3 ≤ C := by
    have := le_max_left 3 (Θ.Ctan + 1)
    have := hΘ.C_pos
    linarith
  have hCtan : Θ.Ctan + 1 ≤ C := by
    have := le_max_right 3 (Θ.Ctan + 1)
    have := hΘ.C_pos
    linarith
  have hGC : G ≤ C := by
    have := le_max_left 3 (Θ.Ctan + 1)
    have := hΘ.C_pos
    linarith
  have hCGC : Θ.C + G ≤ C := by
    have := le_max_left 3 (Θ.Ctan + 1)
    linarith
  refine ⟨C, fun cstar hcstar c₁ => ?_⟩
  have hD := tendsto_listD (by omega : 1 ≤ d) hΘ.one_le_s₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((eventually_listMajNumeric (G := G) (Creg := Creg) (by omega) hΘ k hC3 hCtan hcstar).and
      ((hD.eventually_ge_atTop D₀).and (hD.eventually hregD)))
  refine ⟨n₀, fun n hn ℓ hℓ ω₀ hω₀' => ?_⟩
  have hω₀ : ListGood Γ Θ ℓ n ω₀ := hω₀'
  obtain ⟨hnum, hD₀, hregn⟩ := hn₀ n hn
  have hadm : IsAdmissibleLabel Γ Θ cstar c₁ n ℓ := by
    classical
    exact (Finset.mem_filter.1 hℓ).2
  have hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀ :=
    ⟨hd, hΘ, hK, hA, hnum.scaleGood, hnum.loc_le, hadm, hω₀⟩
  have hreg₀ : RegularAt (listD Θ n) ℓ.o ω₀ Creg k := hregn ℓ.o ω₀ hω₀.regular
  have hR0 : 0 ≤ scale d n := zero_le_one.trans hnum.scaleGood.one_le
  have hlow := listSetup_le_norm_add hH hGl hnum.slope_gap
  have hup : ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖ ≤ C * scale d n :=
    (listSetup_norm_add_le hH hGb).trans (mul_le_mul_of_nonneg_right hCGC hR0)
  refine ⟨listMajorant Γ Θ ω₀, ⟨fun z _ => listMajorant_zero_mem Γ Θ ω₀ z,
    fun z hz => listMajorant_coeff_zero hΘ.q_pos.le (hω₀.centre z hz).2.2.2.1,
    fun z _ => listMajorant_sum_norm_le Γ Θ ω₀ z, listMajorant_indicator_le hH, ?_⟩⟩
  intro σ hσ hne
  obtain ⟨W, hsignal, hlogW, hband₁, hband₂⟩ :=
    hsig Θ cstar c₁ C G n ℓ ω₀ σ hD₀ ha hH hnum hreg₀ hσ hne hlow hup
  exact ⟨W,
    { subset_cube := listSetup_subset_cube W
      regular := hω₀.regular
      unique := fun x => (hω₀.lifts x).1
      lift := fun x => (hω₀.lifts x).2
      support := listSetup_support hH hσ W
      support_cluster := listSetup_support_cluster hσ W
      neutral := listSetup_neutral hH hσ W
      norm_le := listSetup_norm_le hH hσ W hnum.norm_le
      slope_le := listSetup_slope_le hH W hnum.slope_le
      margin := hadm.margin
      log_D_le := hnum.log_D_le
      log_R_le := hnum.log_R_le
      abs_log_W_le := hlogW
      tangent := listSetup_tangent hH hreg₀ hGl hnum.tangent
      norm_h_le := (listSetup_norm_h_le hH hGb).trans (mul_le_mul_of_nonneg_right hGC hR0)
      le_norm_add := hlow
      norm_add_le := hup
      signal := hsignal
      band_lower := hband₁
      band_upper := hband₂ }⟩

/-- **The majorants of the list events of Proposition `test`.** For `d ≥ 2`, the published
estimates with `κ > 0`, `A ≥ 1`, Proposition `row` with `A, K, E` and regularity events with the
properties of `RegularityInput`. -/
theorem listMajorantsProperty (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} (hκ : 0 < κ)
    (hgood : GoodCubeEstimate d p) {A K : ℕ} {E : ℕ → Set (Config d)}
    {Reg : ℕ → Site d → Set (Config d)} {B : ℕ} (hA : 1 ≤ A) (hrow : RowProperty d p A K E)
    (hreg : RegularityInput d p Reg) :
    ListMajorantsProperty p (listEnvOf hd p κ Reg B A K E) :=
  listMajorantsProperty_of hd (mul_pos (percolationProbability_pos (by omega) hgood) hκ)
    (by have := hrow.lt; simp only [listEnvOf]; omega) hA hreg

end SandpileBall
