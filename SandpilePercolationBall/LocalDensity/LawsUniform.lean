import SandpilePercolationBall.LocalDensity.LawsLimit

/-!
# Uniform consequences of the scaled limits

Fix a configuration `ω` for which the Green function input holds with the conductivity `θ κ` and
the density input with the density `θ`, where `θ, κ > 0`. The scaled limit theorems of
`LawsLimit` hold for arbitrary sequences of phases; arguing by contradiction along sequences, they
give statements which are uniform over all phases.

* **Relative compactness** (`exists_subseq_tendsto_scaledInterp_of_seq`). Every sequence of
  interpolations `Ṽ_{m_k}(r_k)` has a uniformly convergent subsequence, for arbitrary radii `m_k`:
  if `m_k → ∞` along a subsequence this is the scaled limit theorem; otherwise some radius `a`
  repeats, and the values `v_a(r)(x) / a²` on the finite set `D_a` are bounded by
  `(1 + 2d τ_{D_a}(x)) / a²` uniformly in the phase.
* **Uniform interpolation error** (`eventually_forall_abs_scaledInterp_sub_le`). For every
  `ε > 0`, for all large `m` and all phases `r`, `|Ṽ_m(r)(x / m) - v_m(r)(x) / m²| ≤ ε` at every
  site `x ∈ D_m`.
* **Uniform proximity to the limit profiles** (`eventually_scaledInterp_mem_of_isOpen`). For every
  open set `U` containing the limit profiles, for all large `m`, `Ṽ_m(r) ∈ U` for every phase `r`
  with `L r = 0` in `𝕋` on `D_m`.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-- The scaled position of a site of `D_R` lies in the closed unit ball. -/
theorem smul_mem_closedBall_of_mem_clusterBall {ω : Config d} {R : ℝ} {x : Site d}
    (hx : x ∈ clusterBall ω 0 R) : R⁻¹ • toEuclidean x ∈ closedBall (0 : Space d) 1 := by
  obtain ⟨-, h⟩ := mem_clusterBall.1 hx
  rw [toEuclidean_zero, dist_zero_right] at h
  have hR : 0 < R := (norm_nonneg _).trans_lt h
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    inv_mul_le_iff₀ hR, mul_one]
  exact h.le

/-- For a fixed radius `a`, the scaled values `v_a(r)(x) / a²` on `D_a` are bounded uniformly in
the phase `r`. -/
theorem exists_forall_norm_le_ballPhasePotential (ω : Config d) (a : ℕ) :
    ∃ C : ℝ, ∀ r : Site d → UnitAddCircle,
      ‖fun x : clusterBall ω 0 a => ballPhasePotential ω a r x / (a : ℝ) ^ 2‖ ≤ C := by
  set D := clusterBall ω 0 (a : ℝ)
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset 0 _
  have hτ : ∀ y : D, 0 ≤ (1 + 2 * d * torsion ω D y) / (a : ℝ) ^ 2 := fun y => by
    have := torsion_nonneg hDV (y : Site d)
    positivity
  refine ⟨∑ y : D, (1 + 2 * d * torsion ω D y) / (a : ℝ) ^ 2, fun r => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ => hτ y)).2 fun x => ?_
  have h₁ : |ballPhasePotential ω a r x| ≤ 1 + 2 * d * torsion ω D x :=
    abs_phasePotential_le_torsion hDV r x.2
  have h₂ : (1 + 2 * d * torsion ω D x) / (a : ℝ) ^ 2 ≤
      ∑ y : D, (1 + 2 * d * torsion ω D y) / (a : ℝ) ^ 2 := by
    have := Finset.single_le_sum (s := (Finset.univ : Finset D))
      (f := fun y : D => (1 + 2 * d * torsion ω D y) / (a : ℝ) ^ 2)
      (fun y _ => hτ y) (Finset.mem_univ x)
    exact this
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (a : ℝ))]
  exact (div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans h₂

variable (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) {ω : Config d}
  (hgreen : HasGreenInput d (θ * κ) ω) (hdens : HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **Relative compactness of the interpolations.** For arbitrary radii `m_k` and phases `r_k`,
the interpolations `Ṽ_{m_k}(r_k)` have a uniformly convergent subsequence. -/
theorem exists_subseq_tendsto_scaledInterp_of_seq (m : ℕ → ℕ)
    (r : ℕ → Site d → UnitAddCircle) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W : C(closedBall (0 : Space d) 1, ℝ),
      Tendsto (fun k => scaledInterp ω (m (ψ k)) (ballPhasePotential ω (m (ψ k)) (r (ψ k))))
        atTop (𝓝 W) := by
  by_cases hm : Tendsto m atTop atTop
  · obtain ⟨φ, hφ, W, hW, -, -, hlim⟩ :=
      exists_subseq_tendsto_scaledInterp hd hθ hκ hgreen hdens hm r
    exact ⟨φ, hφ, _, hlim⟩
  rw [Filter.tendsto_atTop] at hm
  push Not at hm
  obtain ⟨b, hb⟩ := hm
  obtain ⟨φ₁, hφ₁, hφ₁b⟩ := extraction_of_frequently_atTop hb
  obtain ⟨a, -, φ₂, hφ₂, ha⟩ := (Set.finite_lt_nat b).isCompact.tendsto_subseq
    (x := fun k => m (φ₁ k)) fun k => hφ₁b k
  have hev : ∀ᶠ k in atTop, m (φ₁ (φ₂ k)) = a := by
    rw [nhds_discrete, tendsto_pure] at ha
    exact ha
  obtain ⟨C, hC⟩ := exists_forall_norm_le_ballPhasePotential ω a
  set vec : ℕ → clusterBall ω 0 (a : ℝ) → ℝ :=
    fun k x => ballPhasePotential ω a (r (φ₁ (φ₂ k))) x / (a : ℝ) ^ 2 with hvec_def
  have hvec : ∀ k, vec k ∈ closedBall (0 : clusterBall ω 0 (a : ℝ) → ℝ) C := fun k => by
    rw [mem_closedBall_zero_iff]
    exact hC _
  obtain ⟨v, -, φ₃, hφ₃, hv⟩ := (isCompact_closedBall _ _).tendsto_subseq hvec
  refine ⟨fun k => φ₁ (φ₂ (φ₃ k)), hφ₁.comp (hφ₂.comp hφ₃), interpMap _ a v, ?_⟩
  refine (((interpMap (clusterBall ω 0 (a : ℝ)) a).continuous.tendsto v).comp hv).congr' ?_
  filter_upwards [hφ₃.tendsto_atTop.eventually hev] with k hk
  simp only [Function.comp_apply]
  rw [hk]
  rfl

/-- **Uniform interpolation error.** For every `ε > 0`, for all large `m`, every phase `r` and
every site `x ∈ D_m`, `|Ṽ_m(r)(x / m) - v_m(r)(x) / m²| ≤ ε`. -/
theorem eventually_forall_abs_scaledInterp_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r : Site d → UnitAddCircle, ∀ x ∈ clusterBall ω 0 m,
      |extendBall (scaledInterp ω m (ballPhasePotential ω m r)) ((m : ℝ)⁻¹ • toEuclidean x) -
        ballPhasePotential ω m r x / (m : ℝ) ^ 2| ≤ ε := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop h
  push Not at hφP
  choose r x hx hlt using hφP
  obtain ⟨ψ, -, W, hW, -, hconv, hlim⟩ :=
    exists_subseq_tendsto_scaledInterp hd hθ hκ hgreen hdens hφ.tendsto_atTop r
  obtain ⟨k, hk₁, hk₂⟩ := ((hconv (ε / 2) (half_pos hε)).and
    (Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε))).exists
  have hmem := smul_mem_closedBall_of_mem_clusterBall (hx (ψ k))
  have e₁ := hk₁ (x (ψ k)) (hx (ψ k))
  have e₂ := (ContinuousMap.dist_apply_le_dist (⟨_, hmem⟩ : closedBall (0 : Space d) 1)).trans_lt
    hk₂
  have e₃ := hlt (ψ k)
  rw [extendBall_of_mem _ hmem] at e₃
  rw [Real.dist_eq] at e₂
  change |_ - W _| < ε / 2 at e₂
  have := abs_sub_le (scaledInterp ω (φ (ψ k)) (ballPhasePotential ω (φ (ψ k)) (r (ψ k)))
    ⟨_, hmem⟩) (W ((φ (ψ k) : ℝ)⁻¹ • toEuclidean (x (ψ k))))
    (ballPhasePotential ω (φ (ψ k)) (r (ψ k)) (x (ψ k)) / (φ (ψ k) : ℝ) ^ 2)
  rw [abs_sub_comm (W _)] at this
  linarith

/-- **Uniform proximity to the limit profiles.** For every open set `U` of continuous functions
on the closed unit ball containing the limit profiles, for all large `m`, `Ṽ_m(r) ∈ U` for every
phase `r` with `L r = 0` in `𝕋` on `D_m`. -/
theorem eventually_scaledInterp_mem_of_isOpen {U : Set C(closedBall (0 : Space d) 1, ℝ)}
    (hU : IsOpen U) (hGU : limitProfiles d θ κ ⊆ U) :
    ∀ᶠ m : ℕ in atTop, ∀ r : Site d → UnitAddCircle,
      (∀ x ∈ clusterBall ω 0 m, laplacian ω r x = 0) →
        scaledInterp ω m (ballPhasePotential ω m r) ∈ U := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop h
  push Not at hφP
  choose r hr hrU using hφP
  obtain ⟨ψ, -, W, hW, hlim⟩ := exists_subseq_tendsto_scaledInterp_mem_limitProfiles hd hθ hκ
    hgreen hdens hφ.tendsto_atTop r hr
  obtain ⟨k, hk⟩ := (hlim.eventually (hU.mem_nhds (hGU hW))).exists
  exact hrU (ψ k) hk

end SandpileBall
