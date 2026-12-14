import SandpilePercolationBall.LocalDensity.LawsInterp
import SandpilePercolationBall.LocalDensity.LawsProfile
import SandpilePercolationBall.LocalDensity.Heights
import SandpilePercolationBall.LocalDensity.LayerFlux
import SandpilePercolationBall.Lifts.DirichletCompact
import SandpilePercolationBall.Lifts.DirichletCompactBarrier
import SandpilePercolationBall.Lifts.ForcingLimit
import SandpilePercolationBall.Shape.TorsionEstimateWeak

/-!
# Scaled limits of phase potentials along sequences of radii

Fix a configuration `ω` for which the Green function input holds with the conductivity `θ κ` and
the density input with the density `θ`, where `θ, κ > 0`. For radii `m` and phases `r` let
`v_m(r) = v_{D_m}(r)` be the phase potential on `D_m = V ∩ B_m(0)` (`ballPhasePotential`) and
`Ṽ_m(r) ∈ C(B̄₁)` its interpolation (`scaledInterp`).

Whatever the phase, `|L v_m(r)| ≤ 2d` on `D_m` and `|v_m(r)| ≤ 1` off `D_m`; if `L r = 0` in `𝕋`
on `D_m`, then `0 ≤ L v_m(r) ≤ 2d - 1` on `D_m`.

**Theorem** (`exists_subseq_tendsto_scaledInterp`). For radii `m_k → ∞` and arbitrary phases
`r_k`, along a subsequence `v_{m_k}(r_k)(x) / m_k² → W(x / m_k)` uniformly on `D_{m_k}`, for a
continuous `W` vanishing off the open unit ball, and `Ṽ_{m_k}(r_k) → W` uniformly on `B̄₁`.

The first part is the compactness of scaled Dirichlet solutions; the second is the interpolation
of uniform limits, since the scaled cluster balls become dense in `B̄₁`.

**Theorem** (`exists_subseq_tendsto_scaledInterp_mem_limitProfiles`). If moreover `L r_k = 0` in
`𝕋` on `D_{m_k}`, then the limit along a further subsequence is a limit profile: the scaled
charges `m^{-d} ∑_{x ∈ D_m} L v_m(x) δ_{x / m}` converge weakly along a subsequence to a measure
`ν`, which is dominated by `(2d - 1) θ` times Lebesgue measure since `L v_m ≤ 2d - 1` and the
cluster has density `θ`; hence `ν = f dX` with `0 ≤ f ≤ (2d - 1) θ`, and the weak forcing limit
theorem gives `θ κ ΔW = -f` weakly in the unit ball.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Bounds on phase potentials -/

section Bounds

variable {ω : Config d} {D : Finset (Site d)} {r : Site d → UnitAddCircle}

/-- The phase potential on `D_m = V ∩ B_m(0)`. -/
noncomputable def ballPhasePotential (ω : Config d) (m : ℕ) (r : Site d → UnitAddCircle) :
    Site d → ℝ :=
  phasePotential ω (clusterBall ω 0 m) r

/-- Off `D`, the phase potential is the representative of the phase in `[0, 1)`. -/
theorem abs_phasePotential_le_one_of_notMem {x : Site d} (hx : x ∉ D) :
    |phasePotential ω D r x| ≤ 1 := by
  rw [phasePotential_of_notMem hx, abs_of_nonneg (fracRep_nonneg _)]
  exact (fracRep_lt_one _).le

/-- For a phase with `L r = 0` in `𝕋` on `D ⊆ V`, the Laplacian of the phase potential is stable
on `D`, hence lies in `[0, 2d - 1]`. -/
theorem laplacian_phasePotential_mem_Icc (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hr : ∀ x ∈ D, laplacian ω r x = 0) {x : Site d} (hx : x ∈ D) :
    0 ≤ laplacian ω (phasePotential ω D r) x ∧
      laplacian ω (phasePotential ω D r) x ≤ 2 * d - 1 := by
  obtain ⟨s, hs, hstab, -⟩ := exists_laplacian_phasePotential hD hr
  obtain ⟨h0, h1⟩ := hstab x hx
  have h2 : (degree ω x : ℤ) ≤ 2 * d := by exact_mod_cast degree_le_two_mul ω x
  have h3 : s x ≤ 2 * d - 1 := by omega
  rw [hs x hx]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h3⟩

/-- The Laplacian of a phase potential is at most `2d` in absolute value on `D`. -/
theorem abs_laplacian_phasePotential_le (ω : Config d) (D : Finset (Site d))
    (r : Site d → UnitAddCircle) {x : Site d} (hx : x ∈ D) :
    |laplacian ω (phasePotential ω D r) x| ≤ 2 * d := by
  by_cases h : (D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ y ∈ D, laplacian ω r y = 0
  · obtain ⟨h0, h1⟩ := laplacian_phasePotential_mem_Icc h.1 h.2 hx
    rw [abs_of_nonneg h0]
    linarith
  · rw [phasePotential_of_not h]
    have hb := abs_laplacian_apply_le (ω := ω) (φ := fun y => fracRep (r y)) (x := x)
      zero_le_one fun y _ => by
        rw [abs_le]
        constructor <;> linarith [fracRep_nonneg (r x), fracRep_lt_one (r x),
          fracRep_nonneg (r y), fracRep_lt_one (r y)]
    rwa [mul_one] at hb

/-- **Bound by the torsion function.** On `D ⊆ V`, `|v_D(r)| ≤ 1 + 2d τ_D`. -/
theorem abs_phasePotential_le_torsion (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (r : Site d → UnitAddCircle) {x : Site d} (hx : x ∈ D) :
    |phasePotential ω D r x| ≤ 1 + 2 * d * torsion ω D x :=
  abs_le_add_mul_torsion hD (fun _ hy => abs_laplacian_phasePotential_le ω D r hy)
    (fun _ hy => abs_phasePotential_le_one_of_notMem (notMem_of_mem_exitSet hy)) hx

end Bounds

/-! ### Scaled positions and pairings -/

section Pairing

/-- A cluster site whose scaled position lies in the open unit ball lies in `D_R`. -/
theorem mem_clusterBall_of_smul_mem_ball {ω : Config d} {R : ℝ} (hR : 0 < R) {x : Site d}
    (hx : x ∈ infiniteCluster ω) (h : R⁻¹ • toEuclidean x ∈ ball (0 : Space d) 1) :
    x ∈ clusterBall ω 0 R := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    inv_mul_lt_iff₀ hR, mul_one] at h
  rw [mem_clusterBall, toEuclidean_zero, dist_zero_right]
  exact ⟨hx, h⟩

/-- For test functions supported in the unit ball, the scaled pairing of the charges `h 1_{D_R}`
is the scaled sum over the cluster. -/
theorem scaledPairing_ite_eq {ω : Config d} {R : ℝ} (hR : 0 < R) (h : Site d → ℝ)
    {g : Space d → ℝ} (hg : tsupport g ⊆ ball (0 : Space d) 1) :
    scaledPairing R 0 (fun y => if y ∈ clusterBall ω 0 R then h y else 0) g =
      R⁻¹ ^ d * ∑ᶠ x ∈ infiniteCluster ω, h x * g (R⁻¹ • toEuclidean x) := by
  rw [scaledPairing, zpow_neg, zpow_natCast, inv_pow, finsum_mem_def]
  congr 1
  refine finsum_congr fun y => ?_
  rw [toEuclidean_zero, sub_zero]
  by_cases hyV : y ∈ infiniteCluster ω
  · rw [Set.indicator_of_mem hyV]
    by_cases hgy : g (R⁻¹ • toEuclidean y) = 0
    · rw [hgy, mul_zero, mul_zero]
    · have hyD := mem_clusterBall_of_smul_mem_ball hR hyV (hg (subset_tsupport _ hgy))
      simp only [hyD, ↓reduceIte]
  · have hyD : y ∉ clusterBall ω 0 R := fun h' => hyV (mem_clusterBall.1 h').1
    simp only [hyD, ↓reduceIte, zero_mul, Set.indicator_of_notMem hyV]

/-- Charges at most `M` on `D` and vanishing off `D` have scaled pairings with a nonnegative test
function at most `M` times the scaled count of `D`. -/
theorem scaledPairing_le_mul_finsum_ite {l : ℝ} (hl : 0 ≤ l) {D : Finset (Site d)}
    {g : Site d → ℝ} {φ : Space d → ℝ} (hφ : ∀ X, 0 ≤ φ X) {M : ℝ}
    (hgD : ∀ y, y ∉ D → g y = 0) (hgM : ∀ y ∈ D, g y ≤ M) :
    scaledPairing l 0 g φ ≤ M * (l⁻¹ ^ d *
      ∑ᶠ z, (if z ∈ D then 1 else 0) * φ (l⁻¹ • (toEuclidean z - toEuclidean 0))) := by
  have h₁ : ∑ᶠ y, g y * φ (l⁻¹ • (toEuclidean y - toEuclidean 0)) =
      ∑ y ∈ D, g y * φ (l⁻¹ • (toEuclidean y - toEuclidean 0)) :=
    finsum_eq_sum_of_support_subset _ fun y hy => by
      simp only [Function.mem_support, ne_eq] at hy
      by_contra hyD
      exact hy (by rw [hgD y hyD, zero_mul])
  have h₂ : ∑ᶠ z, (if z ∈ D then (1 : ℝ) else 0) * φ (l⁻¹ • (toEuclidean z - toEuclidean 0)) =
      ∑ z ∈ D, (if z ∈ D then (1 : ℝ) else 0) * φ (l⁻¹ • (toEuclidean z - toEuclidean 0)) :=
    finsum_eq_sum_of_support_subset _ fun y hy => by
      simp only [Function.mem_support, ne_eq] at hy
      by_contra hyD
      have hyD' : y ∉ D := hyD
      exact hy (by simp only [hyD', ↓reduceIte, zero_mul])
  rw [scaledPairing, zpow_neg, zpow_natCast, ← inv_pow, h₁, h₂, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  simp only [hy, ↓reduceIte, one_mul]
  have hl' : 0 ≤ l⁻¹ ^ d := by positivity
  have := mul_le_mul_of_nonneg_right (hgM y hy) (hφ (l⁻¹ • (toEuclidean y - toEuclidean 0)))
  nlinarith

end Pairing

/-! ### Scaled limits -/

section Limits

/-- Uniform convergence on the closed unit ball. -/
theorem tendsto_of_forall_abs_sub_le {F : ℕ → C(closedBall (0 : Space d) 1, ℝ)}
    {W : C(closedBall (0 : Space d) 1, ℝ)}
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ∀ X, |F k X - W X| ≤ ε) : Tendsto F atTop (𝓝 W) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun X => ?_)
    (half_lt_self hε)
  rw [Real.dist_eq]
  exact hk X

/-- A continuous function vanishing off the open unit ball is the extension of its restriction to
the closed unit ball. -/
theorem extendBall_restrict {W : Space d → ℝ} (hW : Continuous W)
    (hW0 : ∀ X, 1 ≤ ‖X‖ → W X = 0) :
    extendBall (ContinuousMap.restrict (closedBall (0 : Space d) 1) ⟨W, hW⟩) = W := by
  funext X
  by_cases hX : X ∈ closedBall (0 : Space d) 1
  · rw [extendBall_of_mem _ hX]
    rfl
  · rw [mem_closedBall, dist_zero_right, not_le] at hX
    rw [hW0 X hX.le, extendBall]
    change W ((max 1 ‖X‖)⁻¹ • X) = 0
    refine hW0 _ ?_
    rw [max_eq_right hX.le, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (zero_lt_one.trans hX).ne']

variable (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) {ω : Config d}
  (hgreen : HasGreenInput d (θ * κ) ω) (hdens : HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **Scaled limits of phase potentials.** For radii `m_k → ∞` and arbitrary phases `r_k`, along
a subsequence the scaled phase potentials converge uniformly on `D_{m_k}` to a continuous `W`
vanishing off the open unit ball, and their interpolations converge to `W` uniformly on the
closed unit ball. -/
theorem exists_subseq_tendsto_scaledInterp {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ → Site d → UnitAddCircle) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : Space d → ℝ, ∃ hW : Continuous W,
      (∀ X, 1 ≤ ‖X‖ → W X = 0) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (m (φ k)),
        |ballPhasePotential ω (m (φ k)) (r (φ k)) x / (m (φ k) : ℝ) ^ 2 -
          W ((m (φ k) : ℝ)⁻¹ • toEuclidean x)| ≤ ε) ∧
      Tendsto (fun k => scaledInterp ω (m (φ k)) (ballPhasePotential ω (m (φ k)) (r (φ k))))
        atTop (𝓝 (ContinuousMap.restrict (closedBall (0 : Space d) 1) ⟨W, hW⟩)) := by
  obtain ⟨φ, hφ, W, hWc, hW0, hconv⟩ := exists_subseq_tendsto_dirichlet hd (mul_pos hθ hκ) hθ
    hgreen hdens hm (fun k => ballPhasePotential ω (m k) (r k))
    (fun k _ hx => abs_laplacian_phasePotential_le ω _ (r k) hx)
    (fun _ _ hx => abs_phasePotential_le_one_of_notMem (notMem_of_mem_exitSet hx))
  have hconvD : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (m (φ k)),
      |ballPhasePotential ω (m (φ k)) (r (φ k)) x / (m (φ k) : ℝ) ^ 2 -
        W ((m (φ k) : ℝ)⁻¹ • toEuclidean x)| ≤ ε := fun ε hε =>
    (hconv ε hε).mono fun _ hk x hx => hk x (Finset.mem_union_left _ hx)
  refine ⟨φ, hφ, W, hWc, hW0, hconvD, tendsto_of_forall_abs_sub_le fun ε hε => ?_⟩
  have hmφ : Tendsto (fun k => m (φ k)) atTop atTop := hm.comp hφ.tendsto_atTop
  have hcs : HasCompactSupport W :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1) fun X hX => hW0 X (by
      rw [mem_closedBall, dist_zero_right, not_le] at hX
      exact hX.le)
  have hWu : UniformContinuous W :=
    hWc.uniformContinuous_of_tendsto_cocompact hcs.is_zero_at_infty
  obtain ⟨B, hB⟩ := hWc.bounded_above_of_compact_support hcs
  have h := eventually_abs_gaussAverage_sub_le hmφ (D := fun k => clusterBall ω 0 (m (φ k)))
    (fun k => card_clusterBall_le (ω := ω) 0 (Nat.cast_nonneg _))
    (a := fun k x => ballPhasePotential ω (m (φ k)) (r (φ k)) x / (m (φ k) : ℝ) ^ 2) hWu
    (B := B) (fun X => by rw [← Real.norm_eq_abs]; exact hB X)
    (fun ε hε => (hconvD ε hε).mono fun _ hk x => hk x x.2)
    (fun δ hδ => hdens.eventually_exists_mem_clusterBall hθ
      (tendsto_natCast_atTop_atTop.comp hmφ) hδ) hε
  filter_upwards [h] with k hk X
  rw [scaledInterp_apply, ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
  exact hk X X.2

/-- **Scaled limits are limit profiles.** For radii `m_k → ∞` and phases `r_k` with `L r_k = 0`
in `𝕋` on `D_{m_k}`, along a subsequence the interpolations `Ṽ_{m_k}(r_k)` converge uniformly on
the closed unit ball to a limit profile. -/
theorem exists_subseq_tendsto_scaledInterp_mem_limitProfiles {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (r : ℕ → Site d → UnitAddCircle)
    (hr : ∀ k, ∀ x ∈ clusterBall ω 0 (m k), laplacian ω (r k) x = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W ∈ limitProfiles d θ κ,
      Tendsto (fun k => scaledInterp ω (m (φ k)) (ballPhasePotential ω (m (φ k)) (r (φ k))))
        atTop (𝓝 W) := by
  obtain ⟨φ, hφ, W, hWc, hW0, hconv, hlim⟩ :=
    exists_subseq_tendsto_scaledInterp hd hθ hκ hgreen hdens hm r
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : (0 : ℝ) ≤ 2 * d - 1 := by linarith
  have hl : Tendsto (fun k => (m (φ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hm.comp hφ.tendsto_atTop)
  have hIcc : ∀ k, ∀ x ∈ clusterBall ω 0 (m (φ k)),
      0 ≤ laplacian ω (ballPhasePotential ω (m (φ k)) (r (φ k))) x ∧
        laplacian ω (ballPhasePotential ω (m (φ k)) (r (φ k))) x ≤ 2 * d - 1 :=
    fun k _ hx => laplacian_phasePotential_mem_Icc (coe_clusterBall_subset 0 _) (hr (φ k)) hx
  -- the scaled charges
  set F : ℕ → Site d → ℝ := fun k y => if y ∈ clusterBall ω 0 (m (φ k)) then
    laplacian ω (ballPhasePotential ω (m (φ k)) (r (φ k))) y else 0 with hF_def
  have hF0 : ∀ k y, 0 ≤ F k y := fun k y => by
    by_cases hy : y ∈ clusterBall ω 0 (m (φ k))
    · simp only [hF_def, hy, ↓reduceIte]
      exact (hIcc k y hy).1
    · simp only [hF_def, hy, ↓reduceIte, le_refl]
  have hFM : ∀ k y, F k y ≤ 2 * d - 1 := fun k y => by
    by_cases hy : y ∈ clusterBall ω 0 (m (φ k))
    · simp only [hF_def, hy, ↓reduceIte]
      exact (hIcc k y hy).2
    · simp only [hF_def, hy, ↓reduceIte]
      exact hM
  have hFs : ∀ k, Function.support (F k) ⊆
      {y | dist (toEuclidean y) (toEuclidean (0 : Site d)) ≤ 1 * (m (φ k) : ℝ)} :=
    fun k y hy => by
      by_cases hyD : y ∈ clusterBall ω 0 (m (φ k))
      · rw [Set.mem_ofPred_eq, one_mul]
        exact (mem_clusterBall.1 hyD).2.le
      · exact absurd (by simp only [hF_def, hyD, ↓reduceIte]) hy
  obtain ⟨ψ, hψ, ν, hν⟩ :=
    exists_subseq_tendsto_integral _ hl (fun _ => 0) 1 (2 * d - 1) F hF0 hFM hFs
  have hψt := hψ.tendsto_atTop
  have hlψ : Tendsto (fun j => (m (φ (ψ j)) : ℝ)) atTop atTop := hl.comp hψt
  have hνK : (ν : Measure (Space d)) (closedBall 0 1)ᶜ = 0 :=
    measure_compl_closedBall_eq_zero_of_tendsto (z := fun _ => 0) (f := fun j => F (ψ j))
      hlψ (fun j => hFs (ψ j)) hν
  -- domination by `(2d - 1) θ` times Lebesgue measure
  have hle : ∀ g : Space d → ℝ, Continuous g → HasCompactSupport g → (∀ X, 0 ≤ g X) →
      ∫ X, g X ∂(ν : Measure (Space d)) ≤ (2 * d - 1) * θ * ∫ X, g X := by
    intro g hg hgc hg0
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
    have h₁ := hν (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
    have hdensk : ∀ᶠ j in atTop,
        HasDensityAt ω θ 2 (densityConstant d 2) 0 (m (φ (ψ j)) : ℝ) := by
      obtain ⟨_, -, hK⟩ := hdens
      obtain ⟨T, -, -, hT⟩ := hK 2
      filter_upwards [hlψ.eventually_ge_atTop (T 0)] with j hj
      exact hT 0 _ hj
    have h₂ := (tendsto_inv_pow_mul_finsum_ite_mem_clusterBall hlψ hdensk g hg hgc).const_mul
      ((2 : ℝ) * d - 1)
    have hlim' := le_of_tendsto_of_tendsto' h₁ h₂ fun j =>
      scaledPairing_le_mul_finsum_ite (Nat.cast_nonneg _) hg0
        (fun y hy => by simp only [hF_def, hy, ↓reduceIte])
        (fun y hy => (hFM (ψ j) y).trans_eq' (by simp only [hF_def, hy, ↓reduceIte]))
    have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
    have hind : ∫ Y, g Y * (ball (0 : Space d) 1).indicator (fun _ => θ) Y ≤ θ * ∫ Y, g Y := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun Y => mul_nonneg (hg0 Y)
        (Set.indicator_nonneg (fun _ _ => hθ.le) Y)) (hgi.const_mul θ) (ae_of_all _ fun Y => ?_)
      change g Y * (ball (0 : Space d) 1).indicator (fun _ => θ) Y ≤ θ * g Y
      by_cases hY : Y ∈ ball (0 : Space d) 1
      · rw [Set.indicator_of_mem hY, mul_comm]
      · rw [Set.indicator_of_notMem hY, mul_zero]
        exact mul_nonneg hθ.le (hg0 Y)
    calc ∫ X, g X ∂(ν : Measure (Space d))
        ≤ (2 * d - 1) * ∫ Y, g Y * (ball (0 : Space d) 1).indicator (fun _ => θ) Y := hlim'
      _ ≤ (2 * d - 1) * (θ * ∫ Y, g Y) := mul_le_mul_of_nonneg_left hind hM
      _ = (2 * d - 1) * θ * ∫ X, g X := by ring
  obtain ⟨f, hfm, hf0, hfC, -, hfint⟩ := exists_density_of_integral_le (ν := (ν : Measure _))
    (mul_nonneg hM hθ.le) (isCompact_closedBall (0 : Space d) 1) hνK hle
  -- the weak equation
  have hweq : IsWeakLaplacianEqOn (θ * κ) W (fun X => -f X) (ball 0 1) := by
    refine isWeakLaplacianEqOn_of_tendsto_of_hasGreenInput hd (mul_pos hθ hκ) hθ hgreen hdens
      hlψ isOpen_ball hWc.continuousOn hfm
      (fun _ _ _ => ⟨(2 * d - 1) * θ, fun X _ => by rw [abs_of_nonneg (hf0 X)]; exact hfC X⟩)
      (v := fun j => ballPhasePotential ω (m (φ (ψ j))) (r (φ (ψ j)))) ?_ ?_ ?_
    · intro K _ hK ε hε
      filter_upwards [hψt.eventually (hconv (ε / 2) (half_pos hε)),
        hlψ.eventually_gt_atTop 0] with j hj hRj x hxV hxK
      exact (hj x (mem_clusterBall_of_smul_mem_ball hRj hxV (hK hxK))).trans_lt
        (half_lt_self hε)
    · intro K _ hK
      refine ⟨2 * d, (hlψ.eventually_gt_atTop 0).mono fun j hRj x hxV hxK => ?_⟩
      exact abs_laplacian_phasePotential_le ω _ _
        (mem_clusterBall_of_smul_mem_ball hRj hxV (hK hxK))
    · intro g hg hgc hgU
      obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
      have h₁ := hν (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
      rw [hfint] at h₁
      refine h₁.congr' ?_
      filter_upwards [hlψ.eventually_gt_atTop 0] with j hRj
      exact scaledPairing_ite_eq hRj _ hgU
  refine ⟨φ ∘ ψ, hφ.comp hψ, ContinuousMap.restrict (closedBall (0 : Space d) 1) ⟨W, hWc⟩,
    ⟨fun X hX => hW0 X hX.ge, f, hfm, hf0, hfC, ?_⟩, hlim.comp hψt⟩
  rw [extendBall_restrict hWc hW0]
  exact hweq

end Limits

end SandpileBall
