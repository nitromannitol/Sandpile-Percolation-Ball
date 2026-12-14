import SandpilePercolationBall.LocalDensity.TaylorPointCount
import SandpilePercolationBall.LocalDensity.Interface
import SandpilePercolationBall.LocalDensity.LawsProfile
import SandpilePercolationBall.Shape.LimitLemmasDensity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The forcing of limit profiles is at least half the density

Let `V` be the infinite cluster of `ω`, `D ⊆ V` finite, and `r` a phase with `L r = 0` in `𝕋`
on `D`. The Laplacian of the phase potential `v = v_D(r)` is an integer valued function which is
burnable on `D`, so the burning bound (`sum_heights_ge_of_isBurnable`) gives, for every `E ⊆ D`
and every finite `B` containing the sites of `E` with an open neighbour outside `E`,
```
  #E - 2 d · #B ≤ 2 ∑_{x ∈ E} L v(x)
```
(`card_sub_two_mul_card_le_two_mul_sum_laplacian`). Only neighbours outside `E` count: a site of
`E` all of whose neighbours lie in `D` may carry no grain.

Scaled by `m^{-d}` with `E = V ∩ m B`, `B` a ball, the boundary term is `O(m^{d-1})` and `#E`
is `θ |B| m^d + o(m^d)`, so the forcing `f` of a scaled limit satisfies `∫_B f ≥ θ |B| / 2`
whenever `B̄` lies in the unit ball. This file records the continuum side of that argument.

* `ae_le_of_forall_le_setIntegral_ball`: let `U` be open and `0 ≤ g ≤ M` measurable. If
  `a (b |B_{r'}(c)| - (b - 1) |B_r(c)|) ≤ ∫_{B_s(c)} g` whenever `0 < r' < r < s` and
  `B̄_s(c) ⊆ U`, then `a ≤ g` almost everywhere on `U`. Taking `r' = s - 2τ`, `r = s - τ` and
  `τ → 0` gives `a |B| ≤ ∫_B g` for every ball `B` with `B̄ ⊆ U`, and Lebesgue's differentiation
  theorem (`ae_mem_Icc_of_forall_setIntegral_ball`) concludes.
* `limitProfilesLower d θ κ`: the limit profiles (`limitProfiles`) whose forcing `f` satisfies
  moreover `f ≥ θ / 2` almost everywhere in the unit ball.
* `isClosed_limitProfilesLower`: for `d ≥ 1` they form a closed set. If `W_k → W` uniformly,
  `W` is a limit profile with some forcing `g` (`isClosed_limitProfiles`). For a smooth bump `φ`
  equal to one on `B̄_{r'}(c)` with support `B_r(c)`, `B̄_r(c)` in the unit ball, the weak
  equations give `∫ g φ = lim ∫ f_k φ ≥ θ / 2 ∫ φ ≥ θ |B_{r'}(c)| / 2`, which is the hypothesis
  of the previous item with `b = 1`.

**Constant forcing** (`one_half_le_of_mem_limitProfilesLower`). If `θ > 0` and a limit profile
with the lower bound solves `-κ ΔW = λ` weakly on a nonempty open subset `O` of the unit ball,
then `λ ≥ 1 / 2`: comparing with `θ κ ΔW = -f` gives `f = θ λ` almost everywhere on `O`
(`ae_eq_mul_of_integral_mul_laplacian_eq`), and `f ≥ θ / 2` there. In particular
(`one_half_le_two_mul_mul_of_mem_limitProfilesLower`), if the profile is the paraboloid
`d_* (1 - |X|²)`, which solves `-κ ΔW = 2 d κ d_*`, then `λ = 2 d κ d_* ≥ 1 / 2`. This is the
normalization of the claim (median): `v_m ≈ λ τ_m` with `τ_m / m² → (1 - |X|²) / (2 d κ)`.
-/

open MeasureTheory Filter Topology Metric Set Laplacian

namespace SandpileBall

variable {d : ℕ}

/-! ### The discrete lower bound -/

/-- **Lower bound on the heights of a phase potential.** Let `D` be a finite set of sites of the
infinite cluster and `r` a phase with `L r = 0` in `𝕋` on `D`, and let `v = v_D(r)`. For every
`E ⊆ D` and every finite `B` containing the sites of `E` which have an open neighbour outside `E`,
`#E - 2d · #B ≤ 2 ∑_{x ∈ E} L v(x)`. -/
theorem card_sub_two_mul_card_le_two_mul_sum_laplacian {ω : Config d} {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {r : Site d → UnitAddCircle}
    (hr : ∀ x ∈ D, laplacian ω r x = 0) {E B : Finset (Site d)} (hED : E ⊆ D)
    (hB : ∀ x ∈ E, ∀ y, OpenAdj ω x y → y ∉ E → x ∈ B) :
    (E.card : ℝ) - 2 * d * B.card ≤ 2 * ∑ x ∈ E, laplacian ω (phasePotential ω D r) x := by
  obtain ⟨s, hs, -, hb⟩ := exists_laplacian_phasePotential hD hr
  have hED' : (E : Set (Site d)) ⊆ D := Finset.coe_subset.2 hED
  have h := sum_heights_ge_of_isBurnable hb hED' (hED'.trans hD) hB
  have h' : (E.card : ℝ) - 2 * d * B.card ≤ 2 * ∑ x ∈ E, (s x : ℝ) := by exact_mod_cast h
  rwa [Finset.sum_congr rfl fun x hx => hs x (hED hx)]

/-! ### Pointwise lower bounds from bounds on ball integrals -/

/-- **Lower bounds from ball integrals.** Let `U` be open and `g` measurable with `0 ≤ g ≤ M`.
If `a (b |B_{r'}(c)| - (b - 1) |B_r(c)|) ≤ ∫_{B_s(c)} g` whenever `0 < r' < r < s` and
`B̄_s(c) ⊆ U`, then `a ≤ g` almost everywhere on `U`. -/
theorem ae_le_of_forall_le_setIntegral_ball (hd : 1 ≤ d) {U : Set (Space d)} (hU : IsOpen U)
    {g : Space d → ℝ} (hg : Measurable g) {M : ℝ} (hg0 : ∀ X, 0 ≤ g X) (hgM : ∀ X, g X ≤ M)
    {a b : ℝ}
    (h : ∀ c r' r s, 0 < r' → r' < r → r < s → closedBall c s ⊆ U →
      a * (b * volume.real (ball c r') - (b - 1) * volume.real (ball c r)) ≤
        ∫ X in ball c s, g X) :
    ∀ᵐ X, X ∈ U → a ≤ g X := by
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set v₁ := volume.real (ball (0 : Space d) 1)
  have hballs : ∀ c s, 0 < s → closedBall c s ⊆ U →
      a * volume.real (ball c s) ≤ ∫ X in ball c s, g X ∧
        ∫ X in ball c s, g X ≤ M * volume.real (ball c s) := by
    intro c s hs hcU
    constructor
    · rw [measureReal_ball_eq c hs]
      have ht : Tendsto (fun τ : ℝ => a * (b * ((s - 2 * τ) ^ d * v₁) -
          (b - 1) * ((s - τ) ^ d * v₁))) (𝓝[>] 0)
          (𝓝 (a * (b * ((s - 2 * 0) ^ d * v₁) - (b - 1) * ((s - 0) ^ d * v₁)))) :=
        ((by fun_prop : Continuous fun τ : ℝ => a * (b * ((s - 2 * τ) ^ d * v₁) -
          (b - 1) * ((s - τ) ^ d * v₁))).tendsto 0).mono_left nhdsWithin_le_nhds
      have hval : a * (b * ((s - 2 * 0) ^ d * v₁) - (b - 1) * ((s - 0) ^ d * v₁)) =
          a * (s ^ d * v₁) := by ring
      rw [hval] at ht
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with τ hτ
      obtain ⟨hτ0, hτs⟩ := hτ
      have h' := h c (s - 2 * τ) (s - τ) s (by linarith) (by linarith) (by linarith) hcU
      rwa [measureReal_ball_eq c (by linarith : 0 < s - 2 * τ),
        measureReal_ball_eq c (by linarith : 0 < s - τ)] at h'
    · have hi : IntegrableOn g (ball c s) :=
        Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne hg.aestronglyMeasurable
          (ae_of_all _ fun X => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 X)]; exact hgM X)
      calc ∫ X in ball c s, g X ≤ ∫ _ in ball c s, M :=
            setIntegral_mono_on hi (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
              fun X _ => hgM X
        _ = M * volume.real (ball c s) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hae := ae_mem_Icc_of_forall_setIntegral_ball hU hg.aestronglyMeasurable (M := M)
    (ae_of_all _ fun X _ => by rw [abs_of_nonneg (hg0 X)]; exact hgM X) hballs
  exact hae.mono fun X h hX => (h hX).1

/-! ### Limit profiles with the lower bound -/

/-- The limit profiles with the lower bound: continuous functions `W` on the closed unit ball
which vanish on the unit sphere and solve `θ κ ΔW = -f` weakly in the open unit ball, for a
measurable `f` with `0 ≤ f ≤ (2 d - 1) θ`, and `f ≥ θ / 2` almost everywhere in the open unit
ball. -/
def limitProfilesLower (d : ℕ) (θ κ : ℝ) : Set C(closedBall (0 : Space d) 1, ℝ) :=
  {W | (∀ X : closedBall (0 : Space d) 1, ‖(X : Space d)‖ = 1 → W X = 0) ∧
    ∃ f : Space d → ℝ, Measurable f ∧ (∀ X, 0 ≤ f X) ∧ (∀ X, f X ≤ (2 * d - 1) * θ) ∧
      (∀ᵐ X, X ∈ ball (0 : Space d) 1 → θ / 2 ≤ f X) ∧
      IsWeakLaplacianEqOn (θ * κ) (extendBall W) (fun X => -f X) (ball 0 1)}

/-- The limit profiles with the lower bound are limit profiles. -/
theorem limitProfilesLower_subset (d : ℕ) (θ κ : ℝ) :
    limitProfilesLower d θ κ ⊆ limitProfiles d θ κ :=
  fun _ ⟨h₁, f, hfm, hf0, hfM, _, hf⟩ => ⟨h₁, f, hfm, hf0, hfM, hf⟩

/-- **The limit profiles with the lower bound form a closed set** for uniform convergence. -/
theorem isClosed_limitProfilesLower (hd : 1 ≤ d) (θ κ : ℝ) :
    IsClosed (limitProfilesLower d θ κ) := by
  refine isClosed_of_closure_subset fun W hW => ?_
  obtain ⟨Wk, hWk, hlim⟩ := mem_closure_iff_seq_limit.1 hW
  obtain ⟨hsph, g, hgm, hg0, hgM, hweq⟩ :=
    (isClosed_limitProfiles d θ κ).closure_subset_iff.2 (limitProfilesLower_subset d θ κ) hW
  choose _ f hfm hf0 hfM hflow hfweq using hWk
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ : 0 ≤ θ := by nlinarith [hf0 0 0, hfM 0 0]
  set M : ℝ := (2 * d - 1) * θ with hM_def
  refine ⟨hsph, g, hgm, hg0, hgM, ?_, hweq⟩
  refine ae_le_of_forall_le_setIntegral_ball hd isOpen_ball hgm hg0 hgM (b := 1) ?_
  intro c r' r s hr' hr'r hrs hcs
  obtain ⟨φ, hφin, hφout⟩ : ∃ φ : ContDiffBump c, φ.rIn = r' ∧ φ.rOut = r :=
    ⟨⟨r', r, hr', hr'r⟩, rfl, rfl⟩
  have hφO : tsupport φ ⊆ ball (0 : Space d) 1 := by
    rw [φ.tsupport_eq, hφout]
    exact (closedBall_subset_closedBall hrs.le).trans hcs
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := φ.contDiff
  have hφ2 : ContDiff ℝ 2 φ := φ.contDiff
  have hφc : HasCompactSupport φ := φ.hasCompactSupport
  have hφi : Integrable φ := φ.continuous.integrable_of_hasCompactSupport hφc
  set ψ : Space d → ℝ := fun X => θ * κ * Δ (φ : Space d → ℝ) X with hψ_def
  have hψ : Continuous ψ := continuous_const.mul (continuous_laplacian hφ2)
  have hψc : HasCompactSupport ψ := (hasCompactSupport_laplacian hφc).mul_left
  have hconv : Tendsto (fun k => ∫ X, extendBall (Wk k) X * ψ X) atTop
      (𝓝 (∫ X, extendBall W X * ψ X)) := by
    refine tendsto_integral_mul_of_tendsto (O := univ)
      (Eventually.of_forall fun k => (continuous_extendBall _).continuousOn)
      (continuous_extendBall W).continuousOn (fun K _ _ ε hε => ?_) hψ hψc (subset_univ _)
    exact (Metric.tendsto_nhds.1 hlim ε hε).mono fun k hk X _ =>
      (abs_extendBall_sub_le _ _ X).trans hk.le
  -- the lower bound passes to the limit
  have hk : ∀ k, θ / 2 * ∫ X, φ X ≤ -∫ X, extendBall (Wk k) X * ψ X := by
    intro k
    have h : ∫ X, extendBall (Wk k) X * ψ X = ∫ X, -f k X * φ X := hfweq k φ hφ hφc hφO
    rw [h]
    simp only [neg_mul, integral_neg, neg_neg]
    rw [← integral_const_mul]
    refine integral_mono_ae (hφi.const_mul _) (hφi.bdd_mul (c := M)
      (hfm k).aestronglyMeasurable (ae_of_all _ fun X => ?_)) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hf0 k X)]
      exact hfM k X
    · filter_upwards [hflow k] with X hX
      by_cases hXb : X ∈ ball (0 : Space d) 1
      · exact mul_le_mul_of_nonneg_right (hX hXb) φ.nonneg
      · rw [image_eq_zero_of_notMem_tsupport fun h => hXb (hφO h), mul_zero, mul_zero]
  have hlimit : θ / 2 * ∫ X, φ X ≤ -∫ X, extendBall W X * ψ X :=
    ge_of_tendsto hconv.neg (Eventually.of_forall hk)
  have e : -∫ X, extendBall W X * ψ X = ∫ X, g X * φ X := by
    have h : ∫ X, extendBall W X * ψ X = ∫ X, -g X * φ X := hweq φ hφ hφc hφO
    rw [h]
    simp only [neg_mul, integral_neg, neg_neg]
  rw [e] at hlimit
  -- comparison with the balls
  have h₁ : volume.real (ball c r') ≤ ∫ X, φ X := by
    have e₁ : ∫ X in ball c r', φ X = volume.real (ball c r') := by
      rw [setIntegral_congr_fun measurableSet_ball fun X hX =>
        φ.one_of_mem_closedBall (by rw [hφin]; exact ball_subset_closedBall hX),
        setIntegral_const, smul_eq_mul, mul_one]
    rw [← e₁]
    exact setIntegral_le_integral hφi (ae_of_all _ fun X => φ.nonneg)
  have h₂ : ∫ X, g X * φ X ≤ ∫ X in ball c s, g X := by
    have e₂ : ∫ X, g X * φ X = ∫ X in ball c s, g X * φ X := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => ?_).symm
      rw [mem_ball, not_lt] at hX
      rw [φ.zero_of_le_dist (by rw [hφout]; exact hrs.le.trans hX), mul_zero]
    have hgi : IntegrableOn g (ball c s) :=
      Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne hgm.aestronglyMeasurable
        (ae_of_all _ fun X => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 X)]; exact hgM X)
    have hgφi : IntegrableOn (fun X => g X * φ X) (ball c s) :=
      Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne
        (hgm.mul φ.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun X => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 X) φ.nonneg)]
          calc g X * φ X ≤ g X * 1 := mul_le_mul_of_nonneg_left φ.le_one (hg0 X)
            _ ≤ M := by rw [mul_one]; exact hgM X)
    rw [e₂]
    refine setIntegral_mono_on hgφi hgi measurableSet_ball fun X _ => ?_
    calc g X * φ X ≤ g X * 1 := mul_le_mul_of_nonneg_left φ.le_one (hg0 X)
      _ = g X := mul_one _
  calc θ / 2 * (1 * volume.real (ball c r') - (1 - 1) * volume.real (ball c r))
      = θ / 2 * volume.real (ball c r') := by ring
    _ ≤ θ / 2 * ∫ X, φ X := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ ∫ X, g X * φ X := hlimit
    _ ≤ ∫ X in ball c s, g X := h₂

/-! ### Constant forcing -/

/-- **The paraboloid.** `X ↦ d_* (1 - |X|²)` solves `-κ ΔW = 2 d κ d_*` in the sense of
distributions on every set. -/
theorem isWeakPoissonSolution_mul_one_sub_norm_sq (κ dstar : ℝ) (O : Set (Space d)) :
    IsWeakPoissonSolution κ (2 * d * κ * dstar) (fun X => dstar * (1 - ‖X‖ ^ 2)) O := by
  intro φ hφ hφc _
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hint1 : Integrable (Δ φ) := hΔc.integrable_of_hasCompactSupport hΔcs
  have hint2 : Integrable fun X : Space d => ‖X‖ ^ 2 * Δ φ X :=
    ((continuous_norm.pow 2).mul hΔc).integrable_of_hasCompactSupport hΔcs.mul_left
  have h0 : ∫ X, Δ φ X = 0 := by
    have h := integral_mul_laplacian_eq (μ := volume) (f := fun _ : Space d => (1 : ℝ))
      contDiff_const hφ2 hφc
    rw [show Δ (fun _ : Space d => (1 : ℝ)) = 0 from InnerProductSpace.laplacian_const] at h
    simpa only [one_mul, Pi.zero_apply, zero_mul, integral_zero] using h
  have hGreen : ∫ X, ‖X‖ ^ 2 * Δ φ X = 2 * d * ∫ X, φ X := by
    rw [integral_mul_laplacian_eq (contDiff_norm_sq ℝ) hφ2 hφc, ← integral_const_mul]
    simp_rw [laplacian_norm_sq, finrank_euclideanSpace_fin]
  have e : ∀ X : Space d, dstar * (1 - ‖X‖ ^ 2) * (κ * Δ φ X) =
      dstar * κ * Δ φ X - dstar * κ * (‖X‖ ^ 2 * Δ φ X) := fun X => by ring
  simp_rw [e]
  rw [integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul, h0, hGreen]
  ring

/-- **Constant forcing is at least `1 / 2`.** Let `θ > 0` and let `W` be a limit profile with
the lower bound. If `-κ ΔW = λ` weakly on a nonempty open subset of the unit ball, then
`λ ≥ 1 / 2`. -/
theorem one_half_le_of_mem_limitProfilesLower {θ κ lam : ℝ} (hθ : 0 < θ)
    {W : C(closedBall (0 : Space d) 1, ℝ)} (hW : W ∈ limitProfilesLower d θ κ)
    {O : Set (Space d)} (hO : IsOpen O) (hOne : O.Nonempty) (hO1 : O ⊆ ball 0 1)
    (hP : IsWeakPoissonSolution κ lam (extendBall W) O) : 1 / 2 ≤ lam := by
  obtain ⟨-, f, hfm, hf0, hfM, hflow, hweq⟩ := hW
  have hloc : LocallyIntegrableOn (fun X => -f X) O := by
    have h : LocallyIntegrable (fun X => -f X) := fun X =>
      ⟨ball X 1, ball_mem_nhds X one_pos, Measure.integrableOn_of_bounded
        (M := (2 * d - 1) * θ) measure_ball_lt_top.ne hfm.neg.aestronglyMeasurable
        (ae_of_all _ fun Y => by
          rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (hf0 Y)]
          exact hfM Y)⟩
    exact h.locallyIntegrableOn O
  have heq := ae_eq_mul_of_integral_mul_laplacian_eq (μ := volume) hO hloc (U := extendBall W)
    (a := θ * κ) (κ := κ) (θ := θ) (lam := -lam) rfl
    (fun φ hφ hφc hφO => hweq φ hφ hφc (hφO.trans hO1)) hP
  have hall : ∀ᵐ X ∂volume.restrict O, -f X = θ * -lam ∧ θ / 2 ≤ f X := by
    rw [ae_restrict_iff' hO.measurableSet]
    filter_upwards [heq, hflow] with X h₁ h₂ hX
    exact ⟨h₁ hX, h₂ (hO1 hX)⟩
  have : (ae (volume.restrict O)).NeBot :=
    ae_restrict_neBot.2 (hO.measure_pos volume hOne).ne'
  obtain ⟨X, h₁, h₂⟩ := hall.exists
  have h : θ * (1 / 2) ≤ θ * lam := by linarith
  exact le_of_mul_le_mul_left h hθ

/-- **`λ ≥ 1 / 2`.** Let `θ > 0`. If a limit profile with the lower bound is the paraboloid
`W(X) = d_* (1 - |X|²)`, then `λ = 2 d κ d_* ≥ 1 / 2`. -/
theorem one_half_le_two_mul_mul_of_mem_limitProfilesLower {θ κ : ℝ} (hθ : 0 < θ)
    {W : C(closedBall (0 : Space d) 1, ℝ)} (hW : W ∈ limitProfilesLower d θ κ) {dstar : ℝ}
    (hWd : ∀ X : closedBall (0 : Space d) 1, W X = dstar * (1 - ‖(X : Space d)‖ ^ 2)) :
    1 / 2 ≤ 2 * d * κ * dstar := by
  refine one_half_le_of_mem_limitProfilesLower hθ hW isOpen_ball ⟨0, mem_ball_self one_pos⟩
    subset_rfl ((isWeakPoissonSolution_mul_one_sub_norm_sq κ dstar _).congr_ae
      (ae_of_all _ fun X hX => ?_))
  rw [extendBall_of_mem W (ball_subset_closedBall hX), hWd]

end SandpileBall
