import SandpilePercolationBall.Zd.Basic
import SandpilePercolationBall.Zd.Slope
import SandpilePercolationBall.Zd.Quad
import SandpilePercolationBall.Zd.Pole

/-!
# The sandpile on `ℤ^d`: proof of Theorem 1.2 along subsequences

This file proves Theorem 1.2 along subsequences (`SandpileZdStatement`) from:
* odometer existence (`Zd/Basic.lean`),
* subsequential limits and Lemma 9.3 (`Zd/Limit.lean`),
* Hausdorff convergence of the rescaled toppled and occupied sets, Lemma 9.4 (`Zd/Hausdorff.lean`),
* the pole radius `r_K = max_{X ∈ K} X_1` and depth coordinates (`Zd/Depth.lean`),
* the transverse slope and price bounds, Lemma 9.6 and (9.5) (`Zd/Slope.lean`),
* the transverse quadratic lower bound, Lemma 9.7 (`Zd/Quad.lean`), and
* the flat-pole input (`PoleInput`), which supplies the quadratic form near the `2d` poles and
  concludes that `K = closure {U > 0}` is not a closed Euclidean ball.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Existence of `t₀ ∈ (0, r_K)` with (9.5) and Lemma 9.7 -/

/-- From (9.5) at depth `t₁ = r_K / 2`, there exists `t₀ ∈ (0, r_K)` satisfying
`HasTransverseQuadBound`. -/
theorem IsOdometerLimitZd.exists_hasTransverseQuadBound (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hc : ContinuousOn U {0}ᶜ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < poleRadius (by omega) U ∧ HasTransverseQuadBound (by omega) U t₀ := by
  have hr : 0 < poleRadius (by omega) U := hU.poleRadius_pos hd hu hN hc
  have ht₁0 : 0 < poleRadius (by omega) U / 2 := half_pos hr
  have ht₁r : poleRadius (by omega) U / 2 < poleRadius (by omega) U := half_lt_self hr
  obtain ⟨-, -, t₀, ht₀0, ht₀t₁, -, hprice⟩ :=
    hU.exists_depthLimit_price_bound hd hu hN hc ht₁0 ht₁r
  refine ⟨t₀, ht₀0, ht₀t₁.trans ht₁r, fun i hi X hXt s₁ s₂ hs₁ hs₁₂ => ?_⟩
  let X₁ : Space d := WithLp.toLp 2 (Function.update X.ofLp i s₁)
  let X₂ : Space d := WithLp.toLp 2 (Function.update X.ofLp i s₂)
  have hagree : ∀ j, j ≠ i → X₂ j = X₁ j := fun j hj => by
    simp [X₁, X₂, Function.update_of_ne hj]
  have hX₁0 : X₁ ⟨0, by omega⟩ = t₀ := by
    have h0i : (⟨0, by omega⟩ : Fin d) ≠ i := hi.symm
    simpa [X₁, Function.update_of_ne h0i] using hXt
  have hX₁i : X₁ i = s₁ := by simp [X₁]
  have hX₂i : X₂ i = s₂ := by simp [X₂]
  have h := hprice i hi X₁ X₂ hagree hX₁0 (hX₁i.symm ▸ hs₁) (by rw [hX₁i, hX₂i]; exact hs₁₂)
  rwa [hX₁i, hX₂i] at h

/-- **Lemma 9.7 (unconditional form).** There exists `t₀ ∈ (0, r_K)` such that for every
`X ∈ ℝ^d` with `X_1 < t₀ / 3`,
`-(∑_{i ≠ 0} X_i²) / 2 ≤ Ũ(X) - (2d - 1) (X_1)_+² / 2`. -/
theorem IsOdometerLimitZd.exists_neg_transverse_sq_le_depthLimit_sub_quad (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hc : ContinuousOn U {0}ᶜ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < poleRadius (by omega) U ∧
      ∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
        -(∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, X i ^ 2) / 2 ≤
          depthLimit (by omega) U X - (2 * d - 1 : ℝ) * max (X ⟨0, by omega⟩) 0 ^ 2 / 2 := by
  obtain ⟨t₀, ht₀0, ht₀r, hbound⟩ := hU.exists_hasTransverseQuadBound hd hu hN hc
  exact ⟨t₀, ht₀0, ht₀r, fun X hX =>
    hU.neg_transverse_sq_le_depthLimit_sub_quad hd hu hN hc ht₀0 ht₀r hbound hX⟩

/-! ### Proof of Theorem 1.2 along subsequences -/

/-- The flat-pole input to Theorem 1.2 along subsequences: given a subsequential limit `U`
continuous off the origin and a depth `t₀ ∈ (0, r_K)` at which Lemma 9.7 holds, `U` has the flat
pole profile `(2d - 1) t_+² / 2` near each of the `2d` poles `± r_K e_i`, and consequently
`closure {U > 0}` is not a closed Euclidean ball. -/
def PoleInput (d : ℕ) : Prop :=
  ∀ (hd : 2 ≤ d) (u : ℕ → Site d → ℕ), (∀ n, IsOdometer (allOpen d) 0 n (u n)) →
    ∀ (N : ℕ → ℕ), StrictMono N →
    ∀ (U : Space d → ℝ), IsOdometerLimitZd d u N U → ContinuousOn U {0}ᶜ →
    ∀ (t₀ : ℝ), 0 < t₀ → t₀ < poleRadius (by omega) U →
      (∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
        -(∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, X i ^ 2) / 2 ≤
          depthLimit (by omega) U X - (2 * d - 1 : ℝ) * max (X ⟨0, by omega⟩) 0 ^ 2 / 2) →
      (∃ ε : ℝ, 0 < ε ∧
        ∀ i : Fin d, HasFlatPole d U (poleRadius (by omega) U) ε i 1 ∧
          HasFlatPole d U (poleRadius (by omega) U) ε i (-1)) ∧
      ∀ (c : Space d) (b : ℝ), closure {X : Space d | 0 < U X} ≠ Metric.closedBall c b

/-- Closed Hausdorff limits of the same sequence of sets coincide. -/
private lemma eq_of_tendsto_hausdorffEDist_zero {α : Type*} [MetricSpace α]
    {A : ℕ → Set α} {K L : Set α} (hK : IsClosed K) (hL : IsClosed L)
    (hAK : Tendsto (fun k => Metric.hausdorffEDist (A k) K) atTop (𝓝 0))
    (hAL : Tendsto (fun k => Metric.hausdorffEDist (A k) L) atTop (𝓝 0)) : K = L := by
  have hsum : Tendsto (fun k => Metric.hausdorffEDist (A k) K + Metric.hausdorffEDist (A k) L)
      atTop (𝓝 0) := by
    simpa using hAK.add hAL
  have hle : Metric.hausdorffEDist K L ≤ 0 := by
    refine ge_of_tendsto hsum (Eventually.of_forall fun k => ?_)
    calc Metric.hausdorffEDist K L
        ≤ Metric.hausdorffEDist K (A k) + Metric.hausdorffEDist (A k) L :=
          Metric.hausdorffEDist_triangle
      _ = Metric.hausdorffEDist (A k) K + Metric.hausdorffEDist (A k) L := by
          rw [Metric.hausdorffEDist_comm]
  have hcl : closure K = closure L :=
    Metric.hausdorffEDist_zero_iff_closure_eq_closure.1 (le_antisymm hle bot_le)
  rwa [hK.closure_eq, hL.closure_eq] at hcl

/-- **Theorem 1.2, along subsequences** (conditional on the flat-pole input `PoleInput`). -/
theorem sandpileZdStatement_of_pole (hd : 2 ≤ d) (hpole : PoleInput d) :
    SandpileZdStatement d hd := by
  refine ⟨exists_isOdometer_allOpen, fun u hu => ⟨?_, ?_, ?_⟩⟩
  · intro ψ hψ
    obtain ⟨ψ', hψ', U, hU, hc⟩ := exists_isOdometerLimitZd hd hu hψ
    exact ⟨ψ', hψ', U, hc, hU⟩
  · intro N hN U hc hU
    obtain ⟨t₀, ht₀0, ht₀r, hquad⟩ :=
      hU.exists_neg_transverse_sq_le_depthLimit_sub_quad hd hu hN hc
    obtain ⟨hflat, hne⟩ := hpole hd u hu N hN U hU hc t₀ ht₀0 ht₀r hquad
    exact ⟨poleRadius (by omega) U,
      hU.poleRadius_pos hd hu hN hc,
      hU.isGreatest_poleRadius hd hu hN hc,
      hU.tendsto_hausdorffEDist_pos hd hu hN hc,
      hU.tendsto_hausdorffEDist_heights_pos hd hu hN hc,
      hflat,
      hne⟩
  · intro N hN c b hball
    obtain ⟨ψ', hψ', U, hU, hc⟩ := exists_isOdometerLimitZd hd hu hN
    have hN' : StrictMono (N ∘ ψ') := hN.comp hψ'
    have hK : Tendsto (fun k => Metric.hausdorffEDist
        (scaledPosition d 0 ((N ∘ ψ') k) '' {x | 0 < u ((N ∘ ψ') k) x})
        (closure {X : Space d | 0 < U X})) atTop (𝓝 0) :=
      hU.tendsto_hausdorffEDist_pos hd hu hN' hc
    have hB : Tendsto (fun k => Metric.hausdorffEDist
        (scaledPosition d 0 ((N ∘ ψ') k) '' {x | 0 < u ((N ∘ ψ') k) x})
        (Metric.closedBall c b)) atTop (𝓝 0) :=
      hball.comp hψ'.tendsto_atTop
    have heq : closure {X : Space d | 0 < U X} = Metric.closedBall c b :=
      eq_of_tendsto_hausdorffEDist_zero isClosed_closure Metric.isClosed_closedBall hK hB
    obtain ⟨t₀, ht₀0, ht₀r, hquad⟩ :=
      hU.exists_neg_transverse_sq_le_depthLimit_sub_quad hd hu hN' hc
    exact (hpole hd u hu (N ∘ ψ') hN' U hU hc t₀ ht₀0 ht₀r hquad).2 c b heq

/-- The flat poles at all `2d` points `± r_K e_i` and the fact that the limit shape is not a
Euclidean ball, from the lower bound of Lemma 9.7: this is `PoleInput`. -/
theorem poleInput (d : ℕ) : PoleInput d := by
  intro hd u hu N hN U hU hc t₀ ht₀0 ht₀r hquad
  refine hU.exists_hasFlatPole_and_ne_closedBall_of_quad hd hu hN hc ht₀0 ht₀r fun X hX => ?_
  have hnorm : ‖X‖ ^ 2 - X ⟨0, by omega⟩ ^ 2 =
      ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, X i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  simpa [depthResidual] using hquad X hX

/-- **Theorem 1.2, along subsequences**: the statement `SandpileZdStatement`. -/
theorem sandpileZdStatement (hd : 2 ≤ d) : SandpileZdStatement d hd :=
  sandpileZdStatement_of_pole hd (poleInput d)

end SandpileBall
