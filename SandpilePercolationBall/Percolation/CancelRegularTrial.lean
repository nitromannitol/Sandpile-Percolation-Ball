import SandpilePercolationBall.Percolation.CancelRegularLocal
import SandpilePercolationBall.LocalDensity.PassRegularTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The local supply tests succeed with positive probability

Section 5 of the proof, "A supply of bonds": "The error in membership or a fixed tolerance in the
drop has stretched exponential probability ... Use nested smaller neighborhoods of positive
probability."

* *Smaller neighbourhoods.* If the supply event `{(0, i) open, 0 ∈ V, bypass of length ≤ B,
  drop in B(ζ, r)}` has positive probability, so does the supply event with the smaller ball
  `B(ζ, r - η)` for some `η > 0`: the ball `B(ζ, r)` is the increasing union of the balls
  `B(ζ, r - 1/(k + 1))`.
* *Trials.* Fix a ball `B(ζ, ρ)` and a tolerance `ε > 0`. For all large radii `n` and every site
  `x`, the local test at `x` with the ball `B(ζ, ρ + ε)` passes with probability at least half
  the probability `m` of the supply event with the ball `B(ζ, ρ)`. Indeed the supply event at
  `x` has probability `m` by translation invariance; choose `T₀` so large that the connectivity
  threshold at `x` exceeds `T₀`, or some scale `s ≥ T₀` is bad at `x`, with probability at most
  `m / 2` (exponential and stretched exponential tails); outside these events and a null set,
  the local drop is within `d K T₀ n^{-1/8} ≤ ε` of the drop of the coordinate lift once `n` is
  large, so the supply event at `x` implies the local test.

## Main statements

* `exists_pos_measure_supplyEvent_ball_sub`: smaller neighbourhoods.
* `exists_measureReal_localSupplyTest_ge`: the trials succeed with probability at least `m / 2`.
-/

open MeasureTheory Filter Metric Topology

namespace SandpileBall

variable {d : ℕ}

/-- **Smaller neighbourhoods.** If the supply event with the ball `B(ζ, r)` has positive
probability, so does the supply event with the ball `B(ζ, r - η)` for some `η > 0`. -/
theorem exists_pos_measure_supplyEvent_ball_sub {p : unitInterval} {i : Fin d} {ζ : Space d}
    {r : ℝ} {B : ℕ} (h : 0 < percolation d p (supplyEvent i (ball ζ r) B)) :
    ∃ η : ℝ, 0 < η ∧ 0 < percolation d p (supplyEvent i (ball ζ (r - η)) B) := by
  by_contra hcon
  push Not at hcon
  have hsub : supplyEvent i (ball ζ r) B ⊆
      ⋃ k : ℕ, supplyEvent i (ball ζ (r - 1 / ((k : ℝ) + 1))) B := by
    rintro ω ⟨h₁, h₂, h₃, h₄⟩
    rw [mem_ball] at h₄
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h₄)
    exact Set.mem_iUnion.2 ⟨k, h₁, h₂, h₃, by rw [mem_ball]; linarith⟩
  have h0 : percolation d p (⋃ k : ℕ, supplyEvent i (ball ζ (r - 1 / ((k : ℝ) + 1))) B) = 0 :=
    measure_iUnion_null fun k => nonpos_iff_eq_zero.1 (hcon _ (by positivity))
  exact absurd (measure_mono_null hsub h0) h.ne'

/-- A function tending to `0` at infinity is eventually at most any positive bound. -/
private lemma eventually_le_of_tendsto_zero_trial {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {m : ℝ} (hm : 0 < m) : ∀ᶠ T in atTop, f T ≤ m :=
  ((tendsto_order.1 hf).2 m hm).mono fun _ h => h.le

/-- **The local trials succeed with positive probability.** In dimension `d ≥ 2`, with
`θ(p) > 0` and `a > 0`, assume the good-cube and density estimates, and random Green scales
`M(y)` with `ℙ(M(y) ≥ R) ≤ C_g exp(-R^c / C_g)` such that almost surely a normalized Green function
exists and every one satisfies `(dg)` beyond the thresholds `max (M(y), 1)`. Let `m` be the
probability of the supply event with the ball `B(ζ, ρ)` and let `ε > 0`. Then for all large `n`
and every site `x`, the local test of radius `n` at `x` with the ball `B(ζ, ρ + ε)` passes with
probability at least `m / 2`. -/
theorem exists_measureReal_localSupplyTest_ge (hd : 2 ≤ d) {p : unitInterval}
    (hθ : 0 < percolationProbability d p) (hgood : GoodCubeEstimate d p)
    (hdens : ClusterDensityEstimate d p) {a Cg c : ℝ} (ha : 0 < a) (hCg : 0 < Cg) (hc : 0 < c)
    {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    (hMae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1)
    (i : Fin d) (B : ℕ) (ζ : Space d) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ x : Site d,
      (percolation d p).real (supplyEvent i (ball ζ ρ) B) / 2 ≤
        (percolation d p).real (localSupplyTest i (ball ζ (ρ + ε)) B n x) := by
  set μ := percolation d p with hμ
  set m := μ.real (supplyEvent i (ball ζ ρ) B) with hm
  by_cases hm0 : m ≤ 0
  · exact ⟨0, fun n _ x => le_trans (by linarith) measureReal_nonneg⟩
  push Not at hm0
  obtain ⟨K, T₁, hK, hT₁, hcmp⟩ :=
    exists_norm_liftDrop_sub_localDrop_le hd ha hθ (densityConstant d 10) Cg
  obtain ⟨A₁, hA₁, hconn⟩ := exists_measureReal_le_connThreshold_le hgood
  obtain ⟨A₂, b, hA₂, hb, hscale⟩ := exists_measure_not_isGoodScale_le hd hdens hCg hc hM
  -- the threshold `T₀`
  have ht₁ : Tendsto (fun T : ℝ => A₁ * Real.exp (-T / A₁)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hA₁)
    simpa [Function.comp_def, neg_div] using h.const_mul A₁
  have ht₂ : Tendsto (fun T : ℝ => A₂ * Real.exp (-(T ^ b) / A₂)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hb).atTop_div_const hA₂)
    simpa [Function.comp_def, neg_div] using h.const_mul A₂
  obtain ⟨T₀, ⟨⟨h₁T, h₂T⟩, hT₀⟩⟩ := ((eventually_le_of_tendsto_zero_trial ht₁
    (by linarith : 0 < m / 4)).and (eventually_le_of_tendsto_zero_trial ht₂
    (by linarith : 0 < m / 4))).and (eventually_ge_atTop (max T₁ 1)) |>.exists
  have hT₀1 : T₁ ≤ T₀ := (le_max_left _ _).trans hT₀
  have hT₀2 : 1 ≤ T₀ := (le_max_right _ _).trans hT₀
  -- the radius `n₀`
  have hdec : Tendsto (fun n : ℕ => (d : ℝ) * (K * T₀ * (n : ℝ) ^ (-(1 / 8 : ℝ)))) atTop
      (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul (K * T₀) |>.const_mul (d : ℝ)
    simpa [Function.comp_def] using h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((((tendsto_order.1 hdec).2 ε hε).and
    (eventually_ge_atTop ⌈4 * T₀⌉₊)).and (eventually_ge_atTop B))
  refine ⟨n₀, fun n hn x => ?_⟩
  obtain ⟨⟨herr, h4n⟩, hBn⟩ := hn₀ n hn
  have h4T : 4 * T₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h4n)
  -- the events
  set E := shiftConfig x ⁻¹' supplyEvent i (ball ζ ρ) B with hE
  set N₀ : Set (Config d) := {ω | ¬ (((∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1) ∧
      ∀ z : Site d, ∀ᶠ N in atTop, IsPreGoodCube ω z N)} with hN₀
  set C₁ : Set (Config d) := {ω | T₀ ≤ (connThreshold ω x : ℝ)} with hC₁
  set C₂ : Set (Config d) := {ω | ∃ s ≥ T₀, ¬ IsGoodScale ω (percolationProbability d p)
    (densityConstant d 10) (fun y => max (M y ω) 1) x s} with hC₂
  have hEm : μ.real E = m := by
    have h := measurePreserving_shiftConfig p x
    rw [← coe_shiftConfigEquiv] at h
    rw [hm, measureReal_def, measureReal_def, hE, ← coe_shiftConfigEquiv,
      h.measure_preimage_equiv]
  have hN₀0 : μ.real N₀ = 0 := by
    have h := ae_iff.1 (hMae.and (ae_forall_eventually_isPreGoodCube hgood))
    rw [measureReal_def, hN₀, h, ENNReal.toReal_zero]
  have hC₁le : μ.real C₁ ≤ A₁ * Real.exp (-T₀ / A₁) := hconn x T₀
  have hC₂le : μ.real C₂ ≤ A₂ * Real.exp (-(T₀ ^ b) / A₂) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hscale x T₀ hT₀2)
  -- the supply event at `x` implies the local test, outside `N₀ ∪ C₁ ∪ C₂`
  have hsub : E ⊆ localSupplyTest i (ball ζ (ρ + ε)) B n x ∪ (N₀ ∪ C₁ ∪ C₂) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨hT, ⟨hωN, hωC₁⟩, hωC₂⟩ := hcon
    have hreg := not_not.1 hωN
    obtain ⟨⟨⟨g, hg⟩, hG⟩, hfin⟩ := hreg
    have hconnx : (connThreshold ω x : ℝ) ≤ T₀ := le_of_lt (not_le.1 hωC₁)
    have hgoodx : ∀ s ≥ T₀, IsGoodScale ω (percolationProbability d p) (densityConstant d 10)
        (fun y => max (M y ω) 1) x s := fun s hs => by
      by_contra h'
      exact hωC₂ ⟨s, hs, h'⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_preimage_shiftConfig_supplyEvent.1 hω
    have hdrop := (hcmp ω g _ hg (hG g hg) x T₀ hT₀1 hgoodx (hfin x) hconnx n h4T i).2
    exact hT (mem_localSupplyTest_of_supply (by omega)
      (fun hx hxi => (hdrop hx hxi).trans herr.le) h₁ h₂ h₃ h₄)
  have hbad : μ.real (N₀ ∪ C₁ ∪ C₂) ≤ m / 2 := by
    calc μ.real (N₀ ∪ C₁ ∪ C₂) ≤ μ.real N₀ + μ.real C₁ + μ.real C₂ :=
          (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
      _ ≤ 0 + A₁ * Real.exp (-T₀ / A₁) + A₂ * Real.exp (-(T₀ ^ b) / A₂) := by
          rw [hN₀0]
          exact add_le_add (add_le_add le_rfl hC₁le) hC₂le
      _ ≤ m / 2 := by linarith
  have hmain : m ≤ μ.real (localSupplyTest i (ball ζ (ρ + ε)) B n x) + m / 2 :=
    calc m = μ.real E := hEm.symm
      _ ≤ μ.real (localSupplyTest i (ball ζ (ρ + ε)) B n x ∪ (N₀ ∪ C₁ ∪ C₂)) :=
          measureReal_mono hsub
      _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add le_rfl hbad)
  linarith

end SandpileBall
