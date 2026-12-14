import SandpilePercolationBall.LocalDensity.AssemblyTests
import SandpilePercolationBall.LocalDensity.StationaryThreshold
import SandpilePercolationBall.LocalDensity.SlopeVolumeErgodic
import SandpilePercolationBall.Percolation.Uniqueness
import SandpilePercolationBall.Percolation.DensityThreshold
import SandpilePercolationBall.Green.Asymptotics
import SandpilePercolationBall.Shape.Environment

/-!
# The local density theorem from the propositions

**Theorem** (`local_density_of_props`). Given the published inputs, the row property, the test
proposition (Proposition `test`) and the median limit for the constant `λ`, almost surely every
scaled limit `W` of integer potentials whose Laplacians are stable and burnable solves
`-κ ΔW = λ` weakly.

The argument is by contradiction, for `ω` in an event of full probability assembled from
countably many almost sure statements, indexed by gap data `D` (rational, `GapData`), rational
densities `α` and integer constants `C`.

1. If `W` is not a weak solution, there is gap data `D` for `W`: a sign `ε`, `β > 0`, a ball
   `B̄_ρ(X₀) ⊆ O`, a harmonic quadratic `P` and `t = λ + ε β`, such that `ε (W - P_t)` exceeds
   its boundary values at `X₀` by `β ρ² / (8 d κ)`, and `|∇W| ≥ 2 c_*` on the ball
   (`exists_gap_point_of_not_isWeakPoissonSolution`); moreover `W` is `C¹`
   (`exists_forcing_density`).
2. With `ζ = χ = β / (16 d κ C')` (`GapData.gridStep`), for every large `m` and then all large
   `k` there are at least `c₀ R_k^d` centres `z` carrying rounded slopes `b_z ∈ ζ m ℤ^d` which
   satisfy every requirement of Proposition `test` with `η = β / (8 d κ)`, except possibly the
   torsion tests and the bound `q` on the local Haar probability (`exists_test_centres`).
3. The centres `z` at which one of these fails are those with `θ_z ω` in the event
   `badCentreSet`. Its probability tends to zero along the median sequence `m_j`
   (`tendsto_measure_not_isTorsionGoodAt`, `tendsto_measure_haarBadSet`), so by the ergodic
   theorem at a fixed large `m = m_j` fewer than `c₀ R_k^d / 4` centres are discarded
   (`ae_eventually_card_le_of_shiftConfig_mem`).
4. The remaining `3 c₀ R_k^d / 4 ≥ α R_k^d` centres contradict Proposition `test`.
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Constants attached to gap data -/

namespace GapData

variable (D : GapData d)

/-- The constant `3 √d + 2 |t| + 3 |t| / (2 d κ) + |λ| + 1` of the membership estimate. -/
noncomputable def memConst (lam κ : ℝ) : ℝ :=
  √d * 3 + 2 * |D.t lam| + 3 * |D.t lam| / (2 * d * κ) + |lam| + 1

/-- The lattice step `ζ = β / (16 d κ C')` of the rounded slopes, with `C'` the constant of the
membership estimate; it also serves as the tolerance `χ` of the torsion tests. -/
noncomputable def gridStep (lam κ : ℝ) : ℝ := D.β / (16 * d * κ * D.memConst lam κ)

theorem memConst_pos {lam κ : ℝ} (hκ : 0 < κ) : 0 < D.memConst lam κ := by
  unfold memConst
  positivity

theorem gridStep_pos (hd : 0 < d) {lam κ : ℝ} (hκ : 0 < κ) (hβ : 0 < D.β) :
    0 < D.gridStep lam κ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hβ' : (0 : ℝ) < D.β := Rat.cast_pos.2 hβ
  have := D.memConst_pos (lam := lam) hκ
  unfold gridStep
  positivity

/-- With `χ = ζ = gridStep`, the smallness condition of the membership estimate holds with
equality. -/
theorem memConst_mul_gridStep_add (hd : 0 < d) {lam κ : ℝ} (hκ : 0 < κ) :
    D.memConst lam κ * (D.gridStep lam κ + D.gridStep lam κ) = D.β / (8 * d * κ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have := D.memConst_pos (lam := lam) hκ
  unfold gridStep
  field_simp
  ring

end GapData

/-! ### The events and the countable index set -/

/-- The centres to discard, seen from the centre: the origin is a cluster site at which the
torsion tests fail, or the local Haar probability of the test event `B_0(η / 2)` exceeds `q`. -/
def badCentreSet (κ χ lam η q : ℝ) (A m : ℕ) : Set (Config d) :=
  {ω | 0 ∈ infiniteCluster ω ∧ ¬ IsTorsionGoodAt ω κ χ A m 0} ∪ haarBadSet A m lam (η / 2) q

theorem measurableSet_badCentreSet (κ χ lam η q : ℝ) (A m : ℕ) :
    MeasurableSet (badCentreSet (d := d) κ χ lam η q A m) :=
  (measurableSet_mem_infiniteCluster_and_not_isTorsionGoodAt_zero κ χ A m).union
    (measurableSet_haarBadSet A m lam (η / 2) q)

/-- The conclusion of Proposition `test` for one configuration `ω`: for every coordinate lift
`Φ` and all large `n`, with `R = n^{1/d}`, there is no set of at least `α R^d` centres with
slopes satisfying the requirements of the proposition. -/
def NoTestCentres (ω : Config d) (κ : ℝ) (A : ℕ) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ)
    (t lam α ζ η C q : ℝ) (m : ℕ) (cstar : ℝ) : Prop :=
  ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ →
    ∀ᶠ n : ℕ in atTop, ¬ ∃ (Z : Finset (Site d)) (b : Site d → Space d),
      α * scale d n ^ d ≤ Z.card ∧ ∀ z ∈ Z,
        z ∈ infiniteCluster ω ∧
        dist (toEuclidean z) (scale d n • X₀) + torsionRadius d A * m ≤ scale d n * ρ ∧
        localHaar ω z m A (testEvent ω z m lam (η / 2)) ≤ ENNReal.ofReal q ∧
        (∃ k : Site d, b z = (ζ * m) • toEuclidean k) ∧
        ‖b z‖ ≤ C * scale d n ∧
        (∀ y ∈ Z, ‖b z - b y‖ ≤ C * (dist (toEuclidean z) (toEuclidean y) + m)) ∧
        cstar * scale d n ≤ ‖testSlope κ X₀ ρ P t (scale d n) z (b z)‖ ∧
        testPhase ω (tangentSolution ω X₀ ρ P t (scale d n)) Φ t A m z (b z) ∈
          testEvent ω z m lam η

/-- Proposition `test`, with its conclusion written as `NoTestCentres`. -/
theorem PropTest.exists_ae_noTestCentres {p : unitInterval} {κ : ℝ} {A : ℕ}
    (htest : PropTest d p κ A) {X₀ : Space d} {ρ : ℝ} {P : Space d → ℝ} (hρ : 0 < ρ)
    (hP : IsHarmonicQuadratic P) (t lam α ζ η C : ℝ) (hα : 0 < α) (hζ : 0 < ζ) (hη : 0 < η)
    (hC : 0 < C) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ cstar : ℝ, 0 < cstar → ∀ᵐ ω ∂percolation d p,
        NoTestCentres ω κ A X₀ ρ P t lam α ζ η C q m cstar :=
  htest X₀ ρ P hρ hP t lam α ζ η C hα hζ hη hC

/-- The admissible indices `(D, α, C)`: gap data with `β, ρ, c_* > 0`, and `α, C > 0`. -/
def IsAdmissibleIndex (i : GapData d × ℚ × ℕ) : Prop :=
  0 < i.1.β ∧ 0 < i.1.radius ∧ 0 < i.1.cstar ∧ 0 < i.2.1 ∧ 0 < i.2.2

/-! ### The argument for one configuration -/

/-- **The local density property of one configuration.** Let `ω` satisfy the Green function and
density inputs, carry coordinate lifts, satisfy the stationary threshold properties `hT` with
the slope-volume count `hcount`, the counting bounds `hbad` for the events `badCentreSet` with
data `q` along `m_j`, and the conclusions `htest` of Proposition `test` beyond `m₀`. If the
probabilities of the events `badCentreSet` tend to zero along `m_j`, then `ω` has the local
density property. -/
theorem hasLocalDensity_of_forall (hd : 2 ≤ d) {p : unitInterval} {θ κ lam : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) {A : ℕ} {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω)
    (hdens : HasDensityInput d θ ω)
    (hlift : ∀ x ∈ infiniteCluster ω, ∃ Φ : Site d → Space d, IsCoordinateLift ω x Φ)
    {T : Config d → ℝ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hT1 : ∀ ω', 1 ≤ T ω')
    (hT : ∀ x ∈ infiniteCluster ω, ∀ s : ℝ, T (shiftConfig x ω) ≤ s →
      LocalLiftProps ω x s (1 / (48 * d)) C₁)
    {I : ℕ → ℝ} (hI : Tendsto I atTop (𝓝 0))
    (hcount : ∀ (T₀ : ℕ) (c ρ K : ℝ), 0 < c → 0 < ρ → 0 ≤ K →
      (2 * ρ + 1) ^ d * K ^ d * I T₀ < c ^ d / 2 →
      ∀ᶠ R in atTop, ∀ (A : Finset (Site d)) (𝒮 : Site d → Set (Space d)),
        (∀ x ∈ A, ∀ i, |(x i : ℝ)| ≤ ρ * R) →
        closedBall (0 : Space d) (c * R) ⊆ ⋃ x ∈ A, 𝒮 x →
        (∀ x ∈ A, ∀ b ∈ 𝒮 x, ∀ b' ∈ 𝒮 x, dist b b' ≤ K * T (shiftConfig x ω)) →
        ∃ B ⊆ A, c ^ d / (2 * (K * T₀) ^ d) * R ^ d ≤ B.card ∧
          ∀ x ∈ B, (𝒮 x).Nonempty ∧ T (shiftConfig x ω) ≤ T₀)
    {q : GapData d × ℚ × ℕ → ℝ} {m₀ : GapData d × ℚ × ℕ → ℕ} {ms : ℕ → ℕ}
    (hms : StrictMono ms)
    (hbadlim : ∀ i, IsAdmissibleIndex i → Tendsto (fun j => (percolation d p).real
      (badCentreSet κ (i.1.gridStep lam κ) lam (i.1.β / (8 * d * κ)) (q i) A (ms j)))
      atTop (𝓝 0))
    (hbad : ∀ (i : GapData d × ℚ × ℕ) (j : ℕ), ∀ ρ a : ℝ, 0 < ρ → (2 * ρ + 1) ^ d *
        (percolation d p).real
          (badCentreSet κ (i.1.gridStep lam κ) lam (i.1.β / (8 * d * κ)) (q i) A (ms j)) < a →
      ∀ᶠ R : ℝ in atTop, ∀ F : Finset (Site d), (∀ x ∈ F, ∀ l, |(x l : ℝ)| ≤ ρ * R) →
        (∀ x ∈ F, shiftConfig x ω ∈
          badCentreSet κ (i.1.gridStep lam κ) lam (i.1.β / (8 * d * κ)) (q i) A (ms j)) →
        (F.card : ℝ) ≤ a * R ^ d)
    (htest : ∀ (i : GapData d × ℚ × ℕ) (m : ℕ), IsAdmissibleIndex i → m₀ i ≤ m →
      NoTestCentres ω κ A i.1.X₀ i.1.ρ i.1.poly.toFun (i.1.t lam) lam i.2.1
        (i.1.gridStep lam κ) (i.1.β / (8 * d * κ)) i.2.2 (q i) m i.1.cstar) :
    HasLocalDensity d κ lam ω := by
  classical
  intro N hN O hO v W hW hstab hconv
  by_contra hnot
  have hd0 : 0 < d := by omega
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN
  obtain ⟨D, hDε, hDβ, hDρ, hDc, hDO, hDgap, hDgrad⟩ :=
    exists_gap_point_of_not_isWeakPoissonSolution hd hθ hκ hgreen hdens hN hO hW hstab hconv
      hnot
  obtain ⟨-, -, -, -, hC1, -⟩ :=
    exists_forcing_density hd hθ hκ hgreen hdens hN hO hW hstab hconv
  -- a coordinate lift centred at the origin
  obtain ⟨k₀, hk₀⟩ :=
    (hdens.eventually_forall_exists_dist_lt hθ hR isCompact_singleton one_pos).exists
  obtain ⟨y₀, hy₀V, -⟩ := hk₀ 0 (Set.mem_singleton 0)
  obtain ⟨Φ, hΦ⟩ := hlift y₀ hy₀V
  have hΦ0 : IsCoordinateLift ω 0 Φ := hΦ.of_center
  -- the centres
  have hζ := D.gridStep_pos hd0 (lam := lam) hκ hDβ
  obtain ⟨c₀, C₀, hc₀, hC₀, T₀, hcent⟩ := exists_test_centres hd hθ hκ hgreen hdens hΦ0 hC₁
    hT1 hT hI hcount hR hO hC1 hstab hconv D hDε hDβ hDρ hDc hDO hDgap hDgrad hζ
    (D.memConst_mul_gridStep_add hd0 hκ).le A
  -- the index
  obtain ⟨α, hα0, hα⟩ := exists_rat_btwn (half_pos hc₀)
  obtain ⟨C, hC⟩ := exists_nat_gt C₀
  have hadm : IsAdmissibleIndex (D, α, C) :=
    ⟨hDβ, hDρ, hDc, Rat.cast_pos.1 hα0, Nat.cast_pos.1 (hC₀.trans hC)⟩
  -- the radius `m = m_j`
  have hρ : 0 < D.ρ := Rat.cast_pos.2 hDρ
  have hβ : (0 : ℝ) < D.β := Rat.cast_pos.2 hDβ
  have hρ' : 0 < ‖D.X₀‖ + D.ρ := by positivity
  have hj₁ : ∀ᶠ j in atTop, (2 * (‖D.X₀‖ + D.ρ) + 1) ^ d * (percolation d p).real
      (badCentreSet κ (D.gridStep lam κ) lam (D.β / (8 * d * κ)) (q (D, α, C)) A (ms j)) <
      c₀ / 4 := by
    have h := (hbadlim _ hadm).const_mul ((2 * (‖D.X₀‖ + D.ρ) + 1) ^ d)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  have hj₄ : ∀ᶠ j in atTop,
      8 * d * κ * (√d * 3 + 2 * |D.t lam| + 3 * |D.t lam| / (2 * d * κ) + |lam| + 1) <
        D.β * (ms j : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp hms.tendsto_atTop).const_mul_atTop hβ).eventually
      (eventually_gt_atTop _)
  obtain ⟨j, hj₁, hj₂, hj₃, hj₄⟩ := (hj₁.and ((hms.tendsto_atTop.eventually_ge_atTop
    (m₀ (D, α, C))).and ((hms.tendsto_atTop.eventually_ge_atTop T₀).and hj₄))).exists
  -- the scale `k`
  obtain ⟨k, ⟨B, bz, hBcard, hbox, hB⟩, hkbad, hktest, hRk⟩ := ((hcent (ms j) hj₃ hj₄).and
    ((hR.eventually (hbad (D, α, C) j _ _ hρ' hj₁)).and
      ((hN.eventually (htest (D, α, C) (ms j) hadm hj₂ Φ hΦ0)).and
        (hR.eventually_gt_atTop 0)))).exists
  apply hktest
  set Bad := badCentreSet (d := d) κ (D.gridStep lam κ) lam (D.β / (8 * d * κ)) (q (D, α, C)) A
    (ms j) with hBad
  refine ⟨B.filter fun z => shiftConfig z ω ∉ Bad, bz, ?_, fun z hz => ?_⟩
  · -- the number of remaining centres
    have hsplit := Finset.card_filter_add_card_filter_not (s := B)
      (fun z => shiftConfig z ω ∈ Bad)
    have hcard := hkbad (B.filter fun z => shiftConfig z ω ∈ Bad)
      (fun x hx => hbox x (Finset.mem_filter.1 hx).1) (fun x hx => (Finset.mem_filter.1 hx).2)
    have hsplit' : ((B.filter fun z => shiftConfig z ω ∈ Bad).card : ℝ) +
        ((B.filter fun z => shiftConfig z ω ∉ Bad).card : ℝ) = B.card := by
      exact_mod_cast hsplit
    have hRd : 0 ≤ scale d (N k) ^ d := pow_nonneg hRk.le d
    have hαR : (α : ℝ) * scale d (N k) ^ d ≤ c₀ / 2 * scale d (N k) ^ d :=
      mul_le_mul_of_nonneg_right hα.le hRd
    have hc₀R : 0 ≤ c₀ * scale d (N k) ^ d := mul_nonneg hc₀.le hRd
    linarith
  · -- the requirements at a remaining centre
    obtain ⟨hzB, hzgood⟩ := Finset.mem_filter.1 hz
    obtain ⟨hzV, hzm, hgrid, hnorm, hlip, hslope, hphase⟩ := hB z hzB
    rw [hBad, badCentreSet, Set.mem_union, not_or] at hzgood
    obtain ⟨hg₁, hg₂⟩ := hzgood
    have htors : IsTorsionGoodAt ω κ (D.gridStep lam κ) A (ms j) z := by
      rw [← isTorsionGoodAt_shiftConfig_zero_iff]
      by_contra h
      exact hg₁ ⟨mem_infiniteCluster_shiftConfig.2 (by rwa [zero_add]), h⟩
    rw [mem_haarBadSet_shiftConfig_iff, not_lt] at hg₂
    have hCR : C₀ * scale d (N k) ≤ (C : ℝ) * scale d (N k) :=
      mul_le_mul_of_nonneg_right hC.le hRk.le
    refine ⟨hzV, hzm, hg₂, hgrid, hnorm.trans hCR, fun y hy => (hlip y
      (Finset.mem_filter.1 hy).1).trans (mul_le_mul_of_nonneg_right hC.le (by positivity)),
      hslope, hphase htors⟩

/-! ### The local density theorem -/

/-- **Local density from the propositions.** Given the good-cube and Green function estimates and
the density tail, the row property, the test proposition and the median limit for `lam`, almost
surely scaled limits of integer potentials whose Laplacians are stable and burnable on the
infinite cluster solve `-κ ΔW = lam`. -/
theorem local_density_of_props (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdensity : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ)
    {A K₀ : ℕ} {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K₀ E)
    (htest : PropTest d p κ A) {lam : ℝ} (hmed : MedianLimit d p lam) :
    ∀ᵐ ω ∂(percolation d p),
        ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
        ∀ (O : Set (Space d)), IsOpen O →
        ∀ (v : ℕ → Site d → ℤ) (W : Space d → ℝ), ContinuousOn W O →
          (∀ (c : Space d) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ O →
            ∀ᶠ k in atTop,
              IsStableOn ω (laplacian ω (v k))
                  {x | x ∈ infiniteCluster ω ∧
                    (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r} ∧
                IsBurnable ω (laplacian ω (v k))
                  {x | x ∈ infiniteCluster ω ∧
                    (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r}) →
          (∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
              |(v k x : ℝ) / scale d (N k) ^ 2 - W ((scale d (N k))⁻¹ • toEuclidean x)| < ε) →
          IsWeakPoissonSolution κ lam W O := by
  have hd0 : 0 < d := by omega
  have hκ0 : 0 < κ := hκ.1
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  -- the inputs
  have hin : ∀ᵐ ω ∂percolation d p, HasGreenInput d (percolationProbability d p * κ) ω ∧
      HasDensityInput d (percolationProbability d p) ω := by
    obtain ⟨C, C₁, hC, hC₁, hG⟩ := ae_hasGreenAsymptotics hd hgreen
    obtain ⟨C₂, hC₂, hD⟩ := ae_forall_hasDensityAt_of_threshold (by omega) hdensity
    filter_upwards [hG, hD] with ω hGω hDω
    exact ⟨⟨C, C₁, hC, hC₁, hGω⟩, ⟨C₂, hC₂, hDω⟩⟩
  -- the stationary threshold
  obtain ⟨C₁, hC₁, hTh⟩ := exists_stationaryThreshold hd hθ hκ0 hdensity hgreen
  obtain ⟨T, hTm, hT1, hTint, hTae⟩ := hTh (1 / (48 * d)) (by positivity)
  have hI : Tendsto (fun T₀ : ℕ => ∫ ω, tailPow T T₀ ω ∂percolation d p) atTop (𝓝 0) :=
    (tendsto_integral_tailPow hTm.aemeasurable hTint).comp tendsto_natCast_atTop_atTop
  obtain ⟨ms, hms, hmedlim⟩ := hmed
  -- the choice of `q` and `m₀` in Proposition `test`
  have hex : ∀ i : GapData d × ℚ × ℕ, ∃ qm : ℝ × ℕ, IsAdmissibleIndex i → 0 < qm.1 ∧
      ∀ m : ℕ, qm.2 ≤ m → ∀ᵐ ω ∂percolation d p,
        NoTestCentres ω κ A i.1.X₀ i.1.ρ i.1.poly.toFun (i.1.t lam) lam i.2.1
          (i.1.gridStep lam κ) (i.1.β / (8 * d * κ)) i.2.2 qm.1 m i.1.cstar := by
    intro i
    by_cases hi : IsAdmissibleIndex i
    · obtain ⟨hβ, hρ, hc, hα, hC⟩ := hi
      have hβ' : (0 : ℝ) < i.1.β := Rat.cast_pos.2 hβ
      have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd0
      obtain ⟨q₀, hq₀, hq⟩ := htest.exists_ae_noTestCentres (X₀ := i.1.X₀)
        (Rat.cast_pos.2 hρ) i.1.poly.isHarmonicQuadratic (i.1.t lam) lam i.2.1
        (i.1.gridStep lam κ) (i.1.β / (8 * d * κ)) i.2.2 (Rat.cast_pos.2 hα)
        (i.1.gridStep_pos hd0 hκ0 hβ) (by positivity) (Nat.cast_pos.2 hC)
      obtain ⟨m₀, hm₀⟩ := hq q₀ hq₀ le_rfl
      exact ⟨(q₀, m₀), fun _ => ⟨hq₀, fun m hm => hm₀ m hm _ (Rat.cast_pos.2 hc)⟩⟩
    · exact ⟨(1, 0), fun h => absurd h hi⟩
  choose qm hqm using hex
  -- the bad centres are rare
  have hbadlim : ∀ i, IsAdmissibleIndex i → Tendsto (fun j => (percolation d p).real
      (badCentreSet κ (i.1.gridStep lam κ) lam (i.1.β / (8 * d * κ)) (qm i).1 A (ms j)))
      atTop (𝓝 0) := by
    intro i hi
    have hβ' : (0 : ℝ) < i.1.β := Rat.cast_pos.2 hi.1
    have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd0
    have h₁ := (tendsto_measure_not_isTorsionGoodAt hd hθ hκ0 hin
      (i.1.gridStep_pos hd0 (lam := lam) hκ0 hi.1) A).comp hms.tendsto_atTop
    have h₂ := tendsto_measure_haarBadSet hrow hms hmedlim
      (η := i.1.β / (8 * d * κ) / 2) (by positivity) (hqm i hi).1
    have h₃ : Tendsto (fun j => percolation d p (badCentreSet κ (i.1.gridStep lam κ) lam
        (i.1.β / (8 * d * κ)) (qm i).1 A (ms j))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h₁.add h₂) (fun _ => zero_le) (fun _ => measure_union_le _ _)
    have h₄ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₃
    rw [ENNReal.toReal_zero] at h₄
    exact h₄
  -- the countably many almost sure statements
  have hbadae : ∀ᵐ ω ∂percolation d p, ∀ (i : GapData d × ℚ × ℕ) (j : ℕ), ∀ ρ a : ℝ,
      0 < ρ → (2 * ρ + 1) ^ d * (percolation d p).real
          (badCentreSet κ (i.1.gridStep lam κ) lam (i.1.β / (8 * d * κ)) (qm i).1 A (ms j)) <
        a → ∀ᶠ R : ℝ in atTop, ∀ F : Finset (Site d), (∀ x ∈ F, ∀ l, |(x l : ℝ)| ≤ ρ * R) →
          (∀ x ∈ F, shiftConfig x ω ∈ badCentreSet κ (i.1.gridStep lam κ) lam
            (i.1.β / (8 * d * κ)) (qm i).1 A (ms j)) → (F.card : ℝ) ≤ a * R ^ d := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact ae_eventually_card_le_of_shiftConfig_mem (measurableSet_badCentreSet _ _ _ _ _ _ _)
  have htestae : ∀ᵐ ω ∂percolation d p, ∀ (i : GapData d × ℚ × ℕ) (m : ℕ),
      IsAdmissibleIndex i → (qm i).2 ≤ m →
        NoTestCentres ω κ A i.1.X₀ i.1.ρ i.1.poly.toFun (i.1.t lam) lam i.2.1
          (i.1.gridStep lam κ) (i.1.β / (8 * d * κ)) i.2.2 (qm i).1 m i.1.cstar := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro m
    by_cases h : IsAdmissibleIndex i ∧ (qm i).2 ≤ m
    · filter_upwards [(hqm i h.1).2 m h.2] with ω hω _ _ using hω
    · exact Eventually.of_forall fun ω h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  filter_upwards [hin, hTae, ae_exists_isCoordinateLift hd hθ hκ0 hdensity hgreen,
    ae_eventually_exists_card_le p hTm.aemeasurable hTint, hbadae, htestae]
    with ω hinω hTω hliftω hcountω hbadω htestω
  exact hasLocalDensity_of_forall hd hθ hκ0 hinω.1 hinω.2 hliftω hC₁.le hT1 hTω hI hcountω hms
    hbadlim hbadω htestω

end SandpileBall
