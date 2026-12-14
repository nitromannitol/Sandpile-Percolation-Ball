import SandpilePercolationBall.LocalDensity.ListCatchScale
import SandpilePercolationBall.LocalDensity.PropTestLower
import SandpilePercolationBall.LocalDensity.ListMajAsympLower

/-!
# The numerical conditions of the majorants of the lists

Section 7 of the source. At the scale `n`, with `R = n^{1/d}`, `D = listD Θ n`, `N = listN Θ n`
and `s = 2^j s₀` the size of the copies, `log D` is of order `(log R)^{0.612}`, `N ≤ 2 log R` and
`s^{1.3} ≤ (log R)^{0.884}`. Hence, for every choice of the constants, the finitely many
inequalities used by the majorants of the lists hold for all large `n` (`ListMajNumeric`).

The regularity events at scale `D` about `o` give the bounds on the drops of the coordinate lifts
and the connectivity of the bands used in Section 7 (`RegularAt`).

## Main definitions

* `RegularAt`: the two properties of regularity at scale `D` about `o` used in Section 7.
* `ListMajNumeric`: the numerical conditions at the scale `n`.

## Main statements

* `RegularityInput.exists_regularAt`: regular configurations have these properties for large `D`.
* `eventually_listMajNumeric`: the numerical conditions hold for all large `n`.
-/

open MeasureTheory Filter Topology
open scoped Real

namespace SandpileBall

variable {d : ℕ}

/-- The properties of regularity at scale `D` about `o` used in Section 7: the drops of every
coordinate lift across the open bonds of `V` starting in the bands `r ± D / 8` about the sites
`z ∈ Q_{D²}(o)`, `D ≤ r ≤ 2 D`, are at most `C (log D)^k`, and the initial sites of the cut edges
of `V ∩ Q_r(z)` are joined to a common site of `V` by open paths inside the band. -/
structure RegularAt (D : ℕ) (o : Site d) (ω : Config d) (C : ℝ) (k : ℕ) : Prop where
  lift_drop : ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ →
    ∀ z ∈ latticeCube o (D ^ 2), ∀ r : ℕ, D ≤ r → r ≤ 2 * D → ∀ x y : Site d,
      OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ cutBand z r (D / 8) →
        ‖Φ x - Φ y‖ ≤ C * Real.log D ^ k
  band : ∀ z ∈ latticeCube o (D ^ 2), ∀ r : ℕ, D ≤ r → r ≤ 2 * D →
    ∃ x₀ ∈ infiniteCluster ω, x₀ ∈ cutBand z r (D / 8) ∧
      ∀ e ∈ cutEdges ω (cubeSites ω z r), (openGraphIn ω (cutBand z r (D / 8))).Reachable x₀ e.1

/-- Regular configurations at scale `D` have the properties of `RegularAt`, for large `D`. -/
theorem RegularityInput.exists_regularAt {p : unitInterval} {Reg : ℕ → Site d → Set (Config d)}
    (h : RegularityInput d p Reg) :
    ∃ (C : ℝ) (k : ℕ), ∀ᶠ D : ℕ in atTop, ∀ (o : Site d) (ω : Config d), ω ∈ Reg D o →
      RegularAt D o ω C k := by
  obtain ⟨C, k, hdrop⟩ := h.lift_drop
  refine ⟨C, k, ?_⟩
  filter_upwards [hdrop, h.band] with D hD hB o ω hω
  exact ⟨hD o ω hω, hB o ω hω⟩

/-- The lower bound `exp(-P₀ - s^{1.3}) / (2 D)^{2d+1}` of the norms of the poles of a list at the
scale `n`. -/
noncomputable def listLowerLevel (Θ : ListData d) (n : ℕ) : ℝ :=
  protectBound d Θ.s₀ (listExp (scale d n) Θ.s₀) / (2 * listD Θ n : ℝ) ^ (2 * d + 1)

/-- The upper bound `(1 + r) N(m, d)` of the norms of the poles of a list at the scale `n`. -/
noncomputable def listUpperLevel (Θ : ListData d) (n : ℕ) : ℝ :=
  (1 + listRank Θ n) * majorantDegree d Θ.m

/-- **The numerical conditions** of the majorants of the lists at the scale `n`, for the constant
`C` of (finiteF), the bound `G` on the gradient of the paraboloid and its Lipschitz constant, the
constants `C_reg, k` of the drops of the lifts and the lower bound `c_*` of the test slopes. -/
structure ListMajNumeric (Γ : ListEnv d) (Θ : ListData d) (C G Creg cstar : ℝ) (k n : ℕ) :
    Prop where
  scaleGood : ListScaleGood Θ n
  loc_le : 8 * ((torsionRadius d Γ.A + Γ.A + 2) * Θ.m + 2 + Γ.B + 6) ≤ listD Θ n
  norm_le : (listN Θ n : ℝ) * (2 * Θ.m + 3) ^ d * majorantDegree d Θ.m ≤ (listD Θ n : ℝ) ^ C
  slope_le : Θ.C * (2 * d * (listD Θ n : ℝ) ^ 2 + Θ.m) ≤ (listD Θ n : ℝ) ^ C
  log_D_le : Real.log (listD Θ n) ≤ Real.log (scale d n) ^ (0.7 : ℝ)
  log_R_le : Real.log (scale d n) ≤ Real.log (listD Θ n) ^ (1.8 : ℝ)
  tangent : Θ.Ctan * scale d n ^ (1 - Θ.γ) +
      G * (d * (listD Θ n : ℝ) ^ 2) * (Γ.B * (Creg * Real.log (listD Θ n) ^ k)) ≤
    C * scale d n ^ (1 - Θ.γ)
  slope_gap : G * (d * (listD Θ n : ℝ) ^ 2) ≤ cstar / 2 * scale d n
  band_le : 8 * (annulusCount (listD Θ n) * annulusStep (listD Θ n)) ≤ listD Θ n
  signal_le : ⌈(listD Θ n : ℝ) ^ (0.84 : ℝ)⌉₊ + (Γ.B + 5) + 1 ≤ annulusStep (listD Θ n)
  floor_lt : (listFloor d n : ℝ) * majorantDegree d Θ.m < listLowerLevel Θ n
  one_le_polylog : 1 ≤ Real.log (listD Θ n) ^ C
  rank_le : (Γ.B + 1) * (32 * (listRank Θ n + 1) : ℝ) ≤ Real.log (listD Θ n) ^ C
  log_lower : -Real.log (listLowerLevel Θ n) ≤ Real.log (scale d n) ^ (0.9 : ℝ)
  log_upper : Real.log (listUpperLevel Θ n) ≤ Real.log (scale d n) ^ (0.9 : ℝ)
  band_lower : (listD Θ n : ℝ) ^ (100 * d) ≤ cstar / 2 * scale d n * listLowerLevel Θ n
  band_upper : C * scale d n * listUpperLevel Θ n ≤ Real.exp (Real.log (listD Θ n) ^ (1.9 : ℝ))

/-- The sizes of the list parameters at the scale `n`: `log D` is of order `(log R)^{0.612}`,
`N ≤ 2 log R` and `s^{1.3} ≤ (log R)^{0.884}`. -/
theorem eventually_logScale_data (hd : 1 ≤ d) {Θ : ListData d} (hs₀ : 1 ≤ Θ.s₀) :
    ∀ᶠ n : ℕ in atTop, LogScale (Real.log (scale d n)) (listD Θ n) ∧
      (listN Θ n : ℝ) ≤ 2 * Real.log (scale d n) ∧
      ((2 ^ listExp (scale d n) Θ.s₀ * Θ.s₀ : ℕ) : ℝ) ^ (1.3 : ℝ) ≤
        Real.log (scale d n) ^ (0.884 : ℝ) := by
  have hR := tendsto_scale_atTop (d := d) (by omega)
  filter_upwards [hR.eventually (eventually_isLargeRadius Θ.s₀)] with n hn
  obtain ⟨-, h2, -, h4, h5, h6⟩ := listParams_bounds hs₀ hn
  exact ⟨⟨hn.1, h4, h5⟩, h2, h6⟩

/-- **The numerical conditions hold for all large `n`**, for `C ≥ max 3 (C_tan + 1)` and
`c_* > 0`. -/
theorem eventually_listMajNumeric (hd : 1 ≤ d) {Γ : ListEnv d} {Θ : ListData d}
    (hΘ : Θ.IsValid Γ) {C G Creg cstar : ℝ} (k : ℕ) (hC : 3 ≤ C) (hCtan : Θ.Ctan + 1 ≤ C)
    (hcstar : 0 < cstar) : ∀ᶠ n : ℕ in atTop, ListMajNumeric Γ Θ C G Creg cstar k n := by
  have hs₀ := hΘ.one_le_s₀
  have hLt : Tendsto (fun n : ℕ => Real.log (scale d n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_scale_atTop (by omega))
  have hAm : (0 : ℝ) ≤ (2 * (Θ.m : ℝ) + 3) ^ d := by positivity
  have hMd : (0 : ℝ) ≤ (majorantDegree d Θ.m : ℝ) := Nat.cast_nonneg _
  have hr : ∀ n, (listRank Θ n : ℝ) = (listN Θ n : ℝ) * (2 * (Θ.m : ℝ) + 3) ^ d := by
    intro n
    simp [listRank]
  filter_upwards [eventually_listScaleGood hd hs₀ hΘ.δ_pos, eventually_logScale_data hd hs₀,
    hLt.eventually (eventually_ge_of_logScale
      ((8 * ((torsionRadius d Γ.A + Γ.A + 2) * Θ.m + 2 + Γ.B + 6) : ℕ) : ℝ)),
    hLt.eventually (eventually_norm_le hAm hMd (A := (2 * (Θ.m : ℝ) + 3) ^ d) hC),
    hLt.eventually (eventually_slope_le (T := Θ.C) Θ.m d hΘ.C_pos.le hC),
    hLt.eventually eventually_log_D_le, hLt.eventually eventually_log_R_le,
    hLt.eventually (eventually_tangent (Ctan := Θ.Ctan) (G := G) (Creg := Creg) Γ.B d k
      hΘ.γ_lt_one hCtan),
    hLt.eventually (eventually_slope_gap (G := G) d hcstar), hLt.eventually eventually_band_le,
    hLt.eventually (eventually_signal_le Γ.B),
    hLt.eventually (eventually_floor_lt (protectP₀ d Θ.s₀) (majorantDegree d Θ.m) d),
    hLt.eventually (eventually_one_le_polylog (by linarith : (0 : ℝ) ≤ C)),
    hLt.eventually (eventually_rank_le hAm (Nat.cast_nonneg Γ.B) hC),
    hLt.eventually (eventually_log_lower (protectP₀ d Θ.s₀) d),
    hLt.eventually (eventually_log_upper hAm hMd),
    hLt.eventually (eventually_band_lower (protectP₀ d Θ.s₀) d hcstar),
    hLt.eventually (eventually_band_upper (C := C) hAm hMd)]
    with n hsg hdata hloc hnorm hslope hlogD hlogR htan hgap hband hsig hfloor hpoly hrank
      hlower hupper hbl hbu
  obtain ⟨hs, hN, hS⟩ := hdata
  have hRe : Real.exp (Real.log (scale d n)) = scale d n :=
    Real.exp_log (by linarith [hsg.one_le])
  have hN0 : (0 : ℝ) ≤ listN Θ n := Nat.cast_nonneg _
  have hfl : (listFloor d n : ℝ) = ((scale d n) ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  refine ⟨hsg, ?_, hnorm _ _ hs hN, hslope _ hs, hlogD _ hs, hlogR _ hs,
    htan _ _ hs hRe, hgap _ _ hs hRe, hband _ hs, hsig _ hs, ?_, hpoly _ hs, ?_, ?_, ?_, ?_, ?_⟩
  · have := hloc _ hs
    exact_mod_cast this
  · rw [hfl]
    exact hfloor _ _ _ hs hRe hS
  · rw [hr]
    exact hrank _ _ hs hN0 hN
  · exact hlower _ _ hs hS
  · unfold listUpperLevel
    rw [hr]
    exact hupper _ hN0 hN
  · exact hbl _ _ _ hs hRe hS
  · unfold listUpperLevel
    rw [hr]
    exact hbu _ _ _ hs hRe hN0 hN

/-- The scale `D` of the lists tends to infinity. -/
theorem tendsto_listD (hd : 1 ≤ d) {Θ : ListData d} (hs₀ : 1 ≤ Θ.s₀) :
    Tendsto (fun n => listD Θ n) atTop atTop := by
  have hLt : Tendsto (fun n : ℕ => Real.log (scale d n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_scale_atTop (by omega))
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_logScale_data hd hs₀,
    hLt.eventually (eventually_ge_of_logScale (M : ℝ))] with n hdata h
  exact_mod_cast h _ hdata.1

end SandpileBall
