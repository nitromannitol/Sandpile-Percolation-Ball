import SandpilePercolationBall.LocalDensity.MassMomentProofCore
import SandpilePercolationBall.LocalDensity.MassMomentProofMeas
import SandpilePercolationBall.LocalDensity.PassRegularPass
import SandpilePercolationBall.LocalDensity.RowRepInput
import SandpilePercolationBall.Percolation.CancelSupplyData

/-!
# The estimate (massmoment)

Section 6 of the proof, estimate (massmoment). Let `f` be a neutral integer charge in
`Q_{D/4}(0)`, let `i` be a coordinate and let `β(f) = ∑_y f(y) Φ(y)_i` be its moment against the
coordinate lift at the origin. Then, with `C = 6 d 5^d + 1`,
`ℙ(supp f ⊆ V, f is not a compact charge, |β(f)| ≤ e^{-C D^d}) ≤ e^{-(log D)^{1.8} / 2}`
for `D` large.

Write `S` for the support of `f` and `u = ∑_{y ∈ S} g(·, y) f(y)` for its potential, with the
normalized Green function `g` set to zero off `V`. Up to a null event, the event of
(massmoment) is contained in the union of

* the event that `S ⊆ V`, `u` is not finitely supported on `V` and every layer fails, of
  probability at most `e^{-(log D)²/2} + e^{-(log D)²}` by `(pass)`;
* the complement of the regularity event at scale `D`, of probability at most `e^{-(log D)^8}`;
* for each site `x_*` of `Q_{2D}(0)`, the intersection of the event `T = {|β(f)| ≤ e^{-C D^d}}`
  with the event that the conditional probability of `T` given the reveal about `x_*` is at most
  `ε = (π² / 2) (D^{100 d} e^{-(log D)^{1.8}} + e^{-D^{0.1}})`. This intersection has probability
  at most `ε`, because the conditional probability of `T` is the conditional expectation of its
  indicator and the conditioning event is determined by the revealed configuration.

Outside the first two events some layer passes, and the doubling search followed by `(sinc)`
places the configuration in the third one (`eventually_exists_revealAverage_le`). The sum of the
probabilities is at most `e^{-(log D)^{1.8} / 2}` for `D` large.

## Main statements

* `massMomentInput_of_revealRegularity`: the estimate (massmoment), given the regularity of the
  reveal.
* `exists_revealRegularityInput_cancelReg`: the regularity of the reveal, from the regularity
  events `cancelReg` of the cancellation estimate.
* `massMomentInput`: the estimate (massmoment).
-/

open MeasureTheory Filter Real

namespace SandpileBall

variable {d : ℕ}

/-- Exponents for `(pass)` in dimension `d ≥ 2`: with `y = 1 / d`, the exponents
`γ = y² / 1000`, `β₀ = y / 500`, `α = y / 10`, `τ = y² / 2000` and `α₁ = y / 40` satisfy
`0 < γ < 1/10`, `γ (d - 1) < β₀`, `2 d α < 2/5`, `0 < τ < γ`, `α₁ < α` and
`8 (τ + β₀) < α₁`. -/
private theorem massMoment_pass_exponents (hd : 2 ≤ d) :
    ∃ γ β₀ α τ α₁ : ℝ, 0 < γ ∧ γ < 1 / 10 ∧ γ * (d - 1) < β₀ ∧ 2 * d * α < 2 / 5 ∧
      0 < τ ∧ τ < γ ∧ α₁ < α ∧ 8 * (τ + β₀) < α₁ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set y : ℝ := 1 / d with hy_def
  have hy : 0 < y := by positivity
  have hxy : (d : ℝ) * y = 1 := by
    rw [hy_def, mul_one_div_cancel (by positivity)]
  have hy2 : y ≤ 1 / 2 := by
    rw [hy_def]
    exact one_div_le_one_div_of_le (by norm_num) hd2
  have hdy2 : (d : ℝ) * y ^ 2 = y := by rw [sq, ← mul_assoc, hxy, one_mul]
  refine ⟨y ^ 2 / 1000, y / 500, y / 10, y ^ 2 / 2000, y / 40, by positivity, ?_, ?_, ?_,
    by positivity, ?_, ?_, ?_⟩
  · nlinarith
  · have h : y ^ 2 / 1000 * (d - 1) = (d * y ^ 2 - y ^ 2) / 1000 := by ring
    rw [h, hdy2]
    nlinarith
  · have h : 2 * (d : ℝ) * (y / 10) = d * y / 5 := by ring
    rw [h, hxy]
    norm_num
  · nlinarith
  · linarith
  · nlinarith

/-- **The estimate (massmoment), given the regularity of the reveal.** Let `d ≥ 2`, `p < 1`, and
assume the good-cube and Green-function estimates with `κ > 0` and the density tail, so that
`a = θ(p) κ > 0`. Assume the regularity of the reveal (`RevealRegularityInput`) for the
conductivity `a`, supply data `sd`, bypass length `B` and constants `θ > 0`, `C₀`, `C_g`,
`C_P > 0`. Then (massmoment) holds with `C = 6 d 5^d + 1` and `c = 1/2`: for `D` large, every
neutral integer charge `f` in `Q_{D/4}(0)` and every coordinate `i`, the probability that
`supp f ⊆ V`, that `f` is not a compact charge and that the moment of `f` against a coordinate
lift at the origin is at most `e^{-C D^d}` in absolute value is at most
`e^{-(log D)^{1.8} / 2}`. -/
theorem massMomentInput_of_revealRegularity (hd : 2 ≤ d) {p : unitInterval}
    (hp₁ : (p : ℝ) < 1) {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) {sd : SupplyData d} {B : ℕ} {θ C₀ Cg CP : ℝ}
    (hθ : 0 < θ) (hCP : 0 < CP) {Reg : ℕ → Set (Config d)}
    (hReg : RevealRegularityInput p (homogenizedConductivity d p κ) sd B θ C₀ Cg CP Reg) :
    MassMomentInput d p := by
  classical
  have hd0 : 0 < d := zero_lt_two.trans_le hd
  have hθp := percolationProbability_pos (by omega) hgood
  have hp₀ : 0 < (p : ℝ) := pos_of_percolationProbability_pos hθp
  set a := homogenizedConductivity d p κ with ha_def
  have ha : 0 < a := mul_pos hθp hκ
  set μ := percolation d p with hμ
  have hae := ae_coordinateLiftsUnique hd hκ hgood hdens hgreen
  obtain ⟨Cg₀, c₀, M₀, -, -, -, hgae, -⟩ :=
    eventually_measureReal_irregular_le hd hp₁ hκ hgood hdens hgreen
  obtain ⟨γ, β₀, α, τ, α₁, hγ, hγ₁, hβ, hα, hτ, hτγ, hα₁, hτβ⟩ := massMoment_pass_exponents hd
  obtain ⟨Cg₁, M, -, hpassE⟩ := exists_passing_layer_green_regular hd hp₁ hκ hgood hdens hgreen
    hγ hγ₁ hβ hα hτ hτγ hα₁ hτβ
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (hReg.measureReal_compl_le.and (hReg.regular.and
    ((eventually_exists_revealAverage_le hd hp₀ hp₁ ha hθ hCP sd B).and
      (hpassE.and (eventually_massMoment_numeric d B hd0 hCP)))))
  -- the selected normalized Green function, set to zero off the infinite cluster
  set gsel : Config d → Site d → Site d → ℝ :=
    fun ω => clusterGreen ω (Classical.epsilon (IsNormalizedGreenFunction d a ω)) with hgsel_def
  refine massMomentInput_of_liftMoment (hae.mono fun _ h => h.1)
    ⟨6 * d * 5 ^ d + 1, 1 / 2, by positivity, by norm_num, D₀, ?_⟩
  intro D hD f hsupp hsum _ i _
  obtain ⟨hRegle, hregD, hcoreD, hpassD, hnum⟩ := hD₀ D hD
  set F := siteCubeAt (0 : Site d) (D / 4) with hF_def
  have hF : ∀ x, x ∉ F → f x = 0 :=
    fun x hx => hsupp x fun h => hx (mem_siteCubeAt_iff_mem_latticeCube.2 h)
  set S := F.filter (fun x => f x ≠ 0) with hS_def
  have hS0 : ∀ x, x ∉ S → f x = 0 := by
    intro x hx
    by_contra hfx
    exact hx (Finset.mem_filter.2 ⟨by_contra fun hxF => hfx (hF x hxF), hfx⟩)
  have hSsum : ∑ x ∈ S, f x = 0 := by rw [hS_def, Finset.sum_filter_ne_zero, hsum]
  have hSD : ∀ y ∈ S, y ∈ latticeCube 0 (D / 4) :=
    fun y hy => mem_siteCubeAt_iff_mem_latticeCube.1 (Finset.mem_filter.1 hy).1
  set e := Real.exp (-((6 * d * 5 ^ d + 1) * (D : ℝ) ^ d)) with he_def
  set E : Set (Config d) := {ω | Function.support f ⊆ infiniteCluster ω ∧
    ¬ IsCompactCharge ω f ∧ (∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) ∧
      |liftMoment i ω f| ≤ e} with hE_def
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · -- a zero charge is a compact charge
    have hE : E = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hω.2.1 ⟨0, by simp, fun _ _ => rfl,
        fun x => ?_⟩
      rw [hS0 x (by rw [hSe]; exact Finset.notMem_empty x), Int.cast_zero]
      simp [laplacian]
    change μ.real E ≤ _
    rw [hE, measureReal_empty]
    positivity
  obtain ⟨x₀, hx₀S⟩ := hSne
  have hx₀ : f x₀ ≠ 0 := (Finset.mem_filter.1 hx₀S).2
  obtain ⟨G, hGae, hGm⟩ := exists_measurableSet_liftMoment p hae i hx₀ hF
  set T : Set (Config d) := {ω | ω ∈ G ∧ IsNeutralPoleOn ω f ∧ liftMoment i ω f ∈ Set.Icc (-e) e}
    with hT_def
  have hTm : MeasurableSet T := hGm _ measurableSet_Icc
  set ε := π ^ 2 / 2 * ((D : ℝ) ^ (100 * d) * Real.exp (-(Real.log D ^ (1.8 : ℝ))) +
    Real.exp (-(D : ℝ) ^ (0.1 : ℝ))) with hε_def
  have hε : 0 ≤ ε := by positivity
  set Cand : Site d → Finset (Bond d) :=
    fun xs => (momentReveal hd0 D B xs (fun _ => false)).candidates with hCand_def
  set A : Site d → Set (Config d) := fun xs =>
    {ω | revealAverage p (retainedBondsInCluster (Cand xs) B ω) (T.indicator 1) ω ≤ ε}
    with hA_def
  set u : Config d → Site d → ℝ := fun ω x => ∑ y ∈ S, gsel ω x y * (f y : ℝ) with hu_def
  set PF : Set (Config d) := {ω | (S : Set (Site d)) ⊆ infiniteCluster ω ∧
    IsNormalizedGreenFunction d a ω (gsel ω) ∧
    (Function.support (u ω) ∩ infiniteCluster ω).Infinite ∧
    ∀ k < numLayers D, LayerFails ω 0 D k (u ω)} with hPF_def
  -- the pass-fail event
  have hPF : μ.real PF ≤ Real.exp (-(1 / 2) * Real.log D ^ 2) + Real.exp (-(Real.log D ^ 2)) := by
    let P : PassData d :=
      { z := 0, f := fun x => (f x : ℝ), S := S,
        good := passGood p a Cg₁ M chosenLift 0 τ α₁ D, Φ := chosenLift, a := a, C := Cg₁,
        ρB := ⌊(D : ℝ) ^ α₁⌋₊, ℓB := (2 * ⌊(D : ℝ) ^ α₁⌋₊ + 1) ^ d,
        f_eq_zero := fun x hx => by simp only [hS0 x hx, Int.cast_zero],
        neutral := by rw [← Int.cast_sum, hSsum, Int.cast_zero] }
    exact hpassD P f gsel rfl rfl rfl rfl rfl
      (hae.mono fun ω h => ⟨0, isCoordinateLift_chosenLift h.2⟩) ⟨x₀, hx₀S⟩ hSD fun _ => rfl
  -- the good event of full probability
  have hH : ∀ᵐ ω ∂μ, ω ∈ G ∧ (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ (S' : Finset (Bond d)) (x : S' → Bool),
        ∃ Φ : Site d → Space d, IsCoordinateLift (overwrite ω S' x) 0 Φ := by
    filter_upwards [hGae, hgae, ae_forall_overwrite_mem hp₀ hp₁
      (G := {ω | ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ}) (hae.mono fun _ h => h.2)]
      with ω h₁ h₂ h₃
    exact ⟨h₁, h₂.1, h₃⟩
  -- the event of (massmoment) is almost surely in the union
  have hsub : E ≤ᵐ[μ] (PF ∪ (Reg D)ᶜ ∪ ⋃ xs ∈ siteCubeAt (0 : Site d) (2 * D), A xs ∩ T) := by
    filter_upwards [hH] with ω ⟨hωG, hgex, hlift⟩ hωE
    obtain ⟨hV, hncc, -, hβ⟩ := hωE
    by_cases hR : ω ∈ Reg D
    swap
    · exact Or.inl (Or.inr hR)
    have hg := (Classical.epsilon_spec hgex).clusterGreen
    have hg0 : ∀ x y, x ∉ infiniteCluster ω → gsel ω x y = 0 :=
      fun x y hx => clusterGreen_of_notMem _ hx y
    have hSV : (S : Set (Site d)) ⊆ infiniteCluster ω :=
      fun y hy => hV (Finset.mem_filter.1 hy).2
    have hnc : (Function.support (u ω) ∩ infiniteCluster ω).Infinite :=
      fun hfin => hncc ((hg.isCompactCharge_iff hd hSV hS0 hSsum).2 hfin)
    by_cases hfail : ∀ k < numLayers D, LayerFails ω 0 D k (u ω)
    · exact Or.inl (Or.inl ⟨hSV, hg, hnc, hfail⟩)
    push Not at hfail
    have hωT : ω ∈ T := ⟨hωG, ⟨S, hSV, hS0, hSsum⟩, abs_le.1 hβ⟩
    have hT' : ∀ ω' ∈ T, |∑ y ∈ S, (f y : ℝ) * chosenLift ω' y i| ≤ e := by
      intro ω' hω'
      rw [← liftMoment_eq_sum hS0 i]
      exact abs_le.2 hω'.2.2
    obtain ⟨xs, hxs, hav⟩ := hcoreD ω (hregD ω hR) (gsel ω) hg hg0 S f hSV ⟨x₀, hx₀S⟩ hSsum
      hSD hnc hfail (fun xs x => hlift _ x) i T hT'
    refine Or.inr (Set.mem_biUnion hxs ⟨?_, hωT⟩)
    exact hav
  -- the union bound
  have hcube : ∀ xs ∈ siteCubeAt (0 : Site d) (2 * D), μ.real (A xs ∩ T) ≤ ε :=
    fun xs _ => measureReal_inter_le_of_forall_revealAverage_le p (Cand xs) B hTm hε
      (A := A xs) fun _ hω => hω
  have hsum' : ∑ xs ∈ siteCubeAt (0 : Site d) (2 * D), μ.real (A xs ∩ T) ≤
      (((2 * (2 * D) + 1) ^ d : ℕ) : ℝ) * ε := by
    refine (Finset.sum_le_sum hcube).trans_eq ?_
    rw [Finset.sum_const, card_siteCubeAt, nsmul_eq_mul]
  change μ.real E ≤ _
  calc μ.real E
      ≤ μ.real (PF ∪ (Reg D)ᶜ ∪ ⋃ xs ∈ siteCubeAt (0 : Site d) (2 * D), A xs ∩ T) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ μ.real PF + μ.real (Reg D)ᶜ +
        ∑ xs ∈ siteCubeAt (0 : Site d) (2 * D), μ.real (A xs ∩ T) := by
        refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
        · exact measureReal_union_le _ _
        · exact measureReal_biUnion_finset_le _ _
    _ ≤ Real.exp (-(1 / 2 * Real.log D ^ (1.8 : ℝ))) := by
        linarith [hnum.2.2.2.2.2.2.2]

/-- **Regularity of the reveal from the regularity events of the cancellation estimate.** For
`d ≥ 2`, `p < 1`, `κ > 0`, the good-cube and Green function estimates and the density tail,
there are supply data `sd`, a bypass length `B`, a constant `C_g` and an exponent `K ≥ 1` such
that the regularity events `cancelReg` of scale `D` about the origin, for the first coordinate
direction, give the regularity of the reveal with `θ = θ(p)`, `C₀` the density constant at
radius `10` and `P_D = (log D)^K`. -/
theorem exists_revealRegularityInput_cancelReg (hd : 2 ≤ d) {p : unitInterval}
    (hp₁ : (p : ℝ) < 1) {κ : ℝ} (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∃ (sd : SupplyData d) (B : ℕ) (Cg : ℝ) (K : ℕ), 1 ≤ K ∧
      ∃ Reg : ℕ → Set (Config d), RevealRegularityInput p (homogenizedConductivity d p κ) sd B
        (percolationProbability d p) (densityConstant d 10) Cg K Reg := by
  have hd0 : 0 < d := zero_lt_two.trans_le hd
  have hθp := percolationProbability_pos (by omega) hgood
  obtain ⟨sd, B, Cg, M, K₀, hK⟩ :=
    exists_regularityInput_cancelReg_of_supply hd hp₁ hθp hκ hgood hdens hgreen ⟨0, hd0⟩
  refine ⟨sd, B, Cg, K₀ + 1, by omega, fun D => cancelReg p (homogenizedConductivity d p κ) Cg M
    (K₀ + 1) sd ⟨0, hd0⟩ B D 0, ?_, ?_⟩
  · exact (hK (K₀ + 1) (by omega)).measureReal_compl_le.mono fun D hD => hD 0
  · refine Filter.Eventually.of_forall fun D ω hω rd hD ho hdir hB hω₀ g hg => ?_
    have h := regular_of_mem_cancelReg hω rd hD ho hω₀ (Fin.ext hdir) hB hg
    exact_mod_cast h

/-- **The estimate (massmoment).** Let `d ≥ 2`, `p < 1`, and assume the good-cube and
Green-function estimates with `κ > 0` and the density tail. Then (massmoment) holds with
`C = 6 d 5^d + 1` and `c = 1/2`: for `D` large, every neutral integer charge `f` in `Q_{D/4}(0)`
and every coordinate `i`, the probability that `supp f ⊆ V`, that `f` is not a compact charge and
that the moment of `f` against a coordinate lift at the origin is at most `e^{-C D^d}` in
absolute value is at most `e^{-(log D)^{1.8} / 2}`. -/
theorem massMomentInput (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1) {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) : MassMomentInput d p := by
  obtain ⟨sd, B, Cg, K, hK, Reg, hReg⟩ :=
    exists_revealRegularityInput_cancelReg hd hp₁ hκ hgood hdens hgreen
  exact massMomentInput_of_revealRegularity hd hp₁ hκ hgood hdens hgreen
    (percolationProbability_pos (by omega) hgood) (by exact_mod_cast hK) hReg

end SandpileBall
