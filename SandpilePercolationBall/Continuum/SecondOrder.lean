import SandpilePercolationBall.Continuum.SecondOrderQuadratic
import SandpilePercolationBall.Continuum.SecondOrderGradient

/-!
# Second-order expansion modulo harmonic quadratics at Lebesgue points

Let `d ≥ 2`, `κ > 0`, let `O ⊆ ℝ^d` be open and let `W` be continuous on `O` with `-κ Δ W = g`
weakly on `O` (`IsWeakLaplacianEqOn κ W (fun X => -g X) O`), where `g` is measurable and
`|g| ≤ M` almost everywhere on `O`.

**Theorem** (`exists_harmonic_quadratic_approx`). If `X₀ ∈ O` is a Lebesgue point of `g`, i.e.
`⨍_{B_r(X₀)} |g - g(X₀)| → 0` as `r → 0⁺`, then for every `δ > 0` and every small enough `r > 0`
there is a harmonic polynomial `Q` of degree at most two (`IsHarmonicQuadratic Q`) with
`|W(X) - Q(X) + g(X₀) |X - X₀|² / (2 d κ)| ≤ δ r²` on `B_r(X₀)`.

## Proof (Campanato iteration)

Put `F = W + q` with `q(X) = g(X₀) |X - X₀|² / (2 d κ)`, so that `κ Δ F = -(g - g(X₀))`
(`IsWeakLaplacianEqOn.add_sq_norm_sub`). Let `ε₀ ∈ (0, 1]` be small and `r₁ > 0` be such that
`∫_{B_r(X₀)} |g - g(X₀)| ≤ ε₀ M' |B_r|` for `r ≤ r₁`, where `M' = |M| + |g(X₀)| + 1`.

*Improvement step* (`IsWeakLaplacianEqOn.exists_harmonicQuadratic_step`). If `|F - Q| ≤ A R²` on
`B_R(X₀)`, `R ≤ r₁`, write `F = ψ + Q - ν` on `B_R(X₀)` with `ψ` harmonic and
`|ν| ≤ η R²`, `η = (4 / κ) M' ω_d(ε₀)` (`IsWeakLaplacianEqOn.exists_harmonicOnNhd_add`). The
Taylor estimate for the harmonic function `ψ` (`|ψ| ≤ (A + η) R²`) at order two gives, with the
harmonic quadratic `Q' = Q + T₂ψ`, `|F - Q'| ≤ (C₂ θ (A + η) + η / θ²) (θ R)²` on `B_{θR}(X₀)`.

*Iteration* (`iterate_improvement`). With `θ = 1 / (2 (C₂ + 1))` the step improves `A` to
`A / 2 + 2 η / θ²`, so that at the radii `θᵏ r₁` the constant is at most
`A₀ / 2ᵏ + 4 η / θ²`. Intermediate radii cost a factor `θ⁻²`.
-/

open MeasureTheory Set Filter Topology Metric Module InnerProductSpace Laplacian

namespace SandpileBall

variable {d : ℕ} {a M : ℝ} {U σ : Space d → ℝ} {O : Set (Space d)}

/-! ### The improvement step -/

/-- **Improvement step.** Let `a Δ U = σ` weakly on `O` as in the local decomposition, at a scale
`R` with `B_R(X₀) ⊆ O`, `|σ| ≤ M` and `∫_{B_R(X₀)} |σ| ≤ ε M |B_R|`. If `Q` is a harmonic
quadratic with `|U - Q| ≤ A R²` on `B_R(X₀)` and `0 < θ ≤ 1 / 2`, then some harmonic quadratic
`Q'` satisfies `|U - Q'| ≤ (C₂ θ (A + η) + η / θ²) (θ R)²` on `B_{θR}(X₀)`, where
`η = (4 / a) M ω_d(ε)` and `C₂ = harmonicTaylorConst d 2`. -/
theorem IsWeakLaplacianEqOn.exists_harmonicQuadratic_step (hd : 2 ≤ d) (ha : 0 < a)
    (hW : IsWeakLaplacianEqOn a U σ O) (hc : ContinuousOn U O) (hσ : AEStronglyMeasurable σ)
    {X₀ : Space d} {R ε θ A : ℝ} (hR : 0 < R) (hRO : ball X₀ R ⊆ O) (hM : 0 ≤ M)
    (hσM : ∀ᵐ X, X ∈ ball X₀ R → |σ X| ≤ M) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmass : ∫ X in ball X₀ R, |σ X| ≤ ε * M * volume.real (ball X₀ R)) (hθ : 0 < θ)
    (hθ₂ : θ ≤ 1 / 2) {Q : Space d → ℝ} (hQ : IsHarmonicQuadratic Q)
    (hA : ∀ X ∈ ball X₀ R, |U X - Q X| ≤ A * R ^ 2) :
    ∃ Q' : Space d → ℝ, IsHarmonicQuadratic Q' ∧ ∀ X ∈ ball X₀ (θ * R),
      |U X - Q' X| ≤ (harmonicTaylorConst d 2 * θ * (A + 4 / a * M * smallChargeModulus d ε) +
        4 / a * M * smallChargeModulus d ε / θ ^ 2) * (θ * R) ^ 2 := by
  obtain ⟨ν, -, -, hνb, hharm⟩ :=
    hW.exists_harmonicOnNhd_add hd ha hc hσ hR hRO hM hσM hε hε₁ hmass
  set η := 4 / a * M * smallChargeModulus d ε with hηdef
  have hη : 0 ≤ η := by
    have := smallChargeModulus_nonneg (d := d) hε.le hε₁
    positivity
  have hA0 : 0 ≤ A :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA X₀ (mem_ball_self hR))) (by positivity)
  set ψ : Space d → ℝ := fun X => U X + ν X - Q X
  have hψ : HarmonicOnNhd ψ (ball X₀ R) := hharm.sub (hQ.1.mono (subset_univ _))
  have hψb : ∀ Y ∈ ball X₀ R, |ψ Y| ≤ (A + η) * R ^ 2 := fun Y hY => by
    have h1 := hA Y hY
    have h2 := hνb Y hY
    calc |ψ Y| = |(U Y - Q Y) + ν Y| := by simp only [ψ]; ring_nf
      _ ≤ |U Y - Q Y| + |ν Y| := abs_add_le _ _
      _ ≤ A * R ^ 2 + η * R ^ 2 := add_le_add h1 (h2.trans_eq (by rw [hηdef]; ring))
      _ = (A + η) * R ^ 2 := by ring
  have hT := HarmonicAt.isHarmonicQuadratic_taylorPoly (hψ X₀ (mem_ball_self hR))
  refine ⟨fun X => Q X + taylorPoly ψ X₀ 2 X, hQ.add hT, fun X hX => ?_⟩
  have hθR : θ * R ≤ R / 2 := by
    have := mul_le_mul_of_nonneg_right hθ₂ hR.le
    linarith
  have hXd : ‖X - X₀‖ < θ * R := by rwa [mem_ball, dist_eq_norm] at hX
  have htay := HarmonicOnNhd.abs_sub_taylorPoly_le hR hψ hψb 2 (X := X) (by linarith)
  rw [finrank_euclideanSpace_fin] at htay
  have hratio : (‖X - X₀‖ / R) ^ (2 + 1) ≤ θ ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [div_le_iff₀ hR]
    exact hXd.le
  have hν := hνb X (ball_subset_ball (by linarith) hX)
  have hC₂ : 0 ≤ harmonicTaylorConst d 2 * ((A + η) * R ^ 2) := by
    have := harmonicTaylorConst_nonneg d 2
    positivity
  calc |U X - (Q X + taylorPoly ψ X₀ 2 X)| = |(ψ X - taylorPoly ψ X₀ 2 X) - ν X| := by
        simp only [ψ]
        ring_nf
    _ ≤ |ψ X - taylorPoly ψ X₀ 2 X| + |ν X| := abs_sub _ _
    _ ≤ harmonicTaylorConst d 2 * ((A + η) * R ^ 2) * θ ^ 3 + η * R ^ 2 := by
        refine add_le_add (htay.trans (mul_le_mul_of_nonneg_left hratio hC₂)) ?_
        exact hν.trans_eq (by rw [hηdef]; ring)
    _ = (harmonicTaylorConst d 2 * θ * (A + η) + η / θ ^ 2) * (θ * R) ^ 2 := by
        field_simp

/-! ### The iteration -/

/-- **Abstract Campanato iteration.** If a property `P ρ A` ("an approximation with constant `A`
at radius `ρ`") is monotone in `A` and improves from `A` at radius `θᵏ r₁` to `A / 2 + c` at
radius `θᵏ⁺¹ r₁`, then `P (θᵏ r₁) (A₀ / 2ᵏ + 2 c)` for every `k` as soon as `P r₁ A₀`. -/
theorem iterate_improvement {P : ℝ → ℝ → Prop} {θ r₁ A₀ c : ℝ}
    (hmono : ∀ ρ A A', A ≤ A' → P ρ A → P ρ A')
    (hstep : ∀ k : ℕ, ∀ A, P (θ ^ k * r₁) A → P (θ ^ (k + 1) * r₁) (A / 2 + c))
    (h0 : P r₁ A₀) (hc : 0 ≤ c) (k : ℕ) : P (θ ^ k * r₁) (A₀ / 2 ^ k + 2 * c) := by
  induction k with
  | zero =>
    simpa using hmono r₁ A₀ (A₀ + 2 * c) (by linarith) h0
  | succ k ih =>
    have h := hstep k _ ih
    have e : (A₀ / 2 ^ k + 2 * c) / 2 + c = A₀ / 2 ^ (k + 1) + 2 * c := by
      rw [pow_succ]
      field_simp
      ring
    rwa [e] at h

/-- Algebraic core of the improvement of the constant. -/
private lemma step_constant_aux {C θ A η : ℝ} (hCθ : C * θ ≤ 1 / 2) (hθ : 0 < θ)
    (hθ₂ : θ ≤ 1 / 2) (hA : 0 ≤ A) (hη : 0 ≤ η) :
    C * θ * (A + η) + η / θ ^ 2 ≤ A / 2 + 2 * η / θ ^ 2 := by
  have h1 : C * θ * (A + η) ≤ 1 / 2 * (A + η) := mul_le_mul_of_nonneg_right hCθ (by positivity)
  have h2 : η / 2 ≤ η / θ ^ 2 := by
    refine div_le_div_of_nonneg_left hη (by positivity) ?_
    have := pow_le_pow_left₀ hθ.le hθ₂ 2
    linarith
  have e : 2 * η / θ ^ 2 = η / θ ^ 2 + η / θ ^ 2 := by ring
  rw [e]
  linarith only [h1, h2]

/-- Algebraic core of the final choice of scale. -/
private lemma final_constant_aux {A₀ η θ δ : ℝ} {k₀ k : ℕ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hη : η ≤ δ * θ ^ 4 / 8) (hk₀ : 2 * A₀ / (δ * θ ^ 2) < 2 ^ k₀) (hk : k₀ ≤ k) :
    A₀ / 2 ^ k + 2 * (2 * η / θ ^ 2) ≤ δ * θ ^ 2 := by
  have hδθ : 0 < δ * θ ^ 2 := by positivity
  have h2k : (2 : ℝ) ^ k₀ ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
  have h1 : A₀ / 2 ^ k ≤ δ * θ ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδθ] at hk₀
    have := mul_le_mul_of_nonneg_left h2k hδθ.le
    linarith
  have h2 : 2 * (2 * η / θ ^ 2) ≤ δ * θ ^ 2 / 2 := by
    have e : 2 * (2 * η / θ ^ 2) = 4 * η / θ ^ 2 := by ring
    rw [e, div_le_iff₀ (by positivity)]
    calc 4 * η ≤ 4 * (δ * θ ^ 4 / 8) := by linarith
      _ = δ * θ ^ 2 / 2 * θ ^ 2 := by ring
  linarith

/-! ### The equation for `W + q` -/

/-- If `-κ Δ W = g` weakly on `O`, then `q(X) = g(X₀) |X - X₀|² / (2 d κ)` satisfies
`κ Δ (W + q) = -(g - g(X₀))` weakly on `O`. -/
theorem IsWeakLaplacianEqOn.add_sq_norm_sub {κ : ℝ} {W g : Space d → ℝ} (hd : 1 ≤ d)
    (hκ : 0 < κ) (hW : IsWeakLaplacianEqOn κ W (fun X => -g X) O) (hc : ContinuousOn W O)
    (hg : AEStronglyMeasurable g) (hgM : ∀ᵐ X, X ∈ O → |g X| ≤ M) (X₀ : Space d) :
    IsWeakLaplacianEqOn κ (fun X => W X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ))
      (fun X => -(g X - g X₀)) O := by
  set c₀ := g X₀ / (2 * d * κ)
  have hsq : ContDiff ℝ 2 fun X : Space d => ‖X₀ - X‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)
  set f : Space d → ℝ := c₀ • fun X => ‖X₀ - X‖ ^ 2 with hfdef
  have hf : ContDiff ℝ 2 f := hsq.const_smul c₀
  have hΔf : ∀ X, Δ f X = c₀ * (2 * d) := by
    intro X
    rw [hfdef, laplacian_smul c₀ hsq.contDiffAt, smul_eq_mul,
      laplacian_comp_const_sub (contDiff_norm_sq ℝ (E := Space d)) X₀ X, laplacian_norm_sq,
      finrank_euclideanSpace_fin]
  have hgM' : ∀ᵐ X, X ∈ O → |(fun X => -g X) X| ≤ M := by
    filter_upwards [hgM] with X hX hXO
    rw [abs_neg]
    exact hX hXO
  have h := hW.add_contDiff hc hg.neg hgM' hf
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact this.ne'
  have e1 : (fun X => W X + f X) = fun X => W X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ) := by
    funext X
    simp only [hfdef, Pi.smul_apply, smul_eq_mul, c₀]
    rw [norm_sub_rev]
    ring
  have e2 : (fun X => -g X + κ * Δ f X) = fun X => -(g X - g X₀) := by
    funext X
    rw [hΔf]
    simp only [c₀]
    field_simp
    ring
  rwa [e1, e2] at h

/-- If `|g| ≤ M` almost everywhere on `O`, then `|g - g(X₀)| ≤ |M| + |g(X₀)| + 1` almost
everywhere on `O`. -/
theorem ae_abs_neg_sub_le {g : Space d → ℝ} (hg : ∀ᵐ X, X ∈ O → |g X| ≤ M) (X₀ : Space d) :
    ∀ᵐ X, X ∈ O → |-(g X - g X₀)| ≤ |M| + |g X₀| + 1 := by
  filter_upwards [hg] with X hX hXO
  rw [abs_neg]
  have h1 := abs_sub (g X) (g X₀)
  have h2 := hX hXO
  have h3 := le_abs_self M
  linarith

/-- At a Lebesgue point `X₀` of `g`, for every `c > 0` and every small enough `r > 0`,
`∫_{B_r(X₀)} |g - g(X₀)| ≤ c |B_r|`. -/
theorem eventually_setIntegral_abs_sub_le {g : Space d → ℝ} {X₀ : Space d}
    (hleb : Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀|) (𝓝[>] 0) (𝓝 0)) {c : ℝ}
    (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] 0, ∫ X in ball X₀ r, |g X - g X₀| ≤ c * volume.real (ball X₀ r) := by
  filter_upwards [hleb.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with r h hr
  have hvol : 0 < volume.real (ball X₀ r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume X₀ (mem_Ioi.1 hr)).ne'
      measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_lt_iff₀ hvol] at h
  linarith

/-! ### The second-order expansion -/

/-- **Second-order expansion modulo harmonic quadratics at Lebesgue points.** Let `κ > 0`, let `O`
be open and let `W` be continuous on `O` with `-κ Δ W = g` weakly on `O`, where `g` is measurable
with `|g| ≤ M` almost everywhere on `O`. If `X₀ ∈ O` is a Lebesgue point of `g`, then for every
`δ > 0` and every small enough `r > 0` some harmonic quadratic `Q` satisfies
`|W(X) - Q(X) + g(X₀) |X - X₀|² / (2 d κ)| ≤ δ r²` on `B_r(X₀)`. -/
theorem exists_harmonic_quadratic_approx {κ : ℝ} {W g : Space d → ℝ} (hd : 2 ≤ d) (hκ : 0 < κ)
    (hO : IsOpen O) (hW : IsWeakLaplacianEqOn κ W (fun X => -g X) O) (hc : ContinuousOn W O)
    (hgm : AEStronglyMeasurable g) (hg : ∀ᵐ X, X ∈ O → |g X| ≤ M) {X₀ : Space d}
    (hX₀ : X₀ ∈ O) (hleb : Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀|) (𝓝[>] 0) (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] 0, ∃ Q : Space d → ℝ, IsHarmonicQuadratic Q ∧
      ∀ X ∈ ball X₀ r, |W X - Q X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ)| ≤ δ * r ^ 2 := by
  -- the function `F = W + q` and its equation `κ Δ F = σ = -(g - g(X₀))`
  set F : Space d → ℝ := fun X => W X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ)
  set σ : Space d → ℝ := fun X => -(g X - g X₀)
  have hF : IsWeakLaplacianEqOn κ F σ O := hW.add_sq_norm_sub (by omega) hκ hc hgm hg X₀
  have hFc : ContinuousOn F O := hc.add (by fun_prop)
  have hσm : AEStronglyMeasurable σ := (hgm.sub aestronglyMeasurable_const).neg
  set M' := |M| + |g X₀| + 1
  have hM' : 0 < M' := by positivity
  have hσM : ∀ᵐ X, X ∈ O → |σ X| ≤ M' := ae_abs_neg_sub_le hg X₀
  -- the contraction factor `θ`
  set C₂ := harmonicTaylorConst d 2
  have hC₂ : 0 ≤ C₂ := harmonicTaylorConst_nonneg d 2
  set θ := 1 / (2 * (C₂ + 1)) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθ₂ : θ ≤ 1 / 2 := by
    rw [hθdef]
    gcongr
    linarith
  have hθ1 : θ < 1 := by linarith
  have hCθ : C₂ * θ ≤ 1 / 2 := by
    rw [hθdef, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  -- the smallness parameter `ε₀`
  obtain ⟨ε₀, hε₀ω, hε₀, hε₀₁⟩ : ∃ ε₀ : ℝ, 4 / κ * M' * smallChargeModulus d ε₀ ≤
      δ * θ ^ 4 / 8 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 := by
    have hK : 0 < 4 / κ * M' := by positivity
    have htarget : 0 < δ * θ ^ 4 / 8 / (4 / κ * M') := by positivity
    have h1 := (tendsto_smallChargeModulus hd).eventually (gt_mem_nhds htarget)
    obtain ⟨ε, hε, hε'⟩ := (h1.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    refine ⟨ε, ?_, hε'.1, hε'.2⟩
    rw [lt_div_iff₀ hK] at hε
    linarith
  set η := 4 / κ * M' * smallChargeModulus d ε₀ with hηdef
  have hη : 0 ≤ η := by
    have := smallChargeModulus_nonneg (d := d) hε₀.le hε₀₁
    positivity
  -- the initial radius `r₁`
  obtain ⟨r₂, hr₂, hr₂leb⟩ : ∃ r₂ : ℝ, 0 < r₂ ∧
      ∀ r ∈ Ioo 0 r₂, ⨍ X in ball X₀ r, |g X - g X₀| < ε₀ * M' := by
    have h := hleb.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₀ * M'))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    exact ⟨u, hu, fun r hr => hsub hr⟩
  obtain ⟨r₃, hr₃, hr₃O⟩ := Metric.isOpen_iff.1 hO X₀ hX₀
  obtain ⟨r₄, hr₄, hr₄W⟩ :=
    Metric.continuousAt_iff.1 (hc.continuousAt (hO.mem_nhds hX₀)) 1 one_pos
  set r₁ := min (r₂ / 2) (min r₃ r₄)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (lt_min hr₃ hr₄)
  have hr₁₂ : r₁ < r₂ := (min_le_left _ _).trans_lt (by linarith)
  have hr₁O : ball X₀ r₁ ⊆ O :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hr₃O
  have hr₁W : ∀ X ∈ ball X₀ r₁, |W X - W X₀| ≤ 1 := fun X hX => by
    have h := hr₄W (x := X) (lt_of_lt_of_le hX ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at h
    exact h.le
  -- the mass condition at every radius `r ≤ r₁`
  have hσMr : ∀ r, r ≤ r₁ → ∀ᵐ X, X ∈ ball X₀ r → |σ X| ≤ M' := fun r hr => by
    filter_upwards [hσM] with X hX hXb
    exact hX (hr₁O (ball_subset_ball hr hXb))
  have hmass : ∀ r, 0 < r → r ≤ r₁ →
      ∫ X in ball X₀ r, |σ X| ≤ ε₀ * M' * volume.real (ball X₀ r) := by
    intro r hr hrr₁
    have h := (hr₂leb r ⟨hr, by linarith⟩).le
    have hvol : 0 < volume.real (ball X₀ r) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume X₀ hr).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol] at h
    have e : ∫ X in ball X₀ r, |σ X| = ∫ X in ball X₀ r, |g X - g X₀| := by
      simp only [σ, abs_neg]
    rw [e]
    linarith
  -- the approximation property and the initial approximation
  set A₀ := (|W X₀| + 1 + |g X₀| * r₁ ^ 2 / (2 * d * κ)) / r₁ ^ 2 with hA₀def
  have hA₀ : 0 ≤ A₀ := by positivity
  let P : ℝ → ℝ → Prop := fun ρ A => ∃ Q : Space d → ℝ, IsHarmonicQuadratic Q ∧
    ∀ X ∈ ball X₀ ρ, |F X - Q X| ≤ A * ρ ^ 2
  have hmono : ∀ ρ A A', A ≤ A' → P ρ A → P ρ A' := by
    rintro ρ A A' hAA' ⟨Q, hQ, hb⟩
    exact ⟨Q, hQ, fun X hX => (hb X hX).trans (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ρ))⟩
  have h0 : P r₁ A₀ := by
    refine ⟨fun _ => 0, isHarmonicQuadratic_zero, fun X hX => ?_⟩
    have hdκ : 0 < 2 * (d : ℝ) * κ := by
      have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      positivity
    have hXr : ‖X - X₀‖ ^ 2 ≤ r₁ ^ 2 := by
      have : ‖X - X₀‖ < r₁ := by rwa [mem_ball, dist_eq_norm] at hX
      exact pow_le_pow_left₀ (norm_nonneg _) this.le 2
    have hW1 : |W X| ≤ |W X₀| + 1 := by
      have := hr₁W X hX
      have := abs_sub_abs_le_abs_sub (W X) (W X₀)
      linarith
    have hq : |g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ)| ≤ |g X₀| * r₁ ^ 2 / (2 * d * κ) := by
      rw [abs_div, abs_mul, abs_of_pos hdκ, abs_pow, abs_norm]
      gcongr
    rw [sub_zero, hA₀def, div_mul_cancel₀ _ (by positivity)]
    calc |F X| ≤ |W X| + |g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ)| := abs_add_le _ _
      _ ≤ |W X₀| + 1 + |g X₀| * r₁ ^ 2 / (2 * d * κ) := add_le_add hW1 hq
  have hstep : ∀ k : ℕ, ∀ A, P (θ ^ k * r₁) A → P (θ ^ (k + 1) * r₁) (A / 2 + 2 * η / θ ^ 2) := by
    rintro k A ⟨Q, hQ, hb⟩
    set ρ := θ ^ k * r₁
    have hρ : 0 < ρ := by positivity
    have hρr₁ : ρ ≤ r₁ := mul_le_of_le_one_left hr₁.le (pow_le_one₀ hθ0.le hθ1.le)
    have hA : 0 ≤ A :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb X₀ (mem_ball_self hρ))) (by positivity)
    obtain ⟨Q', hQ', hb'⟩ := hF.exists_harmonicQuadratic_step hd hκ hFc hσm hρ
      ((ball_subset_ball hρr₁).trans hr₁O) hM'.le (hσMr ρ hρr₁) hε₀ hε₀₁ (hmass ρ hρ hρr₁) hθ0
      hθ₂ hQ hb
    refine ⟨Q', hQ', fun X hX => ?_⟩
    have hθρ : θ ^ (k + 1) * r₁ = θ * ρ := by
      rw [pow_succ]
      ring
    rw [hθρ] at hX ⊢
    exact (hb' X hX).trans (mul_le_mul_of_nonneg_right
      (step_constant_aux hCθ hθ0 hθ₂ hA hη) (sq_nonneg _))
  have hiter := iterate_improvement hmono hstep h0 (by positivity)
  -- the final choice of scale
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (2 * A₀ / (δ * θ ^ 2)) (one_lt_two (α := ℝ))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < θ ^ k₀ * r₁ by positivity)] with r hr
  have hθk₀ : θ ^ k₀ ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  have hrr₁ : r / r₁ ≤ 1 := by
    rw [div_le_one hr₁]
    exact hr.2.le.trans (mul_le_of_le_one_left hr₁.le hθk₀)
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hr.1 hr₁) hrr₁ hθ0 hθ1
  have hkk₀ : k₀ ≤ k := by
    have h : θ ^ (k + 1) < θ ^ k₀ := by
      refine hk1.trans ?_
      rw [div_lt_iff₀ hr₁]
      exact hr.2
    have := (pow_lt_pow_iff_right_of_lt_one₀ hθ0 hθ1).1 h
    omega
  obtain ⟨Q, hQ, hb⟩ := hiter k
  refine ⟨Q, hQ, fun X hX => ?_⟩
  have hrk : r ≤ θ ^ k * r₁ := by
    rwa [div_le_iff₀ hr₁] at hk2
  have hθρ : θ * (θ ^ k * r₁) ≤ r := by
    rw [lt_div_iff₀ hr₁, pow_succ] at hk1
    linarith
  have e : W X - Q X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ) = F X - Q X := by
    simp only [F]
    ring
  rw [e]
  refine (hb X (ball_subset_ball hrk hX)).trans ?_
  have hAk := final_constant_aux hθ0 hδ hε₀ω hk₀ hkk₀
  have hsq : θ ^ 2 * (θ ^ k * r₁) ^ 2 ≤ r ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hθρ 2
  calc (A₀ / 2 ^ k + 2 * (2 * η / θ ^ 2)) * (θ ^ k * r₁) ^ 2
      ≤ δ * θ ^ 2 * (θ ^ k * r₁) ^ 2 := mul_le_mul_of_nonneg_right hAk (sq_nonneg _)
    _ = δ * (θ ^ 2 * (θ ^ k * r₁) ^ 2) := by ring
    _ ≤ δ * r ^ 2 := mul_le_mul_of_nonneg_left hsq hδ.le

end SandpileBall
