import SandpilePercolationBall.Green.VisibleAssembly
import SandpilePercolationBall.Green.VisibleDiscreteKernel
import SandpilePercolationBall.Green.VisibleDiscreteTestClose

/-!
# The visibility estimate for one or two dipoles

Section 4.3 of the proof ("Seeing one or two changes"), the estimate `(visible)`
`|O G f| ≥ c l^{2-d} M(f)` for `f = a₁ b₁ + a₂ b₂`, two dipoles at the bonds `b_i = (x_i, k_i)`.
Write `ξ_i = Φ x_i - Φ y_i` for the drops of a coordinate lift, `s = |x₂ - x₁|`, and
`N = |a₁ ξ₁ + a₂ ξ₂| / l + s (|a₁ ξ₁| + |a₂ ξ₂|) / l²` for the size of the jets (`jetsNorm`).

* `exists_rpow_mul_testNorm_le_obsNorm_of_field`: if the field `G f` is within `ε N` of `N K`
  on the observation ball, `K` the normalized pair kernel, then the observed norm of `G f` is at
  least `c₁ l^{2-d} N`, and at least `c₁ l^{2-d} M_R(f)` since `M_R(f) ≤ C N`
  (`exists_testNorm_dipoleCharge_le_jetsNorm`, scale `r = l`). The field approximation is a
  hypothesis here: it holds in the separated regime by
  `exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le`, and the close regime
  `s < l^{1 - ε'}` supplies it in the same form.
* `exists_rpow_mul_testNorm_le_obsNorm_separated`: the separated regime `s ≥ l^{1 - ε'}`, with
  `T₀ ≤ K₁ l^μ`, `|ξ_i| ≥ l^{-α/4}` and `μ + ε' + α/4 < 1/32`, without further hypothesis.

The conclusions have the form `c₁ l^{2-d} M_R(f) ≤ own` of the hypothesis `hvis` of
`obsNorm_le_decay` (condition (a) of the counting lemma), the observed function being
`x ↦ ∑_{y ∈ S} g(x, y) f(y)` for any finite `S` containing the endpoints. The jets bound
`c₁ l^{2-d} N ≤ own` gives injectivity: the observation vanishes only if `N = 0`, that is
`a₁ ξ₁ = a₂ ξ₂ = 0` (`eq_zero_of_jetsNorm_eq_zero`). With `a₂ = 0` it covers one dipole.

All scales `s ≥ T₀` are assumed good at the initial sites and at the observation center; on a
regular tile this holds with `T₀ = 10 l^μ` for the thresholds `regularTileThresholdAll`
(`IsRegularTile.isGoodScale_of_le`, `IsRegularTile.hasGreenAsymptotics_all`).
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The parameters of the normalized two-dipole kernel lie in the compact parameter set when
both poles are at distance at least `l / 10` from the observation center, the first one and the
separation `s > 0` at most `R l`, and the size of the jets is positive. -/
private lemma mem_dipolePairParams_of_dist {l R : ℝ} (hl : 0 < l) {o p₁ p₂ A₁ A₂ : Space d}
    (hs : 0 < dist p₂ p₁) (hsR : dist p₂ p₁ ≤ R * l) (h₁ : l / 10 ≤ dist p₁ o)
    (h₁R : dist p₁ o ≤ R * l) (h₂ : l / 10 ≤ dist p₂ o)
    (hN : 0 < jetsNorm l (dist p₂ p₁) A₁ A₂) :
    (l⁻¹ • (p₁ - o), (dist p₂ p₁)⁻¹ • (p₂ - p₁), dist p₂ p₁ / l,
      (l * jetsNorm l (dist p₂ p₁) A₁ A₂)⁻¹ • (A₁ + A₂),
      (dist p₂ p₁ / l) • (l * jetsNorm l (dist p₂ p₁) A₁ A₂)⁻¹ • A₂) ∈
      dipolePairParams d (1 / 10) R := by
  have hnorm : ∀ p, ‖l⁻¹ • (p - o)‖ = l⁻¹ * dist p o := fun p => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl, ← dist_eq_norm]
  rw [mem_dipolePairParams]
  refine ⟨?_, ?_, norm_inv_dist_smul_sub hs, div_nonneg hs.le hl.le, ?_, ?_,
    norm_add_norm_add_norm_eq_one hl hs.le hN⟩
  · rw [hnorm, le_inv_mul_iff₀ hl]
    linarith
  · rw [hnorm, inv_mul_le_iff₀ hl]
    linarith
  · rw [div_le_iff₀ hl]
    exact hsR
  · rw [inv_smul_sub_add_smul_smul_sub hs.ne', hnorm, le_inv_mul_iff₀ hl]
    linarith

/-- **(visible) from the field approximation.** Let `d ≥ 2`, `a, θ > 0`, `C₀`, `Cg` and `R` be
given. There are `c₁, ε > 0`, `T₁` and `l₀` with the following property. Let `g` be a normalized
Green function with `(dg)` beyond the thresholds `T`, let `b_i = (x_i, k_i)`, `i = 1, 2`, be bonds
with both endpoints in the infinite cluster, all scales `s ≥ T₀ ≥ T₁` being good at `x_i` and at
the observation center `o`, and let `Φ` be a coordinate lift, `ξ_i = Φ x_i - Φ y_i`. Let
`l ≥ l₀`, `T₀ ≤ l / 10`, `T₀ ≤ s = |x₂ - x₁| ≤ R l`, `l / 10 ≤ |x_i - o|`, `|x₁ - o| ≤ R l`, and
`T₀² (1 + s l^{-15/16}) ≤ s |ξ_i|`. If `|l^{d-2} G f(x) - N K((x - o) / l)| ≤ ε N` on
`V ∩ B_{l/10}(o)` for the normalized pair kernel `K` (parameters `z = (x₁ - o) / l`,
`n = (x₂ - x₁) / s`, `σ = s / l`, `B₁ = (a₁ ξ₁ + a₂ ξ₂) / (l N)`, `w = σ a₂ ξ₂ / (l N)`), then
the observed norm of `G f` on `V ∩ B_{l/10}(o)`, projected off `A_{d+3}`, is at least
`c₁ l^{2-d} N`; and at least `c₁ l^{2-d} M_R(f)` for the test norm at any center `c` with
`B_l(x_i) ⊆ B_R(c)`, the observed function being written `x ↦ ∑_{y ∈ S} g(x, y) f(y)` for any
finite `S` containing the endpoints. -/
theorem exists_rpow_mul_testNorm_le_obsNorm_of_field {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg R : ℝ) :
    ∃ c₁ ε T₁ l₀ : ℝ, 0 < c₁ ∧ 0 < ε ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (b : Fin 2 → Bond d) (cf : Fin 2 → ℝ) (T₀ : ℝ) (o : Site d), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T o s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ l : ℝ, l₀ ≤ l → T₀ ≤ l / 10 →
      let s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
      let N := jetsNorm l s (cf 0 • liftDiff Φ (b 0)) (cf 1 • liftDiff Φ (b 1))
      T₀ ≤ s → s ≤ R * l → (∀ i, l / 10 ≤ dist (toEuclidean (b i).1) (toEuclidean o)) →
      dist (toEuclidean (b 0).1) (toEuclidean o) ≤ R * l →
      (∀ i, T₀ ^ 2 * (1 + s / l ^ ((15 : ℝ) / 16)) ≤ s * ‖liftDiff Φ (b i)‖) →
      (∀ x ∈ clusterBall ω o (l / 10), |l ^ ((d : ℝ) - 2) * dipolePotential g b cf x -
          N * dipolePairKernel d a (l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o))
            (s⁻¹ • (toEuclidean (b 1).1 - toEuclidean (b 0).1)) (s / l)
            ((l * N)⁻¹ • (cf 0 • liftDiff Φ (b 0) + cf 1 • liftDiff Φ (b 1)))
            ((s / l) • (l * N)⁻¹ • (cf 1 • liftDiff Φ (b 1)))
            (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤ ε * N) →
      c₁ * l ^ (2 - (d : ℝ)) * N ≤
          obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
            (dipolePotential g b cf) ∧
        ∀ (c : Site d) (Rt : ℝ) (S : Finset (Site d)),
          (∀ i, dist (toEuclidean (b i).1) (toEuclidean c) + l ≤ Rt) →
          (∀ i, (b i).1 ∈ S) → (∀ i, (b i).1 + unitVec (b i).2 ∈ S) →
          c₁ * l ^ (2 - (d : ℝ)) * testNorm ω c Rt (dipoleCharge b cf) ≤
            obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
              (fun x => ∑ y ∈ S, g x y * dipoleCharge b cf y) := by
  obtain ⟨CL, TL, -, -, hLift⟩ := exists_isLift hd ha hθ C₀ Cg (d + 3)
  obtain ⟨c, ε, l₀, hc, hε, hV⟩ := exists_mul_rpow_le_obsNorm (a := a) hd ha.ne' hθ C₀ R CL
  obtain ⟨CT, TT, hCT, hTT, hTest⟩ := exists_testNorm_dipoleCharge_le_jetsNorm hd ha hθ C₀ Cg
  refine ⟨c / (CT + 1), ε, max TL TT, l₀, by positivity, hε, ?_⟩
  intro ω g T hg hG b cf T₀ o hT₁ hgood hgoodo hx hy z Φ hΦ l hl hT₀l s N hTs hsR hdo hdo₀
    habs hfield
  have hT₀ : 0 < T₀ := by linarith [le_max_right TL TT]
  have hl0 : 0 < l := by linarith
  have hN0 : 0 ≤ N := jetsNorm_nonneg hl0.le dist_nonneg _ _
  have hlp : 0 < l ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hl0 _
  -- the lower bound by the size of the jets
  have hjets : c * l ^ (2 - (d : ℝ)) * N ≤
      obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
        (dipolePotential g b cf) := by
    rcases hN0.eq_or_lt with hN | hN
    · rw [← hN, mul_zero]
      exact obsNorm_nonneg _
    obtain ⟨L, hL⟩ := hLift ω g T hg hG o T₀ ((le_max_left _ _).trans hT₁) hgoodo
    have hs0 : 0 < s := by linarith
    exact hV ω o l T₀ L (dipolePotential g b cf) N _ _ _ _ _ hl hL hT₀ hT₀l
      (hgoodo l (by linarith)).1
      (mem_dipolePairParams_of_dist hl0 hs0 hsR (hdo 0) hdo₀ (hdo 1) hN) hN0 hfield
  have hc' : c / (CT + 1) * CT ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  refine ⟨?_, fun c' Rt S hRt hxS hyS => ?_⟩
  · refine le_trans ?_ hjets
    gcongr
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hc.le (by linarith)
  · have hpot : (fun x => ∑ y ∈ S, g x y * dipoleCharge b cf y) = dipolePotential g b cf :=
      funext fun x => sum_green_mul_dipoleCharge g cf hxS hyS x
    rw [hpot]
    refine le_trans ?_ hjets
    have hM := hTest ω g T hg hG b cf T₀ ((le_max_right _ _).trans hT₁) hgood hx hy z Φ hΦ c'
      Rt l (by linarith) hTs hRt habs
    calc c / (CT + 1) * l ^ (2 - (d : ℝ)) * testNorm ω c' Rt (dipoleCharge b cf)
        ≤ c / (CT + 1) * l ^ (2 - (d : ℝ)) * (CT * N) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = c / (CT + 1) * CT * (l ^ (2 - (d : ℝ)) * N) := by ring
      _ ≤ c * (l ^ (2 - (d : ℝ)) * N) :=
          mul_le_mul_of_nonneg_right hc' (mul_nonneg hlp.le hN0)
      _ = c * l ^ (2 - (d : ℝ)) * N := by ring

/-- **(visible) in the separated regime.** Let `d ≥ 2`, `a, θ > 0`, `C₀`, `Cg` and `R` be given.
There are `c₁ > 0` and `T₁` such that for all `κ₁ > 0`, `K₁`, and exponents with
`μ + ε' + α/4 < 1/32` there is `l₀` with the following property. With `g`, `b_i`, `Φ`, `o` and
`T₀` as in the previous statement, and `g` moreover symmetric on the infinite cluster, let
`l ≥ l₀`, `T₀² ≤ κ₁ l`, `T₀ ≤ K₁ l^μ`, `|ξ_i| ≥ l^{-α/4}`, `l^{1 - ε'} ≤ s`, `T₀ ≤ s ≤ R l`,
`(1/10 + κ₁/2) l ≤ |x_i - o|`, `|x₁ - o| ≤ R l` and `T₀² (1 + s l^{-15/16}) ≤ s |ξ_i|`. Then the
observed norm of `G f` on `V ∩ B_{l/10}(o)` is at least `c₁ l^{2-d} N` and at least
`c₁ l^{2-d} M_R(f)` for the test norm at any center `c` with `B_l(x_i) ⊆ B_R(c)`. -/
theorem exists_rpow_mul_testNorm_le_obsNorm_separated {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg R : ℝ) :
    ∃ c₁ T₁ : ℝ, 0 < c₁ ∧ ∀ κ₁ K₁ μ ε' α : ℝ, 0 < κ₁ → μ + ε' + α / 4 < 1 / 32 → ∃ l₀ : ℝ,
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (cf : Fin 2 → ℝ) (T₀ : ℝ) (o : Site d), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T o s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ l : ℝ, l₀ ≤ l → T₀ ^ 2 ≤ κ₁ * l → T₀ ≤ K₁ * l ^ μ →
      (∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b i)‖) →
      let s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
      l ^ (1 - ε') ≤ s → T₀ ≤ s → s ≤ R * l →
      (∀ i, (1 / 10 + κ₁ / 2) * l ≤ dist (toEuclidean (b i).1) (toEuclidean o)) →
      dist (toEuclidean (b 0).1) (toEuclidean o) ≤ R * l →
      (∀ i, T₀ ^ 2 * (1 + s / l ^ ((15 : ℝ) / 16)) ≤ s * ‖liftDiff Φ (b i)‖) →
      c₁ * l ^ (2 - (d : ℝ)) * jetsNorm l s (cf 0 • liftDiff Φ (b 0)) (cf 1 • liftDiff Φ (b 1)) ≤
          obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
            (dipolePotential g b cf) ∧
        ∀ (c : Site d) (Rt : ℝ) (S : Finset (Site d)),
          (∀ i, dist (toEuclidean (b i).1) (toEuclidean c) + l ≤ Rt) →
          (∀ i, (b i).1 ∈ S) → (∀ i, (b i).1 + unitVec (b i).2 ∈ S) →
          c₁ * l ^ (2 - (d : ℝ)) * testNorm ω c Rt (dipoleCharge b cf) ≤
            obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
              (fun x => ∑ y ∈ S, g x y * dipoleCharge b cf y) := by
  obtain ⟨c₁, ε, T₁, l₀, hc₁, hε, hV⟩ :=
    exists_rpow_mul_testNorm_le_obsNorm_of_field hd ha hθ C₀ Cg R
  obtain ⟨CF, TF, hCF, hTF, hField⟩ :=
    exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le hd ha hθ C₀ Cg
  refine ⟨c₁, max T₁ TF, hc₁, fun κ₁ K₁ μ ε' α hκ₁ hexp => ?_⟩
  have he0 : 0 < -(μ + ε' + α / 4 - 1 / 32) := by linarith
  set M : ℝ := CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * |K₁| + 1 with hM
  have hκ : 0 ≤ CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) := mul_nonneg hCF (Real.rpow_nonneg hκ₁.le _)
  have hM0 : 0 < M := by positivity
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_rpow_neg_atTop he0)).2 (ε / M) (div_pos hε hM0))
  refine ⟨max l₀ (max (100 * κ₁ + 1) S₀), ?_⟩
  intro ω g T hg hG hsymm b cf T₀ o hT₁ hgood hgoodo hx hy z Φ hΦ l hl hT₀κ hTμ hξ s hs hTs
    hsR hdo hdo₀ habs
  have hl₀ : l₀ ≤ l := (le_max_left _ _).trans hl
  have hlκ : 100 * κ₁ + 1 ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hlS : S₀ ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have hl0 : 0 < l := by linarith
  have hκl : 0 < κ₁ * l := mul_pos hκ₁ hl0
  have hT₀ : 0 < T₀ := by linarith [le_max_right T₁ TF]
  -- `T₀ ≤ l / 10`, since `T₀² ≤ κ₁ l` and `l > 100 κ₁`
  have hT₀l : T₀ ≤ l / 10 := by
    by_contra h
    push Not at h
    have h₁ : l / 10 * (l / 10) < T₀ * T₀ := mul_lt_mul'' h h (by positivity) (by positivity)
    have h₂ : (100 * κ₁ + 1) * l ≤ l * l := mul_le_mul_of_nonneg_right hlκ hl0.le
    have h₃ : T₀ * T₀ ≤ κ₁ * l := by rw [← sq]; exact hT₀κ
    linarith
  refine hV ω g T hg hG b cf T₀ o ((le_max_left _ _).trans hT₁) hgood hgoodo hx hy z Φ hΦ l hl₀
    hT₀l hTs hsR (fun i => by linarith [hdo i]) hdo₀ habs ?_
  -- the field approximation of the separated regime
  intro x hxB
  obtain ⟨hxV, hxo⟩ := mem_clusterBall.1 hxB
  have hrx : ∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1) := by
    intro i
    have := dist_triangle (toEuclidean (b i).1) (toEuclidean x) (toEuclidean o)
    rw [dist_comm (toEuclidean (b i).1) (toEuclidean x)] at this
    linarith [hdo i]
  have h := hField ω g T hg hG hsymm b cf T₀ ((le_max_right _ _).trans hT₁) hgood hx hy z Φ hΦ
    o l κ₁ K₁ μ ε' α hl0 hκ₁ hT₀κ hTμ hξ hs x hxV hrx
  refine le_trans h ?_
  have hle : l ^ (μ + ε' + α / 4 - 1 / 32) < ε / M := by
    have := hS₀ l hlS
    rwa [neg_neg] at this
  have hpe : 0 ≤ l ^ (μ + ε' + α / 4 - 1 / 32) := Real.rpow_nonneg hl0.le _
  have h₁ : CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * K₁ ≤ M := by
    have := mul_le_mul_of_nonneg_left (le_abs_self K₁) hκ
    rw [hM]
    linarith
  have h₂ : CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * K₁ * l ^ (μ + ε' + α / 4 - 1 / 32) ≤ ε := by
    calc CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * K₁ * l ^ (μ + ε' + α / 4 - 1 / 32)
        ≤ M * l ^ (μ + ε' + α / 4 - 1 / 32) := mul_le_mul_of_nonneg_right h₁ hpe
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hle.le hM0.le
      _ = ε := by field_simp
  exact mul_le_mul_of_nonneg_right h₂ (jetsNorm_nonneg hl0.le dist_nonneg _ _)

end SandpileBall
