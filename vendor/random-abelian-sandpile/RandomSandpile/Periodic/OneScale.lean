/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/OneScale.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.ChangeOfVariables
import SandpilePercolationBall.Continuum.SecondOrder
import RandomSandpile.Periodic.LebesguePointsL2


open SandpileBall

/-!
# One-scale quadratic approximation (Lemma 7.2)

For a candidate limit pair `(u, f)` satisfying `IsLimitPotential hB K u f` with `d ≥ 2`, let
`ũ = u ∘ ellipticSqrtEquiv hB` and `f̃ = f ∘ ellipticSqrtEquiv hB`. Away from the origin, `ũ`
solves `Δ ũ = f̃` weakly with bounded measurable right-hand side `|f̃| ≤ K`.

At every Lebesgue point `a ≠ 0` of `f̃`, `exists_harmonic_quadratic_approx` produces at every small
scale a harmonic quadratic polynomial `Q` approximating `ũ + f̃(a) ‖· - a‖² / (2 d)` up to
`o(r²)`. Combining `Q` with the quadratic term `f̃(a) ‖· - a‖² / (2 d)` gives a quadratic
polynomial `quadPolyOn A v c` with symmetric Hessian `A` approximating `ũ` to within `δ r²` on
`closedBall a r` (`IsLimitPotential.exists_quadPolyOn_approx_of_lebesgue`). Since almost every
point is a Lebesgue point of `f̃`, this yields **Lemma 7.2** of the note on periodic digraphs
(`IsLimitPotential.ae_exists_quadPolyOn_approx`).
-/

namespace RandomSandpile

open MeasureTheory Filter Topology Set Metric Matrix
open scoped Matrix

variable {d : ℕ}

/-! ### Converting harmonic quadratics and squared norms to `quadPolyOn` -/

/-- Any harmonic quadratic on `Space d` is of the form `quadPolyOn A v c` with `A` symmetric. -/
theorem exists_quadPolyOn_of_isHarmonicQuadratic {Q : Space d → ℝ}
    (hQ : IsHarmonicQuadratic Q) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (c : ℝ),
      A.IsSymm ∧ ∀ Y : Space d, Q Y = quadPolyOn A v c Y := by
  obtain ⟨_, c, ℓ, b, hb, hQeq⟩ := hQ
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  set A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => b (e i) (e j)
  set v : Fin d → ℝ := fun i => ℓ (e i)
  refine ⟨A, v, c, ?_, fun Y => ?_⟩
  · ext i j
    exact hb (e j) (e i)
  · have hY : Y = ∑ i : Fin d, WithLp.ofLp Y i • e i := by
      ext k
      simp [e, Pi.single_apply]
    have hℓ : ℓ Y = v ⬝ᵥ WithLp.ofLp Y := by
      conv_lhs => rw [hY]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, v]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hbY : b Y Y = WithLp.ofLp Y ⬝ᵥ A *ᵥ WithLp.ofLp Y := by
      conv_lhs => rw [hY]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, A,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb (e j) (e i)]
      ring
    rw [hQeq Y, quadPolyOn, PeriodicGraph.quadForm, hℓ, hbY]
    ring

/-- The function `Y ↦ t * ‖Y - a‖²` written as `quadPolyOn`. -/
theorem mul_norm_sub_sq_eq_quadPolyOn (t : ℝ) (a Y : Space d) :
    t * ‖Y - a‖ ^ 2 =
      quadPolyOn ((2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun i => -(2 * t) * WithLp.ofLp a i) (t * ‖a‖ ^ 2) Y := by
  have hnorm_sub : ‖Y - a‖ ^ 2 = ∑ i : Fin d, (WithLp.ofLp Y i - WithLp.ofLp a i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  have hnorm_a : ‖a‖ ^ 2 = ∑ i : Fin d, (WithLp.ofLp a i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hq : PeriodicGraph.quadForm ((2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) (WithLp.ofLp Y) =
      ∑ i : Fin d, t * (WithLp.ofLp Y i) ^ 2 := by
    simp only [PeriodicGraph.quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [quadPolyOn, hq, hnorm_sub, hnorm_a]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Lemma 7.2: one-scale quadratic approximation -/

namespace IsLimitPotential

/-- **Lemma 7.2 (at a Lebesgue point).** If `(u, f)` satisfies `IsLimitPotential hB K u f` with
`2 ≤ d`, and `a ≠ 0` is a Lebesgue point of `f̃ = f ∘ S`, then for every `δ > 0` and all small
`r > 0` there is a quadratic polynomial `quadPolyOn A v c` with symmetric Hessian `A` such that
`|ũ Y - quadPolyOn A v c Y| ≤ δ r²` on `closedBall a r`. -/
theorem exists_quadPolyOn_approx_of_lebesgue {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef}
    {K : ℝ} {u f : Space d → ℝ} (hd : 2 ≤ d) (h : IsLimitPotential hB K u f)
    {a : Space d} (ha : a ≠ 0)
    (hleb : Tendsto (fun r => ⨍ Y in ball a r,
      |(f ∘ ellipticSqrtEquiv hB) Y - (f ∘ ellipticSqrtEquiv hB) a|) (𝓝[>] 0) (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] 0, ∃ (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (c : ℝ),
      A.IsSymm ∧ ∀ Y ∈ Metric.closedBall a r,
        |(u ∘ ellipticSqrtEquiv hB) Y - quadPolyOn A v c Y| ≤ δ * r ^ 2 := by
  set g : Space d → ℝ := fun Y => -(f ∘ ellipticSqrtEquiv hB) Y
  have hW : IsWeakLaplacianEqOn 1 (u ∘ ellipticSqrtEquiv hB) (fun Y => -g Y) {0}ᶜ := by
    have hneg : (fun Y => -g Y) = f ∘ ellipticSqrtEquiv hB := funext fun Y => neg_neg _
    rw [hneg]
    exact h.isWeakLaplacianEqOn_comp_sqrtEquiv hd
  have hgm : AEStronglyMeasurable g :=
    h.measurable_density_comp_sqrtEquiv.neg.aestronglyMeasurable
  have hg : ∀ᵐ Y, Y ∈ ({0}ᶜ : Set (Space d)) → |g Y| ≤ K :=
    Eventually.of_forall fun Y _ => by
      simpa only [g, abs_neg] using h.abs_density_comp_sqrtEquiv_le Y
  have hleb_g : Tendsto (fun r => ⨍ Y in ball a r, |g Y - g a|) (𝓝[>] 0) (𝓝 0) := by
    refine hleb.congr fun r => ?_
    congr 1
    funext Y
    simp only [g, neg_sub_neg, abs_sub_comm]
  have happrox := exists_harmonic_quadratic_approx hd one_pos isOpen_compl_singleton hW
    (h.continuousOn_comp_sqrtEquiv hd) hgm hg ha hleb_g (δ / 4) (by positivity)
  have htend : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) :=
        ((continuous_const.mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto
      rw [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos two_pos (mem_Ioi.1 hr)
  filter_upwards [htend.eventually happrox, self_mem_nhdsWithin] with r hr hrpos
  obtain ⟨Q, hQ, hQbound⟩ := hr
  obtain ⟨A₁, v₁, c₁, hA₁, hQeq⟩ := exists_quadPolyOn_of_isHarmonicQuadratic hQ
  set t : ℝ := (f ∘ ellipticSqrtEquiv hB) a / (2 * (d : ℝ))
  refine ⟨A₁ + (2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ),
    v₁ + fun i => -(2 * t) * WithLp.ofLp a i,
    c₁ + t * ‖a‖ ^ 2,
    hA₁.add (Matrix.isSymm_one.smul _),
    fun Y hY => ?_⟩
  have hYball : Y ∈ ball a (2 * r) := by
    rw [mem_ball]
    have hle : dist Y a ≤ r := mem_closedBall.1 hY
    linarith [mem_Ioi.1 hrpos]
  have hpoly : quadPolyOn (A₁ + (2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (v₁ + fun i => -(2 * t) * WithLp.ofLp a i) (c₁ + t * ‖a‖ ^ 2) Y =
      Q Y + t * ‖Y - a‖ ^ 2 := by
    rw [← quadPolyOn_add, hQeq Y, mul_norm_sub_sq_eq_quadPolyOn]
  have heq : (u ∘ ellipticSqrtEquiv hB) Y -
        quadPolyOn (A₁ + (2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ))
          (v₁ + fun i => -(2 * t) * WithLp.ofLp a i) (c₁ + t * ‖a‖ ^ 2) Y =
      (u ∘ ellipticSqrtEquiv hB) Y - Q Y + g a * ‖Y - a‖ ^ 2 / (2 * (d : ℝ) * 1) := by
    rw [hpoly]
    simp only [g, t]
    ring
  rw [heq]
  exact (hQbound Y hYball).trans_eq (by ring)

/-- **Lemma 7.2** of the note on periodic digraphs: for `(u, f)` satisfying
`IsLimitPotential hB K u f` with `2 ≤ d`, almost every `a ≠ 0` has, for every `δ > 0` and all
small `r > 0`, a quadratic polynomial `quadPolyOn A v c` with symmetric Hessian `A` such that
`|ũ Y - quadPolyOn A v c Y| ≤ δ r²` for all `Y ∈ closedBall a r`. -/
theorem ae_exists_quadPolyOn_approx {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef}
    {K : ℝ} {u f : Space d → ℝ} (hd : 2 ≤ d) (h : IsLimitPotential hB K u f) :
    ∀ᵐ a : Space d, a ≠ 0 → ∀ δ > 0, ∀ᶠ r in 𝓝[>] 0, ∃ (A : Matrix (Fin d) (Fin d) ℝ)
      (v : Fin d → ℝ) (c : ℝ), A.IsSymm ∧ ∀ Y ∈ Metric.closedBall a r,
        |(u ∘ ellipticSqrtEquiv hB) Y - quadPolyOn A v c Y| ≤ δ * r ^ 2 := by
  have hloc : LocallyIntegrable (f ∘ ellipticSqrtEquiv hB) volume := by
    refine locallyIntegrable_iff.2 fun s hs => ?_
    refine Integrable.mono' (integrableOn_const (C := K) hs.measure_lt_top.ne)
      h.measurable_density_comp_sqrtEquiv.aestronglyMeasurable.restrict
      (Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs]
    exact h.abs_density_comp_sqrtEquiv_le Y
  filter_upwards [ae_tendsto_average_norm_sub_ball hloc] with a ha_leb ha0 δ hδ
  have hleb : Tendsto (fun r => ⨍ Y in ball a r,
      |(f ∘ ellipticSqrtEquiv hB) Y - (f ∘ ellipticSqrtEquiv hB) a|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using ha_leb
  exact h.exists_quadPolyOn_approx_of_lebesgue hd ha0 hleb hδ

end IsLimitPotential

end RandomSandpile
