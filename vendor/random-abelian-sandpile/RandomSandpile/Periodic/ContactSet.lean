/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/ContactSet.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import SandpilePercolationBall.Continuum.MeanValueBounds
import Mathlib.MeasureTheory.Measure.Hausdorff


open SandpileBall

/-!
# The contact set has positive measure

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`,
`B = closedBall 0 R`, and let `g` be continuous on `B` such that `g + c ‖·‖²` is weakly
subharmonic on `ball 0 R` (that is, `Δ g ≥ -2 n c` weakly, where `n = dim E`). Suppose that for
every slope `p` with `‖p‖ < δ` every maximizer of `X ↦ g X - ⟪p, X⟫` over `B` lies in
`ball 0 (R - r₀)`. The *contact set* is the set of points of `ball 0 (R - r₀)` that maximize
`g - ⟪p, ·⟫` over `B` for some such slope `p`.

The main result is that the contact set has positive measure, so that it is not contained in any
null set.

## Proof

* A weakly subharmonic function that is continuous near a ball satisfies a sub-mean inequality for
  every radial weight `bumpProfile S (‖y‖²)` (`IsWeakSubharmonicOn.mul_integral_le_integral_add`),
  by mollifying and passing to the uniform limit.
* If `X` and `Y` are contact points with slopes `p` and `q` and `‖X - Y‖ ≤ r`, then
  `‖p - q‖ ≤ C r` for a constant `C` depending only on `n` and `c`: the supporting affine majorant
  at `X` minus `g` is nonnegative with weighted average at most `c (3 r)²` over the ball of radius
  `3 r` about `X`, while it is at least `r ‖p - q‖ / 2` on a ball of radius `r / 2` inside it.
  In particular a contact point has a unique slope, and the slope is Lipschitz on the contact set.
* The slope map is onto `ball 0 δ`, and a Lipschitz image of a null set is null
  (`measure_image_eq_zero_of_lipschitzOnWith`), so the contact set is not null.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function
open scoped RealInnerProductSpace NNReal ENNReal

namespace RandomSandpile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Lipschitz images of null sets -/

section Lipschitz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [ν.IsAddHaarMeasure]

/-- A Lipschitz image of a null set is a null set, for an additive Haar measure on a
finite-dimensional real normed space. -/
theorem measure_image_eq_zero_of_lipschitzOnWith {K : ℝ≥0} {f : F → F} {s : Set F}
    (hf : LipschitzOnWith K f s) (hs : ν s = 0) : ν (f '' s) = 0 := by
  classical
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have : (Measure.map e ν).IsAddHaarMeasure := e.isAddHaarMeasure_map ν
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hνs : Measure.map e ν (e '' s) = 0 := by
    rw [hemb.map_apply, Set.preimage_image_eq _ e.injective]
    exact hs
  have hvol : volume (e '' s) = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure volume (Measure.map e ν) hνs
  set Φ : (Fin (Module.finrank ℝ F) → ℝ) → (Fin (Module.finrank ℝ F) → ℝ) :=
    fun x => e (f (e.symm x)) with hΦ
  have hFs : ∃ K' : ℝ≥0, LipschitzOnWith K' Φ (e '' s) := by
    obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ≥0, LipschitzWith K1 e.symm :=
      ⟨_, e.symm.toContinuousLinearMap.lipschitzWith⟩
    obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ≥0, LipschitzWith K2 e :=
      ⟨_, e.toContinuousLinearMap.lipschitzWith⟩
    have h2 : LipschitzOnWith (K * K1) (f ∘ e.symm) (e '' s) :=
      hf.comp hK1.lipschitzOnWith (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        simpa using hy)
    exact ⟨K2 * (K * K1), hK2.comp_lipschitzOnWith h2⟩
  obtain ⟨K', hFs⟩ := hFs
  have h3 := hFs.hausdorffMeasure_image_le (d := (Fintype.card (Fin (Module.finrank ℝ F)) : ℝ))
    (Nat.cast_nonneg _)
  rw [MeasureTheory.hausdorffMeasure_pi_real, hvol, mul_zero] at h3
  have h4 : volume (Φ '' (e '' s)) = 0 := le_antisymm h3 bot_le
  have himg : Φ '' (e '' s) = e '' (f '' s) := by
    rw [hΦ, ← Set.image_image, ← Set.image_image]
    simp [Set.image_image]
  have h5 : Measure.map e ν (e '' (f '' s)) = 0 := by
    rw [← himg]
    exact Measure.absolutelyContinuous_isAddHaarMeasure (Measure.map e ν) volume h4
  rwa [hemb.map_apply, Set.preimage_image_eq _ e.injective] at h5

end Lipschitz

/-! ### The weak sub-mean inequality for the weights `bumpProfile S` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_lt_of_bumpProfile_ne_zero {S : ℝ} (hS : 0 < S) {y : E}
    (h : bumpProfile S (‖y‖ ^ 2) ≠ 0) : ‖y‖ < S := by
  by_contra hy
  refine h (bumpProfile_eq_zero hS ?_)
  nlinarith [not_lt.1 hy, norm_nonneg y]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_bumpProfile_subset {S : ℝ} (hS : 0 < S) :
    tsupport (fun y : E => bumpProfile S (‖y‖ ^ 2)) ⊆ closedBall 0 S := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  exact (norm_lt_of_bumpProfile_ne_zero hS hy).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_bumpProfile_norm_sq (S : ℝ) :
    Continuous (fun y : E => bumpProfile S (‖y‖ ^ 2)) :=
  (continuous_bumpProfile S).comp (continuous_norm.pow 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The weight `bumpProfile S (‖y‖²)` is at least `smoothTransition (11/36)` on
`closedBall 0 (5 S / 6)`. -/
theorem smoothTransition_le_bumpProfile {S : ℝ} (hS : 0 < S) {y : E} (hy : ‖y‖ ≤ 5 * S / 6) :
    Real.smoothTransition (11 / 36) ≤ bumpProfile S (‖y‖ ^ 2) := by
  refine Real.smoothTransition.monotone ?_
  have h1 : ‖y‖ ^ 2 ≤ (5 * S / 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  have h2 : ‖y‖ ^ 2 / S ^ 2 ≤ 25 / 36 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Weak sub-mean inequality.** A locally integrable function that is continuous and weakly
subharmonic on `closedBall z (3 S)` satisfies
`W z ∫ ω ≤ ∫ W (z + y) ω (y) dy` for the radial weight `ω (y) = bumpProfile S (‖y‖²)`. -/
theorem IsWeakSubharmonicOn.mul_integral_le_integral_add {W : E → ℝ} {z : E} {S : ℝ}
    (hS : 0 < S) (hW : LocallyIntegrable W μ) (hc : ContinuousOn W (closedBall z (3 * S)))
    (h : IsWeakSubharmonicOn W (closedBall z (3 * S)) μ) :
    W z * ∫ y, bumpProfile S (‖y‖ ^ 2) ∂μ ≤
      ∫ y, W (z + y) * bumpProfile S (‖y‖ ^ 2) ∂μ := by
  set I := ∫ y, bumpProfile S (‖y‖ ^ 2) ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => bumpProfile_nonneg _ _
  have hUC := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall z (3 * S)).uniformContinuousOn_of_continuous hc)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (2 * (I + 1)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨ρ, hρ, hρW⟩ := hUC η hηpos
  set δ := min (ρ / 2) S
  have hδ : 0 < δ := lt_min (by positivity) hS
  have hδS : δ ≤ S := min_le_right _ _
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (by linarith)
  have happrox : ∀ w ∈ closedBall z (2 * S), |mollify μ δ W w - W w| ≤ η := by
    intro w hw
    rw [mem_closedBall] at hw
    refine abs_mollify_sub_le hδ hW fun t ht => ?_
    rw [mem_closedBall_zero_iff] at ht
    have hwK : w ∈ closedBall z (3 * S) := by rw [mem_closedBall]; linarith
    have hdist : dist (w - t) w = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have hwtK : w - t ∈ closedBall z (3 * S) := by
      rw [mem_closedBall]
      linarith [dist_triangle (w - t) w z]
    have h1 := hρW (w - t) hwtK w hwK (by rw [hdist]; linarith)
    rw [Real.dist_eq] at h1
    exact h1.le
  have hWδ : ContDiff ℝ 2 (mollify μ δ W) := contDiff_mollify hδ hW
  have hΔ : ∀ w ∈ ball z (2 * S), 0 ≤ Δ (mollify μ δ W) w := fun w hw =>
    laplacian_mollify_nonneg hδ hW (h.mono (closedBall_subset_closedBall' (by
      rw [mem_ball] at hw
      linarith)))
  have hsub : mollify μ δ W z * I ≤
      ∫ y, mollify μ δ W (z + y) * bumpProfile S (‖y‖ ^ 2) ∂μ :=
    mul_integral_le_integral_add_mul_radial (μ := μ) isOpen_ball hS.le
      (closedBall_subset_ball (by linarith)) hWδ.contDiffOn hΔ (continuous_bumpProfile S)
      (bumpProfile_nonneg S) (fun s hs => bumpProfile_eq_zero hS hs.le)
  have hψ := continuous_bumpProfile_norm_sq (E := E) S
  have hψc := hasCompactSupport_bumpProfile_norm_sq (E := E) hS
  have hψO : tsupport (fun y : E => bumpProfile S (‖y‖ ^ 2)) ⊆ closedBall 0 (3 * S) :=
    (tsupport_bumpProfile_subset hS).trans (closedBall_subset_closedBall (by linarith))
  have hint : Integrable (fun y => W (z + y) * bumpProfile S (‖y‖ ^ 2)) μ := by
    refine integrable_mul_of_continuousOn (W := fun y => W (z + y))
      (O := closedBall 0 (3 * S)) (hc.comp (by fun_prop) fun y hy => ?_) hψ hψc hψO
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa using hy
  have hintδ : Integrable (fun y => mollify μ δ W (z + y) * bumpProfile S (‖y‖ ^ 2)) μ :=
    (((hWδ.continuous.comp (by fun_prop : Continuous fun y : E => z + y)).mul hψ)
      ).integrable_of_hasCompactSupport (hψc.mul_left)
  have hintq : Integrable (fun y : E => bumpProfile S (‖y‖ ^ 2)) μ :=
    hψ.integrable_of_hasCompactSupport hψc
  have hpt : ∀ y : E, mollify μ δ W (z + y) * bumpProfile S (‖y‖ ^ 2) ≤
      W (z + y) * bumpProfile S (‖y‖ ^ 2) + η * bumpProfile S (‖y‖ ^ 2) := by
    intro y
    by_cases hy : bumpProfile S (‖y‖ ^ 2) = 0
    · simp [hy]
    · have hyS := norm_lt_of_bumpProfile_ne_zero hS hy
      have := (abs_le.1 (happrox (z + y) (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith))).2
      nlinarith [bumpProfile_nonneg S (‖y‖ ^ 2)]
  have hle : ∫ y, mollify μ δ W (z + y) * bumpProfile S (‖y‖ ^ 2) ∂μ ≤
      ∫ y, W (z + y) * bumpProfile S (‖y‖ ^ 2) ∂μ + η * I := by
    calc _ ≤ ∫ y, (W (z + y) * bumpProfile S (‖y‖ ^ 2) + η * bumpProfile S (‖y‖ ^ 2)) ∂μ :=
          integral_mono hintδ (hint.add (hintq.const_mul η)) hpt
      _ = _ := by rw [integral_add hint (hintq.const_mul η), integral_const_mul]
  have hz := (abs_le.1 (happrox z (mem_closedBall_self (by positivity)))).1
  have hbound : 2 * η * I ≤ ε := by
    calc 2 * η * I = ε * (I / (I + 1)) := by rw [hη]; field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity)) hε.le
      _ = ε := mul_one ε
  nlinarith [mul_le_mul_of_nonneg_right (show W z ≤ mollify μ δ W z + η by linarith) hI0]

/-! ### Contact points and the slope estimate -/

/-- `X` is a maximizer over `closedBall 0 R` of `Y ↦ g Y - ⟪p, Y⟫`. -/
def IsContactPoint (g : E → ℝ) (R : ℝ) (p X : E) : Prop :=
  X ∈ closedBall (0 : E) R ∧ ∀ Y ∈ closedBall (0 : E) R, g Y - ⟪p, Y⟫ ≤ g X - ⟪p, X⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem IsContactPoint.le_affine {g : E → ℝ} {R : ℝ} {p X : E} (h : IsContactPoint g R p X)
    {Y : E} (hY : Y ∈ closedBall (0 : E) R) : g Y ≤ g X + ⟪p, Y - X⟫ := by
  have := h.2 Y hY
  rw [inner_sub_right]
  linarith

theorem measure_closedBall_toReal (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (μ (closedBall x ρ)).toReal = ρ ^ Module.finrank ℝ E * (μ (ball 0 1)).toReal := by
  rw [Measure.addHaar_closedBall μ x hρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

omit [BorelSpace E] in
theorem measure_ball_toReal_pos : 0 < (μ (ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne

theorem locallyIntegrable_indicator_closedBall {F : E → ℝ} {R : ℝ}
    (hF : ContinuousOn F (closedBall 0 R)) :
    LocallyIntegrable ((closedBall (0 : E) R).indicator F) μ := by
  refine Integrable.locallyIntegrable ?_
  rw [integrable_indicator_iff measurableSet_closedBall]
  exact hF.integrableOn_compact (isCompact_closedBall 0 R)

section Slope

variable {g : E → ℝ} {c R : ℝ}

/-- The weighted average of the nonnegative function `g X + ⟪p, t⟫ - g (X + t)` is at most
`c S²` times the total weight, when `g + c ‖·‖²` is weakly subharmonic. -/
theorem integrable_and_integral_affine_sub_le
    (hgc : ContinuousOn g (closedBall 0 R))
    (hsub : IsWeakSubharmonicOn (fun X => g X + c * ‖X‖ ^ 2) (ball 0 R) μ)
    {X : E} (p : E) {S : ℝ} (hS : 0 < S) (hXK : X ∈ closedBall (0 : E) R)
    (hball : closedBall X (3 * S) ⊆ ball 0 R) (hc : 0 ≤ c) :
    Integrable (fun t => (g X + ⟪p, t⟫ - g (X + t)) * bumpProfile S (‖t‖ ^ 2)) μ ∧
    ∫ t, (g X + ⟪p, t⟫ - g (X + t)) * bumpProfile S (‖t‖ ^ 2) ∂μ ≤
      c * S ^ 2 * ∫ t, bumpProfile S (‖t‖ ^ 2) ∂μ := by
  have hKsub : ball (0 : E) R ⊆ closedBall 0 R := ball_subset_closedBall
  set Fn : E → ℝ := fun X => g X + c * ‖X‖ ^ 2 with hFn
  have hFnc : ContinuousOn Fn (closedBall 0 R) :=
    hgc.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
  have hWloc : LocallyIntegrable ((closedBall (0 : E) R).indicator Fn) μ :=
    locallyIntegrable_indicator_closedBall hFnc
  have hWc : ContinuousOn ((closedBall (0 : E) R).indicator Fn) (closedBall X (3 * S)) :=
    (hFnc.mono (hball.trans hKsub)).congr fun y hy => indicator_of_mem (hKsub (hball hy)) _
  have hWsub : IsWeakSubharmonicOn ((closedBall (0 : E) R).indicator Fn)
      (closedBall X (3 * S)) μ :=
    hsub.indicator (hball.trans hKsub) hball
  have hmean := IsWeakSubharmonicOn.mul_integral_le_integral_add hS hWloc hWc hWsub
  rw [indicator_of_mem hXK] at hmean
  have hid : ∀ t : E, (g X + ⟪p, t⟫ - g (X + t)) * bumpProfile S (‖t‖ ^ 2) =
      Fn X * bumpProfile S (‖t‖ ^ 2) + ⟪p + (2 * c) • X, t⟫ * bumpProfile S (‖t‖ ^ 2)
        + c * (‖t‖ ^ 2 * bumpProfile S (‖t‖ ^ 2))
        - (closedBall (0 : E) R).indicator Fn (X + t) * bumpProfile S (‖t‖ ^ 2) := by
    intro t
    by_cases ht : bumpProfile S (‖t‖ ^ 2) = 0
    · simp [ht]
    · have htS := norm_lt_of_bumpProfile_ne_zero hS ht
      have hmem : X + t ∈ closedBall (0 : E) R := hKsub (hball (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith))
      rw [indicator_of_mem hmem]
      simp only [hFn, inner_add_left, real_inner_smul_left, norm_add_sq_real]
      ring
  have hωc := continuous_bumpProfile_norm_sq (E := E) S
  have hωs := hasCompactSupport_bumpProfile_norm_sq (E := E) hS
  have hωint : Integrable (fun t : E => bumpProfile S (‖t‖ ^ 2)) μ :=
    hωc.integrable_of_hasCompactSupport hωs
  have h1 : Integrable (fun t : E => Fn X * bumpProfile S (‖t‖ ^ 2)) μ := hωint.const_mul _
  have h2 : Integrable (fun t : E => ⟪p + (2 * c) • X, t⟫ * bumpProfile S (‖t‖ ^ 2)) μ :=
    ((continuous_const.inner continuous_id).mul hωc).integrable_of_hasCompactSupport hωs.mul_left
  have h3' : Integrable (fun t : E => ‖t‖ ^ 2 * bumpProfile S (‖t‖ ^ 2)) μ :=
    ((continuous_norm.pow 2).mul hωc).integrable_of_hasCompactSupport hωs.mul_left
  have h3 : Integrable (fun t : E => c * (‖t‖ ^ 2 * bumpProfile S (‖t‖ ^ 2))) μ :=
    h3'.const_mul c
  have h4 : Integrable (fun t : E =>
      (closedBall (0 : E) R).indicator Fn (X + t) * bumpProfile S (‖t‖ ^ 2)) μ := by
    refine integrable_mul_of_continuousOn
      (W := fun t => (closedBall (0 : E) R).indicator Fn (X + t)) (O := closedBall 0 (3 * S))
      (hWc.comp (by fun_prop) fun y hy => ?_) hωc hωs
      ((tsupport_bumpProfile_subset hS).trans (closedBall_subset_closedBall (by linarith)))
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa using hy
  have h12 : Integrable (fun t : E => Fn X * bumpProfile S (‖t‖ ^ 2)
      + ⟪p + (2 * c) • X, t⟫ * bumpProfile S (‖t‖ ^ 2)) μ := h1.add h2
  have h123 : Integrable (fun t : E => Fn X * bumpProfile S (‖t‖ ^ 2)
      + ⟪p + (2 * c) • X, t⟫ * bumpProfile S (‖t‖ ^ 2)
      + c * (‖t‖ ^ 2 * bumpProfile S (‖t‖ ^ 2))) μ := h12.add h3
  refine ⟨(h123.sub h4).congr (Eventually.of_forall fun t => (hid t).symm), ?_⟩
  have hzero : ∫ t, ⟪p + (2 * c) • X, t⟫ * bumpProfile S (‖t‖ ^ 2) ∂μ = 0 := by
    have := integral_neg_eq_self
      (fun t : E => ⟪p + (2 * c) • X, t⟫ * bumpProfile S (‖t‖ ^ 2)) μ
    simp only [inner_neg_right, norm_neg, neg_mul, integral_neg] at this
    linarith
  have hJ : ∫ t, ‖t‖ ^ 2 * bumpProfile S (‖t‖ ^ 2) ∂μ ≤
      S ^ 2 * ∫ t, bumpProfile S (‖t‖ ^ 2) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono h3' (hωint.const_mul _) fun t => ?_
    by_cases ht : bumpProfile S (‖t‖ ^ 2) = 0
    · simp [ht]
    · have htS := norm_lt_of_bumpProfile_ne_zero hS ht
      have : ‖t‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg t) htS.le 2
      exact mul_le_mul_of_nonneg_right this (bumpProfile_nonneg _ _)
  calc _ = ∫ t, (Fn X * bumpProfile S (‖t‖ ^ 2) + ⟪p + (2 * c) • X, t⟫ * bumpProfile S (‖t‖ ^ 2)
          + c * (‖t‖ ^ 2 * bumpProfile S (‖t‖ ^ 2))
          - (closedBall (0 : E) R).indicator Fn (X + t) * bumpProfile S (‖t‖ ^ 2)) ∂μ :=
        integral_congr_ae (Eventually.of_forall hid)
    _ = Fn X * ∫ t, bumpProfile S (‖t‖ ^ 2) ∂μ + 0
          + c * ∫ t, ‖t‖ ^ 2 * bumpProfile S (‖t‖ ^ 2) ∂μ
          - ∫ t, (closedBall (0 : E) R).indicator Fn (X + t) * bumpProfile S (‖t‖ ^ 2) ∂μ := by
        rw [integral_sub h123 h4, integral_add h12 h3, integral_add h1 h2,
          integral_const_mul, integral_const_mul, hzero]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hJ hc]

/-- The weighted average of `g X + ⟪p, t⟫ - g (X + t)` is at least
`smoothTransition (11/36) · (r ‖p - q‖ / 2)` times the volume of a ball of radius `r / 2`, when
`X` and `Y` are contact points with slopes `p` and `q` and `‖Y - X‖ ≤ r`. -/
theorem lower_bound_integral_affine_sub
    {X Y p q : E} {r : ℝ} (hr : 0 < r) (hXY : ‖Y - X‖ ≤ r) (hd : p ≠ q)
    (hball : closedBall X (3 * (3 * r)) ⊆ ball 0 R)
    (hX : IsContactPoint g R p X) (hY : IsContactPoint g R q Y)
    (hint : Integrable
      (fun t => (g X + ⟪p, t⟫ - g (X + t)) * bumpProfile (3 * r) (‖t‖ ^ 2)) μ) :
    Real.smoothTransition (11 / 36) * (r * ‖p - q‖ / 2) *
        ((r / 2) ^ Module.finrank ℝ E * (μ (ball 0 1)).toReal) ≤
      ∫ t, (g X + ⟪p, t⟫ - g (X + t)) * bumpProfile (3 * r) (‖t‖ ^ 2) ∂μ := by
  have hKsub : ball (0 : E) R ⊆ closedBall 0 R := ball_subset_closedBall
  have hκ0pos : 0 < Real.smoothTransition (11 / 36) :=
    Real.smoothTransition.pos_of_pos (by norm_num)
  have hS : 0 < 3 * r := by positivity
  have hdpos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  obtain ⟨w₀, hw₀def⟩ : ∃ w₀ : E, w₀ = (r / ‖p - q‖) • (p - q) := ⟨_, rfl⟩
  have hw₀ : ‖w₀‖ = r := by
    rw [hw₀def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hw₀d : ⟪p - q, w₀⟫ = r * ‖p - q‖ := by
    rw [hw₀def, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  set c0 := Real.smoothTransition (11 / 36) * (r * ‖p - q‖ / 2) with hc0
  have hc0nn : 0 ≤ c0 := by positivity
  set A : Set E := closedBall (Y + w₀ - X) (r / 2) with hA
  have hAm : MeasurableSet A := measurableSet_closedBall
  have hpt : ∀ t : E, A.indicator (fun _ => c0) t ≤
      (g X + ⟪p, t⟫ - g (X + t)) * bumpProfile (3 * r) (‖t‖ ^ 2) := by
    intro t
    by_cases htA : t ∈ A
    · rw [indicator_of_mem htA]
      obtain ⟨u, hu⟩ : ∃ u : E, u = t - (Y + w₀ - X) := ⟨_, rfl⟩
      have hu' : ‖u‖ ≤ r / 2 := by
        rw [hu]
        simpa [hA, mem_closedBall, dist_eq_norm] using htA
      have ht' : t = (Y - X) + (w₀ + u) := by rw [hu]; abel
      have hy' : X + t - Y = w₀ + u := by rw [hu]; abel
      have htn : ‖t‖ ≤ 5 * r / 2 := by
        have h1 : ‖t‖ ≤ ‖Y - X‖ + (‖w₀‖ + ‖u‖) := by
          rw [ht']
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        linarith
      have hyK : X + t ∈ closedBall (0 : E) R := hKsub (hball (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith))
      have hgY := hY.le_affine hyK
      have hgX := hX.le_affine hY.1
      rw [hy'] at hgY
      have hpt1 : ⟪p, t⟫ = ⟪p, Y - X⟫ + (⟪p, w₀⟫ + ⟪p, u⟫) := by
        conv_lhs => rw [ht']
        rw [inner_add_right, inner_add_right]
      have hdw : ⟪p, w₀⟫ - ⟪q, w₀⟫ = r * ‖p - q‖ := by rw [← inner_sub_left]; exact hw₀d
      have hdu : -(‖p - q‖ * (r / 2)) ≤ ⟪p, u⟫ - ⟪q, u⟫ := by
        rw [← inner_sub_left]
        have h1 := abs_real_inner_le_norm (p - q) u
        have h2 : ‖p - q‖ * ‖u‖ ≤ ‖p - q‖ * (r / 2) :=
          mul_le_mul_of_nonneg_left hu' (norm_nonneg _)
        linarith [(abs_le.1 h1).1]
      rw [inner_add_right] at hgY
      have hk : r * ‖p - q‖ / 2 ≤ g X + ⟪p, t⟫ - g (X + t) := by
        rw [hpt1]
        nlinarith
      have hω := smoothTransition_le_bumpProfile (E := E) (S := 3 * r) hS
        (y := t) (by linarith)
      calc c0 = (r * ‖p - q‖ / 2) * Real.smoothTransition (11 / 36) := by rw [hc0]; ring
        _ ≤ _ := mul_le_mul hk hω hκ0pos.le ((by positivity : (0 : ℝ) ≤ r * ‖p - q‖ / 2).trans hk)
    · rw [indicator_of_notMem htA]
      by_cases hω : bumpProfile (3 * r) (‖t‖ ^ 2) = 0
      · simp [hω]
      · have htS := norm_lt_of_bumpProfile_ne_zero hS hω
        have hyK : X + t ∈ closedBall (0 : E) R := hKsub (hball (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith))
        have := hX.le_affine hyK
        rw [add_sub_cancel_left] at this
        exact mul_nonneg (by linarith) (bumpProfile_nonneg _ _)
  have hAfin : μ A ≠ ⊤ := measure_closedBall_lt_top.ne
  have hindint : Integrable (A.indicator fun _ => c0) μ :=
    (integrable_indicator_iff hAm).2 (integrableOn_const hAfin)
  calc _ = ∫ t, A.indicator (fun _ => c0) t ∂μ := by
        rw [integral_indicator_const _ hAm, hA, measureReal_def, Measure.addHaar_closedBall_center,
          measure_closedBall_toReal (0 : E) (by positivity), smul_eq_mul]
        ring
    _ ≤ _ := integral_mono hindint hint hpt

/-- The constant in the slope estimate. -/
noncomputable def slopeConstant (n : ℕ) (c : ℝ) : ℝ :=
  18 * (2 ^ n * 3 ^ n) * c / Real.smoothTransition (11 / 36)

theorem slopeConstant_nonneg (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ slopeConstant n c :=
  div_nonneg (by positivity) (Real.smoothTransition.nonneg _)

/-- **Slope estimate.** Let `g + c ‖·‖²` be weakly subharmonic on `ball 0 R` and `g` continuous on
`closedBall 0 R`. If `X` and `Y` are contact points with slopes `p` and `q`, `‖Y - X‖ ≤ r` and
`closedBall X (9 r) ⊆ ball 0 R`, then `‖p - q‖ ≤ C r` with `C` depending only on `dim E` and `c`. -/
theorem norm_sub_le_of_isContactPoint
    (hc : 0 ≤ c) (hgc : ContinuousOn g (closedBall 0 R))
    (hsub : IsWeakSubharmonicOn (fun X => g X + c * ‖X‖ ^ 2) (ball 0 R) μ)
    {X Y p q : E} {r : ℝ} (hr : 0 < r) (hXR : ‖X‖ + 9 * r < R) (hXY : ‖Y - X‖ ≤ r)
    (hX : IsContactPoint g R p X) (hY : IsContactPoint g R q Y) :
    ‖p - q‖ ≤ slopeConstant (Module.finrank ℝ E) c * r := by
  by_cases hd : p = q
  · rw [hd, sub_self, norm_zero]
    exact mul_nonneg (slopeConstant_nonneg _ hc) hr.le
  have hκ0pos : 0 < Real.smoothTransition (11 / 36) :=
    Real.smoothTransition.pos_of_pos (by norm_num)
  have hS : 0 < 3 * r := by positivity
  have hball : closedBall X (3 * (3 * r)) ⊆ ball 0 R := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le y X
    linarith
  obtain ⟨hint, hup⟩ := integrable_and_integral_affine_sub_le hgc hsub p hS hX.1 hball hc
  have hlow := lower_bound_integral_affine_sub hr hXY hd hball hX hY hint
  set n := Module.finrank ℝ E with hn
  set κ := (μ (ball (0 : E) 1)).toReal with hκ
  have hκpos : 0 < κ := measure_ball_toReal_pos
  have hωint : Integrable (fun t : E => bumpProfile (3 * r) (‖t‖ ^ 2)) μ :=
    (continuous_bumpProfile_norm_sq (E := E) (3 * r)).integrable_of_hasCompactSupport
      (hasCompactSupport_bumpProfile_norm_sq hS)
  have hind : Integrable ((closedBall (0 : E) (3 * r)).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hI : ∫ t, bumpProfile (3 * r) (‖t‖ ^ 2) ∂μ ≤ (3 * r) ^ n * κ := by
    calc _ ≤ ∫ t, (closedBall (0 : E) (3 * r)).indicator (fun _ => (1 : ℝ)) t ∂μ := by
          refine integral_mono hωint hind fun t => ?_
          by_cases ht : bumpProfile (3 * r) (‖t‖ ^ 2) = 0
          · rw [ht]
            exact indicator_nonneg (fun _ _ => zero_le_one) t
          · have htS := norm_lt_of_bumpProfile_ne_zero hS ht
            rw [indicator_of_mem (mem_closedBall_zero_iff.2 htS.le)]
            exact bumpProfile_le_one _ _
      _ = (3 * r) ^ n * κ := by
          rw [integral_indicator_const _ measurableSet_closedBall, measureReal_def,
            measure_closedBall_toReal (0 : E) (by positivity), smul_eq_mul, mul_one]
  have hP : 0 < r * (r ^ n * κ) := by positivity
  have h1 : Real.smoothTransition (11 / 36) * (r * ‖p - q‖ / 2) * ((r / 2) ^ n * κ) ≤
      c * (3 * r) ^ 2 * ((3 * r) ^ n * κ) :=
    hlow.trans (hup.trans (mul_le_mul_of_nonneg_left hI (by positivity)))
  have hL : Real.smoothTransition (11 / 36) * (r * ‖p - q‖ / 2) * ((r / 2) ^ n * κ) =
      Real.smoothTransition (11 / 36) * ‖p - q‖ * (r * (r ^ n * κ)) / (2 * 2 ^ n) := by
    rw [div_pow]
    field_simp
  have hRr : c * (3 * r) ^ 2 * ((3 * r) ^ n * κ) = 9 * 3 ^ n * c * r * (r * (r ^ n * κ)) := by
    rw [mul_pow]
    ring
  rw [hL, hRr, div_le_iff₀ (by positivity)] at h1
  have h2 : (Real.smoothTransition (11 / 36) * ‖p - q‖) * (r * (r ^ n * κ)) ≤
      (18 * (2 ^ n * 3 ^ n) * c * r) * (r * (r ^ n * κ)) := by
    calc _ ≤ _ := h1
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 hP
  rw [slopeConstant, div_mul_eq_mul_div, le_div_iff₀ hκ0pos]
  linarith

end Slope

/-! ### The contact set -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isContactPoint_iff {g : E → ℝ} {R : ℝ} {p X : E} :
    IsContactPoint g R p X ↔
      X ∈ closedBall (0 : E) R ∧ IsMaxOn (fun Y => g Y - ⟪p, Y⟫) (closedBall (0 : E) R) X := by
  simp only [IsContactPoint, isMaxOn_iff]

/-- The contact set: the points of `ball 0 (R - r₀)` that maximize `g - ⟪p, ·⟫` over
`closedBall 0 R` for some slope `p` with `‖p‖ < δ`. -/
def contactSet (g : E → ℝ) (R r₀ δ : ℝ) : Set E :=
  {X | X ∈ ball (0 : E) (R - r₀) ∧ ∃ p : E, ‖p‖ < δ ∧ IsContactPoint g R p X}

/-- **The contact set has positive measure.** Let `g` be continuous on `closedBall 0 R` with
`Δ g ≥ -M` on `ball 0 R` in the weak sense, i.e. `g + M ‖·‖² / (2 n)` is weakly subharmonic, where
`n = dim E`. Suppose that for every slope `p` with `‖p‖ < δ`, every maximizer of
`X ↦ g X - ⟪p, X⟫` over `closedBall 0 R` lies in `ball 0 (R - r₀)`. Then the set of such
maximizers (for all slopes `‖p‖ < δ`) has positive measure. -/
theorem measure_contactSet_pos {g : E → ℝ} {R r₀ δ M : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hgc : ContinuousOn g (closedBall 0 R))
    (hsub : IsWeakSubharmonicOn
      (fun X => g X + M / (2 * (Module.finrank ℝ E : ℝ)) * ‖X‖ ^ 2) (ball 0 R) μ)
    (hmax : ∀ p : E, ‖p‖ < δ → ∀ X, IsContactPoint g R p X → X ∈ ball (0 : E) (R - r₀)) :
    0 < μ (contactSet g R r₀ δ) := by
  classical
  set c : ℝ := M / (2 * (Module.finrank ℝ E : ℝ)) with hc_def
  have hc : 0 ≤ c := by positivity
  set C := slopeConstant (Module.finrank ℝ E) c with hC_def
  have hC : 0 ≤ C := slopeConstant_nonneg _ hc
  set Sg := contactSet g R r₀ δ with hSg
  -- the slope at a contact point is unique
  have hunique : ∀ X ∈ ball (0 : E) (R - r₀), ∀ p q : E, IsContactPoint g R p X →
      IsContactPoint g R q X → p = q := by
    intro X hX p q hp hq
    refine eq_of_forall_dist_le fun ε hε => ?_
    set r := min (r₀ / 9) (ε / (C + 1)) with hr_def
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hr9 : 9 * r ≤ r₀ := by linarith [min_le_left (r₀ / 9) (ε / (C + 1))]
    have hXR : ‖X‖ + 9 * r < R := by
      rw [mem_ball_zero_iff] at hX
      linarith
    have h := norm_sub_le_of_isContactPoint hc hgc hsub hr hXR (by simp [hr.le]) hp hq
    rw [dist_eq_norm]
    refine h.trans ?_
    calc C * r ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ = ε * (C / (C + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity)) hε.le
      _ = ε := mul_one ε
  -- the slope map
  set F : E → E := fun X =>
    if h : ∃ p : E, ‖p‖ < δ ∧ IsContactPoint g R p X then h.choose else 0 with hF_def
  have hF : ∀ X ∈ Sg, ‖F X‖ < δ ∧ IsContactPoint g R (F X) X := by
    intro X hX
    have h : ∃ p : E, ‖p‖ < δ ∧ IsContactPoint g R p X := hX.2
    have hFX : F X = h.choose := by
      simp only [hF_def]
      split_ifs
      rfl
    rw [hFX]
    exact h.choose_spec
  -- the slope map is Lipschitz on the contact set
  have hLip : LipschitzOnWith (Real.toNNReal (max C (2 * δ / (r₀ / 9)))) F Sg := by
    refine LipschitzOnWith.of_dist_le_mul fun X hX Y hY => ?_
    have hm : 0 ≤ max C (2 * δ / (r₀ / 9)) := le_max_of_le_left hC
    rw [Real.coe_toNNReal _ hm, dist_eq_norm, dist_eq_norm]
    by_cases hz : X = Y
    · simp [hz]
    have hpos : 0 < ‖X - Y‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    by_cases hXY : ‖X - Y‖ ≤ r₀ / 9
    · have hXR : ‖X‖ + 9 * ‖X - Y‖ < R := by
        have := mem_ball_zero_iff.1 hX.1
        linarith
      have h := norm_sub_le_of_isContactPoint hc hgc hsub hpos hXR (norm_sub_rev Y X).le
        (hF X hX).2 (hF Y hY).2
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have h1 : ‖F X - F Y‖ ≤ ‖F X‖ + ‖F Y‖ := norm_sub_le _ _
      have h2 := (hF X hX).1
      have h3 := (hF Y hY).1
      have h4 : 2 * δ ≤ 2 * δ / (r₀ / 9) * ‖X - Y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 hXY) hδ]
      calc ‖F X - F Y‖ ≤ 2 * δ := by linarith
        _ ≤ 2 * δ / (r₀ / 9) * ‖X - Y‖ := h4
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  -- the slope map is onto `ball 0 δ`
  have hsurj : ball (0 : E) δ ⊆ F '' Sg := by
    intro p hp
    rw [mem_ball_zero_iff] at hp
    have hcont : ContinuousOn (fun Y => g Y - ⟪p, Y⟫) (closedBall (0 : E) R) :=
      hgc.sub (continuous_const.inner continuous_id).continuousOn
    obtain ⟨X, hXB, hXmax⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
      ⟨0, mem_closedBall_self hR.le⟩ hcont
    have hXc : IsContactPoint g R p X := isContactPoint_iff.2 ⟨hXB, hXmax⟩
    have hXS : X ∈ Sg := ⟨hmax p hp X hXc, p, hp, hXc⟩
    exact ⟨X, hXS, hunique X hXS.1 _ _ (hF X hXS).2 hXc⟩
  by_contra hcon
  have hzero : μ Sg = 0 := le_antisymm (not_lt.1 hcon) bot_le
  have h0 := measure_image_eq_zero_of_lipschitzOnWith hLip hzero
  have h5 := measure_mono (μ := μ) hsurj
  rw [h0] at h5
  exact (measure_ball_pos μ 0 hδ).ne' (le_antisymm h5 bot_le)

/-- A null set does not contain the contact set. -/
theorem exists_mem_contactSet_diff {g : E → ℝ} {R r₀ δ M : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hgc : ContinuousOn g (closedBall 0 R))
    (hsub : IsWeakSubharmonicOn
      (fun X => g X + M / (2 * (Module.finrank ℝ E : ℝ)) * ‖X‖ ^ 2) (ball 0 R) μ)
    (hmax : ∀ p : E, ‖p‖ < δ → ∀ X, IsContactPoint g R p X → X ∈ ball (0 : E) (R - r₀))
    {N : Set E} (hN : μ N = 0) : (contactSet g R r₀ δ \ N).Nonempty := by
  rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty]
  intro hsubN
  have h := measure_mono (μ := μ) hsubN
  rw [hN] at h
  exact (measure_contactSet_pos hR hr₀ hδ hM hgc hsub hmax).ne' (le_antisymm h bot_le)

end RandomSandpile
