import SandpilePercolationBall.Continuum.VisibleBound

/-!
# Uniform visibility of the pair kernel, with the size of the polynomial

The visibility bound `exists_ball_le_abs_dipolePairKernel_sub_harmonicPolys` gives a lower bound
`c₀` for `|K - q|` on a ball of radius `δ`, uniformly in `q`. Here the bound is made proportional
to the size of `q`: for every parameter and every `q` in a finite-dimensional space, there is a
ball of radius `δ` on which `|K - q| ≥ c₀ (1 + ν(q))`, for any seminorm-like functional `ν`.

## Main results

* `polyNorm_zero`, `polyNorm_add_le`, `polyNorm_smul`: the sup norm `polyNorm` on the unit ball
  is subadditive and absolutely homogeneous on continuous functions.
* `exists_forall_ball_le_abs_sub_mul_of_isCompact`: the uniform distance from a
  finite-dimensional space, with the size `ν(q)` of the element.
* `exists_ball_le_abs_dipolePairKernel_sub_polyNorm`: the case of the pair kernel and the harmonic
  polynomials of degree at most `j`, with `ν = polyNorm`.

## Proof

The proof of `exists_forall_ball_le_abs_sub_of_isCompact` gives
`c₀ ≤ s⁻¹ |K p - q|` with `s = max(1, |v|)`, `v` the coordinates of `q` in a basis `(b_i)`.
Since `q = ∑ v_i b_i`, `ν(q) ≤ ∑ |v_i| ν(b_i) ≤ |v| C` with `C = ∑ ν(b_i)`, hence
`1 + ν(q) ≤ (1 + C) s`.
-/

open Set Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### The norm `polyNorm` -/

/-- The norm of the zero function vanishes. -/
theorem polyNorm_zero : polyNorm (0 : Space d → ℝ) = 0 :=
  le_antisymm (polyNorm_le fun _ _ => by simp) (polyNorm_nonneg _)

/-- The norm `polyNorm` is subadditive on continuous functions. -/
theorem polyNorm_add_le {P Q : Space d → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    polyNorm (P + Q) ≤ polyNorm P + polyNorm Q :=
  polyNorm_le fun _ hX => (abs_add_le _ _).trans
    (add_le_add (abs_le_polyNorm hP hX) (abs_le_polyNorm hQ hX))

private theorem polyNorm_smul_le {P : Space d → ℝ} (hP : Continuous P) (c : ℝ) :
    polyNorm (c • P) ≤ |c| * polyNorm P :=
  polyNorm_le fun X hX => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_polyNorm hP hX) (abs_nonneg c)

/-- The norm `polyNorm` is absolutely homogeneous on continuous functions. -/
theorem polyNorm_smul {P : Space d → ℝ} (hP : Continuous P) (c : ℝ) :
    polyNorm (c • P) = |c| * polyNorm P := by
  refine le_antisymm (polyNorm_smul_le hP c) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [polyNorm_zero]
  · have h := polyNorm_smul_le (hP.const_smul c) c⁻¹
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    have hpos : 0 < |c| := abs_pos.mpr hc
    calc |c| * polyNorm P ≤ |c| * (|c|⁻¹ * polyNorm (c • P)) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = polyNorm (c • P) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-! ### Uniform distance from a finite-dimensional space, with the size of the element -/

private theorem functional_sum_le {E : Type*} (V : Submodule ℝ (E → ℝ)) (ν : (E → ℝ) → ℝ)
    (hνadd : ∀ q ∈ V, ∀ q' ∈ V, ν (q + q') ≤ ν q + ν q')
    (hνsmul : ∀ (t : ℝ), ∀ q ∈ V, ν (t • q) ≤ |t| * ν q) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (f : ι → E → ℝ) (hf : ∀ i, f i ∈ V) :
    ν (∑ i ∈ s, c i • f i) ≤ ∑ i ∈ s, |c i| * ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hνsmul 0 0 V.zero_mem
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hmem : ∑ i ∈ s, c i • f i ∈ V := V.sum_mem fun i _ => V.smul_mem _ (hf i)
    exact (hνadd _ (V.smul_mem _ (hf a)) _ hmem).trans
      (add_le_add (hνsmul _ _ (hf a)) ih)

/-- **Uniform distance from a finite-dimensional space, with the size of the element.** Let `P`
be compact, `U` open, `K` jointly continuous at the points of `P × U`, and `V` a
finite-dimensional space of continuous functions none of which, except `0`, vanishes identically
on `U`. Let `ν ≥ 0` on `V` be subadditive and satisfy `ν(t q) ≤ |t| ν(q)`. If no `K p`, `p ∈ P`,
agrees on `U` with an element of `V`, then there are `c₀ > 0` and `δ > 0` such that for all
`p ∈ P` and `q ∈ V`, `|K p - q| ≥ c₀ (1 + ν(q))` on some ball of radius `δ` contained in `U`. -/
theorem exists_forall_ball_le_abs_sub_mul_of_isCompact {T E : Type*} [TopologicalSpace T]
    [PseudoMetricSpace E] {P : Set T} (hP : IsCompact P) {U : Set E} (hU : IsOpen U)
    {K : T → E → ℝ} (hK : ∀ p ∈ P, ∀ X ∈ U, ContinuousAt (Function.uncurry K) (p, X))
    (V : Submodule ℝ (E → ℝ)) [FiniteDimensional ℝ V] (hVc : ∀ q ∈ V, Continuous q)
    (hV0 : ∀ q ∈ V, EqOn q 0 U → q = 0) (hKV : ∀ p ∈ P, ∀ q ∈ V, ¬ EqOn (K p) q U)
    (ν : (E → ℝ) → ℝ) (hν0 : ∀ q ∈ V, 0 ≤ ν q)
    (hνadd : ∀ q ∈ V, ∀ q' ∈ V, ν (q + q') ≤ ν q + ν q')
    (hνsmul : ∀ (t : ℝ), ∀ q ∈ V, ν (t • q) ≤ |t| * ν q) :
    ∃ c₀ > 0, ∃ δ > 0, ∀ p ∈ P, ∀ q ∈ V, ∃ Y, ball Y δ ⊆ U ∧
      ∀ X ∈ ball Y δ, c₀ * (1 + ν q) ≤ |K p X - q X| := by
  classical
  set b := Module.finBasis ℝ V
  set m := Module.finrank ℝ V
  set S : Set (ℝ × (Fin m → ℝ)) := sphere 0 1 ∩ {v | 0 ≤ v.1}
  have hS : IsCompact S :=
    (isCompact_sphere 0 1).inter_right (isClosed_le continuous_const continuous_fst)
  set f : T × ℝ × (Fin m → ℝ) → E → ℝ := fun c X =>
    c.2.1 * K c.1 X - ∑ i, c.2.2 i * (b i : E → ℝ) X
  -- The coefficient combinations.
  have hcomb : ∀ (u : Fin m → ℝ) (X : E),
      ((∑ i, u i • b i : V) : E → ℝ) X = ∑ i, u i * (b i : E → ℝ) X :=
    fun u X => by simp [Finset.sum_apply]
  have hcont : ∀ c ∈ P ×ˢ S, ∀ X ∈ U, ContinuousAt (Function.uncurry f) (c, X) := by
    rintro ⟨p, t, u⟩ ⟨hp, -⟩ X hX
    have h1 : ContinuousAt (fun c : (T × ℝ × (Fin m → ℝ)) × E => K c.1.1 c.2) ((p, t, u), X) :=
      ContinuousAt.comp_of_eq (g := Function.uncurry K) (hK p hp X hX)
        (continuousAt_fst.fst.prodMk continuousAt_snd) rfl
    have h2 : Continuous fun c : (T × ℝ × (Fin m → ℝ)) × E =>
        ∑ i, c.1.2.2 i * (b i : E → ℝ) c.2 :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst.snd.snd).mul
          ((hVc _ (b i).2).comp continuous_snd)
    exact (continuous_fst.snd.fst.continuousAt.mul h1).sub h2.continuousAt
  have hne : ∀ c ∈ P ×ˢ S, ∃ X ∈ U, f c X ≠ 0 := by
    rintro ⟨p, t, u⟩ ⟨hp, hsph, ht⟩
    rw [mem_sphere_zero_iff_norm, Prod.norm_def] at hsph
    by_contra hall
    push Not at hall
    set Q : V := ∑ i, u i • b i
    have hQ : ∀ X ∈ U, t * K p X = (Q : E → ℝ) X := fun X hX => by
      rw [hcomb]
      exact sub_eq_zero.mp (hall X hX)
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | htpos
    · -- `t = 0`: then `Q` vanishes on `U`, so `u = 0`, contradicting `max |t| |u| = 1`.
      have hQ0 : (Q : E → ℝ) = 0 := hV0 _ Q.2 fun X hX => by simpa using (hQ X hX).symm
      have hu : u = 0 := by
        have h0 : Q = 0 := Subtype.ext hQ0
        rw [← b.repr_sum_self u]
        exact (congrArg (fun r => ⇑(b.repr r)) h0).trans (by simp)
      simp [hu] at hsph
    · -- `t > 0`: then `K p` agrees on `U` with `Q / t ∈ V`.
      refine hKV p hp (t⁻¹ • (Q : E → ℝ)) (V.smul_mem _ Q.2) fun X hX => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← hQ X hX, ← mul_assoc, inv_mul_cancel₀ htpos.ne',
        one_mul]
  obtain ⟨c₀, hc₀, δ, hδ, h⟩ := exists_forall_ball_le_abs_of_isCompact (hP.prod hS) hU hcont hne
  set Cb : ℝ := ∑ i, ν (b i : E → ℝ)
  have hCb : 0 ≤ Cb := Finset.sum_nonneg fun i _ => hν0 _ (b i).2
  have hCb1 : 0 < 1 + Cb := by linarith
  refine ⟨c₀ / (1 + Cb), div_pos hc₀ hCb1, δ, hδ, fun p hp q hq => ?_⟩
  set v : Fin m → ℝ := fun i => b.repr ⟨q, hq⟩ i
  set s : ℝ := max 1 ‖v‖
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs : 0 < s := one_pos.trans_le hs1
  have hmem : (p, (s⁻¹, s⁻¹ • v)) ∈ P ×ˢ S := by
    refine ⟨hp, ?_, inv_nonneg.mpr hs.le⟩
    have hmax : max s⁻¹ (s⁻¹ * ‖v‖) = s⁻¹ * max 1 ‖v‖ := by
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hs.le), mul_one]
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hs.le), hmax]
    exact inv_mul_cancel₀ hs.ne'
  obtain ⟨Y, hYU, hY⟩ := h _ hmem
  have hq'' : ∀ X, q X = ∑ i, v i * (b i : E → ℝ) X := fun X => by
    rw [← hcomb, b.sum_repr]
  -- The size of `q`.
  have hqsum : q = ∑ i, v i • (b i : E → ℝ) :=
    funext fun X => by simp [Finset.sum_apply, hq'' X]
  have hνq : ν q ≤ s * Cb := by
    calc ν q = ν (∑ i, v i • (b i : E → ℝ)) := by rw [← hqsum]
      _ ≤ ∑ i, |v i| * ν (b i : E → ℝ) :=
          functional_sum_le V ν hνadd hνsmul _ v (fun i => (b i : E → ℝ)) fun i => (b i).2
      _ ≤ ∑ i, s * ν (b i : E → ℝ) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hν0 _ (b i).2)
          have : |v i| ≤ ‖v‖ := by simpa using norm_le_pi_norm v i
          exact this.trans (le_max_right _ _)
      _ = s * Cb := by rw [Finset.mul_sum]
  refine ⟨Y, hYU, fun X hX => ?_⟩
  have hfX : f (p, (s⁻¹, s⁻¹ • v)) X = s⁻¹ * (K p X - q X) := by
    simp only [f, hq'', Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
  have h1 : c₀ ≤ s⁻¹ * |K p X - q X| := by
    calc c₀ ≤ |f (p, (s⁻¹, s⁻¹ • v)) X| := hY X hX
      _ = s⁻¹ * |K p X - q X| := by rw [hfX, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  have h2 : c₀ * s ≤ |K p X - q X| := by
    calc c₀ * s ≤ s⁻¹ * |K p X - q X| * s := mul_le_mul_of_nonneg_right h1 hs.le
      _ = |K p X - q X| := by field_simp
  have h3 : 1 + ν q ≤ (1 + Cb) * s := by linarith
  calc c₀ / (1 + Cb) * (1 + ν q) ≤ c₀ / (1 + Cb) * ((1 + Cb) * s) :=
        mul_le_mul_of_nonneg_left h3 (div_pos hc₀ hCb1).le
    _ = c₀ * s := by field_simp
    _ ≤ |K p X - q X| := h2

/-! ### The pair kernel -/

/-- **Uniform visibility of the pair kernel, with the size of the polynomial.** Let `d ≥ 2`,
`a ≠ 0`, `ρ > 0`, `R` and `j` be given. There are `c₀ > 0` and `0 < δ ≤ ρ` such that for all
parameters in `dipolePairParams d ρ R` and every harmonic polynomial `q` of degree at most `j`,
there is a ball of radius `δ` contained in `B_ρ(0)` on which
`|K - q| ≥ c₀ (1 + ‖q‖)`, where `‖q‖ = sup_{|X| ≤ 1} |q(X)|`. -/
theorem exists_ball_le_abs_dipolePairKernel_sub_polyNorm {a : ℝ} (hd : 2 ≤ d) (ha : a ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) (j : ℕ) :
    ∃ c₀ > 0, ∃ δ > 0, δ ≤ ρ ∧ ∀ (z n : Space d) (σ : ℝ) (B₁ w : Space d),
      (z, n, σ, B₁, w) ∈ dipolePairParams d ρ R →
      ∀ q ∈ harmonicPolys d j, ∃ Y, ball Y δ ⊆ ball 0 ρ ∧
        ∀ X ∈ ball Y δ, c₀ * (1 + polyNorm q) ≤ |dipolePairKernel d a z n σ B₁ w X - q X| := by
  have hout : ∀ {X Z : Space d}, X ∈ ball (0 : Space d) ρ → ρ ≤ ‖Z‖ → X ≠ Z := by
    rintro X Z hX hZ rfl
    rw [mem_ball_zero_iff] at hX
    linarith
  have hV : ∀ q ∈ harmonicPolys d j, AnalyticOnNhd ℝ q univ := fun q hq =>
    analyticOnNhd_of_mem_harmonicPolys hq
  have hVc : ∀ q ∈ harmonicPolys d j, Continuous q := fun q hq =>
    (contDiff_of_mem_harmonicPolys hq (n := 0)).continuous
  have hKc : ∀ p ∈ dipolePairParams d ρ R, ∀ X ∈ ball (0 : Space d) ρ,
      ContinuousAt (Function.uncurry fun (p : Space d × Space d × ℝ × Space d × Space d) X =>
        dipolePairKernel d a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 X) (p, X) := by
    rintro p ⟨hz, -, -, -, -, hz', -⟩ X hX
    exact continuousAt_dipolePairKernel continuousAt_fst.fst continuousAt_fst.snd.fst
      continuousAt_fst.snd.snd.fst continuousAt_fst.snd.snd.snd.fst
      continuousAt_fst.snd.snd.snd.snd continuousAt_snd (hout hX hz) (hout hX hz')
  have hV0 : ∀ q ∈ harmonicPolys d j, EqOn q 0 (ball (0 : Space d) ρ) → q = 0 := by
    intro q hq h0
    funext X
    exact (hV q hq).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ 0) (Filter.eventuallyEq_of_mem (ball_mem_nhds 0 hρ) h0) (mem_univ X)
  have hKV : ∀ p ∈ dipolePairParams d ρ R, ∀ q ∈ harmonicPolys d j,
      ¬ EqOn ((fun (p : Space d × Space d × ℝ × Space d × Space d) X =>
        dipolePairKernel d a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 X) p) q
        (ball (0 : Space d) ρ) := by
    rintro ⟨z, n, σ, B₁, w⟩ ⟨hz, -, hn, -, -, hz', hN⟩ q hq hKq
    refine not_exists_analyticOnNhd_eqOn_dipolePairKernel hd ha (n := n) (σ := σ)
      (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)) ?_ isOpen_ball
      ⟨0, mem_ball_self hρ⟩ (fun h => hout h hz rfl) (fun h => hout h hz' rfl) ⟨q, hV q hq, hKq⟩
    intro h0
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h0
    simp at hN
  obtain ⟨c₀, hc₀, δ, hδ, h⟩ := exists_forall_ball_le_abs_sub_mul_of_isCompact
    (isCompact_dipolePairParams d ρ R) isOpen_ball hKc (harmonicPolys d j) hVc hV0 hKV
    polyNorm (fun q _ => polyNorm_nonneg q)
    (fun q hq q' hq' => polyNorm_add_le (hVc q hq) (hVc q' hq'))
    (fun t q hq => (polyNorm_smul (hVc q hq) t).le)
  refine ⟨c₀, hc₀, min δ ρ, lt_min hδ hρ, min_le_right _ _, fun z n σ B₁ w hp q hq => ?_⟩
  obtain ⟨Y, hY, hYq⟩ := h (z, n, σ, B₁, w) hp q hq
  have hsub : ball Y (min δ ρ) ⊆ ball Y δ := ball_subset_ball (min_le_left _ _)
  exact ⟨Y, hsub.trans hY, fun X hX => hYq X (hsub hX)⟩

end SandpileBall
