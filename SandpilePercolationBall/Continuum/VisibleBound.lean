import SandpilePercolationBall.Continuum.VisibleNonPolynomial
import SandpilePercolationBall.Lifts.LiftPolynomial

/-!
# A uniform lower bound for the distance of the pair kernel from harmonic polynomials

This is the continuum half of the visibility estimate (visible) of Section 4.3 of the proof. Work
in units of the observation scale: the observation ball is `B₀ = B_ρ(0)` (`ρ = 1/10` in the
proof). The parameters `(z, n, σ, B₁, w)` of the pair kernel `K` (`dipolePairKernel`) range over
the compact set `dipolePairParams d ρ R`:
`ρ ≤ |z| ≤ R`, `|n| = 1`, `0 ≤ σ ≤ R`, `ρ ≤ |z + σ n|` (both poles outside `B₀`), and the
normalization of the jets `|B₁| + |σ B₁ - w| + |w| = 1`, that is
`|B₁| + σ (|A₁| + |A₂|) = 1` with `A₂ = w / σ`, `A₁ = B₁ - A₂` for `σ > 0`. A single dipole
`A · ∇_z Γ(|X - z|)` with `|A| = 1` is the case `(z, n, 0, A, 0)`; the merged limit
`B₁ · ∇_z Γ + (w ⊗ n) : D_z² Γ` is the case `σ = 0`, normalized by `|B₁| + 2 |w| = 1`.

The lower bound is stated in the form needed for sampling: the set where `|K - q| ≥ c₀` contains
a ball of radius `δ` in `B₀`, uniformly in the parameters and in `q`. In particular
`sup_{B₀} |K - q| ≥ c₀`, and any set of sample points with at least `N` points in every ball of
radius `δ` in `B₀` has at least `N` points where `|K - q| ≥ c₀`.

## Main results

* `exists_ball_le_abs_dipolePairKernel_sub_harmonicPolys`: there are `c₀ > 0` and `δ > 0` such
  that for all parameters in the compact set and every harmonic polynomial `q` of degree at most
  `j`, the set `{X ∈ B₀ : |K(X) - q(X)| ≥ c₀}` contains a ball of radius `δ`.
* `exists_ball_le_abs_dipolePairKernel_sub`: the same for any finite-dimensional space of
  functions analytic on the whole space (for instance the polynomials of bounded degree).

## Proof

By `not_exists_analyticOnNhd_eqOn_dipolePairKernel`, `K` agrees on `B₀` with no element of the
space `V`. Fix a basis `(b_i)` of `V`. For `(t, u)` on the compact half-sphere
`max(|t|, |u|) = 1`, `t ≥ 0`, the function `t K - ∑ u_i b_i` does not vanish identically on `B₀`:
for `t > 0` since `K` is not in `V`, and for `t = 0` since `u ≠ 0` and a nonzero element of `V`
does not vanish on an open set. Joint continuity and compactness then give `m, δ > 0` such that
each of these functions has modulus at least `m` on some ball of radius `δ` in `B₀`
(`exists_forall_ball_le_abs_of_isCompact`). Finally `K - ∑ v_i b_i = s (t K - ∑ u_i b_i)` with
`s = max(1, |v|) ≥ 1`, `t = 1/s`, `u = v/s`.
-/

open Set Filter Topology Metric InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### Local-to-global over a compact parameter set -/

/-- **Uniform non-vanishing on balls.** Let `A` be compact, `U` open, and `f` jointly continuous
at the points of `A × U`. If for each `t ∈ A` the function `f t` does not vanish identically on
`U`, then there are `m > 0` and `δ > 0` such that for each `t ∈ A`, `|f t| ≥ m` on some ball of
radius `δ` contained in `U`. -/
theorem exists_forall_ball_le_abs_of_isCompact {T E : Type*} [TopologicalSpace T]
    [PseudoMetricSpace E] {A : Set T} (hA : IsCompact A) {U : Set E} (hU : IsOpen U)
    {f : T → E → ℝ} (hf : ∀ t ∈ A, ∀ X ∈ U, ContinuousAt (Function.uncurry f) (t, X))
    (hne : ∀ t ∈ A, ∃ X ∈ U, f t X ≠ 0) :
    ∃ m > 0, ∃ δ > 0, ∀ t ∈ A, ∃ Y, ball Y δ ⊆ U ∧ ∀ X ∈ ball Y δ, m ≤ |f t X| := by
  refine hA.induction_on (p := fun S => ∃ m > 0, ∃ δ > 0, ∀ t ∈ S, ∃ Y, ball Y δ ⊆ U ∧
    ∀ X ∈ ball Y δ, m ≤ |f t X|) ⟨1, one_pos, 1, one_pos, fun t ht => ht.elim⟩ ?_ ?_ ?_
  · rintro S S' hSS' ⟨m, hm, δ, hδ, h⟩
    exact ⟨m, hm, δ, hδ, fun t ht => h t (hSS' ht)⟩
  · rintro S S' ⟨m, hm, δ, hδ, h⟩ ⟨m', hm', δ', hδ', h'⟩
    refine ⟨min m m', lt_min hm hm', min δ δ', lt_min hδ hδ', ?_⟩
    rintro t (ht | ht)
    · obtain ⟨Y, hY, hYm⟩ := h t ht
      have hsub : ball Y (min δ δ') ⊆ ball Y δ := ball_subset_ball (min_le_left _ _)
      exact ⟨Y, hsub.trans hY, fun X hX => (min_le_left _ _).trans (hYm X (hsub hX))⟩
    · obtain ⟨Y, hY, hYm⟩ := h' t ht
      have hsub : ball Y (min δ δ') ⊆ ball Y δ' := ball_subset_ball (min_le_right _ _)
      exact ⟨Y, hsub.trans hY, fun X hX => (min_le_right _ _).trans (hYm X (hsub hX))⟩
  · intro t ht
    obtain ⟨X, hXU, hX⟩ := hne t ht
    have hpos : 0 < |f t X| := abs_pos.mpr hX
    have hev : ∀ᶠ q in 𝓝 (t, X), |f t X| / 2 < |Function.uncurry f q| :=
      continuousAt_const.eventually_lt (continuous_abs.continuousAt.comp (hf t ht X hXU))
        (half_lt_self hpos)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hev
    obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.mp (inter_mem hv (hU.mem_nhds hXU))
    refine ⟨u, mem_nhdsWithin_of_mem_nhds hu, |f t X| / 2, half_pos hpos, ε, hε,
      fun t' ht' => ⟨X, fun Y hY => (hεv hY).2, fun Y hY => ?_⟩⟩
    exact (huv (show (t', Y) ∈ u ×ˢ v from ⟨ht', (hεv hY).1⟩)).le

/-- **Uniform distance from a finite-dimensional space.** Let `P` be compact, `U` open, `K`
jointly continuous at the points of `P × U`, and `V` a finite-dimensional space of continuous
functions none of which, except `0`, vanishes identically on `U`. If no `K p`, `p ∈ P`, agrees on
`U` with an element of `V`, then there are `c₀ > 0` and `δ > 0` such that for all `p ∈ P` and
`q ∈ V`, `|K p - q| ≥ c₀` on some ball of radius `δ` contained in `U`. -/
theorem exists_forall_ball_le_abs_sub_of_isCompact {T E : Type*} [TopologicalSpace T]
    [PseudoMetricSpace E] {P : Set T} (hP : IsCompact P) {U : Set E} (hU : IsOpen U)
    {K : T → E → ℝ} (hK : ∀ p ∈ P, ∀ X ∈ U, ContinuousAt (Function.uncurry K) (p, X))
    (V : Submodule ℝ (E → ℝ)) [FiniteDimensional ℝ V] (hVc : ∀ q ∈ V, Continuous q)
    (hV0 : ∀ q ∈ V, EqOn q 0 U → q = 0) (hKV : ∀ p ∈ P, ∀ q ∈ V, ¬ EqOn (K p) q U) :
    ∃ c₀ > 0, ∃ δ > 0, ∀ p ∈ P, ∀ q ∈ V, ∃ Y, ball Y δ ⊆ U ∧
      ∀ X ∈ ball Y δ, c₀ ≤ |K p X - q X| := by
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
  refine ⟨c₀, hc₀, δ, hδ, fun p hp q hq => ?_⟩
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
  refine ⟨Y, hYU, fun X hX => ?_⟩
  have hq' : q X = ∑ i, v i * (b i : E → ℝ) X := by
    rw [← hcomb, b.sum_repr]
  have hfX : f (p, (s⁻¹, s⁻¹ • v)) X = s⁻¹ * (K p X - q X) := by
    simp only [f, hq', Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
  calc c₀ ≤ |f (p, (s⁻¹, s⁻¹ • v)) X| := hY X hX
    _ = s⁻¹ * |K p X - q X| := by rw [hfX, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    _ ≤ |K p X - q X| :=
      mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hs1)

/-! ### The parameter set -/

/-- The parameters `(z, n, σ, B₁, w)` of the pair kernel with both poles `z`, `z + σ n` outside
the ball `B_ρ(0)`, `|z| ≤ R`, `|n| = 1`, `0 ≤ σ ≤ R`, and the normalization of the jets
`|B₁| + |σ B₁ - w| + |w| = 1`. -/
def dipolePairParams (d : ℕ) (ρ R : ℝ) : Set (Space d × Space d × ℝ × Space d × Space d) :=
  {p | ρ ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2.1‖ = 1 ∧ 0 ≤ p.2.2.1 ∧ p.2.2.1 ≤ R ∧
    ρ ≤ ‖p.1 + p.2.2.1 • p.2.1‖ ∧
    ‖p.2.2.2.1‖ + ‖p.2.2.1 • p.2.2.2.1 - p.2.2.2.2‖ + ‖p.2.2.2.2‖ = 1}

theorem mem_dipolePairParams {ρ R : ℝ} {z n B₁ w : Space d} {σ : ℝ} :
    (z, n, σ, B₁, w) ∈ dipolePairParams d ρ R ↔
      ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ ‖n‖ = 1 ∧ 0 ≤ σ ∧ σ ≤ R ∧ ρ ≤ ‖z + σ • n‖ ∧
        ‖B₁‖ + ‖σ • B₁ - w‖ + ‖w‖ = 1 :=
  Iff.rfl

theorem isCompact_dipolePairParams (d : ℕ) (ρ R : ℝ) : IsCompact (dipolePairParams d ρ R) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hz : Continuous fun p : Space d × Space d × ℝ × Space d × Space d => ‖p.1‖ := by
      fun_prop
    have hn : Continuous fun p : Space d × Space d × ℝ × Space d × Space d => ‖p.2.1‖ := by
      fun_prop
    have hσ : Continuous fun p : Space d × Space d × ℝ × Space d × Space d => p.2.2.1 := by
      fun_prop
    have hz' : Continuous fun p : Space d × Space d × ℝ × Space d × Space d =>
        ‖p.1 + p.2.2.1 • p.2.1‖ := by
      fun_prop
    have hN : Continuous fun p : Space d × Space d × ℝ × Space d × Space d =>
        ‖p.2.2.2.1‖ + ‖p.2.2.1 • p.2.2.2.1 - p.2.2.2.2‖ + ‖p.2.2.2.2‖ := by
      fun_prop
    exact (isClosed_le continuous_const hz).inter ((isClosed_le hz continuous_const).inter
      ((isClosed_eq hn continuous_const).inter ((isClosed_le continuous_const hσ).inter
      ((isClosed_le hσ continuous_const).inter ((isClosed_le continuous_const hz').inter
      (isClosed_eq hN continuous_const))))))
  · refine (isBounded_iff_subset_closedBall 0).mpr ⟨max R 1, fun p hp => ?_⟩
    obtain ⟨-, hz, hn, hσ₀, hσ, -, hN⟩ := hp
    have h₀ := norm_nonneg (p.2.2.1 • p.2.2.2.1 - p.2.2.2.2)
    have hB : ‖p.2.2.2.1‖ ≤ 1 := by linarith [norm_nonneg p.2.2.2.2]
    have hw : ‖p.2.2.2.2‖ ≤ 1 := by linarith [norm_nonneg p.2.2.2.1]
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff, norm_prod_le_iff,
      norm_prod_le_iff, Real.norm_of_nonneg hσ₀]
    exact ⟨hz.trans (le_max_left _ _), hn.trans_le (le_max_right _ _),
      hσ.trans (le_max_left _ _), hB.trans (le_max_right _ _), hw.trans (le_max_right _ _)⟩

/-! ### The uniform lower bound -/

/-- Harmonic polynomials are analytic on the whole space. -/
theorem analyticOnNhd_of_mem_harmonicPolys {j : ℕ} {P : Space d → ℝ}
    (hP : P ∈ harmonicPolys d j) : AnalyticOnNhd ℝ P univ := by
  obtain ⟨hPh, B, hB⟩ := hP
  have h : P = taylorPoly P 0 j := funext fun X => HarmonicOnNhd.eq_taylorPoly_of_abs_le hPh hB 0 X
  have h2 := analyticOnNhd_taylorPoly P 0 j
  rwa [← h] at h2

/-- **Uniform visibility of the pair kernel**, for a finite-dimensional space `V` of functions
analytic on the whole space. There are `c₀ > 0` and `δ > 0` such that for all parameters in
`dipolePairParams d ρ R` and all `q ∈ V`, `|K - q| ≥ c₀` on some ball of radius `δ` contained
in `B_ρ(0)`. -/
theorem exists_ball_le_abs_dipolePairKernel_sub (hd : 2 ≤ d) (ha : a ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (R : ℝ) (V : Submodule ℝ (Space d → ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ q ∈ V, AnalyticOnNhd ℝ q univ) :
    ∃ c₀ > 0, ∃ δ > 0, ∀ p ∈ dipolePairParams d ρ R, ∀ q ∈ V, ∃ Y, ball Y δ ⊆ ball 0 ρ ∧
      ∀ X ∈ ball Y δ,
        c₀ ≤ |dipolePairKernel d a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 X - q X| := by
  have hout : ∀ {X Z : Space d}, X ∈ ball (0 : Space d) ρ → ρ ≤ ‖Z‖ → X ≠ Z := by
    rintro X Z hX hZ rfl
    rw [mem_ball_zero_iff] at hX
    linarith
  refine exists_forall_ball_le_abs_sub_of_isCompact (isCompact_dipolePairParams d ρ R)
    isOpen_ball (K := fun p X => dipolePairKernel d a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 X)
    ?_ V (fun q hq => continuousOn_univ.mp (hV q hq).continuousOn) ?_ ?_
  · rintro p ⟨hz, -, -, -, -, hz', -⟩ X hX
    exact continuousAt_dipolePairKernel continuousAt_fst.fst continuousAt_fst.snd.fst
      continuousAt_fst.snd.snd.fst continuousAt_fst.snd.snd.snd.fst
      continuousAt_fst.snd.snd.snd.snd continuousAt_snd (hout hX hz) (hout hX hz')
  · intro q hq h0
    funext X
    exact (hV q hq).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ 0) (eventuallyEq_of_mem (ball_mem_nhds 0 hρ) h0) (mem_univ X)
  · rintro ⟨z, n, σ, B₁, w⟩ ⟨hz, -, hn, -, -, hz', hN⟩ q hq hKq
    refine not_exists_analyticOnNhd_eqOn_dipolePairKernel hd ha (n := n) (σ := σ)
      (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)) ?_ isOpen_ball
      ⟨0, mem_ball_self hρ⟩ (fun h => hout h hz rfl) (fun h => hout h hz' rfl) ⟨q, hV q hq, hKq⟩
    intro h0
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h0
    simp at hN

/-- **Uniform visibility of the pair kernel from harmonic polynomials** (continuum half of
(visible)). Let `d ≥ 2`, `a ≠ 0`, `ρ > 0`, `R` and `j` be given. There are `c₀ > 0` and `δ > 0`
such that for all `z, n, B₁, w ∈ ℝ^d` and `σ ∈ ℝ` with `ρ ≤ |z| ≤ R`, `|n| = 1`, `0 ≤ σ ≤ R`,
`ρ ≤ |z + σ n|` and `|B₁| + |σ B₁ - w| + |w| = 1`, and every harmonic polynomial `q` of degree at
most `j`, there is a ball of radius `δ` contained in `B_ρ(0)` on which `|K - q| ≥ c₀`, where `K`
is the pair kernel with parameters `(z, n, σ, B₁, w)`. -/
theorem exists_ball_le_abs_dipolePairKernel_sub_harmonicPolys (hd : 2 ≤ d) (ha : a ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) (j : ℕ) :
    ∃ c₀ > 0, ∃ δ > 0, ∀ (z n : Space d) (σ : ℝ) (B₁ w : Space d),
      ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖n‖ = 1 → 0 ≤ σ → σ ≤ R → ρ ≤ ‖z + σ • n‖ →
      ‖B₁‖ + ‖σ • B₁ - w‖ + ‖w‖ = 1 →
      ∀ q ∈ harmonicPolys d j, ∃ Y, ball Y δ ⊆ ball 0 ρ ∧
        ∀ X ∈ ball Y δ, c₀ ≤ |dipolePairKernel d a z n σ B₁ w X - q X| := by
  obtain ⟨c₀, hc₀, δ, hδ, h⟩ := exists_ball_le_abs_dipolePairKernel_sub (a := a) hd ha hρ R
    (harmonicPolys d j) fun q hq => analyticOnNhd_of_mem_harmonicPolys hq
  exact ⟨c₀, hc₀, δ, hδ, fun z n σ B₁ w h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    h (z, n, σ, B₁, w) ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

end SandpileBall
