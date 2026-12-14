import SandpilePercolationBall.LocalDensity.CompactFamilyDesignated
import SandpilePercolationBall.LocalDensity.Medians
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The contradiction hypothesis and a compact family of limit profiles

Let `θ κ > 0`, `d ≥ 1`, `d_* ∈ ℝ`, and let `Q` be a finite Borel measure on `C(B̄₁)`. Let
`𝒢 ⊆ C(B̄₁) × L¹(B₁)` be the closed set of profile pairs `(W, f)`: `W = 0` on the unit sphere,
`0 ≤ f ≤ (2d - 1) θ` almost everywhere and `θ κ ΔW = -f` weakly in `B₁` (`profilePairs`).

**Contradiction hypothesis.** It is not true that for `Q`-almost every `W`, every forcing `f`
with `(W, f) ∈ 𝒢` equals `2 d θ κ d_*` almost everywhere in `B₁`.

**Theorem** (`exists_designatedFamily`). Under the contradiction hypothesis there are a closed cube
`J ⊆ B₁` with rational corner and rational side, a sign `σ ∈ {1, -1}`, rationals `ν, α > 0`, and
a compact set `𝒦 ⊆ 𝒢` (`DesignatedFamily`) such that `Q(𝒞) > 0` for the projection `𝒞` of `𝒦` on
`C(B̄₁)`, and every `(W, f) ∈ 𝒦` satisfies `σ (f / (2 d θ κ) - d_*) > 6 ν` on a subset of `J` of
measure at least `α`. In terms of `W`, `σ (-ΔW / (2d) - d_*) > 6 ν` there.

**Interface with the cell lemma** (`DesignatedFamily.exists_cellApprox`). The family `𝒦` satisfies
the hypotheses of `cell_lemma` with `a = θ κ` and `M = (2d - 1) θ`.

**Portmanteau bound** (`le_liminf_annealedMeasure_near`). If the laws of the interpolations
`Ṽ_{l_j}` converge weakly to `Q`, then for every set `𝒞` and every `δ > 0`,
`liminf_j P_ann(‖Ṽ_{l_j} - W‖_∞ < δ for some W ∈ 𝒞) ≥ Q(𝒞)`, since the `δ`-neighbourhood of `𝒞`
is open. It is used with `δ = ζ h²`, `h = 1/(K k)`.

## Proof of the theorem

The space `C(B̄₁) × L¹(B₁)` is Polish, hence so is its closed subset `𝒢`. The projection
`e : 𝒢 → C(B̄₁)`, `(W, f) ↦ W`, is continuous, and injective since the profile determines the
forcing (`eq_of_mem_profilePairs`). By the Lusin–Souslin theorem it is a measurable embedding, so
`Q' = e^* Q` is a finite Borel measure on `𝒢` with `Q'(A) = Q(e(A))`. For a rational cube `J`, a
sign `σ` and rationals `ν, α > 0`, the set `D` of pairs with
`|{X ∈ J : σ (f/(2dθκ) - d_*) > 6ν}| > α` is open in `𝒢` (lower semicontinuity,
`isOpen_setOf_lt_measure`). If `f ≠ 2dθκ d_*` on a set of positive measure, the pair lies in one
of these countably many sets (`exists_designated_of_not_ae_eq`). Hence the contradiction
hypothesis gives some `D` with `Q'(D) > 0`, and inner regularity of finite measures on Polish
spaces gives a compact `𝒦 ⊆ D` with `Q'(𝒦) > 0`.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- `1 ≠ ∞`, as a typeclass fact for the second countability of `L¹`. -/
private theorem fact_one_ne_top : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

attribute [local instance] fact_one_ne_top

/-- The space `C(B̄₁) × L¹(B₁)` is Polish. -/
private theorem polishSpace_pairs :
    PolishSpace (C(closedBall (0 : Space d) 1, ℝ) ×
      Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1))) where

/-! ### The compact family -/

variable (d) in
/-- **A compact designated family.** A closed cube `J ⊆ B₁` with rational corner `b` and rational
side `L > 0`, a sign `σ ∈ {1, -1}`, rationals `ν, α > 0`, and a compact set `𝒦` of profile pairs
`(W, f)` such that `σ (f / (2 d θ κ) - d_*) > 6 ν` on a subset of `J` of measure at least `α`. -/
structure DesignatedFamily (θ κ dstar : ℝ) where
  /-- The corner of the cube `J`. -/
  b : Fin d → ℚ
  /-- The side of the cube `J`. -/
  L : ℚ
  /-- The sign. -/
  σ : ℝ
  /-- The margin. -/
  ν : ℚ
  /-- The lower bound for the measure of the designated set. -/
  α : ℚ
  /-- The compact family of pairs `(W, f)`. -/
  pairs : Set (C(closedBall (0 : Space d) 1, ℝ) × Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)))
  pos_L : 0 < L
  cube_subset_ball : cube (fun i => (b i : ℝ)) L ⊆ ball (0 : Space d) 1
  sign : σ = 1 ∨ σ = -1
  pos_ν : 0 < ν
  pos_α : 0 < α
  isCompact_pairs : IsCompact pairs
  pairs_subset : pairs ⊆ profilePairs d θ κ
  le_volume_designated : ∀ p ∈ pairs, (α : ℝ) ≤ volume.real
    {X | X ∈ cube (fun i => (b i : ℝ)) L ∧ 6 * (ν : ℝ) < σ * (p.2 X / (2 * d * (θ * κ)) - dstar)}

/-- **The compact family.** Let `d ≥ 1`, `θ κ > 0`, and let `Q` be a finite measure on `C(B̄₁)`
such that it is not true that, for `Q`-almost every `W`, every forcing `f` of `W` equals
`2 d θ κ d_*` almost everywhere in `B₁`. Then there is a compact designated family `𝒦` whose
projection `𝒞` on `C(B̄₁)` has `Q(𝒞) > 0`. -/
theorem exists_designatedFamily (hd : 0 < d) {θ κ : ℝ} (hθκ : 0 < θ * κ)
    (Q : Measure C(closedBall (0 : Space d) 1, ℝ)) [IsFiniteMeasure Q] (dstar : ℝ)
    (hQ : ¬ ∀ᵐ W ∂Q, ∀ f : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)),
      (W, f) ∈ profilePairs d θ κ →
        (f : Space d → ℝ) =ᵐ[volume.restrict (ball (0 : Space d) 1)]
          fun _ => 2 * d * (θ * κ) * dstar) :
    ∃ F : DesignatedFamily d θ κ dstar, 0 < Q (Prod.fst '' F.pairs) := by
  classical
  set G := profilePairs d θ κ with hG_def
  have := polishSpace_pairs (d := d)
  have : PolishSpace G := (isClosed_profilePairs d θ κ).polishSpace
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  set e : G → C(closedBall (0 : Space d) 1, ℝ) := fun p => p.1.1 with he_def
  have hinj : Function.Injective e := by
    rintro ⟨⟨W, f⟩, hp⟩ ⟨⟨W', f'⟩, hp'⟩ (h : W = W')
    subst h
    obtain rfl := eq_of_mem_profilePairs hp hp'
    rfl
  have he : MeasurableEmbedding e :=
    Continuous.measurableEmbedding (continuous_fst.comp continuous_subtype_val) hinj
  set Q' := Measure.comap e Q with hQ'_def
  have : IsFiniteMeasure Q' := ⟨by rw [he.comap_apply]; exact measure_lt_top _ _⟩
  -- the countably many designated sets
  set sgn : Bool → ℝ := fun s => if s then 1 else -1 with hsgn
  set S : (Fin d → ℚ) × ℚ × Bool × ℚ × ℚ → Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)) →
      Set (Space d) := fun i f =>
    {X | X ∈ cube (fun l => (i.1 l : ℝ)) i.2.1 ∧
      6 * (i.2.2.2.1 : ℝ) < sgn i.2.2.1 * (f X / (2 * d * (θ * κ)) - dstar)} with hS
  set D : (Fin d → ℚ) × ℚ × Bool × ℚ × ℚ → Set G := fun i =>
    {p | 0 < i.2.1 ∧ cube (fun l => (i.1 l : ℝ)) i.2.1 ⊆ ball (0 : Space d) 1 ∧
      0 < i.2.2.2.1 ∧ 0 < i.2.2.2.2 ∧ ENNReal.ofReal (i.2.2.2.2 : ℝ) < volume (S i p.1.2)}
    with hD_def
  have hD : ∀ i, IsOpen (D i) := by
    intro i
    by_cases hc : 0 < i.2.1 ∧ cube (fun l => (i.1 l : ℝ)) i.2.1 ⊆ ball (0 : Space d) 1 ∧
        0 < i.2.2.2.1 ∧ 0 < i.2.2.2.2
    · have hO := isOpen_setOf_lt_measure (μ := volume.restrict (ball (0 : Space d) 1))
        (c := 6 * (i.2.2.2.1 : ℝ)) (measurableSet_cube (fun l => (i.1 l : ℝ)) i.2.1)
        (Ψ := fun y => sgn i.2.2.1 * (y / (2 * d * (θ * κ)) - dstar)) (by fun_prop)
        (ENNReal.ofReal (i.2.2.2.2 : ℝ))
      have hDe : D i = (fun p : G => p.1.2) ⁻¹' {f | ENNReal.ofReal (i.2.2.2.2 : ℝ) <
          volume.restrict (ball (0 : Space d) 1) (S i f)} := by
        ext p
        simp only [hD_def, mem_preimage, Set.mem_ofPred_eq, hc, true_and]
        rw [Measure.restrict_eq_self _ fun X hX => hc.2.1 hX.1]
      rw [hDe]
      exact hO.preimage (continuous_snd.comp continuous_subtype_val)
    · have hDe : D i = ∅ :=
        eq_empty_of_forall_notMem fun p hp => hc ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      rw [hDe]
      exact isOpen_empty
  -- every bad profile is the projection of a pair in some designated set
  have hcover : {W | ¬ ∀ f : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)),
      (W, f) ∈ G → (f : Space d → ℝ) =ᵐ[volume.restrict (ball (0 : Space d) 1)]
        fun _ => 2 * d * (θ * κ) * dstar} ⊆ ⋃ i, e '' D i := by
    intro W hW
    simp only [Set.mem_ofPred_eq, not_forall] at hW
    obtain ⟨f, hf, hne⟩ := hW
    obtain ⟨b, L, σ, ν, hL, hJ, hσ, hν, hvol⟩ := exists_designated_of_not_ae_eq hd hθκ hne
    obtain ⟨s, rfl⟩ : ∃ s : Bool, sgn s = σ := by
      rcases hσ with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨α, -, hα, hαv⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hvol
    have hα' : (0 : ℝ) < α := ENNReal.ofReal_pos.1 hα
    exact mem_iUnion.2 ⟨(b, L, s, ν, α), ⟨⟨W, f⟩, hf⟩,
      ⟨hL, hJ, hν, by exact_mod_cast hα', hαv⟩, rfl⟩
  -- a designated set of positive measure, and a compact subset of positive measure
  have hbad : Q {W | ¬ ∀ f : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)),
      (W, f) ∈ G → (f : Space d → ℝ) =ᵐ[volume.restrict (ball (0 : Space d) 1)]
        fun _ => 2 * d * (θ * κ) * dstar} ≠ 0 := fun h0 => hQ (ae_iff.2 h0)
  obtain ⟨i, hi⟩ : ∃ i, Q (e '' D i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hbad (measure_mono_null hcover (measure_iUnion_null_iff.2 hall))
  have hQ'i : 0 < Q' (D i) := by
    rw [hQ'_def, he.comap_apply]
    exact pos_iff_ne_zero.2 hi
  obtain ⟨K', hK'D, hK', hK'pos⟩ := (hD i).measurableSet.exists_lt_isCompact hQ'i
  obtain ⟨p₀, hp₀⟩ := nonempty_of_measure_ne_zero hK'pos.ne'
  obtain ⟨hL, hJ, hν, hα, -⟩ := hK'D hp₀
  refine ⟨⟨i.1, i.2.1, sgn i.2.2.1, i.2.2.2.1, i.2.2.2.2, Subtype.val '' K', hL, hJ, ?_, hν, hα,
    hK'.image continuous_subtype_val, ?_, ?_⟩, ?_⟩
  · by_cases hs : i.2.2.1 <;> simp [hsgn, hs]
  · rintro _ ⟨p, -, rfl⟩
    exact p.2
  · rintro _ ⟨p, hp, rfl⟩
    have hlt := (hK'D hp).2.2.2.2
    have hfin : volume (S i p.1.2) ≠ ∞ :=
      ((measure_mono fun X hX => hX.1).trans_lt (isCompact_cube _ _).measure_lt_top).ne
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlt.le
  · rw [image_image]
    change 0 < Q (e '' K')
    rw [← he.comap_apply]
    exact hK'pos

/-- **Interface with the cell lemma.** A compact designated family satisfies the hypotheses of
`cell_lemma` with `a = θ κ` and `M = (2 d - 1) θ`: for `K ≥ 1` and `ε > 0` there are a finite set
`𝒩` of smooth functions and `k₀` such that for `k ≥ k₀`, `log |𝒩| ≤ ε k`, and every pair
`(W, f)` of the family has `F ∈ 𝒩` and slopes `s` with the cell approximation properties. -/
theorem DesignatedFamily.exists_cellApprox {θ κ dstar : ℝ} (F : DesignatedFamily d θ κ dstar)
    (hd : 2 ≤ d) (hθ : 0 < θ) (hκ : 0 < κ) {K : ℝ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒩 : Finset (Space d → ℝ), (∀ G ∈ 𝒩, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) ∧
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Real.log 𝒩.card ≤ ε * k ∧
        ∀ p ∈ F.pairs, ∃ G ∈ 𝒩, ∃ s : (Fin d → Fin (cellCount F.L k)) → Fin d → ℝ,
          IsCellApprox (fun i => (F.b i : ℝ)) F.L K k dstar F.ν F.α F.σ ε (extendBall p.1) G s := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : 0 < (2 * d - 1) * θ := mul_pos (by linarith) hθ
  refine SandpileBall.cell_lemma hd (mul_pos hθ hκ) hM (fun i => (F.b i : ℝ))
    (by exact_mod_cast F.pos_L.le) F.cube_subset_ball hK (by exact_mod_cast F.pos_ν)
    (by exact_mod_cast F.pos_α) ?_ F.isCompact_pairs (fun p hp => (F.pairs_subset hp).2.2)
    (fun p hp => ?_) F.le_volume_designated hε
  · rcases F.sign with h | h <;> simp [h]
  · filter_upwards [(F.pairs_subset hp).2.1] with X hX
    exact abs_le.2 ⟨by linarith [hX.1], hX.2⟩

/-! ### The portmanteau bound -/

/-- **Portmanteau bound.** If the laws of the interpolations `Ṽ_{l_j}` converge weakly to `Q`,
then for every set `𝒞` of continuous functions on `B̄₁` and every `δ > 0`, the annealed
probability that `Ṽ_{l_j}` is within uniform distance `δ` of some member of `𝒞` has lower limit
at least `Q(𝒞)`. -/
theorem le_liminf_annealedMeasure_near {p : unitInterval} {l : ℕ → ℕ}
    {Q : ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ)}
    (hQ : Tendsto (fun j => interpLaw p (l j)) atTop (𝓝 Q))
    (𝒞 : Set C(closedBall (0 : Space d) 1, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (Q : Measure C(closedBall (0 : Space d) 1, ℝ)) 𝒞 ≤
      liminf (fun j => annealedMeasure p (l j) {q | ∃ W ∈ 𝒞,
        dist (scaledInterp q.1 (l j) (ballPhasePotential q.1 (l j) q.2)) W < δ}) atTop := by
  have hU : IsOpen (thickening δ 𝒞) := isOpen_thickening
  have e : (fun j => (interpLaw (d := d) p (l j) : Measure C(closedBall (0 : Space d) 1, ℝ))
      (thickening δ 𝒞)) = fun j => annealedMeasure p (l j) {q | ∃ W ∈ 𝒞,
        dist (scaledInterp q.1 (l j) (ballPhasePotential q.1 (l j) q.2)) W < δ} := by
    funext j
    rw [interpLaw_apply hU.measurableSet]
    congr 1
    ext q
    exact mem_thickening_iff
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hU
  rw [e] at h
  exact (measure_mono (self_subset_thickening hδ 𝒞)).trans h

end SandpileBall
