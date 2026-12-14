import SandpilePercolationBall.Percolation.BondSupplyDrop
import SandpilePercolationBall.Percolation.Density
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Measurability of the drops of the coordinate lift

The drop `ξ_e` of the coordinate lift across a bond is not a local function of the
configuration. It is nevertheless a random variable up to a null set
(`aemeasurable_liftDrop`), as soon as almost surely coordinate lifts exist and are unique up to
constants.

The argument is descriptive set theory. The space `Config d × (ℤ^d → ℝ^d)` of pairs of a
configuration and a candidate lift is a standard Borel space. The pairs `(ω, Φ)` such that `Φ`
is a coordinate lift of `ω` at the origin, normalized by `Φ(0) = 0` and `Φ = 0` off the infinite
cluster, form a Borel set (`measurableSet_normalizedLifts`): harmonicity is a countable family
of conditions, and the sublinearity `N_s(Φ_i - x_i) = o(s)` is equivalent to the countable family
of pointwise bounds `|Φ_i(x) - x_i| ≤ (n + 1)⁻¹ max(|x|, R)` on the infinite cluster
(`isLittleO_ballSup_iff`). On the configurations where lifts exist and are unique up to
constants and the origin lies in the infinite cluster, exactly one normalized lift exists, so the
projection to the first factor is injective on this Borel set. By the Lusin–Souslin theorem
(`MeasurableSet.image_of_measurable_injOn`) the images of its Borel subsets are Borel, and the
preimages of Borel sets under the drop are Borel on a measurable set of full measure.

## Main results

* `isLittleO_ballSup_iff`: the pointwise form of `N_s(h) = o(s)`.
* `measurableSet_normalizedLifts`: the normalized coordinate lifts form a Borel set.
* `aemeasurable_originDrop`, `aemeasurable_liftDrop`: the drops are almost everywhere equal to
  random variables.
-/

open MeasureTheory Filter Asymptotics

namespace SandpileBall

variable {d : ℕ}

/-! ### The pointwise form of sublinearity -/

/-- **Pointwise form of sublinearity.** `N_s(h) = o(s)` at the center `z` if and only if for
every `n` there is `R` with `|h(x)| ≤ (n + 1)⁻¹ max(|x - z|, R)` on the infinite cluster. -/
theorem isLittleO_ballSup_iff {ω : Config d} {z : Site d} {h : Site d → ℝ} :
    ((fun s => ballSup ω z s h) =o[atTop] fun s => s) ↔
      ∀ n : ℕ, ∃ R : ℕ, ∀ x ∈ infiniteCluster ω,
        |h x| ≤ ((n : ℝ) + 1)⁻¹ * max (dist (toEuclidean x) (toEuclidean z)) R := by
  constructor
  · intro H n
    have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨S, hS⟩ := eventually_atTop.1 (isLittleO_iff.1 H hε)
    refine ⟨⌈S⌉₊, fun x hx => ?_⟩
    set D := max (dist (toEuclidean x) (toEuclidean z)) (⌈S⌉₊ : ℝ)
    have hD : 0 ≤ D := le_max_of_le_right (Nat.cast_nonneg _)
    refine le_of_forall_pos_le_add fun η hη => ?_
    set s := D + η / ((n : ℝ) + 1)⁻¹
    have hη' : 0 < η / ((n : ℝ) + 1)⁻¹ := div_pos hη hε
    have hsS : S ≤ s := by
      have := Nat.le_ceil S
      have : (⌈S⌉₊ : ℝ) ≤ D := le_max_right _ _
      linarith
    have hdx : dist (toEuclidean x) (toEuclidean z) ≤ D := le_max_left _ _
    have hxs : x ∈ clusterBall ω z s := mem_clusterBall.2 ⟨hx, by linarith⟩
    have h₂ := hS s hsS
    rw [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ s)]
      at h₂
    calc |h x| ≤ ((n : ℝ) + 1)⁻¹ * s := (abs_le_ballSup hxs).trans h₂
      _ = ((n : ℝ) + 1)⁻¹ * D + η := by
          rw [mul_add, mul_div_cancel₀ _ hε.ne']
  · intro H
    refine isLittleO_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨R, hR⟩ := H n
    filter_upwards [eventually_ge_atTop (R : ℝ)] with s hs
    have hs0 : 0 ≤ s := (Nat.cast_nonneg R).trans hs
    rw [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg hs0]
    refine ballSup_le (mul_nonneg hε.le hs0) fun x hx => ?_
    obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
    calc |h x| ≤ ((n : ℝ) + 1)⁻¹ * max (dist (toEuclidean x) (toEuclidean z)) R := hR x hxV
      _ ≤ ((n : ℝ) + 1)⁻¹ * s :=
          mul_le_mul_of_nonneg_left (max_le hxz.le hs) (by positivity)
      _ ≤ ε * s := by
          refine mul_le_mul_of_nonneg_right ?_ hs0
          rw [← one_div]
          exact hn.le

/-! ### The Borel set of normalized lifts -/

/-- The pairs `(ω, Φ)` such that `Φ` is a coordinate lift of `ω` at the origin with `Φ(0) = 0`
and `Φ = 0` off the infinite cluster. -/
def normalizedLifts : Set (Config d × (Site d → Space d)) :=
  {q | IsCoordinateLift q.1 0 q.2 ∧ q.2 0 = 0 ∧ ∀ y, y ∉ infiniteCluster q.1 → q.2 y = 0}

/-- Membership of a site in the infinite cluster is measurable in the configuration. -/
lemma measurable_mem_infiniteCluster_fst (x : Site d) :
    Measurable fun q : Config d × (Site d → Space d) => x ∈ infiniteCluster q.1 :=
  (measurableSet_setOfPred.1 (measurableSet_mem_infiniteCluster x)).comp measurable_fst

/-- Evaluation of the function at a site is measurable. -/
lemma measurable_snd_apply (x : Site d) :
    Measurable fun q : Config d × (Site d → Space d) => q.2 x :=
  (measurable_pi_apply x).comp measurable_snd

/-- The state of a bond is measurable in the configuration. -/
lemma measurable_fst_apply (b : Bond d) :
    Measurable fun q : Config d × (Site d → Space d) => q.1 b :=
  (measurable_pi_apply b).comp measurable_fst

/-- The Laplacian at a site is measurable in the configuration and the function. -/
lemma measurable_laplacian_snd (x : Site d) :
    Measurable fun q : Config d × (Site d → Space d) => laplacian q.1 q.2 x := by
  unfold laplacian
  refine Finset.measurable_sum _ fun i _ => Measurable.add ?_ ?_
  · refine Measurable.ite ?_ ((measurable_snd_apply _).sub (measurable_snd_apply _))
      measurable_const
    exact ((measurable_fst_apply _).eq_const true).setOf
  · refine Measurable.ite ?_ ((measurable_snd_apply _).sub (measurable_snd_apply _))
      measurable_const
    exact ((measurable_fst_apply _).eq_const true).setOf

/-- A coordinate lift at the origin in pointwise form. -/
theorem isCoordinateLift_zero_iff {ω : Config d} {Φ : Site d → Space d} :
    IsCoordinateLift ω 0 Φ ↔ (∀ x, x ∈ infiniteCluster ω → laplacian ω Φ x = 0) ∧
      ∀ (i : Fin d) (n : ℕ), ∃ R : ℕ, ∀ x : Site d, x ∈ infiniteCluster ω →
        |Φ x i - (toEuclidean x - toEuclidean (0 : Site d)) i| ≤
          ((n : ℝ) + 1)⁻¹ * max (dist (toEuclidean x) (toEuclidean (0 : Site d))) R :=
  ⟨fun hL => ⟨hL.laplacian_eq_zero, fun i => isLittleO_ballSup_iff.1 (hL.isLittleO i)⟩,
    fun hL => ⟨hL.1, fun i => isLittleO_ballSup_iff.2 (hL.2 i)⟩⟩

/-- **The normalized lifts form a Borel set.** -/
theorem measurableSet_normalizedLifts : MeasurableSet (normalizedLifts (d := d)) := by
  have h : normalizedLifts (d := d) = {q | ((∀ x, x ∈ infiniteCluster q.1 →
      laplacian q.1 q.2 x = 0) ∧ ∀ (i : Fin d) (n : ℕ), ∃ R : ℕ, ∀ x : Site d,
        x ∈ infiniteCluster q.1 → |q.2 x i - (toEuclidean x - toEuclidean (0 : Site d)) i| ≤
          ((n : ℝ) + 1)⁻¹ * max (dist (toEuclidean x) (toEuclidean (0 : Site d))) R) ∧
      q.2 0 = 0 ∧ ∀ y, y ∉ infiniteCluster q.1 → q.2 y = 0} := by
    ext q
    simp only [normalizedLifts, Set.mem_ofPred_eq, isCoordinateLift_zero_iff]
  rw [h]
  refine measurableSet_setOfPred.2 (Measurable.and (Measurable.and ?_ ?_) (Measurable.and ?_ ?_))
  · exact Measurable.forall fun x => (measurable_mem_infiniteCluster_fst x).imp
      ((measurable_laplacian_snd x).eq_const 0)
  · refine Measurable.forall fun i => Measurable.forall fun n => Measurable.exists fun R =>
      Measurable.forall fun x => (measurable_mem_infiniteCluster_fst x).imp ?_
    refine measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const)
    exact continuous_abs.measurable.comp
      (((PiLp.continuous_apply 2 _ i).measurable.comp (measurable_snd_apply x)).sub
        measurable_const)
  · exact (measurable_snd_apply 0).eq_const 0
  · exact Measurable.forall fun y => (measurable_mem_infiniteCluster_fst y).not.imp
      ((measurable_snd_apply y).eq_const 0)

/-! ### Measurability of the drop -/

/-- The drop at the origin is the drop of every coordinate lift, when lifts are unique up to
constants and both endpoints of `(0, i)` lie in the infinite cluster. -/
theorem originDrop_eq {ω : Config d} (hU : CoordinateLiftsUnique ω) {z : Site d}
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω z Φ) {i : Fin d}
    (h0 : (0 : Site d) ∈ infiniteCluster ω) (h1 : unitVec i ∈ infiniteCluster ω) :
    originDrop ω i = Φ 0 - Φ (unitVec i) := by
  rw [← liftDrop_zero, liftDrop_eq hU hΦ h0 (by rwa [zero_add])]
  simp only [zero_add]

open scoped Classical in
/-- The normalization of a coordinate lift: subtract its value at the origin and set it to zero
off the infinite cluster. -/
private theorem exists_mem_normalizedLifts {ω : Config d} {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω 0 Φ) (h0 : (0 : Site d) ∈ infiniteCluster ω) :
    ∃ Ψ : Site d → Space d, (ω, Ψ) ∈ normalizedLifts ∧ ∀ x ∈ infiniteCluster ω,
      Ψ x = Φ x + -Φ 0 := by
  refine ⟨fun y => if y ∈ infiniteCluster ω then Φ y + -Φ 0 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hΦ.add_const (-Φ 0)).congr fun x hx => by simp only [hx, ↓reduceIte]
  · simp only [h0, ↓reduceIte, add_neg_cancel]
  · intro y hy
    simp only [hy, ↓reduceIte]
  · intro x hx
    simp only [hx, ↓reduceIte]

/-- **The drop at the origin is a random variable up to a null set.** If almost surely a
coordinate lift exists and coordinate lifts are unique up to constants, then
`ω ↦ originDrop ω i` is almost everywhere equal to a measurable function. -/
theorem aemeasurable_originDrop (p : unitInterval)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) (i : Fin d) :
    AEMeasurable (fun ω => originDrop ω i) (percolation d p) := by
  set μ := percolation d p
  set H : Set (Config d) :=
    {ω | CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ}
  set G : Set (Config d) := (toMeasurable μ Hᶜ)ᶜ
  have hGH : G ⊆ H := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable μ Hᶜ h)
  have hGm : MeasurableSet G := (measurableSet_toMeasurable μ Hᶜ).compl
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by
    rw [ae_iff]
    change μ Gᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 hae
  set U : Set (Config d) := G ∩ ({ω | (0 : Site d) ∈ infiniteCluster ω} ∩
    {ω | unitVec i ∈ infiniteCluster ω})
  have hUm : MeasurableSet U := hGm.inter ((measurableSet_mem_infiniteCluster 0).inter
    (measurableSet_mem_infiniteCluster _))
  set S : Set (Config d × (Site d → Space d)) := normalizedLifts ∩ Prod.fst ⁻¹' U
  have hSm : MeasurableSet S := measurableSet_normalizedLifts.inter (measurable_fst hUm)
  have hinj : Set.InjOn Prod.fst S := by
    rintro ⟨ω, Φ⟩ ⟨⟨hΦ, hΦ0, hΦV⟩, hωU⟩ ⟨ω', Ψ⟩ ⟨⟨hΨ, hΨ0, hΨV⟩, -⟩ hωω'
    dsimp only at hωω' hΦ hΦ0 hΦV hΨ hΨ0 hΨV hωU
    subst hωω'
    obtain ⟨c, hc⟩ := (hGH hωU.1).1 0 0 Φ Ψ hΦ hΨ
    have hc0 : c = 0 := by
      have := hc 0 hωU.2.1
      rw [hΦ0, hΨ0, zero_add] at this
      exact this.symm
    refine Prod.ext rfl (funext fun y => ?_)
    change Φ y = Ψ y
    by_cases hy : y ∈ infiniteCluster ω
    · rw [hc y hy, hc0, add_zero]
    · rw [hΦV y hy, hΨV y hy]
  -- the preimage of a measurable set under the drop, on `U`
  have himage : ∀ W : Set (Space d), MeasurableSet W →
      MeasurableSet (U ∩ {ω | originDrop ω i ∈ W}) := by
    intro W hW
    have hW' : MeasurableSet (S ∩ {q | q.2 0 - q.2 (unitVec i) ∈ W}) :=
      hSm.inter (((measurable_snd_apply 0).sub (measurable_snd_apply _)) hW)
    have heq : Prod.fst '' (S ∩ {q | q.2 0 - q.2 (unitVec i) ∈ W}) =
        U ∩ {ω | originDrop ω i ∈ W} := by
      ext ω
      constructor
      · rintro ⟨⟨ω', Φ⟩, ⟨⟨⟨hΦ, -, -⟩, hωU⟩, hW⟩, rfl⟩
        refine ⟨hωU, ?_⟩
        simp only [Set.mem_ofPred_eq]
        rwa [originDrop_eq (hGH hωU.1).1 hΦ hωU.2.1 hωU.2.2]
      · rintro ⟨hωU, hωW⟩
        obtain ⟨Φ₀, hΦ₀⟩ := (hGH hωU.1).2
        obtain ⟨Ψ, hΨ, -⟩ := exists_mem_normalizedLifts hΦ₀ hωU.2.1
        refine ⟨(ω, Ψ), ⟨⟨hΨ, hωU⟩, ?_⟩, rfl⟩
        simp only [Set.mem_ofPred_eq] at hωW ⊢
        rwa [← originDrop_eq (hGH hωU.1).1 hΨ.1 hωU.2.1 hωU.2.2]
    rw [← heq]
    exact hW'.image_of_measurable_injOn measurable_fst (hinj.mono Set.inter_subset_left)
  refine ⟨U.indicator fun ω => originDrop ω i, fun W hW => ?_, ?_⟩
  · rw [Set.indicator_preimage, Set.ite, Set.inter_comm]
    have h0 : Measurable (0 : Config d → Space d) := measurable_const
    exact (himage W hW).union ((h0 hW).diff hUm)
  · filter_upwards [hGae] with ω hω
    by_cases hωU : ω ∈ U
    · rw [Set.indicator_of_mem hωU]
    · rw [Set.indicator_of_notMem hωU]
      exact originDrop_eq_zero fun h => hωU ⟨hω, h⟩

/-- **The drop across a bond is a random variable up to a null set.** -/
theorem aemeasurable_liftDrop (p : unitInterval)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) (e : Bond d) :
    AEMeasurable (fun ω => liftDrop ω e) (percolation d p) :=
  (aemeasurable_originDrop p hae e.2).comp_quasiMeasurePreserving
    (measurePreserving_shiftConfig p e.1).quasiMeasurePreserving

end SandpileBall
