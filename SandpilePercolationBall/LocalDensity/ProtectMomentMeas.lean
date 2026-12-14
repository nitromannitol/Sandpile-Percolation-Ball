import SandpilePercolationBall.LocalDensity.ProtectMoment
import SandpilePercolationBall.LocalDensity.ProtectMeasurable
import SandpilePercolationBall.Percolation.BondSupplyMeasurable

/-!
# Measurability of the moments of neutral poles

The moment `β(f) = ∑_x f(x) Φ(x)_i` of an integer pole `f` against the chosen coordinate lift `Φ`
is not a local function of the configuration. On the event that `f` is neutral on the infinite
cluster `V`, it is nevertheless a random variable up to a null set, as soon as almost surely
coordinate lifts exist and are unique up to constants.

The argument is the one for the drops of the coordinate lift. If `f` vanishes identically, or
has infinite support (then it is never neutral), there is nothing to prove. Otherwise fix a finite
set `F` off which `f` vanishes and a site `x₀` with `f(x₀) ≠ 0`; on the neutral event, `x₀ ∈ V`.
The pairs `(ω, Φ)` such that `Φ` is a coordinate lift of `ω` at the origin, normalized by
`Φ(x₀) = 0` and `Φ = 0` off `V`, form a Borel set (`measurableSet_normalizedLiftsAt`). On the
configurations where lifts exist and are unique up to constants and `f` is neutral, exactly one
normalized lift exists, so the projection to the first factor is injective there. For a neutral
pole the moment is `∑_{x ∈ F} f(x) Φ(x)_i` for every coordinate lift `Φ` (`liftMoment_eq`), a
Borel function of `Φ`. By the Lusin–Souslin theorem the preimages of Borel sets under the moment
are Borel on a measurable set of full measure.

## Main statements

* `SandpileBall.measurableSet_normalizedLiftsAt`: the lifts normalized at `x₀` form a Borel set.
* `SandpileBall.aemeasurable_indicator_liftMoment`: the moment on the neutral event, extended by
  `0`, is almost everywhere equal to a random variable.
* `SandpileBall.nullMeasurableSet_liftMoment`, `SandpileBall.nullMeasurableSet_le_abs_liftMoment`:
  the events `{f neutral on V, |β(f)| < t}` and `{f neutral on V, t ≤ |β(f)|}` are null
  measurable.
-/

open MeasureTheory Filter

namespace SandpileBall

variable {d : ℕ}

/-- The pairs `(ω, Φ)` such that `Φ` is a coordinate lift of `ω` at the origin with `Φ(x₀) = 0`
and `Φ = 0` off the infinite cluster. -/
def normalizedLiftsAt (x₀ : Site d) : Set (Config d × (Site d → Space d)) :=
  {q | IsCoordinateLift q.1 0 q.2 ∧ q.2 x₀ = 0 ∧ ∀ y, y ∉ infiniteCluster q.1 → q.2 y = 0}

/-- **The lifts normalized at `x₀` form a Borel set.** -/
theorem measurableSet_normalizedLiftsAt (x₀ : Site d) :
    MeasurableSet (normalizedLiftsAt x₀) := by
  have h : normalizedLiftsAt x₀ = {q : Config d × (Site d → Space d) | ((∀ x,
      x ∈ infiniteCluster q.1 → laplacian q.1 q.2 x = 0) ∧ ∀ (i : Fin d) (n : ℕ), ∃ R : ℕ,
        ∀ x : Site d, x ∈ infiniteCluster q.1 →
          |q.2 x i - (toEuclidean x - toEuclidean (0 : Site d)) i| ≤
            ((n : ℝ) + 1)⁻¹ * max (dist (toEuclidean x) (toEuclidean (0 : Site d))) R) ∧
      q.2 x₀ = 0 ∧ ∀ y, y ∉ infiniteCluster q.1 → q.2 y = 0} := by
    ext q
    simp only [normalizedLiftsAt, Set.mem_ofPred_eq, isCoordinateLift_zero_iff]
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
  · exact (measurable_snd_apply x₀).eq_const 0
  · exact Measurable.forall fun y => (measurable_mem_infiniteCluster_fst y).not.imp
      ((measurable_snd_apply y).eq_const 0)

open scoped Classical in
/-- A coordinate lift at the origin, normalized at a site `x₀` of the infinite cluster. -/
theorem exists_mem_normalizedLiftsAt {ω : Config d} {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω 0 Φ) {x₀ : Site d} (hx₀ : x₀ ∈ infiniteCluster ω) :
    ∃ Ψ : Site d → Space d, (ω, Ψ) ∈ normalizedLiftsAt x₀ := by
  refine ⟨fun y => if y ∈ infiniteCluster ω then Φ y + -Φ x₀ else 0, ?_, ?_, ?_⟩
  · exact (hΦ.add_const (-Φ x₀)).congr fun x hx => by simp only [hx, ↓reduceIte]
  · simp only [hx₀, ↓reduceIte, add_neg_cancel]
  · intro y hy
    simp only [hy, ↓reduceIte]

/-- The moment of a neutral pole is almost everywhere equal to a random variable, in the
nondegenerate case: `f` vanishes off a finite set `F` and `f(x₀) ≠ 0`. -/
theorem aemeasurable_indicator_liftMoment_of_ne_zero (p : unitInterval)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (i : Fin d) {f : Site d → ℤ} {x₀ : Site d} (hx₀ : f x₀ ≠ 0) {F : Finset (Site d)}
    (hF : ∀ x, x ∉ F → f x = 0) :
    AEMeasurable ({ω | IsNeutralPoleOn ω f}.indicator fun ω => liftMoment i ω f)
      (percolation d p) := by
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
  set N : Set (Config d) := {ω | IsNeutralPoleOn ω f}
  set U : Set (Config d) := G ∩ N
  have hUm : MeasurableSet U := hGm.inter (measurableSet_isNeutralPoleOn f)
  have hUx₀ : ∀ ω ∈ U, x₀ ∈ infiniteCluster ω := fun ω hω => by
    by_contra h
    exact hx₀ (IsNeutralPoleOn.eq_zero_of_notMem hω.2 h)
  set S : Set (Config d × (Site d → Space d)) := normalizedLiftsAt x₀ ∩ Prod.fst ⁻¹' U
  have hSm : MeasurableSet S := (measurableSet_normalizedLiftsAt x₀).inter (measurable_fst hUm)
  have hinj : Set.InjOn Prod.fst S := by
    rintro ⟨ω, Φ⟩ ⟨⟨hΦ, hΦ0, hΦV⟩, hωU⟩ ⟨ω', Ψ⟩ ⟨⟨hΨ, hΨ0, hΨV⟩, -⟩ hωω'
    dsimp only at hωω' hΦ hΦ0 hΦV hΨ hΨ0 hΨV hωU
    subst hωω'
    obtain ⟨c, hc⟩ := (hGH hωU.1).1 0 0 Φ Ψ hΦ hΨ
    have hc0 : c = 0 := by
      have := hc x₀ (hUx₀ ω hωU)
      rw [hΦ0, hΨ0, zero_add] at this
      exact this.symm
    refine Prod.ext rfl (funext fun y => ?_)
    change Φ y = Ψ y
    by_cases hy : y ∈ infiniteCluster ω
    · rw [hc y hy, hc0, add_zero]
    · rw [hΦV y hy, hΨV y hy]
  set m : Config d × (Site d → Space d) → ℝ := fun q => ∑ x ∈ F, (f x : ℝ) * q.2 x i
  have hm : Measurable m := Finset.measurable_sum _ fun x _ => measurable_const.mul
    ((PiLp.continuous_apply 2 _ i).measurable.comp (measurable_snd_apply x))
  -- the preimage of a measurable set under the moment, on `U`
  have himage : ∀ W : Set ℝ, MeasurableSet W →
      MeasurableSet (U ∩ {ω | liftMoment i ω f ∈ W}) := by
    intro W hW
    have heq : Prod.fst '' (S ∩ m ⁻¹' W) = U ∩ {ω | liftMoment i ω f ∈ W} := by
      ext ω
      constructor
      · rintro ⟨⟨ω', Φ⟩, ⟨⟨⟨hΦ, -, -⟩, hωU⟩, hW⟩, rfl⟩
        refine ⟨hωU, ?_⟩
        simp only [Set.mem_ofPred_eq]
        rwa [liftMoment_eq (hGH hωU.1).1 hΦ hωU.2 hF]
      · rintro ⟨hωU, hωW⟩
        obtain ⟨Φ₀, hΦ₀⟩ := (hGH hωU.1).2
        obtain ⟨Ψ, hΨ⟩ := exists_mem_normalizedLiftsAt hΦ₀ (hUx₀ ω hωU)
        refine ⟨(ω, Ψ), ⟨⟨hΨ, hωU⟩, ?_⟩, rfl⟩
        simp only [Set.mem_ofPred_eq] at hωW
        rw [liftMoment_eq (hGH hωU.1).1 hΨ.1 hωU.2 hF] at hωW
        exact hωW
    rw [← heq]
    exact (hSm.inter (hm hW)).image_of_measurable_injOn measurable_fst
      (hinj.mono Set.inter_subset_left)
  refine ⟨U.indicator fun ω => liftMoment i ω f, fun W hW => ?_, ?_⟩
  · rw [Set.indicator_preimage, Set.ite, Set.inter_comm]
    have h0 : Measurable (0 : Config d → ℝ) := measurable_const
    exact (himage W hW).union ((h0 hW).diff hUm)
  · filter_upwards [hGae] with ω hω
    by_cases hωN : ω ∈ N
    · have hωU : ω ∈ U := ⟨hω, hωN⟩
      rw [Set.indicator_of_mem hωN, Set.indicator_of_mem hωU]
    · rw [Set.indicator_of_notMem hωN, Set.indicator_of_notMem fun h => hωN h.2]

/-- **The moment of a neutral pole is a random variable up to a null set.** If almost surely
coordinate lifts exist and are unique up to constants, the moment `β(f)` on the event that `f` is
neutral on the infinite cluster, extended by `0` off this event, is almost everywhere equal to a
measurable function of the configuration. -/
theorem aemeasurable_indicator_liftMoment (p : unitInterval)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (i : Fin d) (f : Site d → ℤ) :
    AEMeasurable ({ω | IsNeutralPoleOn ω f}.indicator fun ω => liftMoment i ω f)
      (percolation d p) := by
  by_cases h : ∃ x₀, f x₀ ≠ 0 ∧ ∃ F : Finset (Site d), ∀ x, x ∉ F → f x = 0
  · obtain ⟨x₀, hx₀, F, hF⟩ := h
    exact aemeasurable_indicator_liftMoment_of_ne_zero p hae i hx₀ hF
  · refine (aemeasurable_const (b := (0 : ℝ))).congr (Eventually.of_forall fun ω => ?_)
    by_cases hω : IsNeutralPoleOn ω f
    · obtain ⟨S, -, hS, -⟩ := id hω
      have hf0 : f = 0 := funext fun x => by
        by_contra hx
        exact h ⟨x, hx, S, hS⟩
      rw [Set.indicator_of_mem (show ω ∈ {ω | IsNeutralPoleOn ω f} from hω), hf0]
      simp only [liftMoment, Pi.zero_apply, Int.cast_zero, zero_mul, finsum_zero]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | IsNeutralPoleOn ω f} from hω)]

/-- The events `{f is neutral on V, β(f) ∈ B}` for a Borel set `B` are null measurable, when
almost surely coordinate lifts exist and are unique up to constants. -/
theorem nullMeasurableSet_liftMoment_mem (p : unitInterval)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (i : Fin d) (f : Site d → ℤ) {B : Set ℝ} (hB : MeasurableSet B) :
    NullMeasurableSet {ω | IsNeutralPoleOn ω f ∧ liftMoment i ω f ∈ B} (percolation d p) := by
  have heq : {ω | IsNeutralPoleOn ω f ∧ liftMoment i ω f ∈ B} = {ω | IsNeutralPoleOn ω f} ∩
      ({ω | IsNeutralPoleOn ω f}.indicator fun ω => liftMoment i ω f) ⁻¹' B := by
    ext ω
    by_cases hω : IsNeutralPoleOn ω f
    · simp only [Set.mem_ofPred_eq, hω, true_and, Set.mem_inter_iff, Set.mem_preimage,
        Set.indicator_of_mem]
    · simp only [Set.mem_ofPred_eq, hω, false_and, Set.mem_inter_iff, Set.mem_preimage,
        not_false_eq_true, Set.indicator_of_notMem]
  rw [heq]
  exact (measurableSet_isNeutralPoleOn f).nullMeasurableSet.inter
    ((aemeasurable_indicator_liftMoment p hae i f).nullMeasurableSet_preimage hB)

/-- The events `{f is neutral on V, |β(f)| < t}` for the moment against the chosen coordinate lift
are null measurable, when almost surely coordinate lifts exist and are unique up to constants. -/
theorem nullMeasurableSet_liftMoment (p : unitInterval)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (i : Fin d) (f : Site d → ℤ) (t : ℝ) :
    NullMeasurableSet {ω | IsNeutralPoleOn ω f ∧ |liftMoment i ω f| < t} (percolation d p) :=
  nullMeasurableSet_liftMoment_mem p hae i f (measurableSet_lt continuous_abs.measurable
    measurable_const)

/-- The events `{f is neutral on V, t ≤ |β(f)|}` are null measurable, when almost surely
coordinate lifts exist and are unique up to constants. -/
theorem nullMeasurableSet_le_abs_liftMoment (p : unitInterval)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (i : Fin d) (f : Site d → ℤ) (t : ℝ) :
    NullMeasurableSet {ω | IsNeutralPoleOn ω f ∧ t ≤ |liftMoment i ω f|} (percolation d p) :=
  nullMeasurableSet_liftMoment_mem p hae i f (measurableSet_le measurable_const
    continuous_abs.measurable)

end SandpileBall
