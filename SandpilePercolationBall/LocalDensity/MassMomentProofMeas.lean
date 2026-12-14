import SandpilePercolationBall.LocalDensity.ProtectMomentMeas
import SandpilePercolationBall.Percolation.FiniteEnergy
import SandpilePercolationBall.Percolation.RevealOverwrite

/-!
# Events of the moment, and lifts of the completions

Two almost sure facts used in the proof of (massmoment).

* *The moment is measurable on a full event.* Let `f` be an integer pole vanishing off a finite
  set `F`, with `f(x₀) ≠ 0`, and suppose that almost surely coordinate lifts exist and are unique
  up to constants. Then there is an event `G` of full probability such that for every Borel set
  `B` the set `{ω ∈ G : f is neutral on V, β(f) ∈ B}` is measurable, where `β(f)` is the moment of
  `f` against the chosen coordinate lift. This is the Lusin–Souslin argument of
  `aemeasurable_indicator_liftMoment_of_ne_zero`: on `G ∩ {f neutral on V}`, the pairs `(ω, Φ)` of
  configurations and coordinate lifts normalized at `x₀` form a Borel set on which the projection
  to `ω` is injective.
* *Finite modifications.* By finite energy, if an event has full probability, then almost surely
  every configuration obtained by overwriting finitely many bonds belongs to it.

## Main statements

* `exists_measurableSet_liftMoment`: the events of the moment on a full event.
* `ae_forall_overwrite_mem`: full events are stable under overwriting finitely many bonds.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- **The events of the moment on a full event.** If almost surely coordinate lifts exist and are
unique up to constants, and `f` is an integer pole vanishing off a finite set `F` with
`f(x₀) ≠ 0`, then there is an event `G` of full probability such that for every Borel set `B`,
`{ω ∈ G : f is neutral on V, β(f) ∈ B}` is measurable. -/
theorem exists_measurableSet_liftMoment (p : unitInterval)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (i : Fin d) {f : Site d → ℤ} {x₀ : Site d} (hx₀ : f x₀ ≠ 0) {F : Finset (Site d)}
    (hF : ∀ x, x ∉ F → f x = 0) :
    ∃ G : Set (Config d), (∀ᵐ ω ∂percolation d p, ω ∈ G) ∧ ∀ B : Set ℝ, MeasurableSet B →
      MeasurableSet {ω | ω ∈ G ∧ IsNeutralPoleOn ω f ∧ liftMoment i ω f ∈ B} := by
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
  set U : Set (Config d) := G ∩ {ω | IsNeutralPoleOn ω f}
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
  refine ⟨G, hGae, fun B hB => ?_⟩
  have heq : Prod.fst '' (S ∩ m ⁻¹' B) =
      {ω | ω ∈ G ∧ IsNeutralPoleOn ω f ∧ liftMoment i ω f ∈ B} := by
    ext ω
    constructor
    · rintro ⟨⟨ω', Φ⟩, ⟨⟨⟨hΦ, -, -⟩, hωU⟩, hB'⟩, rfl⟩
      refine ⟨hωU.1, hωU.2, ?_⟩
      rw [liftMoment_eq (hGH hωU.1).1 hΦ hωU.2 hF]
      exact hB'
    · rintro ⟨hωG, hωN, hωB⟩
      have hωU : ω ∈ U := ⟨hωG, hωN⟩
      obtain ⟨Φ₀, hΦ₀⟩ := (hGH hωG).2
      obtain ⟨Ψ, hΨ⟩ := exists_mem_normalizedLiftsAt hΦ₀ (hUx₀ ω hωU)
      refine ⟨(ω, Ψ), ⟨⟨hΨ, hωU⟩, ?_⟩, rfl⟩
      rw [Set.mem_preimage]
      rwa [liftMoment_eq (hGH hωG).1 hΨ.1 hωN hF] at hωB
  rw [← heq]
  exact (hSm.inter (hm hB)).image_of_measurable_injOn measurable_fst
    (hinj.mono Set.inter_subset_left)

/-- **Full events are stable under overwriting finitely many bonds.** For `0 < p < 1`, if an
event has full probability, then almost surely every configuration obtained by overwriting the
states of finitely many bonds belongs to it. -/
theorem ae_forall_overwrite_mem {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {G : Set (Config d)} (hG : ∀ᵐ ω ∂percolation d p, ω ∈ G) :
    ∀ᵐ ω ∂percolation d p, ∀ (S : Finset (Bond d)) (x : S → Bool), overwrite ω S x ∈ G := by
  filter_upwards [ae_forall_piecewise_mem hp₀ hp₁ hG] with ω hω S x
  have h : overwrite ω S x = S.piecewise (overwrite ω S x) ω := by
    funext b
    by_cases hb : b ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hb]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hb, overwrite_apply_of_notMem x hb]
  rw [h]
  exact hω S _

end SandpileBall
