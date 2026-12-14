import SandpilePercolationBall.LocalDensity.ProtectNeutral
import SandpilePercolationBall.Percolation.BondSupplyDrop
import SandpilePercolationBall.LocalDensity.StationaryThresholdShift
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Moments of neutral poles against the coordinate lift

For an integer pole `f : ℤ^d → ℤ` and a coordinate `i`, the moment of `f` is
`β(f) = ∑_x f(x) Φ(x)_i`, where `Φ` is a coordinate lift of `ω` at the origin, chosen when one
exists (`chosenLift`). If `f` is neutral on the infinite cluster `V` and coordinate lifts are
unique up to an additive constant vector on `V`, the moment does not depend on the lift: the
constant contributes `c_i ∑_x f(x) = 0`, and `f` vanishes off `V`. Consequently the moment is
translation covariant.

## Main statements

* `SandpileBall.liftMoment_eq_sum`: the moment is a finite sum over any finite set off which the
  pole vanishes.
* `SandpileBall.liftMoment_eq`: for a neutral pole, the moment is the moment against any
  coordinate lift, at any centre.
* `SandpileBall.CoordinateLiftsUnique.shiftConfig`: uniqueness of coordinate lifts up to
  constants is translation invariant.
* `SandpileBall.liftMoment_shiftConfig`: the moment of `f` for the shifted configuration is the
  moment of the translate `x ↦ f (x - v)` for `ω`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

open Classical in
/-- A coordinate lift at the origin, chosen when one exists, and `0` otherwise. -/
noncomputable def chosenLift (ω : Config d) : Site d → Space d :=
  if h : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ then h.choose else 0

/-- The moment `β(f) = ∑_x f(x) Φ(x)_i` of an integer pole against the `i`-th coordinate of the
chosen coordinate lift (a finite sum when `f` has finite support). -/
noncomputable def liftMoment (i : Fin d) (ω : Config d) (f : Site d → ℤ) : ℝ :=
  ∑ᶠ x, (f x : ℝ) * chosenLift ω x i

variable {ω : Config d}

/-- When a coordinate lift at the origin exists, the chosen lift is one. -/
theorem isCoordinateLift_chosenLift (h : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) :
    IsCoordinateLift ω 0 (chosenLift ω) := by
  rw [chosenLift]
  split_ifs
  exact h.choose_spec

/-- For a pole vanishing off a finite set `T`, the moment is the finite sum over `T`. -/
theorem liftMoment_eq_sum {f : Site d → ℤ} {T : Finset (Site d)} (hT : ∀ x, x ∉ T → f x = 0)
    (i : Fin d) : liftMoment i ω f = ∑ x ∈ T, (f x : ℝ) * chosenLift ω x i := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_contra hxT
  exact hx (by simp only [hT x hxT, Int.cast_zero, zero_mul])

/-- **Lift independence.** For a neutral pole on the infinite cluster, the moment is the moment
against any coordinate lift, at any centre. -/
theorem liftMoment_eq (hU : CoordinateLiftsUnique ω) {z : Site d} {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω z Φ) {f : Site d → ℤ} (hf : IsNeutralPoleOn ω f)
    {T : Finset (Site d)} (hT : ∀ x, x ∉ T → f x = 0) (i : Fin d) :
    liftMoment i ω f = ∑ x ∈ T, (f x : ℝ) * Φ x i := by
  obtain ⟨c, hc⟩ :=
    hU z 0 Φ (chosenLift ω) hΦ (isCoordinateLift_chosenLift ⟨Φ, hΦ.of_center⟩)
  have hsum : ∑ x ∈ T, (f x : ℝ) = 0 := by
    rw [← Int.cast_sum, hf.sum_eq_zero hT, Int.cast_zero]
  rw [liftMoment_eq_sum hT]
  calc ∑ x ∈ T, (f x : ℝ) * chosenLift ω x i
        = ∑ x ∈ T, ((f x : ℝ) * Φ x i + (f x : ℝ) * c i) := by
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ infiniteCluster ω
          · rw [hc x hx, PiLp.add_apply, mul_add]
          · rw [hf.eq_zero_of_notMem hx, Int.cast_zero, zero_mul, zero_mul, zero_mul, add_zero]
    _ = ∑ x ∈ T, (f x : ℝ) * Φ x i := by
          rw [sum_add_distrib, ← sum_mul, hsum, zero_mul, add_zero]

/-- A coordinate lift `Φ'` of the shifted configuration `shiftConfig v ω` at the centre `w` gives
the coordinate lift `y ↦ Φ' (y - v)` of `ω` at the centre `w + v`. -/
theorem IsCoordinateLift.of_shiftConfig {v w : Site d} {Φ' : Site d → Space d}
    (h : IsCoordinateLift (shiftConfig v ω) w Φ') :
    IsCoordinateLift ω (w + v) fun y => Φ' (y - v) := by
  refine isCoordinateLift_shiftConfig_iff.1 ?_
  simpa only [add_sub_cancel_right] using h

/-- Uniqueness of coordinate lifts up to constants is invariant under translation. -/
theorem CoordinateLiftsUnique.shiftConfig (hU : CoordinateLiftsUnique ω) (v : Site d) :
    CoordinateLiftsUnique (shiftConfig v ω) := by
  intro z z' Φ Ψ hΦ hΨ
  obtain ⟨c, hc⟩ := hU _ _ _ _ hΦ.of_shiftConfig hΨ.of_shiftConfig
  refine ⟨c, fun x hx => ?_⟩
  have h := hc (x + v) (mem_infiniteCluster_shiftConfig.1 hx)
  simpa only [add_sub_cancel_right] using h

/-- If `ω` has a coordinate lift at the origin, so does every translate of `ω`. -/
theorem exists_isCoordinateLift_shiftConfig (h : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (v : Site d) : ∃ Φ : Site d → Space d, IsCoordinateLift (shiftConfig v ω) 0 Φ := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨fun y => Φ (y + v), isCoordinateLift_shiftConfig_iff.2 hΦ.of_center⟩

/-- **Translation covariance of the moment.** If coordinate lifts of `ω` exist and are unique up
to constants, the moment of a neutral pole `f` for the shifted configuration `shiftConfig v ω` is
the moment of its translate `x ↦ f (x - v)` for `ω`. -/
theorem liftMoment_shiftConfig (hU : CoordinateLiftsUnique ω)
    (hex : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) (v : Site d) {f : Site d → ℤ}
    (hf : IsNeutralPoleOn (shiftConfig v ω) f) (i : Fin d) :
    liftMoment i (shiftConfig v ω) f = liftMoment i ω fun x => f (x - v) := by
  obtain ⟨S, -, hS, -⟩ := id hf
  have hΨ : IsCoordinateLift (shiftConfig v ω) (-v) fun y => chosenLift ω (y + v) :=
    isCoordinateLift_shiftConfig_iff.2 (isCoordinateLift_chosenLift hex).of_center
  have hT : ∀ x, x ∉ S.map (Equiv.addRight v).toEmbedding → f (x - v) = 0 := fun x hx =>
    hS _ fun h => hx (mem_map.2 ⟨x - v, h, by simp⟩)
  rw [liftMoment_eq (hU.shiftConfig v) hΨ hf hS, liftMoment_eq_sum hT, sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, add_sub_cancel_right]

end SandpileBall
