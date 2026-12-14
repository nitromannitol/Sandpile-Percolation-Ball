import SandpilePercolationBall.LocalDensity.ProtectNeutral
import SandpilePercolationBall.Percolation.BondSupplyDrop
import SandpilePercolationBall.LocalDensity.StationaryThresholdShift
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The pairing of a neutral charge with harmonic coordinates

For an integer charge `f` and a coordinate `i`, let `β(f) = ∑_x f(x) Φ(x)_i`, where `Φ` are the
harmonic coordinates chosen by `chosenLift`. If `f` is neutral on the infinite cluster `V` and
harmonic coordinates are unique up to an additive constant on `V`, then `β(f)` does not depend on
the choice. Consequently it is translation covariant.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

open Classical in
/-- A choice of harmonic coordinates vanishing at the origin when they exist, and `0`
otherwise. -/
noncomputable def chosenLift (ω : Config d) : Site d → Space d :=
  if h : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ then h.choose else 0

/-- The pairing `β(f) = ∑_x f(x) Φ(x)_i` of an integer charge with the `i`-th chosen harmonic
coordinate. It is a finite sum when `f` has finite support. -/
noncomputable def liftMoment (i : Fin d) (ω : Config d) (f : Site d → ℤ) : ℝ :=
  ∑ᶠ x, (f x : ℝ) * chosenLift ω x i

variable {ω : Config d}

/-- When harmonic coordinates exist at the origin, `chosenLift` is such a choice. -/
theorem isCoordinateLift_chosenLift (h : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) :
    IsCoordinateLift ω 0 (chosenLift ω) := by
  rw [chosenLift]
  split_ifs
  exact h.choose_spec

/-- For a charge vanishing off a finite set `T`, the pairing is the finite sum over `T`. -/
theorem liftMoment_eq_sum {f : Site d → ℤ} {T : Finset (Site d)} (hT : ∀ x, x ∉ T → f x = 0)
    (i : Fin d) : liftMoment i ω f = ∑ x ∈ T, (f x : ℝ) * chosenLift ω x i := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_contra hxT
  exact hx (by simp only [hT x hxT, Int.cast_zero, zero_mul])

/-- **Independence of the choice.** For a neutral charge on the infinite cluster, `liftMoment` is
the pairing with any harmonic coordinates, at any center. -/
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

/-- Harmonic coordinates `Φ'` of the shifted configuration `shiftConfig v ω` at `w` give the
harmonic coordinates `y ↦ Φ' (y - v)` of `ω` at `w + v`. -/
theorem IsCoordinateLift.of_shiftConfig {v w : Site d} {Φ' : Site d → Space d}
    (h : IsCoordinateLift (shiftConfig v ω) w Φ') :
    IsCoordinateLift ω (w + v) fun y => Φ' (y - v) := by
  refine isCoordinateLift_shiftConfig_iff.1 ?_
  simpa only [add_sub_cancel_right] using h

/-- Uniqueness of harmonic coordinates up to constants is invariant under translation. -/
theorem CoordinateLiftsUnique.shiftConfig (hU : CoordinateLiftsUnique ω) (v : Site d) :
    CoordinateLiftsUnique (shiftConfig v ω) := by
  intro z z' Φ Ψ hΦ hΨ
  obtain ⟨c, hc⟩ := hU _ _ _ _ hΦ.of_shiftConfig hΨ.of_shiftConfig
  refine ⟨c, fun x hx => ?_⟩
  have h := hc (x + v) (mem_infiniteCluster_shiftConfig.1 hx)
  simpa only [add_sub_cancel_right] using h

/-- If `ω` has harmonic coordinates at the origin, so does every translate of `ω`. -/
theorem exists_isCoordinateLift_shiftConfig (h : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (v : Site d) : ∃ Φ : Site d → Space d, IsCoordinateLift (shiftConfig v ω) 0 Φ := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨fun y => Φ (y + v), isCoordinateLift_shiftConfig_iff.2 hΦ.of_center⟩

/-- **Translation covariance of the pairing.** If harmonic coordinates of `ω` exist and are unique
up to constants, the pairing for a neutral charge `f` in `shiftConfig v ω` is the pairing of its
translate `x ↦ f (x - v)` in `ω`. -/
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
