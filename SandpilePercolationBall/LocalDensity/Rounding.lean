import SandpilePercolationBall.Lattice.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Rounding of slopes and slopes of approximate supports

Two elementary facts enter the choice of the slopes `b_z` in the proof of the local density
theorem.

* **Rounding.** Every `b ∈ ℝ^d` lies within `√d a / 2` of the lattice `a ℤ^d`, `a > 0`: round each
  coordinate of `b / a` to a nearest integer (`exists_norm_sub_smul_toEuclidean_le`).
* **Slopes of approximate supports.** Let `Ψ` be `C¹` on an open set containing the closed ball
  `B̄_{r + h₀}(X₀)`. For every `δ > 0` there are `0 < h ≤ h₀` and `e > 0` such that, for every
  `X ∈ B̄_r(X₀)` and every `B ∈ ℝ^d`, if `X` maximizes `Ψ - ⟪B, ·⟫` up to `e` on `B̄_h(X)`, then
  `|∇Ψ(X) - B| ≤ δ` (`norm_gradient_sub_le_of_forall_le`). Indeed, with `u` the unit vector in
  the direction of `w = ∇Ψ(X) - B` and `Y = X + h u`, the mean value inequality and the uniform
  continuity of `DΨ` on the compact ball give `Ψ(Y) - Ψ(X) ≥ h ⟪∇Ψ(X), u⟫ - h δ / 2`, while the
  approximate support inequality gives `Ψ(Y) - Ψ(X) ≤ h ⟪B, u⟫ + e`; with `e = h δ / 2` this is
  `|w| ≤ δ`.
-/

open Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **Rounding to a scaled lattice.** For `a > 0`, every `b ∈ ℝ^d` lies within `√d a / 2` of a
point `a k` with `k ∈ ℤ^d`. -/
theorem exists_norm_sub_smul_toEuclidean_le {a : ℝ} (ha : 0 < a) (b : Space d) :
    ∃ k : Site d, ‖b - a • toEuclidean k‖ ≤ √d * a / 2 := by
  refine ⟨fun i => round (b i / a), ?_⟩
  have hcoord : ∀ i, |(b - a • toEuclidean (fun i => round (b i / a))) i| ≤ a / 2 := by
    intro i
    have h₁ := abs_sub_round (b i / a)
    have h₂ : (b - a • toEuclidean (fun i => round (b i / a))) i =
        a * (b i / a - (round (b i / a) : ℝ)) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, toEuclidean_apply, smul_eq_mul]
      field_simp
    rw [h₂, abs_mul, abs_of_pos ha]
    calc a * |b i / a - (round (b i / a) : ℝ)| ≤ a * (1 / 2) :=
          mul_le_mul_of_nonneg_left h₁ ha.le
      _ = a / 2 := by ring
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(b - a • toEuclidean (fun i => round (b i / a))) i‖ ^ 2 ≤
      d * (a / 2) ^ 2 := by
    calc ∑ i, ‖(b - a • toEuclidean (fun i => round (b i / a))) i‖ ^ 2
        ≤ ∑ _i : Fin d, (a / 2) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = d * (a / 2) ^ 2 := by simp
  calc √(∑ i, ‖(b - a • toEuclidean (fun i => round (b i / a))) i‖ ^ 2)
      ≤ √(d * (a / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √d * (a / 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    _ = √d * a / 2 := by ring

/-- The derivative of a function evaluated at a vector is the inner product with its gradient. -/
theorem fderiv_apply_eq_inner_gradient (Ψ : Space d → ℝ) (X v : Space d) :
    fderiv ℝ Ψ X v = ⟪gradient Ψ X, v⟫ := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- **Slopes of approximate supports.** Let `Ψ` be `C¹` on an open set `U` containing the closed
ball `B̄_{r + h₀}(X₀)`, `h₀ > 0`. For every `δ > 0` there are `0 < h ≤ h₀` and `e > 0` such that
for every `X ∈ B̄_r(X₀)` and every `B ∈ ℝ^d`: if `Ψ(Y) - ⟪B, Y⟫ ≤ Ψ(X) - ⟪B, X⟫ + e` for all
`Y ∈ B̄_h(X)`, then `|∇Ψ(X) - B| ≤ δ`. -/
theorem norm_gradient_sub_le_of_forall_le {Ψ : Space d → ℝ} {U : Set (Space d)}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U) {X₀ : Space d} {r h₀ δ : ℝ} (hh₀ : 0 < h₀)
    (hsub : closedBall X₀ (r + h₀) ⊆ U) (hδ : 0 < δ) :
    ∃ h e : ℝ, 0 < h ∧ h ≤ h₀ ∧ 0 < e ∧ ∀ X ∈ closedBall X₀ r, ∀ B : Space d,
      (∀ Y ∈ closedBall X h, Ψ Y - ⟪B, Y⟫ ≤ Ψ X - ⟪B, X⟫ + e) → ‖gradient Ψ X - B‖ ≤ δ := by
  have hcont : ContinuousOn (fderiv ℝ Ψ) U := hΨ.continuousOn_fderiv_of_isOpen hU le_rfl
  have huc := (isCompact_closedBall X₀ (r + h₀)).uniformContinuousOn_of_continuous
    (hcont.mono hsub)
  obtain ⟨η, hη, hηuc⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / 2) (half_pos hδ)
  set h := min h₀ (η / 2) with hh_def
  have hh : 0 < h := lt_min hh₀ (half_pos hη)
  have hhh₀ : h ≤ h₀ := min_le_left _ _
  have hhη : h < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  refine ⟨h, h * δ / 2, hh, hhh₀, by positivity, fun X hX B hsupp => ?_⟩
  have hball : closedBall X h ⊆ closedBall X₀ (r + h₀) := fun Z hZ => by
    rw [mem_closedBall] at hZ hX ⊢
    linarith [dist_triangle Z X X₀]
  set w := gradient Ψ X - B with hw_def
  rcases eq_or_ne w 0 with hw | hw
  · rw [hw, norm_zero]
    exact hδ.le
  set u : Space d := ‖w‖⁻¹ • w with hu_def
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hw
  set Y := X + h • u with hY_def
  have hYX : Y - X = h • u := by rw [hY_def]; abel
  have hY : Y ∈ closedBall X h := by
    rw [mem_closedBall, dist_eq_norm, hYX, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hh,
      mul_one]
  have hXX : X ∈ closedBall X h := mem_closedBall_self hh.le
  -- the mean value inequality on `B̄_h(X)`
  have hdiff : ∀ Z ∈ closedBall X h, DifferentiableAt ℝ Ψ Z := fun Z hZ =>
    ((hΨ.differentiableOn one_ne_zero) Z (hsub (hball hZ))).differentiableAt
      (hU.mem_nhds (hsub (hball hZ)))
  have hbound : ∀ Z ∈ closedBall X h, ‖fderiv ℝ Ψ Z - fderiv ℝ Ψ X‖ ≤ δ / 2 := by
    intro Z hZ
    rw [← dist_eq_norm]
    refine (hηuc Z (hball hZ) X (hball hXX) ?_).le
    exact (mem_closedBall.1 hZ).trans_lt hhη
  have hmvt := (convex_closedBall X h).norm_image_sub_le_of_norm_fderiv_le' hdiff hbound hXX hY
  have hhu : ‖Y - X‖ = h := by
    rw [hYX, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hh, mul_one]
  rw [hhu, hYX, fderiv_apply_eq_inner_gradient, inner_smul_right, Real.norm_eq_abs] at hmvt
  have hlow := (abs_le.1 hmvt).1
  -- the approximate support inequality at `Y`
  have hup := hsupp Y hY
  have hBY : ⟪B, Y⟫ = ⟪B, X⟫ + h * ⟪B, u⟫ := by
    rw [hY_def, inner_add_right, inner_smul_right]
  have hwu : ⟪w, u⟫ = ‖w‖ := by
    rw [hu_def, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hsplit : ⟪gradient Ψ X, u⟫ = ⟪w, u⟫ + ⟪B, u⟫ := by
    rw [hw_def, inner_sub_left]
    ring
  rw [hsplit, hwu] at hlow
  have key : h * ‖w‖ ≤ h * δ := by nlinarith
  exact le_of_mul_le_mul_left key hh

end SandpileBall
