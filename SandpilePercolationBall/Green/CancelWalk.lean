import SandpilePercolationBall.Green.CancelFlip
import SandpilePercolationBall.Green.CancelSchur
import SandpilePercolationBall.LinearAlgebra.BlockWalksCancel
import SandpilePercolationBall.Probability.MixedCancellationCondition

/-!
# The walk system of the selected bits

Section 5 of the proof, paragraph "Mixed differences", display `(walk)`. Fix a reveal with
reference `ω₀`, a splitting `τ` of the unrevealed bits into *selected* bits, indexed by blocks and
slots `(b, c) ∈ Fin J × Fin k`, and the remaining bits, indexed by `κ`, and a value `y` of the
remaining bits. For flips `X` of the selected bits let `ω_X` be the completion whose selected bits
are the reference bits flipped by `X` and whose remaining bits are `y`. The *second reference* is
`ω₂ = ω_0`, with all selected bits at their reference values.

All quantities are computed from the first reference. With the mixed kernel `K` of `ω₀` on the
unrevealed positions, the changes `s₂` of `ω₂` from `ω₀` and the drops `U⁰ = D u` of the
potential on `ω₀`, the second reference carries the kernel `K₂ = (I + K diag s₂)⁻¹ K` and the
drops `U₂ = (I + K diag s₂)⁻¹ U⁰` (`dropSolve`); the drops `z₂ = ⟪v, D Φ₂⟫` of its coordinate
lift solve the same system. If `I + K diag s₂` is invertible and the denominators
`1 + σ_b K₂ (b, b)` do not vanish, where `σ_b = ±1` is the change of the bit `b` if flipped, then
(`RevealData.walk_phase`) the signed changed drops `Z X b = σ_b [X b] ⟪v, D_b Φ_X⟫` solve

  `Z X b = t b [X b] (z₂ b - ∑_{b' ≠ b} K₂ b b' Z X b')`,   `t b = σ_b / (1 + σ_b K₂ b b)`,

and the phase is `2π F(ω_X) = 2π F(ω₂) - 2π T ∑_b U₂ b Z X b` for `F = T ⟨f, v · Φ⟩`. This is the
shape consumed by `norm_blockExpect_exp_walk_phase_le`.

## Main definitions

* `SandpileBall.dropSolve K s w`: the solution `(I + K diag s)⁻¹ w` of the drop system.

## Main statements

* `SandpileBall.dropSolve_spec`: `dropSolve` solves the drop system.
* `SandpileBall.RevealData.walk_phase`: the walk system of the selected bits.
-/

open Finset Function
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

section DropSolve

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The solution `(I + K diag s)⁻¹ w` of the drop system. -/
noncomputable def dropSolve (K : ι → ι → ℝ) (s w : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, (dropMatrix K s)⁻¹ i j * w j

/-- If `I + K diag s` is invertible, `dropSolve K s w` solves the drop system with right-hand side
`w`. -/
theorem dropSolve_spec {K : ι → ι → ℝ} {s : ι → ℝ} (hA : IsUnit (dropMatrix K s).det)
    (w : ι → ℝ) (i : ι) :
    dropSolve K s w i + ∑ j, K i j * s j * dropSolve K s w j = w i := by
  have h := sum_dropMatrix_smul (E := ℝ) (K := K) (σ := s) (dropSolve K s w) i
  simp only [smul_eq_mul] at h
  rw [← h]
  simp only [dropSolve, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hA,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq]
  simp only [mem_univ, ↓reduceIte]

end DropSolve

/-- A flipped bit changes the conductance by `σ = ±1` according to the reference bit. -/
lemma flipSign_xor (r X : Bool) :
    ((if xor r X then 1 else 0) - (if r then 1 else 0) : ℝ) =
      (if r then -1 else 1) * (if X then 1 else 0) := by
  cases r <;> cases X <;> norm_num

namespace RevealData

variable (rd : RevealData d)

section Walk

variable {J k : ℕ} {κ : Type*} (τ : rd.unrevealed ≃ (Fin J × Fin k) ⊕ κ) (y : κ → Bool)

/-- The completion whose selected bits are the reference bits flipped by `X` and whose remaining
bits are `y`. -/
noncomputable def flipCompletion (X : Fin J → Fin k → Bool) : Config d :=
  rd.completion (flipConfig τ (fun q => rd.ω₀ q) X y)

/-- The selected position of the slot `(b, c)`. -/
def selected (i : Fin J × Fin k) : rd.unrevealed := τ.symm (.inl i)

lemma selected_injective : Injective (rd.selected τ) :=
  fun _ _ h => Sum.inl_injective (τ.symm.injective h)

lemma flipCompletion_selected (X : Fin J → Fin k → Bool) (i : Fin J × Fin k) :
    rd.flipCompletion τ y X (rd.selected τ i) = xor (rd.ω₀ (rd.selected τ i)) (X i.1 i.2) := by
  simp only [flipCompletion, completion, selected, overwrite_apply_coe, flipConfig,
    Equiv.apply_symm_apply, Sum.elim_inl]

lemma flipCompletion_of_notMem_range (X X' : Fin J → Fin k → Bool) {q : rd.unrevealed}
    (hq : q ∉ Set.range (rd.selected τ)) :
    rd.flipCompletion τ y X q = rd.flipCompletion τ y X' q := by
  simp only [flipCompletion, completion, overwrite_apply_coe, flipConfig]
  rcases h : τ q with i | j
  · exact absurd ⟨i, by simp [selected, ← h]⟩ hq
  · rfl

variable {a θ C₀ Cg T₀ : ℝ} {g : Site d → Site d → ℝ} {Tg : Site d → ℝ} {z : Site d}

/-- **The walk system of the selected bits.** Let `g` be a symmetric normalized Green function of
the reference with the asymptotics `(dg)` and a centre `z` with good scales, let `Φ ω` be a
coordinate lift of every completion `ω`, and let `f` be a neutral pole carried by `S ⊆ V`, with
drops `U⁰ = D u` on the reference. Let `K` be the mixed kernel of the reference on the unrevealed
positions, `s₂` the changes of the second reference, and suppose `I + K diag s₂` invertible. With
`K₂ = dropSolve K s₂ K`, `U₂ = dropSolve K s₂ U⁰`, the drops `z₂ = ⟪v, D Φ(ω₂)⟫` and
`σ_b = ±1` the change of the selected bit `b` if flipped, suppose `1 + σ_b K₂ b b ≠ 0`. Then the
signed changed drops `Z X b = σ_b [X b] ⟪v, D_b Φ(ω_X)⟫` satisfy
`Z X b = t b [X b] (z₂ b - ∑_{b' ≠ b} K₂ b b' Z X b')` with `t b = σ_b / (1 + σ_b K₂ b b)`, and
`2π F(ω_X) = 2π F(ω₂) + ∑_b (-2π T U₂ b) Z X b` for `F = T ⟨f, v · Φ⟩`. -/
theorem walk_phase (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (hg : IsNormalizedGreenFunction d a rd.ω₀ g) (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg)
    (hsymm : ∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x)
    (hgood : ∀ s ≥ T₀, IsGoodScale rd.ω₀ θ C₀ Tg z s) {Φ : Config d → Site d → Space d}
    (hΦ : ∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x)))
    {S : Finset (Site d)} (hS : ∀ y ∈ S, y ∈ infiniteCluster rd.ω₀) {f : Site d → ℝ}
    (hf : ∑ y ∈ S, f y = 0) (T : ℝ) (v : Space d)
    (hA : IsUnit (dropMatrix (fun q q' : rd.unrevealed => mixedKernel g q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)).det)
    (ht : ∀ i, 1 + (if rd.ω₀ (rd.selected τ i) then -1 else 1) *
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ i)) (rd.selected τ i) ≠ 0) :
    let K : rd.unrevealed → rd.unrevealed → ℝ := fun q q' => mixedKernel g q q'
    let s₂ : rd.unrevealed → ℝ :=
      fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q
    let K₂ : rd.unrevealed → rd.unrevealed → ℝ := fun q q' => dropSolve K s₂ (fun j => K j q') q
    let U₂ : rd.unrevealed → ℝ :=
      dropSolve K s₂ fun q => bondDiff (fun x => ∑ y ∈ S, g x y * f y) q
    let σ : Fin J × Fin k → ℝ := fun i => if rd.ω₀ (rd.selected τ i) then -1 else 1
    let Z : (Fin J → Fin k → Bool) → Fin J × Fin k → ℝ := fun X i =>
      σ i * bitIndicator X i * ⟪v, bondIncr (Φ (rd.flipCompletion τ y X)) (rd.selected τ i)⟫
    (∀ X i, Z X i = σ i / (1 + σ i * K₂ (rd.selected τ i) (rd.selected τ i)) *
        bitIndicator X i * (⟪v, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false))
          (rd.selected τ i)⟫ -
          ∑ j ∈ univ.erase i, K₂ (rd.selected τ i) (rd.selected τ j) * Z X j)) ∧
    ∀ X, 2 * Real.pi * linearPhase T v S f (Φ (rd.flipCompletion τ y X)) =
      2 * Real.pi * linearPhase T v S f (Φ (rd.flipCompletion τ y fun _ _ => false)) +
        ∑ i, -(2 * Real.pi * T * U₂ (rd.selected τ i)) * Z X i := by
  intro K s₂ K₂ U₂ σ Z
  classical
  -- the reference is a completion
  have hω₀ : rd.completion (fun q => rd.ω₀ q) = rd.ω₀ := overwrite_restrict _ _
  have hΦ₀ : IsCoordinateLift rd.ω₀ 0 (Φ rd.ω₀) := by
    have := hΦ fun q => rd.ω₀ q
    rwa [hω₀] at this
  have hK : ∀ q q', K q q' = K q' q := fun q q' =>
    mixedKernel_comm hsymm (rd.mem_infiniteCluster_of_mem_unrevealed q)
      (rd.mem_infiniteCluster_of_mem_unrevealed q')
  set w : rd.unrevealed → ℝ := fun q => ⟪v, bondIncr (Φ rd.ω₀) q⟫ with hw
  set U0 : rd.unrevealed → ℝ := fun q => bondDiff (fun x => ∑ y ∈ S, g x y * f y) q with hU0
  -- the drop systems of the completions
  have hsys : ∀ (X : Fin J → Fin k → Bool) (q' : rd.unrevealed),
      ⟪v, bondIncr (Φ (rd.flipCompletion τ y X)) q'⟫ +
      ∑ q : rd.unrevealed, K q' q * flipSign rd.ω₀ (rd.flipCompletion τ y X) q *
        ⟪v, bondIncr (Φ (rd.flipCompletion τ y X)) q⟫ = w q' := fun X q' =>
    rd.inner_dropSystem_completion hd ha hθ hg hG hgood _ hΦ₀ (hΦ _) v q'
  -- the phases of the completions
  have hphase : ∀ X : Fin J → Fin k → Bool, linearPhase T v S f (Φ (rd.flipCompletion τ y X)) -
      linearPhase T v S f (Φ rd.ω₀) =
        -T * ∑ q : rd.unrevealed, flipSign rd.ω₀ (rd.flipCompletion τ y X) q *
        ⟪v, bondIncr (Φ (rd.flipCompletion τ y X)) q⟫ * U0 q := fun X =>
    rd.linearPhase_completion_sub hd ha hθ hg hG hsymm hgood _ hΦ₀ (hΦ _) hS hf T v
  have hK₂ : ∀ i l, K₂ i l + ∑ j, K i j * s₂ j * K₂ j l = K i l := fun i l =>
    dropSolve_spec hA (fun j => K j l) i
  have hU₂ : ∀ i, U₂ i + ∑ j, K i j * s₂ j * U₂ j = U0 i := fun i => dropSolve_spec hA U0 i
  -- the changes of the selected and remaining bits
  have hs₂ : ∀ i, s₂ (rd.selected τ i) = 0 := fun i => by
    simp only [s₂, flipSign, rd.flipCompletion_selected, Bool.xor_false, sub_self]
  have hs : ∀ X q, q ∉ Set.range (rd.selected τ) →
      flipSign rd.ω₀ (rd.flipCompletion τ y X) q = s₂ q := fun X q hq => by
    simp only [s₂, flipSign, rd.flipCompletion_of_notMem_range τ y X (fun _ _ => false) hq]
  have hsx : ∀ X i, flipSign rd.ω₀ (rd.flipCompletion τ y X) (rd.selected τ i) =
      σ i * bitIndicator X i := fun X i => by
    simp only [flipSign, rd.flipCompletion_selected, σ, bitIndicator]
    exact flipSign_xor _ _
  have key := fun X => walk_system_of_dropSystem hA hK₂ hK (rd.selected_injective τ)
    (x := bitIndicator X) (hs₂) (hs X) (hsx X) (bitIndicator_eq_zero_or_one X) ht (hsys X)
    (hsys fun _ _ => false) hU₂
  refine ⟨fun X i => (key X).1 i, fun X => ?_⟩
  have h₁ := hphase X
  have h₂ := hphase fun _ _ => false
  have h₃ := (key X).2
  have e : ∑ i, -(2 * Real.pi * T * U₂ (rd.selected τ i)) * Z X i =
      -(2 * Real.pi * T) * ∑ i, U₂ (rd.selected τ i) *
        (σ i * bitIndicator X i * ⟪v, bondIncr (Φ (rd.flipCompletion τ y X))
          (rd.selected τ i)⟫) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp only [Z]; ring
  rw [e, ← h₃]
  have hs₂' : ∀ q : rd.unrevealed,
      flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q = s₂ q :=
    fun _ => rfl
  simp only [hs₂'] at h₂
  linear_combination (2 * Real.pi) * h₁ - (2 * Real.pi) * h₂

end Walk

end RevealData

end SandpileBall
