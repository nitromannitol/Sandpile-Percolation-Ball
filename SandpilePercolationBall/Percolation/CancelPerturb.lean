import SandpilePercolationBall.Percolation.CancelDrop

/-!
# The second reference seen from the first

Section 5 of the proof, step F7. Fix a reveal, a splitting `τ` of its unrevealed bits into
selected bits and remaining bits, and a value `y` of the remaining bits. The second reference
`ω₂` has the selected bits of `ω₀` and the remaining bits `y`, so the changes `s₂` from `ω₀` to
`ω₂` vanish at the selected positions. Under the hypotheses of `RevealData.isDropSystemBound`,
with `a = 1 / (1 + B)`, `ρ = meshBound d d₀ Diam` and the mesh kernel `C`:

* the kernel `K₂ = (I + K diag s₂)⁻¹ K` of the second reference is close to `K` between selected
  positions: `|K₂ i j - K i j| ≤ 2 P² ρ (1 + B)² C i j`;
* every solution `z` of the drop system `z + K diag s₂ z = w` is close to `w` at the selected
  positions: `|z i - w i| ≤ 2 P ρ (1 + B)² M` when `|w| ≤ M`;
* at an open selected position, `1 - K₂ i i` lies between `1 / (1 + B) - δ` and `1 + δ`, with
  `δ = 2 P² ρ (1 + B)² d₀^{-d}`.
-/

open Finset Function

namespace SandpileBall

variable {d : ℕ}

namespace RevealData

variable (rd : RevealData d) {J k : ℕ} {κ : Type*} (τ : rd.unrevealed ≃ (Fin J × Fin k) ⊕ κ)
  (y : κ → Bool) {a : ℝ} {g : Site d → Site d → ℝ}

/-- The second reference does not change the selected bits. -/
lemma flipSign_flipCompletion_zero_selected (i : Fin J × Fin k) :
    flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) (rd.selected τ i) = 0 := by
  simp only [flipSign, rd.flipCompletion_selected, Bool.xor_false, sub_self]

/-- `X / (1 / (1 + B))² = X (1 + B)²`. -/
lemma div_one_div_add_sq (X B : ℝ) : X / (1 / (1 + B)) ^ 2 = X * (1 + B) ^ 2 := by
  rw [one_div, inv_pow, div_inv_eq_mul]

variable {P : ℝ} (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a rd.ω₀ g)
  (hd₀ : 0 < (meshSpacing rd.D : ℝ))
  (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) (hP : 0 ≤ P)
  (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
    P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
  (hsmall : 2 * P * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ≤
    1 / (1 + (rd.B : ℝ)))
include hd hg hd₀ hd₀D hP hoff hsmall

/-- The drop system of the second reference is invertible. -/
theorem isUnit_det_second :
    IsUnit (dropMatrix (fun q q' : rd.unrevealed => mixedKernel g q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)).det :=
  (rd.isDropSystemBound hd hg hd₀ hd₀D hP hoff hsmall _).isUnit_det

/-- **The kernel of the second reference between selected positions.** -/
theorem abs_kernel_second_sub_le (i j : Fin J × Fin k) :
    |dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ j)) (rd.selected τ i) -
      mixedKernel g (rd.selected τ i) (rd.selected τ j)| ≤
    2 * P ^ 2 * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) *
      (1 + (rd.B : ℝ)) ^ 2 *
      meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i) (rd.selected τ j) := by
  have h := rd.isDropSystemBound hd hg hd₀ hd₀D hP hoff hsmall
    (rd.flipCompletion τ y fun _ _ => false)
  have key := h.abs_kernel_sub_le
    (K' := fun p q => dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
      (fun l => mixedKernel g l q) p)
    (fun p q => dropSolve_spec h.isUnit_det (fun l => mixedKernel g l q) p)
    (rd.flipSign_flipCompletion_zero_selected τ y i)
    (rd.flipSign_flipCompletion_zero_selected τ y j)
  rwa [div_one_div_add_sq] at key

/-- **Drops of the second reference at the selected positions.** -/
theorem abs_drop_second_sub_le {z w : rd.unrevealed → ℝ}
    (hzw : ∀ q' : rd.unrevealed, z q' + ∑ q : rd.unrevealed, mixedKernel g q' q *
      flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q * z q = w q')
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ q, |w q| ≤ M) (i : Fin J × Fin k) :
    |z (rd.selected τ i) - w (rd.selected τ i)| ≤
      2 * P * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) *
        (1 + (rd.B : ℝ)) ^ 2 * M := by
  have h := rd.isDropSystemBound hd hg hd₀ hd₀D hP hoff hsmall
    (rd.flipCompletion τ y fun _ _ => false)
  have key := h.abs_drop_sub_le hzw hM₀ (fun q _ => hM q)
    (rd.flipSign_flipCompletion_zero_selected τ y i)
  rw [div_one_div_add_sq] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-- **The diagonal of the second kernel at an open selected position.** With
`δ = 2 P² ρ (1 + B)² d₀^{-d}`: `1 / (1 + B) - δ ≤ 1 - K₂ i i ≤ 1 + δ`. -/
theorem one_sub_kernel_second_bounds (i : Fin J × Fin k)
    (hopen : rd.ω₀ (rd.selected τ i) = true) :
    1 / (1 + (rd.B : ℝ)) -
        2 * P ^ 2 * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) *
          (1 + (rd.B : ℝ)) ^ 2 * ((meshSpacing rd.D : ℝ) ^ d)⁻¹ ≤
      1 - dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ i)) (rd.selected τ i) ∧
    1 - dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ i)) (rd.selected τ i) ≤
      1 + 2 * P ^ 2 * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) *
          (1 + (rd.B : ℝ)) ^ 2 * ((meshSpacing rd.D : ℝ) ^ d)⁻¹ := by
  have h := rd.abs_kernel_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall i i
  have hC : meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i)
      (rd.selected τ i) = ((meshSpacing rd.D : ℝ) ^ d)⁻¹ := by
    simp only [meshKernel, dist_self, max_eq_left hd₀.le]
  rw [hC] at h
  obtain ⟨h₀, h₁⟩ := rd.mixedKernel_self_bounds hd hg _ hopen
  obtain ⟨h₂, h₃⟩ := abs_le.1 h
  constructor <;> linarith

end RevealData

end SandpileBall
