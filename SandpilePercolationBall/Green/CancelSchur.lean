import SandpilePercolationBall.Green.MultiFlipSystem
import Mathlib.Tactic.LinearCombination

/-!
# Changing the base configuration

Let `ι` be a finite set of bonds with a symmetric kernel `K`, in the application `mixedKernel` of a
configuration `ω⁰`, and let a second configuration differ from `ω⁰` by the conductance changes `s`.
Its drops `z` solve `z i + ∑ⱼ K i j s j z j = w i`, where `w` are the drops for `ω⁰`; compare
Lemma 6.7(b).

Let a third configuration differ from `ω⁰` by `s₂`. Its drops `z₂`, the drops `U₂` of a potential
with drops `U` for `ω⁰`, and its kernel `K₂` solve

  `z₂ i + ∑ⱼ K i j s₂ j z₂ j = w i`,  `U₂ i + ∑ⱼ K i j s₂ j U₂ j = U i`,
  `K₂ i l + ∑ⱼ K i j s₂ j K₂ j l = K i l`.

If `I + K diag s₂` is invertible, then the drops of the second configuration solve the system with
the third one as base, with the kernel `K₂` and the changes `s - s₂`:

  `z i = z₂ i - ∑ⱼ K₂ i j (s j - s₂ j) z j`,

and the change of the pairing of the drops with `U` is carried by `U₂`:

  `∑_q s q z q U q - ∑_q s₂ q z₂ q U q = ∑_q (s q - s₂ q) z q U₂ q`.

The second identity uses the symmetry of `K`; it follows from the identity
`K₂ i l + ∑ⱼ K₂ i j s₂ j K j l = K i l`, which holds without symmetry.

When the changes `s - s₂` are carried by an injective family `sel` of selected bonds, at which
`s₂ = 0` and `s (sel b) = σ b x b` with `x b ∈ {0, 1}`, the signed drops
`Z b = σ b x b z (sel b)` satisfy
`Z b = t b x b (z₂ (sel b) - ∑_{b' ≠ b} K₂ (sel b) (sel b') Z b')` with
`t b = σ b / (1 + σ b K₂ (sel b) (sel b))`, and the change of the pairing is
`∑_b U₂ (sel b) Z b`. Compare the sum over walks of Lemma 6.7(c).
-/

open Finset

namespace SandpileBall

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → ι → ℝ} {s₂ : ι → ℝ}

/-- **Uniqueness.** If `I + K diag s₂` is invertible, two solutions of the same linear system
agree. -/
theorem eq_of_dropSystem (hA : IsUnit (dropMatrix K s₂).det) {y y' w : ι → ℝ}
    (hy : ∀ i, y i + ∑ j, K i j * s₂ j * y j = w i)
    (hy' : ∀ i, y' i + ∑ j, K i j * s₂ j * y' j = w i) : y = y' := by
  funext i
  have hsys : ∀ l, ∑ j, dropMatrix K s₂ l j • (y - y') j = 0 := fun l => by
    rw [sum_dropMatrix_smul]
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    linarith [hy l, hy' l]
  have h := eq_sum_inv_smul_of_sum_smul_eq hA (w := fun _ => (0 : ℝ)) hsys i
  simp only [smul_zero, sum_const_zero, Pi.sub_apply] at h
  linarith

variable (hA : IsUnit (dropMatrix K s₂).det) {K₂ : ι → ι → ℝ}
  (hK₂ : ∀ i l, K₂ i l + ∑ j, K i j * s₂ j * K₂ j l = K i l)
include hA hK₂

/-- **The system for the drops with `s₂` as base.** If `z` solves the system with the changes `s`
and `z₂` the one with the changes `s₂`, both with right-hand side `w`, then
`z i = z₂ i - ∑ⱼ K₂ i j (s j - s₂ j) z j`. -/
theorem eq_sub_sum_of_dropSystem {s z z₂ w : ι → ℝ}
    (hz : ∀ i, z i + ∑ j, K i j * s j * z j = w i)
    (hz₂ : ∀ i, z₂ i + ∑ j, K i j * s₂ j * z₂ j = w i) (i : ι) :
    z i = z₂ i - ∑ j, K₂ i j * (s j - s₂ j) * z j := by
  set y : ι → ℝ := fun i => z i + ∑ j, K₂ i j * (s j - s₂ j) * z j with hy
  have hsys : ∀ i, y i + ∑ m, K i m * s₂ m * y m = w i := by
    intro i
    have e₁ : ∑ m, K i m * s₂ m * y m = ∑ m, K i m * s₂ m * z m +
        ∑ j, (∑ m, K i m * s₂ m * K₂ m j) * (s j - s₂ j) * z j := by
      simp only [hy, mul_add, sum_add_distrib, mul_sum, sum_mul]
      rw [sum_comm (γ := ι) (f := fun m j => K i m * s₂ m * (K₂ m j * (s j - s₂ j) * z j))]
      congr 1
      refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
      ring
    have e₂ : ∑ j, (∑ m, K i m * s₂ m * K₂ m j) * (s j - s₂ j) * z j =
        ∑ j, K i j * (s j - s₂ j) * z j - ∑ j, K₂ i j * (s j - s₂ j) * z j := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have := hK₂ i j
      rw [show ∑ m, K i m * s₂ m * K₂ m j = K i j - K₂ i j by linarith]
      ring
    have e₃ : ∑ j, K i j * s j * z j =
        ∑ j, K i j * s₂ j * z j + ∑ j, K i j * (s j - s₂ j) * z j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e₁, e₂]
    simp only [hy]
    linarith [hz i]
  have h := eq_of_dropSystem hA hsys hz₂
  have hi := congrFun h i
  simp only [hy] at hi
  linarith

/-- **The kernel identity on the right.** `K₂ i l + ∑ⱼ K₂ i j s₂ j K j l = K i l`. -/
theorem dropSystem_right (i l : ι) : K₂ i l + ∑ j, K₂ i j * s₂ j * K j l = K i l := by
  set E : ι → ℝ := fun q => K₂ q l + ∑ m, K₂ q m * s₂ m * K m l - K q l with hE
  have hsys : ∀ q, E q + ∑ r, K q r * s₂ r * E r = 0 := by
    intro q
    have e₁ : ∑ r, K q r * s₂ r * E r = ∑ r, K q r * s₂ r * K₂ r l +
        ∑ m, (∑ r, K q r * s₂ r * K₂ r m) * s₂ m * K m l - ∑ r, K q r * s₂ r * K r l := by
      simp only [hE, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum, sum_mul]
      rw [sum_comm (γ := ι) (f := fun r m => K q r * s₂ r * (K₂ r m * s₂ m * K m l))]
      congr 2
      refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
      ring
    have e₂ : ∑ m, (∑ r, K q r * s₂ r * K₂ r m) * s₂ m * K m l =
        ∑ m, K q m * s₂ m * K m l - ∑ m, K₂ q m * s₂ m * K m l := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [show ∑ r, K q r * s₂ r * K₂ r m = K q m - K₂ q m by linarith [hK₂ q m]]
      ring
    rw [e₁, e₂]
    simp only [hE]
    linarith [hK₂ q l]
  have h := eq_of_dropSystem hA (y := E) (w := fun _ => 0) hsys (y' := fun _ => 0)
    (fun q => by simp)
  have hl := congrFun h i
  simp only [hE] at hl
  linarith

/-- **The change of the pairing.** Let `K` be symmetric, let `z`, `z₂` solve the systems with
the changes `s`, `s₂` and right-hand side `w`, and `U₂` the system with the changes
`s₂` and right-hand side `U`. Then
`∑_q s q z q U q - ∑_q s₂ q z₂ q U q = ∑_q (s q - s₂ q) z q U₂ q`. -/
theorem sum_sub_sum_eq_of_dropSystem (hK : ∀ i j, K i j = K j i) {s z z₂ w U U₂ : ι → ℝ}
    (hz : ∀ i, z i + ∑ j, K i j * s j * z j = w i)
    (hz₂ : ∀ i, z₂ i + ∑ j, K i j * s₂ j * z₂ j = w i)
    (hU₂ : ∀ i, U₂ i + ∑ j, K i j * s₂ j * U₂ j = U i) :
    ∑ q, s q * z q * U q - ∑ q, s₂ q * z₂ q * U q = ∑ q, (s q - s₂ q) * z q * U₂ q := by
  set Y : ι → ℝ := fun j => U j - ∑ q, U q * s₂ q * K₂ q j with hY
  have hYsys : ∀ i, Y i + ∑ m, K i m * s₂ m * Y m = U i := by
    intro i
    have e₁ : ∑ m, K i m * s₂ m * Y m = ∑ q, U q * s₂ q * K q i -
        ∑ q, U q * s₂ q * ∑ m, K₂ q m * s₂ m * K m i := by
      simp only [hY, mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm (γ := ι) (f := fun m q => K i m * s₂ m * (U q * s₂ q * K₂ q m))]
      congr 1
      · exact sum_congr rfl fun m _ => by rw [hK i m]; ring
      · refine sum_congr rfl fun q _ => sum_congr rfl fun m _ => ?_
        rw [hK i m]
        ring
    have e₂ : ∑ q, U q * s₂ q * ∑ m, K₂ q m * s₂ m * K m i =
        ∑ q, U q * s₂ q * K q i - ∑ q, U q * s₂ q * K₂ q i := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [show ∑ m, K₂ q m * s₂ m * K m i = K q i - K₂ q i by
        linarith [dropSystem_right hA hK₂ q i]]
      ring
    rw [e₁, e₂]
    simp only [hY]
    ring
  have hYU : Y = U₂ := eq_of_dropSystem hA hYsys hU₂
  have hz₂' : ∀ q, z₂ q = z q + ∑ j, K₂ q j * (s j - s₂ j) * z j := fun q => by
    linarith [eq_sub_sum_of_dropSystem hA hK₂ hz hz₂ q]
  have e₁ : ∑ q, s₂ q * z₂ q * U q = ∑ q, s₂ q * z q * U q +
      ∑ j, (s j - s₂ j) * z j * ∑ q, U q * s₂ q * K₂ q j := by
    simp only [hz₂', mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm (γ := ι) (f := fun q j => s₂ q * (K₂ q j * (s j - s₂ j) * z j) * U q)]
    congr 1
    refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
    ring
  rw [e₁, ← hYU]
  have e₂ : ∑ q, (s q - s₂ q) * z q * Y q = ∑ q, (s q - s₂ q) * z q * U q -
      ∑ j, (s j - s₂ j) * z j * ∑ q, U q * s₂ q * K₂ q j := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by simp only [hY]; ring
  have e₃ : ∑ q, (s q - s₂ q) * z q * U q = ∑ q, s q * z q * U q - ∑ q, s₂ q * z q * U q := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [e₂, e₃]
  ring

/-- **The system on the selected bonds.** Let `K` be symmetric and `I + K diag s₂`
invertible. Let `sel : β → ι` be injective, `s₂ (sel b) = 0`, `s = s₂` off the range of `sel`,
`s (sel b) = σ b x b` with `x b ∈ {0, 1}`, and `1 + σ b K₂ (sel b) (sel b) ≠ 0`. With the drops
`z`, `z₂`, `U₂` of `sum_sub_sum_eq_of_dropSystem`, the signed changed drops
`Z b = σ b x b z (sel b)` satisfy
`Z b = t b x b (z₂ (sel b) - ∑_{b' ≠ b} K₂ (sel b) (sel b') Z b')`,
`t b = σ b / (1 + σ b K₂ (sel b) (sel b))`, and
`∑_q s q z q U q - ∑_q s₂ q z₂ q U q = ∑_b U₂ (sel b) Z b`. -/
theorem walk_system_of_dropSystem (hK : ∀ i j, K i j = K j i) {β : Type*} [Fintype β]
    [DecidableEq β] {sel : β → ι} (hsel : Function.Injective sel) {σ x : β → ℝ}
    {s z z₂ w U U₂ : ι → ℝ} (hs₂ : ∀ b, s₂ (sel b) = 0)
    (hs : ∀ j, j ∉ Set.range sel → s j = s₂ j) (hsx : ∀ b, s (sel b) = σ b * x b)
    (hx : ∀ b, x b = 0 ∨ x b = 1) (ht : ∀ b, 1 + σ b * K₂ (sel b) (sel b) ≠ 0)
    (hz : ∀ i, z i + ∑ j, K i j * s j * z j = w i)
    (hz₂ : ∀ i, z₂ i + ∑ j, K i j * s₂ j * z₂ j = w i)
    (hU₂ : ∀ i, U₂ i + ∑ j, K i j * s₂ j * U₂ j = U i) :
    (∀ b, σ b * x b * z (sel b) = σ b / (1 + σ b * K₂ (sel b) (sel b)) * x b *
      (z₂ (sel b) - ∑ b' ∈ univ.erase b, K₂ (sel b) (sel b') * (σ b' * x b' * z (sel b')))) ∧
    ∑ q, s q * z q * U q - ∑ q, s₂ q * z₂ q * U q =
      ∑ b, U₂ (sel b) * (σ b * x b * z (sel b)) := by
  -- `s - s₂` is carried by the selected bonds
  have hsum : ∀ F : ι → ℝ, ∑ j, (s j - s₂ j) * F j = ∑ b, σ b * x b * F (sel b) := by
    intro F
    refine (Fintype.sum_of_injective sel hsel _ _ (fun j hj => ?_) fun b => ?_).symm
    · rw [hs j hj, sub_self, zero_mul]
    · rw [hsx, hs₂, sub_zero]
  refine ⟨fun b => ?_, ?_⟩
  · have h := eq_sub_sum_of_dropSystem hA hK₂ hz hz₂ (sel b)
    have e₁ : ∑ j, K₂ (sel b) j * (s j - s₂ j) * z j =
        ∑ b', σ b' * x b' * (K₂ (sel b) (sel b') * z (sel b')) := by
      rw [← hsum fun j => K₂ (sel b) j * z j]
      exact sum_congr rfl fun j _ => by ring
    rw [e₁, ← add_sum_erase _ _ (mem_univ b)] at h
    have e₂ : ∑ b' ∈ univ.erase b, σ b' * x b' * (K₂ (sel b) (sel b') * z (sel b')) =
        ∑ b' ∈ univ.erase b, K₂ (sel b) (sel b') * (σ b' * x b' * z (sel b')) :=
      sum_congr rfl fun b' _ => by ring
    rw [e₂] at h
    set R := ∑ b' ∈ univ.erase b, K₂ (sel b) (sel b') * (σ b' * x b' * z (sel b'))
    rcases hx b with h0 | h1
    · rw [h0]
      ring
    · rw [h1] at h ⊢
      have hden := ht b
      field_simp
      linear_combination σ b * h
  · rw [sum_sub_sum_eq_of_dropSystem hA hK₂ hK hz hz₂ hU₂]
    have e : ∑ q, (s q - s₂ q) * z q * U₂ q = ∑ q, (s q - s₂ q) * (z q * U₂ q) :=
      sum_congr rfl fun q _ => by ring
    rw [e, hsum fun q => z q * U₂ q]
    exact sum_congr rfl fun b _ => by ring

end SandpileBall
