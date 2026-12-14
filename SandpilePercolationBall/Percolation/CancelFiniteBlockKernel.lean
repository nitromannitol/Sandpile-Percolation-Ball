import SandpilePercolationBall.Percolation.CancelBlock

/-!
# The cancellation for a finite family of poles: the kernels of the slot placement

Section 5 of the proof, the end of the proof of `(cancel)`. The slot placement `hslots` of
`RevealData.norm_blockExpect_flip_le` is applied to rescaled kernels `λ K_x` between the selected
positions, where `K_x` is the kernel of the second reference for the mixed kernel or for a killed
kernel. Both are close to the mixed kernel `K` of the reference:
`|K_x i j - K i j| ≤ X C i j` with the mesh kernel `C` and `X Diam^{1/128} ≤ 1`. This gives the
two kernel hypotheses of the slot placement:

* the mixed asymptotics of `λ K_x` inside the blocks (`RevealData.abs_slotKernel_sub_le`);
* the mesh decay `|λ K_x i j| ≤ λ (P + 1) C i j` between blocks
  (`RevealData.abs_slotKernel_le_inter`).
-/

open Finset Function
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

namespace RevealData

variable (rd : RevealData d)

/-- **The mixed asymptotics of a rescaled kernel.** Let `K_x` be a kernel on the selected
positions with `|K_x i j - K i j| ≤ X C i j`, where `K` is the mixed kernel of the reference and
`C` the mesh kernel of the positions `yE`, and with `0 ≤ X`, `X Diam^{1/128} ≤ 1`. If the mixed
kernel has the asymptotics `hmix0` inside the blocks, then `λ K_x` has them with `A₀ / λ` in
place of `A₀` and the error constant `λ (Cmix + 1)`. -/
theorem abs_slotKernel_sub_le {J n : ℕ} {κ : Type*}
    (τ : rd.unrevealed ≃ (Fin J × Fin (n + 1)) ⊕ κ) {g : Site d → Site d → ℝ}
    {ξ yE : Fin J × Fin (n + 1) → Space d}
    (hyE : ∀ i, yE i = rd.unrevealedPos (rd.selected τ i))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ)) {X lam A₀ Cmix T₀ : ℝ} (hlam : 0 < lam) (hA₀ : 0 < A₀)
    (hT₀ : 1 ≤ T₀)
    (hX : Fin J × Fin (n + 1) →
      0 ≤ X ∧ X * (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ (1 / 128 : ℝ) ≤ 1)
    (hmix0 : ∀ b m m', m ≠ m' →
      |mixedKernel g (rd.selected τ (b, m)) (rd.selected τ (b, m')) -
        (⟪ξ (b, m), ξ (b, m')⟫ -
          d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
            ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) /
          (A₀ * dist (yE (b, m)) (yE (b, m')) ^ d)| ≤
        Cmix * T₀ ^ 2 * dist (yE (b, m)) (yE (b, m')) ^ (-(d : ℝ) - 1 / 128))
    {Kx Kl : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ} (hKl : ∀ i j, Kl i j = lam * Kx i j)
    (hKx : ∀ i j, |Kx i j - mixedKernel g (rd.selected τ i) (rd.selected τ j)| ≤
      X * meshKernel yE (meshSpacing rd.D) d i j) :
    ∀ b m m', m ≠ m' →
      |Kl (b, m) (b, m') - (⟪ξ (b, m), ξ (b, m')⟫ -
          d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
            ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) /
          (A₀ / lam * dist (yE (b, m)) (yE (b, m')) ^ d)| ≤
        lam * (Cmix + 1) * T₀ ^ 2 * dist (yE (b, m)) (yE (b, m')) ^ (-(d : ℝ) - 1 / 128) := by
  intro b m m' hmm
  obtain ⟨hX0, hX1⟩ := hX (b, m)
  have hne : rd.selected τ (b, m) ≠ rd.selected τ (b, m') := fun h =>
    hmm (Prod.ext_iff.1 (rd.selected_injective τ h)).2
  have hm := hmix0 b m m' hmm
  have hp := hKx (b, m) (b, m')
  simp only [meshKernel] at hp
  have hr0 : (meshSpacing rd.D : ℝ) ≤ dist (yE (b, m)) (yE (b, m')) := by
    rw [hyE, hyE]
    exact rd.meshSpacing_le_dist (rd.selected τ (b, m)).2 (rd.selected τ (b, m')).2
      fun h => hne (Subtype.ext h)
  have hrD : dist (yE (b, m)) (yE (b, m')) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2 := by
    rw [hyE, hyE]
    exact rd.dist_le_of_mem_unrevealed (rd.selected τ (b, m)).2 (rd.selected τ (b, m')).2
  generalize hmn : (⟪ξ (b, m), ξ (b, m')⟫ -
        d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
          ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) = mn
    at hm ⊢
  generalize hr : dist (yE (b, m)) (yE (b, m')) = r at hm hp hr0 hrD ⊢
  have hrpos : 0 < r := lt_of_lt_of_le hd₀ hr0
  have hXr := mul_inv_max_pow_le_mul_rpow (d₀ := (meshSpacing rd.D : ℝ)) (n := d)
    (Y := T₀ ^ 2) hX0 hrpos hrD (hX1.trans (one_le_pow₀ hT₀))
  have hsplit : mn / (A₀ / lam * r ^ d) = lam * (mn / (A₀ * r ^ d)) := by
    have : r ^ d ≠ 0 := pow_ne_zero _ hrpos.ne'
    have := hlam.ne'
    have := hA₀.ne'
    field_simp
  rw [hKl, hsplit, ← mul_sub, abs_mul, abs_of_pos hlam]
  have h3 := abs_sub_le (Kx (b, m) (b, m'))
    (mixedKernel g (rd.selected τ (b, m)) (rd.selected τ (b, m'))) (mn / (A₀ * r ^ d))
  calc lam * |Kx (b, m) (b, m') - mn / (A₀ * r ^ d)| ≤
        lam * (T₀ ^ 2 * r ^ (-(d : ℝ) - 1 / 128) + Cmix * T₀ ^ 2 * r ^ (-(d : ℝ) - 1 / 128)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam.le
    _ = lam * (Cmix + 1) * T₀ ^ 2 * r ^ (-(d : ℝ) - 1 / 128) := by ring

/-- **The mesh decay of a rescaled kernel between blocks.** Let `K_x` be a kernel on the
selected positions with `|K_x i j - K i j| ≤ X C i j`, where `K` is the mixed kernel of the
reference with `|K p q| ≤ P C p q` off the diagonal, `C` the mesh kernel, `0 ≤ X` and
`X Diam^{1/128} ≤ 1`. Then `|λ K_x i j| ≤ λ (P + 1) C i j` between distinct blocks. -/
theorem abs_slotKernel_le_inter {J n : ℕ} {κ : Type*}
    (τ : rd.unrevealed ≃ (Fin J × Fin (n + 1)) ⊕ κ) {g : Site d → Site d → ℝ}
    {yE : Fin J × Fin (n + 1) → Space d}
    (hyE : ∀ i, yE i = rd.unrevealedPos (rd.selected τ i))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) {P X lam : ℝ}
    (hlam : 0 < lam)
    (hX : Fin J × Fin (n + 1) →
      0 ≤ X ∧ X * (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ (1 / 128 : ℝ) ≤ 1)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    {Kx Kl : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ} (hKl : ∀ i j, Kl i j = lam * Kx i j)
    (hKx : ∀ i j, |Kx i j - mixedKernel g (rd.selected τ i) (rd.selected τ j)| ≤
      X * meshKernel yE (meshSpacing rd.D) d i j) :
    ∀ i j, i.1 ≠ j.1 → |Kl i j| ≤ lam * (P + 1) * meshKernel yE (meshSpacing rd.D) d i j := by
  intro i j hij
  obtain ⟨hX0, hX1⟩ := hX i
  have hd₀1 : (1 : ℝ) ≤ meshSpacing rd.D := by
    have : 0 < meshSpacing rd.D := by exact_mod_cast hd₀
    exact_mod_cast this
  have hXle : X ≤ 1 := by
    have h1 : 1 ≤ (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ (1 / 128 : ℝ) :=
      Real.one_le_rpow (hd₀1.trans hd₀D) (by norm_num)
    calc X = X * 1 := (mul_one _).symm
      _ ≤ X * (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ (1 / 128 : ℝ) := mul_le_mul_of_nonneg_left h1 hX0
      _ ≤ 1 := hX1
  have hCeq : meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i)
      (rd.selected τ j) = meshKernel yE (meshSpacing rd.D) d i j := by
    simp only [meshKernel, hyE]
  have hCnn : 0 ≤ meshKernel yE (meshSpacing rd.D) d i j :=
    inv_nonneg.2 (pow_nonneg (le_max_of_le_left hd₀.le) _)
  have hne : rd.selected τ i ≠ rd.selected τ j := fun h =>
    hij (congrArg Prod.fst (rd.selected_injective τ h))
  have h0 := hoff _ _ hne
  rw [hCeq] at h0
  have h1 := hKx i j
  have h2 := abs_sub_abs_le_abs_sub (Kx i j) (mixedKernel g (rd.selected τ i) (rd.selected τ j))
  have h5 : X * meshKernel yE (meshSpacing rd.D) d i j ≤
      1 * meshKernel yE (meshSpacing rd.D) d i j := mul_le_mul_of_nonneg_right hXle hCnn
  rw [hKl, abs_mul, abs_of_pos hlam, mul_assoc lam]
  exact mul_le_mul_of_nonneg_left (by linarith) hlam.le

end RevealData

end SandpileBall
