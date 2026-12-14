import SandpilePercolationBall.Probability.MixedCancellation

/-!
# Conditioning outside the selected bits

Let `x : ι → Bool` be independent Bernoulli bits with parameter `p`, and split the bits into
*selected* bits, indexed by blocks and colours `Fin J × Fin k`, and the remaining bits, indexed
by `κ`. Encode the selected bits as *flips* `X b c` of a reference configuration `x₀`: the bit
`(b, c)` takes the value `xor (x₀ (b, c)) (X b c)`. Under the Bernoulli law, `X b c` is a
Bernoulli bit with parameter `p` if the reference bit is `0` and `1 - p` if it is `1`.

If the characteristic function of a phase `Φ` is bounded by `B` in the flips of the selected
bits, for every value of the remaining bits, then it is bounded by `B` (averaging over the
remaining bits). This turns a bound from `norm_expect_exp_le_of_mixed`, valid under every
conditioning outside the selected blocks, into a bound on the full Bernoulli sum.

## Main statements

* `SandpileBall.flipConfig`: the configuration with given flips of the selected bits and given
  remaining bits.
* `SandpileBall.norm_sum_bitWeight_exp_le_of_forall_blockExpect`: the averaging bound.
-/

namespace SandpileBall

open Finset Complex

variable {ι κ : Type*} {J k : ℕ}

/-- The configuration whose selected bit `(b, c)` is the reference bit flipped by `X b c` and
whose remaining bits are given by `v`. -/
def flipConfig (σ : ι ≃ (Fin J × Fin k) ⊕ κ) (x₀ : ι → Bool) (X : Fin J → Fin k → Bool)
    (v : κ → Bool) : ι → Bool :=
  fun i => Sum.elim (fun bc => xor (x₀ i) (X bc.1 bc.2)) v (σ i)

/-- Flips of the selected bits together with the remaining bits parametrize all
configurations. -/
def flipConfigEquiv (σ : ι ≃ (Fin J × Fin k) ⊕ κ) (x₀ : ι → Bool) :
    (Fin J → Fin k → Bool) × (κ → Bool) ≃ (ι → Bool) where
  toFun y := flipConfig σ x₀ y.1 y.2
  invFun x := (fun b c => xor (x₀ (σ.symm (.inl (b, c)))) (x (σ.symm (.inl (b, c)))),
    fun j => x (σ.symm (.inr j)))
  left_inv y := by
    ext <;> simp [flipConfig]
  right_inv x := by
    funext i
    simp only [flipConfig]
    rcases h : σ i with bc | j
    · rw [← σ.symm_apply_apply i, h]
      simp
    · rw [← σ.symm_apply_apply i, h]
      simp

/-- The weight of a flipped bit. -/
theorem bitWeight_xor (p : ℝ) (r x : Bool) :
    bitWeight p (xor r x) = bitWeight (if r then 1 - p else p) x := by
  cases r <;> cases x <;> simp

/-- **Conditioning outside the selected bits.** If, for every value `v` of the remaining bits,
the expectation over the flips of the selected bits of `e^{iΦ}` has modulus at most `B`, then
so does the expectation of `e^{iΦ}` under independent Bernoulli bits with parameter `p`. -/
theorem norm_sum_bitWeight_exp_le_of_forall_blockExpect [Fintype ι] [DecidableEq ι] {p B : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (σ : ι ≃ (Fin J × Fin k) ⊕ κ) (x₀ : ι → Bool) (Φ : (ι → Bool) → ℝ)
    (h : ∀ v : κ → Bool, ‖blockExpect (fun b c => if x₀ (σ.symm (.inl (b, c))) then 1 - p else p)
      (fun X => exp (Φ (flipConfig σ x₀ X v) * I))‖ ≤ B) :
    ‖∑ x : ι → Bool, ((∏ i, bitWeight p (x i) : ℝ) : ℂ) * exp (Φ x * I)‖ ≤ B := by
  classical
  have : Fintype κ := Fintype.ofInjective (fun j => σ.symm (.inr j))
    fun _ _ h => Sum.inr_injective (σ.symm.injective h)
  set pr : Fin J → Fin k → ℝ := fun b c => if x₀ (σ.symm (.inl (b, c))) then 1 - p else p
    with hpr
  have hw : ∀ (X : Fin J → Fin k → Bool) (v : κ → Bool),
      ∏ i, bitWeight p (flipConfig σ x₀ X v i) =
        (∏ j, bitWeight p (v j)) * ∏ b, ∏ c, bitWeight (pr b c) (X b c) := by
    intro X v
    rw [← σ.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type, mul_comm]
    congr 1
    · refine prod_congr rfl fun j _ => ?_
      simp [flipConfig]
    · refine prod_congr rfl fun b _ => prod_congr rfl fun c _ => ?_
      simp [flipConfig, hpr, bitWeight_xor]
  have hsum : ∑ x : ι → Bool, ((∏ i, bitWeight p (x i) : ℝ) : ℂ) * exp (Φ x * I) =
      ∑ v : κ → Bool, ((∏ j, bitWeight p (v j) : ℝ) : ℂ) *
        blockExpect pr (fun X => exp (Φ (flipConfig σ x₀ X v) * I)) := by
    rw [← (flipConfigEquiv σ x₀).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [blockExpect, mul_sum]
    refine sum_congr rfl fun X _ => ?_
    simp only [flipConfigEquiv, Equiv.coe_fn_mk]
    rw [hw]
    push_cast
    ring
  have hv₀ : ∀ v : κ → Bool, 0 ≤ ∏ j, bitWeight p (v j) :=
    prod_bitWeight_nonneg (fun _ => hp₀) fun _ => hp₁
  calc _ = ‖∑ v : κ → Bool, ((∏ j, bitWeight p (v j) : ℝ) : ℂ) *
        blockExpect pr (fun X => exp (Φ (flipConfig σ x₀ X v) * I))‖ := by rw [hsum]
    _ ≤ ∑ v : κ → Bool, (∏ j, bitWeight p (v j)) * B := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv₀ v)]
        exact mul_le_mul_of_nonneg_left (h v) (hv₀ v)
    _ = B := by
        rw [← sum_mul, sum_prod_bitWeight (fun _ : κ => p), one_mul]

end SandpileBall
