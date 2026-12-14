import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Averages of products of trigonometric polynomials

Let `Z` be a finite set of centres and, for each `z ∈ Z`, let
```
  P_z(x) = ∑_{j ∈ T_z} a_{z,j} χ_{z,j}(x)
```
be a finite linear combination of functions `χ_{z,j}` on a finite set `X`, with a distinguished
index `i₀(z) ∈ T_z` whose function is constant, `χ_{z,i₀(z)} = 1`. Let `w` be a probability
weight on `X`. Expanding the product over `Z`,
```
  ∏_{z ∈ Z} P_z(x) = ∑_{p ∈ ∏_z T_z} (∏_z a_{z,p(z)}) (∏_z χ_{z,p(z)}(x)),
```
and averaging against `w`, the choice `p = i₀` contributes `∏_z a_{z,i₀(z)}`. If the
`w`-average of every other product `∏_z χ_{z,p(z)}` has norm at most `ε`, then
```
  |∑_x w(x) ∏_z P_z(x) - ∏_z a_{z,i₀(z)}| ≤ ε ∏_z ∑_{j ∈ T_z} |a_{z,j}|.
```
Taking real parts gives an upper bound for `∑_x w(x) I(x)` whenever `I ≤ Re ∏_z P_z` pointwise.

## Main statements

* `norm_sum_mul_prod_sub_prod_le`: the bound above on the averaged product.
* `sum_mul_le_re_prod_add`: the corresponding upper bound for a real minorant `I`.
* `re_prod_ofReal_le_pow`: a product of reals in `[0, M]` over `Z` is at most `M ^ |Z|`.
-/

namespace SandpileBall

/-- **Averaged product of trigonometric polynomials.** Let `P_z = ∑_{j ∈ T_z} a_{z,j} χ_{z,j}`
for `z ∈ Z`, with `χ_{z,i₀(z)} = 1`, and let `w` be weights on `X` summing to `1`. If for every
choice `p ∈ ∏_z T_z` other than `i₀` the `w`-average of `∏_z χ_{z,p(z)}` has norm at most `ε`,
then the `w`-average of `∏_z P_z` differs from the constant term `∏_z a_{z,i₀(z)}` by at most
`ε ∏_z ∑_j |a_{z,j}|`. -/
theorem norm_sum_mul_prod_sub_prod_le {α X : Type*} [DecidableEq α] [Fintype X]
    {β : α → Type*} (Z : Finset α) (T : ∀ z, Finset (β z)) (i₀ : ∀ z, β z)
    (hi₀ : ∀ z ∈ Z, i₀ z ∈ T z) (a : ∀ z, β z → ℂ) (χ : ∀ z, β z → X → ℂ)
    (hχ₀ : ∀ z ∈ Z, ∀ x, χ z (i₀ z) x = 1)
    (w : X → ℝ) (hw1 : ∑ x, w x = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcancel : ∀ p ∈ Z.pi T, (∃ z, ∃ hz : z ∈ Z, p z hz ≠ i₀ z) →
      ‖∑ x, (w x : ℂ) * ∏ z ∈ Z.attach, χ z.1 (p z.1 z.2) x‖ ≤ ε) :
    ‖∑ x, (w x : ℂ) * ∏ z ∈ Z, (∑ j ∈ T z, a z j * χ z j x) - ∏ z ∈ Z, a z (i₀ z)‖ ≤
      ε * ∏ z ∈ Z, ∑ j ∈ T z, ‖a z j‖ := by
  classical
  set A : (∀ z ∈ Z, β z) → ℂ := fun p => ∏ z ∈ Z.attach, a z.1 (p z.1 z.2) with hA
  set S : (∀ z ∈ Z, β z) → ℂ :=
    fun p => ∑ x, (w x : ℂ) * ∏ z ∈ Z.attach, χ z.1 (p z.1 z.2) x with hS
  set p₀ : ∀ z ∈ Z, β z := fun z _ => i₀ z with hp₀
  have hp₀mem : p₀ ∈ Z.pi T := Finset.mem_pi.2 fun z hz => hi₀ z hz
  have hexpand : ∑ x, (w x : ℂ) * ∏ z ∈ Z, (∑ j ∈ T z, a z j * χ z j x) =
      ∑ p ∈ Z.pi T, A p * S p := by
    simp_rw [Finset.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, hA, hS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hS₀ : S p₀ = 1 := by
    have : ∀ x, ∏ z ∈ Z.attach, χ z.1 (p₀ z.1 z.2) x = 1 := fun x =>
      Finset.prod_eq_one fun z _ => hχ₀ z.1 z.2 x
    simp only [hS, this, mul_one]
    exact_mod_cast hw1
  have hA₀ : A p₀ = ∏ z ∈ Z, a z (i₀ z) :=
    Finset.prod_attach Z fun z => a z (i₀ z)
  rw [hexpand, ← Finset.add_sum_erase _ _ hp₀mem, hS₀, mul_one, hA₀, add_sub_cancel_left]
  calc ‖∑ p ∈ (Z.pi T).erase p₀, A p * S p‖
      ≤ ∑ p ∈ (Z.pi T).erase p₀, ‖A p‖ * ε := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        obtain ⟨hne, hpT⟩ := Finset.mem_erase.1 hp
        refine hcancel p hpT ?_
        by_contra h
        push Not at h
        exact hne (funext fun z => funext fun hz => h z hz)
    _ ≤ ∑ p ∈ Z.pi T, ‖A p‖ * ε :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ => mul_nonneg (norm_nonneg _) hε
    _ = ε * ∏ z ∈ Z, ∑ j ∈ T z, ‖a z j‖ := by
        rw [← Finset.sum_mul, mul_comm, Finset.prod_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hA, norm_prod]

/-- **Upper bound for a real minorant.** In the setting of `norm_sum_mul_prod_sub_prod_le`,
with nonnegative weights `w` summing to `1`, if `I(x) ≤ Re ∏_z P_z(x)` for every `x`, then
`∑_x w(x) I(x) ≤ Re ∏_z a_{z,i₀(z)} + ε ∏_z ∑_j |a_{z,j}|`. -/
theorem sum_mul_le_re_prod_add {α X : Type*} [DecidableEq α] [Fintype X]
    {β : α → Type*} (Z : Finset α) (T : ∀ z, Finset (β z)) (i₀ : ∀ z, β z)
    (hi₀ : ∀ z ∈ Z, i₀ z ∈ T z) (a : ∀ z, β z → ℂ) (χ : ∀ z, β z → X → ℂ)
    (hχ₀ : ∀ z ∈ Z, ∀ x, χ z (i₀ z) x = 1)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcancel : ∀ p ∈ Z.pi T, (∃ z, ∃ hz : z ∈ Z, p z hz ≠ i₀ z) →
      ‖∑ x, (w x : ℂ) * ∏ z ∈ Z.attach, χ z.1 (p z.1 z.2) x‖ ≤ ε)
    (I : X → ℝ) (hI : ∀ x, I x ≤ (∏ z ∈ Z, ∑ j ∈ T z, a z j * χ z j x).re) :
    ∑ x, w x * I x ≤ (∏ z ∈ Z, a z (i₀ z)).re + ε * ∏ z ∈ Z, ∑ j ∈ T z, ‖a z j‖ := by
  set D : ℂ := ∑ x, (w x : ℂ) * ∏ z ∈ Z, (∑ j ∈ T z, a z j * χ z j x) -
    ∏ z ∈ Z, a z (i₀ z) with hD
  have hnorm : ‖D‖ ≤ ε * ∏ z ∈ Z, ∑ j ∈ T z, ‖a z j‖ :=
    norm_sum_mul_prod_sub_prod_le Z T i₀ hi₀ a χ hχ₀ w hw1 hε hcancel
  have hre : ∑ x, w x * I x ≤ (∑ x, (w x : ℂ) * ∏ z ∈ Z, (∑ j ∈ T z, a z j * χ z j x)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hI x) (hw x)
  have hsplit : ∑ x, (w x : ℂ) * ∏ z ∈ Z, (∑ j ∈ T z, a z j * χ z j x) =
      ∏ z ∈ Z, a z (i₀ z) + D := by
    rw [hD, add_sub_cancel]
  rw [hsplit, Complex.add_re] at hre
  linarith [Complex.re_le_norm D]

/-- **Bound on a real constant term.** If `c_z = m_z` with `0 ≤ m_z ≤ M` real for every `z ∈ Z`,
then `Re ∏_{z ∈ Z} c_z ≤ M ^ |Z|`. -/
theorem re_prod_ofReal_le_pow {α : Type*} (Z : Finset α) (c : α → ℂ) (m : α → ℝ) {M : ℝ}
    (hcm : ∀ z ∈ Z, c z = m z) (hm0 : ∀ z ∈ Z, 0 ≤ m z) (hmM : ∀ z ∈ Z, m z ≤ M) :
    (∏ z ∈ Z, c z).re ≤ M ^ Z.card := by
  rw [Finset.prod_congr rfl hcm, ← Complex.ofReal_prod, Complex.ofReal_re]
  calc ∏ z ∈ Z, m z ≤ ∏ _z ∈ Z, M := Finset.prod_le_prod₀ hm0 hmM
    _ = M ^ Z.card := Finset.prod_const M

end SandpileBall
