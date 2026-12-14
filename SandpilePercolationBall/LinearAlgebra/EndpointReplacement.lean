import Mathlib.Analysis.Complex.Exponential
import SandpilePercolationBall.LinearAlgebra.BlockWalks

/-!
# Relative perturbation of walk terms

If every factor of a product is perturbed with relative error at most `ε`,
`|x'ⱼ - xⱼ| ≤ ε |xⱼ|`, then the product is perturbed with relative error at most
`(1 + ε) ^ k - 1`, `k` the number of factors, and `(1 + ε) ^ k - 1 ≤ e^{kε} - 1 ≤ 2 k ε` when
`k ε ≤ 1`.

The walk term `(-1)ⁿ E (w 0) (w n) ∏ₘ a (w m) ∏ₘ K (w m) (w (m + 1))` of a sequence
`(w 0, …, w n)` is a product of `2 n + 2` factors: the endpoint factor, the `n + 1` diagonal
entries and the `n` kernel entries along the walk. If the diagonal entries and the kernel entries
along the walk are perturbed with relative error at most `ε` and the endpoint factor with relative
error at most `η`, the term is perturbed with relative error at most
`(1 + η) (1 + ε) ^ (2 n + 1) - 1`; for `η = ε` this is `(1 + ε) ^ (2 n + 2) - 1`.

In the replacement of endpoints the new term is the sum
`(-1)ⁿ F' (w 0) (w n) P'_w + (-1)ⁿ G (w 0) (w n) P_w` of a term with perturbed weights
`P'_w` (built from `a'`, `K'`) and perturbed endpoint factor `F'`, and of a term with the original
weights `P_w` (built from `a`, `K`), and it is compared with the reference term
`(-1)ⁿ E (w 0) (w n) P_w`. If `F'` has relative error at most `ε` with respect to `F`,
`|F| ≤ κ |E|` and the endpoint error `F + G - E` is at most `η |E|`, the relative error of the new
term is at most `κ ((1 + ε) ^ (2 n + 2) - 1) + η`.

## Main statements

* `SandpileBall.abs_prod_sub_prod_le_of_rel`, `SandpileBall.abs_prod_sub_prod_le_pow`: relative
  perturbation of finite products.
* `SandpileBall.one_add_pow_sub_one_le`: `(1 + ε) ^ k - 1 ≤ 2 k ε` for `0 ≤ ε` and `k ε ≤ 1`.
* `SandpileBall.abs_sub_le_div_mul_abs`: an absolute error `α` at a value of magnitude at least
  `β > 0` is a relative error `α / β`.
* `SandpileBall.abs_endpointWalkTerm_sub_le`, `SandpileBall.abs_endpointWalkTerm_sub_le_pow`:
  relative perturbation of a walk term.
* `SandpileBall.abs_endpointWalkTerm_add_sub_le`: relative perturbation of a walk term under the
  replacement of endpoints.
* `SandpileBall.sum_abs_mul_le_of_rel`: the off-diagonal row sums of the perturbed data.
-/

open Finset

namespace SandpileBall

section Products

/-- A value with relative error at most `ε` with respect to `x` has absolute value at most
`(1 + ε) |x|`. -/
lemma abs_le_one_add_mul_of_rel {x x' ε : ℝ} (h : |x' - x| ≤ ε * |x|) :
    |x'| ≤ (1 + ε) * |x| := by
  have := abs_sub_abs_le_abs_sub x' x
  linarith

/-- **Two factors.** If `|x' - x| ≤ α |x|` and `|y' - y| ≤ β |y|` with `α ≥ 0`, then
`|x' y' - x y| ≤ ((1 + α) (1 + β) - 1) |x y|`. -/
theorem abs_mul_sub_mul_le_of_rel {x x' y y' α β : ℝ} (hα : 0 ≤ α)
    (hx : |x' - x| ≤ α * |x|) (hy : |y' - y| ≤ β * |y|) :
    |x' * y' - x * y| ≤ ((1 + α) * (1 + β) - 1) * |x * y| := by
  have hy' := abs_le_one_add_mul_of_rel hy
  calc |x' * y' - x * y| = |(x' - x) * y' + x * (y' - y)| := by congr 1; ring
    _ ≤ |x' - x| * |y'| + |x| * |y' - y| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ α * |x| * ((1 + β) * |y|) + |x| * (β * |y|) :=
        add_le_add (mul_le_mul hx hy' (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = ((1 + α) * (1 + β) - 1) * |x * y| := by
        rw [abs_mul]
        ring

/-- **Relative perturbation of a product.** If `|x' j - x j| ≤ ε j |x j|` with `ε j ≥ 0` for
`j ∈ s`, then `|∏ x' - ∏ x| ≤ (∏ (1 + ε j) - 1) |∏ x|`. -/
theorem abs_prod_sub_prod_le_of_rel {ι : Type*} (s : Finset ι) {x x' ε : ι → ℝ}
    (hε : ∀ j ∈ s, 0 ≤ ε j) (h : ∀ j ∈ s, |x' j - x j| ≤ ε j * |x j|) :
    |∏ j ∈ s, x' j - ∏ j ∈ s, x j| ≤ (∏ j ∈ s, (1 + ε j) - 1) * |∏ j ∈ s, x j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [prod_insert hb, prod_insert hb, prod_insert hb]
    have ih' := ih (fun j hj => hε j (mem_insert_of_mem hj))
      fun j hj => h j (mem_insert_of_mem hj)
    calc _ ≤ _ := abs_mul_sub_mul_le_of_rel (hε b (mem_insert_self b s))
          (h b (mem_insert_self b s)) ih'
      _ = _ := by ring

/-- **Relative perturbation of a product, constant relative error.** If
`|x' j - x j| ≤ ε |x j|` with `ε ≥ 0` for `j ∈ s`, then
`|∏ x' - ∏ x| ≤ ((1 + ε) ^ #s - 1) |∏ x|`. -/
theorem abs_prod_sub_prod_le_pow {ι : Type*} (s : Finset ι) {x x' : ι → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ j ∈ s, |x' j - x j| ≤ ε * |x j|) :
    |∏ j ∈ s, x' j - ∏ j ∈ s, x j| ≤ ((1 + ε) ^ #s - 1) * |∏ j ∈ s, x j| := by
  have := abs_prod_sub_prod_le_of_rel s (ε := fun _ => ε) (fun _ _ => hε) h
  rwa [prod_const] at this

/-- `(1 + ε) ^ k - 1 ≤ e^{kε} - 1` for `ε ≥ 0`. -/
theorem one_add_pow_sub_one_le_exp {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    (1 + ε) ^ k - 1 ≤ Real.exp (k * ε) - 1 := by
  have h1 : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have := pow_le_pow_left₀ (by linarith) h1 k
  rw [Real.exp_nat_mul]
  linarith

/-- `(1 + ε) ^ k - 1 ≤ 2 k ε` for `ε ≥ 0` and `k ε ≤ 1`. -/
theorem one_add_pow_sub_one_le {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : k * ε ≤ 1) :
    (1 + ε) ^ k - 1 ≤ 2 * k * ε := by
  have hkε : 0 ≤ (k : ℝ) * ε := by positivity
  have h := Real.abs_exp_sub_one_le (x := k * ε) (by rwa [abs_of_nonneg hkε])
  rw [abs_of_nonneg hkε] at h
  have := one_add_pow_sub_one_le_exp hε k
  linarith [le_abs_self (Real.exp (k * ε) - 1)]

/-- **Absolute and relative errors.** If `|x' - x| ≤ α` and `β ≤ |x|` with `β > 0`, then
`|x' - x| ≤ (α / β) |x|`. -/
theorem abs_sub_le_div_mul_abs {x x' α β : ℝ} (hβ : 0 < β) (h : |x' - x| ≤ α)
    (hx : β ≤ |x|) : |x' - x| ≤ α / β * |x| := by
  have hα : 0 ≤ α := (abs_nonneg _).trans h
  calc |x' - x| ≤ α := h
    _ = α / β * β := (div_mul_cancel₀ α hβ.ne').symm
    _ ≤ α / β * |x| := mul_le_mul_of_nonneg_left hx (by positivity)

/-- **Additive error.** If `|x' - x| ≤ ε |x|` and `|e| ≤ η |x|`, then
`|x' + e - x| ≤ (ε + η) |x|`. -/
theorem abs_add_sub_le_of_rel {x x' e ε η : ℝ} (hx : |x' - x| ≤ ε * |x|) (he : |e| ≤ η * |x|) :
    |x' + e - x| ≤ (ε + η) * |x| := by
  calc |x' + e - x| = |(x' - x) + e| := by congr 1; ring
    _ ≤ |x' - x| + |e| := abs_add_le _ _
    _ ≤ (ε + η) * |x| := by linarith

end Products

section Walks

variable {ι : Type*}

/-- The absolute value of a walk term is the absolute value of its endpoint factor times the
absolute value of its weight. -/
lemma abs_endpointWalkTerm_eq (a : ι → ℝ) (K E : ι → ι → ℝ) {n : ℕ} (w : Fin (n + 1) → ι) :
    |endpointWalkTerm a K E w| = |E (w 0) (w (Fin.last n))| * |walkWeight a K w| := by
  rw [endpointWalkTerm, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Relative perturbation of a walk weight.** If the diagonal entries `a (w m)` and the kernel
entries `K (w m) (w (m + 1))` along `(w 0, …, w n)` are perturbed with relative error at most
`ε ≥ 0`, the weight is perturbed with relative error at most `(1 + ε) ^ (2 n + 1) - 1`. -/
theorem abs_walkWeight_sub_le {a a' : ι → ℝ} {K K' : ι → ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {n : ℕ} (w : Fin (n + 1) → ι) (ha : ∀ m, |a' (w m) - a (w m)| ≤ ε * |a (w m)|)
    (hK : ∀ m : Fin n, |K' (w m.castSucc) (w m.succ) - K (w m.castSucc) (w m.succ)| ≤
      ε * |K (w m.castSucc) (w m.succ)|) :
    |walkWeight a' K' w - walkWeight a K w| ≤
      ((1 + ε) ^ (2 * n + 1) - 1) * |walkWeight a K w| := by
  have hA := abs_prod_sub_prod_le_pow univ (x := fun m => a (w m)) (x' := fun m => a' (w m)) hε
    fun m _ => ha m
  have hK' := abs_prod_sub_prod_le_pow univ (x := fun m : Fin n => K (w m.castSucc) (w m.succ))
    (x' := fun m : Fin n => K' (w m.castSucc) (w m.succ)) hε fun m _ => hK m
  simp only [card_univ, Fintype.card_fin] at hA hK'
  have h1 : (1 : ℝ) ≤ 1 + ε := by linarith
  rw [walkWeight, walkWeight]
  calc _ ≤ _ := abs_mul_sub_mul_le_of_rel (sub_nonneg.2 (one_le_pow₀ h1)) hA hK'
    _ = _ := by ring

/-- **Relative perturbation of a walk term.** If the diagonal entries and the kernel entries
along `(w 0, …, w n)` are perturbed with relative error at most `ε ≥ 0` and the endpoint factor
with relative error at most `η ≥ 0`, the walk term is perturbed with relative error at most
`(1 + η) (1 + ε) ^ (2 n + 1) - 1`. -/
theorem abs_endpointWalkTerm_sub_le {a a' : ι → ℝ} {K K' E E' : ι → ι → ℝ} {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) {n : ℕ} (w : Fin (n + 1) → ι)
    (ha : ∀ m, |a' (w m) - a (w m)| ≤ ε * |a (w m)|)
    (hK : ∀ m : Fin n, |K' (w m.castSucc) (w m.succ) - K (w m.castSucc) (w m.succ)| ≤
      ε * |K (w m.castSucc) (w m.succ)|)
    (hE : |E' (w 0) (w (Fin.last n)) - E (w 0) (w (Fin.last n))| ≤
      η * |E (w 0) (w (Fin.last n))|) :
    |endpointWalkTerm a' K' E' w - endpointWalkTerm a K E w| ≤
      ((1 + η) * (1 + ε) ^ (2 * n + 1) - 1) * |endpointWalkTerm a K E w| := by
  have hW := abs_walkWeight_sub_le hε w ha hK
  have h := abs_mul_sub_mul_le_of_rel hη hE hW
  have e : endpointWalkTerm a' K' E' w - endpointWalkTerm a K E w = (-1) ^ n *
      (E' (w 0) (w (Fin.last n)) * walkWeight a' K' w -
        E (w 0) (w (Fin.last n)) * walkWeight a K w) := by
    simp only [endpointWalkTerm]
    ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_endpointWalkTerm_eq,
    ← abs_mul]
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **Relative perturbation of a walk term, one relative error.** If the diagonal entries, the
kernel entries along `(w 0, …, w n)` and the endpoint factor are perturbed with relative error at
most `ε ≥ 0`, the walk term, a product of `2 n + 2` factors, is perturbed with relative error at
most `(1 + ε) ^ (2 n + 2) - 1`. -/
theorem abs_endpointWalkTerm_sub_le_pow {a a' : ι → ℝ} {K K' E E' : ι → ι → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {n : ℕ} (w : Fin (n + 1) → ι)
    (ha : ∀ m, |a' (w m) - a (w m)| ≤ ε * |a (w m)|)
    (hK : ∀ m : Fin n, |K' (w m.castSucc) (w m.succ) - K (w m.castSucc) (w m.succ)| ≤
      ε * |K (w m.castSucc) (w m.succ)|)
    (hE : |E' (w 0) (w (Fin.last n)) - E (w 0) (w (Fin.last n))| ≤
      ε * |E (w 0) (w (Fin.last n))|) :
    |endpointWalkTerm a' K' E' w - endpointWalkTerm a K E w| ≤
      ((1 + ε) ^ (2 * n + 2) - 1) * |endpointWalkTerm a K E w| := by
  calc _ ≤ _ := abs_endpointWalkTerm_sub_le hε hε w ha hK hE
    _ = _ := by ring

/-- **Replacement of endpoints in a walk term.** Let the diagonal entries and the kernel entries
along `(w 0, …, w n)` be perturbed (`a'`, `K'`) with relative error at most `ε ≥ 0`, and at the
endpoints `i = w 0`, `j = w n` let `|F' i j - F i j| ≤ ε |F i j|`, `|F i j| ≤ κ |E i j|` and
`|F i j + G i j - E i j| ≤ η |E i j|`. Then the new term
`(-1)ⁿ F' i j P'_w + (-1)ⁿ G i j P_w` differs from the reference term `(-1)ⁿ E i j P_w` by at most
`κ ((1 + ε) ^ (2 n + 2) - 1) + η` times the reference term in absolute value. -/
theorem abs_endpointWalkTerm_add_sub_le {a a' : ι → ℝ} {K K' E F F' G : ι → ι → ℝ}
    {ε η κ : ℝ} (hε : 0 ≤ ε) {n : ℕ} (w : Fin (n + 1) → ι)
    (ha : ∀ m, |a' (w m) - a (w m)| ≤ ε * |a (w m)|)
    (hK : ∀ m : Fin n, |K' (w m.castSucc) (w m.succ) - K (w m.castSucc) (w m.succ)| ≤
      ε * |K (w m.castSucc) (w m.succ)|)
    (hF : |F' (w 0) (w (Fin.last n)) - F (w 0) (w (Fin.last n))| ≤
      ε * |F (w 0) (w (Fin.last n))|)
    (hFE : |F (w 0) (w (Fin.last n))| ≤ κ * |E (w 0) (w (Fin.last n))|)
    (hG : |F (w 0) (w (Fin.last n)) + G (w 0) (w (Fin.last n)) - E (w 0) (w (Fin.last n))| ≤
      η * |E (w 0) (w (Fin.last n))|) :
    |endpointWalkTerm a' K' F' w + endpointWalkTerm a K G w - endpointWalkTerm a K E w| ≤
      (κ * ((1 + ε) ^ (2 * n + 2) - 1) + η) * |endpointWalkTerm a K E w| := by
  set r := (1 + ε) ^ (2 * n + 2) - 1 with hr
  have hr₀ : 0 ≤ r := sub_nonneg.2 (one_le_pow₀ (by linarith))
  have h₁ := abs_endpointWalkTerm_sub_le_pow (E := F) (E' := F') hε w ha hK hF
  have e : endpointWalkTerm a' K' F' w + endpointWalkTerm a K G w - endpointWalkTerm a K E w =
      (endpointWalkTerm a' K' F' w - endpointWalkTerm a K F w) +
        (-1) ^ n * ((F (w 0) (w (Fin.last n)) + G (w 0) (w (Fin.last n)) -
          E (w 0) (w (Fin.last n))) * walkWeight a K w) := by
    simp only [endpointWalkTerm]
    ring
  have hW := abs_nonneg (walkWeight a K w)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
  rw [abs_endpointWalkTerm_eq] at h₁ ⊢
  calc _ ≤ r * (|F (w 0) (w (Fin.last n))| * |walkWeight a K w|) +
        η * |E (w 0) (w (Fin.last n))| * |walkWeight a K w| :=
        add_le_add h₁ (mul_le_mul_of_nonneg_right hG hW)
    _ ≤ r * (κ * |E (w 0) (w (Fin.last n))| * |walkWeight a K w|) +
        η * |E (w 0) (w (Fin.last n))| * |walkWeight a K w| := by
        gcongr
    _ = _ := by ring

variable [Fintype ι] [DecidableEq ι]

/-- **Row sums of the perturbed data.** If `|a' i - a i| ≤ ε |a i|` and
`|K' i j - K i j| ≤ ε |K i j|` for `j ≠ i`, then the off-diagonal row sums of `diag a' · K'` are
at most `(1 + ε) ^ 2` times those of `diag a · K`. -/
theorem sum_abs_mul_le_of_rel {a a' : ι → ℝ} {K K' : ι → ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ i, |a' i - a i| ≤ ε * |a i|)
    (hK : ∀ i j, i ≠ j → |K' i j - K i j| ≤ ε * |K i j|) (i : ι) :
    ∑ j ∈ univ.erase i, |a' i * K' i j| ≤ (1 + ε) ^ 2 * ∑ j ∈ univ.erase i, |a i * K i j| := by
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h₁ := abs_le_one_add_mul_of_rel (ha i)
  have h₂ := abs_le_one_add_mul_of_rel (hK i j (ne_of_mem_erase hj).symm)
  rw [abs_mul, abs_mul]
  calc |a' i| * |K' i j| ≤ (1 + ε) * |a i| * ((1 + ε) * |K i j|) :=
        mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    _ = (1 + ε) ^ 2 * (|a i| * |K i j|) := by ring

end Walks

end SandpileBall
