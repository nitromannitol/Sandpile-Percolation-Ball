import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Fin

/-!
# Twins and iterated Cauchy–Schwarz for exponential sums

Let `y = (y₀, …, y_{n-1})` and `z` be independent random variables taking finitely many values,
with laws given by explicit weights, and let `Ψ(y, z)` be a real phase. Replacing the coordinates
of `y` one at a time by independent copies (*twins*) and applying the Cauchy–Schwarz inequality
at each step gives the van der Corput–Gowers bound
`|E e^{iΨ}| ^ 2 ^ n ≤ E_{y, y'} |E_z exp (i Δ₀ ⋯ Δ_{n-1} Ψ (y, y', z))|`,
where `Δ_c` replaces the phase by its difference between `y_c` and its twin `y'_c`.

We define the iterated twin difference `twinDiff n Ψ y y' z` by recursion on `n`, prove the
inequality, and compute the iterated difference of a product `(∏ c, f c (y c)) * g z`: it is
`(∏ c, (f c (y c) - f c (y' c))) * g z`. Iterated differences are additive, so this computes
them for every polynomial in the coordinates of `y`.

## Main statements

* `SandpileBall.twinDiff`: the iterated twin difference of a phase.
* `SandpileBall.norm_sum_mul_sum_sq_le`: one Cauchy–Schwarz step with twins.
* `SandpileBall.norm_expect_exp_pow_le_twinDiff`: the iterated inequality.
* `SandpileBall.twinDiff_sum`, `SandpileBall.twinDiff_prod_mul`: iterated differences of sums
  and of products.
-/

namespace SandpileBall

open Finset Complex

variable {V W : Type*}

/-- The iterated twin difference of a phase `Ψ : (Fin n → V) → W → ℝ`: the phase is differenced
in each coordinate `y c` against its twin `y' c`, so that
`twinDiff n Ψ y y' z = ∑_{T ⊆ Fin n} (-1) ^ #T Ψ (y with the coordinates in T replaced by y') z`.
It is defined by recursion on `n`, differencing the first coordinate first. -/
noncomputable def twinDiff : (n : ℕ) → ((Fin n → V) → W → ℝ) → (Fin n → V) → (Fin n → V) → W → ℝ
  | 0, Ψ, y, _, z => Ψ y z
  | n + 1, Ψ, y, y', z =>
    twinDiff n (fun t w => Ψ (Fin.cons (y 0) t) w - Ψ (Fin.cons (y' 0) t) w)
      (Fin.tail y) (Fin.tail y') z

@[simp]
theorem twinDiff_zero (Ψ : (Fin 0 → V) → W → ℝ) (y y' : Fin 0 → V) (z : W) :
    twinDiff 0 Ψ y y' z = Ψ y z :=
  rfl

theorem twinDiff_succ (n : ℕ) (Ψ : (Fin (n + 1) → V) → W → ℝ) (y y' : Fin (n + 1) → V) (z : W) :
    twinDiff (n + 1) Ψ y y' z =
      twinDiff n (fun t w => Ψ (Fin.cons (y 0) t) w - Ψ (Fin.cons (y' 0) t) w)
        (Fin.tail y) (Fin.tail y') z :=
  rfl

/-- Iterated twin differences are additive. -/
theorem twinDiff_sum {ι : Type*} (s : Finset ι) :
    ∀ (n : ℕ) (Ψ : ι → (Fin n → V) → W → ℝ) (y y' : Fin n → V) (z : W),
      twinDiff n (fun y z => ∑ i ∈ s, Ψ i y z) y y' z = ∑ i ∈ s, twinDiff n (Ψ i) y y' z
  | 0, _, _, _, _ => rfl
  | n + 1, Ψ, y, y', z => by
    simp only [twinDiff_succ, ← sum_sub_distrib]
    exact twinDiff_sum s n _ _ _ z

/-- The iterated twin difference of a product of functions of the separate coordinates. -/
theorem twinDiff_prod_mul :
    ∀ (n : ℕ) (f : Fin n → V → ℝ) (g : W → ℝ) (y y' : Fin n → V) (z : W),
      twinDiff n (fun y z => (∏ c, f c (y c)) * g z) y y' z =
        (∏ c, (f c (y c) - f c (y' c))) * g z
  | 0, _, _, _, _, _ => by simp
  | n + 1, f, g, y, y', z => by
    rw [twinDiff_succ]
    have hfun : (fun (t : Fin n → V) (w : W) =>
        (∏ c, f c ((Fin.cons (y 0) t : Fin (n + 1) → V) c)) * g w -
          (∏ c, f c ((Fin.cons (y' 0) t : Fin (n + 1) → V) c)) * g w) =
        fun t w => (∏ c : Fin n, f c.succ (t c)) * ((f 0 (y 0) - f 0 (y' 0)) * g w) := by
      funext t w
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hfun, twinDiff_prod_mul n, Fin.prod_univ_succ (fun c => f c (y c) - f c (y' c))]
    simp only [Fin.tail]
    ring

/-- **One Cauchy–Schwarz step with twins.** For nonnegative weights `μ` and `ν`, `ν` of total
mass one, `‖E_ν E_μ g‖² ≤ E_{μ ⊗ μ} ‖E_ν g(x, ·) conj (g (x', ·))‖`. -/
theorem norm_sum_mul_sum_sq_le {α β : Type*} [Fintype α] [Fintype β] (μ : α → ℝ) (ν : β → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hν₁ : ∑ y, ν y = 1) (g : α → β → ℂ) :
    ‖∑ y, (ν y : ℂ) * ∑ x, (μ x : ℂ) * g x y‖ ^ 2 ≤
      ∑ x, ∑ x', μ x * μ x' * ‖∑ y, (ν y : ℂ) * (g x y * (starRingEnd ℂ) (g x' y))‖ := by
  set G : β → ℂ := fun y => ∑ x, (μ x : ℂ) * g x y with hG
  have h₁ : ‖∑ y, (ν y : ℂ) * G y‖ ≤ ∑ y, ν y * ‖G y‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun y _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν y)]
  have h₂ : (∑ y, ν y * ‖G y‖) ^ 2 ≤ ∑ y, ν y * ‖G y‖ ^ 2 :=
    Real.pow_arith_mean_le_arith_mean_pow univ ν _ (fun y _ => hν y) hν₁
      (fun y _ => norm_nonneg _) 2
  have h₃ : ((∑ y, ν y * ‖G y‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ x', ((μ x * μ x' : ℝ) : ℂ) *
        ∑ y, (ν y : ℂ) * (g x y * (starRingEnd ℂ) (g x' y)) := by
    push_cast
    simp_rw [← Complex.mul_conj', hG, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum,
      mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => sum_congr rfl fun y _ => ?_
    ring
  have h₄ : 0 ≤ ∑ y, ν y * ‖G y‖ ^ 2 :=
    sum_nonneg fun y _ => mul_nonneg (hν y) (sq_nonneg _)
  calc ‖∑ y, (ν y : ℂ) * G y‖ ^ 2 ≤ (∑ y, ν y * ‖G y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    _ ≤ ∑ y, ν y * ‖G y‖ ^ 2 := h₂
    _ = ‖((∑ y, ν y * ‖G y‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h₄]
    _ ≤ _ := by
        rw [h₃]
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun x' _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hμ x) (hμ x'))]

/-- A sum over tuples of length `n + 1`, split into the first entry and the remaining tuple. -/
theorem sum_pi_fin_succ {M : Type*} [AddCommMonoid M] [Fintype V] {n : ℕ}
    (F : (Fin (n + 1) → V) → M) :
    ∑ y, F y = ∑ a, ∑ t : Fin n → V, F (Fin.cons a t) := by
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Product weights on tuples have total mass one when each factor has. -/
theorem sum_prod_pi_eq_one [Fintype V] {n : ℕ} (μ : Fin n → V → ℝ) (hμ₁ : ∀ c, ∑ v, μ c v = 1) :
    ∑ y : Fin n → V, ∏ c, μ c (y c) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hμ₁]

/-- `exp (x i) * conj (exp (x' i)) = exp ((x - x') i)` for real `x`, `x'`. -/
theorem exp_mul_I_mul_conj (x x' : ℝ) :
    exp (x * I) * (starRingEnd ℂ) (exp (x' * I)) = exp (((x - x' : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Iterated Cauchy–Schwarz with twins.** For independent `y = (y₀, …, y_{n-1})` and `z` with
laws given by nonnegative weights of total mass one,
`‖E e^{iΨ(y, z)}‖ ^ 2 ^ n ≤ E_{y, y'} ‖E_z exp (i twinDiff n Ψ y y' z)‖`,
where `y'` is an independent copy of `y`. -/
theorem norm_expect_exp_pow_le_twinDiff [Fintype V] [Fintype W] (ν : W → ℝ)
    (hν : ∀ z, 0 ≤ ν z) (hν₁ : ∑ z, ν z = 1) :
    ∀ (n : ℕ) (μ : Fin n → V → ℝ), (∀ c v, 0 ≤ μ c v) → (∀ c, ∑ v, μ c v = 1) →
      ∀ Ψ : (Fin n → V) → W → ℝ,
      ‖∑ y : Fin n → V, ((∏ c, μ c (y c) : ℝ) : ℂ) * ∑ z, (ν z : ℂ) * exp (Ψ y z * I)‖ ^ 2 ^ n ≤
        ∑ y : Fin n → V, ∑ y' : Fin n → V, (∏ c, μ c (y c)) * (∏ c, μ c (y' c)) *
          ‖∑ z, (ν z : ℂ) * exp (twinDiff n Ψ y y' z * I)‖
  | 0, μ, _, _, Ψ => by simp
  | n + 1, μ, hμ, hμ₁, Ψ => by
    set μ' : (Fin n → V) → ℝ := fun t => ∏ c, μ c.succ (t c) with hμ'
    have hμ'0 : ∀ t, 0 ≤ μ' t := fun t => prod_nonneg fun c _ => hμ _ _
    have hμ'1 : ∑ t, μ' t = 1 := sum_prod_pi_eq_one _ fun c => hμ₁ c.succ
    have hprod : ∀ (a : V) (t : Fin n → V),
        ∏ c, μ c ((Fin.cons a t : Fin (n + 1) → V) c) = μ 0 a * μ' t := by
      intro a t
      simp [Fin.prod_univ_succ, hμ']
    -- the twin-differenced phase in the first coordinate
    set Ψ' : V → V → (Fin n → V) → W → ℝ :=
      fun a a' t w => Ψ (Fin.cons a t) w - Ψ (Fin.cons a' t) w with hΨ'
    set X : V → V → ℝ := fun a a' =>
      ‖∑ t : Fin n → V, ((μ' t : ℝ) : ℂ) * ∑ z, (ν z : ℂ) * exp (Ψ' a a' t z * I)‖ with hX
    -- one Cauchy–Schwarz step in the first coordinate
    have hstep : ‖∑ y : Fin (n + 1) → V, ((∏ c, μ c (y c) : ℝ) : ℂ) *
        ∑ z, (ν z : ℂ) * exp (Ψ y z * I)‖ ^ 2 ≤ ∑ a, ∑ a', μ 0 a * μ 0 a' * X a a' := by
      have hcs := norm_sum_mul_sum_sq_le (μ 0) (fun p : (Fin n → V) × W => μ' p.1 * ν p.2)
        (hμ 0) (fun p => mul_nonneg (hμ'0 _) (hν _))
        (by rw [Fintype.sum_prod_type, ← sum_mul_sum, hμ'1, hν₁, one_mul])
        (fun a p => exp (Ψ (Fin.cons a p.1) p.2 * I))
      have hL : ∑ y : Fin (n + 1) → V, ((∏ c, μ c (y c) : ℝ) : ℂ) *
          ∑ z, (ν z : ℂ) * exp (Ψ y z * I) =
          ∑ p : (Fin n → V) × W, ((μ' p.1 * ν p.2 : ℝ) : ℂ) *
            ∑ a, (μ 0 a : ℂ) * exp (Ψ (Fin.cons a p.1) p.2 * I) := by
        rw [sum_pi_fin_succ, Fintype.sum_prod_type]
        simp_rw [hprod, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => ?_
        push_cast
        ring
      have hR : ∀ a a', ‖∑ p : (Fin n → V) × W, ((μ' p.1 * ν p.2 : ℝ) : ℂ) *
          (exp (Ψ (Fin.cons a p.1) p.2 * I) *
            (starRingEnd ℂ) (exp (Ψ (Fin.cons a' p.1) p.2 * I)))‖ = X a a' := by
        intro a a'
        rw [hX, Fintype.sum_prod_type]
        simp_rw [exp_mul_I_mul_conj, mul_sum]
        congr 1
        refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
        simp only [hΨ']
        push_cast
        ring_nf
      rw [hL]
      refine hcs.trans_eq (sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_)
      rw [hR]
    have hw : ∑ p : V × V, μ 0 p.1 * μ 0 p.2 = 1 := by
      rw [Fintype.sum_prod_type, ← sum_mul_sum, hμ₁, one_mul]
    calc _ = (‖∑ y : Fin (n + 1) → V, ((∏ c, μ c (y c) : ℝ) : ℂ) *
            ∑ z, (ν z : ℂ) * exp (Ψ y z * I)‖ ^ 2) ^ 2 ^ n := by
          rw [← pow_mul, ← pow_succ']
      _ ≤ (∑ a, ∑ a', μ 0 a * μ 0 a' * X a a') ^ 2 ^ n :=
          pow_le_pow_left₀ (sq_nonneg _) hstep _
      _ = (∑ p : V × V, μ 0 p.1 * μ 0 p.2 * X p.1 p.2) ^ 2 ^ n := by
          rw [Fintype.sum_prod_type]
      _ ≤ ∑ p : V × V, μ 0 p.1 * μ 0 p.2 * X p.1 p.2 ^ 2 ^ n :=
          Real.pow_arith_mean_le_arith_mean_pow univ (fun p : V × V => μ 0 p.1 * μ 0 p.2)
            (fun p => X p.1 p.2) (fun p _ => mul_nonneg (hμ _ _) (hμ _ _)) hw
            (fun p _ => norm_nonneg _) _
      _ ≤ ∑ p : V × V, μ 0 p.1 * μ 0 p.2 * ∑ t : Fin n → V, ∑ t' : Fin n → V,
            μ' t * μ' t' * ‖∑ z, (ν z : ℂ) * exp (twinDiff n (Ψ' p.1 p.2) t t' z * I)‖ := by
          refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hμ _ _) (hμ _ _))
          exact norm_expect_exp_pow_le_twinDiff ν hν hν₁ n (fun c => μ c.succ)
            (fun c => hμ c.succ) (fun c => hμ₁ c.succ) (Ψ' p.1 p.2)
      _ = _ := by
          rw [Fintype.sum_prod_type, sum_pi_fin_succ]
          refine sum_congr rfl fun a _ => ?_
          simp_rw [sum_pi_fin_succ (fun y' => _ * _ * ‖∑ z, (ν z : ℂ) *
            exp (twinDiff (n + 1) Ψ _ y' z * I)‖), hprod, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun a' _ => sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
          simp only [twinDiff_succ, Fin.cons_zero, Fin.tail_cons, hΨ']
          ring

end SandpileBall
