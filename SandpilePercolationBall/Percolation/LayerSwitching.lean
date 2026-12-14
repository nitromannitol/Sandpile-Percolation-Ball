import SandpilePercolationBall.Percolation.RevealExpectation
import SandpilePercolationBall.Probability.Switching

/-!
# Switching with the states outside a finite set of bonds fixed

Fix a configuration `ω`, a finite set `S` of bonds and an event `F`. Averaging over the states
of the bonds of `S`, taken as independent Bernoulli bits with parameter `p`, the other bonds
keeping their states in `ω`, gives the conditional probability of `F` given the states outside
`S`. It is the Bernoulli probability of the section `{x : S → Bool | overwrite ω S x ∈ F}`:
`revealAverage p S 1_F ω = ∑_{x : overwrite ω S x ∈ F} ∏_{b ∈ S} p^{x_b} (1-p)^{1-x_b}`.

The switching inequality bounds it. Let `E` contain the section, and assign to each `x ∈ E` a
set of choices. If every `x ∈ E` has at least `N₁` choices, every `y` is a choice of at most `N₂`
elements of `E`, and the weight of `x` is at most `ρ` times the weight of each of its choices,
then `revealAverage p S 1_F ω ≤ ρ N₂ / N₁`. When each choice changes at most `k` bits one may
take `ρ = (max p (1-p) / min p (1-p))^k`; when each choice closes exactly `k` open bonds,
`ρ = (p / (1-p))^k`.

## Main definitions

* `overwriteSection ω S F`: the states `x` of the bonds of `S` with `overwrite ω S x ∈ F`.

## Main statements

* `revealAverage_indicator_eq_bernoulliProb`: the conditional probability of `F` given the
  states outside `S` is the Bernoulli probability of the section of `F`.
* `revealAverage_indicator_le_of_switching`: the switching bound with a general ratio `ρ`.
* `revealAverage_indicator_le_of_switching_of_card_ne_le`: the switching bound when each choice
  changes at most `k` bits.
* `revealAverage_indicator_le_of_switching_of_close`: the switching bound when each choice
  closes exactly `k` open bonds.
-/

open Finset

namespace SandpileBall

/-! ### Bit weights and Bernoulli weights -/

section Weights

variable {ι : Type*} [Fintype ι]

/-- The product of the bit weights is the Bernoulli product weight. -/
theorem prod_bitWeight_eq_bernoulliWeight (p : ℝ) (x : ι → Bool) :
    ∏ i, bitWeight p (x i) = bernoulliWeight p x :=
  rfl

/-- **Probability ratio for closing coordinates**, divided form. If `y` is obtained from `x` by
closing `k` open coordinates, then `bernoulliWeight p x = (p / (1 - p)) ^ k * bernoulliWeight p y`.
-/
theorem bernoulliWeight_eq_div_pow_mul_of_close {p : ℝ} (hp₁ : p < 1) {x y : ι → Bool}
    (hyx : ∀ i, y i → x i) {k : ℕ} (hk : #(univ.filter fun i => x i ≠ y i) = k) :
    bernoulliWeight p x = (p / (1 - p)) ^ k * bernoulliWeight p y := by
  have h := bernoulliWeight_mul_eq_of_close p hyx hk
  have hq : (1 - p) ^ k ≠ 0 := pow_ne_zero k (by linarith)
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff hq, h]

end Weights

variable {d : ℕ}

/-! ### The section of an event at the states outside `S` -/

open scoped Classical in
/-- The states `x` of the bonds of `S` such that `ω`, with the states of the bonds of `S`
replaced by `x`, lies in `F`. -/
noncomputable def overwriteSection (ω : Config d) (S : Finset (Bond d)) (F : Set (Config d)) :
    Finset (S → Bool) :=
  univ.filter fun x => overwrite ω S x ∈ F

@[simp]
theorem mem_overwriteSection {ω : Config d} {S : Finset (Bond d)} {F : Set (Config d)}
    {x : S → Bool} : x ∈ overwriteSection ω S F ↔ overwrite ω S x ∈ F := by
  simp [overwriteSection]

/-- The section only depends on the states of the bonds outside `S`. -/
@[simp]
theorem overwriteSection_overwrite (ω : Config d) (S : Finset (Bond d)) (F : Set (Config d))
    (y : S → Bool) : overwriteSection (overwrite ω S y) S F = overwriteSection ω S F := by
  ext x
  simp

theorem overwriteSection_mono {ω : Config d} {S : Finset (Bond d)} {F F' : Set (Config d)}
    (h : F ⊆ F') : overwriteSection ω S F ⊆ overwriteSection ω S F' := fun _ hx =>
  mem_overwriteSection.2 (h (mem_overwriteSection.1 hx))

/-- **Conditional probability given the states outside `S`.** The average over the states of
the bonds of `S` of the indicator of `F` is the Bernoulli probability of the section of `F`. -/
theorem revealAverage_indicator_eq_bernoulliProb (p : ℝ) (S : Finset (Bond d))
    (F : Set (Config d)) (ω : Config d) :
    revealAverage p S (F.indicator (1 : Config d → ℝ)) ω =
      bernoulliProb p (overwriteSection ω S F) := by
  classical
  rw [revealAverage, bernoulliProb, overwriteSection, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : overwrite ω S x ∈ F
  · simp only [Set.indicator_of_mem h, Pi.one_apply, smul_eq_mul, mul_one, h, ↓reduceIte,
      prod_bitWeight_eq_bernoulliWeight]
  · simp only [Set.indicator_of_notMem h, smul_zero, h, ↓reduceIte]

theorem revealAverage_indicator_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset (Bond d)) (F : Set (Config d)) (ω : Config d) :
    0 ≤ revealAverage p S (F.indicator (1 : Config d → ℝ)) ω := by
  rw [revealAverage_indicator_eq_bernoulliProb]
  exact bernoulliProb_nonneg hp₀ hp₁ _

theorem revealAverage_indicator_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset (Bond d)) (F : Set (Config d)) (ω : Config d) :
    revealAverage p S (F.indicator (1 : Config d → ℝ)) ω ≤ 1 := by
  rw [revealAverage_indicator_eq_bernoulliProb]
  exact bernoulliProb_le_one hp₀ hp₁ _

theorem revealAverage_indicator_mono {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset (Bond d)) {F F' : Set (Config d)} (h : F ⊆ F') (ω : Config d) :
    revealAverage p S (F.indicator (1 : Config d → ℝ)) ω ≤
      revealAverage p S (F'.indicator 1) ω := by
  rw [revealAverage_indicator_eq_bernoulliProb, revealAverage_indicator_eq_bernoulliProb]
  exact bernoulliProb_mono hp₀ hp₁ (overwriteSection_mono h)

/-- If no change of the states of the bonds of `S` brings `ω` into `F`, the conditional
probability of `F` vanishes. -/
theorem revealAverage_indicator_eq_zero (p : ℝ) {S : Finset (Bond d)} {F : Set (Config d)}
    {ω : Config d} (h : ∀ x : S → Bool, overwrite ω S x ∉ F) :
    revealAverage p S (F.indicator (1 : Config d → ℝ)) ω = 0 :=
  sum_eq_zero fun x _ => by rw [Set.indicator_of_notMem (h x), smul_zero]

/-! ### Switching -/

section Switching

variable {p : ℝ} {S : Finset (Bond d)} {F : Set (Config d)} {ω : Config d}
  {E : Finset (S → Bool)} (choices : (S → Bool) → Finset (S → Bool)) {N₁ N₂ : ℕ}

/-- **Switching with the states outside `S` fixed.** Let `E` contain the states `x` of the
bonds of `S` with `overwrite ω S x ∈ F`. If every `x ∈ E` has at least `N₁` choices, every `y`
is a choice of at most `N₂` elements of `E`, and `bernoulliWeight p x ≤ ρ * bernoulliWeight p y`
whenever `y` is a choice of `x`, then the conditional probability of `F` given the states of
`ω` outside `S` is at most `ρ N₂ / N₁`. -/
theorem revealAverage_indicator_le_of_switching (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hE : ∀ x, overwrite ω S x ∈ F → x ∈ E) {ρ : ℝ} (hN₁ : 0 < N₁) (hρ : 0 ≤ ρ)
    (hfwd : ∀ x ∈ E, N₁ ≤ #(choices x)) (hinv : ∀ y, #{x ∈ E | y ∈ choices x} ≤ N₂)
    (hratio : ∀ x ∈ E, ∀ y ∈ choices x, bernoulliWeight p x ≤ ρ * bernoulliWeight p y) :
    revealAverage p S (F.indicator 1) ω ≤ ρ * N₂ / N₁ := by
  rw [revealAverage_indicator_eq_bernoulliProb]
  exact (bernoulliProb_mono hp₀ hp₁ fun x hx => hE x (mem_overwriteSection.1 hx)).trans
    (prob_le_of_switching hp₀ hp₁ choices hN₁ hρ hfwd hinv hratio)

/-- **Switching with the states outside `S` fixed, changing at most `k` bits.** Under the
counting hypotheses of `revealAverage_indicator_le_of_switching`, if each choice of `x` differs
from `x` in at most `k` bonds, then the conditional probability of `F` given the states of `ω`
outside `S` is at most `(max p (1 - p) / min p (1 - p)) ^ k * N₂ / N₁`. -/
theorem revealAverage_indicator_le_of_switching_of_card_ne_le (hp₀ : 0 < p) (hp₁ : p < 1)
    (hE : ∀ x, overwrite ω S x ∈ F → x ∈ E) (hN₁ : 0 < N₁)
    (hfwd : ∀ x ∈ E, N₁ ≤ #(choices x)) (hinv : ∀ y, #{x ∈ E | y ∈ choices x} ≤ N₂) {k : ℕ}
    (hk : ∀ x ∈ E, ∀ y ∈ choices x, #(univ.filter fun b => x b ≠ y b) ≤ k) :
    revealAverage p S (F.indicator 1) ω ≤ (max p (1 - p) / min p (1 - p)) ^ k * N₂ / N₁ := by
  have hm : 0 < min p (1 - p) := lt_min hp₀ (by linarith)
  have hM : 0 ≤ max p (1 - p) := hp₀.le.trans (le_max_left _ _)
  exact revealAverage_indicator_le_of_switching choices hp₀.le hp₁.le hE hN₁ (by positivity) hfwd
    hinv fun x hx y hy => bernoulliWeight_le_of_card_ne_le hp₀ hp₁ (hk x hx y hy)

/-- **Switching with the states outside `S` fixed, closing `k` open bonds.** Under the counting
hypotheses of `revealAverage_indicator_le_of_switching`, if each choice of `x` is obtained from
`x` by closing exactly `k` open bonds, then the conditional probability of `F` given the states
of `ω` outside `S` is at most `(p / (1 - p)) ^ k * N₂ / N₁`. -/
theorem revealAverage_indicator_le_of_switching_of_close (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hE : ∀ x, overwrite ω S x ∈ F → x ∈ E) (hN₁ : 0 < N₁)
    (hfwd : ∀ x ∈ E, N₁ ≤ #(choices x)) (hinv : ∀ y, #{x ∈ E | y ∈ choices x} ≤ N₂) {k : ℕ}
    (hclose : ∀ x ∈ E, ∀ y ∈ choices x,
      (∀ b, y b → x b) ∧ #(univ.filter fun b => x b ≠ y b) = k) :
    revealAverage p S (F.indicator 1) ω ≤ (p / (1 - p)) ^ k * N₂ / N₁ := by
  have hq : 0 < 1 - p := by linarith
  exact revealAverage_indicator_le_of_switching choices hp₀ hp₁.le hE hN₁ (by positivity) hfwd
    hinv fun x hx y hy => (bernoulliWeight_eq_div_pow_mul_of_close hp₁ (hclose x hx y hy).1
      (hclose x hx y hy).2).le

end Switching

end SandpileBall
