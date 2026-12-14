import SandpilePercolationBall.Percolation.Basic

/-!
# The switching inequality for finite Bernoulli products

Let `E` and `B` be events of a finite probability space and assign to each outcome `x ∈ E` a
set of *choices*, outcomes of `B` obtained from `x` by a switching operation. If every `x ∈ E`
has at least `N₁` choices, every `y ∈ B` is a choice of at most `N₂` outcomes of `E`, and the
weight of `x` is at most `ρ` times the weight of each of its choices, then
`N₁ * P(E) ≤ ρ * N₂ * P(B)`. Indeed, summing the weights over the pairs `(x, y)` with `y` a choice
of `x`, once by `x` and once by `y`,
`N₁ ∑_{x ∈ E} w x ≤ ∑_{x ∈ E} ∑_{y ∈ choices x} w x ≤ ρ ∑_{y ∈ B} #{x ∈ E | y ∈ choices x} w y`.

We apply this to the Bernoulli product weights `∏ i, p ^ x i * (1 - p) ^ (1 - x i)` on
`ι → Bool`, `ι` finite. Changing `k` coordinates changes the weight by a factor at most
`(max p (1 - p) / min p (1 - p)) ^ k`, and closing `k` open coordinates multiplies it by
`((1 - p) / p) ^ k`. Finally, the law of the restriction of an infinite Bernoulli product
(in particular of bond percolation) to a finite set of coordinates is the finite Bernoulli
product, so the inequality applies to cylinder events of percolation.

## Main statements

* `SandpileBall.mul_sum_le_of_switching`: the switching inequality for nonnegative weights.
* `SandpileBall.bernoulliWeight`, `SandpileBall.bernoulliProb`: finite Bernoulli products.
* `SandpileBall.bernoulliWeight_le_of_card_ne_le`, `SandpileBall.bernoulliWeight_mul_eq_of_close`:
  the probability ratio of switched outcomes.
* `SandpileBall.mul_bernoulliProb_le_of_switching`, `SandpileBall.prob_le_of_switching`,
  `SandpileBall.bernoulliProb_le_of_map`: the switching inequality for Bernoulli products.
* `SandpileBall.infinitePi_real_restrict_mem`, `SandpileBall.percolation_real_restrict_mem`: the
  probability of a cylinder event is a finite Bernoulli probability.
* `SandpileBall.mul_percolation_le_of_switching`: the switching inequality for cylinder events of
  bond percolation.
-/

namespace SandpileBall

open Finset MeasureTheory ProbabilityTheory

/-! ### The abstract switching inequality -/

section Abstract

variable {Ω : Type*} [DecidableEq Ω]

/-- **Switching inequality.** Let `w ≥ 0` be a weight, `E` and `B` finite sets and `choices x ⊆ B`
for `x ∈ E`. If every `x ∈ E` has at least `N₁` choices, every `y ∈ B` is a choice of at most `N₂`
elements of `E`, and `w x ≤ ρ * w y` whenever `y` is a choice of `x`, then
`N₁ * ∑_{x ∈ E} w x ≤ ρ * N₂ * ∑_{y ∈ B} w y`. -/
theorem mul_sum_le_of_switching (w : Ω → ℝ) (hw : ∀ y, 0 ≤ w y) {E B : Finset Ω}
    (choices : Ω → Finset Ω) {N₁ N₂ : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB : ∀ x ∈ E, choices x ⊆ B) (hfwd : ∀ x ∈ E, N₁ ≤ #(choices x))
    (hinv : ∀ y ∈ B, #{x ∈ E | y ∈ choices x} ≤ N₂)
    (hratio : ∀ x ∈ E, ∀ y ∈ choices x, w x ≤ ρ * w y) :
    N₁ * ∑ x ∈ E, w x ≤ ρ * N₂ * ∑ y ∈ B, w y := by
  calc (N₁ : ℝ) * ∑ x ∈ E, w x = ∑ x ∈ E, (N₁ : ℝ) * w x := mul_sum _ _ _
    _ ≤ ∑ x ∈ E, ∑ _y ∈ choices x, w x := by
        refine sum_le_sum fun x hx => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfwd x hx) (hw x)
    _ ≤ ∑ x ∈ E, ∑ y ∈ choices x, ρ * w y :=
        sum_le_sum fun x hx => sum_le_sum fun y hy => hratio x hx y hy
    _ = ∑ y ∈ B, ∑ _x ∈ E.filter (y ∈ choices ·), ρ * w y := by
        refine sum_comm' fun x y => ?_
        rw [mem_filter]
        constructor
        · rintro ⟨hx, hy⟩
          exact ⟨⟨hx, hy⟩, hB x hx hy⟩
        · rintro ⟨⟨hx, hy⟩, -⟩
          exact ⟨hx, hy⟩
    _ ≤ ∑ y ∈ B, (N₂ : ℝ) * (ρ * w y) := by
        refine sum_le_sum fun y hy => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hinv y hy)
          (mul_nonneg hρ (hw y))
    _ = ρ * N₂ * ∑ y ∈ B, w y := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring

end Abstract

/-! ### Finite Bernoulli products -/

section Bernoulli

variable {ι : Type*} [Fintype ι]

/-- The weight `∏ i, p ^ x i * (1 - p) ^ (1 - x i)` of a configuration `x : ι → Bool` under the
product of Bernoulli laws with parameter `p`. -/
noncomputable def bernoulliWeight (p : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, if x i then p else 1 - p

/-- The probability `∑_{x ∈ E} bernoulliWeight p x` of a set of configurations under the
product of Bernoulli laws with parameter `p`. -/
noncomputable def bernoulliProb (p : ℝ) (E : Finset (ι → Bool)) : ℝ :=
  ∑ x ∈ E, bernoulliWeight p x

theorem bernoulliWeight_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → Bool) :
    0 ≤ bernoulliWeight p x :=
  prod_nonneg fun i _ => by split <;> linarith

theorem bernoulliProb_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (E : Finset (ι → Bool)) :
    0 ≤ bernoulliProb p E :=
  sum_nonneg fun x _ => bernoulliWeight_nonneg hp₀ hp₁ x

/-- The Bernoulli weights sum to one. -/
theorem sum_bernoulliWeight [DecidableEq ι] (p : ℝ) : ∑ x : ι → Bool, bernoulliWeight p x = 1 := by
  unfold bernoulliWeight
  rw [← Fintype.prod_sum fun (_ : ι) (b : Bool) => if b then p else 1 - p]
  simp

theorem bernoulliProb_univ [DecidableEq ι] (p : ℝ) :
    bernoulliProb p (univ : Finset (ι → Bool)) = 1 :=
  sum_bernoulliWeight p

theorem bernoulliProb_mono {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {E F : Finset (ι → Bool)}
    (h : E ⊆ F) : bernoulliProb p E ≤ bernoulliProb p F :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => bernoulliWeight_nonneg hp₀ hp₁ x

theorem bernoulliProb_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (E : Finset (ι → Bool)) : bernoulliProb p E ≤ 1 := by
  classical
  exact (bernoulliProb_mono hp₀ hp₁ (subset_univ E)).trans_eq (bernoulliProb_univ p)

/-- Split the Bernoulli weight into the coordinates where `x` and `y` differ and the others. -/
private theorem bernoulliWeight_eq_mul (p : ℝ) (x y : ι → Bool) :
    bernoulliWeight p x = (∏ i ∈ univ.filter (fun i => x i ≠ y i), if x i then p else 1 - p) *
      ∏ i ∈ univ.filter (fun i => ¬ x i ≠ y i), if y i then p else 1 - p := by
  unfold bernoulliWeight
  rw [← prod_filter_mul_prod_filter_not univ fun i => x i ≠ y i]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [mem_filter, not_not] at hi
  rw [hi.2]

/-- **Probability ratio.** If `x` and `y` differ in at most `k` coordinates, then
`bernoulliWeight p x ≤ (max p (1 - p) / min p (1 - p)) ^ k * bernoulliWeight p y`. -/
theorem bernoulliWeight_le_of_card_ne_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {x y : ι → Bool}
    {k : ℕ} (hk : #(univ.filter fun i => x i ≠ y i) ≤ k) :
    bernoulliWeight p x ≤ (max p (1 - p) / min p (1 - p)) ^ k * bernoulliWeight p y := by
  set D := univ.filter fun i => x i ≠ y i
  set R := ∏ i ∈ univ.filter (fun i => ¬ x i ≠ y i), if y i then p else 1 - p
  set M := max p (1 - p)
  set m := min p (1 - p)
  have hm : 0 < m := lt_min hp₀ (by linarith)
  have hmM : m ≤ M := min_le_max
  have hR : 0 ≤ R := prod_nonneg fun i _ => by split <;> linarith
  have hfM : ∀ b : Bool, (if b then p else 1 - p) ≤ M := fun b => by
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hfm : ∀ b : Bool, m ≤ (if b then p else 1 - p) := fun b => by
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hx : bernoulliWeight p x ≤ M ^ #D * R := by
    rw [bernoulliWeight_eq_mul p x y, ← prod_const]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun i _ => by split <;> linarith) fun i _ => hfM _) hR
  have hy : m ^ #D * R ≤ bernoulliWeight p y := by
    rw [bernoulliWeight_eq_mul p y x, ← prod_const]
    have hD : (univ.filter fun i => y i ≠ x i) = D := filter_congr fun i _ => ne_comm
    have hR' : (∏ i ∈ univ.filter (fun i => ¬ y i ≠ x i), if x i then p else 1 - p) = R := by
      refine prod_congr (filter_congr fun i _ => by rw [ne_comm]) fun i hi => ?_
      rw [mem_filter, not_not] at hi
      rw [hi.2]
    rw [hD, hR']
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun i _ => hm.le) fun i _ => hfm _) hR
  have hratio : 1 ≤ M / m := (one_le_div hm).2 hmM
  calc bernoulliWeight p x ≤ M ^ #D * R := hx
    _ = (M / m) ^ #D * (m ^ #D * R) := by
        have := hm.ne'
        rw [div_pow]
        field_simp
    _ ≤ (M / m) ^ k * (m ^ #D * R) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hratio hk) (by positivity)
    _ ≤ (M / m) ^ k * bernoulliWeight p y :=
        mul_le_mul_of_nonneg_left hy (by positivity)

/-- **Probability ratio for closing coordinates.** If `y` is obtained from `x` by closing `k`
open coordinates (that is, `y ≤ x` and they differ in `k` coordinates), then
`bernoulliWeight p x * (1 - p) ^ k = p ^ k * bernoulliWeight p y`. -/
theorem bernoulliWeight_mul_eq_of_close (p : ℝ) {x y : ι → Bool} (hyx : ∀ i, y i → x i)
    {k : ℕ} (hk : #(univ.filter fun i => x i ≠ y i) = k) :
    bernoulliWeight p x * (1 - p) ^ k = p ^ k * bernoulliWeight p y := by
  set D := univ.filter fun i => x i ≠ y i
  set R := ∏ i ∈ univ.filter (fun i => ¬ x i ≠ y i), if y i then p else 1 - p
  have hxD : ∀ i ∈ D, x i = true ∧ y i = false := by
    intro i hi
    rw [mem_filter] at hi
    cases hxi : x i <;> cases hyi : y i <;> simp_all
  have hx : bernoulliWeight p x = p ^ k * R := by
    rw [bernoulliWeight_eq_mul p x y, ← hk, ← prod_const]
    congr 1
    exact prod_congr rfl fun i hi => by simp [(hxD i hi).1]
  have hy : bernoulliWeight p y = (1 - p) ^ k * R := by
    rw [bernoulliWeight_eq_mul p y x, ← hk, ← prod_const]
    have hD : (univ.filter fun i => y i ≠ x i) = D := filter_congr fun i _ => ne_comm
    have hR' : (∏ i ∈ univ.filter (fun i => ¬ y i ≠ x i), if x i then p else 1 - p) = R := by
      refine prod_congr (filter_congr fun i _ => by rw [ne_comm]) fun i hi => ?_
      rw [mem_filter, not_not] at hi
      rw [hi.2]
    rw [hD, hR']
    congr 1
    exact prod_congr rfl fun i hi => by simp [(hxD i hi).2]
  rw [hx, hy]
  ring

/-- **Switching inequality for Bernoulli products.** -/
theorem mul_bernoulliProb_le_of_switching {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {E B : Finset (ι → Bool)} (choices : (ι → Bool) → Finset (ι → Bool)) {N₁ N₂ : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hB : ∀ x ∈ E, choices x ⊆ B) (hfwd : ∀ x ∈ E, N₁ ≤ #(choices x))
    (hinv : ∀ y ∈ B, #{x ∈ E | y ∈ choices x} ≤ N₂)
    (hratio : ∀ x ∈ E, ∀ y ∈ choices x, bernoulliWeight p x ≤ ρ * bernoulliWeight p y) :
    N₁ * bernoulliProb p E ≤ ρ * N₂ * bernoulliProb p B :=
  mul_sum_le_of_switching _ (bernoulliWeight_nonneg hp₀ hp₁) choices hρ hB hfwd hinv hratio

/-- **Switching inequality for Bernoulli products**, divided form:
`P(E) ≤ ρ * N₂ / N₁ * P(B)`. -/
theorem bernoulliProb_le_of_switching {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {E B : Finset (ι → Bool)} (choices : (ι → Bool) → Finset (ι → Bool)) {N₁ N₂ : ℕ} {ρ : ℝ}
    (hN₁ : 0 < N₁) (hρ : 0 ≤ ρ) (hB : ∀ x ∈ E, choices x ⊆ B)
    (hfwd : ∀ x ∈ E, N₁ ≤ #(choices x)) (hinv : ∀ y ∈ B, #{x ∈ E | y ∈ choices x} ≤ N₂)
    (hratio : ∀ x ∈ E, ∀ y ∈ choices x, bernoulliWeight p x ≤ ρ * bernoulliWeight p y) :
    bernoulliProb p E ≤ ρ * N₂ / N₁ * bernoulliProb p B := by
  have h := mul_bernoulliProb_le_of_switching hp₀ hp₁ choices hρ hB hfwd hinv hratio
  have hN : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  linarith

/-- **Switching inequality for Bernoulli products**, with the whole space as target:
`P(E) ≤ ρ * N₂ / N₁`. -/
theorem prob_le_of_switching {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {E : Finset (ι → Bool)}
    (choices : (ι → Bool) → Finset (ι → Bool)) {N₁ N₂ : ℕ} {ρ : ℝ} (hN₁ : 0 < N₁) (hρ : 0 ≤ ρ)
    (hfwd : ∀ x ∈ E, N₁ ≤ #(choices x)) (hinv : ∀ y, #{x ∈ E | y ∈ choices x} ≤ N₂)
    (hratio : ∀ x ∈ E, ∀ y ∈ choices x, bernoulliWeight p x ≤ ρ * bernoulliWeight p y) :
    bernoulliProb p E ≤ ρ * N₂ / N₁ := by
  classical
  have h := bernoulliProb_le_of_switching hp₀ hp₁ choices hN₁ hρ
    (fun x _ => subset_univ (choices x)) hfwd (fun y _ => hinv y) hratio
  rwa [bernoulliProb_univ, mul_one] at h

/-- **Switching by a map.** If `F` maps `A` into `B`, changes at most `k` coordinates of each
`x ∈ A`, and every `y ∈ B` has at most `m` preimages in `A`, then
`P(A) ≤ m * (max p (1 - p) / min p (1 - p)) ^ k * P(B)`. -/
theorem bernoulliProb_le_of_map {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {A B : Finset (ι → Bool)}
    (F : (ι → Bool) → ι → Bool) {k m : ℕ} (hF : ∀ x ∈ A, F x ∈ B)
    (hk : ∀ x ∈ A, #(univ.filter fun i => x i ≠ F x i) ≤ k)
    (hm : ∀ y ∈ B, #{x ∈ A | F x = y} ≤ m) :
    bernoulliProb p A ≤ m * (max p (1 - p) / min p (1 - p)) ^ k * bernoulliProb p B := by
  have h := mul_bernoulliProb_le_of_switching hp₀.le hp₁.le (fun x => {F x}) (N₁ := 1) (N₂ := m)
    (ρ := (max p (1 - p) / min p (1 - p)) ^ k) (by positivity)
    (fun x hx => singleton_subset_iff.2 (hF x hx)) (fun x _ => by simp)
    (fun y hy => by simpa [eq_comm] using hm y hy)
    (fun x hx y hy => by
      rw [mem_singleton] at hy
      rw [hy]
      exact bernoulliWeight_le_of_card_ne_le hp₀ hp₁ (hk x hx))
  rw [Nat.cast_one, one_mul] at h
  exact h.trans_eq (by ring)

end Bernoulli

/-! ### Cylinder events of infinite Bernoulli products -/

section Cylinder

variable {ι : Type*}

/-- The probability that the restriction of an infinite Bernoulli product to a finite set `S`
of coordinates lies in `E` is the finite Bernoulli probability of `E`. -/
theorem infinitePi_real_restrict_mem (p : unitInterval) (S : Finset ι) (E : Finset (S → Bool)) :
    (Measure.infinitePi fun _ : ι => bernoulliMeasure true false p).real
      {ω | S.restrict ω ∈ E} = bernoulliProb p E := by
  have hE : MeasurableSet (E : Set (S → Bool)) := E.measurableSet
  rw [measureReal_def, show {ω : ι → Bool | S.restrict ω ∈ E} = S.restrict ⁻¹' (E : Set _) from
    rfl, ← Measure.map_apply (Finset.measurable_restrict S) hE, Measure.infinitePi_map_restrict,
    ← sum_measure_singleton, ENNReal.toReal_sum fun x _ => measure_ne_top _ _]
  refine sum_congr rfl fun x _ => ?_
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  cases x i
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp)
      (by simp)]
    simp
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp)
      (by simp)]
    simp

variable {d : ℕ}

/-- The probability under bond percolation that the configuration on a finite set `S` of bonds
lies in `E` is the finite Bernoulli probability of `E`. -/
theorem percolation_real_restrict_mem (p : unitInterval) (S : Finset (Bond d))
    (E : Finset (S → Bool)) :
    (percolation d p).real {ω | S.restrict ω ∈ E} = bernoulliProb p E :=
  infinitePi_real_restrict_mem p S E

/-- **Switching inequality for bond percolation.** For cylinder events on a finite set `S` of
bonds, `N₁ * P(E) ≤ ρ * N₂ * P(B)` under the hypotheses of `mul_sum_le_of_switching`. -/
theorem mul_percolation_le_of_switching (p : unitInterval) (S : Finset (Bond d))
    {E B : Finset (S → Bool)} (choices : (S → Bool) → Finset (S → Bool)) {N₁ N₂ : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hB : ∀ x ∈ E, choices x ⊆ B) (hfwd : ∀ x ∈ E, N₁ ≤ #(choices x))
    (hinv : ∀ y ∈ B, #{x ∈ E | y ∈ choices x} ≤ N₂)
    (hratio : ∀ x ∈ E, ∀ y ∈ choices x, bernoulliWeight p x ≤ ρ * bernoulliWeight p y) :
    N₁ * (percolation d p).real {ω | S.restrict ω ∈ E} ≤
      ρ * N₂ * (percolation d p).real {ω | S.restrict ω ∈ B} := by
  rw [percolation_real_restrict_mem, percolation_real_restrict_mem]
  exact mul_bernoulliProb_le_of_switching p.2.1 p.2.2 choices hρ hB hfwd hinv hratio

end Cylinder

end SandpileBall
