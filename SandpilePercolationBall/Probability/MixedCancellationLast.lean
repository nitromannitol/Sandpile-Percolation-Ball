import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The last colour: characteristic functions of Bernoulli bits with weak interactions

Let `z = (z_b)` be independent bits with `P(z_b = 1) = ρ_b` and consider a phase
`Φ(z) = θ₀ + ∑_b θ_b z_b + ∑_s c_s ∏_{b ∈ R_s} z_b`, linear apart from the *interactions*
`c_s z^{R_s}`. If the characteristic function `1 - ρ_b + ρ_b e^{iθ_b}` of the linear part has
modulus at most `q ≥ 1/2` for `b` in a set `N` of *active* bits, then
`|E e^{iΦ}| ≤ q ^ #N * exp (∑_s |c_s| 2 ^ #R_s)`.
Indeed, since `z^R ∈ {0, 1}`, `e^{i c z^R} = 1 + (e^{ic} - 1) z^R`; expanding the product over the
interactions, each term is a product of independent factors, untouched active bits keep a factor
`q`, and each touched bit costs at most `1 ≤ 2q`, while `|e^{ic} - 1| ≤ |c|`.

We also compute the twin average of `q ^ #N` when `N` is the set of blocks all of whose twin bits
differ, and bound `|1 - ρ + ρ e^{iθ}|` when `θ` is at distance at least `δ` from `2πℤ`.

## Main statements

* `SandpileBall.bitWeight`: the probability of the value of one Bernoulli bit.
* `SandpileBall.norm_sum_prod_bitWeight_exp_le`: the bound on `|E e^{iΦ}|` above.
* `SandpileBall.sum_twin_bitWeight_mul_pow_card`: `E q ^ #N = ∏_b (1 - P(b ∈ N) (1 - q))`.
* `SandpileBall.norm_one_sub_add_mul_exp_le`:
  `|1 - ρ + ρ e^{iθ}| ≤ 1 - 2 ρ (1 - ρ) δ² / π²` if `θ` is at distance at least `δ` from `2πℤ`.
-/

namespace SandpileBall

open Finset Complex Real

/-! ### Bernoulli bits -/

/-- The probability `r` or `1 - r` of the value `x` of a Bernoulli bit with parameter `r`. -/
noncomputable def bitWeight (r : ℝ) (x : Bool) : ℝ :=
  if x then r else 1 - r

@[simp]
theorem bitWeight_true (r : ℝ) : bitWeight r true = r :=
  rfl

@[simp]
theorem bitWeight_false (r : ℝ) : bitWeight r false = 1 - r :=
  rfl

theorem bitWeight_nonneg {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (x : Bool) : 0 ≤ bitWeight r x := by
  cases x <;> simp [h₀, h₁]

theorem sum_bitWeight (r : ℝ) : ∑ x, bitWeight r x = 1 := by
  simp

/-- Product Bernoulli weights have total mass one. -/
theorem sum_prod_bitWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) :
    ∑ z : ι → Bool, ∏ b, bitWeight (ρ b) (z b) = 1 := by
  rw [← Fintype.prod_sum]
  simp

theorem prod_bitWeight_nonneg {ι : Type*} [Fintype ι] {ρ : ι → ℝ} (h₀ : ∀ b, 0 ≤ ρ b)
    (h₁ : ∀ b, ρ b ≤ 1) (z : ι → Bool) : 0 ≤ ∏ b, bitWeight (ρ b) (z b) :=
  prod_nonneg fun b _ => bitWeight_nonneg (h₀ b) (h₁ b) (z b)

/-! ### The last colour -/

/-- A product of indicators of all bits of `R s` over `s ∈ T` is the indicator of all bits of
the union. -/
theorem prod_prod_ite_eq_prod_biUnion {ι κ : Type*} [DecidableEq ι] (T : Finset κ)
    (R : κ → Finset ι) (z : ι → Bool) :
    ∏ s ∈ T, ∏ b ∈ R s, (if z b then (1 : ℂ) else 0) =
      ∏ b ∈ T.biUnion R, (if z b then (1 : ℂ) else 0) := by
  by_cases hall : ∀ b ∈ T.biUnion R, z b = true
  · have h₁ : ∏ b ∈ T.biUnion R, (if z b then (1 : ℂ) else 0) = 1 :=
      prod_eq_one fun b hb => by simp [hall b hb]
    rw [h₁]
    exact prod_eq_one fun s hs => prod_eq_one fun b hb => by
      simp [hall b (mem_biUnion.2 ⟨s, hs, hb⟩)]
  · simp only [mem_biUnion, not_forall] at hall
    obtain ⟨b, ⟨s, hs, hb⟩, hzb⟩ := hall
    have h₁ : ∏ b ∈ T.biUnion R, (if z b then (1 : ℂ) else 0) = 0 :=
      prod_eq_zero (mem_biUnion.2 ⟨s, hs, hb⟩) (by simp [hzb])
    rw [h₁]
    exact prod_eq_zero hs (prod_eq_zero hb (by simp [hzb]))

/-- `e^{i c m} = 1 + (e^{ic} - 1) m` for an indicator `m = ∏_{b ∈ R} z_b`. -/
theorem exp_mul_prod_ite {ι : Type*} (c : ℝ) (R : Finset ι) (z : ι → Bool) :
    exp (((c * ∏ b ∈ R, if z b then 1 else 0 : ℝ) : ℂ) * I) =
      1 + (exp (c * I) - 1) * ∏ b ∈ R, (if z b then (1 : ℂ) else 0) := by
  simp only [prod_boole]
  split_ifs <;> simp


section Last

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expectation of `∏_b e^{iθ_b z_b} ∏_{b ∈ U} z_b` has modulus at most `q ^ #N * 2 ^ #U`,
if the characteristic functions of the bits in `N` have modulus at most `q ≥ 1/2`. -/
theorem norm_sum_prod_bitWeight_exp_mul_le (ρ : ι → ℝ) (hρ₀ : ∀ b, 0 ≤ ρ b)
    (hρ₁ : ∀ b, ρ b ≤ 1) {q : ℝ} (hq : 1 / 2 ≤ q) (N : Finset ι) (θ : ι → ℝ)
    (hθ : ∀ b ∈ N, ‖((1 - ρ b : ℝ) : ℂ) + ρ b * exp (θ b * I)‖ ≤ q) (U : Finset ι) :
    ‖∑ z : ι → Bool, ((∏ b, bitWeight (ρ b) (z b) : ℝ) : ℂ) *
        ((∏ b, exp (((θ b * if z b then 1 else 0 : ℝ) : ℂ) * I)) *
          ∏ b ∈ U, if z b then (1 : ℂ) else 0)‖ ≤ q ^ N.card * 2 ^ U.card := by
  set F : ι → Bool → ℂ := fun b x => (bitWeight (ρ b) x : ℂ) *
    exp (((θ b * if x then 1 else 0 : ℝ) : ℂ) * I) * (if b ∈ U then (if x then 1 else 0) else 1)
    with hF
  have hsum : ∑ z : ι → Bool, ((∏ b, bitWeight (ρ b) (z b) : ℝ) : ℂ) *
      ((∏ b, exp (((θ b * if z b then 1 else 0 : ℝ) : ℂ) * I)) *
        ∏ b ∈ U, if z b then (1 : ℂ) else 0) = ∏ b, ∑ x, F b x := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← Fintype.prod_ite_mem U, ← mul_assoc, Complex.ofReal_prod, ← prod_mul_distrib,
      ← prod_mul_distrib]
  have hq₀ : 0 ≤ q := by linarith
  have hfac : ∀ b, ‖∑ x, F b x‖ ≤ (if b ∈ N then q else 1) * (if b ∈ U then 2 else 1) := by
    intro b
    have hexp : ‖((ρ b : ℝ) : ℂ) * exp (θ b * I)‖ = ρ b := by
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (hρ₀ b)]
    by_cases hU : b ∈ U
    · have : ∑ x, F b x = ((ρ b : ℝ) : ℂ) * exp (θ b * I) := by simp [hF, hU]
      rw [this, hexp]
      split_ifs <;> linarith [hρ₁ b]
    · have : ∑ x, F b x = ((1 - ρ b : ℝ) : ℂ) + ((ρ b : ℝ) : ℂ) * exp (θ b * I) := by
        simp [hF, hU, add_comm]
      rw [this]
      by_cases hN : b ∈ N
      · simpa [hN, hU] using hθ b hN
      · simp only [hN, hU, ↓reduceIte, mul_one]
        refine (norm_add_le _ _).trans ?_
        rw [hexp, Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ₁ b])]
        linarith
  rw [hsum, norm_prod]
  calc ∏ b, ‖∑ x, F b x‖ ≤ ∏ b, (if b ∈ N then q else 1) * (if b ∈ U then 2 else 1) :=
        prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hfac b
    _ = q ^ N.card * 2 ^ U.card := by
        rw [prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem, prod_const, prod_const]

/-- **The last colour.** If `Φ(z) = θ₀ + ∑_b θ_b z_b + ∑_{s ∈ K} c_s ∏_{b ∈ R_s} z_b` and the
characteristic functions `1 - ρ_b + ρ_b e^{iθ_b}` of the bits `b ∈ N` have modulus at most
`q ≥ 1/2`, then `|E e^{iΦ}| ≤ q ^ #N * exp (∑_{s ∈ K} |c_s| 2 ^ #R_s)`. -/
theorem norm_sum_prod_bitWeight_exp_le {κ : Type*} (ρ : ι → ℝ) (hρ₀ : ∀ b, 0 ≤ ρ b)
    (hρ₁ : ∀ b, ρ b ≤ 1) {q : ℝ} (hq : 1 / 2 ≤ q) (N : Finset ι) (θ : ι → ℝ)
    (hθ : ∀ b ∈ N, ‖((1 - ρ b : ℝ) : ℂ) + ρ b * exp (θ b * I)‖ ≤ q) (K : Finset κ)
    (c : κ → ℝ) (R : κ → Finset ι) (θ₀ : ℝ) (Φ : (ι → Bool) → ℝ)
    (hΦ : ∀ z, Φ z = θ₀ + ∑ b, θ b * (if z b then 1 else 0) +
      ∑ s ∈ K, c s * ∏ b ∈ R s, (if z b then 1 else 0)) :
    ‖∑ z : ι → Bool, ((∏ b, bitWeight (ρ b) (z b) : ℝ) : ℂ) * exp (Φ z * I)‖ ≤
      q ^ N.card * Real.exp (∑ s ∈ K, |c s| * 2 ^ (R s).card) := by
  set u : κ → ℂ := fun s => exp (c s * I) - 1 with hu
  set w : (ι → Bool) → ℂ := fun z => ((∏ b, bitWeight (ρ b) (z b) : ℝ) : ℂ) with hw
  set e : (ι → Bool) → ℂ := fun z => ∏ b, exp (((θ b * if z b then 1 else 0 : ℝ) : ℂ) * I)
    with he
  -- expand the interactions
  have hexp : ∀ z, exp (Φ z * I) = exp (θ₀ * I) *
      ∑ T ∈ K.powerset, (∏ s ∈ T, u s) *
        (e z * ∏ b ∈ T.biUnion R, (if z b then (1 : ℂ) else 0)) := by
    intro z
    rw [hΦ z, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add,
      Complex.exp_add, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul, sum_mul,
      Complex.exp_sum, Complex.exp_sum]
    simp_rw [exp_mul_prod_ite, prod_one_add, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib, prod_prod_ite_eq_prod_biUnion]
    simp only [he, hu]
    ring
  have hsum : ∑ z : ι → Bool, w z * exp (Φ z * I) = exp (θ₀ * I) *
      ∑ T ∈ K.powerset, (∏ s ∈ T, u s) *
        ∑ z : ι → Bool, w z * (e z * ∏ b ∈ T.biUnion R, (if z b then (1 : ℂ) else 0)) := by
    simp_rw [hexp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => sum_congr rfl fun z _ => ?_
    ring
  have hnu : ∀ s, ‖u s‖ ≤ |c s| := by
    intro s
    simp only [hu]
    rw [mul_comm, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hq₀ : 0 ≤ q := by linarith
  set x : κ → ℝ := fun s => |c s| * 2 ^ (R s).card with hx
  have hx₀ : ∀ s, 0 ≤ x s := fun s => mul_nonneg (abs_nonneg _) (pow_nonneg zero_le_two _)
  have hterm : ∀ T ∈ K.powerset, ‖(∏ s ∈ T, u s) *
      ∑ z : ι → Bool, w z * (e z * ∏ b ∈ T.biUnion R, (if z b then (1 : ℂ) else 0))‖ ≤
      q ^ N.card * ∏ s ∈ T, x s := by
    intro T _
    rw [norm_mul, norm_prod]
    have h₁ : ∏ s ∈ T, ‖u s‖ ≤ ∏ s ∈ T, |c s| :=
      prod_le_prod₀ (fun s _ => norm_nonneg _) fun s _ => hnu s
    have h₂ := norm_sum_prod_bitWeight_exp_mul_le ρ hρ₀ hρ₁ hq N θ hθ (T.biUnion R)
    have h₃ : (2 : ℝ) ^ (T.biUnion R).card ≤ ∏ s ∈ T, (2 : ℝ) ^ (R s).card := by
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ one_le_two card_biUnion_le
    calc (∏ s ∈ T, ‖u s‖) * ‖∑ z : ι → Bool, w z *
          (e z * ∏ b ∈ T.biUnion R, (if z b then (1 : ℂ) else 0))‖
        ≤ (∏ s ∈ T, |c s|) * (q ^ N.card * 2 ^ (T.biUnion R).card) :=
          mul_le_mul h₁ h₂ (norm_nonneg _) (prod_nonneg fun s _ => abs_nonneg _)
      _ ≤ (∏ s ∈ T, |c s|) * (q ^ N.card * ∏ s ∈ T, (2 : ℝ) ^ (R s).card) := by
          gcongr
      _ = q ^ N.card * ∏ s ∈ T, x s := by
          rw [hx, prod_mul_distrib]
          ring
  calc ‖∑ z : ι → Bool, w z * exp (Φ z * I)‖
      ≤ ∑ T ∈ K.powerset, q ^ N.card * ∏ s ∈ T, x s := by
        rw [hsum, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ = q ^ N.card * ∏ s ∈ K, (1 + x s) := by
        rw [← mul_sum, prod_one_add]
    _ ≤ q ^ N.card * ∏ s ∈ K, Real.exp (x s) := by
        gcongr with s hs
        linarith [Real.add_one_le_exp (x s)]
    _ = q ^ N.card * Real.exp (∑ s ∈ K, |c s| * 2 ^ (R s).card) := by
        rw [← Real.exp_sum]

end Last

/-! ### Twin averages -/

/-- Pairs of twin configurations of bits indexed by colours and blocks, rearranged by blocks. -/
def twinEquiv (β γ : Type*) :
    (β → γ → Bool × Bool) ≃ (γ → β → Bool) × (γ → β → Bool) where
  toFun x := (fun c b => (x b c).1, fun c b => (x b c).2)
  invFun y := fun b c => (y.1 c b, y.2 c b)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(if ∀ c, P c then q else 1) = 1 - (1 - q) ∏_c 1_{P c}`. -/
theorem ite_forall_eq_one_sub_mul_prod {γ : Type*} [Fintype γ] (P : γ → Prop)
    [DecidablePred P] [Decidable (∀ c, P c)] (q : ℝ) :
    (if ∀ c, P c then q else 1) = 1 - (1 - q) * ∏ c, (if P c then (1 : ℝ) else 0) := by
  by_cases h : ∀ c, P c
  · have h₁ : ∏ c, (if P c then (1 : ℝ) else 0) = 1 := prod_eq_one fun c _ => by simp [h c]
    rw [h₁]
    simp [h]
  · obtain ⟨c, hc⟩ := not_forall.1 h
    have h₁ : ∏ c, (if P c then (1 : ℝ) else 0) = 0 := prod_eq_zero (mem_univ c) (by simp [hc])
    rw [h₁]
    simp [h]

/-- **Twin average.** For independent Bernoulli bits `y c b` with parameters `pr b c` and an
independent copy `y'`, call a block `b` *active* if `y c b ≠ y' c b` for every colour `c`. Then
`E q ^ #(active blocks) = ∏_b (1 - (∏_c 2 pr_{b,c} (1 - pr_{b,c})) (1 - q))`. -/
theorem sum_twin_bitWeight_mul_pow_card {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (pr : β → γ → ℝ) (q : ℝ) :
    ∑ y : γ → β → Bool, ∑ y' : γ → β → Bool,
      (∏ c, ∏ b, bitWeight (pr b c) (y c b)) * (∏ c, ∏ b, bitWeight (pr b c) (y' c b)) *
        q ^ (univ.filter fun b => ∀ c, y c b ≠ y' c b).card =
      ∏ b, (1 - (∏ c, 2 * pr b c * (1 - pr b c)) * (1 - q)) := by
  set G : β → (γ → Bool × Bool) → ℝ := fun b u =>
    (∏ c, bitWeight (pr b c) (u c).1 * bitWeight (pr b c) (u c).2) *
      (1 - (1 - q) * ∏ c, (if (u c).1 ≠ (u c).2 then (1 : ℝ) else 0)) with hG
  have hsummand : ∀ y y' : γ → β → Bool,
      (∏ c, ∏ b, bitWeight (pr b c) (y c b)) * (∏ c, ∏ b, bitWeight (pr b c) (y' c b)) *
        q ^ (univ.filter fun b => ∀ c, y c b ≠ y' c b).card =
      ∏ b, G b (fun c => (y c b, y' c b)) := by
    intro y y'
    rw [← prod_const, prod_filter, prod_comm, prod_comm (s := univ) (t := univ)
      (f := fun c b => bitWeight (pr b c) (y' c b)), ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    rw [ite_forall_eq_one_sub_mul_prod]
    simp only [hG, prod_mul_distrib]
  have hfac : ∀ b, ∑ u, G b u = 1 - (∏ c, 2 * pr b c * (1 - pr b c)) * (1 - q) := by
    intro b
    have h₁ : ∑ u : γ → Bool × Bool,
        ∏ c, bitWeight (pr b c) (u c).1 * bitWeight (pr b c) (u c).2 = 1 := by
      rw [← Fintype.prod_sum fun c (v : Bool × Bool) =>
        bitWeight (pr b c) v.1 * bitWeight (pr b c) v.2]
      refine prod_eq_one fun c _ => ?_
      rw [Fintype.sum_prod_type]
      simp [bitWeight]
      ring
    have h₂ : ∑ u : γ → Bool × Bool, ∏ c, (bitWeight (pr b c) (u c).1 *
        bitWeight (pr b c) (u c).2 * if (u c).1 ≠ (u c).2 then (1 : ℝ) else 0) =
        ∏ c, 2 * pr b c * (1 - pr b c) := by
      rw [← Fintype.prod_sum fun c (v : Bool × Bool) =>
        bitWeight (pr b c) v.1 * bitWeight (pr b c) v.2 * if v.1 ≠ v.2 then (1 : ℝ) else 0]
      refine prod_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type]
      simp [bitWeight]
      ring
    calc ∑ u, G b u = ∑ u : γ → Bool × Bool,
          ((∏ c, bitWeight (pr b c) (u c).1 * bitWeight (pr b c) (u c).2) -
            (1 - q) * ∏ c, (bitWeight (pr b c) (u c).1 * bitWeight (pr b c) (u c).2 *
              if (u c).1 ≠ (u c).2 then (1 : ℝ) else 0)) := by
          refine sum_congr rfl fun u _ => ?_
          simp only [hG, prod_mul_distrib]
          ring
      _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, h₁, h₂]
          ring
  calc _ = ∑ y : γ → β → Bool, ∑ y' : γ → β → Bool, ∏ b, G b (fun c => (y c b, y' c b)) :=
        sum_congr rfl fun y _ => sum_congr rfl fun y' _ => hsummand y y'
    _ = ∑ x : β → γ → Bool × Bool, ∏ b, G b (x b) := by
        rw [← Fintype.sum_prod_type', ← (twinEquiv β γ).sum_comp]
        rfl
    _ = _ := by
        rw [← Fintype.prod_sum]
        exact prod_congr rfl fun b _ => hfac b

/-! ### Characteristic functions away from `2πℤ` -/

/-- If `θ` is at distance at least `δ ≥ 0` from `2πℤ`, the characteristic function of a
Bernoulli bit with parameter `ρ` at `θ` has modulus at most `1 - 2 ρ (1 - ρ) δ² / π²`. -/
theorem norm_one_sub_add_mul_exp_le {ρ θ δ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hδ : 0 ≤ δ)
    (hθ : ∀ n : ℤ, δ ≤ |θ - 2 * π * n|) :
    ‖((1 - ρ : ℝ) : ℂ) + ρ * exp (θ * I)‖ ≤ 1 - 2 * ρ * (1 - ρ) * δ ^ 2 / π ^ 2 := by
  have hsq : ‖((1 - ρ : ℝ) : ℂ) + ρ * exp (θ * I)‖ ^ 2 =
      1 - 2 * ρ * (1 - ρ) * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ
  have hcos : 2 * δ ^ 2 / π ^ 2 ≤ 1 - Real.cos θ := by
    set n : ℤ := round (θ / (2 * π))
    have hπ : 0 < 2 * π := by positivity
    have hred : |θ - 2 * π * n| ≤ π := by
      have h := abs_sub_round (θ / (2 * π))
      have he : θ - 2 * π * n = 2 * π * (θ / (2 * π) - n) := by
        field_simp
      rw [he, abs_mul, abs_of_pos hπ]
      calc 2 * π * |θ / (2 * π) - n| ≤ 2 * π * (1 / 2) := by gcongr
        _ = π := by ring
    have hc : Real.cos θ = Real.cos (θ - 2 * π * n) := by
      rw [show θ - 2 * π * n = θ - n * (2 * π) by ring, Real.cos_sub_int_mul_two_pi]
    have h₁ := Real.cos_le_one_sub_mul_cos_sq hred
    have h₂ : δ ^ 2 ≤ (θ - 2 * π * n) ^ 2 := by
      rw [← sq_abs (θ - 2 * π * n)]
      exact pow_le_pow_left₀ hδ (hθ n) 2
    have h₃ : 2 * δ ^ 2 / π ^ 2 ≤ 2 / π ^ 2 * (θ - 2 * π * n) ^ 2 := by
      rw [div_mul_eq_mul_div]
      gcongr
    rw [hc]
    linarith
  set t := 2 * ρ * (1 - ρ) * δ ^ 2 / π ^ 2 with ht
  have hρρ : 0 ≤ ρ * (1 - ρ) := mul_nonneg hρ₀ (by linarith)
  have hle : ‖((1 - ρ : ℝ) : ℂ) + ρ * exp (θ * I)‖ ^ 2 ≤ 1 - 2 * t := by
    rw [hsq, ht]
    have : 2 * ρ * (1 - ρ) * (2 * δ ^ 2 / π ^ 2) ≤ 2 * ρ * (1 - ρ) * (1 - Real.cos θ) := by
      have : 0 ≤ 2 * ρ * (1 - ρ) := by linarith
      exact mul_le_mul_of_nonneg_left hcos this
    have h4 : 2 * (2 * ρ * (1 - ρ) * δ ^ 2 / π ^ 2) = 2 * ρ * (1 - ρ) * (2 * δ ^ 2 / π ^ 2) := by
      ring
    linarith
  have ht₁ : 0 ≤ 1 - t := by
    have := sq_nonneg ‖((1 - ρ : ℝ) : ℂ) + ρ * exp (θ * I)‖
    have : 0 ≤ t := by rw [ht]; positivity
    linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero ht₁ (hle.trans ?_)
  have : (1 - t) ^ 2 = 1 - 2 * t + t ^ 2 := by ring
  linarith [sq_nonneg t]

end SandpileBall
