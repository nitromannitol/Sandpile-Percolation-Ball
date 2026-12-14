import SandpilePercolationBall.LocalDensity.ProtectStepGeom
import SandpilePercolationBall.LocalDensity.ProtectMoment

/-!
# The union bound at the larger sizes

A pattern of size `2^{j+1} s₀` with left endpoint `0` is exceptional if, for some admissible list,
the sum `f_c` over one of its two halves has `|β(f_c)| ≥ θ_j` while the sum `f = f_L + f_R` over
the whole pattern has `|β(f)| < θ_{j+1}`. The sums `f_L, f_R` are integer charges on the supports
of the halves with entries at most `N = 2^j s₀ J₀`. So the event is covered by the failures of
regularity about the left endpoints of the halves and by the events for the finitely many pairs
`(f_L, f_R)`. For `b₀ = 0` both halves are the whole pattern and no pattern is exceptional.
-/

open Finset MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Thresholds -/

/-- The thresholds `θ_j = exp (-P₀ - (2^j s₀)^{1.3})` decrease strictly in `j` for `s₀ ≥ 1`. -/
theorem protectBound_succ_lt (d : ℕ) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (j : ℕ) :
    protectBound d s₀ (j + 1) < protectBound d s₀ j := by
  unfold protectBound
  refine Real.exp_lt_exp.2 ?_
  have h₁ : 1 ≤ 2 ^ j * s₀ := one_le_two_pow_mul hs₀ j
  have h₂ : ((2 ^ j * s₀ : ℕ) : ℝ) < ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) := by
    rw [two_pow_succ_mul]
    exact_mod_cast (by omega : 2 ^ j * s₀ < 2 * (2 ^ j * s₀))
  have h₃ := Real.rpow_lt_rpow (Nat.cast_nonneg _) h₂ (by norm_num : (0 : ℝ) < 1.3)
  linarith

/-- The constant `P₀ = exp ((d + 2) s^{0.78})` is monotone in `s`. -/
theorem protectP₀_mono (d : ℕ) {s t : ℕ} (h : s ≤ t) : protectP₀ d s ≤ protectP₀ d t := by
  unfold protectP₀
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)

/-- If `4 X e^{x + b} ≤ e^y`, then `e^{-P₀ - y} · 4 X e^b ≤ e^{-P₀ - x}`. -/
theorem exp_neg_sub_mul_le {X P₀ x y b : ℝ} (h : 4 * X * Real.exp (x + b) ≤ Real.exp y) :
    Real.exp (-P₀ - y) * (4 * X * Real.exp b) ≤ Real.exp (-P₀ - x) := by
  have e₁ : Real.exp (-P₀ - y) * (4 * X * Real.exp b) =
      4 * X * Real.exp (x + b) * Real.exp (-P₀ - x - y) := by
    rw [mul_assoc (4 * X), ← Real.exp_add, show x + b + (-P₀ - x - y) = b + (-P₀ - y) by ring,
      Real.exp_add]
    ring
  have e₂ : Real.exp (-P₀ - x) = Real.exp y * Real.exp (-P₀ - x - y) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e₁, e₂]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-! ### The spacing `b₀ = 0` -/

/-- For the spacing `b₀ = 0` and `s₀ ≥ 1`, no pattern of size `2^{j+1} s₀` is exceptional: both
halves are the whole pattern, and `θ_{j+1} < θ_j`. -/
theorem not_isExceptionalPattern_succ_of_b₀_eq_zero {P : ProtectSetup d} (hb₀ : P.b₀ = 0)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (β : Config d → (Site d → ℤ) → ℝ) (ω : Config d) (j : ℕ)
    (start : Site d) : ¬ IsExceptionalPattern P β s₀ ω (j + 1) start := by
  rintro ⟨c, -, hor, hlt⟩
  have hsh : patternShift s₀ P.b₀ j = 0 := by simp [patternShift, hb₀]
  have hpos : patternPositions s₀ P.b₀ (j + 1) = patternPositions s₀ P.b₀ j := by
    rw [patternPositions_succ, hsh]
    simp
  have hlist : listPole P s₀ (j + 1) c = listPole P s₀ j c := by
    funext x
    simp only [listPole, hpos]
  have hR : (listPole P s₀ j fun p => c (p + patternShift s₀ P.b₀ j)) = listPole P s₀ j c := by
    simp only [hsh, add_zero]
  rw [hR, or_self] at hor
  rw [hlist] at hlt
  exact absurd (hor.trans_lt hlt) (not_lt.2 (protectBound_succ_lt d hs₀ j).le)

/-! ### The two halves -/

/-- The sum of `|f + g|` over `U₁ ∪ U₂`, for charges `f, g` vanishing off `U₁`, `U₂` with entries
at most `N`, is at most `(#U₁ + #U₂) N`. -/
theorem sum_abs_add_le_of_mem_boundedCharges {U₁ U₂ : Finset (Site d)} {N : ℕ}
    {f g : Site d → ℤ} (hf : f ∈ boundedCharges U₁ N) (hg : g ∈ boundedCharges U₂ N) :
    ∑ x ∈ U₁ ∪ U₂, |((f x + g x : ℤ) : ℝ)| ≤ (#U₁ + #U₂ : ℝ) * N := by
  classical
  have hf0 := (mem_boundedCharges.1 hf).1
  have hg0 := (mem_boundedCharges.1 hg).1
  have h₁ : ∑ x ∈ U₁ ∪ U₂, |(f x : ℝ)| = ∑ x ∈ U₁, |(f x : ℝ)| :=
    sum_eq_sum_of_eq_zero_of_notMem
      (fun x hx => by rw [hf0 x fun h => hx (mem_union_left _ h), Int.cast_zero, abs_zero])
      (fun x hx => by rw [hf0 x hx, Int.cast_zero, abs_zero])
  have h₂ : ∑ x ∈ U₁ ∪ U₂, |(g x : ℝ)| = ∑ x ∈ U₂, |(g x : ℝ)| :=
    sum_eq_sum_of_eq_zero_of_notMem
      (fun x hx => by rw [hg0 x fun h => hx (mem_union_right _ h), Int.cast_zero, abs_zero])
      (fun x hx => by rw [hg0 x hx, Int.cast_zero, abs_zero])
  calc ∑ x ∈ U₁ ∪ U₂, |((f x + g x : ℤ) : ℝ)|
      ≤ ∑ x ∈ U₁ ∪ U₂, (|(f x : ℝ)| + |(g x : ℝ)|) :=
        sum_le_sum fun x _ => by push_cast; exact abs_add_le _ _
    _ = ∑ x ∈ U₁, |(f x : ℝ)| + ∑ x ∈ U₂, |(g x : ℝ)| := by rw [sum_add_distrib, h₁, h₂]
    _ ≤ #U₁ * N + #U₂ * N :=
        add_le_add (sum_abs_le_of_mem_boundedCharges hf) (sum_abs_le_of_mem_boundedCharges hg)
    _ = (#U₁ + #U₂ : ℝ) * N := by ring

/-- The number of the pairs of charges on `U₁` and on `U₂` with entries at most `N` is at most
`(2 N + 1)^{#U₁ + #U₂}`. -/
theorem card_boundedCharges_product_le (U₁ U₂ : Finset (Site d)) (N : ℕ) :
    #(boundedCharges U₁ N ×ˢ boundedCharges U₂ N) ≤ (2 * N + 1) ^ (#U₁ + #U₂) := by
  rw [card_product, pow_add]
  exact Nat.mul_le_mul (card_boundedCharges_le U₁ N) (card_boundedCharges_le U₂ N)

/-! ### The union bound -/

/-- **The union bound at the larger sizes.** Let `θ_j` be the thresholds, `σ` the shift between
the halves, `U_L, U_R` their supports, `N = 2^j s₀ J₀`, and `𝓕` the pairs of integer charges on
`U_L` and `U_R` with entries at most `N`. Suppose that for every `(f_L, f_R) ∈ 𝓕` the event that
`f_L` and `f_L + f_R` are neutral, `|β(f_L)| ≥ θ_j`, `|β(f_L + f_R)| < θ_{j+1}` and `Reg 0`
holds has measure at most `X`, and likewise for `f_R` with `Reg (σ e)`. Then the pattern of size
`2^{j+1} s₀` at `0` is exceptional with measure at most
`μ (Reg 0)ᶜ + μ (Reg (σ e))ᶜ + 2 #𝓕 X`. -/
theorem measureReal_isExceptionalPattern_succ_le (μ : Measure (Config d)) [IsFiniteMeasure μ]
    {P : ProtectSetup d} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ P.b₀) (i : Fin d) (j : ℕ)
    (Reg : Site d → Set (Config d)) {X : ℝ}
    (hX : ∀ q ∈ boundedCharges (patternSupport P s₀ j 0) (2 ^ j * s₀ * P.J₀) ×ˢ
        boundedCharges (patternSupport P s₀ j (patternShift s₀ P.b₀ j • P.e))
          (2 ^ j * s₀ * P.J₀),
      μ.real ({ω | IsNeutralPoleOn ω q.1 ∧ IsNeutralPoleOn ω (q.1 + q.2) ∧
          protectBound d s₀ j ≤ |liftMoment i ω q.1| ∧
          |liftMoment i ω (q.1 + q.2)| < protectBound d s₀ (j + 1)} ∩ Reg 0) ≤ X ∧
      μ.real ({ω | IsNeutralPoleOn ω q.2 ∧ IsNeutralPoleOn ω (q.2 + q.1) ∧
          protectBound d s₀ j ≤ |liftMoment i ω q.2| ∧
          |liftMoment i ω (q.2 + q.1)| < protectBound d s₀ (j + 1)} ∩
          Reg (patternShift s₀ P.b₀ j • P.e)) ≤ X) :
    μ.real {ω | IsExceptionalPattern P (liftMoment i) s₀ ω (j + 1) 0} ≤
      μ.real (Reg 0)ᶜ + μ.real (Reg (patternShift s₀ P.b₀ j • P.e))ᶜ +
        #(boundedCharges (patternSupport P s₀ j 0) (2 ^ j * s₀ * P.J₀) ×ˢ
          boundedCharges (patternSupport P s₀ j (patternShift s₀ P.b₀ j • P.e))
            (2 ^ j * s₀ * P.J₀)) * (2 * X) := by
  set σe := patternShift s₀ P.b₀ j • P.e with hσe
  set 𝓕 := boundedCharges (patternSupport P s₀ j 0) (2 ^ j * s₀ * P.J₀) ×ˢ
    boundedCharges (patternSupport P s₀ j σe) (2 ^ j * s₀ * P.J₀) with h𝓕
  set EvL : (Site d → ℤ) × (Site d → ℤ) → Set (Config d) := fun q =>
    {ω | IsNeutralPoleOn ω q.1 ∧ IsNeutralPoleOn ω (q.1 + q.2) ∧
      protectBound d s₀ j ≤ |liftMoment i ω q.1| ∧
      |liftMoment i ω (q.1 + q.2)| < protectBound d s₀ (j + 1)} ∩ Reg 0 with hEvL
  set EvR : (Site d → ℤ) × (Site d → ℤ) → Set (Config d) := fun q =>
    {ω | IsNeutralPoleOn ω q.2 ∧ IsNeutralPoleOn ω (q.2 + q.1) ∧
      protectBound d s₀ j ≤ |liftMoment i ω q.2| ∧
      |liftMoment i ω (q.2 + q.1)| < protectBound d s₀ (j + 1)} ∩ Reg σe with hEvR
  have hsub : {ω | IsExceptionalPattern P (liftMoment i) s₀ ω (j + 1) 0} ⊆
      (Reg 0)ᶜ ∪ (Reg σe)ᶜ ∪ ⋃ q ∈ 𝓕, (EvL q ∪ EvR q) := by
    rintro ω ⟨c, hc, hor, hlt⟩
    have hcR := hc.right
    rw [zero_add] at hcR
    have hq : (listPole P s₀ j c, listPole P s₀ j fun p => c (p + patternShift s₀ P.b₀ j)) ∈ 𝓕 :=
      mem_product.2 ⟨hc.left.listPole_mem_boundedCharges, hcR.listPole_mem_boundedCharges⟩
    have hNP := hc.isNeutralPoleOn
    rw [listPole_succ hs₀ hb₀ c] at hNP hlt
    by_cases h₀ : ω ∈ Reg 0
    swap
    · exact Or.inl (Or.inl h₀)
    by_cases h₁ : ω ∈ Reg σe
    swap
    · exact Or.inl (Or.inr h₁)
    refine Or.inr (Set.mem_biUnion hq ?_)
    rcases hor with h | h
    · exact Or.inl ⟨⟨hc.left.isNeutralPoleOn, hNP, h, hlt⟩, h₀⟩
    · rw [add_comm] at hNP hlt
      exact Or.inr ⟨⟨hcR.isNeutralPoleOn, hNP, h, hlt⟩, h₁⟩
  calc μ.real {ω | IsExceptionalPattern P (liftMoment i) s₀ ω (j + 1) 0}
      ≤ μ.real ((Reg 0)ᶜ ∪ (Reg σe)ᶜ ∪ ⋃ q ∈ 𝓕, (EvL q ∪ EvR q)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real (Reg 0)ᶜ + μ.real (Reg σe)ᶜ + ∑ q ∈ 𝓕, (μ.real (EvL q) + μ.real (EvR q)) := by
        refine (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) ?_)
        exact (measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun q _ => measureReal_union_le _ _)
    _ ≤ μ.real (Reg 0)ᶜ + μ.real (Reg σe)ᶜ + ∑ q ∈ 𝓕, 2 * X := by
        refine add_le_add le_rfl (sum_le_sum fun q hq => ?_)
        obtain ⟨h₁, h₂⟩ := hX q hq
        linarith
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end SandpileBall
