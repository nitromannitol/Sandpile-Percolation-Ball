import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SandpilePercolationBall.Green.SlotsPlacement

/-!
# The slot bounds `(slots)`

Section 5 of the proof, display `(slots)`. Let the positions be indexed by blocks and slots,
`i = (b, m)`, with points `x i` and lift increments `ξ i` in a real inner product space. Suppose:

* (neighbourhood) every `ξ i` lies in a set `S` with `|ζ| ≤ C_ξ` on `S`,
  `⟪ζ, ζ'⟫ - d ⟪ζ, w⟫ ⟪ζ', w⟫ ≥ c > 0` for `ζ, ζ' ∈ S` and unit `w` with `|w - n₀| ≤ δ₀`, and
  `⟪ζ, v⟫`, `⟪ζ, ĝ⟫` (`ĝ = g₁ / |g₁|`) are each `≥ c` on `S` or each `≤ -c` on `S`;
* (geometry) two distinct slots of one block are at distance `r ∈ [r₁, r₂]`, in a direction
  within `δ₀` of `n₀` or of `-n₀`;
* (mixed) `|K i j - (⟪ξ_i, ξ_j⟫ - d ⟪ξ_i, ν⟫ ⟪ξ_j, ν⟫) / (A₀ r^d)| ≤ C_m r^{-d - 1/128}` for such
  pairs, `ν = (x_i - x_j) / r`, with `2 A₀ C_m ≤ c r₁^{1/128}`;
* (localgrad) `|U i - ⟪g₁, ξ i⟫| ≤ ε_U ≤ c |g₁| / 2`, and `V i = ⟪v, ξ i⟫`.

Then within each block (`slots_bounds_of_dist`):
`c / (2 A₀) r₂^{-d} ≤ K_ij ≤ ((1 + d) C_ξ² + c / 2) / A₀ r₁^{-d}`, `U` and `V` have constant
signs, `c |g₁| / 2 ≤ |U i| ≤ (C_ξ + c / 2) |g₁|` and `c ≤ |V i| ≤ C_ξ |v|`. The quadratic form is
even in `w`, so the condition near `n₀` gives it near `-n₀`. The error of `(mixed)` is at most
half the main term once `T₀² ≤ l^{1/256}` and `l` is large (`mul_sq_le_rpow_of_sq_le`).

For the moved slots of `SandpileBall.slotPoint` with `8 ρ ≤ l` and `4 ρ ≤ δ₀ l`, the geometry
holds with `r₁ = 3 l / 4`, `r₂ = k l` (`slots_bounds`): this is `(slots)`,
`c' (k l)^{-d} ≤ K_ij ≤ C' l^{-d}`, in the form of the hypotheses of
`SandpileBall.norm_blockExpect_exp_walk_phase_le`.

## Main statements

* `SandpileBall.kernel_bounds_of_abs_sub_le`: the numeric core of the kernel bounds.
* `SandpileBall.mul_sq_le_rpow_of_sq_le`: the error against the main term.
* `SandpileBall.sign_bounds_of_abs_sub_mul_le`: constant signs.
* `SandpileBall.slots_bounds_of_dist`, `SandpileBall.slots_bounds`: the bounds `(slots)`.
-/

open RealInnerProductSpace

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Kernel bounds from the asymptotics.** Let `0 < A₀`, `0 < c ≤ Q ≤ C_Q` and
`0 < r₁ ≤ r ≤ r₂`. If `|K - Q / (A₀ r^d)| ≤ C_m r^{-d - 1/128}` and `2 A₀ C_m ≤ c r₁^{1/128}`, then
`c / (2 A₀) r₂^{-d} ≤ K ≤ (C_Q + c / 2) / A₀ r₁^{-d}`. -/
theorem kernel_bounds_of_abs_sub_le {d : ℕ} {K Q A₀ Cm c CQ r r₁ r₂ : ℝ} (hA₀ : 0 < A₀)
    (hc : 0 < c) (hr₁ : 0 < r₁) (hr₁r : r₁ ≤ r) (hrr₂ : r ≤ r₂) (hQ : c ≤ Q) (hQC : Q ≤ CQ)
    (hK : |K - Q / (A₀ * r ^ d)| ≤ Cm * r ^ (-(d : ℝ) - 1 / 128))
    (hsmall : 2 * A₀ * Cm ≤ c * r₁ ^ (1 / 128 : ℝ)) :
    c / (2 * A₀) / r₂ ^ d ≤ K ∧ K ≤ (CQ + c / 2) / A₀ / r₁ ^ d := by
  have hr : 0 < r := hr₁.trans_le hr₁r
  have hrd : 0 < r ^ d := pow_pos hr d
  have hu : 0 < r ^ (1 / 128 : ℝ) := Real.rpow_pos_of_pos hr _
  have hsplit : r ^ (-(d : ℝ) - 1 / 128) = (r ^ (1 / 128 : ℝ))⁻¹ / r ^ d := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_neg hr.le,
      Real.rpow_natCast]
    ring
  have h₁ : r₁ ^ (1 / 128 : ℝ) ≤ r ^ (1 / 128 : ℝ) :=
    Real.rpow_le_rpow hr₁.le hr₁r (by norm_num)
  have h₂ : Cm / r ^ (1 / 128 : ℝ) ≤ c / (2 * A₀) := by
    rw [div_le_div_iff₀ hu (by positivity)]
    calc Cm * (2 * A₀) = 2 * A₀ * Cm := by ring
      _ ≤ c * r₁ ^ (1 / 128 : ℝ) := hsmall
      _ ≤ c * r ^ (1 / 128 : ℝ) := by gcongr
  set e := c / (2 * A₀) with he
  have he0 : 0 < e := by positivity
  have herr : Cm * r ^ (-(d : ℝ) - 1 / 128) ≤ e / r ^ d := by
    rw [hsplit, ← mul_div_assoc, ← div_eq_mul_inv]
    gcongr
  have hmain : Q / (A₀ * r ^ d) = Q / A₀ / r ^ d := by rw [div_div]
  have hQA : 2 * e ≤ Q / A₀ := by
    have hA₀' := hA₀.ne'
    rw [he, show 2 * (c / (2 * A₀)) = c / A₀ by field_simp]
    gcongr
  have hQA' : Q / A₀ ≤ CQ / A₀ := by gcongr
  rw [hmain] at hK
  have hlo := (abs_le.1 hK).1
  have hhi := (abs_le.1 hK).2
  constructor
  · calc e / r₂ ^ d ≤ e / r ^ d := by gcongr
      _ = 2 * e / r ^ d - e / r ^ d := by ring
      _ ≤ Q / A₀ / r ^ d - e / r ^ d := by gcongr
      _ ≤ K := by linarith
  · have hCQ : 0 ≤ (CQ + c / 2) / A₀ := by
      have : 0 ≤ CQ := by linarith
      positivity
    calc K ≤ Q / A₀ / r ^ d + e / r ^ d := by linarith
      _ ≤ CQ / A₀ / r ^ d + e / r ^ d := by gcongr
      _ = (CQ + c / 2) / A₀ / r ^ d := by rw [he]; field_simp
      _ ≤ (CQ + c / 2) / A₀ / r₁ ^ d := by gcongr

/-- **The error of `(mixed)` against the main term.** Let `A₀, c, l > 0` and `C ≥ 0`. If
`T₀² ≤ l^{1/256}`, `l / 2 ≤ r₁` and `(4 A₀ C / c)^{256} ≤ l`, then
`2 A₀ (C T₀²) ≤ c r₁^{1/128}`: the error `C T₀² r^{-d - 1/128}` of `(mixed)` is at most half of
`c / (A₀ r^d)` for `r ≥ r₁`. -/
theorem mul_sq_le_rpow_of_sq_le {A₀ C c T₀ l r₁ : ℝ} (hA₀ : 0 < A₀) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : 0 < l) (hT : T₀ ^ 2 ≤ l ^ (1 / 256 : ℝ)) (hr₁ : l / 2 ≤ r₁)
    (hlarge : (4 * A₀ * C / c) ^ 256 ≤ l) :
    2 * A₀ * (C * T₀ ^ 2) ≤ c * r₁ ^ (1 / 128 : ℝ) := by
  set u := l ^ (1 / 256 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hl _
  have hX0 : 0 ≤ 4 * A₀ * C / c := by positivity
  have hXu : 4 * A₀ * C / c ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) hlarge (by norm_num : (0 : ℝ) ≤ 1 / 256)
    have e₁ : ((4 * A₀ * C / c) ^ 256) ^ (1 / 256 : ℝ) = 4 * A₀ * C / c := by
      rw [show (1 / 256 : ℝ) = ((256 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hX0 (by norm_num)
    rwa [e₁] at h
  have hl128 : l ^ (1 / 128 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    norm_num
  have h2 : (2 : ℝ) ^ (1 / 128 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 128 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hr : u ^ 2 / 2 ≤ r₁ ^ (1 / 128 : ℝ) := by
    have h₁ : (l / 2) ^ (1 / 128 : ℝ) ≤ r₁ ^ (1 / 128 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hr₁ (by norm_num)
    have h₂ : (l / 2) ^ (1 / 128 : ℝ) = u ^ 2 / 2 ^ (1 / 128 : ℝ) := by
      rw [Real.div_rpow hl.le (by norm_num), hl128]
    have h₃ : u ^ 2 / 2 ≤ u ^ 2 / 2 ^ (1 / 128 : ℝ) := by gcongr
    linarith
  have key : 4 * A₀ * C ≤ c * u := by
    rw [div_le_iff₀ hc] at hXu
    linarith
  calc 2 * A₀ * (C * T₀ ^ 2) ≤ 2 * A₀ * (C * u) := by gcongr
    _ = 4 * A₀ * C * u / 2 := by ring
    _ ≤ c * u * u / 2 := by gcongr
    _ = c * (u ^ 2 / 2) := by ring
    _ ≤ c * r₁ ^ (1 / 128 : ℝ) := by gcongr

/-- `⟪ζ, ζ'⟫ - d ⟪ζ, w⟫ ⟪ζ', w⟫ ≤ (1 + d) C²` for `|ζ|, |ζ'| ≤ C` and a unit vector `w`. -/
lemma inner_sub_mul_inner_mul_inner_le {ζ ζ' w : E} {Cξ : ℝ} (hζ : ‖ζ‖ ≤ Cξ) (hζ' : ‖ζ'‖ ≤ Cξ)
    (hw : ‖w‖ = 1) (d : ℕ) : ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫ ≤ (1 + d) * Cξ ^ 2 := by
  have h0 : 0 ≤ Cξ := (norm_nonneg _).trans hζ
  have h₁ : ⟪ζ, ζ'⟫ ≤ Cξ ^ 2 := (real_inner_le_norm ζ ζ').trans (by
    rw [sq]
    exact mul_le_mul hζ hζ' (norm_nonneg _) h0)
  have h₂ : |⟪ζ, w⟫| ≤ Cξ := by
    have := abs_real_inner_le_norm ζ w
    rw [hw, mul_one] at this
    linarith
  have h₃ : |⟪ζ', w⟫| ≤ Cξ := by
    have := abs_real_inner_le_norm ζ' w
    rw [hw, mul_one] at this
    linarith
  have h₄ : -(⟪ζ, w⟫ * ⟪ζ', w⟫) ≤ Cξ ^ 2 := by
    have h₅ := neg_le_abs (⟪ζ, w⟫ * ⟪ζ', w⟫)
    rw [abs_mul] at h₅
    have h₆ : |⟪ζ, w⟫| * |⟪ζ', w⟫| ≤ Cξ ^ 2 := by
      rw [sq]
      exact mul_le_mul h₂ h₃ (abs_nonneg _) h0
    linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫ = ⟪ζ, ζ'⟫ + d * (-(⟪ζ, w⟫ * ⟪ζ', w⟫)) := by ring
    _ ≤ Cξ ^ 2 + d * Cξ ^ 2 := by gcongr
    _ = (1 + d) * Cξ ^ 2 := by ring

/-- The quadratic form `⟪ζ, ζ'⟫ - d ⟪ζ, w⟫ ⟪ζ', w⟫` is even in `w`: a lower bound for unit `w`
near `n₀` holds for unit `w` near `-n₀`. -/
lemma le_inner_sub_of_near {S : Set E} {n₀ w ζ ζ' : E} {δ₀ c : ℝ} {d : ℕ}
    (hform : ∀ ζ ∈ S, ∀ ζ' ∈ S, ∀ w : E, ‖w‖ = 1 → ‖w - n₀‖ ≤ δ₀ →
      c ≤ ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫)
    (hζ : ζ ∈ S) (hζ' : ζ' ∈ S) (hw : ‖w‖ = 1) (hnear : ‖w - n₀‖ ≤ δ₀ ∨ ‖w + n₀‖ ≤ δ₀) :
    c ≤ ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫ := by
  rcases hnear with h | h
  · exact hform ζ hζ ζ' hζ' w hw h
  · have e : -w - n₀ = -(w + n₀) := by abel
    have := hform ζ hζ ζ' hζ' (-w) (by rw [norm_neg, hw]) (by rw [e, norm_neg]; exact h)
    have e₂ : ⟪ζ, ζ'⟫ - d * ⟪ζ, -w⟫ * ⟪ζ', -w⟫ = ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫ := by
      rw [inner_neg_right, inner_neg_right]
      ring
    rwa [e₂] at this

/-- **Constant signs.** Let `A ≥ 0` and `|Y i - A a i| ≤ ε`, where either `a i ≥ c` for all `i`
or `a i ≤ -c` for all `i`, and `|a i| ≤ C`. If `ε ≤ A c`, then `Y` has a constant sign and
`A c - ε ≤ |Y i| ≤ A C + ε`. -/
theorem sign_bounds_of_abs_sub_mul_le {ι : Type*} {Y a : ι → ℝ} {A c Ca ε : ℝ} (hA : 0 ≤ A)
    (hY : ∀ i, |Y i - A * a i| ≤ ε) (hsign : (∀ i, c ≤ a i) ∨ ∀ i, a i ≤ -c)
    (hC : ∀ i, |a i| ≤ Ca) (hε : ε ≤ A * c) :
    ((∀ i, 0 ≤ Y i) ∨ ∀ i, Y i ≤ 0) ∧ (∀ i, A * c - ε ≤ |Y i|) ∧ ∀ i, |Y i| ≤ A * Ca + ε := by
  have hup : ∀ i, |Y i| ≤ A * Ca + ε := by
    intro i
    have h₁ : |A * a i| ≤ A * Ca := by
      rw [abs_mul, abs_of_nonneg hA]
      exact mul_le_mul_of_nonneg_left (hC i) hA
    have h₂ := abs_sub_abs_le_abs_sub (Y i) (A * a i)
    linarith [hY i]
  rcases hsign with h | h
  · have hpos : ∀ i, A * c - ε ≤ Y i := fun i => by
      have h₁ : A * c ≤ A * a i := mul_le_mul_of_nonneg_left (h i) hA
      linarith [(abs_le.1 (hY i)).1]
    refine ⟨Or.inl fun i => by linarith [hpos i], fun i => ?_, hup⟩
    rw [abs_of_nonneg (by linarith [hpos i])]
    exact hpos i
  · have hneg : ∀ i, Y i ≤ -(A * c - ε) := fun i => by
      have h₁ : A * a i ≤ A * -c := mul_le_mul_of_nonneg_left (h i) hA
      linarith [(abs_le.1 (hY i)).2]
    refine ⟨Or.inr fun i => by linarith [hneg i], fun i => ?_, hup⟩
    rw [abs_of_nonpos (by linarith [hneg i])]
    linarith [hneg i]

/-- `⟪g, ζ⟫ = |g| ⟪ζ, g / |g|⟫`. -/
lemma inner_eq_norm_mul_inner_inv_norm_smul (g ζ : E) : ⟪g, ζ⟫ = ‖g‖ * ⟪ζ, ‖g‖⁻¹ • g⟫ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hg), one_mul,
      real_inner_comm]

/-- `|⟪ζ, g / |g|⟫| ≤ |ζ|`. -/
lemma abs_inner_inv_norm_smul_le (g ζ : E) : |⟪ζ, ‖g‖⁻¹ • g⟫| ≤ ‖ζ‖ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have := abs_real_inner_le_norm ζ (‖g‖⁻¹ • g)
    rwa [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg), mul_one] at this

/-- **The bounds `(slots)`.** Let the positions `i = (b, m)` (block `b`, slot `m`) have points
`x i` and lift increments `ξ i ∈ S`, where `|ζ| ≤ C_ξ` on `S`,
`c ≤ ⟪ζ, ζ'⟫ - d ⟪ζ, w⟫ ⟪ζ', w⟫` for `ζ, ζ' ∈ S` and unit `w` with `|w - n₀| ≤ δ₀`, and each of
`⟪ζ, v⟫`, `⟪ζ, g₁ / |g₁|⟫` is `≥ c` on all of `S` or `≤ -c` on all of `S`. Suppose that two
distinct slots of one block are at distance `r ∈ [r₁, r₂]`, `r₁ > 0`, in a direction within `δ₀`
of `n₀` or of `-n₀`, that `K` satisfies `(mixed)` for them with error `C_m r^{-d - 1/128}`, where
`2 A₀ C_m ≤ c r₁^{1/128}`, and that `|U i - ⟪g₁, ξ i⟫| ≤ ε_U ≤ c |g₁| / 2` and `V i = ⟪v, ξ i⟫`.
Then `U` and `V` have constant signs on each block, `c |g₁| / 2 ≤ |U i| ≤ (C_ξ + c / 2) |g₁|`,
`c ≤ |V i| ≤ C_ξ |v|`, and for distinct slots of one block
`c / (2 A₀) r₂^{-d} ≤ K_ij ≤ ((1 + d) C_ξ² + c / 2) / A₀ r₁^{-d}`. -/
theorem slots_bounds_of_dist {β γ : Type*} {d : ℕ} {x ξ : β × γ → E}
    {K : β × γ → β × γ → ℝ} {U V : β × γ → ℝ} {S : Set E} {n₀ v g₁ : E}
    {A₀ Cm c Cξ δ₀ r₁ r₂ εU : ℝ} (hA₀ : 0 < A₀) (hc : 0 < c) (hr₁ : 0 < r₁)
    (hξS : ∀ i, ξ i ∈ S) (hSC : ∀ ζ ∈ S, ‖ζ‖ ≤ Cξ)
    (hform : ∀ ζ ∈ S, ∀ ζ' ∈ S, ∀ w : E, ‖w‖ = 1 → ‖w - n₀‖ ≤ δ₀ →
      c ≤ ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫)
    (hSv : (∀ ζ ∈ S, c ≤ ⟪ζ, v⟫) ∨ ∀ ζ ∈ S, ⟪ζ, v⟫ ≤ -c)
    (hSg : (∀ ζ ∈ S, c ≤ ⟪ζ, ‖g₁‖⁻¹ • g₁⟫) ∨ ∀ ζ ∈ S, ⟪ζ, ‖g₁‖⁻¹ • g₁⟫ ≤ -c)
    (hdist : ∀ b m m', m ≠ m' → r₁ ≤ dist (x (b, m)) (x (b, m')) ∧
      dist (x (b, m)) (x (b, m')) ≤ r₂)
    (hdir : ∀ b m m', m ≠ m' →
      ‖(dist (x (b, m)) (x (b, m')))⁻¹ • (x (b, m) - x (b, m')) - n₀‖ ≤ δ₀ ∨
        ‖(dist (x (b, m)) (x (b, m')))⁻¹ • (x (b, m) - x (b, m')) + n₀‖ ≤ δ₀)
    (hK : ∀ b m m', m ≠ m' →
      |K (b, m) (b, m') - (⟪ξ (b, m), ξ (b, m')⟫ -
          d * ⟪ξ (b, m), (dist (x (b, m)) (x (b, m')))⁻¹ • (x (b, m) - x (b, m'))⟫ *
            ⟪ξ (b, m'), (dist (x (b, m)) (x (b, m')))⁻¹ • (x (b, m) - x (b, m'))⟫) /
          (A₀ * dist (x (b, m)) (x (b, m')) ^ d)| ≤
        Cm * dist (x (b, m)) (x (b, m')) ^ (-(d : ℝ) - 1 / 128))
    (hsmall : 2 * A₀ * Cm ≤ c * r₁ ^ (1 / 128 : ℝ))
    (hU : ∀ i, |U i - ⟪g₁, ξ i⟫| ≤ εU) (hεU : εU ≤ c * ‖g₁‖ / 2)
    (hV : ∀ i, V i = ⟪v, ξ i⟫) :
    (∀ b, (∀ m, 0 ≤ U (b, m)) ∨ ∀ m, U (b, m) ≤ 0) ∧
      (∀ b, (∀ m, 0 ≤ V (b, m)) ∨ ∀ m, V (b, m) ≤ 0) ∧
      (∀ i, c * ‖g₁‖ / 2 ≤ |U i|) ∧ (∀ i, |U i| ≤ (Cξ + c / 2) * ‖g₁‖) ∧
      (∀ i, c ≤ |V i|) ∧ (∀ i, |V i| ≤ Cξ * ‖v‖) ∧
      (∀ b m m', m ≠ m' → c / (2 * A₀) / r₂ ^ d ≤ K (b, m) (b, m')) ∧
      ∀ b m m', m ≠ m' → K (b, m) (b, m') ≤ ((1 + d) * Cξ ^ 2 + c / 2) / A₀ / r₁ ^ d := by
  have hg0 := norm_nonneg g₁
  obtain ⟨hU₁, hU₂, hU₃⟩ := sign_bounds_of_abs_sub_mul_le (Y := U)
    (a := fun i => ⟪ξ i, ‖g₁‖⁻¹ • g₁⟫) (A := ‖g₁‖) (c := c) (Ca := Cξ) (ε := εU) hg0
    (fun i => by rw [← inner_eq_norm_mul_inner_inv_norm_smul]; exact hU i)
    (hSg.imp (fun h i => h _ (hξS i)) (fun h i => h _ (hξS i)))
    (fun i => (abs_inner_inv_norm_smul_le g₁ (ξ i)).trans (hSC _ (hξS i)))
    (by linarith [mul_nonneg hc.le hg0])
  obtain ⟨hV₁, hV₂, hV₃⟩ := sign_bounds_of_abs_sub_mul_le (Y := V) (a := fun i => ⟪ξ i, v⟫)
    (A := 1) (c := c) (Ca := Cξ * ‖v‖) (ε := 0) zero_le_one
    (fun i => by rw [hV i, one_mul, real_inner_comm, sub_self, abs_zero])
    (hSv.imp (fun h i => h _ (hξS i)) (fun h i => h _ (hξS i)))
    (fun i => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hSC _ (hξS i)) (norm_nonneg v))) (by linarith)
  have hK' : ∀ b m m', m ≠ m' → c / (2 * A₀) / r₂ ^ d ≤ K (b, m) (b, m') ∧
      K (b, m) (b, m') ≤ ((1 + d) * Cξ ^ 2 + c / 2) / A₀ / r₁ ^ d := by
    intro b m m' hmm
    obtain ⟨hr₁r, hrr₂⟩ := hdist b m m' hmm
    set r := dist (x (b, m)) (x (b, m')) with hr
    have hr0 : 0 < r := hr₁.trans_le hr₁r
    have hw : ‖r⁻¹ • (x (b, m) - x (b, m'))‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, hr, dist_eq_norm,
        inv_mul_cancel₀ (by rw [← dist_eq_norm]; exact hr0.ne')]
    exact kernel_bounds_of_abs_sub_le hA₀ hc hr₁ hr₁r hrr₂
      (le_inner_sub_of_near hform (hξS _) (hξS _) hw (hdir b m m' hmm))
      (inner_sub_mul_inner_mul_inner_le (hSC _ (hξS _)) (hSC _ (hξS _)) hw d)
      (hK b m m' hmm) hsmall
  refine ⟨fun b => hU₁.imp (fun h m => h _) (fun h m => h _),
    fun b => hV₁.imp (fun h m => h _) (fun h m => h _), fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun b m m' hmm => (hK' b m m' hmm).1, fun b m m' hmm => (hK' b m m' hmm).2⟩
  · linarith [hU₂ i]
  · linarith [hU₃ i]
  · linarith [hV₂ i]
  · linarith [hV₃ i]

variable {J k d : ℕ}

/-- **The bounds `(slots)` for the moved slots.** Let `y` be the slots of
`SandpileBall.slotPoint` along the unit normal `n₀`, each moved by at most `ρ`, with `0 < l`,
`8 ρ ≤ l` and `4 ρ ≤ δ₀ l`. Under the hypotheses of `slots_bounds_of_dist` on `S`, `(mixed)`,
`U` and `V`, with `2 A₀ C_m ≤ c (3 l / 4)^{1/128}`: `U`, `V` have constant signs on each block,
`c |g₁| / 2 ≤ |U i| ≤ (C_ξ + c / 2) |g₁|`, `c ≤ |V i| ≤ C_ξ |v|`, and for distinct slots of one
block `c / (2 A₀) (k l)^{-d} ≤ K_ij ≤ ((1 + d) C_ξ² + c / 2) / A₀ (3 l / 4)^{-d}`. -/
theorem slots_bounds {x₀ e₁ e₂ n₀ v g₁ : E} {σ l ρ : ℝ} {N : ℕ} {y ξ : Fin J × Fin k → E}
    {K : Fin J × Fin k → Fin J × Fin k → ℝ} {U V : Fin J × Fin k → ℝ} {S : Set E}
    {A₀ Cm c Cξ δ₀ εU : ℝ} (hn₀ : ‖n₀‖ = 1) (hl : 0 < l) (hρl : 8 * ρ ≤ l)
    (hρδ : 4 * ρ ≤ δ₀ * l) (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n₀ σ l N i.1 i.2‖ ≤ ρ)
    (hA₀ : 0 < A₀) (hc : 0 < c) (hξS : ∀ i, ξ i ∈ S) (hSC : ∀ ζ ∈ S, ‖ζ‖ ≤ Cξ)
    (hform : ∀ ζ ∈ S, ∀ ζ' ∈ S, ∀ w : E, ‖w‖ = 1 → ‖w - n₀‖ ≤ δ₀ →
      c ≤ ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫)
    (hSv : (∀ ζ ∈ S, c ≤ ⟪ζ, v⟫) ∨ ∀ ζ ∈ S, ⟪ζ, v⟫ ≤ -c)
    (hSg : (∀ ζ ∈ S, c ≤ ⟪ζ, ‖g₁‖⁻¹ • g₁⟫) ∨ ∀ ζ ∈ S, ⟪ζ, ‖g₁‖⁻¹ • g₁⟫ ≤ -c)
    (hK : ∀ b m m', m ≠ m' →
      |K (b, m) (b, m') - (⟪ξ (b, m), ξ (b, m')⟫ -
          d * ⟪ξ (b, m), (dist (y (b, m)) (y (b, m')))⁻¹ • (y (b, m) - y (b, m'))⟫ *
            ⟪ξ (b, m'), (dist (y (b, m)) (y (b, m')))⁻¹ • (y (b, m) - y (b, m'))⟫) /
          (A₀ * dist (y (b, m)) (y (b, m')) ^ d)| ≤
        Cm * dist (y (b, m)) (y (b, m')) ^ (-(d : ℝ) - 1 / 128))
    (hsmall : 2 * A₀ * Cm ≤ c * (3 * l / 4) ^ (1 / 128 : ℝ))
    (hU : ∀ i, |U i - ⟪g₁, ξ i⟫| ≤ εU) (hεU : εU ≤ c * ‖g₁‖ / 2)
    (hV : ∀ i, V i = ⟪v, ξ i⟫) :
    (∀ b, (∀ m, 0 ≤ U (b, m)) ∨ ∀ m, U (b, m) ≤ 0) ∧
      (∀ b, (∀ m, 0 ≤ V (b, m)) ∨ ∀ m, V (b, m) ≤ 0) ∧
      (∀ i, c * ‖g₁‖ / 2 ≤ |U i|) ∧ (∀ i, |U i| ≤ (Cξ + c / 2) * ‖g₁‖) ∧
      (∀ i, c ≤ |V i|) ∧ (∀ i, |V i| ≤ Cξ * ‖v‖) ∧
      (∀ b m m', m ≠ m' → c / (2 * A₀) / (k * l) ^ d ≤ K (b, m) (b, m')) ∧
      ∀ b m m', m ≠ m' →
        K (b, m) (b, m') ≤ ((1 + d) * Cξ ^ 2 + c / 2) / A₀ / (3 * l / 4) ^ d := by
  have hδ : 4 * ρ / l ≤ δ₀ := by rwa [div_le_iff₀ hl]
  exact slots_bounds_of_dist hA₀ hc (by positivity) hξS hSC hform hSv hSg
    (fun b m m' hmm => slot_dist_bounds hn₀ hl.le hρl hy b hmm)
    (fun b m m' hmm => (slot_direction hn₀ hl hy b hmm).imp (fun h => h.trans hδ)
      (fun h => h.trans hδ)) hK hsmall hU hεU hV

end SandpileBall
