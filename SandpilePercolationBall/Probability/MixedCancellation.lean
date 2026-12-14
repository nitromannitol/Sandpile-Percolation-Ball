import SandpilePercolationBall.Probability.MixedCancellationTwins
import SandpilePercolationBall.Probability.MixedCancellationLast

/-!
# Cancellation from mixed differences

Let `X = (X_{b,c})` be independent Bernoulli bits indexed by `J` *blocks* `b` and `k` *colours*
(slots) `c`, with parameters `p` or `1 - p`, and let `Ψ(X) = ∑_S a_S X^S` be a real phase, written
as a multilinear polynomial with `X^S = ∏_{(b,c) ∈ S} X_{b,c}`. Suppose that

* the *full mixed difference* `A_b = a_{{b} × [k]}` of each block is at distance at least `δ`
  from `2πℤ`, and
* the *interactions*, the monomials which meet at least two blocks and contain every colour,
  satisfy `∑_S |a_S| 2 ^ #S ≤ ε_int`.

Then
`|E e^{iΨ}| ≤ ((1 - b_p (1 - q')) ^ J e^{ε_int}) ^ (1 / 2 ^ (k - 1))`, where
`b_p = (2 p (1 - p)) ^ (k - 1)` and `q' = max (1/2) (1 - 2 p (1 - p) δ² / π²)`.

The proof takes independent twins of the colour vectors `1, …, k - 1` and applies the
Cauchy–Schwarz inequality once for each of them (`norm_expect_exp_pow_le_twinDiff`):
`|E e^{iΨ}| ^ 2 ^ (k - 1) ≤ E_twins |E_k exp (i Δ_1 ⋯ Δ_{k-1} Ψ)|`.
Differencing a monomial in colour `c` multiplies it by `X^{S_c} - X'^{S_c} ∈ {-1, 0, 1}` and kills
it unless it contains colour `c`. After differencing, the coefficient of the last bit of block `b`
is `A_b ∏_{c<k} (X_{b,c} - X'_{b,c})`, which is `± A_b` when all twin bits of the block differ
(*active* blocks, probability `b_p` each, independently); the monomials which contain the last
colour, are not a full block and survive the differencing are interactions. The last average is
then bounded by `q' ^ #(active) e^{ε_int}` (`norm_sum_prod_bitWeight_exp_le`), and
`E q' ^ #(active) = (1 - b_p (1 - q')) ^ J` (`sum_twin_bitWeight_mul_pow_card`).

The statement is about finite sums with explicit Bernoulli weights; the phase is a finite
polynomial since there are finitely many monomials.

## Main definitions

* `SandpileBall.blockExpect`: expectation under independent Bernoulli bits `Fin J → Fin k → Bool`.
* `SandpileBall.slotMonomial`: the monomial `X^S`.
* `SandpileBall.fullBlock`: the set `{b} × [k]` of all bits of a block.
* `SandpileBall.interactionSet`: monomials meeting two blocks and containing every colour.
* `SandpileBall.bernoulliCharBound`: `q' = max (1/2) (1 - 2 p (1 - p) δ² / π²)`.

## Main statements

* `SandpileBall.norm_blockExpect_exp_le_of_charBound`: the bound with `q'` replaced by any
  `q ≥ 1/2` dominating the characteristic functions of the last bits at the `A_b`.
* `SandpileBall.norm_expect_exp_le_of_mixed`: the bound above.
* `SandpileBall.norm_expect_exp_le_exp_of_mixed`: the exponential form
  `|E e^{iΨ}| ≤ exp ((ε_int - J b_p min (1/2) (2 p (1 - p) δ² / π²)) / 2 ^ (k - 1))`.
-/

namespace SandpileBall

open Finset Complex Real

/-! ### Definitions -/

section Defs

variable {J k : ℕ}

/-- The expectation of `f` under independent Bernoulli bits `X b c` with parameters `pr b c`. -/
noncomputable def blockExpect (pr : Fin J → Fin k → ℝ) (f : (Fin J → Fin k → Bool) → ℂ) : ℂ :=
  ∑ X, ((∏ b, ∏ c, bitWeight (pr b c) (X b c) : ℝ) : ℂ) * f X

/-- The monomial `X^S = ∏_{(b, c) ∈ S} X b c` of a set `S` of bits. -/
noncomputable def slotMonomial (S : Finset (Fin J × Fin k)) (X : Fin J → Fin k → Bool) : ℝ :=
  ∏ x ∈ S, if X x.1 x.2 then 1 else 0

/-- The set `{b} × [k]` of all bits of the block `b`. -/
def fullBlock (b : Fin J) : Finset (Fin J × Fin k) :=
  {b} ×ˢ univ

/-- The *interactions*: sets of bits which meet at least two blocks and contain every colour. -/
def interactionSet (J k : ℕ) : Finset (Finset (Fin J × Fin k)) :=
  univ.filter fun S => (∀ c, ∃ x ∈ S, x.2 = c) ∧ ∃ x ∈ S, ∃ y ∈ S, x.1 ≠ y.1

/-- The bound `max (1/2) (1 - 2 p (1 - p) δ² / π²)` on the modulus of the characteristic function
of a Bernoulli bit with parameter `p` or `1 - p` at a frequency at distance at least `δ` from
`2πℤ`. -/
noncomputable def bernoulliCharBound (p δ : ℝ) : ℝ :=
  max (1 / 2) (1 - 2 * p * (1 - p) * δ ^ 2 / π ^ 2)

/-- The factor of `X^S` contributed by the bits of colour `c`, as a function of the colour
vector `v = X · c`. -/
noncomputable def colourFactor (S : Finset (Fin J × Fin k)) (c : Fin k) (v : Fin J → Bool) : ℝ :=
  ∏ b ∈ univ.filter (fun b => (b, c) ∈ S), if v b then 1 else 0

theorem slotMonomial_eq_prod_colourFactor (S : Finset (Fin J × Fin k))
    (X : Fin J → Fin k → Bool) :
    slotMonomial S X = ∏ c, colourFactor S c (fun b => X b c) := by
  rw [slotMonomial, ← Fintype.prod_ite_mem S, Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  rw [colourFactor, prod_filter]

theorem colourFactor_nonneg (S : Finset (Fin J × Fin k)) (c : Fin k) (v : Fin J → Bool) :
    0 ≤ colourFactor S c v :=
  prod_nonneg fun b _ => by split <;> norm_num

theorem colourFactor_le_one (S : Finset (Fin J × Fin k)) (c : Fin k) (v : Fin J → Bool) :
    colourFactor S c v ≤ 1 :=
  prod_le_one₀ (fun b _ => by split <;> norm_num) fun b _ => by split <;> norm_num

theorem colourFactor_eq_one {S : Finset (Fin J × Fin k)} {c : Fin k} (h : ∀ x ∈ S, x.2 ≠ c)
    (v : Fin J → Bool) : colourFactor S c v = 1 := by
  rw [colourFactor, filter_false_of_mem fun b _ hb => h _ hb rfl, prod_empty]

theorem colourFactor_fullBlock (b : Fin J) (c : Fin k) (v : Fin J → Bool) :
    colourFactor (fullBlock b) c v = if v b then 1 else 0 := by
  have : univ.filter (fun b' => (b', c) ∈ (fullBlock b : Finset (Fin J × Fin k))) = {b} := by
    ext b'
    simp [fullBlock, eq_comm]
  rw [colourFactor, this, prod_singleton]

theorem fullBlock_notMem_interactionSet (b : Fin J) :
    (fullBlock b : Finset (Fin J × Fin k)) ∉ interactionSet J k := by
  simp only [interactionSet, mem_filter, mem_univ, true_and, fullBlock, mem_product,
    mem_singleton, not_and, not_exists]
  intro _ x hx y hy
  rw [hx.1, hy.1]
  exact fun h => h rfl

theorem fullBlock_injective (k : ℕ) [NeZero k] :
    Function.Injective (fullBlock : Fin J → Finset (Fin J × Fin k)) := by
  intro b b' h
  have : ((b, 0) : Fin J × Fin k) ∈ fullBlock b' := h ▸ by simp [fullBlock]
  exact (by simpa [fullBlock] using this : b' = b).symm

/-- A set of bits containing a bit of the last colour and bits of all other colours which is
neither an interaction nor a full block does not exist. -/
theorem exists_not_colour_of_notMem {k : ℕ} {S : Finset (Fin J × Fin (k + 1))}
    (hI : S ∉ interactionSet J (k + 1)) (hB : S ∉ univ.image fullBlock) :
    (∀ x ∈ S, x.2 ≠ Fin.last k) ∨ ∃ c : Fin k, ∀ x ∈ S, x.2 ≠ c.castSucc := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x₀, hx₀, hx₀l⟩, hcol⟩ := hcon
  have hall : ∀ c : Fin (k + 1), ∃ x ∈ S, x.2 = c := by
    intro c
    induction c using Fin.lastCases with
    | last => exact ⟨x₀, hx₀, hx₀l⟩
    | cast c => exact hcol c
  have hsingle : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 := by
    simp only [interactionSet, mem_filter, mem_univ, true_and, not_and, not_exists,
      not_not] at hI
    exact hI hall
  refine hB (mem_image.2 ⟨x₀.1, mem_univ _, ?_⟩)
  ext ⟨b, c⟩
  simp only [fullBlock, mem_product, mem_singleton, mem_univ, and_true]
  constructor
  · rintro rfl
    obtain ⟨y, hy, hyc⟩ := hall c
    have := hsingle y hy x₀ hx₀
    rw [← hyc, ← this]
    exact hy
  · intro h
    exact hsingle _ h x₀ hx₀

end Defs

/-! ### Splitting off the last colour -/

section Core

variable {J k : ℕ}

/-- Configurations of `J` blocks with `k + 1` colours, as the first `k` colour vectors and the
last colour vector. -/
def snocColourEquiv (J k : ℕ) :
    (Fin k → Fin J → Bool) × (Fin J → Bool) ≃ (Fin J → Fin (k + 1) → Bool) where
  toFun y b := Fin.snoc (α := fun _ => Bool) (fun c => y.1 c b) (y.2 b)
  invFun X := (fun c b => X b c.castSucc, fun b => X b (Fin.last k))
  left_inv y := by
    ext <;> simp
  right_inv X := by
    funext b
    exact Fin.snoc_init_self (α := fun _ => Bool) (X b)

@[simp]
theorem snocColourEquiv_castSucc (y : Fin k → Fin J → Bool) (z : Fin J → Bool) (b : Fin J)
    (c : Fin k) : snocColourEquiv J k (y, z) b c.castSucc = y c b := by
  simp [snocColourEquiv]

@[simp]
theorem snocColourEquiv_last (y : Fin k → Fin J → Bool) (z : Fin J → Bool) (b : Fin J) :
    snocColourEquiv J k (y, z) b (Fin.last k) = z b := by
  simp [snocColourEquiv]

/-- The expectation over `k + 1` colours as an expectation over the first `k` colour vectors
followed by an expectation over the last one. -/
theorem blockExpect_eq_sum_snoc (pr : Fin J → Fin (k + 1) → ℝ)
    (f : (Fin J → Fin (k + 1) → Bool) → ℂ) :
    blockExpect pr f = ∑ y : Fin k → Fin J → Bool,
      ((∏ c, ∏ b, bitWeight (pr b c.castSucc) (y c b) : ℝ) : ℂ) *
        ∑ z : Fin J → Bool, ((∏ b, bitWeight (pr b (Fin.last k)) (z b) : ℝ) : ℂ) *
          f (snocColourEquiv J k (y, z)) := by
  rw [blockExpect, ← (snocColourEquiv J k).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hw : ∏ b, ∏ c, bitWeight (pr b c) (snocColourEquiv J k (y, z) b c) =
      (∏ c, ∏ b, bitWeight (pr b c.castSucc) (y c b)) *
        ∏ b, bitWeight (pr b (Fin.last k)) (z b) := by
    simp only [Fin.prod_univ_castSucc, snocColourEquiv_castSucc, snocColourEquiv_last,
      prod_mul_distrib]
    rw [prod_comm]
  rw [hw]
  push_cast
  ring

/-- The differenced factor `∏_{c < k} (X^{S_c} - X'^{S_c})` of the monomial `X^S` in the twins
`y`, `y'` of the first `k` colour vectors. -/
noncomputable def twinFactor (S : Finset (Fin J × Fin (k + 1))) (y y' : Fin k → Fin J → Bool) :
    ℝ :=
  ∏ c : Fin k, (colourFactor S c.castSucc (y c) - colourFactor S c.castSucc (y' c))

theorem twinFactor_eq_zero {S : Finset (Fin J × Fin (k + 1))}
    (h : ∃ c : Fin k, ∀ x ∈ S, x.2 ≠ c.castSucc) (y y' : Fin k → Fin J → Bool) :
    twinFactor S y y' = 0 := by
  obtain ⟨c, hc⟩ := h
  exact prod_eq_zero (mem_univ c) (by rw [colourFactor_eq_one hc, colourFactor_eq_one hc,
    sub_self])

theorem abs_twinFactor_le_one (S : Finset (Fin J × Fin (k + 1)))
    (y y' : Fin k → Fin J → Bool) : |twinFactor S y y'| ≤ 1 := by
  rw [twinFactor, abs_prod]
  refine prod_le_one₀ (fun c _ => abs_nonneg _) fun c _ => ?_
  rw [abs_sub_le_iff]
  constructor <;> linarith [colourFactor_nonneg S c.castSucc (y c),
    colourFactor_le_one S c.castSucc (y c), colourFactor_nonneg S c.castSucc (y' c),
    colourFactor_le_one S c.castSucc (y' c)]

/-- On an active block, all of whose twin bits differ, the differenced factor is `±1`. -/
theorem twinFactor_fullBlock {b : Fin J} {y y' : Fin k → Fin J → Bool}
    (hb : ∀ c, y c b ≠ y' c b) :
    twinFactor (fullBlock b) y y' = 1 ∨ twinFactor (fullBlock b) y y' = -1 := by
  have h : |twinFactor (fullBlock b) y y'| = 1 := by
    rw [twinFactor, abs_prod]
    refine prod_eq_one fun c _ => ?_
    rw [colourFactor_fullBlock, colourFactor_fullBlock]
    have := hb c
    revert this
    cases y c b <;> cases y' c b <;> simp
  exact (abs_eq zero_le_one).1 h

/-- The twin-differenced phase of a multilinear polynomial. -/
theorem twinDiff_phase (a : Finset (Fin J × Fin (k + 1)) → ℝ)
    (Ψ : (Fin J → Fin (k + 1) → Bool) → ℝ) (hΨ : ∀ X, Ψ X = ∑ S, a S * slotMonomial S X)
    (y y' : Fin k → Fin J → Bool) (z : Fin J → Bool) :
    twinDiff k (fun y z => Ψ (snocColourEquiv J k (y, z))) y y' z =
      ∑ S, twinFactor S y y' * (a S * colourFactor S (Fin.last k) z) := by
  have hfun : (fun (y : Fin k → Fin J → Bool) (z : Fin J → Bool) =>
      Ψ (snocColourEquiv J k (y, z))) = fun y z => ∑ S,
        (∏ c : Fin k, colourFactor S c.castSucc (y c)) * (a S * colourFactor S (Fin.last k) z) := by
    funext y z
    rw [hΨ]
    refine sum_congr rfl fun S _ => ?_
    rw [slotMonomial_eq_prod_colourFactor, Fin.prod_univ_castSucc]
    simp only [snocColourEquiv_castSucc, snocColourEquiv_last]
    ring
  rw [hfun, twinDiff_sum]
  refine sum_congr rfl fun S _ => ?_
  exact twinDiff_prod_mul k (fun c v => colourFactor S c.castSucc v)
    (fun z => a S * colourFactor S (Fin.last k) z) y y' z

/-- After differencing, the phase is a constant, plus `∑_b A_b d_b z_b` from the full blocks,
plus the interactions. Here `d S` is any coefficient vanishing on monomials which miss one of the
first `k` colours. -/
theorem sum_mul_colourFactor_last_eq (a d : Finset (Fin J × Fin (k + 1)) → ℝ)
    (hd : ∀ S : Finset (Fin J × Fin (k + 1)), (∃ c : Fin k, ∀ x ∈ S, x.2 ≠ c.castSucc) →
      d S = 0) (z : Fin J → Bool) :
    ∑ S, d S * (a S * colourFactor S (Fin.last k) z) =
      (∑ S ∈ (univ.filter (· ∉ interactionSet J (k + 1))).filter (· ∉ univ.image fullBlock),
        a S * d S) +
      ∑ b, a (fullBlock b) * d (fullBlock b) * (if z b then 1 else 0) +
      ∑ S ∈ interactionSet J (k + 1), a S * d S *
        ∏ b ∈ univ.filter (fun b => (b, Fin.last k) ∈ S), (if z b then 1 else 0) := by
  set I := interactionSet J (k + 1) with hIdef
  have hI : univ.filter (· ∈ I) = I := by
    ext S
    simp
  have hB : (univ.filter (· ∉ I)).filter (· ∈ univ.image fullBlock) = univ.image fullBlock := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image, and_iff_right_iff_imp,
      forall_exists_index]
    rintro b rfl
    exact fullBlock_notMem_interactionSet b
  rw [← sum_filter_add_sum_filter_not univ (· ∈ I),
    ← sum_filter_add_sum_filter_not (univ.filter (· ∉ I)) (· ∈ univ.image fullBlock), hI, hB,
    sum_image fun b _ b' _ h => fullBlock_injective (k + 1) h]
  have h₁ : ∑ S ∈ I, d S * (a S * colourFactor S (Fin.last k) z) = ∑ S ∈ I, a S * d S *
      ∏ b ∈ univ.filter (fun b => (b, Fin.last k) ∈ S), (if z b then 1 else 0) :=
    sum_congr rfl fun S _ => by rw [colourFactor]; ring
  have h₂ : ∑ b, d (fullBlock b) * (a (fullBlock b) * colourFactor (fullBlock b) (Fin.last k) z) =
      ∑ b, a (fullBlock b) * d (fullBlock b) * (if z b then 1 else 0) :=
    sum_congr rfl fun b _ => by rw [colourFactor_fullBlock]; ring
  have h₃ : ∑ S ∈ (univ.filter (· ∉ I)).filter (· ∉ univ.image fullBlock),
      d S * (a S * colourFactor S (Fin.last k) z) =
      ∑ S ∈ (univ.filter (· ∉ I)).filter (· ∉ univ.image fullBlock), a S * d S := by
    refine sum_congr rfl fun S hS => ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    rcases exists_not_colour_of_notMem hS.1 hS.2 with h | h
    · rw [colourFactor_eq_one h]
      ring
    · rw [hd S h]
      ring
  rw [h₁, h₂, h₃]
  ring

theorem card_filter_mem_le (S : Finset (Fin J × Fin k)) (c : Fin k) :
    (univ.filter fun b => (b, c) ∈ S).card ≤ S.card :=
  card_le_card_of_injOn (fun b => (b, c)) (fun b hb => by simpa using hb)
    fun b _ b' _ h => (Prod.mk.inj h).1

/-- The characteristic function of a Bernoulli bit at `-A` has the same modulus as at `A`. -/
theorem norm_one_sub_add_mul_exp_neg (ρ A : ℝ) :
    ‖((1 - ρ : ℝ) : ℂ) + ρ * exp ((-A : ℝ) * I)‖ = ‖((1 - ρ : ℝ) : ℂ) + ρ * exp (A * I)‖ := by
  rw [← Complex.norm_conj]
  congr 1
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-! ### The cancellation lemma -/

/-- **Cancellation from mixed differences, with a characteristic-function bound.** Let the bits
`X b c`, `b < J`, `c ≤ k`, be independent Bernoulli with parameters `p` or `1 - p`, and
`Ψ X = ∑_S a_S X^S`. Suppose that the characteristic function of the last bit of each block at the
full mixed difference `a (fullBlock b)` has modulus at most `q ≥ 1/2`, and that the interactions
satisfy `∑_S |a_S| 2 ^ #S ≤ ε_int`. Then
`‖E e^{iΨ}‖ ≤ ((1 - (2 p (1 - p)) ^ k (1 - q)) ^ J e^{ε_int}) ^ (1 / 2 ^ k)`. -/
theorem norm_blockExpect_exp_le_of_charBound {J k : ℕ} {p q εint : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (pr : Fin J → Fin (k + 1) → ℝ) (hpr : ∀ b c, pr b c = p ∨ pr b c = 1 - p)
    (hq : 1 / 2 ≤ q) (Ψ : (Fin J → Fin (k + 1) → Bool) → ℝ)
    (a : Finset (Fin J × Fin (k + 1)) → ℝ) (hΨ : ∀ X, Ψ X = ∑ S, a S * slotMonomial S X)
    (hA : ∀ b, ‖((1 - pr b (Fin.last k) : ℝ) : ℂ) +
      pr b (Fin.last k) * exp (a (fullBlock b) * I)‖ ≤ q)
    (hint : ∑ S ∈ interactionSet J (k + 1), |a S| * 2 ^ S.card ≤ εint) :
    ‖blockExpect pr fun X => exp (Ψ X * I)‖ ≤
      ((1 - (2 * p * (1 - p)) ^ k * (1 - q)) ^ J * Real.exp εint) ^ ((1 : ℝ) / 2 ^ k) := by
  have hpr₀ : ∀ b c, 0 ≤ pr b c := fun b c => by
    rcases hpr b c with h | h <;> rw [h] <;> linarith
  have hpr₁ : ∀ b c, pr b c ≤ 1 := fun b c => by
    rcases hpr b c with h | h <;> rw [h] <;> linarith
  have hprp : ∀ b c, 2 * pr b c * (1 - pr b c) = 2 * p * (1 - p) := fun b c => by
    rcases hpr b c with h | h <;> rw [h]
    ring
  set μ : Fin k → (Fin J → Bool) → ℝ := fun c v => ∏ b, bitWeight (pr b c.castSucc) (v b)
    with hμ
  set ν : (Fin J → Bool) → ℝ := fun z => ∏ b, bitWeight (pr b (Fin.last k)) (z b) with hν
  have hμ₀ : ∀ c v, 0 ≤ μ c v := fun c v =>
    prod_bitWeight_nonneg (fun b => hpr₀ b _) (fun b => hpr₁ b _) v
  have hμ₁ : ∀ c, ∑ v, μ c v = 1 := fun c => sum_prod_bitWeight _
  have hν₀ : ∀ z, 0 ≤ ν z := fun z =>
    prod_bitWeight_nonneg (fun b => hpr₀ b _) (fun b => hpr₁ b _) z
  have hν₁ : ∑ z, ν z = 1 := sum_prod_bitWeight _
  set Ψ' : (Fin k → Fin J → Bool) → (Fin J → Bool) → ℝ :=
    fun y z => Ψ (snocColourEquiv J k (y, z)) with hΨ'
  have hE : blockExpect pr (fun X => exp (Ψ X * I)) = ∑ y : Fin k → Fin J → Bool,
      ((∏ c, μ c (y c) : ℝ) : ℂ) * ∑ z, (ν z : ℂ) * exp (Ψ' y z * I) :=
    blockExpect_eq_sum_snoc pr _
  have hCS := norm_expect_exp_pow_le_twinDiff ν hν₀ hν₁ k μ hμ₀ hμ₁ Ψ'
  rw [← hE] at hCS
  -- the last average, for fixed twins
  have hlast : ∀ y y' : Fin k → Fin J → Bool,
      ‖∑ z, (ν z : ℂ) * exp (twinDiff k Ψ' y y' z * I)‖ ≤
        q ^ (univ.filter fun b => ∀ c, y c b ≠ y' c b).card * Real.exp εint := by
    intro y y'
    have hθ : ∀ b ∈ univ.filter fun b => ∀ c, y c b ≠ y' c b,
        ‖((1 - pr b (Fin.last k) : ℝ) : ℂ) + pr b (Fin.last k) *
          exp ((a (fullBlock b) * twinFactor (fullBlock b) y y' : ℝ) * I)‖ ≤ q := by
      intro b hb
      rcases twinFactor_fullBlock (mem_filter.1 hb).2 with h | h
      · rw [h, mul_one]
        exact hA b
      · rw [h, mul_neg_one, norm_one_sub_add_mul_exp_neg]
        exact hA b
    have h := norm_sum_prod_bitWeight_exp_le (fun b => pr b (Fin.last k)) (fun b => hpr₀ b _)
      (fun b => hpr₁ b _) hq (univ.filter fun b => ∀ c, y c b ≠ y' c b)
      (fun b => a (fullBlock b) * twinFactor (fullBlock b) y y') hθ (interactionSet J (k + 1))
      (fun S => a S * twinFactor S y y') (fun S => univ.filter fun b => (b, Fin.last k) ∈ S)
      (∑ S ∈ (univ.filter (· ∉ interactionSet J (k + 1))).filter (· ∉ univ.image fullBlock),
        a S * twinFactor S y y') (fun z => twinDiff k Ψ' y y' z) (fun z => by
          rw [hΨ', twinDiff_phase a Ψ hΨ, sum_mul_colourFactor_last_eq a _
            (fun S hS => twinFactor_eq_zero hS y y')])
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (pow_nonneg (by linarith) _))
    refine le_trans (sum_le_sum fun S _ => ?_) hint
    rw [abs_mul]
    have h₁ : |a S| * |twinFactor S y y'| ≤ |a S| :=
      mul_le_of_le_one_right (abs_nonneg _) (abs_twinFactor_le_one S y y')
    have h₂ : (2 : ℝ) ^ (univ.filter fun b => (b, Fin.last k) ∈ S).card ≤ 2 ^ S.card :=
      pow_le_pow_right₀ one_le_two (card_filter_mem_le S _)
    exact mul_le_mul h₁ h₂ (pow_nonneg zero_le_two _) (abs_nonneg _)
  -- the twin average
  have havg : ∑ y : Fin k → Fin J → Bool, ∑ y' : Fin k → Fin J → Bool,
      (∏ c, μ c (y c)) * (∏ c, μ c (y' c)) *
        (q ^ (univ.filter fun b => ∀ c, y c b ≠ y' c b).card * Real.exp εint) =
      (1 - (2 * p * (1 - p)) ^ k * (1 - q)) ^ J * Real.exp εint := by
    have h := sum_twin_bitWeight_mul_pow_card (fun (b : Fin J) (c : Fin k) => pr b c.castSucc) q
    simp only [hprp, prod_const, card_univ, Fintype.card_fin] at h
    have h' : ∑ y : Fin k → Fin J → Bool, ∑ y' : Fin k → Fin J → Bool,
        (∏ c, μ c (y c)) * (∏ c, μ c (y' c)) *
          q ^ (univ.filter fun b => ∀ c, y c b ≠ y' c b).card =
        (1 - (2 * p * (1 - p)) ^ k * (1 - q)) ^ J := by
      convert h
    rw [← h', sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y' _ => ?_
    ring
  have hpow : ‖blockExpect pr fun X => exp (Ψ X * I)‖ ^ 2 ^ k ≤
      (1 - (2 * p * (1 - p)) ^ k * (1 - q)) ^ J * Real.exp εint := by
    refine hCS.trans (le_trans (sum_le_sum fun y _ => sum_le_sum fun y' _ => ?_) havg.le)
    exact mul_le_mul_of_nonneg_left (hlast y y')
      (mul_nonneg (prod_nonneg fun c _ => hμ₀ _ _) (prod_nonneg fun c _ => hμ₀ _ _))
  -- taking roots
  have h2k : ((2 ^ k : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 2 ^ k := by
    push_cast
    rw [one_div]
  calc ‖blockExpect pr fun X => exp (Ψ X * I)‖ =
        (‖blockExpect pr fun X => exp (Ψ X * I)‖ ^ 2 ^ k) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero k two_ne_zero)).symm
    _ ≤ ((1 - (2 * p * (1 - p)) ^ k * (1 - q)) ^ J * Real.exp εint) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = _ := by rw [h2k]

/-- If `0 ≤ p ≤ 1` and `θ` is at distance at least `δ ≥ 0` from `2πℤ`, the characteristic
function of a Bernoulli bit with parameter `p` or `1 - p` at `θ` has modulus at most
`bernoulliCharBound p δ`. -/
theorem norm_one_sub_add_mul_exp_le_bernoulliCharBound {p ρ θ δ : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (hρ : ρ = p ∨ ρ = 1 - p) (hδ : 0 ≤ δ) (hθ : ∀ n : ℤ, δ ≤ |θ - 2 * π * n|) :
    ‖((1 - ρ : ℝ) : ℂ) + ρ * exp (θ * I)‖ ≤ bernoulliCharBound p δ := by
  have hρ₀ : 0 ≤ ρ := by rcases hρ with h | h <;> rw [h] <;> linarith
  have hρ₁ : ρ ≤ 1 := by rcases hρ with h | h <;> rw [h] <;> linarith
  have hρp : ρ * (1 - ρ) = p * (1 - p) := by rcases hρ with rfl | rfl <;> ring
  refine (norm_one_sub_add_mul_exp_le hρ₀ hρ₁ hδ hθ).trans (le_of_eq_of_le ?_ (le_max_right _ _))
  rw [mul_assoc 2 ρ, hρp, ← mul_assoc]

theorem one_sub_bernoulliCharBound (p δ : ℝ) :
    1 - bernoulliCharBound p δ = min (1 / 2) (2 * p * (1 - p) * δ ^ 2 / π ^ 2) := by
  rw [bernoulliCharBound, ← min_sub_sub_left]
  norm_num

/-- **Cancellation from mixed differences.** Let the bits `X b c`, `b < J`, `c < k`, be
independent Bernoulli with parameters `p` or `1 - p`, and `Ψ X = ∑_S a_S X^S`. Suppose that the
full mixed difference `A_b = a (fullBlock b)` of each block is at distance at least `δ ≥ 0` from
`2πℤ`, and that the interactions satisfy `∑_S |a_S| 2 ^ #S ≤ ε_int`. Then
`‖E e^{iΨ}‖ ≤ ((1 - b_p (1 - q')) ^ J e^{ε_int}) ^ (1 / 2 ^ (k - 1))` with
`b_p = (2 p (1 - p)) ^ (k - 1)` and `q' = bernoulliCharBound p δ`. -/
theorem norm_expect_exp_le_of_mixed {J k : ℕ} (hk : 0 < k) {p δ εint : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (pr : Fin J → Fin k → ℝ) (hpr : ∀ b c, pr b c = p ∨ pr b c = 1 - p)
    (Ψ : (Fin J → Fin k → Bool) → ℝ) (a : Finset (Fin J × Fin k) → ℝ)
    (hΨ : ∀ X, Ψ X = ∑ S, a S * slotMonomial S X) (hδ : 0 ≤ δ)
    (hA : ∀ b, ∀ n : ℤ, δ ≤ |a (fullBlock b) - 2 * π * n|)
    (hint : ∑ S ∈ interactionSet J k, |a S| * 2 ^ S.card ≤ εint) :
    ‖blockExpect pr fun X => exp (Ψ X * I)‖ ≤
      ((1 - (2 * p * (1 - p)) ^ (k - 1) * (1 - bernoulliCharBound p δ)) ^ J *
        Real.exp εint) ^ ((1 : ℝ) / 2 ^ (k - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact norm_blockExpect_exp_le_of_charBound hp₀ hp₁ pr hpr (le_max_left _ _) Ψ a hΨ
    (fun b => norm_one_sub_add_mul_exp_le_bernoulliCharBound hp₀ hp₁ (hpr b _) hδ (hA b)) hint

/-- **Cancellation from mixed differences, exponential form.** Under the hypotheses of
`norm_expect_exp_le_of_mixed`,
`‖E e^{iΨ}‖ ≤ exp ((ε_int - J (2 p (1 - p)) ^ (k - 1) min (1/2) (2 p (1 - p) δ² / π²)) /
2 ^ (k - 1))`. -/
theorem norm_expect_exp_le_exp_of_mixed {J k : ℕ} (hk : 0 < k) {p δ εint : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (pr : Fin J → Fin k → ℝ) (hpr : ∀ b c, pr b c = p ∨ pr b c = 1 - p)
    (Ψ : (Fin J → Fin k → Bool) → ℝ) (a : Finset (Fin J × Fin k) → ℝ)
    (hΨ : ∀ X, Ψ X = ∑ S, a S * slotMonomial S X) (hδ : 0 ≤ δ)
    (hA : ∀ b, ∀ n : ℤ, δ ≤ |a (fullBlock b) - 2 * π * n|)
    (hint : ∑ S ∈ interactionSet J k, |a S| * 2 ^ S.card ≤ εint) :
    ‖blockExpect pr fun X => exp (Ψ X * I)‖ ≤
      Real.exp ((εint - J * (2 * p * (1 - p)) ^ (k - 1) *
        min (1 / 2) (2 * p * (1 - p) * δ ^ 2 / π ^ 2)) / 2 ^ (k - 1)) := by
  set m := min (1 / 2) (2 * p * (1 - p) * δ ^ 2 / π ^ 2) with hm
  set β := (2 * p * (1 - p)) ^ (k - 1) with hβ
  have hpp : 0 ≤ 2 * p * (1 - p) := by
    have : 0 ≤ p * (1 - p) := mul_nonneg hp₀ (by linarith)
    linarith
  have hpp₁ : 2 * p * (1 - p) ≤ 1 := by
    have h₁ : 2 * p * (1 - p) = (1 - (2 * p - 1) ^ 2) / 2 := by ring
    rw [h₁]
    linarith [sq_nonneg (2 * p - 1)]
  have hβ₀ : 0 ≤ β := pow_nonneg hpp _
  have hβ₁ : β ≤ 1 := pow_le_one₀ hpp hpp₁
  have hm₀ : 0 ≤ m := le_min (by norm_num) (by positivity)
  have hm₁ : m ≤ 1 / 2 := min_le_left _ _
  have hbase₀ : 0 ≤ 1 - β * m := by
    have : β * m ≤ 1 * (1 / 2) := mul_le_mul hβ₁ hm₁ hm₀ zero_le_one
    linarith
  have h := norm_expect_exp_le_of_mixed hk hp₀ hp₁ pr hpr Ψ a hΨ hδ hA hint
  rw [one_sub_bernoulliCharBound, ← hm, ← hβ] at h
  refine h.trans ?_
  have hexp : (1 - β * m) ^ J * Real.exp εint ≤ Real.exp (εint - J * β * m) := by
    calc (1 - β * m) ^ J * Real.exp εint ≤ Real.exp (-(β * m)) ^ J * Real.exp εint := by
          gcongr
          linarith [Real.add_one_le_exp (-(β * m))]
      _ = Real.exp (εint - J * β * m) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          ring_nf
  calc ((1 - β * m) ^ J * Real.exp εint) ^ ((1 : ℝ) / 2 ^ (k - 1))
      ≤ Real.exp (εint - J * β * m) ^ ((1 : ℝ) / 2 ^ (k - 1)) :=
        Real.rpow_le_rpow (mul_nonneg (pow_nonneg hbase₀ _) (Real.exp_pos _).le) hexp
          (by positivity)
    _ = Real.exp ((εint - J * β * m) / 2 ^ (k - 1)) := by
        rw [← Real.exp_mul, mul_one_div]

end Core

end SandpileBall
