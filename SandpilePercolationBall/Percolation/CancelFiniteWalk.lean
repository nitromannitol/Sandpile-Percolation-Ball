import SandpilePercolationBall.LinearAlgebra.BlockWalksCancel
import SandpilePercolationBall.LinearAlgebra.EndpointReplacementMixed

/-!
# Cancellation for a phase given by two walk series

Let the positions be `Fin J × Fin (n + 1)`: `J` blocks of `n + 1` slots each. Consider two walk
systems with the same bits `X i ∈ {0, 1}`: a perturbed one with data `a'`, `K'` and a reference
one with data `a`, `K`. The phase `∑ᵢ U' i Z' i + ∑_z ∑ᵢ U z i Z z i` built from the solution `Z'`
of the first system and the solutions `Z z` of the second system with several right-hand sides is
the sum over the walks of `(endpoint term of the first system + endpoint term of the second) ·
X^{visited}`, with endpoint factors `U' i V' l` and `∑_z U z i V z l`.

For a phase `Ψ X = Ψ₀ + ∑_w (T'_w + T_w) X^{visited w}`, where `T'_w` are the walk terms of
`a'`, `K'` with endpoint factor `F'` and `T_w` those of `a`, `K` with endpoint factor `G`, the
multilinear form `a = walkPhaseCoeff Ψ₀ (T' + T)` satisfies:

* the full mixed difference of each block is at distance at least `δ / 4` from `2πℤ`, when
  `F' ≈ F` and `F + G ≈ U V` with `U`, `V` of constant signs on each block
  (`SandpileBall.mixed_difference_endpoint_replacement_le_abs_sub`);
* the interactions are bounded by the long walks with a jump between blocks of each of the two
  series.

The cancellation lemma `SandpileBall.norm_expect_exp_le_of_mixed` then bounds `|E e^{iΨ}|`.

## Main statements

* `SandpileBall.hasSum_endpointWalkTerm_add_sum`: the walk series of the phase of two walk
  systems.
* `SandpileBall.le_abs_walkPhaseCoeff_fullBlock_endpoint_sub`: the full mixed differences.
* `SandpileBall.sum_interactionSet_abs_walkPhaseCoeff_endpoint_add_le`: the interaction bound.
* `SandpileBall.norm_blockExpect_exp_endpoint_walk_phase_le`: the resulting cancellation bound.
-/

open Finset Real

namespace SandpileBall

/-- **The walk series of two walk systems.** Let `X i ∈ {0, 1}`, let `Z'` solve
`Z' i = a' i X i (V' i - ∑_{j ≠ i} K' i j Z' j)` and, for each `z ∈ Zs`, let `Z z` solve
`Z z i = a i X i (V z i - ∑_{j ≠ i} K i j Z z j)`, where the off-diagonal row sums of
`diag a' · K'` and `diag a · K` are at most `q' < 1` and `q < 1`. Then
`∑ᵢ U' i Z' i + ∑_z ∑ᵢ U z i Z z i` is the sum over the walks `w` of
`(T'_w + T_w) ∏_{i visited} X i`, where `T'_w` is the walk term of `a'`, `K'` with endpoint factor
`U' i V' l` and `T_w` the walk term of `a`, `K` with endpoint factor `∑_z U z i V z l`. -/
theorem hasSum_endpointWalkTerm_add_sum {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (Zs : Finset β) {a a' X U' V' Z' : ι → ℝ} {K K' : ι → ι → ℝ} {U V Z : β → ι → ℝ}
    {q q' : ℝ} (hq : q < 1) (hq' : q' < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hrow' : ∀ i, ∑ j ∈ univ.erase i, |a' i * K' i j| ≤ q')
    (hX : ∀ i, X i = 0 ∨ X i = 1)
    (hZ' : ∀ i, Z' i = a' i * X i * (V' i - ∑ j ∈ univ.erase i, K' i j * Z' j))
    (hZ : ∀ z ∈ Zs, ∀ i, Z z i = a i * X i * (V z i - ∑ j ∈ univ.erase i, K i j * Z z j)) :
    HasSum (fun w : SiteWalk ι => (endpointWalkTerm a' K' (fun i l => U' i * V' l) w.2.1 +
        endpointWalkTerm a K (fun i l => ∑ z ∈ Zs, U z i * V z l) w.2.1) *
          ∏ i ∈ univ.image w.2.1, X i)
      (∑ i, U' i * Z' i + ∑ z ∈ Zs, ∑ i, U z i * Z z i) := by
  have hrown : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q := by
    simpa only [Real.norm_eq_abs] using hrow
  have hrown' : ∀ i, ∑ j ∈ univ.erase i, ‖a' i * K' i j‖ ≤ q' := by
    simpa only [Real.norm_eq_abs] using hrow'
  have h₁ := hasSum_walkTerm_mul_prod_visited hq' hX hrown' hZ' U'
  have h₂ := hasSum_sum fun z hz => hasSum_walkTerm_mul_prod_visited hq hX hrown (hZ z hz) (U z)
  convert h₁.add h₂ using 1
  funext w
  have hlin : endpointWalkTerm a K (fun i l => ∑ z ∈ Zs, U z i * V z l) w.2.1 =
      ∑ z ∈ Zs, walkTerm a K (U z) (V z) w.2.1 := by
    simp only [walkTerm_eq_endpointWalkTerm, endpointWalkTerm, mul_sum, sum_mul]
  rw [hlin, add_mul, sum_mul, walkTerm_eq_endpointWalkTerm]

section Block

variable {J n : ℕ}

/-- **The full mixed differences after the replacement of endpoints.** Let `U`, `V` have constant
signs on each block with `mU ≤ |U| ≤ MU`, `mV ≤ |V| ≤ MV`, let `c₀ ≤ K ≤ C₀` between distinct
slots of a block (`c₀ ≥ 0`), `τ₀ ≤ |a| ≤ 1`, and let the off-diagonal row sums of `diag a · K` and
`diag a' · K'` be at most `q < 1` and `q' < 1`. Let `a'`, `K'` (between distinct slots of a block)
and `F'` (on each block) have relative error at most `εr ≥ 0` with respect to `a`, `K` and `F`,
let `|F| ≤ κ |U V|` and `|F + G - U V| ≤ η |U V|` on each block, with
`κ ((1 + εr) ^ (2 n + 2) - 1) + η ≤ 1/2`. If `|a'| ≤ β'`, `|F'| ≤ MF`, `|G| ≤ MG`,
`δ ≤ (n + 1)! mU mV τ₀ ^ (n + 1) c₀ ^ n`, `(n + 1)! MU MV C₀ ^ n ≤ 1/4` and
`(n + 1) MF β' q' ^ (n + 1) / (1 - q') + (n + 1) MG q ^ (n + 1) / (1 - q) ≤ δ / 4`, then the
full-block coefficients of `walkPhaseCoeff Ψ₀ (T' + T)` are at distance at least `δ / 4` from
`2πℤ`, where `T'` and `T` are the walk terms of `a'`, `K'`, `F'` and of `a`, `K`, `G`. -/
theorem le_abs_walkPhaseCoeff_fullBlock_endpoint_sub {a a' U V : Fin J × Fin (n + 1) → ℝ}
    {K K' F F' G : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ}
    {τ₀ c₀ C₀ mU MU mV MV q q' β' MF MG εr η κ δ : ℝ}
    (hU : ∀ b, (∀ c, 0 ≤ U (b, c)) ∨ ∀ c, U (b, c) ≤ 0)
    (hV : ∀ b, (∀ c, 0 ≤ V (b, c)) ∨ ∀ c, V (b, c) ≤ 0)
    (hmU : 0 ≤ mU) (hUlo : ∀ i, mU ≤ |U i|) (hUhi : ∀ i, |U i| ≤ MU)
    (hmV : 0 ≤ mV) (hVlo : ∀ i, mV ≤ |V i|) (hVhi : ∀ i, |V i| ≤ MV) (hc₀ : 0 ≤ c₀)
    (hKlo : ∀ b c c', c ≠ c' → c₀ ≤ K (b, c) (b, c'))
    (hKhi : ∀ b c c', c ≠ c' → K (b, c) (b, c') ≤ C₀) (hτ₀ : 0 ≤ τ₀)
    (htlo : ∀ i, τ₀ ≤ |a i|) (hthi : ∀ i, |a i| ≤ 1)
    (hq : q < 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hq' : q' < 1) (hrow' : ∀ i, ∑ j ∈ univ.erase i, |a' i * K' i j| ≤ q')
    (hβ' : ∀ i, |a' i| ≤ β') (hεr : 0 ≤ εr) (ha : ∀ i, |a' i - a i| ≤ εr * |a i|)
    (hK' : ∀ b c c', c ≠ c' →
      |K' (b, c) (b, c') - K (b, c) (b, c')| ≤ εr * |K (b, c) (b, c')|)
    (hF : ∀ b c c', |F' (b, c) (b, c') - F (b, c) (b, c')| ≤ εr * |F (b, c) (b, c')|)
    (hFE : ∀ b c c', |F (b, c) (b, c')| ≤ κ * |U (b, c) * V (b, c')|)
    (hG : ∀ b c c', |F (b, c) (b, c') + G (b, c) (b, c') - U (b, c) * V (b, c')| ≤
      η * |U (b, c) * V (b, c')|)
    (hρ : κ * ((1 + εr) ^ (2 * n + 2) - 1) + η ≤ 1 / 2)
    (hFhi : ∀ i j, |F' i j| ≤ MF) (hGhi : ∀ i j, |G i j| ≤ MG)
    (hδ : δ ≤ ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n)
    (hH : ((n + 1).factorial : ℝ) * (MU * MV) * C₀ ^ n ≤ 1 / 4)
    (htail : (n + 1) * MF * β' * q' ^ (n + 1) / (1 - q') +
      (n + 1) * MG * 1 * q ^ (n + 1) / (1 - q) ≤ δ / 4) (Ψ₀ : ℝ) (b : Fin J) (m : ℤ) :
    δ / 4 ≤ |walkPhaseCoeff Ψ₀ (fun w => endpointWalkTerm a' K' F' w.2.1 +
      endpointWalkTerm a K G w.2.1) (fullBlock b) - 2 * π * m| := by
  rw [walkPhaseCoeff_fullBlock (Nat.succ_pos n)]
  simp only [endpointWalkTerm_map]
  have hMU : 0 ≤ MU := (abs_nonneg _).trans (hUhi (b, 0))
  have hE : (∀ c c' : Fin (n + 1), 0 ≤ U (b, c) * V (b, c')) ∨
      ∀ c c' : Fin (n + 1), U (b, c) * V (b, c') ≤ 0 := by
    rcases hU b with hu | hu <;> rcases hV b with hv | hv
    · exact Or.inl fun c c' => mul_nonneg (hu c) (hv c')
    · exact Or.inr fun c c' => mul_nonpos_of_nonneg_of_nonpos (hu c) (hv c')
    · exact Or.inr fun c c' => mul_nonpos_of_nonpos_of_nonneg (hu c) (hv c')
    · exact Or.inl fun c c' => mul_nonneg_of_nonpos_of_nonpos (hu c) (hv c')
  have hElo : ∀ c c' : Fin (n + 1), mU * mV ≤ |U (b, c) * V (b, c')| := fun c c' => by
    rw [abs_mul]
    exact mul_le_mul (hUlo _) (hVlo _) hmV (abs_nonneg _)
  have hEhi : ∀ c c' : Fin (n + 1), |U (b, c) * V (b, c')| ≤ MU * MV := fun c c' => by
    rw [abs_mul]
    exact mul_le_mul (hUhi _) (hVhi _) (abs_nonneg _) hMU
  obtain ⟨hlo, hhi⟩ := hamiltonian_bounds (a := fun c => a (b, c))
    (K := fun c c' => K (b, c) (b, c')) (E := fun c c' => U (b, c) * V (b, c'))
    hE (mul_nonneg hmU hmV) hElo hEhi hc₀ (hKlo b) (hKhi b) hτ₀ (fun c => htlo _)
    (fun c => hthi _)
  exact mixed_difference_endpoint_replacement_le_abs_sub (a := fun c => a (b, c))
    (a' := fun c => a' (b, c)) (K := fun c c' => K (b, c) (b, c'))
    (K' := fun c c' => K' (b, c) (b, c')) (E := fun c c' => U (b, c) * V (b, c'))
    (F := fun c c' => F (b, c) (b, c')) (F' := fun c c' => F' (b, c) (b, c'))
    (G := fun c c' => G (b, c) (b, c')) hεr (fun c => ha _) (hK' b) (hF b) (hFE b) (hG b) hρ hE
    (fun c c' h => hc₀.trans (hKlo b c c' h)) (hδ.trans hlo) (hhi.trans hH) hq
    (fun i => (sum_erase_block_le b i).trans (hrow (b, i))) (fun c => hthi _)
    (fun _ _ => hGhi _ _) hq' (fun i => (sum_erase_block_le b i).trans (hrow' (b, i)))
    (fun c => hβ' _) (fun _ _ => hFhi _ _) htail m

/-- **The interaction bound for two walk series.** Let `n ≥ 1`, let the off-diagonal row sums of
`diag a · K` and `diag a' · K'` be at most `q ≤ 1/4` and `q' ≤ 1/4`, their parts between blocks at
most `ε` and `ε'`, `|E| ≤ ME`, `|E'| ≤ ME'`, `|a| ≤ β`, `|a'| ≤ β'`. Then the interactions of
`walkPhaseCoeff Ψ₀ (T' + T)`, with `T'` and `T` the walk terms of `a'`, `K'`, `E'` and of `a`, `K`,
`E`, satisfy `∑_{S interaction} |a_S| 2 ^ #S ≤ 8 (n + 1) (2q') ^ (n - 1) ε' β' J (n + 1) ME' +
8 (n + 1) (2q) ^ (n - 1) ε β J (n + 1) ME`. -/
theorem sum_interactionSet_abs_walkPhaseCoeff_endpoint_add_le {a a' : Fin J × Fin (n + 1) → ℝ}
    {K K' E E' : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ} {q q' ε ε' β β' ME ME' : ℝ}
    (hn : 1 ≤ n) (hq : q ≤ 1 / 4) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hinter : ∀ i, ∑ j with j.1 ≠ i.1, |a i * K i j| ≤ ε) (hE : ∀ i j, |E i j| ≤ ME)
    (hβ : ∀ l, |a l| ≤ β) (hq' : q' ≤ 1 / 4)
    (hrow' : ∀ i, ∑ j ∈ univ.erase i, |a' i * K' i j| ≤ q')
    (hinter' : ∀ i, ∑ j with j.1 ≠ i.1, |a' i * K' i j| ≤ ε') (hE' : ∀ i j, |E' i j| ≤ ME')
    (hβ' : ∀ l, |a' l| ≤ β') (Ψ₀ : ℝ) :
    ∑ S ∈ interactionSet J (n + 1), |walkPhaseCoeff Ψ₀ (fun w =>
        endpointWalkTerm a' K' E' w.2.1 + endpointWalkTerm a K E w.2.1) S| * 2 ^ S.card ≤
      8 * (n + 1) * (2 * q') ^ (n - 1) * ε' * β' * (J * (n + 1) * ME') +
        8 * (n + 1) * (2 * q) ^ (n - 1) * ε * β * (J * (n + 1) * ME) := by
  have hs₁ := summable_abs_endpointWalkTerm_mul_two_pow (by linarith) hrow' hE'
  have hs₂ := summable_abs_endpointWalkTerm_mul_two_pow (by linarith) hrow hE
  have hs : Summable fun w : SiteWalk (Fin J × Fin (n + 1)) =>
      |endpointWalkTerm a' K' E' w.2.1 + endpointWalkTerm a K E w.2.1| *
        2 ^ #(walkVisited w) :=
    (hs₁.add hs₂).of_nonneg_of_le (fun _ => by positivity) fun w => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
  refine (sum_interactionSet_abs_walkPhaseCoeff_le_tsum hs Ψ₀).trans ?_
  rw [Nat.add_sub_cancel]
  have hf₁ : Summable fun w : SiteWalk (Fin J × Fin (n + 1)) =>
      if HasBlockJump Prod.fst w.2.1 ∧ n ≤ w.1 then
        |endpointWalkTerm a' K' E' w.2.1| * 2 ^ #(walkVisited w) else 0 :=
    hs₁.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
  have hf₂ : Summable fun w : SiteWalk (Fin J × Fin (n + 1)) =>
      if HasBlockJump Prod.fst w.2.1 ∧ n ≤ w.1 then
        |endpointWalkTerm a K E w.2.1| * 2 ^ #(walkVisited w) else 0 :=
    hs₂.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
  have hf : Summable fun w : SiteWalk (Fin J × Fin (n + 1)) =>
      if HasBlockJump Prod.fst w.2.1 ∧ n ≤ w.1 then
        |endpointWalkTerm a' K' E' w.2.1 + endpointWalkTerm a K E w.2.1| *
          2 ^ #(walkVisited w) else 0 :=
    hs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
  have h₁ := tsum_abs_endpointWalkTerm_hasBlockJump_le Prod.fst hq' hrow' hinter' hE' hβ' hn
  have h₂ := tsum_abs_endpointWalkTerm_hasBlockJump_le Prod.fst hq hrow hinter hE hβ hn
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    at h₁ h₂
  refine (hf.tsum_le_tsum (fun w => ?_) (hf₁.add hf₂)).trans ?_
  · split_ifs
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    · simp
  · rw [hf₁.tsum_add hf₂]
    exact add_le_add h₁ h₂

/-- **Cancellation for a phase given by two walk series.** Let the bits `X b c`, `b < J`,
`c ≤ n`, be independent Bernoulli with parameters `p` or `1 - p`, and let
`Ψ X - Ψ₀ = ∑_w (T'_w + T_w) X^{visited w}`, with `T'_w` the walk terms of `a'`, `K'` with endpoint
factor `F'` and `T_w` those of `a`, `K` with endpoint factor `G`. Assume the hypotheses of
`le_abs_walkPhaseCoeff_fullBlock_endpoint_sub` with `δ ≥ 0`, that `n ≥ 1`, and that the
off-diagonal row sums of `diag a · K` and `diag a' · K'` are at most `q ≤ 1/4` and `q' ≤ 1/4` with
parts between blocks at most `ε` and `ε'`. Then
`‖E e^{iΨ}‖ ≤ ((1 - (2 p (1 - p)) ^ n (1 - b)) ^ J e^{ε_int}) ^ (1 / 2 ^ n)` with
`b = bernoulliCharBound p (δ / 4)` and
`ε_int = 8 (n + 1) (2q') ^ (n - 1) ε' β' J (n + 1) MF + 8 (n + 1) (2q) ^ (n - 1) ε J (n + 1) MG`. -/
theorem norm_blockExpect_exp_endpoint_walk_phase_le {J n : ℕ}
    {a a' U V : Fin J × Fin (n + 1) → ℝ}
    {K K' F F' G : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ}
    {τ₀ c₀ C₀ mU MU mV MV q q' ε ε' β' MF MG εr η κ δ p : ℝ}
    (hn : 1 ≤ n) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (pr : Fin J → Fin (n + 1) → ℝ)
    (hpr : ∀ b c, pr b c = p ∨ pr b c = 1 - p)
    (hU : ∀ b, (∀ c, 0 ≤ U (b, c)) ∨ ∀ c, U (b, c) ≤ 0)
    (hV : ∀ b, (∀ c, 0 ≤ V (b, c)) ∨ ∀ c, V (b, c) ≤ 0)
    (hmU : 0 ≤ mU) (hUlo : ∀ i, mU ≤ |U i|) (hUhi : ∀ i, |U i| ≤ MU)
    (hmV : 0 ≤ mV) (hVlo : ∀ i, mV ≤ |V i|) (hVhi : ∀ i, |V i| ≤ MV) (hc₀ : 0 ≤ c₀)
    (hKlo : ∀ b c c', c ≠ c' → c₀ ≤ K (b, c) (b, c'))
    (hKhi : ∀ b c c', c ≠ c' → K (b, c) (b, c') ≤ C₀) (hτ₀ : 0 ≤ τ₀)
    (htlo : ∀ i, τ₀ ≤ |a i|) (hthi : ∀ i, |a i| ≤ 1)
    (hq : q ≤ 1 / 4) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hinter : ∀ i, ∑ j with j.1 ≠ i.1, |a i * K i j| ≤ ε)
    (hq' : q' ≤ 1 / 4) (hrow' : ∀ i, ∑ j ∈ univ.erase i, |a' i * K' i j| ≤ q')
    (hinter' : ∀ i, ∑ j with j.1 ≠ i.1, |a' i * K' i j| ≤ ε') (hβ' : ∀ i, |a' i| ≤ β')
    (hεr : 0 ≤ εr) (ha : ∀ i, |a' i - a i| ≤ εr * |a i|)
    (hK' : ∀ b c c', c ≠ c' →
      |K' (b, c) (b, c') - K (b, c) (b, c')| ≤ εr * |K (b, c) (b, c')|)
    (hF : ∀ b c c', |F' (b, c) (b, c') - F (b, c) (b, c')| ≤ εr * |F (b, c) (b, c')|)
    (hFE : ∀ b c c', |F (b, c) (b, c')| ≤ κ * |U (b, c) * V (b, c')|)
    (hG : ∀ b c c', |F (b, c) (b, c') + G (b, c) (b, c') - U (b, c) * V (b, c')| ≤
      η * |U (b, c) * V (b, c')|)
    (hρ : κ * ((1 + εr) ^ (2 * n + 2) - 1) + η ≤ 1 / 2)
    (hFhi : ∀ i j, |F' i j| ≤ MF) (hGhi : ∀ i j, |G i j| ≤ MG)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n)
    (hH : ((n + 1).factorial : ℝ) * (MU * MV) * C₀ ^ n ≤ 1 / 4)
    (htail : (n + 1) * MF * β' * q' ^ (n + 1) / (1 - q') +
      (n + 1) * MG * 1 * q ^ (n + 1) / (1 - q) ≤ δ / 4)
    {Ψ : (Fin J → Fin (n + 1) → Bool) → ℝ} {Ψ₀ : ℝ}
    (hΨ : ∀ X, HasSum (fun w : SiteWalk (Fin J × Fin (n + 1)) =>
      (endpointWalkTerm a' K' F' w.2.1 + endpointWalkTerm a K G w.2.1) *
        slotMonomial (walkVisited w) X) (Ψ X - Ψ₀)) :
    ‖blockExpect pr fun X => Complex.exp (Ψ X * Complex.I)‖ ≤
      ((1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p (δ / 4))) ^ J *
        Real.exp (8 * (n + 1) * (2 * q') ^ (n - 1) * ε' * β' * (J * (n + 1) * MF) +
          8 * (n + 1) * (2 * q) ^ (n - 1) * ε * 1 * (J * (n + 1) * MG))) ^ ((1 : ℝ) / 2 ^ n) := by
  have hq1 : q < 1 := by linarith
  have hq1' : q' < 1 := by linarith
  have hc : Summable fun w : SiteWalk (Fin J × Fin (n + 1)) =>
      endpointWalkTerm a' K' F' w.2.1 + endpointWalkTerm a K G w.2.1 :=
    (summable_endpointWalkTerm hq1' hrow' hFhi).of_abs.add
      (summable_endpointWalkTerm hq1 hrow hGhi).of_abs
  have h := norm_expect_exp_le_of_mixed (Nat.succ_pos n) hp₀ hp₁ pr hpr Ψ
    (walkPhaseCoeff Ψ₀ fun w => endpointWalkTerm a' K' F' w.2.1 + endpointWalkTerm a K G w.2.1)
    (eq_sum_walkPhaseCoeff_mul_slotMonomial hc hΨ) (δ := δ / 4) (by linarith)
    (le_abs_walkPhaseCoeff_fullBlock_endpoint_sub hU hV hmU hUlo hUhi hmV hVlo hVhi hc₀ hKlo
      hKhi hτ₀ htlo hthi hq1 hrow hq1' hrow' hβ' hεr ha hK' hF hFE hG hρ hFhi hGhi hδ hH htail
      Ψ₀)
    (sum_interactionSet_abs_walkPhaseCoeff_endpoint_add_le hn hq hrow hinter hGhi hthi hq'
      hrow' hinter' hFhi hβ' Ψ₀)
  exact h

end Block

end SandpileBall
