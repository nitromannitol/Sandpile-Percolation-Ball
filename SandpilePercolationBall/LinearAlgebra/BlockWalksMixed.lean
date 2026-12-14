import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Perm
import SandpilePercolationBall.LinearAlgebra.BlockWalks

/-!
# The full mixed difference of one block

Consider one block of `k = n + 1` sites, a diagonal `a`, a kernel `K` and an endpoint factor
`E`, and the walk terms `(-1)ʲ E (w 0) (w j) ∏ a (w ·) ∏ K (w ·) (w (· + 1))`. The full mixed
difference of the block is the coefficient of the monomial of all `k` sites, the sum of the
terms over the walks visiting every site (`visitedCoeff … univ`).

Such a walk has length at least `n`, and the walks of length exactly `n` are the `(n + 1)!`
Hamiltonian paths `(σ 0, …, σ n)`, `σ` a permutation. All of them carry the same product
`∏ᵢ a i` of the diagonal and the sign `(-1)ⁿ`; so if `E` has constant sign and `K > 0` off the
diagonal, all Hamiltonian terms have the same sign and their sum has absolute value between
`(n + 1)! min |E| τ₀ ^ (n + 1) c₀ ^ n` and `(n + 1)! max |E| C₀ ^ n`, when
`τ₀ ≤ |a i| ≤ 1` and `c₀ ≤ K i j ≤ C₀`. No sign condition on `a` is needed. The longer walks
contribute at most `(n + 1) max |E| q ^ (n + 1) / (1 - q)`, where `q` bounds the off-diagonal
row sums of `diag a · K`.

Consequently, if the Hamiltonian bounds place the Hamiltonian part in `[δ, π]` in absolute value
and the longer walks contribute at most `δ / 2`, the full mixed difference is at distance at
least `δ / 2` from `2πℤ`. The constant factor of the phase (`2πT`) is part of `E`.

## Main definitions

* `SandpileBall.permWalk`: the Hamiltonian path along a permutation.

## Main statements

* `SandpileBall.visitedCoeff_univ_eq`: the full coefficient is the Hamiltonian part plus the
  longer walks.
* `SandpileBall.hamiltonian_bounds`: the two-sided bound on the Hamiltonian part.
* `SandpileBall.abs_tsum_long_le`: the bound on the longer walks.
* `SandpileBall.le_abs_add_sub_two_pi_mul`: distance to `2πℤ` of a perturbation of a number in
  `[δ, π]` in absolute value.
* `SandpileBall.mixed_difference_le_abs_sub`: the full mixed difference is at distance at least
  `δ / 2` from `2πℤ`; `SandpileBall.mixed_difference_walkTerm_le_abs_sub` is the version with
  endpoint factor `U i V j`, `U` and `V` of constant signs.
-/

open Finset Real

namespace SandpileBall

lemma isWalk_of_injective {ι : Type*} {m : ℕ} {w : Fin (m + 1) → ι}
    (hw : Function.Injective w) : IsWalk w :=
  fun k h => (Fin.castSucc_lt_succ (i := k)).ne (hw h)

section Hamiltonian

variable {n : ℕ}

/-- The Hamiltonian path `(σ 0, …, σ n)` along a permutation `σ` of `n + 1` sites. -/
def permWalk (σ : Equiv.Perm (Fin (n + 1))) : SiteWalk (Fin (n + 1)) :=
  ⟨n, σ, isWalk_of_injective σ.injective⟩

@[simp]
lemma permWalk_fst (σ : Equiv.Perm (Fin (n + 1))) : (permWalk σ).1 = n :=
  rfl

lemma permWalk_injective : Function.Injective (permWalk (n := n)) := by
  intro σ τ h
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 h
  exact Equiv.ext (congrFun (congrArg Subtype.val (eq_of_heq h)))

lemma walkVisited_permWalk (σ : Equiv.Perm (Fin (n + 1))) : walkVisited (permWalk σ) = univ :=
  image_univ_of_surjective σ.surjective

/-- A walk visiting all `n + 1` sites has length at least `n`. -/
lemma le_length_of_walkVisited_eq_univ {w : SiteWalk (Fin (n + 1))}
    (hw : walkVisited w = univ) : n ≤ w.1 := by
  have h := card_walkVisited_le w
  rw [hw, card_univ, Fintype.card_fin] at h
  omega

/-- A walk of length `n` visiting all `n + 1` sites is a Hamiltonian path. -/
lemma exists_permWalk_eq {w : SiteWalk (Fin (n + 1))} (hn : w.1 = n)
    (hw : walkVisited w = univ) : ∃ σ, permWalk σ = w := by
  obtain ⟨m, w, hwalk⟩ := w
  obtain rfl : m = n := hn
  have hsurj : Function.Surjective w := fun i =>
    mem_walkVisited.1 (by rw [hw]; exact mem_univ i : i ∈ walkVisited ⟨m, w, hwalk⟩)
  exact ⟨Equiv.ofBijective w ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, rfl⟩

/-- **Decomposition of the full coefficient.** The coefficient of the set of all `n + 1` sites is
the sum over the `(n + 1)!` Hamiltonian paths plus the sum over the walks of length at least
`n + 1` visiting every site. -/
theorem visitedCoeff_univ_eq {c : SiteWalk (Fin (n + 1)) → ℝ} (hc : Summable c) :
    visitedCoeff c univ = ∑ σ : Equiv.Perm (Fin (n + 1)), c (permWalk σ) +
      ∑' w : SiteWalk (Fin (n + 1)), if n + 1 ≤ w.1 ∧ walkVisited w = univ then c w else 0 := by
  have hind (P : SiteWalk (Fin (n + 1)) → Prop) [DecidablePred P] :
      Summable fun w => if P w then c w else 0 := by
    convert hc.indicator {w | P w} using 1
    funext w
    simp [Set.indicator_apply]
  have hsplit (w : SiteWalk (Fin (n + 1))) : (if walkVisited w = univ then c w else 0) =
      (if w.1 = n ∧ walkVisited w = univ then c w else 0) +
        (if n + 1 ≤ w.1 ∧ walkVisited w = univ then c w else 0) := by
    by_cases hw : walkVisited w = univ
    · rcases (le_length_of_walkVisited_eq_univ hw).eq_or_lt with h | h
      · simp [hw, ← h]
      · have h' : n + 1 ≤ w.1 := h
        simp [hw, h.ne', h']
    · simp [hw]
  rw [visitedCoeff, tsum_congr hsplit, (hind _).tsum_add (hind _)]
  congr 1
  rw [← permWalk_injective.tsum_eq, tsum_fintype]
  · exact sum_congr rfl fun σ _ => by simp [walkVisited_permWalk]
  · intro w hw
    rw [Function.mem_support] at hw
    split_ifs at hw with h
    · exact exists_permWalk_eq h.1 h.2
    · exact absurd rfl hw

/-- The term of a Hamiltonian path: the product of the diagonal does not depend on the path. -/
lemma endpointWalkTerm_permWalk (a : Fin (n + 1) → ℝ) (K E : Fin (n + 1) → Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    endpointWalkTerm a K E (permWalk σ).2.1 = (-1) ^ n * (∏ i, a i) *
      (E (σ 0) (σ (Fin.last n)) * ∏ m : Fin n, K (σ m.castSucc) (σ m.succ)) := by
  change endpointWalkTerm a K E (n := n) σ = _
  rw [endpointWalkTerm, walkWeight, Equiv.prod_comp σ a]
  ring

/-- **The Hamiltonian part.** If `E` has constant sign with `mE ≤ |E i j| ≤ ME`, if
`c₀ ≤ K i j ≤ C₀` for `i ≠ j` with `c₀ ≥ 0`, and `τ₀ ≤ |a i| ≤ 1`, then the sum of the terms of
the `(n + 1)!` Hamiltonian paths has absolute value between
`(n + 1)! mE τ₀ ^ (n + 1) c₀ ^ n` and `(n + 1)! ME C₀ ^ n`. -/
theorem hamiltonian_bounds {a : Fin (n + 1) → ℝ} {K E : Fin (n + 1) → Fin (n + 1) → ℝ}
    {τ₀ c₀ C₀ mE ME : ℝ} (hE : (∀ i j, 0 ≤ E i j) ∨ ∀ i j, E i j ≤ 0) (hmE : 0 ≤ mE)
    (hElo : ∀ i j, mE ≤ |E i j|) (hEhi : ∀ i j, |E i j| ≤ ME) (hc₀ : 0 ≤ c₀)
    (hKlo : ∀ i j, i ≠ j → c₀ ≤ K i j) (hKhi : ∀ i j, i ≠ j → K i j ≤ C₀) (hτ₀ : 0 ≤ τ₀)
    (halo : ∀ i, τ₀ ≤ |a i|) (hahi : ∀ i, |a i| ≤ 1) :
    ((n + 1).factorial : ℝ) * mE * τ₀ ^ (n + 1) * c₀ ^ n ≤
        |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| ∧
      |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| ≤
        ((n + 1).factorial : ℝ) * ME * C₀ ^ n := by
  obtain ⟨s, hs, hsE⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ i j, E i j = s * |E i j| := by
    rcases hE with hE | hE
    · exact ⟨1, abs_one, fun i j => by rw [one_mul, abs_of_nonneg (hE i j)]⟩
    · exact ⟨-1, by norm_num, fun i j => by rw [abs_of_nonpos (hE i j)]; ring⟩
  set T : Equiv.Perm (Fin (n + 1)) → ℝ := fun σ =>
    |E (σ 0) (σ (Fin.last n))| * ∏ m : Fin n, K (σ m.castSucc) (σ m.succ) with hT
  have hKσ (σ : Equiv.Perm (Fin (n + 1))) (m : Fin n) : σ m.castSucc ≠ σ m.succ :=
    σ.injective.ne (Fin.castSucc_lt_succ (i := m)).ne
  have hprod (σ : Equiv.Perm (Fin (n + 1))) : 0 ≤ ∏ m : Fin n, K (σ m.castSucc) (σ m.succ) :=
    prod_nonneg fun m _ => hc₀.trans (hKlo _ _ (hKσ σ m))
  have hME : 0 ≤ ME := (abs_nonneg _).trans (hEhi 0 0)
  have hTlo (σ : Equiv.Perm (Fin (n + 1))) : mE * c₀ ^ n ≤ T σ := by
    refine mul_le_mul (hElo _ _) ?_ (by positivity) (abs_nonneg _)
    calc c₀ ^ n = ∏ _m : Fin n, c₀ := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hc₀) fun m _ => hKlo _ _ (hKσ σ m)
  have hThi (σ : Equiv.Perm (Fin (n + 1))) : T σ ≤ ME * C₀ ^ n := by
    refine mul_le_mul (hEhi _ _) ?_ (hprod σ) hME
    calc _ ≤ ∏ _m : Fin n, C₀ := prod_le_prod₀ (fun m _ => hc₀.trans (hKlo _ _ (hKσ σ m)))
          fun m _ => hKhi _ _ (hKσ σ m)
      _ = C₀ ^ n := by simp
  have hT₀ : 0 ≤ ∑ σ, T σ := sum_nonneg fun σ _ => mul_nonneg (abs_nonneg _) (hprod σ)
  have hsum : ∑ σ, endpointWalkTerm a K E (permWalk σ).2.1 =
      ((-1) ^ n * (∏ i, a i) * s) * ∑ σ, T σ := by
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [endpointWalkTerm_permWalk, hsE (σ 0)]
    ring
  have habs : |∑ σ, endpointWalkTerm a K E (permWalk σ).2.1| = (∏ i, |a i|) * ∑ σ, T σ := by
    rw [hsum, abs_mul, abs_mul, abs_mul, hs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      mul_one, abs_prod, abs_of_nonneg hT₀]
  have hcard : (univ : Finset (Equiv.Perm (Fin (n + 1)))).card = (n + 1).factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have hsumlo : ((n + 1).factorial : ℝ) * (mE * c₀ ^ n) ≤ ∑ σ, T σ := by
    calc _ = ∑ _σ : Equiv.Perm (Fin (n + 1)), mE * c₀ ^ n := by
          rw [sum_const, hcard, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun σ _ => hTlo σ
  have hsumhi : ∑ σ, T σ ≤ ((n + 1).factorial : ℝ) * (ME * C₀ ^ n) := by
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (n + 1)), ME * C₀ ^ n := sum_le_sum fun σ _ => hThi σ
      _ = _ := by rw [sum_const, hcard, nsmul_eq_mul]
  have hPlo : τ₀ ^ (n + 1) ≤ ∏ i, |a i| := by
    calc τ₀ ^ (n + 1) = ∏ _i : Fin (n + 1), τ₀ := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hτ₀) fun i _ => halo i
  have hPhi : ∏ i, |a i| ≤ 1 := prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hahi i
  rw [habs]
  constructor
  · calc ((n + 1).factorial : ℝ) * mE * τ₀ ^ (n + 1) * c₀ ^ n =
          τ₀ ^ (n + 1) * (((n + 1).factorial : ℝ) * (mE * c₀ ^ n)) := by ring
      _ ≤ (∏ i, |a i|) * ∑ σ, T σ :=
          mul_le_mul hPlo hsumlo (by positivity) (prod_nonneg fun _ _ => abs_nonneg _)
  · calc (∏ i, |a i|) * ∑ σ, T σ ≤ 1 * (((n + 1).factorial : ℝ) * (ME * C₀ ^ n)) :=
          mul_le_mul hPhi hsumhi hT₀ zero_le_one
      _ = ((n + 1).factorial : ℝ) * ME * C₀ ^ n := by ring

/-- **The longer walks.** If `|E i j| ≤ ME`, `|a i| ≤ 1` and the off-diagonal row sums of
`diag a · K` are at most `q < 1`, the walks of length at least `n + 1` visiting every site
contribute at most `(n + 1) ME q ^ (n + 1) / (1 - q) = ∑_{j ≥ n + 1} (n + 1) ME qʲ`. -/
theorem abs_tsum_long_le {a : Fin (n + 1) → ℝ} {K E : Fin (n + 1) → Fin (n + 1) → ℝ}
    {q ME : ℝ} (hq : q < 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hEhi : ∀ i j, |E i j| ≤ ME) (hahi : ∀ i, |a i| ≤ 1) :
    |∑' w : SiteWalk (Fin (n + 1)),
        if n + 1 ≤ w.1 ∧ walkVisited w = univ then endpointWalkTerm a K E w.2.1 else 0| ≤
      (n + 1) * ME * q ^ (n + 1) / (1 - q) := by
  have h := abs_tsum_endpointWalkTerm_tail_le hq hrow hEhi hahi (n + 1)
    (fun w => walkVisited w = univ)
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_one] using h

end Hamiltonian

/-- **Distance to `2πℤ`.** If `δ ≤ |H| ≤ π` and `|L| ≤ δ / 2`, then `H + L` is at distance at
least `δ / 2` from every point of `2πℤ`. -/
theorem le_abs_add_sub_two_pi_mul {H L δ : ℝ} (hδH : δ ≤ |H|) (hHπ : |H| ≤ π)
    (hL : |L| ≤ δ / 2) (m : ℤ) : δ / 2 ≤ |H + L - 2 * π * m| := by
  have h1 : δ ≤ |H - 2 * π * m| := by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using hδH
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hm
      have h2 : 2 * π ≤ |2 * π * m| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        exact le_mul_of_one_le_right (by positivity) hm1
      have h3 := abs_sub_abs_le_abs_sub (2 * π * m) H
      rw [abs_sub_comm] at h3
      linarith [pi_pos]
  have h4 := abs_sub_abs_le_abs_sub (H - 2 * π * m) (-L)
  rw [abs_neg, sub_neg_eq_add, show H - 2 * π * m + L = H + L - 2 * π * m by ring] at h4
  linarith

section Mixed

variable {n : ℕ}

/-- **The full mixed difference of a block.** Let `E` have constant sign with
`mE ≤ |E i j| ≤ ME`, let `c₀ ≤ K i j ≤ C₀` for `i ≠ j` with `c₀ ≥ 0`, `τ₀ ≤ |a i| ≤ 1`, and let
the off-diagonal row sums of `diag a · K` be at most `q < 1`. If the Hamiltonian bounds lie in
`[δ, π]`, `δ ≤ (n + 1)! mE τ₀ ^ (n + 1) c₀ ^ n` and `(n + 1)! ME C₀ ^ n ≤ π`, and the longer walks
are small, `(n + 1) ME q ^ (n + 1) / (1 - q) ≤ δ / 2`, then the full mixed difference
`∑_{w visits every site} endpointWalkTerm a K E w` is at distance at least `δ / 2` from `2πℤ`. -/
theorem mixed_difference_le_abs_sub {a : Fin (n + 1) → ℝ} {K E : Fin (n + 1) → Fin (n + 1) → ℝ}
    {τ₀ c₀ C₀ mE ME q δ : ℝ} (hE : (∀ i j, 0 ≤ E i j) ∨ ∀ i j, E i j ≤ 0) (hmE : 0 ≤ mE)
    (hElo : ∀ i j, mE ≤ |E i j|) (hEhi : ∀ i j, |E i j| ≤ ME) (hc₀ : 0 ≤ c₀)
    (hKlo : ∀ i j, i ≠ j → c₀ ≤ K i j) (hKhi : ∀ i j, i ≠ j → K i j ≤ C₀) (hτ₀ : 0 ≤ τ₀)
    (halo : ∀ i, τ₀ ≤ |a i|) (hahi : ∀ i, |a i| ≤ 1) (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hδ : δ ≤ ((n + 1).factorial : ℝ) * mE * τ₀ ^ (n + 1) * c₀ ^ n)
    (hπ : ((n + 1).factorial : ℝ) * ME * C₀ ^ n ≤ π)
    (htail : (n + 1) * ME * q ^ (n + 1) / (1 - q) ≤ δ / 2) (m : ℤ) :
    δ / 2 ≤ |visitedCoeff (fun w => endpointWalkTerm a K E w.2.1) univ - 2 * π * m| := by
  have hc : Summable fun w : SiteWalk (Fin (n + 1)) => endpointWalkTerm a K E w.2.1 :=
    (summable_endpointWalkTerm hq hrow hEhi).of_abs
  obtain ⟨hlo, hhi⟩ := hamiltonian_bounds hE hmE hElo hEhi hc₀ hKlo hKhi hτ₀ halo hahi
  rw [visitedCoeff_univ_eq hc]
  exact le_abs_add_sub_two_pi_mul (hδ.trans hlo) (hhi.trans hπ)
    ((abs_tsum_long_le hq hrow hEhi hahi).trans htail) m

/-- **The full mixed difference of a block, product endpoint factors.** The version of
`mixed_difference_le_abs_sub` for the walk terms `(-1)ʲ U (w 0) V (w j) P_w`, with `U` and `V` each
of constant sign, `mU ≤ |U i| ≤ MU` and `mV ≤ |V i| ≤ MV`. -/
theorem mixed_difference_walkTerm_le_abs_sub {a U V : Fin (n + 1) → ℝ}
    {K : Fin (n + 1) → Fin (n + 1) → ℝ} {τ₀ c₀ C₀ mU MU mV MV q δ : ℝ}
    (hU : (∀ i, 0 ≤ U i) ∨ ∀ i, U i ≤ 0) (hV : (∀ i, 0 ≤ V i) ∨ ∀ i, V i ≤ 0)
    (hmU : 0 ≤ mU) (hUlo : ∀ i, mU ≤ |U i|) (hUhi : ∀ i, |U i| ≤ MU)
    (hmV : 0 ≤ mV) (hVlo : ∀ i, mV ≤ |V i|) (hVhi : ∀ i, |V i| ≤ MV) (hc₀ : 0 ≤ c₀)
    (hKlo : ∀ i j, i ≠ j → c₀ ≤ K i j) (hKhi : ∀ i j, i ≠ j → K i j ≤ C₀) (hτ₀ : 0 ≤ τ₀)
    (halo : ∀ i, τ₀ ≤ |a i|) (hahi : ∀ i, |a i| ≤ 1) (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hδ : δ ≤ ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n)
    (hπ : ((n + 1).factorial : ℝ) * (MU * MV) * C₀ ^ n ≤ π)
    (htail : (n + 1) * (MU * MV) * q ^ (n + 1) / (1 - q) ≤ δ / 2) (m : ℤ) :
    δ / 2 ≤ |visitedCoeff (fun w => walkTerm a K U V w.2.1) univ - 2 * π * m| := by
  have hE : (∀ i j, 0 ≤ U i * V j) ∨ ∀ i j, U i * V j ≤ 0 := by
    rcases hU with hU | hU <;> rcases hV with hV | hV
    · exact Or.inl fun i j => mul_nonneg (hU i) (hV j)
    · exact Or.inr fun i j => mul_nonpos_of_nonneg_of_nonpos (hU i) (hV j)
    · exact Or.inr fun i j => mul_nonpos_of_nonpos_of_nonneg (hU i) (hV j)
    · exact Or.inl fun i j => mul_nonneg_of_nonpos_of_nonpos (hU i) (hV j)
  have h := mixed_difference_le_abs_sub (E := fun i j => U i * V j) hE (mul_nonneg hmU hmV)
    (fun i j => by rw [abs_mul]; exact mul_le_mul (hUlo i) (hVlo j) hmV (abs_nonneg _))
    (fun i j => by
      rw [abs_mul]
      exact mul_le_mul (hUhi i) (hVhi j) (abs_nonneg _) ((abs_nonneg _).trans (hUhi i)))
    hc₀ hKlo hKhi hτ₀ halo hahi hq hrow hδ hπ htail m
  simpa only [walkTerm_eq_endpointWalkTerm] using h

end Mixed

end SandpileBall
