import SandpilePercolationBall.LinearAlgebra.BlockWalksMixed
import SandpilePercolationBall.LinearAlgebra.EndpointReplacement

/-!
# The full mixed difference of a block after the replacement of endpoints

Consider one block of `k = n + 1` sites with reference data `a`, `K`, `E` and reference walk terms
`(-1)ʲ E (w 0) (w j) ∏ a (w ·) ∏ K (w ·) (w (· + 1))`, where `E` has constant sign and `K ≥ 0` off
the diagonal. Then the `(n + 1)!` Hamiltonian terms all have the same sign, so the absolute value
`|H|` of their sum `H` is the sum of their absolute values. Let `c'` be any absolutely summable
family of perturbed walk terms whose Hamiltonian terms have relative error at most `ρ` with
respect to the reference terms. Then the Hamiltonian part `H'` of `c'` satisfies
`|H' - H| ≤ ρ |H|`, hence `(1 - ρ) |H| ≤ |H'| ≤ (1 + ρ) |H|`. If `δ ≤ |H| ≤ 1/4` and `ρ ≤ 1/2`,
then `δ / 2 ≤ |H'| ≤ 3/8`, and if the perturbed longer walks visiting every site contribute at
most `δ / 4`, the full mixed difference of `c'` (the coefficient of the set of all sites) is at
distance at least `δ / 4` from `2πℤ`.

This applies to the replacement of endpoints: the new walk terms are
`(-1)ʲ F' (w 0) (w j) P'_w + (-1)ʲ G (w 0) (w j) P_w`, with perturbed weights `P'_w` built from
`a'`, `K'` and with the original weights `P_w`. With relative errors at most `ε` on `a`, on `K` off
the diagonal and on `F`, with `|F| ≤ κ |E|` and the endpoint error `|F + G - E| ≤ η |E|`, the
Hamiltonian terms have relative error at most `κ ((1 + ε) ^ (2 n + 2) - 1) + η`, and the longer
walks are bounded by the off-diagonal row sums of the two data.

## Main statements

* `SandpileBall.sum_abs_endpointWalkTerm_permWalk`: the Hamiltonian terms have a common sign.
* `SandpileBall.hamiltonian_bounds_of_rel`, `SandpileBall.hamiltonian_bounds_of_rel_le_half`: the
  bounds on the perturbed Hamiltonian part.
* `SandpileBall.le_abs_visitedCoeff_univ_sub_of_rel`: the perturbed full mixed difference is at
  distance at least `δ / 4` from `2πℤ`.
* `SandpileBall.mixed_difference_perturbed_le_abs_sub`: the case of perturbed data `a'`, `K'`,
  `E'`.
* `SandpileBall.mixed_difference_endpoint_replacement_le_abs_sub`: the case of the replacement of
  endpoints.
-/

open Finset Real

namespace SandpileBall

/-- If `|h' i - h i| ≤ ρ |h i|` on `s`, then `|∑ h' - ∑ h| ≤ ρ ∑ |h|`. -/
theorem abs_sum_sub_sum_le_of_rel {ι : Type*} (s : Finset ι) {h h' : ι → ℝ} {ρ : ℝ}
    (hrel : ∀ i ∈ s, |h' i - h i| ≤ ρ * |h i|) :
    |∑ i ∈ s, h' i - ∑ i ∈ s, h i| ≤ ρ * ∑ i ∈ s, |h i| := by
  rw [← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hrel)

section Block

variable {n : ℕ}

/-- **Common sign of the Hamiltonian terms.** If `E` has constant sign and `K ≥ 0` off the
diagonal, the sum of the absolute values of the `(n + 1)!` Hamiltonian terms is the absolute value
of their sum. -/
theorem sum_abs_endpointWalkTerm_permWalk {a : Fin (n + 1) → ℝ}
    {K E : Fin (n + 1) → Fin (n + 1) → ℝ} (hE : (∀ i j, 0 ≤ E i j) ∨ ∀ i j, E i j ≤ 0)
    (hK : ∀ i j, i ≠ j → 0 ≤ K i j) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), |endpointWalkTerm a K E (permWalk σ).2.1| =
      |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| := by
  obtain ⟨s, hsE⟩ : ∃ s : ℝ, ∀ i j, E i j = s * |E i j| := by
    rcases hE with hE | hE
    · exact ⟨1, fun i j => by rw [one_mul, abs_of_nonneg (hE i j)]⟩
    · exact ⟨-1, fun i j => by rw [abs_of_nonpos (hE i j)]; ring⟩
  have hT (σ : Equiv.Perm (Fin (n + 1))) :
      0 ≤ |E (σ 0) (σ (Fin.last n))| * ∏ m : Fin n, K (σ m.castSucc) (σ m.succ) :=
    mul_nonneg (abs_nonneg _) (prod_nonneg fun m _ =>
      hK _ _ (σ.injective.ne (Fin.castSucc_lt_succ (i := m)).ne))
  have hc (σ : Equiv.Perm (Fin (n + 1))) : endpointWalkTerm a K E (permWalk σ).2.1 =
      ((-1) ^ n * (∏ i, a i) * s) *
        (|E (σ 0) (σ (Fin.last n))| * ∏ m : Fin n, K (σ m.castSucc) (σ m.succ)) := by
    rw [endpointWalkTerm_permWalk]
    conv_lhs => rw [hsE (σ 0)]
    ring
  rw [sum_congr rfl fun σ _ => hc σ, ← mul_sum, abs_mul,
    abs_of_nonneg (sum_nonneg fun σ _ => hT σ), mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [hc, abs_mul, abs_of_nonneg (hT σ)]

/-- **The perturbed Hamiltonian part.** Let `E` have constant sign and `K ≥ 0` off the diagonal,
and let the perturbed Hamiltonian terms `c' (permWalk σ)` have relative error at most `ρ` with
respect to the reference terms. Then the perturbed Hamiltonian part `H'` and the reference
Hamiltonian part `H` satisfy `(1 - ρ) |H| ≤ |H'| ≤ (1 + ρ) |H|`. -/
theorem hamiltonian_bounds_of_rel {a : Fin (n + 1) → ℝ} {K E : Fin (n + 1) → Fin (n + 1) → ℝ}
    {c' : SiteWalk (Fin (n + 1)) → ℝ} {ρ : ℝ} (hE : (∀ i j, 0 ≤ E i j) ∨ ∀ i j, E i j ≤ 0)
    (hK : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hrel : ∀ σ : Equiv.Perm (Fin (n + 1)),
      |c' (permWalk σ) - endpointWalkTerm a K E (permWalk σ).2.1| ≤
        ρ * |endpointWalkTerm a K E (permWalk σ).2.1|) :
    (1 - ρ) * |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| ≤
        |∑ σ : Equiv.Perm (Fin (n + 1)), c' (permWalk σ)| ∧
      |∑ σ : Equiv.Perm (Fin (n + 1)), c' (permWalk σ)| ≤
        (1 + ρ) * |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| := by
  have h := abs_sum_sub_sum_le_of_rel univ fun σ (_ : σ ∈ univ) => hrel σ
  rw [sum_abs_endpointWalkTerm_permWalk hE hK] at h
  have h₁ := abs_sub_abs_le_abs_sub (∑ σ : Equiv.Perm (Fin (n + 1)), c' (permWalk σ))
    (∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1)
  have h₂ := abs_sub_abs_le_abs_sub
    (∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1)
    (∑ σ : Equiv.Perm (Fin (n + 1)), c' (permWalk σ))
  rw [abs_sub_comm] at h₂
  constructor <;> linarith

/-- **The perturbed Hamiltonian part, small relative error.** Under the hypotheses of
`hamiltonian_bounds_of_rel`, if `δ ≤ |H| ≤ 1/4` and `ρ ≤ 1/2`, then `δ / 2 ≤ |H'| ≤ 3/8`. -/
theorem hamiltonian_bounds_of_rel_le_half {a : Fin (n + 1) → ℝ}
    {K E : Fin (n + 1) → Fin (n + 1) → ℝ} {c' : SiteWalk (Fin (n + 1)) → ℝ} {ρ δ : ℝ}
    (hE : (∀ i j, 0 ≤ E i j) ∨ ∀ i j, E i j ≤ 0) (hK : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hδ : δ ≤ |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1|)
    (hH : |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| ≤ 1 / 4)
    (hρ : ρ ≤ 1 / 2)
    (hrel : ∀ σ : Equiv.Perm (Fin (n + 1)),
      |c' (permWalk σ) - endpointWalkTerm a K E (permWalk σ).2.1| ≤
        ρ * |endpointWalkTerm a K E (permWalk σ).2.1|) :
    δ / 2 ≤ |∑ σ : Equiv.Perm (Fin (n + 1)), c' (permWalk σ)| ∧
      |∑ σ : Equiv.Perm (Fin (n + 1)), c' (permWalk σ)| ≤ 3 / 8 := by
  obtain ⟨hlo, hhi⟩ := hamiltonian_bounds_of_rel hE hK hrel
  set H := |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1|
  have hH₀ : 0 ≤ H := abs_nonneg _
  have h₁ := mul_nonneg (sub_nonneg.2 hρ) hH₀
  have h₂ := mul_nonneg (sub_nonneg.2 hρ) (sub_nonneg.2 hH)
  constructor <;> nlinarith

/-- **The perturbed full mixed difference.** Let `E` have constant sign and `K ≥ 0` off the
diagonal, let the reference Hamiltonian part satisfy `δ ≤ |H| ≤ 1/4`, and let `c'` be an
absolutely summable family whose Hamiltonian terms have relative error at most `ρ ≤ 1/2` with
respect to the reference terms and whose walks of length at least `n + 1` visiting every site
contribute at most `δ / 4`. Then the full mixed difference `visitedCoeff c' univ` is at distance
at least `δ / 4` from `2πℤ`. -/
theorem le_abs_visitedCoeff_univ_sub_of_rel {a : Fin (n + 1) → ℝ}
    {K E : Fin (n + 1) → Fin (n + 1) → ℝ} {c' : SiteWalk (Fin (n + 1)) → ℝ} {ρ δ : ℝ}
    (hc' : Summable c') (hE : (∀ i j, 0 ≤ E i j) ∨ ∀ i j, E i j ≤ 0)
    (hK : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hδ : δ ≤ |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1|)
    (hH : |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| ≤ 1 / 4)
    (hρ : ρ ≤ 1 / 2)
    (hrel : ∀ σ : Equiv.Perm (Fin (n + 1)),
      |c' (permWalk σ) - endpointWalkTerm a K E (permWalk σ).2.1| ≤
        ρ * |endpointWalkTerm a K E (permWalk σ).2.1|)
    (hlong : |∑' w : SiteWalk (Fin (n + 1)),
      if n + 1 ≤ w.1 ∧ walkVisited w = univ then c' w else 0| ≤ δ / 4) (m : ℤ) :
    δ / 4 ≤ |visitedCoeff c' univ - 2 * π * m| := by
  obtain ⟨hlo, hhi⟩ := hamiltonian_bounds_of_rel_le_half hE hK hδ hH hρ hrel
  rw [visitedCoeff_univ_eq hc']
  have hπ : (3 : ℝ) / 8 ≤ π := by linarith [two_le_pi]
  have h := le_abs_add_sub_two_pi_mul hlo (hhi.trans hπ) (hlong.trans_eq (by ring)) m
  calc δ / 4 = δ / 2 / 2 := by ring
    _ ≤ _ := h

/-- The walks of length at least `n + 1` visiting every site, for walk terms with endpoint factor
bounded by `ME`, `|a| ≤ β` and off-diagonal row sums of `diag a · K` at most `q < 1`. -/
lemma summable_ite_endpointWalkTerm {a : Fin (n + 1) → ℝ} {K E : Fin (n + 1) → Fin (n + 1) → ℝ}
    {q ME : ℝ} (hq : q < 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hE : ∀ i j, |E i j| ≤ ME) :
    Summable fun w : SiteWalk (Fin (n + 1)) =>
      if n + 1 ≤ w.1 ∧ walkVisited w = univ then endpointWalkTerm a K E w.2.1 else 0 :=
  (summable_endpointWalkTerm hq hrow hE).of_norm_bounded fun w => by
    split_ifs <;> simp [Real.norm_eq_abs]

/-- **The full mixed difference for perturbed data.** Let the reference data `a`, `K`, `E`
satisfy the hypotheses of `le_abs_visitedCoeff_univ_sub_of_rel` (constant sign of `E`, `K ≥ 0` off
the diagonal, `δ ≤ |H| ≤ 1/4`). Let `a'`, `K'` (off the diagonal) have relative error at most
`ε ≥ 0` and `E'` relative error at most `η ≥ 0`, with `(1 + η) (1 + ε) ^ (2 n + 1) - 1 ≤ 1/2`.
If `|E'| ≤ ME'`, `|a'| ≤ β'`, the off-diagonal row sums of `diag a' · K'` are at most `q' < 1`
and `(n + 1) ME' β' q' ^ (n + 1) / (1 - q') ≤ δ / 4`, then the full mixed difference of the
perturbed walk terms is at distance at least `δ / 4` from `2πℤ`. -/
theorem mixed_difference_perturbed_le_abs_sub {a a' : Fin (n + 1) → ℝ}
    {K K' E E' : Fin (n + 1) → Fin (n + 1) → ℝ} {ε η q' β' ME' δ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (ha : ∀ i, |a' i - a i| ≤ ε * |a i|) (hK' : ∀ i j, i ≠ j → |K' i j - K i j| ≤ ε * |K i j|)
    (hE' : ∀ i j, |E' i j - E i j| ≤ η * |E i j|)
    (hρ : (1 + η) * (1 + ε) ^ (2 * n + 1) - 1 ≤ 1 / 2)
    (hE : (∀ i j, 0 ≤ E i j) ∨ ∀ i j, E i j ≤ 0) (hK : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hδ : δ ≤ |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1|)
    (hH : |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| ≤ 1 / 4)
    (hq' : q' < 1) (hrow' : ∀ i, ∑ j ∈ univ.erase i, |a' i * K' i j| ≤ q')
    (hβ' : ∀ i, |a' i| ≤ β') (hE'hi : ∀ i j, |E' i j| ≤ ME')
    (htail : (n + 1) * ME' * β' * q' ^ (n + 1) / (1 - q') ≤ δ / 4) (m : ℤ) :
    δ / 4 ≤ |visitedCoeff (fun w => endpointWalkTerm a' K' E' w.2.1) univ - 2 * π * m| := by
  refine le_abs_visitedCoeff_univ_sub_of_rel (summable_endpointWalkTerm hq' hrow' hE'hi).of_abs
    hE hK hδ hH hρ (fun σ => ?_) ?_ m
  · exact abs_endpointWalkTerm_sub_le (n := n) hε hη σ (fun _ => ha _)
      (fun l => hK' _ _ (σ.injective.ne (Fin.castSucc_lt_succ (i := l)).ne)) (hE' _ _)
  · have h := abs_tsum_endpointWalkTerm_tail_le hq' hrow' hE'hi hβ' (n + 1)
      fun w => walkVisited w = univ
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
    exact h.trans htail

/-- **The full mixed difference after the replacement of endpoints.** Let the reference data
`a`, `K`, `E` satisfy the hypotheses of `le_abs_visitedCoeff_univ_sub_of_rel` (constant sign of
`E`, `K ≥ 0` off the diagonal, `δ ≤ |H| ≤ 1/4`). Let `a'`, `K'` (off the diagonal) and `F'` have
relative error at most `ε ≥ 0` with respect to `a`, `K` and `F`, let `|F| ≤ κ |E|` and
`|F + G - E| ≤ η |E|`, with `κ ((1 + ε) ^ (2 n + 2) - 1) + η ≤ 1/2`. Let the off-diagonal row
sums of `diag a · K` and `diag a' · K'` be at most `q < 1` and `q' < 1`, let `|a| ≤ β`,
`|a'| ≤ β'`, `|G| ≤ MG`, `|F'| ≤ MF`, and let
`(n + 1) MF β' q' ^ (n + 1) / (1 - q') + (n + 1) MG β q ^ (n + 1) / (1 - q) ≤ δ / 4`. Then the full
mixed difference of the new walk terms `(-1)ʲ F' (w 0) (w j) P'_w + (-1)ʲ G (w 0) (w j) P_w` is at
distance at least `δ / 4` from `2πℤ`. -/
theorem mixed_difference_endpoint_replacement_le_abs_sub {a a' : Fin (n + 1) → ℝ}
    {K K' E F F' G : Fin (n + 1) → Fin (n + 1) → ℝ} {ε η κ q q' β β' MF MG δ : ℝ}
    (hε : 0 ≤ ε) (ha : ∀ i, |a' i - a i| ≤ ε * |a i|)
    (hK' : ∀ i j, i ≠ j → |K' i j - K i j| ≤ ε * |K i j|)
    (hF : ∀ i j, |F' i j - F i j| ≤ ε * |F i j|) (hFE : ∀ i j, |F i j| ≤ κ * |E i j|)
    (hG : ∀ i j, |F i j + G i j - E i j| ≤ η * |E i j|)
    (hρ : κ * ((1 + ε) ^ (2 * n + 2) - 1) + η ≤ 1 / 2)
    (hE : (∀ i j, 0 ≤ E i j) ∨ ∀ i j, E i j ≤ 0) (hK : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hδ : δ ≤ |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1|)
    (hH : |∑ σ : Equiv.Perm (Fin (n + 1)), endpointWalkTerm a K E (permWalk σ).2.1| ≤ 1 / 4)
    (hq : q < 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q) (hβ : ∀ i, |a i| ≤ β)
    (hGhi : ∀ i j, |G i j| ≤ MG) (hq' : q' < 1)
    (hrow' : ∀ i, ∑ j ∈ univ.erase i, |a' i * K' i j| ≤ q') (hβ' : ∀ i, |a' i| ≤ β')
    (hFhi : ∀ i j, |F' i j| ≤ MF)
    (htail : (n + 1) * MF * β' * q' ^ (n + 1) / (1 - q') +
      (n + 1) * MG * β * q ^ (n + 1) / (1 - q) ≤ δ / 4) (m : ℤ) :
    δ / 4 ≤ |visitedCoeff (fun w => endpointWalkTerm a' K' F' w.2.1 +
      endpointWalkTerm a K G w.2.1) univ - 2 * π * m| := by
  refine le_abs_visitedCoeff_univ_sub_of_rel
    ((summable_endpointWalkTerm hq' hrow' hFhi).of_abs.add
      (summable_endpointWalkTerm hq hrow hGhi).of_abs) hE hK hδ hH hρ (fun σ => ?_) ?_ m
  · exact abs_endpointWalkTerm_add_sub_le (n := n) hε σ (fun _ => ha _)
      (fun l => hK' _ _ (σ.injective.ne (Fin.castSucc_lt_succ (i := l)).ne)) (hF _ _) (hFE _ _)
      (hG _ _)
  · have e (w : SiteWalk (Fin (n + 1))) :
        (if n + 1 ≤ w.1 ∧ walkVisited w = univ then
          endpointWalkTerm a' K' F' w.2.1 + endpointWalkTerm a K G w.2.1 else 0) =
        (if n + 1 ≤ w.1 ∧ walkVisited w = univ then endpointWalkTerm a' K' F' w.2.1 else 0) +
          if n + 1 ≤ w.1 ∧ walkVisited w = univ then endpointWalkTerm a K G w.2.1 else 0 := by
      split_ifs <;> simp
    rw [tsum_congr e, (summable_ite_endpointWalkTerm hq' hrow' hFhi).tsum_add
      (summable_ite_endpointWalkTerm hq hrow hGhi)]
    have h₁ := abs_tsum_endpointWalkTerm_tail_le hq' hrow' hFhi hβ' (n + 1)
      fun w => walkVisited w = univ
    have h₂ := abs_tsum_endpointWalkTerm_tail_le hq hrow hGhi hβ (n + 1)
      fun w => walkVisited w = univ
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h₁ h₂
    exact (abs_add_le _ _).trans (by linarith)

end Block

end SandpileBall
