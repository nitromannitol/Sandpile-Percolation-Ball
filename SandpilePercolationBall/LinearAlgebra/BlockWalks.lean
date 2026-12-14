import SandpilePercolationBall.LinearAlgebra.WalkExpansion

/-!
# Walk expansions grouped by visited sets, and walks between blocks

Let `ι` be a finite set of sites and `c w` an absolutely summable family of real coefficients
indexed by the walks `w` in `ι` (sequences with successive entries distinct, `SiteWalk ι`). For
`X i ∈ {0, 1}` the product of `X` along a walk is the monomial `X^S` of its set `S` of visited
sites, so a phase of the form `Ψ₀ + ∑_w c w X^{visited w}` is the multilinear polynomial
`∑_S a_S X^S` with `a_∅ = Ψ₀` and, for `S ≠ ∅`,
`a_S = ∑_{w : visited w = S} c w`
(the series regrouped by visited sets). If the sites are grouped into blocks, a set `S` meeting
two blocks only receives contributions from walks which jump between blocks, which gives
`∑_{S ∈ s} |a_S| 2 ^ #S ≤ ∑_{w jumps} |c w| 2 ^ #(visited w)` for any family `s` of such sets.

For the walk terms `(-1)ⁿ U (w 0) V (w n) ∏ₖ t (w k) ∏ₖ K (w k) (w (k + 1))` of a diagonally
scaled linear system (see `SandpileBall.walk_expansion_abstract`), whose off-diagonal row sums
satisfy `∑_{j ≠ i} |t i K i j| ≤ q` and whose row sums between blocks satisfy
`∑_{j in another block} |t i K i j| ≤ ε`, we bound the walks of length `n` with a jump between
blocks by `n qⁿ⁻¹ ε β ∑ᵢ |U i|`, marking one jump and using the row sums for the other steps.
When `q ≤ 1/4`, the weight `2 ^ #visited ≤ 2 ^ (n + 1)` is absorbed by the geometric decay: the
walks of length at least `N ≥ 1` with a jump have weighted total at most
`8 (N + 1) (2q) ^ (N - 1) ε β ∑ᵢ |U i|`.

## Main definitions

* `SandpileBall.walkVisited`: the set of sites visited by a walk.
* `SandpileBall.visitedCoeff c S`: the sum of `c w` over the walks visiting exactly `S`.
* `SandpileBall.walkPhaseCoeff Ψ₀ c`: the coefficients of `Ψ₀ + ∑_w c w X^{visited w}`.
* `SandpileBall.endpointWalkTerm`: the walk term with a general endpoint factor `E (w 0) (w n)`.
* `SandpileBall.HasBlockJump`: a sequence has two successive entries in different blocks.
* `SandpileBall.SiteWalk.map`: the image of a walk under an injective map of the sites.

## Main statements

* `SandpileBall.hasSum_mul_visitedCoeff`, `SandpileBall.add_eq_sum_walkPhaseCoeff_mul`: the
  regrouping of an absolutely summable walk series by visited sets.
* `SandpileBall.sum_abs_visitedCoeff_mul_two_pow_le`: the weighted coefficients of a family of
  sets are bounded by the walks visiting one of them;
  `SandpileBall.sum_abs_visitedCoeff_mul_two_pow_le_hasBlockJump`: for sets meeting two blocks,
  by the walks with a jump between blocks.
* `SandpileBall.sum_norm_walkTerm_hasBlockJump_le`: the walks of length `n` with a jump between
  blocks.
* `SandpileBall.summable_norm_walkTerm_mul_two_pow`,
  `SandpileBall.tsum_norm_walkTerm_hasBlockJump_le`,
  `SandpileBall.tsum_abs_endpointWalkTerm_hasBlockJump_le`: the weighted sums over the walks of
  length at least `N` with a jump between blocks.
* `SandpileBall.abs_tsum_endpointWalkTerm_tail_le`: the long walks with a general endpoint factor.
* `SandpileBall.visitedCoeff_image`: the coefficient of the image of a set under an injective map
  of the sites is computed from the walks in the source.
-/

open Finset

namespace SandpileBall

section Visited

variable {ι : Type*} [DecidableEq ι]

/-- The set of sites visited by a walk. -/
def walkVisited (w : SiteWalk ι) : Finset ι :=
  univ.image w.2.1

lemma mem_walkVisited {w : SiteWalk ι} {i : ι} : i ∈ walkVisited w ↔ ∃ m, w.2.1 m = i := by
  simp [walkVisited]

lemma walkVisited_nonempty (w : SiteWalk ι) : (walkVisited w).Nonempty :=
  ⟨w.2.1 0, mem_walkVisited.2 ⟨0, rfl⟩⟩

lemma card_walkVisited_le (w : SiteWalk ι) : #(walkVisited w) ≤ w.1 + 1 :=
  card_image_le.trans (by simp)

/-- The sum of the coefficients `c w` over the walks `w` visiting exactly the set `S`: the
coefficient of the monomial `X^S` when a walk series is regrouped by visited sets. -/
noncomputable def visitedCoeff (c : SiteWalk ι → ℝ) (S : Finset ι) : ℝ :=
  ∑' w, if walkVisited w = S then c w else 0

lemma summable_ite_walkVisited_eq {c : SiteWalk ι → ℝ} (hc : Summable c) (S : Finset ι) :
    Summable fun w => if walkVisited w = S then c w else 0 := by
  convert hc.indicator {w | walkVisited w = S} using 1
  funext w
  simp [Set.indicator_apply]

lemma visitedCoeff_empty (c : SiteWalk ι → ℝ) : visitedCoeff c ∅ = 0 := by
  simp [visitedCoeff, (walkVisited_nonempty _).ne_empty]

/-- **Regrouping by visited sets.** For an absolutely summable family `c`, the series
`∑_w c w f (visited w)` is the finite sum `∑_S visitedCoeff c S * f S`. -/
theorem hasSum_mul_visitedCoeff [Fintype ι] {c : SiteWalk ι → ℝ} (hc : Summable c)
    (f : Finset ι → ℝ) :
    HasSum (fun w => c w * f (walkVisited w)) (∑ S, visitedCoeff c S * f S) := by
  convert hasSum_sum fun S (_ : S ∈ univ) =>
    (summable_ite_walkVisited_eq hc S).hasSum.mul_right (f S) using 1
  · funext w
    rw [sum_eq_single (walkVisited w) (fun S _ hS => by simp [Ne.symm hS]) (by simp)]
    simp
  · rfl

/-- The coefficients of the multilinear polynomial `Ψ₀ + ∑_w c w X^{visited w}`: the constant
`Ψ₀` on the empty set, and `visitedCoeff c S` on the other sets. -/
noncomputable def walkPhaseCoeff (Ψ₀ : ℝ) (c : SiteWalk ι → ℝ) (S : Finset ι) : ℝ :=
  (if S = ∅ then Ψ₀ else 0) + visitedCoeff c S

lemma walkPhaseCoeff_of_nonempty (Ψ₀ : ℝ) (c : SiteWalk ι → ℝ) {S : Finset ι}
    (hS : S.Nonempty) : walkPhaseCoeff Ψ₀ c S = visitedCoeff c S := by
  simp [walkPhaseCoeff, hS.ne_empty]

/-- **Multilinear form of a walk series.** If `∑_w c w f (visited w)` converges to `A` for an
absolutely summable `c` and a function `f` of the sets with `f ∅ = 1` (for instance
`f S = X^S`), then `Ψ₀ + A = ∑_S walkPhaseCoeff Ψ₀ c S * f S`. -/
theorem add_eq_sum_walkPhaseCoeff_mul [Fintype ι] {c : SiteWalk ι → ℝ} (hc : Summable c)
    {f : Finset ι → ℝ} (hf : f ∅ = 1) {A : ℝ} (hA : HasSum (fun w => c w * f (walkVisited w)) A)
    (Ψ₀ : ℝ) : Ψ₀ + A = ∑ S, walkPhaseCoeff Ψ₀ c S * f S := by
  rw [(hasSum_mul_visitedCoeff hc f).unique hA |>.symm]
  simp only [walkPhaseCoeff, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte, hf, mul_one]

/-- **Weighted coefficients of a family of sets.** If every walk visiting a set of the family `s`
satisfies `P`, then `∑_{S ∈ s} |a_S| 2 ^ #S` is at most the weighted sum of `|c w|` over the walks
satisfying `P`. -/
theorem sum_abs_visitedCoeff_mul_two_pow_le {c : SiteWalk ι → ℝ}
    (hc : Summable fun w => |c w| * 2 ^ #(walkVisited w)) (s : Finset (Finset ι))
    (P : SiteWalk ι → Prop) [DecidablePred P] (hP : ∀ w, walkVisited w ∈ s → P w) :
    ∑ S ∈ s, |visitedCoeff c S| * 2 ^ #S ≤
      ∑' w, if P w then |c w| * 2 ^ #(walkVisited w) else 0 := by
  set h : SiteWalk ι → ℝ := fun w => |c w| * 2 ^ #(walkVisited w)
  have hc' : Summable c := hc.of_norm_bounded fun w => by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ one_le_two)
  have hind (Q : SiteWalk ι → Prop) [DecidablePred Q] :
      Summable fun w => if Q w then h w else 0 := by
    convert hc.indicator {w | Q w} using 1
    funext w
    simp [Set.indicator_apply, h]
  have hS (S : Finset ι) :
      |visitedCoeff c S| * 2 ^ #S ≤ ∑' w, if walkVisited w = S then h w else 0 := by
    have habs : Summable fun w => ‖if walkVisited w = S then c w else 0‖ :=
      (hind fun w => walkVisited w = S).of_nonneg_of_le (fun _ => norm_nonneg _) fun w => by
        split_ifs with hw
        · simp only [Real.norm_eq_abs, h]
          exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ one_le_two)
        · simp
    calc |visitedCoeff c S| * 2 ^ #S
        ≤ (∑' w, ‖if walkVisited w = S then c w else 0‖) * 2 ^ #S :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm habs) (by positivity)
      _ = ∑' w, ‖if walkVisited w = S then c w else 0‖ * 2 ^ #S := (tsum_mul_right).symm
      _ = ∑' w, if walkVisited w = S then h w else 0 := by
          refine tsum_congr fun w => ?_
          split_ifs with hw
          · simp [h, hw, Real.norm_eq_abs]
          · simp
  calc ∑ S ∈ s, |visitedCoeff c S| * 2 ^ #S
      ≤ ∑ S ∈ s, ∑' w, if walkVisited w = S then h w else 0 := sum_le_sum fun S _ => hS S
    _ = ∑' w, ∑ S ∈ s, if walkVisited w = S then h w else 0 :=
        (Summable.tsum_finsetSum fun S _ => hind _).symm
    _ = ∑' w, if walkVisited w ∈ s then h w else 0 :=
        tsum_congr fun w => sum_ite_eq s (walkVisited w) fun _ => h w
    _ ≤ ∑' w, if P w then h w else 0 := by
        refine (hind _).tsum_le_tsum (fun w => ?_) (hind _)
        by_cases hw : walkVisited w ∈ s
        · simp [hw, hP w hw]
        · simp only [hw, ↓reduceIte]
          split_ifs <;> positivity

end Visited

section Endpoint

variable {ι R : Type*}

/-- The term `(-1)ⁿ E (w 0) (w n) ∏ₖ a (w k) ∏ₖ K (w k) (w (k + 1))` of a sequence
`(w 0, …, w n)` in the walk expansion with endpoint factor `E`. -/
def endpointWalkTerm [CommRing R] (a : ι → R) (K E : ι → ι → R) {n : ℕ} (w : Fin (n + 1) → ι) :
    R :=
  (-1) ^ n * E (w 0) (w (Fin.last n)) * walkWeight a K w

lemma walkTerm_eq_endpointWalkTerm [CommRing R] (a : ι → R) (K : ι → ι → R) (U V : ι → R)
    {n : ℕ} (w : Fin (n + 1) → ι) :
    walkTerm a K U V w = endpointWalkTerm a K (fun i j => U i * V j) w := by
  simp only [walkTerm, endpointWalkTerm]
  ring

/-- A walk term with endpoint factor bounded by `ME` is bounded by `ME` times the walk term with
unit endpoint factors. -/
lemma abs_endpointWalkTerm_le {a : ι → ℝ} {K E : ι → ι → ℝ} {ME : ℝ}
    (hE : ∀ i j, |E i j| ≤ ME) {n : ℕ} (w : Fin (n + 1) → ι) :
    |endpointWalkTerm a K E w| ≤ ME * ‖walkTerm a K 1 1 w‖ := by
  rw [endpointWalkTerm, abs_mul, abs_mul, norm_walkTerm, Real.norm_eq_abs, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]
  simp only [Pi.one_apply, norm_one, one_mul, ← Real.norm_eq_abs, norm_walkWeight]
  exact mul_le_mul_of_nonneg_right (hE _ _) (by
    rw [walkWeight]
    exact mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _))

variable [Fintype ι] [DecidableEq ι]

/-- The walk terms with endpoint factor bounded by `ME` are absolutely summable. -/
lemma summable_endpointWalkTerm {a : ι → ℝ} {K E : ι → ι → ℝ} {q ME : ℝ} (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q) (hE : ∀ i j, |E i j| ≤ ME) :
    Summable fun w : SiteWalk ι => |endpointWalkTerm a K E w.2.1| :=
  ((summable_norm_walkTerm hq (by simpa only [Real.norm_eq_abs] using hrow) 1 1).mul_left
    ME).of_nonneg_of_le (fun _ => abs_nonneg _) fun w => abs_endpointWalkTerm_le hE w.2.1

/-- **Long walks with a general endpoint factor.** If `|E i j| ≤ ME`, `|a l| ≤ β` and the
off-diagonal row sums of `diag a · K` are at most `q < 1`, then the walks of length at least `N`
satisfying any condition `Q` contribute at most `#ι ME β q ^ N / (1 - q)` in absolute value. -/
theorem abs_tsum_endpointWalkTerm_tail_le {a : ι → ℝ} {K E : ι → ι → ℝ} {q ME β : ℝ}
    (hq : q < 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q) (hE : ∀ i j, |E i j| ≤ ME)
    (hβ : ∀ l, |a l| ≤ β) (N : ℕ) (Q : SiteWalk ι → Prop) [DecidablePred Q] :
    |∑' w : SiteWalk ι, if N ≤ w.1 ∧ Q w then endpointWalkTerm a K E w.2.1 else 0| ≤
      Fintype.card ι * ME * β * q ^ N / (1 - q) := by
  have hrow' : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q := by
    simpa only [Real.norm_eq_abs] using hrow
  have hs := summable_endpointWalkTerm hq hrow hE
  have hs₁ : Summable fun w : SiteWalk ι =>
      ‖if N ≤ w.1 ∧ Q w then endpointWalkTerm a K E w.2.1 else 0‖ :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun w => by
      split_ifs <;> simp [Real.norm_eq_abs]
  have hs₂ : Summable fun w : SiteWalk ι =>
      if N ≤ w.1 then ‖walkTerm a K 1 1 w.2.1‖ else 0 :=
    (summable_norm_walkTerm hq hrow' 1 1).of_nonneg_of_le (fun _ => by split_ifs <;> simp)
      fun _ => by split_ifs <;> simp
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : IsEmpty (SiteWalk ι) := ⟨fun w => hι.false (w.2.1 0)⟩
    simp
  have hME : 0 ≤ ME := (abs_nonneg _).trans (hE i₀ i₀)
  calc |∑' w : SiteWalk ι, if N ≤ w.1 ∧ Q w then endpointWalkTerm a K E w.2.1 else 0|
      ≤ ∑' w : SiteWalk ι, ‖if N ≤ w.1 ∧ Q w then endpointWalkTerm a K E w.2.1 else 0‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hs₁
    _ ≤ ∑' w : SiteWalk ι, ME * (if N ≤ w.1 then ‖walkTerm a K 1 1 w.2.1‖ else 0) := by
        refine hs₁.tsum_le_tsum (fun w => ?_) (hs₂.mul_left ME)
        by_cases hw : N ≤ w.1 ∧ Q w
        · simp only [hw, and_self, ↓reduceIte, Real.norm_eq_abs]
          exact abs_endpointWalkTerm_le hE w.2.1
        · simp only [hw, ↓reduceIte, norm_zero]
          split_ifs <;> positivity
    _ = ME * ∑' w : SiteWalk ι, (if N ≤ w.1 then ‖walkTerm a K 1 1 w.2.1‖ else 0) :=
        tsum_mul_left
    _ ≤ ME * ((∑ _i : ι, ‖(1 : ℝ)‖) * β * q ^ N / (1 - q)) :=
        mul_le_mul_of_nonneg_left (tsum_norm_walkTerm_tail_le hq hrow' (fun l => by
          simpa [Real.norm_eq_abs] using hβ l) 1 N) hME
    _ = Fintype.card ι * ME * β * q ^ N / (1 - q) := by
        simp only [norm_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
        ring

end Endpoint

section BlockJump

variable {ι B : Type*}

/-- A sequence `(w 0, …, w n)` jumps between blocks, for the block map `blk`, if two successive
entries lie in different blocks. -/
def HasBlockJump (blk : ι → B) {n : ℕ} (w : Fin (n + 1) → ι) : Prop :=
  ∃ m : Fin n, blk (w m.castSucc) ≠ blk (w m.succ)

instance [DecidableEq B] (blk : ι → B) {n : ℕ} (w : Fin (n + 1) → ι) :
    Decidable (HasBlockJump blk w) :=
  inferInstanceAs (Decidable (∃ m : Fin n, blk (w m.castSucc) ≠ blk (w m.succ)))

lemma hasBlockJump_cons_iff (blk : ι → B) {n : ℕ} (i : ι) (w : Fin (n + 1) → ι) :
    HasBlockJump blk (Fin.cons i w : Fin (n + 2) → ι) ↔
      blk i ≠ blk (w 0) ∨ HasBlockJump blk w := by
  simp only [HasBlockJump, Fin.exists_fin_succ, Fin.castSucc_zero, Fin.cons_zero,
    ← Fin.succ_castSucc, Fin.cons_succ]

lemma not_hasBlockJump_zero (blk : ι → B) (w : Fin 1 → ι) : ¬HasBlockJump blk w :=
  fun ⟨m, _⟩ => m.elim0

/-- Without a jump, a sequence stays in the block of its first entry. -/
lemma apply_eq_of_not_hasBlockJump (blk : ι → B) {n : ℕ} {w : Fin (n + 1) → ι}
    (hw : ¬HasBlockJump blk w) (m : Fin (n + 1)) : blk (w m) = blk (w 0) := by
  induction m using Fin.induction with
  | zero => rfl
  | succ m ih =>
    simp only [HasBlockJump, not_exists, not_not] at hw
    rw [← hw m, ih]

/-- A walk visiting two sites in different blocks jumps between blocks. -/
lemma hasBlockJump_of_mem_walkVisited [DecidableEq ι] (blk : ι → B)
    {w : SiteWalk ι} {x y : ι} (hx : x ∈ walkVisited w) (hy : y ∈ walkVisited w)
    (hxy : blk x ≠ blk y) : HasBlockJump blk w.2.1 := by
  by_contra h
  obtain ⟨m, rfl⟩ := mem_walkVisited.1 hx
  obtain ⟨m', rfl⟩ := mem_walkVisited.1 hy
  exact hxy ((apply_eq_of_not_hasBlockJump blk h m).trans
    (apply_eq_of_not_hasBlockJump blk h m').symm)

private lemma ite_or_le_add {P Q : Prop} [Decidable P] [Decidable Q] {T : ℝ} (hT : 0 ≤ T) :
    (if P ∨ Q then T else 0) ≤ (if P then T else 0) + (if Q then T else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, hT]

variable [Fintype ι] [DecidableEq B] (blk : ι → B)

/-- **Sequences with a jump between blocks, nonnegative data.** Let `a, K, V, U ≥ 0`, let the row
sums of `diag a · K` be at most `q`, their parts between blocks at most `ε`, and `a i V i ≤ β`.
Then the sequences of length `n` with a jump between blocks contribute at most
`n qⁿ⁻¹ ε β ∑ᵢ U i` to `∑_w U (w 0) V (w n) walkWeight a K w`. -/
theorem sum_ite_hasBlockJump_le {a V : ι → ℝ} {K : ι → ι → ℝ} {q ε β : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hK : ∀ i j, 0 ≤ K i j) (hV : ∀ i, 0 ≤ V i) (hq : 0 ≤ q)
    (hε : 0 ≤ ε) (hβ₀ : 0 ≤ β) (hrow : ∀ i, ∑ j, a i * K i j ≤ q)
    (hinter : ∀ i, ∑ j with blk j ≠ blk i, a i * K i j ≤ ε) (hβ : ∀ i, a i * V i ≤ β)
    (n : ℕ) (U : ι → ℝ) (hU : ∀ i, 0 ≤ U i) :
    ∑ w : Fin (n + 1) → ι,
        (if HasBlockJump blk w then U (w 0) * V (w (Fin.last n)) * walkWeight a K w else 0) ≤
      n * q ^ (n - 1) * ε * β * ∑ i, U i := by
  induction n generalizing U with
  | zero => simp [not_hasBlockJump_zero]
  | succ n ih =>
    have hW (w : Fin (n + 1) → ι) : 0 ≤ walkWeight a K w :=
      mul_nonneg (prod_nonneg fun _ _ => ha _) (prod_nonneg fun _ _ => hK _ _)
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    have hcons (p : ι × (Fin (n + 1) → ι)) :
        (Fin.consEquiv fun _ => ι) p = Fin.cons p.1 p.2 := rfl
    simp only [hcons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, walkWeight_cons,
      hasBlockJump_cons_iff]
    set U₁ : ι → ℝ := fun j => ∑ i, if blk i ≠ blk j then U i * a i * K i j else 0 with hU₁
    set U₂ : ι → ℝ := fun j => ∑ i, U i * a i * K i j with hU₂
    have hU₁₀ (j : ι) : 0 ≤ U₁ j := by
      refine sum_nonneg fun i _ => ?_
      split_ifs
      · exact mul_nonneg (mul_nonneg (hU i) (ha i)) (hK i j)
      · exact le_rfl
    have hU₂₀ (j : ι) : 0 ≤ U₂ j :=
      sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hU i) (ha i)) (hK i j)
    -- the first step jumps, or a later one does
    have hsplit : ∑ i, ∑ w : Fin (n + 1) → ι,
        (if blk i ≠ blk (w 0) ∨ HasBlockJump blk w then
          U i * V (w (Fin.last n)) * (a i * K i (w 0) * walkWeight a K w) else 0) ≤
        ∑ w : Fin (n + 1) → ι, U₁ (w 0) * V (w (Fin.last n)) * walkWeight a K w +
          ∑ w : Fin (n + 1) → ι, (if HasBlockJump blk w then
            U₂ (w 0) * V (w (Fin.last n)) * walkWeight a K w else 0) := by
      have h₁ (w : Fin (n + 1) → ι) : U₁ (w 0) * V (w (Fin.last n)) * walkWeight a K w =
          ∑ i, if blk i ≠ blk (w 0) then
            U i * V (w (Fin.last n)) * (a i * K i (w 0) * walkWeight a K w) else 0 := by
        rw [hU₁, sum_mul, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      have h₂ (w : Fin (n + 1) → ι) : (if HasBlockJump blk w then
          U₂ (w 0) * V (w (Fin.last n)) * walkWeight a K w else 0) =
          ∑ i, if HasBlockJump blk w then
            U i * V (w (Fin.last n)) * (a i * K i (w 0) * walkWeight a K w) else 0 := by
        split_ifs
        · rw [hU₂, sum_mul, sum_mul]
          exact sum_congr rfl fun i _ => by ring
        · simp
      simp only [h₁, h₂]
      conv_lhs => rw [sum_comm]
      rw [← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      exact ite_or_le_add
        (mul_nonneg (mul_nonneg (hU i) (hV _)) (mul_nonneg (mul_nonneg (ha i) (hK _ _)) (hW w)))
    -- the jump at the first step
    have hfirst : ∑ w : Fin (n + 1) → ι, U₁ (w 0) * V (w (Fin.last n)) * walkWeight a K w ≤
        q ^ n * β * (ε * ∑ i, U i) := by
      rw [← sum_mul_neumannVec]
      calc ∑ j, U₁ j * neumannVec a K V n j ≤ ∑ j, U₁ j * (q ^ n * β) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (neumannVec_le ha hK hV hrow hβ n j) (hU₁₀ j)
        _ = q ^ n * β * ∑ j, U₁ j := by rw [← sum_mul, mul_comm]
        _ ≤ q ^ n * β * (ε * ∑ i, U i) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hU₁, sum_comm, mul_sum]
            refine sum_le_sum fun i _ => ?_
            calc ∑ j, (if blk i ≠ blk j then U i * a i * K i j else 0)
                = U i * ∑ j with blk j ≠ blk i, a i * K i j := by
                  rw [mul_sum, sum_filter]
                  exact sum_congr rfl fun j _ => by
                    simp only [ne_comm (a := blk i)]
                    split_ifs <;> ring
              _ ≤ U i * ε := mul_le_mul_of_nonneg_left (hinter i) (hU i)
              _ = ε * U i := mul_comm _ _
    -- a later jump
    have hlater := ih U₂ hU₂₀
    have hU₂sum : ∑ j, U₂ j ≤ q * ∑ i, U i := by
      rw [hU₂, sum_comm, mul_sum]
      refine sum_le_sum fun i _ => ?_
      calc ∑ j, U i * a i * K i j = U i * ∑ j, a i * K i j := by
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by ring
        _ ≤ U i * q := mul_le_mul_of_nonneg_left (hrow i) (hU i)
        _ = q * U i := mul_comm _ _
    have hcoef : 0 ≤ (n : ℝ) * q ^ (n - 1) * ε * β := by positivity
    calc _ ≤ _ := hsplit
      _ ≤ q ^ n * β * (ε * ∑ i, U i) + n * q ^ (n - 1) * ε * β * (q * ∑ i, U i) :=
          add_le_add hfirst (hlater.trans (mul_le_mul_of_nonneg_left hU₂sum hcoef))
      _ = ((n + 1 : ℕ) : ℝ) * q ^ (n + 1 - 1) * ε * β * ∑ i, U i := by
          rcases n with _ | n
          · simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, Nat.sub_self,
              pow_zero, one_mul]
            ring
          · simp only [Nat.add_sub_cancel, pow_succ]
            push_cast
            ring

section Norm

variable {𝕜 : Type*} [NormedField 𝕜] [DecidableEq ι] {a V : ι → 𝕜} {K : ι → ι → 𝕜}
  {q ε β : ℝ}

/-- **Walks with a jump between blocks.** If the off-diagonal row sums of `diag a · K` are at
most `q`, their parts between blocks at most `ε`, and `‖a l V l‖ ≤ β`, then the walks of length
`n` with a jump between blocks have total norm at most `n qⁿ⁻¹ ε β ∑ᵢ ‖U i‖`. -/
theorem sum_norm_walkTerm_hasBlockJump_le
    (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q)
    (hinter : ∀ i, ∑ j with blk j ≠ blk i, ‖a i * K i j‖ ≤ ε)
    (hβ : ∀ l, ‖a l * V l‖ ≤ β) (U : ι → 𝕜) (n : ℕ) :
    ∑ w : {w : Fin (n + 1) → ι // IsWalk w},
        (if HasBlockJump blk w.1 then ‖walkTerm a K U V w.1‖ else 0) ≤
      n * q ^ (n - 1) * ε * β * ∑ i, ‖U i‖ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : IsEmpty {w : Fin (n + 1) → ι // IsWalk w} := ⟨fun w => hι.false (w.1 0)⟩
    simp
  have hq : 0 ≤ q := (sum_nonneg fun _ _ => norm_nonneg _).trans (hrow i₀)
  have hε : 0 ≤ ε := (sum_nonneg fun _ _ => norm_nonneg _).trans (hinter i₀)
  have hβ₀ : 0 ≤ β := (norm_nonneg _).trans (hβ i₀)
  have h := sum_ite_hasBlockJump_le blk (a := fun i => ‖a i‖)
    (K := offDiagPart fun i j => ‖K i j‖) (V := fun i => ‖V i‖) (fun _ => norm_nonneg _)
    (fun i j => by unfold offDiagPart; split_ifs <;> simp) (fun _ => norm_nonneg _) hq hε hβ₀
    (fun i => by
      rw [sum_offDiagPart_apply _ i (fun _ x => ‖a i‖ * x) fun _ => mul_zero _]
      simpa [norm_mul] using hrow i)
    (fun i => by
      refine le_of_eq_of_le (sum_congr rfl fun j hj => ?_) (hinter i)
      have hji : i ≠ j := fun h => (mem_filter.1 hj).2 (h ▸ rfl)
      simp [offDiagPart, hji, norm_mul])
    (fun l => by simpa [norm_mul] using hβ l) n (fun i => ‖U i‖) (fun _ => norm_nonneg _)
  refine le_of_eq_of_le ?_ h
  have hG (w : Fin (n + 1) → ι) (hw : (if HasBlockJump blk w then ‖U (w 0)‖ *
      ‖V (w (Fin.last n))‖ * walkWeight (fun i => ‖a i‖) (offDiagPart fun i j => ‖K i j‖) w
      else 0) ≠ 0) : IsWalk w := by
    by_contra hnw
    rw [walkWeight_offDiagPart_of_not_isWalk _ _ hnw] at hw
    simp at hw
  rw [← sum_filter_of_ne fun w _ => hG w, sum_subtype _ (p := IsWalk) (fun w => by simp)]
  refine sum_congr rfl fun w _ => ?_
  rw [norm_walkTerm, walkWeight_offDiagPart_of_isWalk _ _ w.2]

/-- With `q < 1/2`, the walk terms remain absolutely summable with the weight `2 ^ #visited`. -/
theorem summable_norm_walkTerm_mul_two_pow (hq : q < 1 / 2)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q) (U V : ι → 𝕜) :
    Summable fun w : SiteWalk ι => ‖walkTerm a K U V w.2.1‖ * 2 ^ #(walkVisited w) := by
  have hrow' (i : ι) : ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ max q 0 :=
    (hrow i).trans (le_max_left _ _)
  set β := ∑ l, ‖a l * V l‖
  have hβ : ∀ l, ‖a l * V l‖ ≤ β := fun l =>
    single_le_sum (f := fun l => ‖a l * V l‖) (fun _ _ => norm_nonneg _) (mem_univ l)
  have h2q : 2 * max q 0 < 1 := by
    rcases le_total q 0 with h | h
    · rw [max_eq_right h]
      norm_num
    · rw [max_eq_left h]
      linarith
  refine (summable_sigma_of_nonneg fun _ => by positivity).2 ⟨fun _ => .of_finite, ?_⟩
  refine .of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) h2q).mul_left (2 * (∑ i, ‖U i‖) * β))
  rw [tsum_fintype]
  calc ∑ w : {w : Fin (n + 1) → ι // IsWalk w},
        ‖walkTerm a K U V w.1‖ * 2 ^ #(walkVisited ⟨n, w⟩)
      ≤ ∑ w : {w : Fin (n + 1) → ι // IsWalk w}, ‖walkTerm a K U V w.1‖ * 2 ^ (n + 1) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ one_le_two (card_walkVisited_le _)) (norm_nonneg _)
    _ = (∑ w : {w : Fin (n + 1) → ι // IsWalk w}, ‖walkTerm a K U V w.1‖) * 2 ^ (n + 1) := by
        rw [sum_mul]
    _ ≤ ((∑ i, ‖U i‖) * max q 0 ^ n * β) * 2 ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (sum_norm_walkTerm_le hrow' hβ U n) (by positivity)
    _ = 2 * (∑ i, ‖U i‖) * β * (2 * max q 0) ^ n := by ring

end Norm

end BlockJump

section Series

/-- `∑_{n ≥ N} n xⁿ⁻¹ = x ^ (N - 1) (x / (1 - x)² + N / (1 - x))` for `0 ≤ x < 1`, `N ≥ 1`. -/
lemma hasSum_ite_le_mul_pow_sub_one {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < 1) {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun n : ℕ => if N ≤ n then (n : ℝ) * x ^ (n - 1) else 0)
      (x ^ (N - 1) * (x / (1 - x) ^ 2 + N / (1 - x))) := by
  rw [← hasSum_nat_add_iff' N]
  have h0 : ∑ i ∈ range N, (if N ≤ i then (i : ℝ) * x ^ (i - 1) else 0) = 0 :=
    sum_eq_zero fun i hi => by simp [(mem_range.1 hi).not_ge]
  rw [h0, sub_zero]
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := x)
    (by rwa [Real.norm_of_nonneg hx₀])).add ((hasSum_geometric_of_lt_one hx₀ hx).mul_left
      (N : ℝ))
  convert h1.mul_left (x ^ (N - 1)) using 1
  · funext m
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte]
    have : m + N - 1 = m + (N - 1) := by omega
    rw [this, pow_add]
    push_cast
    ring
  · rw [div_eq_mul_inv (N : ℝ)]

/-- `∑_{n ≥ N} n xⁿ⁻¹ ≤ 2 (N + 1) x ^ (N - 1)` for `0 ≤ x ≤ 1/2`, `N ≥ 1`. -/
lemma tsum_ite_le_mul_pow_sub_one_le {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1 / 2) {N : ℕ}
    (hN : 1 ≤ N) :
    ∑' n : ℕ, (if N ≤ n then (n : ℝ) * x ^ (n - 1) else 0) ≤ 2 * (N + 1) * x ^ (N - 1) := by
  rw [(hasSum_ite_le_mul_pow_sub_one hx₀ (by linarith) hN).tsum_eq]
  have h1x : 0 < 1 - x := by linarith
  have ha : x / (1 - x) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb : (N : ℝ) / (1 - x) ≤ 2 * N := by
    rw [div_le_iff₀ h1x]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  calc x ^ (N - 1) * (x / (1 - x) ^ 2 + N / (1 - x)) ≤ x ^ (N - 1) * (2 + 2 * N) :=
        mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
    _ = 2 * (N + 1) * x ^ (N - 1) := by ring

end Series

section JumpSum

variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq B] (blk : ι → B)
  {𝕜 : Type*} [NormedField 𝕜] {a V : ι → 𝕜} {K : ι → ι → 𝕜} {q ε β : ℝ}

/-- **Weighted walks with a jump between blocks.** If the off-diagonal row sums of `diag a · K`
are at most `q ≤ 1/4`, their parts between blocks at most `ε`, and `‖a l V l‖ ≤ β`, then for
`N ≥ 1` the walks of length at least `N` with a jump between blocks satisfy
`∑_w ‖walkTerm w‖ 2 ^ #(visited w) ≤ 8 (N + 1) (2q) ^ (N - 1) ε β ∑ᵢ ‖U i‖`. -/
theorem tsum_norm_walkTerm_hasBlockJump_le (hq : q ≤ 1 / 4)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q)
    (hinter : ∀ i, ∑ j with blk j ≠ blk i, ‖a i * K i j‖ ≤ ε)
    (hβ : ∀ l, ‖a l * V l‖ ≤ β) (U : ι → 𝕜) {N : ℕ} (hN : 1 ≤ N) :
    ∑' w : SiteWalk ι, (if HasBlockJump blk w.2.1 ∧ N ≤ w.1 then
        ‖walkTerm a K U V w.2.1‖ * 2 ^ #(walkVisited w) else 0) ≤
      8 * (N + 1) * (2 * q) ^ (N - 1) * ε * β * ∑ i, ‖U i‖ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : IsEmpty (SiteWalk ι) := ⟨fun w => hι.false (w.2.1 0)⟩
    simp
  have hq₀ : 0 ≤ q := (sum_nonneg fun _ _ => norm_nonneg _).trans (hrow i₀)
  have hε : 0 ≤ ε := (sum_nonneg fun _ _ => norm_nonneg _).trans (hinter i₀)
  have hβ₀ : 0 ≤ β := (norm_nonneg _).trans (hβ i₀)
  set C := 4 * ε * β * ∑ i, ‖U i‖ with hC
  have hC₀ : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε) hβ₀) (sum_nonneg fun _ _ => norm_nonneg _)
  have hs := summable_norm_walkTerm_mul_two_pow (by linarith) hrow U V
  have hf : Summable fun w : SiteWalk ι => if HasBlockJump blk w.2.1 ∧ N ≤ w.1 then
      ‖walkTerm a K U V w.2.1‖ * 2 ^ #(walkVisited w) else 0 :=
    hs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
  have hg := (hasSum_ite_le_mul_pow_sub_one (x := 2 * q) (by positivity) (by linarith) hN)
  rw [hf.tsum_sigma' fun _ => .of_finite]
  calc ∑' n, ∑' w : {w : Fin (n + 1) → ι // IsWalk w},
        (if HasBlockJump blk w.1 ∧ N ≤ n then
          ‖walkTerm a K U V w.1‖ * 2 ^ #(walkVisited ⟨n, w⟩) else 0)
      ≤ ∑' n : ℕ, C * (if N ≤ n then (n : ℝ) * (2 * q) ^ (n - 1) else 0) := by
        refine Summable.tsum_le_tsum (fun n => ?_)
          ((summable_sigma_of_nonneg fun _ => by split_ifs <;> positivity).1 hf).2
          (hg.summable.mul_left C)
        rw [tsum_fintype]
        by_cases hn : N ≤ n
        · have hn1 : 1 ≤ n := hN.trans hn
          simp only [hn, and_true, ↓reduceIte]
          calc ∑ w : {w : Fin (n + 1) → ι // IsWalk w}, (if HasBlockJump blk w.1 then
                ‖walkTerm a K U V w.1‖ * 2 ^ #(walkVisited ⟨n, w⟩) else 0)
              ≤ ∑ w : {w : Fin (n + 1) → ι // IsWalk w}, (if HasBlockJump blk w.1 then
                ‖walkTerm a K U V w.1‖ else 0) * 2 ^ (n + 1) := by
                refine sum_le_sum fun w _ => ?_
                split_ifs
                · exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ one_le_two (card_walkVisited_le _)) (norm_nonneg _)
                · simp
            _ = (∑ w : {w : Fin (n + 1) → ι // IsWalk w}, (if HasBlockJump blk w.1 then
                ‖walkTerm a K U V w.1‖ else 0)) * 2 ^ (n + 1) := by rw [sum_mul]
            _ ≤ (n * q ^ (n - 1) * ε * β * ∑ i, ‖U i‖) * 2 ^ (n + 1) :=
                mul_le_mul_of_nonneg_right
                  (sum_norm_walkTerm_hasBlockJump_le blk hrow hinter hβ U n) (by positivity)
            _ = C * (n * (2 * q) ^ (n - 1)) := by
                obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                simp only [Nat.add_sub_cancel, hC]
                ring
        · simp only [hn, and_false, ↓reduceIte, sum_const_zero, mul_zero, le_refl]
    _ = C * (2 * q) ^ (N - 1) * (2 * q / (1 - 2 * q) ^ 2 + N / (1 - 2 * q)) := by
        rw [tsum_mul_left, hg.tsum_eq]
        ring
    _ ≤ C * (2 * (N + 1) * (2 * q) ^ (N - 1)) := by
        rw [mul_assoc, ← hg.tsum_eq]
        exact mul_le_mul_of_nonneg_left
          (tsum_ite_le_mul_pow_sub_one_le (by positivity) (by linarith) hN) hC₀
    _ = 8 * (N + 1) * (2 * q) ^ (N - 1) * ε * β * ∑ i, ‖U i‖ := by
        rw [hC]
        ring

/-- **Weighted walks with a jump between blocks, general endpoint factor.** If `|E i j| ≤ ME`,
`|a l| ≤ β`, the off-diagonal row sums of `diag a · K` are at most `q ≤ 1/4` and their parts
between blocks at most `ε`, then for `N ≥ 1` the walks of length at least `N` with a jump between
blocks satisfy `∑_w |endpointWalkTerm w| 2 ^ #(visited w) ≤ 8 (N + 1) (2q) ^ (N - 1) ε β #ι ME`. -/
theorem tsum_abs_endpointWalkTerm_hasBlockJump_le {a : ι → ℝ} {K E : ι → ι → ℝ} {ME : ℝ}
    (hq : q ≤ 1 / 4) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hinter : ∀ i, ∑ j with blk j ≠ blk i, |a i * K i j| ≤ ε) (hE : ∀ i j, |E i j| ≤ ME)
    (hβ : ∀ l, |a l| ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    ∑' w : SiteWalk ι, (if HasBlockJump blk w.2.1 ∧ N ≤ w.1 then
        |endpointWalkTerm a K E w.2.1| * 2 ^ #(walkVisited w) else 0) ≤
      8 * (N + 1) * (2 * q) ^ (N - 1) * ε * β * (Fintype.card ι * ME) := by
  have hrow' : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q := by
    simpa only [Real.norm_eq_abs] using hrow
  have hinter' : ∀ i, ∑ j with blk j ≠ blk i, ‖a i * K i j‖ ≤ ε := by
    simpa only [Real.norm_eq_abs] using hinter
  have hβ' : ∀ l, ‖a l * (1 : ι → ℝ) l‖ ≤ β := fun l => by simpa using hβ l
  have h := tsum_norm_walkTerm_hasBlockJump_le blk hq hrow' hinter' hβ' (1 : ι → ℝ) hN
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : IsEmpty (SiteWalk ι) := ⟨fun w => hι.false (w.2.1 0)⟩
    simp
  have hME : 0 ≤ ME := (abs_nonneg _).trans (hE i₀ i₀)
  have hs := summable_norm_walkTerm_mul_two_pow (by linarith) hrow' (1 : ι → ℝ) 1
  have hf : Summable fun w : SiteWalk ι => if HasBlockJump blk w.2.1 ∧ N ≤ w.1 then
      ‖walkTerm a K 1 1 w.2.1‖ * 2 ^ #(walkVisited w) else 0 :=
    hs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
  calc ∑' w : SiteWalk ι, (if HasBlockJump blk w.2.1 ∧ N ≤ w.1 then
        |endpointWalkTerm a K E w.2.1| * 2 ^ #(walkVisited w) else 0)
      ≤ ∑' w : SiteWalk ι, ME * (if HasBlockJump blk w.2.1 ∧ N ≤ w.1 then
        ‖walkTerm a K 1 1 w.2.1‖ * 2 ^ #(walkVisited w) else 0) := by
        refine Summable.tsum_le_tsum (fun w => ?_) ((hf.mul_left ME).of_nonneg_of_le
          (fun _ => by split_ifs <;> positivity) (fun w => ?_)) (hf.mul_left ME)
        · split_ifs
          · rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (abs_endpointWalkTerm_le hE _) (by positivity)
          · simp
        · split_ifs
          · rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (abs_endpointWalkTerm_le hE _) (by positivity)
          · simp
    _ = ME * ∑' w : SiteWalk ι, (if HasBlockJump blk w.2.1 ∧ N ≤ w.1 then
        ‖walkTerm a K 1 1 w.2.1‖ * 2 ^ #(walkVisited w) else 0) := tsum_mul_left
    _ ≤ ME * (8 * (N + 1) * (2 * q) ^ (N - 1) * ε * β * ∑ _i : ι, ‖(1 : ι → ℝ) _i‖) :=
        mul_le_mul_of_nonneg_left h hME
    _ = 8 * (N + 1) * (2 * q) ^ (N - 1) * ε * β * (Fintype.card ι * ME) := by
        simp only [Pi.one_apply, norm_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
        ring

/-- With `q < 1/2`, the walk terms with endpoint factor bounded by `ME` remain absolutely
summable with the weight `2 ^ #visited`. -/
theorem summable_abs_endpointWalkTerm_mul_two_pow {a : ι → ℝ} {K E : ι → ι → ℝ} {ME : ℝ}
    (hq : q < 1 / 2) (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hE : ∀ i j, |E i j| ≤ ME) :
    Summable fun w : SiteWalk ι => |endpointWalkTerm a K E w.2.1| * 2 ^ #(walkVisited w) :=
  ((summable_norm_walkTerm_mul_two_pow hq (by simpa only [Real.norm_eq_abs] using hrow)
    (1 : ι → ℝ) 1).mul_left ME).of_nonneg_of_le (fun _ => by positivity) fun w => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_endpointWalkTerm_le hE _) (by positivity)

omit [Fintype ι] in
/-- If every set of the family `s` meets two blocks, the weighted coefficients of `s` are bounded
by the weighted walks with a jump between blocks. -/
theorem sum_abs_visitedCoeff_mul_two_pow_le_hasBlockJump {c : SiteWalk ι → ℝ}
    (hc : Summable fun w => |c w| * 2 ^ #(walkVisited w)) (s : Finset (Finset ι))
    (hs : ∀ S ∈ s, ∃ x ∈ S, ∃ y ∈ S, blk x ≠ blk y) :
    ∑ S ∈ s, |visitedCoeff c S| * 2 ^ #S ≤
      ∑' w, if HasBlockJump blk w.2.1 then |c w| * 2 ^ #(walkVisited w) else 0 :=
  sum_abs_visitedCoeff_mul_two_pow_le hc s _ fun w hw => by
    obtain ⟨x, hx, y, hy, hxy⟩ := hs _ hw
    exact hasBlockJump_of_mem_walkVisited blk hx hy hxy

end JumpSum

section Map

variable {ι κ R : Type*}

/-- The image `(e (w 0), …, e (w n))` of a walk under an injective map `e` of the sites. -/
def SiteWalk.map (e : κ → ι) (he : Function.Injective e) (w : SiteWalk κ) : SiteWalk ι :=
  ⟨w.1, e ∘ w.2.1, fun m h => w.2.2 m (he h)⟩

lemma SiteWalk.map_injective (e : κ → ι) (he : Function.Injective e) :
    Function.Injective (SiteWalk.map e he) := by
  rintro ⟨n, w, hw⟩ ⟨n', w', hw'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  have h' : e ∘ w = e ∘ w' := congrArg Subtype.val (eq_of_heq h)
  obtain rfl : w = w' := funext fun m => he (congrFun h' m)
  rfl

lemma walkTerm_map [CommRing R] (e : κ → ι) (he : Function.Injective e) (a : ι → R)
    (K : ι → ι → R) (U V : ι → R) (w : SiteWalk κ) :
    walkTerm a K U V (SiteWalk.map e he w).2.1 =
      walkTerm (a ∘ e) (fun i j => K (e i) (e j)) (U ∘ e) (V ∘ e) w.2.1 :=
  rfl

lemma endpointWalkTerm_map [CommRing R] (e : κ → ι) (he : Function.Injective e) (a : ι → R)
    (K E : ι → ι → R) (w : SiteWalk κ) :
    endpointWalkTerm a K E (SiteWalk.map e he w).2.1 =
      endpointWalkTerm (a ∘ e) (fun i j => K (e i) (e j)) (fun i j => E (e i) (e j)) w.2.1 :=
  rfl

variable [DecidableEq ι] [DecidableEq κ]

lemma walkVisited_map (e : κ → ι) (he : Function.Injective e) (w : SiteWalk κ) :
    walkVisited (SiteWalk.map e he w) = (walkVisited w).image e := by
  rw [walkVisited, walkVisited, image_image]
  rfl

/-- **Coefficients of images.** The coefficient of the image `S.image e` of a set under an
injective map `e` of the sites is the coefficient of `S` for the walks in the source. -/
theorem visitedCoeff_image (c : SiteWalk ι → ℝ) (e : κ → ι) (he : Function.Injective e)
    (S : Finset κ) :
    visitedCoeff c (S.image e) = visitedCoeff (fun w => c (SiteWalk.map e he w)) S := by
  unfold visitedCoeff
  symm
  convert (SiteWalk.map_injective e he).tsum_eq
    (f := fun w => if walkVisited w = S.image e then c w else 0) ?_ using 1
  · refine tsum_congr fun w => ?_
    simp only [walkVisited_map, (image_injective he).eq_iff]
  · rintro ⟨n, w, hwalk⟩ hw
    rw [Function.mem_support] at hw
    split_ifs at hw with hS
    · have hmem (m : Fin (n + 1)) : ∃ x, e x = w m := by
        have : w m ∈ S.image e := hS ▸ mem_walkVisited.2 ⟨m, rfl⟩
        obtain ⟨x, -, hx⟩ := mem_image.1 this
        exact ⟨x, hx⟩
      choose v hv using hmem
      refine ⟨⟨n, v, fun m h => hwalk m (by rw [← hv, ← hv, h])⟩, ?_⟩
      simp only [SiteWalk.map]
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext hv)))
    · exact absurd rfl hw

end Map

end SandpileBall
