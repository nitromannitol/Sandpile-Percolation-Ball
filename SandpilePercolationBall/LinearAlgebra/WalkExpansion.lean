import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Walk expansion of a diagonally scaled linear system

Let `ι` be a finite index set, `a : ι → 𝕜` a diagonal, `K : ι → ι → 𝕜` a kernel and `V : ι → 𝕜`.
We study the system
`Z i = a i * (V i - ∑_{j ≠ i} K i j * Z j)`,
i.e. `(I + diag a · K_off) Z = diag a · V`, under the off-diagonal row-sum bound
`∑_{j ≠ i} ‖a i * K i j‖ ≤ q < 1`. The Neumann series `Z = ∑ₙ (-diag a · K_off)ⁿ diag a · V`
expands `∑ᵢ U i * Z i` over walks `w = (w 0, …, w n)` in `ι` of every length `n ≥ 0` whose
successive entries are distinct:
`∑ᵢ U i * Z i = ∑_w (-1)ⁿ U (w 0) V (w n) ∏ₖ a (w k) ∏ₖ K (w k) (w (k + 1))`,
with absolute convergence and a geometric bound `q ^ n` on the walks of length `n`.

When `a = t * X` with `‖X i‖ ≤ 1`, this is the expansion of the signed changed drops of a
conductance perturbation: the term of a walk is `(-1)ⁿ U (w 0) V (w n) P_w ∏ₖ X (w k)` with
`P_w = ∏ₖ t (w k) ∏ₖ K (w k) (w (k + 1))`, and for `X i ∈ {0, 1}` the product `∏ₖ X (w k)` is the
product of `X` over the visited sites.

## Main definitions

* `SandpileBall.IsWalk`: a sequence `Fin (n + 1) → ι` with successive entries distinct.
* `SandpileBall.SiteWalk ι`: walks of all lengths, as a sigma type over the length.
* `SandpileBall.walkWeight a K w = ∏ₖ a (w k) * ∏ₖ K (w k) (w (k + 1))`.
* `SandpileBall.walkTerm a K U V w = (-1)ⁿ U (w 0) V (w n) walkWeight a K w`.

## Main statements

* `SandpileBall.existsUnique_walkSystem`: the system has exactly one solution.
* `SandpileBall.hasSum_walkTerm`: the walk expansion of `∑ᵢ U i * Z i`.
* `SandpileBall.summable_norm_walkTerm`, `SandpileBall.sum_norm_walkTerm_le`,
  `SandpileBall.tsum_norm_walkTerm_tail_le`: absolute convergence, the bound `q ^ n` on the
  walks of length `n` and the bound `q ^ J / (1 - q)` on the walks of length at least `J`.
* `SandpileBall.hasSum_sum_walkTerm`: the expansion grouped by length.
* `SandpileBall.hasSum_walkTerm_endpoint`: the expansion for a general endpoint factor
  `E (w 0) (w n)`, whose value is expressed through the Green matrix of the system.
* `SandpileBall.walk_expansion_abstract`: uniqueness, absolute convergence and the expansion for
  `a = t * X` with `‖X i‖ ≤ 1`; `SandpileBall.hasSum_walkTerm_mul_prod_visited` is the form with
  the product of `X` over the visited sites when `X i ∈ {0, 1}`.
* `SandpileBall.prod_comp_eq_prod_image`: for idempotent `X`, `∏ₖ X (w k)` is the product of `X`
  over the visited sites.
-/

open Finset Filter Topology

namespace SandpileBall

section Algebra

variable {ι R : Type*}

/-- A sequence `(w 0, …, w n)` is a walk if its successive entries are distinct. -/
def IsWalk {n : ℕ} (w : Fin (n + 1) → ι) : Prop :=
  ∀ k : Fin n, w k.castSucc ≠ w k.succ

instance [DecidableEq ι] {n : ℕ} (w : Fin (n + 1) → ι) : Decidable (IsWalk w) :=
  inferInstanceAs (Decidable (∀ k : Fin n, w k.castSucc ≠ w k.succ))

/-- Walks in `ι` of every length `n ≥ 0`: the first component is the length `n`, the second a
sequence `(w 0, …, w n)` with successive entries distinct. -/
abbrev SiteWalk (ι : Type*) : Type _ :=
  Σ n : ℕ, {w : Fin (n + 1) → ι // IsWalk w}

lemma isWalk_cons_iff {n : ℕ} (i : ι) (w : Fin (n + 1) → ι) :
    IsWalk (Fin.cons i w : Fin (n + 2) → ι) ↔ i ≠ w 0 ∧ IsWalk w := by
  simp only [IsWalk, Fin.forall_fin_succ, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc,
    Fin.cons_succ]

/-- The weight `∏ₖ a (w k) * ∏ₖ K (w k) (w (k + 1))` of a sequence `(w 0, …, w n)`. -/
def walkWeight [CommMonoid R] (a : ι → R) (K : ι → ι → R) {n : ℕ} (w : Fin (n + 1) → ι) : R :=
  (∏ k, a (w k)) * ∏ k : Fin n, K (w k.castSucc) (w k.succ)

/-- The term `(-1)ⁿ U (w 0) V (w n) ∏ₖ a (w k) ∏ₖ K (w k) (w (k + 1))` of a sequence
`(w 0, …, w n)` in the walk expansion. -/
def walkTerm [CommRing R] (a : ι → R) (K : ι → ι → R) (U V : ι → R) {n : ℕ}
    (w : Fin (n + 1) → ι) : R :=
  (-1) ^ n * U (w 0) * V (w (Fin.last n)) * walkWeight a K w

lemma walkWeight_cons [CommMonoid R] (a : ι → R) (K : ι → ι → R) {n : ℕ} (i : ι)
    (w : Fin (n + 1) → ι) :
    walkWeight a K (Fin.cons i w : Fin (n + 2) → ι) = a i * K i (w 0) * walkWeight a K w := by
  have ha : ∏ k, a ((Fin.cons i w : Fin (n + 2) → ι) k) = a i * ∏ k, a (w k) := by
    rw [Fin.prod_univ_succ (fun k => a ((Fin.cons i w : Fin (n + 2) → ι) k))]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hK : ∏ k : Fin (n + 1), K ((Fin.cons i w : Fin (n + 2) → ι) k.castSucc)
      ((Fin.cons i w : Fin (n + 2) → ι) k.succ) =
      K i (w 0) * ∏ k : Fin n, K (w k.castSucc) (w k.succ) := by
    rw [Fin.prod_univ_succ (fun k : Fin (n + 1) => K ((Fin.cons i w : Fin (n + 2) → ι)
      k.castSucc) ((Fin.cons i w : Fin (n + 2) → ι) k.succ))]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]
  rw [walkWeight, walkWeight, ha, hK]
  ac_rfl

lemma walkWeight_mul [CommMonoid R] (t X : ι → R) (K : ι → ι → R) {n : ℕ}
    (w : Fin (n + 1) → ι) :
    walkWeight (t * X) K w = walkWeight t K w * ∏ k, X (w k) := by
  simp only [walkWeight, Pi.mul_apply, prod_mul_distrib]
  exact mul_right_comm _ _ _

lemma walkTerm_mul [CommRing R] (t X : ι → R) (K : ι → ι → R) (U V : ι → R) {n : ℕ}
    (w : Fin (n + 1) → ι) :
    walkTerm (t * X) K U V w = walkTerm t K U V w * ∏ k, X (w k) := by
  simp only [walkTerm, walkWeight_mul]
  ring

/-- For idempotent `X` (for instance `X i ∈ {0, 1}`) the product of `X` along a sequence is the
product of `X` over the set of visited sites. -/
lemma prod_comp_eq_prod_image [CommMonoid R] [DecidableEq ι] {X : ι → R}
    (hX : ∀ i, IsIdempotentElem (X i)) {n : ℕ} (w : Fin n → ι) :
    ∏ k, X (w k) = ∏ i ∈ univ.image w, X i := by
  rw [prod_comp]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨k, -, rfl⟩ := mem_image.1 hi
  obtain ⟨m, hm⟩ : ∃ m, #{l ∈ univ | w l = w k} = m + 1 :=
    Nat.exists_eq_add_one.2 (card_pos.2 ⟨k, by simp⟩)
  rw [hm, (hX _).pow_succ_eq]

section OffDiag

variable [DecidableEq ι]

/-- The off-diagonal part of a kernel. -/
def offDiagPart [Zero R] (K : ι → ι → R) (i j : ι) : R :=
  if i = j then 0 else K i j

lemma walkWeight_offDiagPart_of_isWalk [CommMonoid R] [Zero R] (a : ι → R) (K : ι → ι → R)
    {n : ℕ} {w : Fin (n + 1) → ι} (hw : IsWalk w) :
    walkWeight a (offDiagPart K) w = walkWeight a K w := by
  simp only [walkWeight, offDiagPart, hw _, ↓reduceIte]

lemma walkWeight_offDiagPart_of_not_isWalk [CommMonoidWithZero R] (a : ι → R)
    (K : ι → ι → R) {n : ℕ} {w : Fin (n + 1) → ι} (hw : ¬IsWalk w) :
    walkWeight a (offDiagPart K) w = 0 := by
  simp only [IsWalk, not_forall, not_not] at hw
  obtain ⟨k, hk⟩ := hw
  simp only [walkWeight]
  rw [prod_eq_zero (mem_univ k) (by simp [offDiagPart, hk]), mul_zero]

/-- A sum over `j` of a function of `offDiagPart K i j` vanishing at `0` is the sum over `j ≠ i`
of the same function of `K i j`. -/
lemma sum_offDiagPart_apply [Fintype ι] [Zero R] {M : Type*} [AddCommMonoid M]
    (K : ι → ι → R) (i : ι) (g : ι → R → M) (hg : ∀ j, g j 0 = 0) :
    ∑ j, g j (offDiagPart K i j) = ∑ j ∈ univ.erase i, g j (K i j) := by
  rw [← sum_erase _ (a := i) (by simp [offDiagPart, hg])]
  exact sum_congr rfl fun j hj => by simp [offDiagPart, (ne_of_mem_erase hj).symm]

lemma sum_offDiagPart_mul [Fintype ι] [NonUnitalNonAssocSemiring R] (K : ι → ι → R)
    (Z : ι → R) (i : ι) :
    ∑ j, offDiagPart K i j * Z j = ∑ j ∈ univ.erase i, K i j * Z j :=
  sum_offDiagPart_apply K i (fun j x => x * Z j) fun _ => zero_mul _

end OffDiag

variable [Fintype ι]

/-- The vectors `(diag a · K)ⁿ (diag a · V)`, defined recursively. -/
def neumannVec [CommSemiring R] (a : ι → R) (K : ι → ι → R) (V : ι → R) : ℕ → ι → R
  | 0, i => a i * V i
  | n + 1, i => a i * ∑ j, K i j * neumannVec a K V n j

/-- The entries of `(diag a · K)ⁿ (diag a · V)` paired with `U` are the sums over sequences of
length `n` of `U (w 0) V (w n) walkWeight a K w`. -/
theorem sum_mul_neumannVec [CommSemiring R] (a V : ι → R) (K : ι → ι → R) (n : ℕ)
    (U : ι → R) :
    ∑ i, U i * neumannVec a K V n i =
      ∑ w : Fin (n + 1) → ι, U (w 0) * V (w (Fin.last n)) * walkWeight a K w := by
  induction n generalizing U with
  | zero =>
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι).symm _ _ fun i => ?_)
    simp [neumannVec, walkWeight]
    ring
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    have hcons (p : ι × (Fin (n + 1) → ι)) : (Fin.consEquiv fun _ => ι) p = Fin.cons p.1 p.2 :=
      rfl
    simp only [hcons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, walkWeight_cons, neumannVec]
    have h := ih fun j => ∑ i, U i * a i * K i j
    simp only [sum_mul] at h
    calc ∑ i, U i * (a i * ∑ j, K i j * neumannVec a K V n j)
        = ∑ j, ∑ i, U i * a i * K i j * neumannVec a K V n j := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := h
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => by ring

lemma neumannVec_neg [CommRing R] (a V : ι → R) (K : ι → ι → R) (n : ℕ) (i : ι) :
    neumannVec a (-K) V n i = (-1) ^ n * neumannVec a K V n i := by
  induction n generalizing i with
  | zero => simp [neumannVec]
  | succ n ih =>
    simp only [neumannVec, Pi.neg_apply, ih, mul_sum]
    exact sum_congr rfl fun j _ => by ring

/-- The sum of `sum_mul_neumannVec` for the off-diagonal part of `K` runs over walks. -/
theorem sum_mul_neumannVec_offDiagPart [DecidableEq ι] [CommSemiring R] (a V : ι → R)
    (K : ι → ι → R) (n : ℕ) (U : ι → R) :
    ∑ i, U i * neumannVec a (offDiagPart K) V n i =
      ∑ w : {w : Fin (n + 1) → ι // IsWalk w}, U (w.1 0) * V (w.1 (Fin.last n)) *
        walkWeight a K w.1 := by
  rw [sum_mul_neumannVec, ← sum_filter_of_ne (p := IsWalk) fun w _ hw => ?_,
    sum_subtype _ (p := IsWalk) (by simp)]
  · exact sum_congr rfl fun w _ => by rw [walkWeight_offDiagPart_of_isWalk _ _ w.2]
  · by_contra h
    exact hw (by rw [walkWeight_offDiagPart_of_not_isWalk _ _ h, mul_zero])

/-- The signed version: the walk terms of length `n` sum to the `n`-th term of the Neumann
series of `(I + diag a · K_off)⁻¹ diag a · V`, paired with `U`. -/
theorem sum_walkTerm_eq [DecidableEq ι] [CommRing R] (a V : ι → R) (K : ι → ι → R) (n : ℕ)
    (U : ι → R) :
    ∑ w : {w : Fin (n + 1) → ι // IsWalk w}, walkTerm a K U V w.1 =
      ∑ i, U i * neumannVec a (-offDiagPart K) V n i := by
  simp only [neumannVec_neg, mul_left_comm _ ((-1 : R) ^ n), ← mul_sum,
    sum_mul_neumannVec_offDiagPart, walkTerm, mul_assoc]

end Algebra

section Bounds

section Norm

variable {ι 𝕜 : Type*} [NormedField 𝕜]

lemma norm_walkWeight (a : ι → 𝕜) (K : ι → ι → 𝕜) {n : ℕ} (w : Fin (n + 1) → ι) :
    ‖walkWeight a K w‖ = walkWeight (fun i => ‖a i‖) (fun i j => ‖K i j‖) w := by
  simp [walkWeight, norm_prod]

lemma norm_walkTerm (a : ι → 𝕜) (K : ι → ι → 𝕜) (U V : ι → 𝕜) {n : ℕ}
    (w : Fin (n + 1) → ι) :
    ‖walkTerm a K U V w‖ =
      ‖U (w 0)‖ * ‖V (w (Fin.last n))‖ * walkWeight (fun i => ‖a i‖) (fun i j => ‖K i j‖) w := by
  simp [walkTerm, norm_walkWeight]

end Norm

variable {ι : Type*} [Fintype ι]

/-- The geometric bound on `(diag a · K)ⁿ (diag a · V)` for nonnegative data with row sums of
`diag a · K` at most `q`. -/
lemma neumannVec_le {a V : ι → ℝ} {K : ι → ι → ℝ} {q β : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ i j, 0 ≤ K i j) (hV : ∀ i, 0 ≤ V i) (hrow : ∀ i, ∑ j, a i * K i j ≤ q)
    (hβ : ∀ i, a i * V i ≤ β) (n : ℕ) (i : ι) : neumannVec a K V n i ≤ q ^ n * β := by
  induction n generalizing i with
  | zero => simpa [neumannVec] using hβ i
  | succ n ih =>
    have hq : 0 ≤ q := (sum_nonneg fun j _ => mul_nonneg (ha i) (hK i j)).trans (hrow i)
    have hβ0 : 0 ≤ β := (mul_nonneg (ha i) (hV i)).trans (hβ i)
    calc a i * ∑ j, K i j * neumannVec a K V n j
        ≤ a i * ∑ j, K i j * (q ^ n * β) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hK i j)) (ha i)
      _ = (∑ j, a i * K i j) * (q ^ n * β) := by
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ q * (q ^ n * β) := mul_le_mul_of_nonneg_right (hrow i) (by positivity)
      _ = q ^ (n + 1) * β := by ring

variable {𝕜 : Type*} [NormedField 𝕜]

/-- `(diag a · K)ⁿ (diag a · V)` is dominated by the same vector built from the norms. -/
lemma norm_neumannVec_le (a V : ι → 𝕜) (K : ι → ι → 𝕜) (n : ℕ) (i : ι) :
    ‖neumannVec a K V n i‖ ≤
      neumannVec (fun i => ‖a i‖) (fun i j => ‖K i j‖) (fun i => ‖V i‖) n i := by
  induction n generalizing i with
  | zero => simp [neumannVec]
  | succ n ih =>
    simp only [neumannVec, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
      (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)

variable [DecidableEq ι] {a U V Z : ι → 𝕜} {K : ι → ι → 𝕜} {q β : ℝ}

/-- The walk terms of length `n` have total norm at most `(∑ᵢ ‖U i‖) qⁿ β`. -/
theorem sum_norm_walkTerm_le (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q)
    (hβ : ∀ l, ‖a l * V l‖ ≤ β) (U : ι → 𝕜) (n : ℕ) :
    ∑ w : {w : Fin (n + 1) → ι // IsWalk w}, ‖walkTerm a K U V w.1‖ ≤
      (∑ i, ‖U i‖) * q ^ n * β := by
  simp only [norm_walkTerm]
  calc _ = ∑ i, ‖U i‖ * neumannVec (fun i => ‖a i‖) (offDiagPart fun i j => ‖K i j‖)
        (fun i => ‖V i‖) n i := (sum_mul_neumannVec_offDiagPart _ _ _ n _).symm
    _ ≤ ∑ i, ‖U i‖ * (q ^ n * β) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (neumannVec_le
        (fun _ => norm_nonneg _) (fun i j => ?_) (fun _ => norm_nonneg _) (fun i => ?_)
        (fun l => ?_) n i) (norm_nonneg _)
      · unfold offDiagPart; split_ifs <;> simp
      · rw [sum_offDiagPart_apply _ i (fun _ x => ‖a i‖ * x) fun _ => mul_zero _]
        simpa [norm_mul] using hrow i
      · simpa [norm_mul] using hβ l
    _ = (∑ i, ‖U i‖) * q ^ n * β := by rw [← sum_mul, mul_assoc]

/-- The row-sum bound for `diag (t * X) · K` follows from the one for `diag t · K` when
`‖X i‖ ≤ 1`. Together with `walkTerm_mul`, this applies the bounds below to the walk terms
`walkTerm t K U V w * ∏ₖ X (w k)`. -/
lemma sum_norm_mul_le_of_norm_le_one {t X : ι → 𝕜} (hX : ∀ i, ‖X i‖ ≤ 1)
    (hK : ∀ i, ∑ j ∈ univ.erase i, ‖t i * K i j‖ ≤ q) (i : ι) :
    ∑ j ∈ univ.erase i, ‖(t * X) i * K i j‖ ≤ q := by
  refine (sum_le_sum fun j _ => ?_).trans (hK i)
  rw [Pi.mul_apply, mul_right_comm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hX i)

/-- The row-sum bound with `max q 0` in place of `q`. -/
private lemma row_le_max (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q) (i : ι) :
    ∑ j, ‖a i * (-offDiagPart K) i j‖ ≤ max q 0 := by
  simp only [Pi.neg_apply]
  rw [sum_offDiagPart_apply K i (fun _ x => ‖a i * -x‖) fun _ => by simp]
  simp only [mul_neg, norm_neg]
  exact (hrow i).trans (le_max_left _ _)

private lemma norm_neumannVec_le_geom (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q)
    (n : ℕ) (i : ι) :
    ‖neumannVec a (-offDiagPart K) V n i‖ ≤ max q 0 ^ n * ∑ l, ‖a l * V l‖ := by
  refine (norm_neumannVec_le _ _ _ n i).trans (neumannVec_le (fun _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun i => ?_) (fun l => ?_) n i)
  · simpa [norm_mul] using row_le_max hrow i
  · simpa [norm_mul] using single_le_sum (f := fun l => ‖a l * V l‖)
      (fun _ _ => norm_nonneg _) (mem_univ l)

/-- The system in the form `Z = diag a · V + diag a · (-K_off) Z`. -/
private lemma eq_add_of_walkSystem
    (hZ : ∀ i, Z i = a i * (V i - ∑ j ∈ univ.erase i, K i j * Z j)) (i : ι) :
    Z i = a i * V i + a i * ∑ j, (-offDiagPart K) i j * Z j := by
  rw [hZ i, ← sum_offDiagPart_mul]
  simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]
  ring

/-- Absolute convergence of the walk expansion. -/
theorem summable_norm_walkTerm (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q) (U V : ι → 𝕜) :
    Summable fun w : SiteWalk ι => ‖walkTerm a K U V w.2.1‖ := by
  have hrow' (i : ι) : ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ max q 0 :=
    (hrow i).trans (le_max_left _ _)
  refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun _ => .of_finite, ?_⟩
  refine .of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (le_max_right _ _) (max_lt hq zero_lt_one)).mul_left
      (∑ i, ‖U i‖) |>.mul_right (∑ l, ‖a l * V l‖))
  rw [tsum_fintype]
  exact sum_norm_walkTerm_le hrow' (fun l => single_le_sum (f := fun l => ‖a l * V l‖)
    (fun _ _ => norm_nonneg _) (mem_univ l)) U n

/-- The walks of length at least `J` have total norm at most `(∑ᵢ ‖U i‖) β q ^ J / (1 - q)`. -/
theorem tsum_norm_walkTerm_tail_le (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q) (hβ : ∀ l, ‖a l * V l‖ ≤ β)
    (U : ι → 𝕜) (J : ℕ) :
    ∑' w : SiteWalk ι, (if J ≤ w.1 then ‖walkTerm a K U V w.2.1‖ else 0) ≤
      (∑ i, ‖U i‖) * β * q ^ J / (1 - q) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : IsEmpty (SiteWalk ι) := ⟨fun w => hι.false (w.2.1 0)⟩
    simp
  have hq0 : 0 ≤ q := (sum_nonneg fun _ _ => norm_nonneg _).trans (hrow i₀)
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ i₀)
  set C := (∑ i, ‖U i‖) * β
  have hC : 0 ≤ C := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) hβ0
  have hf : Summable fun w : SiteWalk ι =>
      if J ≤ w.1 then ‖walkTerm a K U V w.2.1‖ else 0 :=
    (summable_norm_walkTerm hq hrow U V).of_nonneg_of_le
      (fun _ => by split_ifs <;> simp) (fun _ => by split_ifs <;> simp)
  have hg : Summable fun n : ℕ => if J ≤ n then C * q ^ n else 0 :=
    ((summable_geometric_of_lt_one hq0 hq).mul_left C).of_nonneg_of_le
      (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs; exacts [le_rfl, by positivity])
  rw [hf.tsum_sigma' fun _ => .of_finite]
  calc ∑' n, ∑' w : {w : Fin (n + 1) → ι // IsWalk w},
        (if J ≤ n then ‖walkTerm a K U V w.1‖ else 0)
      ≤ ∑' n : ℕ, if J ≤ n then C * q ^ n else 0 := by
        refine Summable.tsum_le_tsum (fun n => ?_)
          ((summable_sigma_of_nonneg fun _ => by split_ifs <;> simp).1 hf).2 hg
        rw [tsum_fintype]
        split_ifs
        · exact (sum_norm_walkTerm_le hrow hβ U n).trans_eq (by ring)
        · simp
    _ = C * q ^ J / (1 - q) := by
        rw [← hg.sum_add_tsum_nat_add J, sum_eq_zero fun n hn => by
          simp [(mem_range.1 hn).not_ge]]
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, pow_add, zero_add]
        rw [show (fun m => C * (q ^ m * q ^ J)) = fun m => C * q ^ J * q ^ m from
          funext fun m => by ring, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq, div_eq_mul_inv]

variable [CompleteSpace 𝕜]

private lemma summable_neumannVec (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q) (i : ι) :
    Summable fun n => neumannVec a (-offDiagPart K) V n i :=
  .of_norm_bounded ((summable_geometric_of_lt_one (le_max_right _ _)
    (max_lt hq zero_lt_one)).mul_right _) fun n => norm_neumannVec_le_geom hrow n i

/-- The Neumann series converges to the solution of the system. -/
theorem hasSum_neumannVec (hq : q < 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q)
    (hZ : ∀ i, Z i = a i * (V i - ∑ j ∈ univ.erase i, K i j * Z j)) (i : ι) :
    HasSum (fun n => neumannVec a (-offDiagPart K) V n i) (Z i) := by
  set q' := max q 0
  have hq0 : 0 ≤ q' := le_max_right _ _
  set Y : ℕ → ι → 𝕜 := fun N i => ∑ n ∈ range N, neumannVec a (-offDiagPart K) V n i
  have hY (N : ℕ) (i : ι) :
      Z i - Y (N + 1) i = a i * ∑ j, (-offDiagPart K) i j * (Z j - Y N j) := by
    simp only [Y, sum_range_succ', neumannVec, ← mul_sum, mul_sub, sum_sub_distrib]
    rw [sum_comm, eq_add_of_walkSystem hZ i]
    simp only [mul_sum]
    ring
  have hbound (N : ℕ) : ∀ i, ‖Z i - Y N i‖ ≤ q' ^ N * ‖Z‖ := by
    induction N with
    | zero => simpa [Y] using norm_le_pi_norm Z
    | succ N ih =>
      intro i
      rw [hY, mul_sum]
      calc ‖∑ j, a i * ((-offDiagPart K) i j * (Z j - Y N j))‖
          ≤ ∑ j, ‖a i * (-offDiagPart K) i j‖ * (q' ^ N * ‖Z‖) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
            rw [← mul_assoc, norm_mul]
            exact mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)
        _ ≤ q' * (q' ^ N * ‖Z‖) := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (row_le_max hrow i) (by positivity)
        _ = q' ^ (N + 1) * ‖Z‖ := by ring
  refine ((summable_neumannVec hq hrow i).hasSum_iff_tendsto_nat).2
    (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => (norm_sub_rev _ _).trans_le
    (hbound N i)) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 (max_lt hq zero_lt_one)).mul_const ‖Z‖

/-- Under the row-sum bound the system `Z i = a i * (V i - ∑_{j ≠ i} K i j * Z j)` has exactly
one solution. -/
theorem existsUnique_walkSystem (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q) (V : ι → 𝕜) :
    ∃! Z : ι → 𝕜, ∀ i, Z i = a i * (V i - ∑ j ∈ univ.erase i, K i j * Z j) := by
  refine ⟨fun i => ∑' n, neumannVec a (-offDiagPart K) V n i, fun i => ?_, fun Z hZ => ?_⟩
  · have hs := summable_neumannVec (V := V) hq hrow
    beta_reduce
    rw [(hs i).tsum_eq_zero_add]
    simp only [neumannVec]
    rw [tsum_mul_left,
      Summable.tsum_finsetSum fun j _ => (hs j).mul_left ((-offDiagPart K) i j)]
    simp only [tsum_mul_left]
    rw [← sum_offDiagPart_mul]
    simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]
    ring
  · exact funext fun i => (hasSum_neumannVec hq hrow hZ i).tsum_eq.symm

/-- **Walk expansion.** If `Z` solves `Z i = a i * (V i - ∑_{j ≠ i} K i j * Z j)` and the
off-diagonal row sums of `diag a · K` are at most `q < 1`, then `∑ᵢ U i * Z i` is the sum over
all walks `w = (w 0, …, w n)` of `(-1)ⁿ U (w 0) V (w n) ∏ₖ a (w k) ∏ₖ K (w k) (w (k + 1))`. -/
theorem hasSum_walkTerm (hq : q < 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q)
    (hZ : ∀ i, Z i = a i * (V i - ∑ j ∈ univ.erase i, K i j * Z j)) (U : ι → 𝕜) :
    HasSum (fun w : SiteWalk ι => walkTerm a K U V w.2.1) (∑ i, U i * Z i) :=
  HasSum.sigma_of_hasSum
    (hasSum_sum fun i _ => (hasSum_neumannVec hq hrow hZ i).mul_left (U i))
    (fun n => by rw [← sum_walkTerm_eq]; exact hasSum_fintype _)
    (summable_norm_walkTerm hq hrow U V).of_norm

/-- The walk expansion grouped by the length of the walks. -/
theorem hasSum_sum_walkTerm (hq : q < 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q)
    (hZ : ∀ i, Z i = a i * (V i - ∑ j ∈ univ.erase i, K i j * Z j)) (U : ι → 𝕜) :
    HasSum (fun n => ∑ w : {w : Fin (n + 1) → ι // IsWalk w}, walkTerm a K U V w.1)
      (∑ i, U i * Z i) := by
  simp only [sum_walkTerm_eq]
  exact hasSum_sum fun i _ => (hasSum_neumannVec hq hrow hZ i).mul_left (U i)

/-- **Walk expansion with general endpoint factors.** Let `G` be the Green matrix of the system:
for each `l`, the vector `G · l` solves it with right-hand side the indicator of `l`. Then the
walk terms with endpoint factor `E (w 0) (w n)` sum to `∑ᵢ ∑ₗ E i l * G i l`. -/
theorem hasSum_walkTerm_endpoint (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, ‖a i * K i j‖ ≤ q) {G : ι → ι → 𝕜}
    (hG : ∀ i l, G i l = a i * ((if i = l then 1 else 0) - ∑ j ∈ univ.erase i, K i j * G j l))
    (E : ι → ι → 𝕜) :
    HasSum (fun w : SiteWalk ι =>
        (-1) ^ w.1 * E (w.2.1 0) (w.2.1 (Fin.last w.1)) * walkWeight a K w.2.1)
      (∑ i, ∑ l, E i l * G i l) := by
  rw [sum_comm]
  convert hasSum_sum fun l (_ : l ∈ univ) => hasSum_walkTerm
    (V := fun i => if i = l then 1 else 0) (Z := fun i => G i l) hq hrow (fun i => hG i l)
    (fun i => E i l) using 1
  funext w
  simp [walkTerm, mul_ite, ite_mul]

/-- **Walk expansion of a conductance perturbation.** Let `‖X i‖ ≤ 1`, let the off-diagonal row
sums satisfy `∑_{j ≠ i} ‖t i * K i j‖ ≤ q < 1`, and let `Z` solve
`Z i = t i * X i * (V i - ∑_{j ≠ i} K i j * Z j)`. Then `Z` is the only solution, and
`∑ᵢ U i * Z i` is the absolutely convergent sum over all walks `w = (w 0, …, w n)` of
`(-1)ⁿ U (w 0) V (w n) P_w ∏ₖ X (w k)`, where `P_w = ∏ₖ t (w k) ∏ₖ K (w k) (w (k + 1))`. -/
theorem walk_expansion_abstract {t X : ι → 𝕜} (hq : q < 1) (hX : ∀ i, ‖X i‖ ≤ 1)
    (hK : ∀ i, ∑ j ∈ univ.erase i, ‖t i * K i j‖ ≤ q)
    (hZ : ∀ i, Z i = t i * X i * (V i - ∑ j ∈ univ.erase i, K i j * Z j)) (U : ι → 𝕜) :
    (∀ Z' : ι → 𝕜, (∀ i, Z' i = t i * X i * (V i - ∑ j ∈ univ.erase i, K i j * Z' j)) →
      Z' = Z) ∧
    (Summable fun w : SiteWalk ι => ‖walkTerm t K U V w.2.1 * ∏ k, X (w.2.1 k)‖) ∧
    HasSum (fun w : SiteWalk ι => walkTerm t K U V w.2.1 * ∏ k, X (w.2.1 k))
      (∑ i, U i * Z i) := by
  have hrow := sum_norm_mul_le_of_norm_le_one hX hK
  simp only [← walkTerm_mul]
  exact ⟨fun Z' hZ' => (existsUnique_walkSystem hq hrow V).unique hZ' hZ,
    summable_norm_walkTerm hq hrow U V, hasSum_walkTerm hq hrow hZ U⟩

/-- The walk expansion for `X i ∈ {0, 1}`, with the product of `X` over the visited sites. -/
theorem hasSum_walkTerm_mul_prod_visited {t X : ι → 𝕜} (hq : q < 1)
    (hX : ∀ i, X i = 0 ∨ X i = 1) (hK : ∀ i, ∑ j ∈ univ.erase i, ‖t i * K i j‖ ≤ q)
    (hZ : ∀ i, Z i = t i * X i * (V i - ∑ j ∈ univ.erase i, K i j * Z j)) (U : ι → 𝕜) :
    HasSum (fun w : SiteWalk ι => walkTerm t K U V w.2.1 * ∏ i ∈ univ.image w.2.1, X i)
      (∑ i, U i * Z i) := by
  have hidem (i : ι) : IsIdempotentElem (X i) := by
    rcases hX i with h | h <;> simp [h, IsIdempotentElem]
  simp only [← prod_comp_eq_prod_image hidem]
  exact (walk_expansion_abstract hq (fun i => by rcases hX i with h | h <;> simp [h]) hK hZ
    U).2.2

end Bounds

end SandpileBall
