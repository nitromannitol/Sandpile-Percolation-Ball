import SandpilePercolationBall.Lattice.Animals
import SandpilePercolationBall.Percolation.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Pieces of a path at a fixed displacement

Let `γ` be a simple path in `ℤ^d`, indexed by `[m, n]`, whose steps have Euclidean length at
most one, and let `t > 0`. Cut the path greedily into consecutive *pieces*: the first piece
starts at `γ m` and stops at the first site at Euclidean distance at least `t` from `γ m`; each
further piece starts where the previous one stops. The last, incomplete piece is discarded. This
is the predicate `IsPathPieces γ t m n k a`: there are `k` complete pieces, and the piece `j`
runs over the indices `[a j, a (j + 1)]`.

* Every site of a piece before its last one is at distance less than `t` from the start, and
  the last one is one step further. So a piece stays within Euclidean distance `t + 1`, hence
  within sup distance `⌈t⌉₊ < t + 1`, of its start, and a simple path has at most
  `(2⌈t⌉₊ + 1)^d ≤ (2t + 3)^d` sites in a piece.
* Each complete piece advances the distance from `γ m` by less than `t + 1`, and the discarded
  piece by less than `t`. If the endpoints are at distance at least `S`, there are at least
  `⌊S / (t + 1)⌋₊` complete pieces.
* Let `Φ : ℤ^d → ℝ^d` reproduce the displacements along the path up to a relative error
  `ε ≤ 1/4` and an additive error `E ≤ t/8`. Across a piece the displacement is at least `t`,
  so `Φ` moves by at least `(3/4) t - t/8 ≥ t/2`. A piece has fewer than `(2t + 3)^d` steps, so
  by the triangle inequality `Φ` moves some step of the piece by at least `t / (2 (2t + 3)^d)`.

Selecting one such step in each complete piece gives at least `⌊S / (t + 1)⌋₊` steps of the
path, in distinct pieces, each moved by at least `t / (2 (2t + 3)^d)` by `Φ`.

## Main statements

* `exists_isPathPieces`: the greedy decomposition exists.
* `IsPathPieces.floor_div_le`: the number of complete pieces.
* `IsPathPieces.norm_sub_lt_add_one`, `IsPathPieces.mem_boxFinsetAt`, `IsPathPieces.card_le`:
  the size of a piece.
* `IsPathPieces.half_le_norm_sub`: the displacement of `Φ` across a piece.
* `IsPathPieces.exists_step`: a step of a piece moved by `Φ`.
* `exists_pathPieces_steps`: the selection, for a path indexed by `[m, n]`. A list `p` is read
  as the path `fun i => p.getD i 0`, with the hypotheses supplied by
  `norm_getD_succ_sub_le_one` and `getD_ne_getD_of_nodup`; restricting `[m, n]` restricts to a
  sub-path.
* `exists_sublist_zip_tail_steps`: the selection for a simple path given as a list `p`, as a
  sublist of its list of steps `p.zip p.tail`. It applies to any sub-path `q <:+: p`, whose
  steps form a sublist of those of `p` by `zip_tail_infix`.
-/

namespace SandpileBall

open Finset
open scoped List

variable {d : ℕ}

/-! ### Steps and boxes -/

private theorem norm_toEuclidean_unitVec_eq_one (i : Fin d) :
    ‖toEuclidean (unitVec i)‖ = 1 := by
  have h : toEuclidean (unitVec i) = EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [toEuclidean_apply, unitVec, PiLp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [h]
  simp

/-- An open bond has Euclidean length one. -/
theorem norm_toEuclidean_sub_eq_one_of_openAdj {ω : Config d} {x y : Site d}
    (h : OpenAdj ω x y) : ‖toEuclidean y - toEuclidean x‖ = 1 := by
  obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · rw [← toEuclidean_sub, add_sub_cancel_left, norm_toEuclidean_unitVec_eq_one]
  · rw [norm_sub_rev, ← toEuclidean_sub, add_sub_cancel_left, norm_toEuclidean_unitVec_eq_one]

/-- A path of open bonds is a path of steps of Euclidean length at most one. -/
theorem isChain_norm_sub_le_one_of_openAdj {ω : Config d} {p : List (Site d)}
    (hp : p.IsChain (OpenAdj ω)) :
    p.IsChain fun x y => ‖toEuclidean y - toEuclidean x‖ ≤ 1 :=
  hp.imp fun _ _ h => (norm_toEuclidean_sub_eq_one_of_openAdj h).le

private theorem card_boxFinsetAt_eq_pow (z : Site d) (r : ℕ) :
    #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- Sites at Euclidean distance less than `t + 1` are at sup distance at most `⌈t⌉₊`. -/
theorem mem_boxFinsetAt_of_norm_sub_lt {x y : Site d} {t : ℝ}
    (h : ‖toEuclidean x - toEuclidean y‖ < t + 1) : x ∈ boxFinsetAt y ⌈t⌉₊ := by
  refine mem_boxFinsetAt.2 fun c => ?_
  have h₁ := PiLp.norm_apply_le (toEuclidean x - toEuclidean y) c
  rw [PiLp.sub_apply, toEuclidean_apply, toEuclidean_apply, Real.norm_eq_abs] at h₁
  have h₂ : ((|x c - y c| : ℤ) : ℝ) < ((⌈t⌉₊ : ℤ) : ℝ) + 1 := by
    push_cast
    linarith [Nat.le_ceil t]
  exact Int.lt_add_one_iff.1 (by exact_mod_cast h₂)

/-! ### The greedy decomposition into pieces -/

/-- `IsPathPieces γ t m n k a`: the greedy decomposition of the path `γ` on the indices `[m, n]`
into `k` complete pieces at displacement `t`. The piece `j < k` runs over the indices
`[a j, a (j + 1)]`: it starts at `γ (a j)`, where the previous piece stops, and stops at the
first index at which `γ` is at Euclidean distance at least `t` from `γ (a j)`. The indices
`[a k, n]` stay at distance less than `t` from `γ (a k)`: they form the discarded incomplete
piece. -/
structure IsPathPieces (γ : ℕ → Site d) (t : ℝ) (m n k : ℕ) (a : ℕ → ℕ) : Prop where
  /-- The first piece starts at `m`. -/
  start : a 0 = m
  /-- Each piece has at least one step. -/
  lt_succ : ∀ j < k, a j < a (j + 1)
  /-- The complete pieces end no later than `n`. -/
  le_end : a k ≤ n
  /-- Each piece stops at distance at least `t` from its start. -/
  le_norm : ∀ j < k, t ≤ ‖toEuclidean (γ (a (j + 1))) - toEuclidean (γ (a j))‖
  /-- Before it stops, each piece stays at distance less than `t` from its start. -/
  norm_lt : ∀ j < k, ∀ i, a j ≤ i → i < a (j + 1) →
    ‖toEuclidean (γ i) - toEuclidean (γ (a j))‖ < t
  /-- The discarded piece stays at distance less than `t` from its start. -/
  norm_lt_of_le_end : ∀ i, a k ≤ i → i ≤ n → ‖toEuclidean (γ i) - toEuclidean (γ (a k))‖ < t

/-- **Greedy decomposition.** For `t > 0`, every path on the indices `[m, n]` has a greedy
decomposition into pieces at displacement `t`. -/
theorem exists_isPathPieces (γ : ℕ → Site d) {t : ℝ} (ht : 0 < t) {m n : ℕ} (hmn : m ≤ n) :
    ∃ k a, IsPathPieces γ t m n k a := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, n - m = r := ⟨_, rfl⟩
  induction r using Nat.strong_induction_on generalizing m with
  | _ r ih =>
  by_cases hfar : ∃ b, m ≤ b ∧ b ≤ n ∧ t ≤ ‖toEuclidean (γ b) - toEuclidean (γ m)‖
  · -- The first piece stops at the first index `b` at distance at least `t` from `γ m`.
    obtain ⟨hmb, hbn, hb⟩ := Nat.find_spec hfar
    have hmin : ∀ i, m ≤ i → i ≤ n → t ≤ ‖toEuclidean (γ i) - toEuclidean (γ m)‖ →
        Nat.find hfar ≤ i := fun i hi hin h => Nat.find_min' hfar ⟨hi, hin, h⟩
    set b := Nat.find hfar
    have hmb' : m < b := by
      refine lt_of_le_of_ne hmb fun hbm => ?_
      rw [← hbm, sub_self, norm_zero] at hb
      exact hb.not_gt ht
    obtain ⟨k, a, ha⟩ := ih (n - b) (by omega) hbn rfl
    refine ⟨k + 1, fun j => match j with | 0 => m | j + 1 => a j,
      ⟨rfl, ?_, ha.le_end, ?_, ?_, ha.norm_lt_of_le_end⟩⟩
    · rintro (_ | j) hj
      · simpa [ha.start] using hmb'
      · exact ha.lt_succ j (by omega)
    · rintro (_ | j) hj
      · simpa [ha.start] using hb
      · exact ha.le_norm j (by omega)
    · rintro (_ | j) hj i hi hi'
      · dsimp only at hi hi' ⊢
        rw [ha.start] at hi'
        by_contra hcon
        exact hi'.not_ge (hmin i hi (by omega) (not_lt.1 hcon))
      · exact ha.norm_lt j (by omega) i hi hi'
  · push Not at hfar
    exact ⟨0, fun _ => m, rfl, by simp, hmn, by simp, by simp, hfar⟩

namespace IsPathPieces

variable {γ : ℕ → Site d} {t : ℝ} {m n k : ℕ} {a : ℕ → ℕ}

/-- A decomposition into pieces only exists for a positive displacement. -/
theorem pos (h : IsPathPieces γ t m n k a) : 0 < t := by
  simpa using h.norm_lt_of_le_end (a k) le_rfl h.le_end

/-- The pieces are consecutive: their starting indices increase. -/
theorem apply_le_apply (h : IsPathPieces γ t m n k a) {j j' : ℕ} (hjj' : j ≤ j')
    (hj' : j' ≤ k) : a j ≤ a j' := by
  induction j', hjj' using Nat.le_induction with
  | base => exact le_rfl
  | succ j' hjj' ih => exact (ih (by omega)).trans (h.lt_succ j' (by omega)).le

/-- The starting indices of the pieces strictly increase. -/
theorem apply_lt_apply (h : IsPathPieces γ t m n k a) {j j' : ℕ} (hjj' : j < j')
    (hj' : j' ≤ k) : a j < a j' :=
  (h.lt_succ j (by omega)).trans_le (h.apply_le_apply hjj' hj')

/-- The pieces lie in `[m, n]`. -/
theorem le_apply (h : IsPathPieces γ t m n k a) {j : ℕ} (hj : j ≤ k) : m ≤ a j :=
  h.start ▸ h.apply_le_apply (Nat.zero_le j) hj

/-- The pieces lie in `[m, n]`. -/
theorem apply_le (h : IsPathPieces γ t m n k a) {j : ℕ} (hj : j ≤ k) : a j ≤ n :=
  (h.apply_le_apply hj le_rfl).trans h.le_end

/-- Steps chosen in distinct pieces are ordered along the path. -/
theorem lt_of_mem_Ico (h : IsPathPieces γ t m n k a) {s : ℕ → ℕ}
    (hs : ∀ j < k, a j ≤ s j ∧ s j < a (j + 1)) {j j' : ℕ} (hjj' : j < j') (hj' : j' < k) :
    s j < s j' :=
  (hs j (by omega)).2.trans_le ((h.apply_le_apply hjj' hj'.le).trans (hs j' hj').1)

/-- A piece stays within Euclidean distance `t + 1` of its start. -/
theorem norm_sub_lt_add_one (h : IsPathPieces γ t m n k a)
    (hstep : ∀ i, m ≤ i → i < n → ‖toEuclidean (γ (i + 1)) - toEuclidean (γ i)‖ ≤ 1)
    {j : ℕ} (hj : j < k) {i : ℕ} (hi : a j ≤ i) (hi' : i ≤ a (j + 1)) :
    ‖toEuclidean (γ i) - toEuclidean (γ (a j))‖ < t + 1 := by
  rcases hi'.lt_or_eq with hi' | rfl
  · linarith [h.norm_lt j hj i hi hi']
  · have hlt := h.lt_succ j hj
    have hm := h.le_apply hj.le
    have hn := h.apply_le (j := j + 1) hj
    obtain ⟨i, hi⟩ : ∃ i, a (j + 1) = i + 1 := ⟨a (j + 1) - 1, by omega⟩
    rw [hi] at hlt hn ⊢
    have h₁ := h.norm_lt j hj i (by omega) (by omega)
    have h₂ := hstep i (by omega) (by omega)
    calc ‖toEuclidean (γ (i + 1)) - toEuclidean (γ (a j))‖
        ≤ ‖toEuclidean (γ (i + 1)) - toEuclidean (γ i)‖ +
          ‖toEuclidean (γ i) - toEuclidean (γ (a j))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < t + 1 := by linarith

/-- A piece stays within sup distance `⌈t⌉₊ < t + 1` of its start. -/
theorem mem_boxFinsetAt (h : IsPathPieces γ t m n k a)
    (hstep : ∀ i, m ≤ i → i < n → ‖toEuclidean (γ (i + 1)) - toEuclidean (γ i)‖ ≤ 1)
    {j : ℕ} (hj : j < k) {i : ℕ} (hi : a j ≤ i) (hi' : i ≤ a (j + 1)) :
    γ i ∈ boxFinsetAt (γ (a j)) ⌈t⌉₊ :=
  mem_boxFinsetAt_of_norm_sub_lt (h.norm_sub_lt_add_one hstep hj hi hi')

/-- **Size of a piece.** On a simple path, a piece has at most `(2t + 3)^d` sites. -/
theorem card_le (h : IsPathPieces γ t m n k a)
    (hstep : ∀ i, m ≤ i → i < n → ‖toEuclidean (γ (i + 1)) - toEuclidean (γ i)‖ ≤ 1)
    (hinj : ∀ i j, m ≤ i → i < j → j ≤ n → γ i ≠ γ j) {j : ℕ} (hj : j < k) :
    ((a (j + 1) - a j + 1 : ℕ) : ℝ) ≤ (2 * t + 3) ^ d := by
  have hm := h.le_apply hj.le
  have hn := h.apply_le (j := j + 1) hj
  have hcard : a (j + 1) - a j + 1 ≤ (2 * ⌈t⌉₊ + 1) ^ d := by
    calc a (j + 1) - a j + 1 = #(Icc (a j) (a (j + 1))) := by
          rw [Nat.card_Icc]
          have := h.lt_succ j hj
          omega
      _ ≤ #(boxFinsetAt (γ (a j)) ⌈t⌉₊) := by
          refine card_le_card_of_injOn γ (fun i hi => ?_) fun i hi i' hi' hii' => ?_
          · rw [coe_Icc, Set.mem_Icc] at hi
            exact h.mem_boxFinsetAt hstep hj hi.1 hi.2
          · rw [coe_Icc, Set.mem_Icc] at hi hi'
            rcases lt_trichotomy i i' with hlt | heq | hgt
            · exact absurd hii' (hinj i i' (by omega) hlt (by omega))
            · exact heq
            · exact absurd hii'.symm (hinj i' i (by omega) hgt (by omega))
      _ = (2 * ⌈t⌉₊ + 1) ^ d := card_boxFinsetAt_eq_pow _ _
  have hceil : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one h.pos.le
  calc ((a (j + 1) - a j + 1 : ℕ) : ℝ) ≤ (((2 * ⌈t⌉₊ + 1) ^ d : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = (2 * (⌈t⌉₊ : ℝ) + 1) ^ d := by push_cast; ring
    _ ≤ (2 * t + 3) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d

/-- **Number of pieces.** If the endpoints of the path are at distance at least `S`, there are
at least `⌊S / (t + 1)⌋₊` complete pieces. -/
theorem floor_div_le (h : IsPathPieces γ t m n k a)
    (hstep : ∀ i, m ≤ i → i < n → ‖toEuclidean (γ (i + 1)) - toEuclidean (γ i)‖ ≤ 1)
    {S : ℝ} (hS : S ≤ ‖toEuclidean (γ n) - toEuclidean (γ m)‖) : ⌊S / (t + 1)⌋₊ ≤ k := by
  have ht := h.pos
  -- The complete pieces advance by less than `t + 1` each.
  have h₁ : dist (toEuclidean (γ (a 0))) (toEuclidean (γ (a k))) ≤
      ∑ j ∈ range k, dist (toEuclidean (γ (a j))) (toEuclidean (γ (a (j + 1)))) :=
    dist_le_range_sum_dist (fun j => toEuclidean (γ (a j))) k
  have h₂ : ∑ j ∈ range k, dist (toEuclidean (γ (a j))) (toEuclidean (γ (a (j + 1)))) ≤
      ∑ _j ∈ range k, (t + 1) := by
    refine sum_le_sum fun j hj => ?_
    rw [dist_comm, dist_eq_norm]
    exact (h.norm_sub_lt_add_one hstep (mem_range.1 hj) (h.lt_succ j (mem_range.1 hj)).le
      le_rfl).le
  rw [sum_const, card_range, nsmul_eq_mul] at h₂
  -- The discarded piece advances by less than `t`.
  have h₃ := h.norm_lt_of_le_end n h.le_end le_rfl
  have h₄ : ‖toEuclidean (γ n) - toEuclidean (γ m)‖ ≤
      ‖toEuclidean (γ n) - toEuclidean (γ (a k))‖ +
        dist (toEuclidean (γ (a 0))) (toEuclidean (γ (a k))) := by
    rw [h.start, dist_comm, dist_eq_norm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h₅ : S / (t + 1) < ((k + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    push_cast
    nlinarith
  exact Nat.lt_succ_iff.1 ((Nat.floor_lt' (Nat.succ_ne_zero k)).2 h₅)

/-- **Displacement of `Φ` across a piece.** If `Φ` reproduces the displacements along the path
up to a relative error `ε ≤ 1/4` and an additive error `E ≤ t/8`, then `Φ` moves by at least
`t/2` across each piece. -/
theorem half_le_norm_sub (h : IsPathPieces γ t m n k a) {Φ : Site d → Space d} {ε E : ℝ}
    (hε : ε ≤ 1 / 4) (hE : E ≤ t / 8)
    (hΦ : ∀ i j, m ≤ i → i < j → j ≤ n →
      ‖Φ (γ j) - Φ (γ i) - (toEuclidean (γ j) - toEuclidean (γ i))‖ ≤
        ε * ‖toEuclidean (γ j) - toEuclidean (γ i)‖ + E)
    {j : ℕ} (hj : j < k) : t / 2 ≤ ‖Φ (γ (a (j + 1))) - Φ (γ (a j))‖ := by
  have h₁ := h.le_norm j hj
  have h₂ := hΦ (a j) (a (j + 1)) (h.le_apply hj.le) (h.lt_succ j hj)
    (h.apply_le (j := j + 1) hj)
  have h₃ := norm_sub_norm_le (toEuclidean (γ (a (j + 1))) - toEuclidean (γ (a j)))
    (Φ (γ (a (j + 1))) - Φ (γ (a j)))
  rw [norm_sub_rev (toEuclidean _ - _) (Φ _ - Φ _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_right hε
    (norm_nonneg (toEuclidean (γ (a (j + 1))) - toEuclidean (γ (a j))))
  linarith [h.pos]

/-- **A step moved by `Φ`.** Under the hypotheses of `half_le_norm_sub`, on a simple path, every
piece contains a step `(γ i, γ (i + 1))` moved by at least `t / (2 (2t + 3)^d)` by `Φ`. -/
theorem exists_step (h : IsPathPieces γ t m n k a)
    (hstep : ∀ i, m ≤ i → i < n → ‖toEuclidean (γ (i + 1)) - toEuclidean (γ i)‖ ≤ 1)
    (hinj : ∀ i j, m ≤ i → i < j → j ≤ n → γ i ≠ γ j) {Φ : Site d → Space d} {ε E : ℝ}
    (hε : ε ≤ 1 / 4) (hE : E ≤ t / 8)
    (hΦ : ∀ i j, m ≤ i → i < j → j ≤ n →
      ‖Φ (γ j) - Φ (γ i) - (toEuclidean (γ j) - toEuclidean (γ i))‖ ≤
        ε * ‖toEuclidean (γ j) - toEuclidean (γ i)‖ + E)
    {j : ℕ} (hj : j < k) :
    ∃ i, a j ≤ i ∧ i < a (j + 1) ∧
      t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ (γ i) - Φ (γ (i + 1))‖ := by
  have ht := h.pos
  have hlt := h.lt_succ j hj
  have hcard := h.card_le hstep hinj hj
  have hpos : 0 < (2 * t + 3) ^ d := by positivity
  have hsteps : ((a (j + 1) - a j : ℕ) : ℝ) ≤ (2 * t + 3) ^ d := by
    refine le_trans ?_ hcard
    exact_mod_cast Nat.le_succ _
  have hsum : ∑ _i ∈ Ico (a j) (a (j + 1)), t / (2 * (2 * t + 3) ^ d) ≤
      ∑ i ∈ Ico (a j) (a (j + 1)), dist (Φ (γ i)) (Φ (γ (i + 1))) := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    calc ((a (j + 1) - a j : ℕ) : ℝ) * (t / (2 * (2 * t + 3) ^ d))
        ≤ (2 * t + 3) ^ d * (t / (2 * (2 * t + 3) ^ d)) :=
          mul_le_mul_of_nonneg_right hsteps (by positivity)
      _ = t / 2 := by field_simp
      _ ≤ dist (Φ (γ (a j))) (Φ (γ (a (j + 1)))) := by
          rw [dist_comm, dist_eq_norm]
          exact h.half_le_norm_sub hε hE hΦ hj
      _ ≤ _ := dist_le_Ico_sum_dist (fun i => Φ (γ i)) hlt.le
  obtain ⟨i, hi, hbound⟩ := exists_le_of_sum_le (nonempty_Ico.2 hlt) hsum
  rw [mem_Ico] at hi
  exact ⟨i, hi.1, hi.2, by rwa [dist_eq_norm] at hbound⟩

end IsPathPieces

/-! ### Selection of steps -/

/-- **Selection of steps along a path.** Let `γ` be a simple path on the indices `[m, n]` whose
steps have Euclidean length at most one, and whose endpoints are at Euclidean distance at least
`S`. Let `Φ` reproduce the displacements along the path up to a relative error `ε ≤ 1/4` and an
additive error `E ≤ t/8`, where `t > 0`. Then the greedy decomposition into pieces at
displacement `t` has `k ≥ ⌊S / (t + 1)⌋₊` complete pieces, and each piece `j < k`, which runs
over the indices `[a j, a (j + 1)]`,
* has at most `(2t + 3)^d` sites, all within sup distance `⌈t⌉₊ < t + 1` of its start,
* is moved by at least `t / 2` by `Φ`, and
* contains a step `(γ (s j), γ (s j + 1))` moved by at least `t / (2 (2t + 3)^d)` by `Φ`.

The selected steps lie in distinct pieces, so `s` is strictly increasing
(`IsPathPieces.lt_of_mem_Ico`). -/
theorem exists_pathPieces_steps {γ : ℕ → Site d} {m n : ℕ} (hmn : m ≤ n)
    (hstep : ∀ i, m ≤ i → i < n → ‖toEuclidean (γ (i + 1)) - toEuclidean (γ i)‖ ≤ 1)
    (hinj : ∀ i j, m ≤ i → i < j → j ≤ n → γ i ≠ γ j) {Φ : Site d → Space d} {ε E t S : ℝ}
    (ht : 0 < t) (hε : ε ≤ 1 / 4) (hE : E ≤ t / 8)
    (hΦ : ∀ i j, m ≤ i → i < j → j ≤ n →
      ‖Φ (γ j) - Φ (γ i) - (toEuclidean (γ j) - toEuclidean (γ i))‖ ≤
        ε * ‖toEuclidean (γ j) - toEuclidean (γ i)‖ + E)
    (hS : S ≤ ‖toEuclidean (γ n) - toEuclidean (γ m)‖) :
    ∃ (k : ℕ) (a s : ℕ → ℕ), IsPathPieces γ t m n k a ∧ ⌊S / (t + 1)⌋₊ ≤ k ∧
      ∀ j < k, (a j ≤ s j ∧ s j < a (j + 1)) ∧
        ((a (j + 1) - a j + 1 : ℕ) : ℝ) ≤ (2 * t + 3) ^ d ∧
        (∀ i, a j ≤ i → i ≤ a (j + 1) → γ i ∈ boxFinsetAt (γ (a j)) ⌈t⌉₊) ∧
        t / 2 ≤ ‖Φ (γ (a (j + 1))) - Φ (γ (a j))‖ ∧
        t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ (γ (s j)) - Φ (γ (s j + 1))‖ := by
  obtain ⟨k, a, h⟩ := exists_isPathPieces γ ht hmn
  have hs : ∀ j, ∃ i, j < k → a j ≤ i ∧ i < a (j + 1) ∧
      t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ (γ i) - Φ (γ (i + 1))‖ := fun j => by
    by_cases hj : j < k
    · obtain ⟨i, hi⟩ := h.exists_step hstep hinj hε hE hΦ hj
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose s hs using hs
  exact ⟨k, a, s, h, h.floor_div_le hstep hS, fun j hj =>
    ⟨⟨(hs j hj).1, (hs j hj).2.1⟩, h.card_le hstep hinj hj,
      fun _ hi hi' => h.mem_boxFinsetAt hstep hj hi hi', h.half_le_norm_sub hε hE hΦ hj,
      (hs j hj).2.2⟩⟩

/-! ### Paths given as lists -/

section List

variable {α : Type*}

/-- The steps of a list with pairwise distinct entries are pairwise distinct. -/
theorem nodup_zip_tail {l : List α} (h : l.Nodup) : (l.zip l.tail).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at h
    cases l with
    | nil => simp
    | cons y l =>
      rw [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
      exact ⟨fun hmem => h.1 (List.of_mem_zip hmem).1, ih h.2⟩

private theorem zip_tail_suffix_cons (x : α) (l : List α) :
    l.zip l.tail <:+ (x :: l).zip (x :: l).tail := by
  cases l with
  | nil => simp
  | cons y l => exact List.suffix_cons _ _

private theorem zip_tail_suffix_append (l₁ l₂ : List α) :
    l₂.zip l₂.tail <:+ (l₁ ++ l₂).zip (l₁ ++ l₂).tail := by
  induction l₁ with
  | nil => exact List.suffix_refl _
  | cons x l₁ ih => exact ih.trans (zip_tail_suffix_cons x _)

private theorem zip_tail_prefix_append (l₁ l₂ : List α) :
    l₁.zip l₁.tail <+: (l₁ ++ l₂).zip (l₁ ++ l₂).tail := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    cases l₁ with
    | nil => simp
    | cons y l₁ =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
      exact List.prefix_cons_inj _ |>.2 ih

/-- The steps of a sub-path are steps of the path, in the same order. -/
theorem zip_tail_infix {l₁ l₂ : List α} (h : l₁ <:+: l₂) :
    l₁.zip l₁.tail <:+: l₂.zip l₂.tail := by
  obtain ⟨s, r, rfl⟩ := h
  exact (zip_tail_prefix_append l₁ r).isInfix.trans
    (List.append_assoc s l₁ r ▸ zip_tail_suffix_append s (l₁ ++ r)).isInfix

private theorem zip_tail_eq_map_range (l : List α) (x₀ : α) :
    l.zip l.tail = (List.range (l.length - 1)).map fun i => (l.getD i x₀, l.getD (i + 1) x₀) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_zip, List.length_tail, List.length_map, List.length_range] at h₁ h₂
  simp only [List.getElem_zip, List.getElem_tail, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- The entries of a list with pairwise distinct entries, read as a path indexed by `ℕ`, are
pairwise distinct. -/
theorem getD_ne_getD_of_nodup {l : List α} (h : l.Nodup) (x₀ : α) {i j : ℕ} (hij : i < j)
    (hj : j < l.length) : l.getD i x₀ ≠ l.getD j x₀ := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj, Ne,
    h.getElem_inj_iff]
  omega

end List

/-- A list whose consecutive sites are at Euclidean distance at most one, read as a path indexed
by `ℕ`, has steps of length at most one. -/
theorem norm_getD_succ_sub_le_one {p : List (Site d)}
    (hc : p.IsChain fun x y => ‖toEuclidean y - toEuclidean x‖ ≤ 1) {i : ℕ}
    (hi : i + 1 < p.length) :
    ‖toEuclidean (p.getD (i + 1) 0) - toEuclidean (p.getD i 0)‖ ≤ 1 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]
  exact List.isChain_iff_getElem.1 hc i hi

/-- **Selection of steps along a simple path given as a list.** Let `p` be a list of pairwise
distinct sites whose consecutive sites are at Euclidean distance at most one (for instance a
path of open bonds, `isChain_norm_sub_le_one_of_openAdj`), containing two sites `x, y` at
Euclidean distance at least `S`. Let `Φ` reproduce the displacements between sites of `p` up to
a relative error `ε ≤ 1/4` and an additive error `E ≤ t/8`, where `t > 0`. Then there are at
least `⌊S / (t + 1)⌋₊` steps of `p`, pairwise distinct and in the order of `p`, each moved by
at least `t / (2 (2t + 3)^d)` by `Φ`.

To restrict to a sub-path `q <:+: p`, apply this to `q`: the steps of `q` are steps of `p` in
the same order, by `zip_tail_infix`. -/
theorem exists_sublist_zip_tail_steps {p : List (Site d)} (hp : p.Nodup)
    (hc : p.IsChain fun x y => ‖toEuclidean y - toEuclidean x‖ ≤ 1) {Φ : Site d → Space d}
    {ε E t S : ℝ} (ht : 0 < t) (hε : ε ≤ 1 / 4) (hE : E ≤ t / 8)
    (hΦ : ∀ x ∈ p, ∀ y ∈ p,
      ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ ε * ‖toEuclidean y - toEuclidean x‖ + E)
    {x y : Site d} (hx : x ∈ p) (hy : y ∈ p) (hS : S ≤ ‖toEuclidean y - toEuclidean x‖) :
    ∃ L : List (Site d × Site d), ⌊S / (t + 1)⌋₊ ≤ L.length ∧ L <+ p.zip p.tail ∧ L.Nodup ∧
      ∀ e ∈ L, t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ e.1 - Φ e.2‖ := by
  set γ : ℕ → Site d := fun i => p.getD i 0
  have hget : ∀ i (hi : i < p.length), γ i = p[i] := fun i hi => List.getD_eq_getElem _ _ hi
  -- The two sites are `γ m` and `γ n` with `m ≤ n`.
  obtain ⟨m, n, hmn, hn, hS'⟩ : ∃ m n, m ≤ n ∧ n < p.length ∧
      S ≤ ‖toEuclidean (γ n) - toEuclidean (γ m)‖ := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    rcases le_total i j with hij | hji
    · exact ⟨i, j, hij, hj, by rwa [hget i hi, hget j hj]⟩
    · exact ⟨j, i, hji, hi, by rwa [hget i hi, hget j hj, norm_sub_rev]⟩
  have hstep : ∀ i, m ≤ i → i < n → ‖toEuclidean (γ (i + 1)) - toEuclidean (γ i)‖ ≤ 1 :=
    fun i _ hi => norm_getD_succ_sub_le_one hc (by omega)
  have hinj : ∀ i j, m ≤ i → i < j → j ≤ n → γ i ≠ γ j :=
    fun i j _ hij hj => getD_ne_getD_of_nodup hp 0 hij (by omega)
  have hΦ' : ∀ i j, m ≤ i → i < j → j ≤ n →
      ‖Φ (γ j) - Φ (γ i) - (toEuclidean (γ j) - toEuclidean (γ i))‖ ≤
        ε * ‖toEuclidean (γ j) - toEuclidean (γ i)‖ + E := fun i j _ hij hj => by
    rw [hget i (by omega), hget j (by omega)]
    exact hΦ _ (List.getElem_mem _) _ (List.getElem_mem _)
  obtain ⟨k, a, s, h, hk, hsel⟩ :=
    exists_pathPieces_steps hmn hstep hinj ht hε hE hΦ' hS'
  have hs : ∀ j < k, a j ≤ s j ∧ s j < a (j + 1) := fun j hj => (hsel j hj).1
  -- The selected indices form a sublist of the indices of the steps of `p`.
  have hsub : (List.range k).map s <+ List.range (p.length - 1) := by
    have hpw : ((List.range k).map s).Pairwise (· < ·) :=
      List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun hj hj' hjj' =>
        h.lt_of_mem_Ico hs hjj' (List.mem_range.1 hj'))
    refine List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) ?_ (hpw.imp le_of_lt)
      (List.pairwise_lt_range.imp le_of_lt)
    refine List.Nodup.subperm (hpw.imp ne_of_lt) fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hj := List.mem_range.1 hj
    have := h.apply_le (j := j + 1) hj
    exact List.mem_range.2 (by have := (hs j hj).2; omega)
  have hL : (List.range k).map (fun j => (γ (s j), γ (s j + 1))) <+ p.zip p.tail := by
    rw [zip_tail_eq_map_range p 0]
    have := hsub.map fun i => (γ i, γ (i + 1))
    rwa [List.map_map] at this
  refine ⟨_, by simpa using hk, hL, hL.nodup (nodup_zip_tail hp), fun e he => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  exact (hsel j (List.mem_range.1 hj)).2.2.2.2

end SandpileBall
