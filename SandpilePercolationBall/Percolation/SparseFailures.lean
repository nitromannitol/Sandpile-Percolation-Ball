import SandpilePercolationBall.Percolation.SparseFailuresCount
import SandpilePercolationBall.Percolation.SparseFailuresIndep
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sparse failures of local tile tests

Tile `ℤ^d` by cubes of side `l` and index the tiles by `ℤ^d`, the tile of index `τ` having
centre `l • τ`. Suppose that each tile is subjected to a sequence of local tests, one at each
scale `s = 2^j l`, `j ≥ 0`, and that the failure `fail l j τ` of the test at scale `s` has
probability at most `C exp (-s^c / C)` and is determined by the bonds within sup-distance
`C s^C` of the centre (`IsSparseFailureFamily`). A tile is non-regular if some test fails.

The main result (`tendsto_measure_sparseFailures`) states that non-regular tiles are sparse
along large connected sets of tiles: for every fraction `ε > 0` there is `l₀` such that for
`l ≥ l₀` and every `C_*`, with probability tending to one as `n → ∞`, every connected set of
`N ≥ n` tile indices (for a fixed bounded-range adjacency) within distance `C_* N` of the origin
contains at most `ε N` non-regular tiles.

## Proof

If more than `ε N` tiles of a connected set `A` of `N` tile indices are non-regular, then for
some level `j` more than `ε_j N` of them fail the test at level `j`, where `ε_j = ε / 2^(j+1)`
(`exists_lt_card_filter_of_lt_card_filter_exists`). A greedy selection extracts from these
failures `h = ⌈ε_j N / (2D + 1)^d⌉` tiles at mutual distance more than `D`, the separation in
tile units beyond which the tests at level `j` depend on disjoint sets of bonds
(`subset_iUnion_failureSets`). The `h` failures are then independent, so they all occur with
probability at most `(C exp (-s^c / C))^h` (`measure_biInter_fail_le`). Listing the selected
tiles in the order of a depth-first walk through `A` gives a path of total length `O(N)`, so
the number of possible selections is at most `(2 C_* N + 1)^d (2e (1 + 2kN/h))^(dh)`
(`card_subsets_isConnectedFor_le_exp`). Since `N / h` is polynomial in `s`, for `s ≥ l` large
the entropy per selected failure is beaten by its probability. One selected failure pays for
the level `j` and for the polynomial factors, and the others give the decay `N^-(d+2)`
(`sparse_level_bound`). The resulting bound `K / (N^2 2^j)` is summable over `j` and `N`.

## Main definitions

* `IsSparseFailureFamily p fail C c`: the hypotheses on the failure events.
* `sepRadius C l j`: the separation of tiles beyond which the tests at level `j` are
  independent.
* `numSelected d ε D j N`, `failureSets k C_* N D h`: the number of selected failures and the
  finite set of admissible selections.

## Main statements

* `tendsto_measure_sparseFailures`: the probability that some large connected set of tiles near
  the origin contains more than a fraction `ε` of non-regular tiles tends to `0`.
* `tendsto_measure_sparseFailures_good`: the complementary event has probability tending to `1`.
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Scalar estimates -/

section Scalar

/-- Polynomials are eventually dominated by stretched exponentials: for `c, γ > 0`, eventually
`a s^n ≤ exp (s^c / γ)`. -/
theorem eventually_mul_pow_le_exp_rpow (a : ℝ) (n : ℕ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ s : ℝ in atTop, a * s ^ n ≤ Real.exp (s ^ c / γ) := by
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / c) (1 / γ)
    (by positivity)).comp (tendsto_rpow_atTop hc)
  have hpos : 0 < |a| + 1 := by positivity
  have h₂ : ∀ᶠ s : ℝ in atTop,
      (s ^ c) ^ ((n : ℝ) / c) * Real.exp (-(1 / γ) * s ^ c) ≤ 1 / (|a| + 1) :=
    h₁.eventually (ge_mem_nhds (by positivity))
  filter_upwards [h₂, eventually_gt_atTop 0] with s hs hs₀
  rw [← Real.rpow_mul hs₀.le, mul_div_cancel₀ _ hc.ne', Real.rpow_natCast] at hs
  have hexp : Real.exp (-(1 / γ) * s ^ c) * Real.exp (s ^ c / γ) = 1 := by
    rw [← Real.exp_add, show -(1 / γ) * s ^ c + s ^ c / γ = 0 by ring, Real.exp_zero]
  have hsn : 0 ≤ s ^ n := by positivity
  calc a * s ^ n ≤ (|a| + 1) * s ^ n := by gcongr; linarith [le_abs_self a]
    _ = (|a| + 1) * (s ^ n * Real.exp (-(1 / γ) * s ^ c)) * Real.exp (s ^ c / γ) := by
        rw [mul_assoc, mul_assoc, hexp, mul_one]
    _ ≤ (|a| + 1) * (1 / (|a| + 1)) * Real.exp (s ^ c / γ) := by gcongr
    _ = Real.exp (s ^ c / γ) := by field_simp

/-- `exp (-v) ≤ n! / v^n` for `v > 0`. -/
theorem exp_neg_le_factorial_div_pow {v : ℝ} (hv : 0 < v) (n : ℕ) :
    Real.exp (-v) ≤ n.factorial / v ^ n := by
  have h := Real.pow_div_factorial_le_exp v hv.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos v) (by positivity)]
  rw [div_le_iff₀ hf] at h
  linarith

/-- The entropy of one selected failure times its probability: if `y ≤ A s^m` and
`C (2e (1 + κ A))^d s^(m d) ≤ exp (s^c / (2C))`, then
`(2e (1 + κ y))^d · C exp (-s^c / C) ≤ exp (-s^c / (2C))`. -/
theorem entropy_mul_le_exp {C c A s κ y : ℝ} {m : ℕ} (hC : 1 ≤ C) (hκ : 0 ≤ κ)
    (hs : 1 ≤ s) (hy₀ : 0 ≤ y) (hy : y ≤ A * s ^ m)
    (hQ : C * (2 * Real.exp 1 * (1 + κ * A)) ^ d * s ^ (m * d) ≤ Real.exp (s ^ c / (2 * C))) :
    (2 * Real.exp 1 * (1 + κ * y)) ^ d * (C * Real.exp (-s ^ c / C)) ≤
      Real.exp (-(s ^ c / (2 * C))) := by
  have hsm : 1 ≤ s ^ m := one_le_pow₀ hs
  have h₁ : 1 + κ * y ≤ (1 + κ * A) * s ^ m := by
    have h₃ : κ * y ≤ κ * (A * s ^ m) := by gcongr
    have h₄ : (1 + κ * A) * s ^ m = s ^ m + κ * (A * s ^ m) := by ring
    linarith
  have h₂ : (2 * Real.exp 1 * (1 + κ * y)) ^ d ≤
      (2 * Real.exp 1 * (1 + κ * A)) ^ d * s ^ (m * d) := by
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [mul_assoc (2 * Real.exp 1) (1 + κ * A)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hexp : Real.exp (s ^ c / (2 * C)) * Real.exp (-s ^ c / C) =
      Real.exp (-(s ^ c / (2 * C))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (2 * Real.exp 1 * (1 + κ * y)) ^ d * (C * Real.exp (-s ^ c / C))
      ≤ (2 * Real.exp 1 * (1 + κ * A)) ^ d * s ^ (m * d) * (C * Real.exp (-s ^ c / C)) := by
        gcongr
    _ = C * (2 * Real.exp 1 * (1 + κ * A)) ^ d * s ^ (m * d) * Real.exp (-s ^ c / C) := by
        ring
    _ ≤ Real.exp (s ^ c / (2 * C)) * Real.exp (-s ^ c / C) := by gcongr
    _ = Real.exp (-(s ^ c / (2 * C))) := hexp

/-- **The bound at one level and one size.** Let `s ≥ max 1 (2^j)` be a scale at which the
stretched exponential `exp (s^c / (2C))` dominates the entropy factor (`hQ₁`) and
`exp (s^c / (4C))` dominates `s^(m (d + 2) + 1)` (`hQ₂`). If `h ≥ 1` selected failures with
`N ≤ h A s^m` are each counted with entropy `(2e (1 + κ N / h))^d` and probability
`C exp (-s^c / C)`, and the starting point ranges over a box of radius `C_* N`, then the total
is at most `(2 C_* + 1)^d (d + 2)! (4 C A)^(d + 2) / (N^2 2^j)`. -/
theorem sparse_level_bound {C c A s κ : ℝ} {m j N h Cstar : ℕ} (hC : 1 ≤ C) (hc : 0 < c)
    (hA : 0 < A) (hκ : 0 ≤ κ) (hs : 1 ≤ s) (hjs : (2 : ℝ) ^ j ≤ s) (hN : 1 ≤ N) (hh : 1 ≤ h)
    (hNh : (N : ℝ) ≤ h * (A * s ^ m))
    (hQ₁ : C * (2 * Real.exp 1 * (1 + κ * A)) ^ d * s ^ (m * d) ≤ Real.exp (s ^ c / (2 * C)))
    (hQ₂ : 1 * s ^ (m * (d + 2) + 1) ≤ Real.exp (s ^ c / (4 * C))) :
    (2 * ((Cstar * N : ℕ) : ℝ) + 1) ^ d * (2 * Real.exp 1 * (1 + κ * N / h)) ^ (d * h) *
        (C * Real.exp (-s ^ c / C)) ^ h ≤
      (2 * Cstar + 1) ^ d * (d + 2).factorial * (4 * C * A) ^ (d + 2) /
        ((N : ℝ) ^ 2 * 2 ^ j) := by
  have hC₀ : 0 < C := by linarith
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs₀ : 0 < s := by linarith
  have hsc : 1 ≤ s ^ c := Real.one_le_rpow hs hc.le
  set u := s ^ c / (2 * C) with hu
  have hu₀ : 0 < u := by positivity
  -- The selected failures: entropy times probability.
  have ha : (2 * Real.exp 1 * (1 + κ * N / h)) ^ (d * h) * (C * Real.exp (-s ^ c / C)) ^ h ≤
      Real.exp (-(h * u)) := by
    have hy : (N : ℝ) / h ≤ A * s ^ m := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hbase := entropy_mul_le_exp (d := d) hC hκ hs (by positivity) hy hQ₁
    calc (2 * Real.exp 1 * (1 + κ * N / h)) ^ (d * h) * (C * Real.exp (-s ^ c / C)) ^ h
        = ((2 * Real.exp 1 * (1 + κ * (N / h))) ^ d * (C * Real.exp (-s ^ c / C))) ^ h := by
          rw [mul_div_assoc, mul_pow _ (C * Real.exp _), ← pow_mul]
      _ ≤ Real.exp (-u) ^ h := pow_le_pow_left₀ (by positivity) hbase h
      _ = Real.exp (-(h * u)) := by rw [← Real.exp_nat_mul]; ring_nf
  -- Splitting off one failure.
  have hb : Real.exp (-(h * u)) ≤ Real.exp (-(u / 2)) * Real.exp (-(h * u / 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : u ≤ h * u := le_mul_of_one_le_left hu₀.le hh'
    linarith
  -- The remaining failures give polynomial decay in `N`.
  have hv : (N : ℝ) / (4 * C * A * s ^ m) ≤ h * u / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : h * u / 2 * (4 * C * A * s ^ m) = h * (A * s ^ m) * s ^ c := by
      rw [hu]
      field_simp
      norm_num
    have h₂ : h * (A * s ^ m) ≤ h * (A * s ^ m) * s ^ c :=
      le_mul_of_one_le_right (by positivity) hsc
    linarith
  have hc' : Real.exp (-(h * u / 2)) ≤
      (d + 2).factorial * (4 * C * A * s ^ m) ^ (d + 2) / (N : ℝ) ^ (d + 2) := by
    refine (exp_neg_le_factorial_div_pow (by positivity) (d + 2)).trans ?_
    calc ((d + 2).factorial : ℝ) / (h * u / 2) ^ (d + 2)
        ≤ (d + 2).factorial / ((N : ℝ) / (4 * C * A * s ^ m)) ^ (d + 2) := by
          gcongr
      _ = (d + 2).factorial * (4 * C * A * s ^ m) ^ (d + 2) / (N : ℝ) ^ (d + 2) := by
          rw [div_pow, div_div_eq_mul_div]
  -- The first failure pays for the scale `2^j` and the polynomial factor in `s`.
  have hd : Real.exp (-(u / 2)) * s ^ (m * (d + 2)) ≤ 1 / 2 ^ j := by
    have h₁ : Real.exp (-(u / 2)) * Real.exp (s ^ c / (4 * C)) = 1 := by
      rw [← Real.exp_add, hu, show -(s ^ c / (2 * C) / 2) + s ^ c / (4 * C) = 0 by ring,
        Real.exp_zero]
    have h₂ : Real.exp (-(u / 2)) * s ^ (m * (d + 2)) * s ≤ 1 := by
      calc Real.exp (-(u / 2)) * s ^ (m * (d + 2)) * s
          = Real.exp (-(u / 2)) * (1 * s ^ (m * (d + 2) + 1)) := by ring
        _ ≤ Real.exp (-(u / 2)) * Real.exp (s ^ c / (4 * C)) := by gcongr
        _ = 1 := h₁
    calc Real.exp (-(u / 2)) * s ^ (m * (d + 2)) ≤ 1 / s := by
          rw [le_div_iff₀ hs₀]
          exact h₂
      _ ≤ 1 / 2 ^ j := by gcongr
  -- The starting point.
  have he : (2 * ((Cstar * N : ℕ) : ℝ) + 1) ^ d ≤ (2 * Cstar + 1) ^ d * (N : ℝ) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have : ((2 * Cstar + 1) * N : ℝ) = 2 * (Cstar * N) + N := by ring
    push_cast
    linarith
  have hN₀ : (0 : ℝ) < N := by linarith
  calc (2 * ((Cstar * N : ℕ) : ℝ) + 1) ^ d * (2 * Real.exp 1 * (1 + κ * N / h)) ^ (d * h) *
        (C * Real.exp (-s ^ c / C)) ^ h
      = (2 * ((Cstar * N : ℕ) : ℝ) + 1) ^ d * ((2 * Real.exp 1 * (1 + κ * N / h)) ^ (d * h) *
        (C * Real.exp (-s ^ c / C)) ^ h) := by ring
    _ ≤ ((2 * Cstar + 1) ^ d * (N : ℝ) ^ d) * (Real.exp (-(u / 2)) *
        ((d + 2).factorial * (4 * C * A * s ^ m) ^ (d + 2) / (N : ℝ) ^ (d + 2))) := by
        exact mul_le_mul he (ha.trans (hb.trans (mul_le_mul_of_nonneg_left hc'
          (Real.exp_pos _).le))) (by positivity) (by positivity)
    _ = (2 * Cstar + 1) ^ d * (d + 2).factorial * (4 * C * A) ^ (d + 2) *
        (Real.exp (-(u / 2)) * s ^ (m * (d + 2))) / (N : ℝ) ^ 2 := by
        rw [mul_pow (4 * C * A), ← pow_mul, pow_add (N : ℝ) d 2]
        field_simp
    _ ≤ (2 * Cstar + 1) ^ d * (d + 2).factorial * (4 * C * A) ^ (d + 2) * (1 / 2 ^ j) /
        (N : ℝ) ^ 2 := by gcongr
    _ = _ := by field_simp

end Scalar

/-! ### Selecting failures -/

section Selection

/-- **Pigeonhole over levels.** If more than a fraction `ε` of the points of `A` satisfy some
`P j`, then for some `j` more than a fraction `ε / 2^(j + 1)` of them satisfy `P j`. -/
theorem exists_lt_card_filter_of_lt_card_filter_exists {α : Type*} {A : Finset α}
    {P : ℕ → α → Prop} [∀ j, DecidablePred (P j)] [DecidablePred fun x => ∃ j, P j x]
    {ε : ℝ} (hε : 0 ≤ ε) (h : ε * #A < #{x ∈ A | ∃ j, P j x}) :
    ∃ j, ε / 2 ^ (j + 1) * #A < #{x ∈ A | P j x} := by
  classical
  by_contra hcon
  push Not at hcon
  set A' := {x ∈ A | ∃ j, P j x} with hA'
  let f : α → ℕ := fun x => if hx : ∃ j, P j x then Nat.find hx else 0
  have hsub : A' ⊆ (range (A'.sup f + 1)).biUnion fun j => {x ∈ A | P j x} := by
    intro x hx
    obtain ⟨hxA, hxj⟩ := mem_filter.1 hx
    refine mem_biUnion.2 ⟨f x, mem_range.2 (Nat.lt_succ_of_le (le_sup hx)),
      mem_filter.2 ⟨hxA, ?_⟩⟩
    simp only [f, hxj, ↓reduceDIte]
    exact Nat.find_spec hxj
  have h₁ : (#A' : ℝ) ≤ ∑ j ∈ range (A'.sup f + 1), (#{x ∈ A | P j x} : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h₂ : ∑ j ∈ range (A'.sup f + 1), (#{x ∈ A | P j x} : ℝ) ≤
      ∑ j ∈ range (A'.sup f + 1), ε * #A / 2 * (1 / 2 : ℝ) ^ j := by
    refine sum_le_sum fun j _ => (hcon j).trans_eq ?_
    rw [pow_succ, one_div_pow]
    field_simp
  have h₃ : ∑ j ∈ range (A'.sup f + 1), ε * #A / 2 * (1 / 2 : ℝ) ^ j ≤ ε * #A := by
    rw [← mul_sum]
    have hpos : 0 ≤ ε * #A / 2 := by positivity
    calc ε * #A / 2 * ∑ j ∈ range (A'.sup f + 1), (1 / 2 : ℝ) ^ j ≤ ε * #A / 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hpos
      _ = ε * #A := by ring
  linarith

/-- The number `⌈ε 2^-(j+1) N / (2D + 1)^d⌉₊` of failures selected at level `j` among `N` tiles,
when failures at distance at most `D` (in tile units) may be dependent. -/
noncomputable def numSelected (d : ℕ) (ε : ℝ) (D j N : ℕ) : ℕ :=
  ⌈ε / 2 ^ (j + 1) * N / (2 * D + 1 : ℝ) ^ d⌉₊

open scoped Classical in
/-- The admissible sets of `h` selected tiles: `h`-element sets of pairwise `D`-separated tile
indices contained in a `supAdj k`-connected set of `N` tile indices that meets the box of
radius `C_* N` about the origin. -/
noncomputable def failureSets (k Cstar N D h : ℕ) : Finset (Finset (Site d)) :=
  (boxFinset (Cstar * N + N * k)).powerset.filter fun T => #T = h ∧
    (T : Set (Site d)).Pairwise (SupSeparated D) ∧ ∃ A : Finset (Site d),
      IsConnectedFor (supAdj k) A ∧ #A = N ∧ T ⊆ A ∧ ∃ z ∈ A, z ∈ boxFinset (Cstar * N)

theorem mem_failureSets {k Cstar N D h : ℕ} {T : Finset (Site d)} :
    T ∈ failureSets k Cstar N D h ↔ #T = h ∧ (T : Set (Site d)).Pairwise (SupSeparated D) ∧
      ∃ A : Finset (Site d), IsConnectedFor (supAdj k) A ∧ #A = N ∧ T ⊆ A ∧
        ∃ z ∈ A, z ∈ boxFinset (Cstar * N) := by
  simp only [failureSets, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨-, -, A, hA, rfl, hTA, z, hzA, hz⟩ x hx
  refine mem_boxFinset.2 fun i => ?_
  have h₁ := hA.abs_sub_le hzA (hTA hx) i
  have h₂ := mem_boxFinset.1 hz i
  have h₃ := abs_add_le (x i - z i) (z i)
  rw [sub_add_cancel] at h₃
  have h₄ : (((#A - 1) * k : ℕ) : ℤ) ≤ (#A : ℤ) * k := by
    exact_mod_cast Nat.mul_le_mul_right k (Nat.sub_le _ _)
  push_cast at h₂ ⊢
  linarith

open scoped Classical in
/-- **Selection of failures.** If a `supAdj k`-connected set `A` of at least `n` tile indices,
meeting the box of radius `C_* #A`, contains more than `ε #A` tiles failing a test at some
level, then for some level `j` it contains an admissible set of `numSelected d ε (D j) j #A`
pairwise `D j`-separated tiles all failing the test at level `j`. -/
theorem subset_iUnion_failureSets (fail : ℕ → ℕ → Site d → Set (Config d)) {ε : ℝ}
    (hε : 0 ≤ ε) (k l Cstar n : ℕ) (D : ℕ → ℕ) :
    {ω | ∃ A : Finset (Site d), IsConnectedFor (supAdj k) A ∧ n ≤ #A ∧
        (∃ τ ∈ A, τ ∈ boxFinset (Cstar * #A)) ∧ ε * #A < #{τ ∈ A | ∃ j, ω ∈ fail l j τ}} ⊆
      ⋃ N : ℕ, ⋃ j : ℕ, ⋃ T ∈ failureSets k Cstar (N + n) (D j)
        (numSelected d ε (D j) j (N + n)), ⋂ τ ∈ T, fail l j τ := by
  rintro ω ⟨A, hA, hnA, ⟨z, hzA, hz⟩, hlt⟩
  obtain ⟨j, hj⟩ := exists_lt_card_filter_of_lt_card_filter_exists hε hlt
  obtain ⟨S, hSF, hSsep, hFS⟩ :=
    exists_subset_pairwise_supSeparated (D j) {τ ∈ A | ω ∈ fail l j τ}
  have hx : ε / 2 ^ (j + 1) * #A / (2 * D j + 1 : ℝ) ^ d < #S := by
    rw [div_lt_iff₀ (by positivity)]
    calc ε / 2 ^ (j + 1) * #A < #{τ ∈ A | ω ∈ fail l j τ} := hj
      _ ≤ #S * (2 * D j + 1 : ℝ) ^ d := by exact_mod_cast hFS
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (Nat.ceil_le.2 hx.le)
  simp only [Set.mem_iUnion, Set.mem_iInter]
  refine ⟨#A - n, j, T, ?_, fun τ hτ => (mem_filter.1 (hSF (hTS hτ))).2⟩
  rw [Nat.sub_add_cancel hnA, mem_failureSets]
  exact ⟨hT, hSsep.mono (coe_subset.2 hTS), A, hA, rfl, (hTS.trans hSF).trans (filter_subset _ _),
    z, hzA, hz⟩

end Selection

/-! ### Families of local failure events -/

section Failures

/-- Hypotheses on a family of failure events of local tests on tiles. For a tile side `l`, a
level `j` and a tile index `τ`, the event `fail l j τ` stands for the failure of the test at
scale `s = 2^j l` on the tile with centre `l • τ`. The constants `C ≥ 1` and `c > 0` are
uniform: for `l > 0` the event is measurable, has probability at most `C exp (-s^c / C)`, and is
determined by the bonds within sup-distance `C s^C` of the centre. -/
structure IsSparseFailureFamily (p : unitInterval) (fail : ℕ → ℕ → Site d → Set (Config d))
    (C c : ℝ) : Prop where
  one_le : 1 ≤ C
  pos : 0 < c
  measurableSet : ∀ l j τ, 0 < l → MeasurableSet (fail l j τ)
  measureReal_le : ∀ l j τ, 0 < l →
    (percolation d p).real (fail l j τ) ≤ C * Real.exp (-((2 ^ j * l : ℕ) : ℝ) ^ c / C)
  dependsOn : ∀ l j τ, 0 < l →
    DependsOn (· ∈ fail l j τ) (bondsNear (l • τ) (C * ((2 ^ j * l : ℕ) : ℝ) ^ C))

/-- The separation, in tile units, beyond which the tests at level `j` on two tiles of side `l`
depend on disjoint sets of bonds: `⌊2 C s^C / l⌋₊` with `s = 2^j l`. -/
noncomputable def sepRadius (C : ℝ) (l j : ℕ) : ℕ := ⌊2 * (C * ((2 ^ j * l : ℕ) : ℝ) ^ C) / l⌋₊

/-- Bonds near the centres `l • τ` and `l • τ'` of two tiles are disjoint when the tile indices
are `⌊2 R / l⌋₊`-separated. -/
theorem disjoint_bondsNear_of_supSeparated {l : ℕ} (hl : 0 < l) {R : ℝ} {τ τ' : Site d}
    (h : SupSeparated ⌊2 * R / l⌋₊ τ τ') :
    Disjoint (bondsNear (l • τ) R) (bondsNear (l • τ') R) := by
  obtain ⟨i, hi⟩ := h
  refine disjoint_bondsNear (i := i) ?_
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h₁ : 2 * R / l < ⌊2 * R / l⌋₊ + 1 := Nat.lt_floor_add_one _
  have h₂ : ((⌊2 * R / l⌋₊ : ℕ) : ℝ) + 1 ≤ |((τ i - τ' i : ℤ) : ℝ)| := by
    have : ((⌊2 * R / l⌋₊ : ℕ) : ℤ) + 1 ≤ |τ i - τ' i| := hi
    exact_mod_cast this
  have h₃ : (((l • τ) i : ℤ) : ℝ) - (((l • τ') i : ℤ) : ℝ) = l * ((τ i - τ' i : ℤ) : ℝ) := by
    simp only [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  rw [h₃, abs_mul, abs_of_pos hl']
  rw [div_lt_iff₀ hl'] at h₁
  have h₄ := mul_le_mul_of_nonneg_left h₂ hl'.le
  linarith

variable {p : unitInterval} {fail : ℕ → ℕ → Site d → Set (Config d)} {C c : ℝ}

/-- **Independent failures.** The probability that the tests at level `j` fail on all tiles of
a set of pairwise `sepRadius C l j`-separated tiles is at most `(C exp (-s^c / C))^#T`. -/
theorem measure_biInter_fail_le (hfail : IsSparseFailureFamily p fail C c) {l : ℕ} (hl : 0 < l)
    (j : ℕ) {T : Finset (Site d)}
    (hT : (T : Set (Site d)).Pairwise (SupSeparated (sepRadius C l j))) :
    percolation d p (⋂ τ ∈ T, fail l j τ) ≤
      ENNReal.ofReal ((C * Real.exp (-((2 ^ j * l : ℕ) : ℝ) ^ c / C)) ^ #T) := by
  have hq : 0 ≤ C * Real.exp (-((2 ^ j * l : ℕ) : ℝ) ^ c / C) :=
    mul_nonneg (by linarith [hfail.one_le]) (Real.exp_pos _).le
  rw [measure_biInter_eq_prod_of_dependsOn p T (fun τ _ => hfail.measurableSet l j τ hl)
    (fun τ _ => hfail.dependsOn l j τ hl)
    (fun τ hτ τ' hτ' hne => disjoint_bondsNear_of_supSeparated hl (hT hτ hτ' hne)),
    ENNReal.ofReal_pow hq, ← prod_const]
  exact prod_le_prod fun τ _ =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).2 (hfail.measureReal_le l j τ hl)

/-- The probability that some admissible set of `h` tiles fails at level `j` is at most the
number of admissible sets times `(C exp (-s^c / C))^h`. -/
theorem measure_iUnion_failureSets_le (hfail : IsSparseFailureFamily p fail C c) {l : ℕ}
    (hl : 0 < l) (k Cstar N j h : ℕ) (hh : 0 < h) :
    percolation d p (⋃ T ∈ failureSets k Cstar N (sepRadius C l j) h, ⋂ τ ∈ T, fail l j τ) ≤
      ENNReal.ofReal ((2 * ((Cstar * N : ℕ) : ℝ) + 1) ^ d *
        (2 * Real.exp 1 * (1 + 2 * k * N / h)) ^ (d * h) *
        (C * Real.exp (-((2 ^ j * l : ℕ) : ℝ) ^ c / C)) ^ h) := by
  have hq : 0 ≤ C * Real.exp (-((2 ^ j * l : ℕ) : ℝ) ^ c / C) :=
    mul_nonneg (by linarith [hfail.one_le]) (Real.exp_pos _).le
  have hcount := card_subsets_isConnectedFor_le_exp (d := d) (k := k) (N := N) (R := Cstar * N)
    (𝒯 := failureSets k Cstar N (sepRadius C l j) h) hh fun T hT => by
      obtain ⟨hTh, -, hA⟩ := mem_failureSets.1 hT
      exact ⟨hTh, hA⟩
  calc percolation d p (⋃ T ∈ failureSets k Cstar N (sepRadius C l j) h, ⋂ τ ∈ T, fail l j τ)
      ≤ ∑ T ∈ failureSets k Cstar N (sepRadius C l j) h, percolation d p (⋂ τ ∈ T, fail l j τ) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ T ∈ failureSets k Cstar N (sepRadius C l j) h,
        ENNReal.ofReal ((C * Real.exp (-((2 ^ j * l : ℕ) : ℝ) ^ c / C)) ^ h) :=
        sum_le_sum fun T hT => by
          obtain ⟨hTh, hTsep, -⟩ := mem_failureSets.1 hT
          rw [← hTh]
          exact measure_biInter_fail_le hfail hl j hTsep
    _ = ENNReal.ofReal (#(failureSets k Cstar N (sepRadius C l j) h) *
        (C * Real.exp (-((2 ^ j * l : ℕ) : ℝ) ^ c / C)) ^ h) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcount (pow_nonneg hq h))

/-- The separation radius is polynomial in the scale `s = 2^j l`:
`2 sepRadius C l j + 1 ≤ 5 C s^⌈C⌉₊`. -/
theorem two_mul_sepRadius_add_one_le {C : ℝ} (hC : 1 ≤ C) {l : ℕ} (hl : 0 < l) (j : ℕ) :
    (2 * sepRadius C l j + 1 : ℝ) ≤ 5 * C * ((2 ^ j * l : ℕ) : ℝ) ^ ⌈C⌉₊ := by
  have hC₀ : 0 < C := by linarith
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hs : (1 : ℝ) ≤ ((2 ^ j * l : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hR : C * ((2 ^ j * l : ℕ) : ℝ) ^ C ≤ C * ((2 ^ j * l : ℕ) : ℝ) ^ ⌈C⌉₊ := by
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs (Nat.le_ceil C)
  have hsK : 1 ≤ ((2 ^ j * l : ℕ) : ℝ) ^ ⌈C⌉₊ := one_le_pow₀ hs
  have hfloor : (sepRadius C l j : ℝ) ≤ 2 * (C * ((2 ^ j * l : ℕ) : ℝ) ^ C) / l :=
    Nat.floor_le (by positivity)
  have hdiv : 2 * (C * ((2 ^ j * l : ℕ) : ℝ) ^ C) / l ≤ 2 * (C * ((2 ^ j * l : ℕ) : ℝ) ^ C) :=
    div_le_self (by positivity) hl'
  have hCs : 1 ≤ C * ((2 ^ j * l : ℕ) : ℝ) ^ ⌈C⌉₊ := one_le_mul_of_one_le_of_one_le hC hsK
  linarith

/-- At level `j` and scale `s ≥ 2^j`, if `2D + 1 ≤ 5 C s^K`, then the number of selected
failures among `N` tiles is at least `N / (A s^(K d + 1))` with `A = 2 (5C)^d / ε`. -/
theorem le_numSelected_mul {C ε s : ℝ} {K j D N : ℕ} (hC : 1 ≤ C) (hε : 0 < ε) (hs : 1 ≤ s)
    (hjs : (2 : ℝ) ^ j ≤ s) (hD : (2 * D + 1 : ℝ) ≤ 5 * C * s ^ K) :
    (N : ℝ) ≤ numSelected d ε D j N * (2 * (5 * C) ^ d / ε * s ^ (K * d + 1)) := by
  have hC₀ : 0 < C := by linarith
  have hs₀ : 0 < s := by linarith
  have hx : ε / 2 ^ (j + 1) * N / (2 * D + 1 : ℝ) ^ d ≤ numSelected d ε D j N := Nat.le_ceil _
  have hpos : 0 ≤ 2 * (5 * C) ^ d / ε * s ^ (K * d + 1) := by positivity
  have hD₀ : (0 : ℝ) < 2 * D + 1 := by positivity
  have hkey : (2 * D + 1 : ℝ) ^ d * 2 ^ j ≤ (5 * C * s ^ K) ^ d * s :=
    mul_le_mul (pow_le_pow_left₀ hD₀.le hD d) hjs (by positivity) (by positivity)
  have hge : 1 ≤ (5 * C * s ^ K) ^ d * s / ((2 * D + 1 : ℝ) ^ d * 2 ^ j) := by
    rw [one_le_div (by positivity)]
    exact hkey
  have hid : ε / 2 ^ (j + 1) * N / (2 * D + 1 : ℝ) ^ d * (2 * (5 * C) ^ d / ε * s ^ (K * d + 1)) =
      N * ((5 * C * s ^ K) ^ d * s / ((2 * D + 1 : ℝ) ^ d * 2 ^ j)) := by
    rw [mul_pow (5 * C), ← pow_mul, pow_succ s, pow_succ (2 : ℝ) j]
    field_simp
  calc (N : ℝ) ≤ N * ((5 * C * s ^ K) ^ d * s / ((2 * D + 1 : ℝ) ^ d * 2 ^ j)) :=
        le_mul_of_one_le_right (by positivity) hge
    _ = ε / 2 ^ (j + 1) * N / (2 * D + 1 : ℝ) ^ d *
        (2 * (5 * C) ^ d / ε * s ^ (K * d + 1)) := hid.symm
    _ ≤ numSelected d ε D j N * (2 * (5 * C) ^ d / ε * s ^ (K * d + 1)) :=
        mul_le_mul_of_nonneg_right hx hpos

end Failures

/-! ### Sparse failures -/

open scoped Classical in
/-- **Sparse failures.** Let `fail l j τ` be a family of local failure events satisfying
`IsSparseFailureFamily p fail C c`, and call a tile `τ` non-regular when it fails some test,
`∃ j, ω ∈ fail l j τ`. Fix a range `k` for the adjacency of tile indices and a fraction
`ε > 0`. There is `l₀` such that for every tile side `l ≥ l₀` and every `C_*`, the probability
that some `supAdj k`-connected set `A` of at least `n` tile indices meeting the box of radius
`C_* #A` contains more than `ε #A` non-regular tiles tends to `0` as `n → ∞`. -/
theorem tendsto_measure_sparseFailures {p : unitInterval}
    {fail : ℕ → ℕ → Site d → Set (Config d)} {C c : ℝ} (hfail : IsSparseFailureFamily p fail C c)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ Cstar : ℕ, Tendsto (fun n => percolation d p
      {ω | ∃ A : Finset (Site d), IsConnectedFor (supAdj k) A ∧ n ≤ #A ∧
        (∃ τ ∈ A, τ ∈ boxFinset (Cstar * #A)) ∧ ε * #A < #{τ ∈ A | ∃ j, ω ∈ fail l j τ}})
      atTop (𝓝 0) := by
  have hC := hfail.one_le
  have hc := hfail.pos
  have hC₀ : 0 < C := by linarith
  set m : ℕ := ⌈C⌉₊ * d + 1 with hm
  set A : ℝ := 2 * (5 * C) ^ d / ε with hA
  have hA₀ : 0 < A := by positivity
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1
    ((eventually_mul_pow_le_exp_rpow (C * (2 * Real.exp 1 * (1 + 2 * k * A)) ^ d) (m * d) hc
      (γ := 2 * C) (by positivity)).and
    (eventually_mul_pow_le_exp_rpow 1 (m * (d + 2) + 1) hc (γ := 4 * C) (by positivity)))
  refine ⟨⌈max s₀ 1⌉₊, fun l hl Cstar => ?_⟩
  have hl' : max s₀ 1 ≤ l := (Nat.le_ceil _).trans (by exact_mod_cast hl)
  have hl₁ : (1 : ℝ) ≤ l := (le_max_right _ _).trans hl'
  have hlpos : 0 < l := by exact_mod_cast zero_lt_one.trans_le hl₁
  set Kst : ℝ := (2 * Cstar + 1) ^ d * (d + 2).factorial * (4 * C * A) ^ (d + 2) with hKst
  have hKst₀ : 0 ≤ Kst := by positivity
  -- One level and one size.
  have hbound : ∀ N j : ℕ, 1 ≤ N → percolation d p (⋃ T ∈ failureSets k Cstar N (sepRadius C l j)
      (numSelected d ε (sepRadius C l j) j N), ⋂ τ ∈ T, fail l j τ) ≤
      ENNReal.ofReal (Kst / ((N : ℝ) ^ 2 * 2 ^ j)) := by
    intro N j hN
    have hs₁ : (1 : ℝ) ≤ ((2 ^ j * l : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    have hjs : (2 : ℝ) ^ j ≤ ((2 ^ j * l : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (by positivity) hl₁
    have hss₀ : s₀ ≤ ((2 ^ j * l : ℕ) : ℝ) := by
      refine (le_max_left _ _).trans (hl'.trans ?_)
      push_cast
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
    obtain ⟨hQ₁, hQ₂⟩ := hs₀ _ hss₀
    have hNh := le_numSelected_mul (d := d) (N := N) hC hε hs₁ hjs
      (two_mul_sepRadius_add_one_le hC hlpos j)
    have hh : 1 ≤ numSelected d ε (sepRadius C l j) j N := by
      rcases Nat.eq_zero_or_pos (numSelected d ε (sepRadius C l j) j N) with h0 | h0
      · rw [h0, Nat.cast_zero, zero_mul] at hNh
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      · exact h0
    refine (measure_iUnion_failureSets_le hfail hlpos k Cstar N j _ hh).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact sparse_level_bound (κ := 2 * k) hC hc hA₀ (by positivity) hs₁ hjs hN hh hNh hQ₁ hQ₂
  -- Summing over the levels.
  have hlevels : ∀ N : ℕ, 1 ≤ N → ∑' j, percolation d p (⋃ T ∈ failureSets k Cstar N
      (sepRadius C l j) (numSelected d ε (sepRadius C l j) j N), ⋂ τ ∈ T, fail l j τ) ≤
      ENNReal.ofReal (2 * Kst / (N : ℝ) ^ 2) := by
    intro N hN
    calc _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 * Kst / (N : ℝ) ^ 2 / 2 / 2 ^ j) :=
          ENNReal.tsum_le_tsum fun j => (hbound N j hN).trans_eq (by congr 1; ring)
      _ = ENNReal.ofReal (∑' j : ℕ, 2 * Kst / (N : ℝ) ^ 2 / 2 / 2 ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_geometric_two' _)).symm
      _ = ENNReal.ofReal (2 * Kst / (N : ℝ) ^ 2) := by rw [tsum_geometric_two']
  -- Summing over the sizes.
  set f : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (2 * Kst / (N : ℝ) ^ 2) with hf
  have hfsum : ∑' N, f N ≠ ∞ := by
    have hs : Summable fun N : ℕ => 2 * Kst / (N : ℝ) ^ 2 := by
      exact ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (2 * Kst)).congr fun N => by
        rw [mul_one_div]
    rw [hf, ← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add f hfsum) (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (measure_mono (subset_iUnion_failureSets fail hε.le k l Cstar n (sepRadius C l))).trans ?_
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun N => measure_iUnion_le _).trans ?_)
  exact ENNReal.tsum_le_tsum fun N => hlevels (N + n) (by omega)

open scoped Classical in
/-- **Sparse failures, probability one form.** Under the hypotheses of
`tendsto_measure_sparseFailures`, there is `l₀` such that for every tile side `l ≥ l₀` and every
`C_*`, the probability that every `supAdj k`-connected set `A` of at least `n` tile indices
meeting the box of radius `C_* #A` contains at most `ε #A` non-regular tiles tends to `1` as
`n → ∞`. -/
theorem tendsto_measure_sparseFailures_good {p : unitInterval}
    {fail : ℕ → ℕ → Site d → Set (Config d)} {C c : ℝ} (hfail : IsSparseFailureFamily p fail C c)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ Cstar : ℕ, Tendsto (fun n => percolation d p
      {ω | ∀ A : Finset (Site d), IsConnectedFor (supAdj k) A → n ≤ #A →
        (∃ τ ∈ A, τ ∈ boxFinset (Cstar * #A)) →
          (#{τ ∈ A | ∃ j, ω ∈ fail l j τ} : ℝ) ≤ ε * #A})
      atTop (𝓝 1) := by
  obtain ⟨l₀, hl₀⟩ := tendsto_measure_sparseFailures hfail k hε
  refine ⟨l₀, fun l hl Cstar => ?_⟩
  have hlow := ENNReal.Tendsto.sub tendsto_const_nhds (hl₀ l hl Cstar)
    (Or.inl ENNReal.one_ne_top) (a := (1 : ℝ≥0∞))
  rw [tsub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => prob_le_one)
  rw [tsub_le_iff_right]
  refine (measure_univ (μ := percolation d p)).symm.le.trans
    ((measure_mono fun ω _ => ?_).trans (measure_union_le _ _))
  by_contra hω
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hω
  push Not at hω
  obtain ⟨⟨A, hA, hn, hz, hlt⟩, hbad⟩ := hω
  exact (hbad A hA hn hz).not_gt hlt

end SandpileBall
