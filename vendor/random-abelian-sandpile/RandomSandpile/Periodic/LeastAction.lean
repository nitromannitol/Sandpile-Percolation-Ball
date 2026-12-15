/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/LeastAction.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset


open SandpileBall

/-!
# Least action for the sandpile on a periodic directed graph

On a `ℤ^d`-periodic directed multigraph whose in-degrees and out-degrees agree at each type, a
toppling of `x` changes the configuration by the incoming Laplacian of the indicator of `x`
(a loop returns its grain, and is counted in both degrees). Hence the configuration produced by a
list `xs` of topplings is `η + L (count of xs)`, and the final heights of an odometer are the
configuration produced by its legal sequence.

## Main results

* `PeriodicGraph.fire_eq`, `PeriodicGraph.fireList_eq`: the effect of one toppling and of a list
  of topplings, under `IsBalanced`.
* `PeriodicGraph.IsLegalSequence.count_le` (least action principle): if `xs` is legal from `η` and
  `η + L v` is stable for some `v : ℤ^d × F → ℕ`, then every vertex topples in `xs` at most as
  often as `v` says.
* `PeriodicGraph.IsOdometer.unique`: the odometer is unique.
* `PeriodicGraph.IsOdometer.le_of_laplacian_le`: if `n δ_o + L v ≤ D - 1` pointwise, with
  `v ≥ 0`, then the odometer is `≤ v`.
* `PeriodicGraph.IsOdometer.heights_nonneg`, `PeriodicGraph.IsOdometer.heights_le`: the heights are
  nonnegative and at most `D_i - 1` at a vertex of type `i`.
* `PeriodicGraph.laplacian_le_laplacian_of_eq_of_le`: the minimum step: a function that lies below
  `φ` at the start of every arrow into `x` and agrees with it at `x` has the smaller incoming
  Laplacian at `x`.
-/

namespace RandomSandpile

namespace PeriodicGraph

variable {d : ℕ} {F A : Type*} [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)

/-! ### Linearity of the Laplacian -/

theorem laplacian_add {M : Type*} [AddCommGroup M] (p q : Site d × F → M) :
    G.laplacian (p + q) = G.laplacian p + G.laplacian q := by
  funext x
  simp only [laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by abel

/-- The Laplacian of a function that vanishes at `x` and is nonnegative is nonnegative at `x`. -/
theorem laplacian_apply_nonneg_of_eq_zero {M : Type*} [AddCommGroup M] [PartialOrder M]
    [IsOrderedAddMonoid M] {q : Site d × F → M} (hq : ∀ y, 0 ≤ q y) {x : Site d × F}
    (hx : q x = 0) : 0 ≤ G.laplacian q x := by
  unfold laplacian
  exact Finset.sum_nonneg fun a _ => by rw [hx, sub_zero]; exact hq _

/-! ### Toppling is the Laplacian of an indicator -/

/-- The incoming Laplacian of the indicator of `x`: each arrow from `x` to `y` brings a grain to
`y`, and the `inDeg` arrows into `x` take one grain from `x` each. -/
theorem laplacian_indicator_apply (x y : Site d × F) :
    G.laplacian (fun z => if z = x then (1 : ℤ) else 0) y =
      (G.arrowCount x y : ℤ) - if y = x then (G.inDeg x.2 : ℤ) else 0 := by
  unfold laplacian
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_boole]
  have h1 : (Finset.univ.filter (fun a => G.tgt a = y.2)).filter
      (fun a => (y.1 - G.shift a, G.src a) = x) =
      Finset.univ.filter (fun a => G.src a = x.2 ∧ G.tgt a = y.2 ∧ y.1 = x.1 + G.shift a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, sub_eq_iff_eq_add]
    tauto
  rw [h1]
  by_cases hyx : y = x
  · subst hyx
    simp [arrowCount, inDeg]
  · simp [hyx, arrowCount]

/-- Under `IsBalanced`, toppling `x` adds the incoming Laplacian of the indicator of `x`. -/
theorem fire_eq (hG : G.IsBalanced) (x : Site d × F) (η : Site d × F → ℤ) :
    G.fire x η = η + G.laplacian (fun z => if z = x then (1 : ℤ) else 0) := by
  funext y
  rw [Pi.add_apply, laplacian_indicator_apply, hG x.2]
  simp only [fire]
  split_ifs <;> ring

/-- Under `IsBalanced`, the configuration after the topplings of `xs` is `η + L (count of xs)`. -/
theorem fireList_eq (hG : G.IsBalanced) (xs : List (Site d × F)) (η : Site d × F → ℤ) :
    G.fireList xs η = η + G.laplacian (fun y => (xs.count y : ℤ)) := by
  induction xs generalizing η with
  | nil =>
    funext y
    simp [fireList, laplacian]
  | cons x xs ih =>
    rw [fireList, ih, fire_eq G hG]
    have h : (fun y => (((x :: xs).count y : ℕ) : ℤ)) =
        (fun y => if y = x then (1 : ℤ) else 0) + fun y => (xs.count y : ℤ) := by
      funext y
      by_cases hyx : y = x
      · subst hyx
        simp
        omega
      · simp [hyx, Ne.symm hyx]
    rw [h, laplacian_add]
    abel

/-- Under `IsBalanced`, the heights of the toppling counts of `xs` are the configuration produced
by `xs` from `n` grains at `o`. -/
theorem fireList_pointMass_eq_heights (hG : G.IsBalanced) (o : Site d × F) (n : ℕ)
    (xs : List (Site d × F)) :
    G.fireList xs (pointMass o n) = G.heights o n (fun x => xs.count x) :=
  fireList_eq G hG xs _

variable {G}

/-! ### Nonnegativity along legal sequences -/

theorem pointMass_nonneg (o : Site d × F) (n : ℕ) (x : Site d × F) : 0 ≤ pointMass o n x := by
  unfold pointMass
  split_ifs <;> simp

theorem fire_nonneg {η : Site d × F → ℤ} {x : Site d × F} (hη : ∀ y, 0 ≤ η y)
    (hx : G.CanFire η x) (y : Site d × F) : 0 ≤ G.fire x η y := by
  have h1 := hη y
  have h2 : (0 : ℤ) ≤ G.arrowCount x y := Int.natCast_nonneg _
  have h3 : (G.outDeg x.2 : ℤ) ≤ η x := hx
  unfold fire
  split_ifs with hyx
  · subst hyx
    linarith
  · linarith

theorem IsLegalSequence.fireList_nonneg {xs : List (Site d × F)} {η : Site d × F → ℤ}
    (hxs : G.IsLegalSequence η xs) (hη : ∀ y, 0 ≤ η y) (y : Site d × F) :
    0 ≤ G.fireList xs η y := by
  induction xs generalizing η with
  | nil => exact hη y
  | cons x xs ih =>
    obtain ⟨hcan, hrest⟩ := hxs
    exact ih hrest (fire_nonneg hη hcan)

/-! ### Least action -/

/-- **Least action principle.** If `xs` is a legal sequence from `η` and `η + L v` is stable for
some `v : ℤ^d × F → ℕ`, then every vertex topples in `xs` at most `v` times. -/
theorem IsLegalSequence.count_le (hG : G.IsBalanced) {η : Site d × F → ℤ}
    {xs : List (Site d × F)} (hxs : G.IsLegalSequence η xs) {v : Site d × F → ℕ}
    (hv : G.IsStable (η + G.laplacian fun y => (v y : ℤ))) : (fun y => xs.count y) ≤ v := by
  induction xs generalizing η v with
  | nil => intro y; simp
  | cons x xs ih =>
    obtain ⟨hcan, hrest⟩ := hxs
    -- The vertex `x` must topple in `v`: otherwise `x` would stay unstable.
    have hvx : 1 ≤ v x := by
      by_contra h
      have h0 : v x = 0 := by omega
      have hle := G.laplacian_apply_nonneg_of_eq_zero (q := fun y => (v y : ℤ))
        (fun y => Nat.cast_nonneg _) (x := x) (by simp [h0])
      have hs := hv x
      rw [Pi.add_apply] at hs
      have hc : (G.outDeg x.2 : ℤ) ≤ η x := hcan
      linarith
    -- Toppling `x` first and removing one toppling of `x` from `v` gives the same configuration.
    let v' : Site d × F → ℕ := fun y => if y = x then v y - 1 else v y
    have hcast : (fun y => (v y : ℤ)) =
        (fun y => (v' y : ℤ)) + fun y => if y = x then (1 : ℤ) else 0 := by
      funext y
      by_cases hyx : y = x
      · subst hyx
        simp only [v', ite_true, Pi.add_apply]
        omega
      · simp [v', hyx]
    have key : G.fire x η + G.laplacian (fun y => (v' y : ℤ)) =
        η + G.laplacian (fun y => (v y : ℤ)) := by
      rw [fire_eq G hG, hcast, laplacian_add]
      abel
    have hv' : G.IsStable (G.fire x η + G.laplacian fun y => (v' y : ℤ)) := by
      rw [key]; exact hv
    intro y
    have hle := ih hrest hv' y
    by_cases hyx : y = x
    · subst hyx
      simp only [v', ite_true] at hle
      simp only [List.count_cons, beq_self_eq_true, ite_true]
      omega
    · simp only [v', hyx, ite_false] at hle
      simp only [List.count_cons, beq_iff_eq, Ne.symm hyx, ite_false]
      omega

/-- The odometer of `n` grains at `o` is unique. -/
theorem IsOdometer.unique (hG : G.IsBalanced) {o : Site d × F} {n : ℕ} {u u' : Site d × F → ℕ}
    (hu : G.IsOdometer o n u) (hu' : G.IsOdometer o n u') : u = u' := by
  obtain ⟨xs, hxs, hst, rfl⟩ := hu
  obtain ⟨xs', hxs', hst', rfl⟩ := hu'
  rw [fireList_eq G hG] at hst hst'
  exact le_antisymm (hxs.count_le hG hst') (hxs'.count_le hG hst)

section Heights

variable {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ}

/-- The final heights of an odometer are stable. -/
theorem IsOdometer.isStable_heights (hG : G.IsBalanced) (hu : G.IsOdometer o n u) :
    G.IsStable (G.heights o n u) := by
  obtain ⟨xs, -, hst, rfl⟩ := hu
  rwa [fireList_pointMass_eq_heights G hG] at hst

/-- Under `IsBalanced`, the final heights of an odometer are the configuration produced by some
legal sequence, which ends in a stable configuration. -/
theorem IsOdometer.exists_fireList_eq_heights (hG : G.IsBalanced) (hu : G.IsOdometer o n u) :
    ∃ xs : List (Site d × F), G.IsLegalSequence (pointMass o n) xs ∧
      G.fireList xs (pointMass o n) = G.heights o n u := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact ⟨xs, hxs, fireList_pointMass_eq_heights G hG o n xs⟩

/-- The final heights of an odometer are nonnegative. -/
theorem IsOdometer.heights_nonneg (hG : G.IsBalanced) (hu : G.IsOdometer o n u)
    (x : Site d × F) : 0 ≤ G.heights o n u x := by
  obtain ⟨xs, hxs, h⟩ := hu.exists_fireList_eq_heights hG
  rw [← h]
  exact hxs.fireList_nonneg (pointMass_nonneg o n) x

/-- The final height of an odometer at a vertex of type `i` is less than `D_i`. -/
theorem IsOdometer.heights_lt_outDeg (hG : G.IsBalanced) (hu : G.IsOdometer o n u)
    (x : Site d × F) : G.heights o n u x < G.outDeg x.2 :=
  hu.isStable_heights hG x

/-- The final height of an odometer at a vertex of type `i` is at most `D_i - 1`. -/
theorem IsOdometer.heights_le (hG : G.IsBalanced) (hu : G.IsOdometer o n u)
    (x : Site d × F) : G.heights o n u x ≤ (G.outDeg x.2 : ℤ) - 1 := by
  have := hu.heights_lt_outDeg hG x
  omega

/-- **Least action, in the form of an obstacle problem.** If `v ≥ 0` satisfies
`n δ_o + L v ≤ D - 1` pointwise, then the odometer of `n` grains at `o` is `≤ v`. -/
theorem IsOdometer.le_of_laplacian_le (hG : G.IsBalanced) (hu : G.IsOdometer o n u)
    {v : Site d × F → ℕ}
    (hv : ∀ x, (pointMass o n + G.laplacian fun y => (v y : ℤ)) x ≤ (G.outDeg x.2 : ℤ) - 1) :
    u ≤ v := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact hxs.count_le hG fun x => by have := hv x; omega

end Heights

/-! ### The minimum step -/

/-- **Minimum step.** If `v x = φ x` and `v ≤ φ` at the start of every arrow into `x`, then the
incoming Laplacian of `v` at `x` is at most that of `φ`: `L v x ≤ L φ x`. -/
theorem laplacian_le_laplacian_of_eq_of_le {M : Type*} [AddCommGroup M] [PartialOrder M]
    [IsOrderedAddMonoid M] {v φ : Site d × F → M} {x : Site d × F} (hx : v x = φ x)
    (h : ∀ a, G.tgt a = x.2 → v (x.1 - G.shift a, G.src a) ≤ φ (x.1 - G.shift a, G.src a)) :
    G.laplacian v x ≤ G.laplacian φ x := by
  unfold laplacian
  refine Finset.sum_le_sum fun a ha => ?_
  rw [hx]
  exact sub_le_sub_right (h a (Finset.mem_filter.1 ha).2) _

end PeriodicGraph

end RandomSandpile
