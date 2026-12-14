import SandpilePercolationBall.Percolation.DarioGu

/-!
# A deterministic criterion for pre-good cubes

A cube `Q` of center `z` and size `N` is pre-good (`IsPreGoodCube`, Dario–Gu Definition 2.1)
when some cluster of the open bonds of `Q` meets the `2d` faces of `Q` and every other cluster
has Euclidean diameter less than `N / 10`. This file gives sufficient conditions in terms of a
*root* `c ∈ Q`: the root is joined inside `Q` to all `2d` faces, and every site of `Q` whose open
cluster in `Q` is large is joined to the root.

"Large" has two forms. In `isPreGoodCube_of_root` it means Euclidean diameter at least `N / 10`,
which is the contrapositive of the second clause of the definition. In
`isPreGoodCube_of_root_of_lt_abs` it means a displacement larger than `a` in some coordinate, where
`10 d a < N`. A Euclidean diameter of at least `N / 10` forces such a displacement
(`exists_lt_abs_sub_of_le_dist`), and the crossing estimates for percolation in a cube are stated
for paths with a large coordinate displacement.

## Main statements

* `isPreGoodCube_of_root`: the criterion with Euclidean diameters.
* `isPreGoodCube_of_root_of_lt_abs`: the criterion with coordinate displacements.
* `dist_toEuclidean_le_of_forall_abs_le`, `exists_lt_abs_sub_of_le_dist`: Euclidean distance
  against coordinate displacements.
* `mem_of_reachable_openGraphIn`: an open path inside `Q` that starts in `Q` stays in `Q`.
-/

namespace SandpileBall

variable {d : ℕ}

/-- If all coordinates of `x - y` are at most `a` in absolute value, the Euclidean distance of
`x` and `y` is at most `d a`. -/
theorem dist_toEuclidean_le_of_forall_abs_le {x y : Site d} {a : ℤ} (ha : 0 ≤ a)
    (h : ∀ k, |x k - y k| ≤ a) : dist (toEuclidean x) (toEuclidean y) ≤ d * a := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ k, dist (toEuclidean x k) (toEuclidean y k) ^ 2 ≤ ((d : ℝ) * a) ^ 2 := by
    calc ∑ k, dist (toEuclidean x k) (toEuclidean y k) ^ 2 ≤ ∑ _k : Fin d, (a : ℝ) ^ 2 :=
          Finset.sum_le_sum fun k _ => by
            have hk : |(x k : ℝ) - y k| ≤ a := by exact_mod_cast h k
            rw [toEuclidean_apply, toEuclidean_apply, Real.dist_eq]
            exact pow_le_pow_left₀ (abs_nonneg _) hk 2
      _ = d * (a : ℝ) ^ 2 := by simp
      _ ≤ ((d : ℝ) * a) ^ 2 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast Nat.le_self_pow two_ne_zero d
  calc √(∑ k, dist (toEuclidean x k) (toEuclidean y k) ^ 2) ≤ √(((d : ℝ) * a) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = d * a := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) ha')

/-- Two sites at Euclidean distance at least `r > d a` differ by more than `a` in some
coordinate. -/
theorem exists_lt_abs_sub_of_le_dist {x y : Site d} {a : ℤ} {r : ℝ} (ha : 0 ≤ a)
    (har : (d : ℝ) * a < r) (h : r ≤ dist (toEuclidean x) (toEuclidean y)) :
    ∃ k, a < |x k - y k| := by
  by_contra hcon
  push Not at hcon
  exact (dist_toEuclidean_le_of_forall_abs_le ha hcon).not_gt (har.trans_le h)

/-- An open path inside `Q` that starts in `Q` ends in `Q`. -/
lemma mem_of_reachable_openGraphIn {ω : Config d} {Q : Set (Site d)} {x y : Site d}
    (hx : x ∈ Q) (h : (openGraphIn ω Q).Reachable x y) : y ∈ Q := by
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => exact hx
  | cons hadj _ => exact hadj.2.1

/-- **Criterion for pre-good cubes.** The cube of center `z` and size `N` is pre-good if some
root `c` in the cube is joined inside the cube to all `2d` faces, and every site `x` of the cube
that is joined inside the cube to a site at Euclidean distance at least `N / 10` is joined to the
root. -/
theorem isPreGoodCube_of_root {ω : Config d} {z c : Site d} {N : ℕ} (hc : c ∈ latticeCube z N)
    (hlow : ∀ i, ∃ y ∈ latticeCube z N,
      (openGraphIn ω (latticeCube z N)).Reachable c y ∧ y i = z i - N)
    (hup : ∀ i, ∃ y ∈ latticeCube z N,
      (openGraphIn ω (latticeCube z N)).Reachable c y ∧ y i = z i + N)
    (habsorb : ∀ x ∈ latticeCube z N, ∀ y, (openGraphIn ω (latticeCube z N)).Reachable x y →
      (N : ℝ) / 10 ≤ dist (toEuclidean x) (toEuclidean y) →
      (openGraphIn ω (latticeCube z N)).Reachable c x) :
    IsPreGoodCube ω z N := by
  refine ⟨c, hc, fun i s hs => ?_, fun x hx hcx y hxy => ?_⟩
  · rcases hs with rfl | rfl
    · obtain ⟨y, hy, hcy, hyi⟩ := hup i
      exact ⟨y, hy, hcy, by rw [hyi]; ring⟩
    · obtain ⟨y, hy, hcy, hyi⟩ := hlow i
      exact ⟨y, hy, hcy, by rw [hyi]; ring⟩
  · by_contra hlt
    exact hcx (habsorb x hx y hxy (not_lt.1 hlt))

/-- **Criterion for pre-good cubes, coordinate form.** Let `a ≥ 0` with `10 d a < N`. The cube
of center `z` and size `N` is pre-good if some root `c` in the cube is joined inside the cube to
all `2d` faces, and every site `x` of the cube that is joined inside the cube to a site `y` with
`|x k - y k| > a` for some coordinate `k` is joined to the root. -/
theorem isPreGoodCube_of_root_of_lt_abs {ω : Config d} {z c : Site d} {N : ℕ} {a : ℤ}
    (ha : 0 ≤ a) (haN : 10 * (d : ℤ) * a < N) (hc : c ∈ latticeCube z N)
    (hlow : ∀ i, ∃ y ∈ latticeCube z N,
      (openGraphIn ω (latticeCube z N)).Reachable c y ∧ y i = z i - N)
    (hup : ∀ i, ∃ y ∈ latticeCube z N,
      (openGraphIn ω (latticeCube z N)).Reachable c y ∧ y i = z i + N)
    (habsorb : ∀ x ∈ latticeCube z N, ∀ y, (openGraphIn ω (latticeCube z N)).Reachable x y →
      ∀ k, a < |x k - y k| → (openGraphIn ω (latticeCube z N)).Reachable c x) :
    IsPreGoodCube ω z N := by
  have har : (d : ℝ) * a < (N : ℝ) / 10 := by
    have h : ((10 * (d : ℤ) * a : ℤ) : ℝ) < ((N : ℤ) : ℝ) := Int.cast_lt.2 haN
    push_cast at h
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  refine isPreGoodCube_of_root hc hlow hup fun x hx y hxy hdist => ?_
  obtain ⟨k, hk⟩ := exists_lt_abs_sub_of_le_dist ha har hdist
  exact habsorb x hx y hxy k hk

end SandpileBall
