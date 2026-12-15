import SandpilePercolationBall.Zd.Statement
import SandpilePercolationBall.Sandpile.Termination

/-!
# The sandpile on `ℤ^d`: basic facts

In `ℤ^d` every bond is open (`allOpen d`), so the infinite cluster is all of `ℤ^d`, every site
has degree `2d`, and a configuration is stable exactly when it is below `2d` everywhere. The
sign convention is that `laplacian (allOpen d)` is `-Δ`, so the paper's stabilization
`η_n = n δ_0 + Δ u_n` is `heights (allOpen d) 0 n u_n = pointMass 0 n - laplacian (allOpen d) u_n`.

## Main results

* `infiniteCluster_allOpen`, `degree_allOpen`, `laplacian_allOpen_eq_sum`,
  `isStable_allOpen_iff`: the cluster, the degree, the Laplacian and stability on `ℤ^d`.
* `IsOdometer.le_of_laplacian_le` (least action principle, Section 9): every
  `v : ℤ^d → {0, 1, 2, …}` with `n δ_0 + Δ v ≤ 2d - 1` satisfies `u_n ≤ v`.
* `IsOdometer.heights_le_allOpen`: the stabilization satisfies `0 ≤ η_n ≤ 2d - 1`.
* `exists_isOdometer_allOpen`: the sandpile on `ℤ^d` started from `n δ_0` stabilizes.
* `laplacian_le_laplacian_of_eq_of_le`, `le_laplacian_of_forall_le_of_exists_eq`: the bound
  `Δ v ≤ c` at a point passes to a pointwise minimum of functions attained there by a function
  with that bound (used for `v_0 = min` of the `2d` functions `binom((n ∓ x_i)_+ + 1, 2)`).
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### The cluster, the degree and the Laplacian on `ℤ^d` -/

/-- Every site of `ℤ^d` has `2d` open bonds. -/
theorem degree_allOpen (x : Site d) : degree (allOpen d) x = 2 * d := by
  simp [degree, bondIndicator, allOpen, mul_comm]

/-- Every site of `ℤ^d`, `1 ≤ d`, lies in the infinite cluster of `allOpen d`. -/
theorem infiniteCluster_allOpen (hd : 1 ≤ d) : infiniteCluster (allOpen d) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  let i : Fin d := ⟨0, hd⟩
  have hreach : ∀ k : ℕ, x + k • unitVec i ∈ cluster (allOpen d) x := by
    intro k
    induction k with
    | zero => simp [cluster]
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      refine ⟨i, Or.inl ⟨?_, rfl⟩⟩
      rw [succ_nsmul, add_assoc]
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => x + k • unitVec i) ?_ hreach
  intro k m hkm
  have := congrFun (add_left_cancel hkm) i
  simpa [unitVec] using this

/-- The Laplacian on `ℤ^d`: `-Δ h (x) = ∑ᵢ (2 h x - h (x + eᵢ) - h (x - eᵢ))`. -/
theorem laplacian_allOpen_eq_sum {G : Type*} [AddCommGroup G] (h : Site d → G) (x : Site d) :
    laplacian (allOpen d) h x =
      ∑ i : Fin d, (2 • h x - h (x + unitVec i) - h (x - unitVec i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [allOpen, ite_true, two_nsmul]
  abel

/-- On `ℤ^d`, `1 ≤ d`, a configuration is stable if and only if it is below `2d` everywhere. -/
theorem isStable_allOpen_iff (hd : 1 ≤ d) {η : Site d → ℤ} :
    IsStable (allOpen d) η ↔ ∀ x, η x < 2 * d := by
  unfold IsStable
  simp only [infiniteCluster_allOpen hd, Set.mem_univ, forall_true_left, degree_allOpen]
  push_cast
  rfl

/-! ### Least action on `ℤ^d` -/

section LeastAction

variable {n : ℕ} {u v : Site d → ℕ}

/-- **Least action principle on `ℤ^d`** (Section 9). If `u` is the odometer of `n δ_0` and
`v : ℤ^d → {0, 1, 2, …}` satisfies `n δ_0 + Δ v ≤ 2d - 1`, then `u ≤ v`. In the sign convention
of `laplacian`, the hypothesis is `pointMass 0 n x - laplacian (allOpen d) v x ≤ 2d - 1`. -/
theorem IsOdometer.le_of_laplacian_le (hu : IsOdometer (allOpen d) 0 n u)
    (hv : ∀ x, pointMass 0 n x - laplacian (allOpen d) (fun y => (v y : ℤ)) x ≤ 2 * d - 1) :
    u ≤ v := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  refine hxs.firingCount_le fun x _ => ?_
  rw [degree_allOpen, Pi.sub_apply]
  have := hv x
  push_cast
  linarith

/-- The stabilization of `n δ_0` on `ℤ^d` satisfies `η_n ≤ 2d - 1`. -/
theorem IsOdometer.heights_le_allOpen (hd : 1 ≤ d) (hu : IsOdometer (allOpen d) 0 n u)
    (x : Site d) : heights (allOpen d) 0 n u x ≤ 2 * d - 1 := by
  have := (isStable_allOpen_iff hd).1 hu.isStable x
  omega

/-- The stabilization of `n δ_0` on `ℤ^d` satisfies `0 ≤ η_n ≤ 2d - 1`. -/
theorem IsOdometer.heights_mem_Icc_allOpen (hd : 1 ≤ d) (hu : IsOdometer (allOpen d) 0 n u)
    (x : Site d) : heights (allOpen d) 0 n u x ∈ Set.Icc (0 : ℤ) (2 * d - 1) :=
  ⟨hu.heights_nonneg x, hu.heights_le_allOpen hd x⟩

/-- In the notation of the paper, `Δ u_n ≤ 2d - 1` off the origin: the Laplacian of an
odometer on `ℤ^d` satisfies `-(laplacian u) x ≤ 2d - 1` at `x ≠ 0`. -/
theorem IsOdometer.neg_laplacian_le_allOpen (hd : 1 ≤ d) (hu : IsOdometer (allOpen d) 0 n u)
    {x : Site d} (hx : x ≠ 0) :
    -laplacian (allOpen d) (fun y => (u y : ℤ)) x ≤ 2 * d - 1 := by
  have := hu.heights_le_allOpen hd x
  simp only [heights, Pi.sub_apply, pointMass_apply_of_ne hx] at this
  linarith

end LeastAction

/-! ### Existence of the odometer -/

/-- The sandpile on `ℤ^d` started from `n δ_0` stabilizes. -/
theorem exists_isOdometer_allOpen (n : ℕ) : ∃ u : Site d → ℕ, IsOdometer (allOpen d) 0 n u :=
  exists_isOdometer (allOpen d) 0 n

/-! ### Minima and the Laplacian -/

section Minimum

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : Config d}

/-- If `v` touches `φ` from below at `x`, that is `v x = φ x` and `v ≤ φ` at the open neighbours
of `x`, then `Δ v x ≤ Δ φ x`, that is, `laplacian ω φ x ≤ laplacian ω v x`. -/
theorem laplacian_le_laplacian_of_eq_of_le {v φ : Site d → G} {x : Site d} (hx : v x = φ x)
    (h : ∀ y, OpenAdj ω x y → v y ≤ φ y) : laplacian ω φ x ≤ laplacian ω v x := by
  unfold laplacian
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ : ω (x, i) = true → v (x + unitVec i) ≤ φ (x + unitVec i) := fun hω =>
    h _ ⟨i, Or.inl ⟨rfl, hω⟩⟩
  have h₂ : ω (x - unitVec i, i) = true → v (x - unitVec i) ≤ φ (x - unitVec i) := fun hω =>
    h _ ⟨i, Or.inr ⟨(sub_add_cancel x _).symm, hω⟩⟩
  have t₁ : (if ω (x, i) then φ x - φ (x + unitVec i) else 0) ≤
      (if ω (x, i) then v x - v (x + unitVec i) else 0) := by
    split_ifs with hω
    · rw [hx]
      exact sub_le_sub_left (h₁ hω) _
    · exact le_rfl
  have t₂ : (if ω (x - unitVec i, i) then φ x - φ (x - unitVec i) else 0) ≤
      (if ω (x - unitVec i, i) then v x - v (x - unitVec i) else 0) := by
    split_ifs with hω
    · rw [hx]
      exact sub_le_sub_left (h₂ hω) _
    · exact le_rfl
  exact add_le_add t₁ t₂

/-- **Minimum step.** Let `v` lie below each function `f i` at the open neighbours of `x`, with
equality at `x` for some `f i₀` (so `v` is the pointwise minimum of the `f i` near `x`). If
`c ≤ laplacian ω (f i₀) x`, then `c ≤ laplacian ω v x`. In the notation of the paper, a bound
`Δ f i₀ x ≤ -c` passes to `Δ v x ≤ -c`. -/
theorem le_laplacian_of_forall_le_of_exists_eq {ι : Type*} {f : ι → Site d → G}
    {v : Site d → G} {x : Site d} {c : G} (hle : ∀ i, ∀ y, OpenAdj ω x y → v y ≤ f i y)
    (i₀ : ι) (hx : v x = f i₀ x) (hc : c ≤ laplacian ω (f i₀) x) : c ≤ laplacian ω v x :=
  hc.trans (laplacian_le_laplacian_of_eq_of_le hx (hle i₀))

end Minimum

end SandpileBall
