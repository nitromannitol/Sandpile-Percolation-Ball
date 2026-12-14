import SandpilePercolationBall.Sandpile.Growth
import SandpilePercolationBall.Green.PotentialLimitLattice

/-!
# Dirichlet energy of the open bonds

For a bond configuration `ω` and a finite set of sites `A`, the *bond form* of two real
functions `u` and `v` on the sites is the sum, over the open bonds `(x, i)` whose lower endpoint
`x` lies in `A`, of the product of the increments of `u` and `v` along the bond:
`bondForm ω A u v = ∑_{x ∈ A} ∑_i [ω (x, i)] (u x - u (x + eᵢ)) (v x - v (x + eᵢ))`.
The *energy* of `u` is `energy ω A u = bondForm ω A u u`.

The basic identity relating the energy to the graph Laplacian is *summation by parts*: if `v`
vanishes off `A`, and the lower endpoint of every open bond whose upper endpoint lies in the
support of `v` belongs to `A`, then `∑_{x ∈ A} v x · laplacian ω h x = bondForm ω A v h`.
From it follows the *Dirichlet principle*: a function harmonic on `D ⊆ A` has no more energy
than any function with the same values off `D`.

We also record the product rule for the Laplacian, a Cauchy–Schwarz inequality for the bond
form, and a bound on the number of sites of a ball of the infinite cluster.

## Main definitions

* `bondForm ω A u v`: the bond form of `u` and `v` over the open bonds with lower endpoint in
  `A`.
* `energy ω A u`: the Dirichlet energy of `u` over the open bonds with lower endpoint in `A`.
* `bondProduct ω u v x`: the sum, over the open bonds at `x`, of the products of the increments
  of `u` and `v` along the bond.

## Main results

* `bondForm_comm`, `energy_nonneg`, `energy_mono`, `energy_add`: elementary properties.
* `sum_comp_sub_eq_sum`: reindexing a sum by a translation.
* `sum_mul_laplacian_eq_bondForm`: summation by parts.
* `energy_le_of_laplacian_eq_zero`: the Dirichlet principle.
* `energy_le_of_abs_sub_le`: the energy of a function with bounded increments.
* `sum_abs_mul_abs_le_sqrt_mul_sqrt`: the Cauchy–Schwarz inequality for the bond form.
* `laplacian_mul_apply`, `sum_abs_bondProduct_le`: the product rule for the Laplacian, and a
  bound on the error term.
* `clusterBall_mono`, `mem_clusterBall_of_openAdj`: the balls of the infinite cluster increase
  with the radius, and the open neighbours of a ball of radius `r` lie in the ball of radius
  `r + 1`.
* `card_clusterBall_le`: a ball of radius `r` of the infinite cluster has at most `(2 r + 3)^d`
  sites.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

/-! ### Balls of the infinite cluster -/

/-- The balls of the infinite cluster increase with the radius. -/
theorem clusterBall_mono (z : Site d) {r r' : ℝ} (h : r ≤ r') :
    clusterBall ω z r ⊆ clusterBall ω z r' := fun _ hx =>
  mem_clusterBall.2 ⟨(mem_clusterBall.1 hx).1, (mem_clusterBall.1 hx).2.trans_le h⟩

/-- An open neighbour of a site of `clusterBall ω z r` lies in `clusterBall ω z (r + 1)`. -/
theorem mem_clusterBall_of_openAdj {z x y : Site d} {r : ℝ} (hx : x ∈ clusterBall ω z r)
    (hxy : OpenAdj ω x y) : y ∈ clusterBall ω z (r + 1) := by
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  refine mem_clusterBall.2 ⟨mem_infiniteCluster_of_openAdj hxV hxy, ?_⟩
  have h₁ := dist_triangle (toEuclidean y) (toEuclidean x) (toEuclidean z)
  have h₂ := hxy.symm.dist_toEuclidean
  linarith

/-- A ball of radius `r ≥ 0` of the infinite cluster has at most `(2 r + 3)^d` sites. -/
theorem card_clusterBall_le (z : Site d) {r : ℝ} (hr : 0 ≤ r) :
    ((clusterBall ω z r).card : ℝ) ≤ (2 * r + 3) ^ d :=
  card_le_of_forall_dist_le z hr fun y hy => by
    rw [dist_comm]
    exact (mem_clusterBall.1 hy).2.le

/-! ### The bond form and the energy -/

/-- The bond form of `u` and `v` over the open bonds with lower endpoint in `A`:
`∑_{x ∈ A} ∑_i [ω (x, i)] (u x - u (x + eᵢ)) (v x - v (x + eᵢ))`. -/
noncomputable def bondForm (ω : Config d) (A : Finset (Site d)) (u v : Site d → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ i : Fin d,
    if ω (x, i) then (u x - u (x + unitVec i)) * (v x - v (x + unitVec i)) else 0

/-- The Dirichlet energy of `u` over the open bonds with lower endpoint in `A`:
`∑_{x ∈ A} ∑_i [ω (x, i)] (u x - u (x + eᵢ))^2`. -/
noncomputable def energy (ω : Config d) (A : Finset (Site d)) (u : Site d → ℝ) : ℝ :=
  bondForm ω A u u

/-- The bond form is symmetric. -/
theorem bondForm_comm (A : Finset (Site d)) (u v : Site d → ℝ) :
    bondForm ω A u v = bondForm ω A v u := by
  unfold bondForm
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private theorem ite_mul_self_nonneg (p : Prop) [Decidable p] (a : ℝ) :
    0 ≤ if p then a * a else 0 := by
  split_ifs
  · exact mul_self_nonneg a
  · exact le_rfl

/-- The energy is nonnegative. -/
theorem energy_nonneg (A : Finset (Site d)) (u : Site d → ℝ) : 0 ≤ energy ω A u := by
  unfold energy bondForm
  exact sum_nonneg fun x _ => sum_nonneg fun i _ => ite_mul_self_nonneg _ _

/-- The energy increases with the set of lower endpoints of the bonds. -/
theorem energy_mono {A A' : Finset (Site d)} (h : A ⊆ A') (u : Site d → ℝ) :
    energy ω A u ≤ energy ω A' u := by
  unfold energy bondForm
  exact sum_le_sum_of_subset_of_nonneg h fun x _ _ =>
    sum_nonneg fun i _ => ite_mul_self_nonneg _ _

/-- The energy is a quadratic form, with polar form the bond form. -/
theorem energy_add (A : Finset (Site d)) (u w : Site d → ℝ) :
    energy ω A (fun x => u x + w x) = energy ω A u + 2 * bondForm ω A u w + energy ω A w := by
  unfold energy bondForm
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-! ### Summation by parts -/

/-- Reindexing by a translation: if `F` vanishes except at sites `y` with `y ∈ A` and
`y + e ∈ A`, then `∑_{x ∈ A} F (x - e) = ∑_{y ∈ A} F y`. -/
theorem sum_comp_sub_eq_sum {A : Finset (Site d)} {F : Site d → ℝ} {e : Site d}
    (hF : ∀ y, F y ≠ 0 → y ∈ A ∧ y + e ∈ A) : ∑ x ∈ A, F (x - e) = ∑ y ∈ A, F y := by
  refine sum_bij_ne_zero (fun x _ _ => x - e) (fun x _ hx => (hF _ hx).1)
    (fun _ _ _ _ _ _ h => sub_left_inj.1 h) (fun y _ hy => ⟨y + e, (hF y hy).2, ?_, ?_⟩)
    (fun _ _ _ => rfl)
  · rwa [add_sub_cancel_right]
  · exact add_sub_cancel_right y e

/-- **Summation by parts.** Let `v` vanish off `A`, and let the lower endpoint of every open bond
whose upper endpoint is in the support of `v` belong to `A`. Then
`∑_{x ∈ A} v x · laplacian ω h x = bondForm ω A v h`. -/
theorem sum_mul_laplacian_eq_bondForm {A : Finset (Site d)} {v : Site d → ℝ}
    (hv : ∀ x ∉ A, v x = 0)
    (hA : ∀ x i, ω (x, i) = true → v (x + unitVec i) ≠ 0 → x ∈ A) (h : Site d → ℝ) :
    ∑ x ∈ A, v x * laplacian ω h x = bondForm ω A v h := by
  -- The terms of the bonds `(x - eᵢ, i)` are reindexed as terms of the bonds `(x, i)`.
  have hback : ∀ i : Fin d,
      ∑ x ∈ A, v x * (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0) =
        ∑ x ∈ A, (if ω (x, i) then -(v (x + unitVec i) * (h x - h (x + unitVec i))) else 0) := by
    intro i
    refine Eq.trans ?_ (sum_comp_sub_eq_sum (A := A) (e := unitVec i)
      (F := fun y => if ω (y, i) then -(v (y + unitVec i) * (h y - h (y + unitVec i))) else 0)
      ?_)
    · refine sum_congr rfl fun x _ => ?_
      simp only [sub_add_cancel]
      split_ifs <;> ring
    · intro y hy
      split_ifs at hy with hω
      · have hvy : v (y + unitVec i) ≠ 0 := fun h0 => hy (by rw [h0, zero_mul, neg_zero])
        exact ⟨hA y i hω hvy, by_contra fun hn => hvy (hv _ hn)⟩
      · exact (hy rfl).elim
  unfold laplacian bondForm
  simp only [mul_sum, mul_add]
  rw [sum_comm, sum_comm (s := A) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, hback i, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- **Dirichlet principle.** Let `D ⊆ A`, such that the lower endpoint of every open bond with
upper endpoint in `D` belongs to `A`. If `u` is harmonic on `D` and `v = u` off `D`, then `u`
has no more energy than `v` over the bonds with lower endpoint in `A`. -/
theorem energy_le_of_laplacian_eq_zero {A D : Finset (Site d)} {u v : Site d → ℝ}
    (hDA : D ⊆ A) (hA : ∀ x i, ω (x, i) = true → x + unitVec i ∈ D → x ∈ A)
    (hu : ∀ x ∈ D, laplacian ω u x = 0) (huv : ∀ x ∉ D, v x = u x) :
    energy ω A u ≤ energy ω A v := by
  obtain ⟨w, hw⟩ : ∃ w : Site d → ℝ, w = fun x => v x - u x := ⟨_, rfl⟩
  have hwD : ∀ x ∉ D, w x = 0 := fun x hx => by simp only [hw, huv x hx, sub_self]
  have hB : bondForm ω A u w = 0 := by
    rw [bondForm_comm, ← sum_mul_laplacian_eq_bondForm (fun x hx => hwD x fun h => hx (hDA h))
      (fun x i hω hx => hA x i hω (by_contra fun h => hx (hwD _ h)))]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ D
    · rw [hu x hx, mul_zero]
    · rw [hwD x hx, zero_mul]
  have hv : v = fun x => u x + w x := by
    funext x
    simp only [hw, add_sub_cancel]
  rw [hv, energy_add, hB, mul_zero, add_zero]
  linarith [energy_nonneg (ω := ω) A w]

/-- A function whose increments along the open bonds with lower endpoint in `A` are at most `L`
has energy at most `d |A| L^2`. -/
theorem energy_le_of_abs_sub_le {A : Finset (Site d)} {u : Site d → ℝ} {L : ℝ}
    (h : ∀ x ∈ A, ∀ i, ω (x, i) = true → |u x - u (x + unitVec i)| ≤ L) :
    energy ω A u ≤ d * A.card * L ^ 2 := by
  unfold energy bondForm
  have key : ∀ x ∈ A, ∀ i : Fin d,
      (if ω (x, i) then (u x - u (x + unitVec i)) * (u x - u (x + unitVec i)) else 0) ≤
        L ^ 2 := by
    intro x hx i
    split_ifs with hω
    · rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h x hx i hω) 2
    · positivity
  calc _ ≤ ∑ x ∈ A, ∑ _i : Fin d, L ^ 2 :=
        sum_le_sum fun x hx => sum_le_sum fun i _ => key x hx i
    _ = d * A.card * L ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- **Cauchy–Schwarz inequality** for the bond form. -/
theorem sum_abs_mul_abs_le_sqrt_mul_sqrt (A : Finset (Site d)) (u v : Site d → ℝ) :
    ∑ x ∈ A, ∑ i : Fin d,
        (if ω (x, i) then |u x - u (x + unitVec i)| * |v x - v (x + unitVec i)| else 0) ≤
      √(energy ω A u) * √(energy ω A v) := by
  -- The absolute increment of a function along an open bond, and `0` along a closed bond.
  let f : (Site d → ℝ) → Bond d → ℝ := fun g b =>
    if ω b then |g b.1 - g (b.1 + unitVec b.2)| else 0
  have h₁ : ∑ x ∈ A, ∑ i : Fin d,
      (if ω (x, i) then |u x - u (x + unitVec i)| * |v x - v (x + unitVec i)| else 0) =
        ∑ b ∈ A ×ˢ univ, f u b * f v b := by
    rw [sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    simp only [f]
    split_ifs <;> simp
  have h₂ : ∀ g : Site d → ℝ, energy ω A g = ∑ b ∈ A ×ˢ univ, f g b ^ 2 := by
    intro g
    rw [sum_product]
    unfold energy bondForm
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    simp only [f]
    split_ifs <;> simp [sq]
  rw [h₁, h₂, h₂]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-! ### The product rule -/

/-- The sum, over the open bonds at `x`, of the product of the increments of `u` and `v` along
the bond. -/
noncomputable def bondProduct (ω : Config d) (u v : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ i : Fin d,
    ((if ω (x, i) then (u x - u (x + unitVec i)) * (v x - v (x + unitVec i)) else 0) +
      (if ω (x - unitVec i, i) then (u x - u (x - unitVec i)) * (v x - v (x - unitVec i))
        else 0))

/-- **Product rule** for the Laplacian:
`laplacian ω (u v) x = u x · laplacian ω v x + v x · laplacian ω u x - bondProduct ω u v x`. -/
theorem laplacian_mul_apply (u v : Site d → ℝ) (x : Site d) :
    laplacian ω (fun y => u y * v y) x =
      u x * laplacian ω v x + v x * laplacian ω u x - bondProduct ω u v x := by
  unfold laplacian bondProduct
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- Let every open bond along which `u` varies have both endpoints in `A`. Then the error terms
of the product rule satisfy `∑_{x ∈ A} |bondProduct ω u v x| ≤ 2 ∑ |Δu| |Δv|`, the last sum
running over the open bonds with lower endpoint in `A`. -/
theorem sum_abs_bondProduct_le {A : Finset (Site d)} {u v : Site d → ℝ}
    (hA : ∀ x i, ω (x, i) = true → u x ≠ u (x + unitVec i) → x ∈ A ∧ x + unitVec i ∈ A) :
    ∑ x ∈ A, |bondProduct ω u v x| ≤
      2 * ∑ x ∈ A, ∑ i : Fin d,
        (if ω (x, i) then |u x - u (x + unitVec i)| * |v x - v (x + unitVec i)| else 0) := by
  set P : Fin d → Site d → ℝ := fun i x =>
    if ω (x, i) then |u x - u (x + unitVec i)| * |v x - v (x + unitVec i)| else 0 with hP
  have hpt : ∀ x, |bondProduct ω u v x| ≤ ∑ i, (P i x + P i (x - unitVec i)) := by
    intro x
    unfold bondProduct
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_add_le _ _).trans (add_le_add ?_ ?_))
    · simp only [hP]
      split_ifs <;> simp [abs_mul]
    · simp only [hP, sub_add_cancel]
      split_ifs <;> simp [abs_mul, abs_sub_comm]
  have hback : ∀ i, ∑ x ∈ A, P i (x - unitVec i) = ∑ x ∈ A, P i x := fun i =>
    sum_comp_sub_eq_sum fun y hy => by
      simp only [hP] at hy
      split_ifs at hy with hω
      · refine hA y i hω fun heq => hy ?_
        rw [heq, sub_self, abs_zero, zero_mul]
      · exact (hy rfl).elim
  calc ∑ x ∈ A, |bondProduct ω u v x| ≤ ∑ x ∈ A, ∑ i, (P i x + P i (x - unitVec i)) :=
        sum_le_sum fun x _ => hpt x
    _ = 2 * ∑ x ∈ A, ∑ i, P i x := by
      rw [sum_comm, sum_comm (s := A) (t := univ), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_add_distrib, hback i, two_mul]

end SandpileBall
