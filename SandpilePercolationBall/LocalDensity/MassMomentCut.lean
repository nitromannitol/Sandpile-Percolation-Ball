import SandpilePercolationBall.LocalDensity.MassMomentDeterminant
import SandpilePercolationBall.LocalDensity.Interface

/-!
# The cut identity

Let `A` be a finite set of sites. The *cut edges* of `A` are the ordered pairs `(x, y)` of open
neighbours with `x ∈ A` and `y ∉ A`. Summing over `x ∈ A` the total flux `∑_{y ∼ x} J(x, y)` of an
antisymmetric function `J` of ordered pairs, the contributions of the open bonds inside `A` cancel,
and only the flux through the cut edges remains (`sum_sum_neighbour_eq_sum_cutEdges`).

Applied to `J(x, y) = Φ(x)(u(x) - u(y)) - u(x)(Φ(x) - Φ(y))`, whose total flux out of `x` is
`Φ(x) L u(x) - u(x) L Φ(x)`, this is Green's second identity on `A`. If `L u = f` and `L Φ = 0` on
`A`, and `f` is neutral on `A`, then for all constants `a`, `c`,
```
  ∑_{x ∈ A} f(x) Φ(x)
    = ∑_{(x, y) cut edge of A} [(u(x) - u(y))(Φ(x) - c) - (u(x) - a)(Φ(x) - Φ(y))].
```
The constants are free since `∑_{cut} (u(x) - u(y)) = ∑_A L u = ∑_A f = 0` and
`∑_{cut} (Φ(x) - Φ(y)) = ∑_A L Φ = 0`. For `A = V ∩ Q_n(z)` the cut edges are the open bonds
from `V ∩ Q_n(z)` to the complement of `Q_n(z)` (`mem_cutEdges_cubeSites`).

## Main definitions

* `cutEdges ω A`: the cut edges of `A`.

## Main statements

* `mem_cutEdges`, `sum_cutEdges`, `card_cutEdges_le`: description of the cut edges, sums over
  them, and their number, at most `2 d #A`.
* `sum_sum_neighbour_eq_sum_cutEdges`: the divergence identity.
* `mul_laplacian_sub_mul_laplacian`: the total flux of `Φ(x)(u(x) - u(y)) - u(x)(Φ(x) - Φ(y))`.
* `sum_laplacian_eq_sum_cutEdges`: the flux identity `∑_A L u = ∑_{cut} (u(x) - u(y))`.
* `sum_mul_eq_sum_cutEdges`: the cut identity on a finite set.
* `mem_cutEdges_cubeSites`, `sum_mul_eq_sum_cutEdges_cubeSites`: the cut identity on
  `V ∩ Q_n(z)`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

/-! ### Cut edges -/

section CutEdges

/-- The neighbour across an open bond is an open neighbour, and conversely. -/
theorem openAdj_neighbour_iff {x : Site d} {p : Fin d × Bool} :
    OpenAdj ω x (neighbour x p) ↔ ω (neighbourBond x p) = true := by
  refine ⟨fun h => ?_, openAdj_neighbour⟩
  obtain ⟨q, hq, hqp⟩ := exists_neighbour_of_openAdj h
  rwa [← neighbour_injective x hqp]

/-- A site and one of its neighbours determine the direction. -/
theorem injective_prodMk_neighbour :
    Function.Injective fun q : Site d × (Fin d × Bool) => (q.1, neighbour q.1 q.2) := by
  rintro ⟨x, p⟩ ⟨x', p'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [neighbour_injective x h]

open Classical in
/-- The cut edges of a finite set `A`: the ordered pairs `(x, y)` of open neighbours with `x ∈ A`
and `y ∉ A`. -/
noncomputable def cutEdges (ω : Config d) (A : Finset (Site d)) : Finset (Site d × Site d) :=
  ((A ×ˢ (univ : Finset (Fin d × Bool))).image fun q => (q.1, neighbour q.1 q.2)).filter
    fun e => e.2 ∉ A ∧ OpenAdj ω e.1 e.2

variable {A : Finset (Site d)}

theorem mem_cutEdges {e : Site d × Site d} :
    e ∈ cutEdges ω A ↔ e.1 ∈ A ∧ e.2 ∉ A ∧ OpenAdj ω e.1 e.2 := by
  classical
  unfold cutEdges
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, h⟩
    exact ⟨(mem_product.1 hq).1, h⟩
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨p, -, hp⟩ := exists_neighbour_of_openAdj h₃
    exact ⟨⟨(e.1, p), mem_product.2 ⟨h₁, mem_univ p⟩, Prod.ext rfl hp⟩, h₂, h₃⟩

/-- A sum over the cut edges of `A`, as a sum over the sites `x ∈ A` and the directions `p` of
the open bonds leaving `A`. -/
theorem sum_cutEdges {M : Type*} [AddCommMonoid M] (A : Finset (Site d))
    (F : Site d → Site d → M) :
    ∑ e ∈ cutEdges ω A, F e.1 e.2 = ∑ x ∈ A, ∑ p : Fin d × Bool,
      if ω (neighbourBond x p) = true ∧ neighbour x p ∉ A then F x (neighbour x p) else 0 := by
  classical
  unfold cutEdges
  rw [sum_filter, sum_image injective_prodMk_neighbour.injOn, sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
  by_cases h₁ : ω (neighbourBond x p) = true <;> by_cases h₂ : neighbour x p ∈ A <;>
    simp [h₁, h₂, openAdj_neighbour_iff]

/-- A finite set `A` has at most `2 d #A` cut edges. -/
theorem card_cutEdges_le (ω : Config d) (A : Finset (Site d)) :
    (cutEdges ω A).card ≤ 2 * d * A.card := by
  classical
  unfold cutEdges
  refine (card_filter_le _ _).trans ((card_image_le).trans ?_)
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact le_of_eq (by ring)

end CutEdges

/-! ### The divergence identity -/

section Divergence

/-- **Divergence identity.** Let `J` be an antisymmetric function of ordered pairs of sites. The
sum over `x ∈ A` of the total flux `∑_{y ∼ x} J x y` out of `x` is the flux `∑ J x y` through the
cut edges `(x, y)` of `A`: the contributions of the open bonds with both endpoints in `A` cancel
in pairs. -/
theorem sum_sum_neighbour_eq_sum_cutEdges {G : Type*} [AddCommGroup G] (A : Finset (Site d))
    {J : Site d → Site d → G} (hJ : ∀ x y, J y x = -J x y) :
    ∑ x ∈ A, ∑ p : Fin d × Bool, (if ω (neighbourBond x p) then J x (neighbour x p) else 0) =
      ∑ e ∈ cutEdges ω A, J e.1 e.2 := by
  classical
  rw [sum_cutEdges]
  have hsplit : ∀ x (p : Fin d × Bool),
      (if ω (neighbourBond x p) then J x (neighbour x p) else 0) =
        (if ω (neighbourBond x p) = true ∧ neighbour x p ∉ A then J x (neighbour x p) else 0) +
          (if ω (neighbourBond x p) = true ∧ neighbour x p ∈ A then J x (neighbour x p)
            else 0) := by
    intro x p
    by_cases h₁ : ω (neighbourBond x p) = true <;> by_cases h₂ : neighbour x p ∈ A <;>
      simp [h₁, h₂]
  simp only [hsplit, sum_add_distrib]
  rw [add_eq_left]
  -- The bonds inside `A` cancel in pairs: `(x, (i, s)) ↦ (neighbour x (i, s), (i, !s))`.
  rw [← sum_product' (f := fun x (p : Fin d × Bool) =>
    if ω (neighbourBond x p) = true ∧ neighbour x p ∈ A then J x (neighbour x p) else 0),
    ← sum_filter (fun q : Site d × (Fin d × Bool) =>
      ω (neighbourBond q.1 q.2) = true ∧ neighbour q.1 q.2 ∈ A)
      (fun q => J q.1 (neighbour q.1 q.2))]
  refine sum_involution (fun q _ => (neighbour q.1 q.2, (q.2.1, !q.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨x, i, s⟩ -
    simp only [neighbour_neighbour_not]
    rw [hJ x, add_neg_cancel]
  · rintro ⟨x, i, s⟩ - -
    simp only [ne_eq, Prod.mk.injEq, Bool.not_ne_self, and_false, not_false_eq_true]
  · rintro ⟨x, i, s⟩ hq
    simp only [mem_filter, mem_product, mem_univ, and_true] at hq ⊢
    rw [neighbour_neighbour_not, neighbourBond_neighbour_not]
    exact ⟨hq.2.2, hq.2.1, hq.1⟩
  · rintro ⟨x, i, s⟩ -
    simp only [neighbour_neighbour_not, Bool.not_not]

/-- The total flux of `Φ(x)(u(x) - u(y)) - u(x)(Φ(x) - Φ(y))` out of `x` is
`Φ(x) L u(x) - u(x) L Φ(x)`. -/
theorem mul_laplacian_sub_mul_laplacian (ω : Config d) (u Φ : Site d → ℝ) (x : Site d) :
    Φ x * laplacian ω u x - u x * laplacian ω Φ x = ∑ p : Fin d × Bool,
      if ω (neighbourBond x p) then
        Φ x * (u x - u (neighbour x p)) - u x * (Φ x - Φ (neighbour x p)) else 0 := by
  rw [laplacian_eq_sum_neighbour, laplacian_eq_sum_neighbour, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- **Flux identity.** The sum of the Laplacian over a finite set `A` is the flux
`∑ (u(x) - u(y))` through the cut edges `(x, y)` of `A`. -/
theorem sum_laplacian_eq_sum_cutEdges {G : Type*} [AddCommGroup G] (A : Finset (Site d))
    (u : Site d → G) :
    ∑ x ∈ A, laplacian ω u x = ∑ e ∈ cutEdges ω A, (u e.1 - u e.2) := by
  rw [← sum_sum_neighbour_eq_sum_cutEdges A (J := fun x y => u x - u y)
    fun x y => (neg_sub _ _).symm]
  exact sum_congr rfl fun x _ => laplacian_eq_sum_neighbour ω u x

end Divergence

/-! ### The cut identity -/

section Cut

/-- **Cut identity.** Let `A` be a finite set of sites, `L u = f` and `L Φ = 0` on `A`, with `f`
neutral on `A`. Then for all constants `a` and `c`,
`∑_{x ∈ A} f(x) Φ(x) = ∑_{(x, y)} [(u(x) - u(y))(Φ(x) - c) - (u(x) - a)(Φ(x) - Φ(y))]`, the sum
running over the cut edges `(x, y)` of `A`: the open bonds with `x ∈ A` and `y ∉ A`. -/
theorem sum_mul_eq_sum_cutEdges {A : Finset (Site d)} {f u Φ : Site d → ℝ}
    (hu : ∀ x ∈ A, laplacian ω u x = f x) (hΦ : ∀ x ∈ A, laplacian ω Φ x = 0)
    (hf : ∑ x ∈ A, f x = 0) (a c : ℝ) :
    ∑ x ∈ A, f x * Φ x = ∑ e ∈ cutEdges ω A,
      ((u e.1 - u e.2) * (Φ e.1 - c) - (u e.1 - a) * (Φ e.1 - Φ e.2)) := by
  -- Green's second identity on `A`.
  have hgreen : ∑ x ∈ A, f x * Φ x =
      ∑ e ∈ cutEdges ω A, (Φ e.1 * (u e.1 - u e.2) - u e.1 * (Φ e.1 - Φ e.2)) := by
    rw [← sum_sum_neighbour_eq_sum_cutEdges A
      (J := fun x y => Φ x * (u x - u y) - u x * (Φ x - Φ y)) fun x y => by ring]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_laplacian_sub_mul_laplacian, hu x hx, hΦ x hx, mul_zero, sub_zero, mul_comm]
  have hU : ∑ e ∈ cutEdges ω A, (u e.1 - u e.2) = 0 := by
    rw [← sum_laplacian_eq_sum_cutEdges, ← hf]
    exact sum_congr rfl hu
  have hP : ∑ e ∈ cutEdges ω A, (Φ e.1 - Φ e.2) = 0 := by
    rw [← sum_laplacian_eq_sum_cutEdges]
    exact sum_eq_zero hΦ
  have hsplit : ∑ e ∈ cutEdges ω A,
      ((u e.1 - u e.2) * (Φ e.1 - c) - (u e.1 - a) * (Φ e.1 - Φ e.2)) =
      ∑ e ∈ cutEdges ω A, (Φ e.1 * (u e.1 - u e.2) - u e.1 * (Φ e.1 - Φ e.2)) -
        c * ∑ e ∈ cutEdges ω A, (u e.1 - u e.2) + a * ∑ e ∈ cutEdges ω A, (Φ e.1 - Φ e.2) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  rw [hsplit, hU, hP, hgreen]
  ring

/-- The cut edges of `V ∩ Q_n(z)` are the open bonds `(x, y)` with `x ∈ V ∩ Q_n(z)` and
`y ∉ Q_n(z)`: an open neighbour of a site of `V` lies in `V`. -/
theorem mem_cutEdges_cubeSites {z : Site d} {n : ℕ} {e : Site d × Site d} :
    e ∈ cutEdges ω (cubeSites ω z n) ↔
      e.1 ∈ cubeSites ω z n ∧ e.2 ∉ latticeCube z n ∧ OpenAdj ω e.1 e.2 := by
  rw [mem_cutEdges]
  refine and_congr_right fun h₁ => ⟨fun ⟨h₂, h₃⟩ => ⟨fun hQ => h₂ ?_, h₃⟩,
    fun ⟨h₂, h₃⟩ => ⟨fun hC => h₂ (mem_cubeSites.1 hC).1, h₃⟩⟩
  exact mem_cubeSites.2 ⟨hQ, mem_infiniteCluster_of_openAdj (mem_cubeSites.1 h₁).2 h₃⟩

/-- **Cut identity on cubes of the infinite cluster.** Let `L u = f` and `L Φ = 0` on
`V ∩ Q_n(z)`, with `f` neutral on `V ∩ Q_n(z)`. Then for all constants `a` and `c`,
`∑_{x ∈ V ∩ Q_n(z)} f(x) Φ(x)` is the sum of
`(u(x) - u(y))(Φ(x) - c) - (u(x) - a)(Φ(x) - Φ(y))` over the open bonds `(x, y)` with
`x ∈ V ∩ Q_n(z)` and `y ∉ Q_n(z)` (`mem_cutEdges_cubeSites`). -/
theorem sum_mul_eq_sum_cutEdges_cubeSites {z : Site d} {n : ℕ} {f u Φ : Site d → ℝ}
    (hu : ∀ x ∈ cubeSites ω z n, laplacian ω u x = f x)
    (hΦ : ∀ x ∈ cubeSites ω z n, laplacian ω Φ x = 0) (hf : ∑ x ∈ cubeSites ω z n, f x = 0)
    (a c : ℝ) :
    ∑ x ∈ cubeSites ω z n, f x * Φ x = ∑ e ∈ cutEdges ω (cubeSites ω z n),
      ((u e.1 - u e.2) * (Φ e.1 - c) - (u e.1 - a) * (Φ e.1 - Φ e.2)) :=
  sum_mul_eq_sum_cutEdges hu hΦ hf a c

end Cut

end SandpileBall
