import SandpilePercolationBall.Zd.Basic
import SandpilePercolationBall.Main.Statement
import RandomSandpile.Periodic.Lattice
import RandomSandpile.Periodic.LeastAction

/-!
# The sandpile on `ℤ^d` as a sandpile on a periodic digraph

With all bonds open, `ℤ^d` is the periodic digraph `PeriodicGraph.lattice d` of
Random-Abelian-Sandpile, with one vertex type and the arrows `±eᵢ`. A function `q` on `ℤ^d` is the
function `x ↦ q x.1` on its vertices. The incoming Laplacian of `lattice d` is minus
`laplacian (allOpen d)`, so a toppling has the same effect on both, and an odometer function of
`allOpen d` is an odometer function of `lattice d`. At the scaled position of a site, the rescaled
odometer of `lattice d` is `R⁻² u(x)`.

## Main results

* `lattice_laplacian_comp_fst`: the two Laplacians.
* `isOdometer_lattice`: an odometer function of `allOpen d` is one of `lattice d`.
* `rescaledOdometer_scaledPosition`: the rescaled odometer at the scaled position of a site.
-/

namespace SandpileBall

open RandomSandpile RandomSandpile.PeriodicGraph

variable {d : ℕ}

/-- The incoming Laplacian of `lattice d` is minus `laplacian (allOpen d)`. -/
theorem lattice_laplacian_comp_fst {M : Type*} [AddCommGroup M] (q : Site d × Unit → M)
    (k : Site d) :
    (lattice d).laplacian q (k, ()) = -laplacian (allOpen d) (fun y => q (y, ())) k := by
  rw [lattice_laplacian, laplacian_allOpen, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [unitVec]
  abel

/-- A toppling has the same effect on `allOpen d` and on `lattice d`. -/
theorem lattice_fire_comp_fst (x : Site d) (η : Site d → ℤ) :
    (lattice d).fire (x, ()) (fun y => η y.1) = fun y => fire (allOpen d) x η y.1 := by
  rw [PeriodicGraph.fire_eq (G := lattice d) (lattice_isBalanced d)]
  funext ⟨k, ⟨⟩⟩
  rw [Pi.add_apply, lattice_laplacian_comp_fst]
  simp [fire, sub_eq_add_neg]

/-- A legal toppling sequence of `allOpen d` is one of `lattice d`. -/
theorem lattice_isLegalSequence {η : Site d → ℤ} {xs : List (Site d)}
    (h : IsLegalSequence (allOpen d) η xs) :
    (lattice d).IsLegalSequence (fun y => η y.1) (xs.map fun x => (x, ())) := by
  induction xs generalizing η with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := h
    refine ⟨?_, ?_⟩
    · have := hx.2
      rw [degree_allOpen] at this
      change ((lattice d).outDeg () : ℤ) ≤ η x
      rw [lattice_outDeg]
      exact_mod_cast this
    · rw [lattice_fire_comp_fst]
      exact ih hxs

/-- The topplings of a list counted at a vertex of `lattice d`. -/
theorem count_map_lattice (xs : List (Site d)) (y : Site d × Unit) :
    (xs.map fun x => (x, ())).count y = xs.count y.1 := by
  obtain ⟨y, ⟨⟩⟩ := y
  exact List.count_map_of_injective xs (fun x : Site d => (x, ()))
    (fun a b h => congrArg Prod.fst h) y

/-- An odometer function of `allOpen d` is an odometer function of `lattice d`. -/
theorem isOdometer_lattice (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) :
    (lattice d).IsOdometer (0, ()) n (fun x => u x.1) := by
  obtain ⟨xs, hleg, hst, rfl⟩ := hu
  have hpm : PeriodicGraph.pointMass ((0 : Site d), ()) n =
      fun y => SandpileBall.pointMass (0 : Site d) n y.1 := by
    funext ⟨y, ⟨⟩⟩
    simp [PeriodicGraph.pointMass, SandpileBall.pointMass]
  refine ⟨xs.map fun x => (x, ()), ?_, ?_, ?_⟩
  · rw [hpm]
    exact lattice_isLegalSequence hleg
  · rw [PeriodicGraph.fireList_eq (G := lattice d) (lattice_isBalanced d)]
    rintro ⟨k, ⟨⟩⟩
    have := hst k (by rw [infiniteCluster_allOpen hd]; trivial)
    rw [degree_allOpen] at this
    rw [Pi.add_apply, lattice_laplacian_comp_fst, hpm]
    simpa [count_map_lattice, firingCount, sub_eq_add_neg] using this
  · funext y
    rw [count_map_lattice]
    rfl

/-- The lattice point closest to the image of a site is the site. -/
theorem nearestSite_toEuclidean (x : Site d) : nearestSite (toEuclidean x) = x := by
  funext l
  rw [nearestSite, toEuclidean_apply, Int.ceil_eq_iff]
  constructor <;> linarith

/-- At the scaled position of a site, the rescaled odometer of `lattice d` is `R⁻² u(x)`. -/
theorem rescaledOdometer_scaledPosition {n : ℕ} (hn : 1 ≤ n) (u : Site d → ℕ) (x : Site d) :
    rescaledOdometer (fun y : Site d × Unit => u y.1) (rootScale d n) () (scaledPosition d 0 n x) =
      (u x : ℝ) / scale d n ^ 2 := by
  have hR : scale d n ≠ 0 := by
    unfold scale
    exact (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  have hRS : rootScale d n = scale d n := rfl
  rw [rescaledOdometer, hRS, scaledPosition, smul_smul, mul_inv_cancel₀ hR, one_smul]
  have h0 : toEuclidean (0 : Site d) = 0 := by
    ext i
    simp
  rw [h0, sub_zero, nearestSite_toEuclidean]

end SandpileBall
