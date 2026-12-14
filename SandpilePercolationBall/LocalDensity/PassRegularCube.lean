import SandpilePercolationBall.LocalDensity.ReachSites
import SandpilePercolationBall.Percolation.Connectivity
import SandpilePercolationBall.Percolation.BondSupplyBypass
import SandpilePercolationBall.Green.NearSource

/-!
# Pre-good cubes: components and bypasses

Two consequences of a pre-good cube `Q_n(c)` (Dario–Gu, Definition 2.1) for the regularity of the
passing layers (Section 6 of the proof):

* *the component of the center*: if `c` lies in the infinite cluster `V`, every site of `V` in
  the cube `Q_{n/4}(c)` is joined to `c` inside `Q_n(c)` (`IsPreGoodCube.mem_reachSites`), since
  both lie in the crossing cluster of the cube;
* *bypasses*: let `j = (x, i)` be an open bond of `V` with a bypass (of any length), and let the
  cube `Q_ρ(x)`, `ρ ≥ 2`, be pre-good after closing `j`. The bypass keeps the infinite cluster,
  so both endpoints of `j` lie in the infinite cluster of the closed configuration, hence in the
  crossing cluster of the cube; they are joined in the cube by a simple open path, of length at
  most the number `(2ρ + 1)^d` of sites of the cube
  (`exists_walk_closeBond_length_le_of_isPreGoodCube`).

## Main statements

* `exists_walk_length_le_of_reachable`: a path inside a cube has length at most its size.
* `IsPreGoodCube.mem_reachSites`: the component of the center.
* `exists_walk_closeBond_length_le_of_isPreGoodCube`: bypasses inside a pre-good cube.
-/

open Finset

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-- The cube of center `z` and size `r` has `(2r + 1)^d` sites. -/
private lemma card_boxFinsetAt_passRegular (z : Site d) (r : ℕ) :
    #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- **Paths in a cube.** Two sites joined by an open path inside the cube `Q_n(c)`, the first in
the cube, are joined inside it by an open walk of length at most `(2n + 1)^d`. -/
theorem exists_walk_length_le_of_reachable {c x y : Site d} {n : ℕ}
    (hx : x ∈ latticeCube c n) (h : (openGraphIn ω (latticeCube c n)).Reachable x y) :
    ∃ q : (openGraphIn ω (latticeCube c n)).Walk x y, q.length ≤ (2 * n + 1) ^ d := by
  classical
  obtain ⟨q⟩ := h
  refine ⟨q.bypass, ?_⟩
  have hpath := q.bypass_isPath
  have hsub : q.bypass.support.toFinset ⊆ boxFinsetAt c n := fun v hv =>
    mem_boxFinsetAt.2 (mem_of_mem_support_openGraphIn _ hx v (List.mem_toFinset.1 hv))
  have hcard := card_le_card hsub
  rw [List.toFinset_card_of_nodup hpath.support_nodup, SimpleGraph.Walk.length_support,
    card_boxFinsetAt_passRegular] at hcard
  omega

/-- **The component of the center of a pre-good cube.** If the cube `Q_n(c)` is pre-good and `c`
lies in the infinite cluster, every site of the infinite cluster in `Q_{n/4}(c)` is joined to `c`
inside `Q_n(c)`. -/
theorem IsPreGoodCube.mem_reachSites {c y : Site d} {n : ℕ} (h : IsPreGoodCube ω c n)
    (hc : c ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω) (hyc : y ∈ latticeCube c (n / 4)) :
    y ∈ reachSites ω c n {c} := by
  have hyn : ∀ k, 10 * |y k - c k| ≤ 9 * (n : ℤ) := fun k => by
    have := hyc k
    omega
  refine SandpileBall.mem_reachSites.2
    ⟨fun k => by have := hyn k; omega, c, mem_singleton_self c, ?_⟩
  exact reachable_of_mem_infiniteCluster_of_isPreGoodCube h hc hy
    (fun k => by rw [sub_self, abs_zero, mul_zero]; positivity) hyn

/-- **Bypasses inside a pre-good cube.** Let `j = (x, i)` be an open bond with `x` in the
infinite cluster and with a bypass, and let the cube `Q_ρ(x)`, `ρ ≥ 2`, be pre-good once `j` is
closed. Then, with `j` closed, `x` and `x + eᵢ` are joined inside `Q_ρ(x)` by an open walk of
length at most `(2ρ + 1)^d`. -/
theorem exists_walk_closeBond_length_le_of_isPreGoodCube {j : Bond d} {B ρ : ℕ}
    (hj : ω j = true) (hx : j.1 ∈ infiniteCluster ω) (hB : HasBypass ω j B) (hρ : 2 ≤ ρ)
    (hgood : IsPreGoodCube (closeBond j ω) j.1 ρ) :
    ∃ c : (openGraphIn (closeBond j ω) (latticeCube j.1 ρ)).Walk j.1 (j.1 + unitVec j.2),
      c.length ≤ (2 * ρ + 1) ^ d := by
  have hV : infiniteCluster (closeBond j ω) = infiniteCluster ω := infiniteCluster_update_false hB
  have hy : j.1 + unitVec j.2 ∈ infiniteCluster ω :=
    mem_infiniteCluster_of_openAdj hx ⟨j.2, Or.inl ⟨rfl, hj⟩⟩
  have hy₁ : j.1 + unitVec j.2 ∈ latticeCube j.1 1 :=
    add_unitVec_mem_latticeCube (center_mem_latticeCube j.1 0) j.2
  have hreach := reachable_of_mem_infiniteCluster_of_isPreGoodCube hgood (hV ▸ hx) (hV ▸ hy)
    (fun k => by rw [sub_self, abs_zero, mul_zero]; positivity)
    (fun k => by have := hy₁ k; push_cast at this; omega)
  exact exists_walk_length_le_of_reachable (center_mem_latticeCube j.1 ρ) hreach

end SandpileBall
