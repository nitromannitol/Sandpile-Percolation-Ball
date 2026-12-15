import SandpilePercolationBall.Percolation.CancelFiniteEstimates
import SandpilePercolationBall.Percolation.CancelFiniteKilledPerturb

/-!
# The kernel of the Green function of a cluster ball on the bonds that may be changed

Fix `RevealData` and a finite set `D` of sites, with the kernel `K^D` of the Green function of `D`
with zero values on `∂D` (`killedKernel`) and the mixed kernel `K` of the reference.

* If the drops and kernels for `D` are within `e_U` of the ones for `V` at the bonds that may be
  changed, `e_U ≤ Diam^{-2d}` for `Diam = 2 √d D²`, and `Diam^{-d} ≤ ρ ≤ 1`, then
  `|K^D - K| ≤ ρ C` with the mesh kernel `C`, and a mesh bound `|K| ≤ P C` off the diagonal
  gives `|K^D| ≤ (P + 1) C` (`RevealData.killed_mesh_bounds`).
* If the cluster ball `D = V ∩ B_r(c)` contains the box `Q_{D² + 3 D}(o')` with margin `B + 1`,
  then `K^D q q ≥ 0` and `1 / (1 + B) ≤ 1 + K^D q q σ q` hold at every bond `q` that may be
  changed (`RevealData.killedKernel_bounds_of_dist`).
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-- If `f = ∑_{z ∈ Z} f_z`, then `∑_{y ∈ S} |f y| ≤ ∑_{z ∈ Z} ∑_{y ∈ S} |f_z y|`. -/
theorem sum_abs_le_sum_sum_abs_of_eq_sum {α β : Type*} {S : Finset α} {Zs : Finset β}
    {f : α → ℝ} {fz : β → α → ℝ} (hf : ∀ y, f y = ∑ z ∈ Zs, fz z y) :
    ∑ y ∈ S, |f y| ≤ ∑ z ∈ Zs, ∑ y ∈ S, |fz z y| :=
  calc ∑ y ∈ S, |f y| ≤ ∑ y ∈ S, ∑ z ∈ Zs, |fz z y| :=
        sum_le_sum fun y _ => by rw [hf y]; exact abs_sum_le_sum_abs _ _
    _ = ∑ z ∈ Zs, ∑ y ∈ S, |fz z y| := sum_comm

/-- The mesh kernel is at most `r^{-n}` between points at distance at least `r > 0`. -/
theorem meshKernel_le_inv_pow_of_le_dist {ι E : Type*} [PseudoMetricSpace E] {x : ι → E}
    {d₀ r : ℝ} {n : ℕ} {i j : ι} (hr : 0 < r) (h : r ≤ dist (x i) (x j)) :
    meshKernel x d₀ n i j ≤ (r ^ n)⁻¹ :=
  inv_anti₀ (pow_pos hr n) (pow_le_pow_left₀ hr.le (h.trans (le_max_right _ _)) n)

/-- **The kernel of `D` against the mesh kernel.** Let `v`, `u` be functions and `K^D` the kernel
of the Green function of a finite set `D`, with `|D_p v - D_p u| + |K^D p q - K p q| ≤ e_U` at all
bonds that may be changed, `|K p q| ≤ P C p q` for `p ≠ q`, `e_U ≤ Diam^{-d} Diam^{-d}` with
`Diam = 2 √d D²` and `Diam^{-d} ≤ ρ ≤ 1`. Then `|D_q v - D_q u| ≤ e_U`,
`|K^D p q - K p q| ≤ ρ C p q` and `|K^D p q| ≤ (P + 1) C p q` for `p ≠ q`. -/
theorem RevealData.killed_mesh_bounds (rd : RevealData d) {Dc : Finset (Site d)}
    {g : Site d → Site d → ℝ} {u v : Site d → ℝ} {eU P ρm : ℝ}
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2)
    (hk : ∀ p q : rd.unrevealed, |bondDiff v p - bondDiff u p| +
      |killedKernel rd.ω₀ Dc p q - mixedKernel g p q| ≤ eU)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (heU : eU ≤ ((2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ d)⁻¹ *
      ((2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ d)⁻¹)
    (hρm : ((2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ d)⁻¹ ≤ ρm) (hρm1 : ρm ≤ 1) :
    (∀ q : rd.unrevealed, |bondDiff v q - bondDiff u q| ≤ eU) ∧
    (∀ p q : rd.unrevealed, |killedKernel rd.ω₀ Dc p q - mixedKernel g p q| ≤
      ρm * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q) ∧
    ∀ p q : rd.unrevealed, p ≠ q → |killedKernel rd.ω₀ Dc p q| ≤
      (P + 1) * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q := by
  have hY0 : 0 ≤ ((2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ d)⁻¹ := by positivity
  have hKK : ∀ p q : rd.unrevealed, |killedKernel rd.ω₀ Dc p q - mixedKernel g p q| ≤
      ρm * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q := fun p q => by
    have h1 := hk p q
    have h2 := rd.inv_pow_le_meshKernel hd₀D p q
    have h3 := mul_le_mul hρm h2 hY0 (hY0.trans hρm)
    have h4 := abs_nonneg (bondDiff v p - bondDiff u p)
    linarith
  refine ⟨fun q => ?_, hKK, fun p q hpq => ?_⟩
  · have h1 := hk q q
    have h2 := abs_nonneg (killedKernel rd.ω₀ Dc q q - mixedKernel g q q)
    linarith
  · have hm : 0 ≤ meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q :=
      meshKernel_nonneg (Nat.cast_nonneg _) p q
    have h1 := hKK p q
    have h2 := hoff p q hpq
    have h3 := abs_sub_abs_le_abs_sub (killedKernel rd.ω₀ Dc p q) (mixedKernel g p q)
    have h4 := mul_le_mul_of_nonneg_right hρm1 hm
    linarith

/-- **The kernel of a cluster ball at the bonds that may be changed.** If
`√d (D² + 3 D) + B + 1 + |o' - c| < r`, then at every bond `q` that may be changed the kernel `K`
of the Green function of `V ∩ B_r(c)` satisfies `K q q ≥ 0` and `1 / (1 + B) ≤ 1 + K q q σ q` for
every change `σ`. -/
theorem RevealData.killedKernel_bounds_of_dist (rd : RevealData d) {c : Space d} {r : ℝ}
    (h : √(d : ℝ) * ((rd.D : ℝ) ^ 2 + 3 * rd.D) + rd.B + 1 + dist (toEuclidean rd.o') c < r) :
    (∀ q : rd.unrevealed, 0 ≤ killedKernel rd.ω₀ (clusterBallAt rd.ω₀ c r) q q) ∧
    ∀ (ω' : Config d) (q : rd.unrevealed), 1 / (1 + (rd.B : ℝ)) ≤
      1 + killedKernel rd.ω₀ (clusterBallAt rd.ω₀ c r) q q * flipSign rd.ω₀ ω' q := by
  have hq : ∀ q : rd.unrevealed, dist (toEuclidean (q : Bond d).1) c + (rd.B : ℝ) + 1 < r := by
    intro q
    have h1 : dist (toEuclidean (q : Bond d).1) (toEuclidean rd.o') ≤
        √(d : ℝ) * ((rd.D : ℝ) ^ 2 + 3 * rd.D) := by
      refine (dist_toEuclidean_le_of_mem_latticeCube (rd.mem_box_of_mem_unrevealed q)).trans_eq ?_
      push_cast
      ring
    have h2 := dist_triangle (toEuclidean (q : Bond d).1) (toEuclidean rd.o') c
    linarith
  exact ⟨fun q => (rd.killedKernel_bounds_clusterBallAt q (hq q)).1,
    fun ω' q => (rd.killedKernel_bounds_clusterBallAt q (hq q)).2 ω'⟩

end SandpileBall
