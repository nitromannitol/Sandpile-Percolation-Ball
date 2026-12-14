import SandpilePercolationBall.LocalDensity.TestMembership
import SandpilePercolationBall.LocalDensity.AssemblyBad
import SandpilePercolationBall.LocalDensity.Recurrent

/-!
# The actual phase at a supporting centre

Let `Dom` be a set of sites of the infinite cluster `V` on which the integer function `v` has a
stable and burnable Laplacian and `L H = t`. Let `z ∈ V` maximize `ε (v - H) - ⟪b, Φ⟫` over `Dom`,
where `Φ` is a coordinate lift, and suppose that `Dom` contains every site of `V` within distance
`m + 1` of `z`. If the local lift properties hold at `z` at radius `m`, the torsion tests of
`IsTorsionGoodAt` hold at `z`, and `b_z` is within `√d ζ m` of `ε b`, then the actual phase
`r_z = {-H - ⟪b_z, Φ⟫ + t T_z}` lies in the test event `B_z(β / (8 d κ))`, provided `χ, ζ` are
small and `m` is large in terms of `β`, `t` and `λ` (`testPhase_mem_testEvent`).

This is `mem_testEvent_of_support` with `K = 3`: on the stencil of `D_m(z)` the coordinate lift
moves by at most `3 m`.
-/

open Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **The actual phase lies in the test event.** See the module docstring. -/
theorem testPhase_mem_testEvent (hd : 0 < d) {ω : Config d} {κ lam β ε t ζ χ C₁ : ℝ}
    (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) (hβ : ε * (t - lam) = β) {A m : ℕ} (hm : 1 ≤ m)
    {z : Site d} {Dom : Set (Site d)} {v : Site d → ℤ} {H : Site d → ℝ} {Φ : Site d → Space d}
    {b bz : Space d} (hΦ : IsCoordinateLift ω 0 Φ) (hz : z ∈ infiniteCluster ω)
    (hDom : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean z) < m + 1 → y ∈ Dom)
    (hst : IsStableOn ω (laplacian ω v) Dom) (hbu : IsBurnable ω (laplacian ω v) Dom)
    (hH : ∀ x ∈ Dom, laplacian ω H x = t)
    (hmax : IsMaxOn (fun y => ε * ((v y : ℝ) - H y) - ⟪b, Φ y⟫) Dom z)
    (hb : ‖b - ε • bz‖ ≤ √d * ζ * m) (hL : LocalLiftProps ω z m (1 / (48 * d)) C₁)
    (htors : IsTorsionGoodAt ω κ χ A m z)
    (hsmall : (√d * 3 + 2 * |t| + 3 * |t| / (2 * d * κ) + |lam| + 1) * (χ + ζ) ≤
      β / (8 * d * κ))
    (hlarge : 8 * d * κ * (√d * 3 + 2 * |t| + 3 * |t| / (2 * d * κ) + |lam| + 1) < β * m) :
    testPhase ω H Φ t A m z bz ∈ testEvent ω z m lam (β / (8 * d * κ)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hDV : ((clusterBall ω z m : Finset (Site d)) : Set (Site d)) ⊆ infiniteCluster ω :=
    coe_clusterBall_subset z m
  have hBall : ∀ y ∈ clusterBall ω z m, y ∈ Dom := fun y hy =>
    hDom y (mem_clusterBall.1 hy).1 (by linarith [(mem_clusterBall.1 hy).2])
  have hSten : ∀ y ∈ stencil ω (clusterBall ω z m), y ∈ infiniteCluster ω ∧
      dist (toEuclidean y) (toEuclidean z) < m + 1 := fun y hy =>
    ⟨stencil_subset_infiniteCluster hDV hy, dist_lt_of_mem_stencil_clusterBall hy⟩
  have hBallDom : ((clusterBall ω z m : Finset (Site d)) : Set (Site d)) ⊆ Dom := hBall
  have hCA : (m : ℝ) ≤ torsionRadius d A * m := by
    have : (1 : ℝ) ≤ torsionRadius d A := by
      have : 1 ≤ torsionRadius d A := by
        rw [torsionRadius]
        have : 1 ≤ 4 * d := by omega
        nlinarith
      exact_mod_cast this
    nlinarith
  have hsubT : ((clusterBall ω z m : Finset (Site d)) : Set (Site d)) ⊆
      (clusterBall ω z (torsionRadius d A * m) : Set (Site d)) := fun y hy => by
    have hy' := mem_clusterBall.1 hy
    exact mem_clusterBall.2 ⟨hy'.1, hy'.2.trans_le hCA⟩
  refine mem_testEvent_of_support (v := fun y => (v y : ℝ)) (s := laplacian ω v)
    (T := localTorsion ω A m z) (K := 3) (ρ := torsionRadius d A * m) (b := b)
    (by rcases hε with h | h <;> simp [h]) hβ hd hκ (by norm_num) hz
    (fun y _ => ⟨v y, rfl⟩) (fun x _ => laplacian_intCast v x)
    (fun x hx => (hst x (hBall x hx)))
    (hbu.mono hBallDom) (fun x hx => hH x (hBall x hx))
    (fun x hx => hΦ.laplacian_eq_zero x (mem_clusterBall.1 hx).1)
    (fun x hx => laplacian_torsion (coe_clusterBall_subset z _) (hsubT hx))
    (fun y hy => isMaxOn_iff.1 hmax y (hDom y (hSten y hy).1 (hSten y hy).2)) hb ?_ ?_
    htors.2 hsmall hlarge
  · -- the coordinate lift moves by at most `3 m` on the stencil
    intro y hy
    obtain ⟨hyV, hyz⟩ := hSten y hy
    have h₁ := hL.norm_sub_le_of_isCoordinateLift hΦ hyV hyz.le
    have h₂ : ‖toEuclidean y - toEuclidean z‖ < m + 1 := by rwa [← dist_eq_norm]
    have h₃ : 1 / (48 * d) * (m : ℝ) ≤ m := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖Φ y - Φ z‖ = ‖(Φ y - Φ z - (toEuclidean y - toEuclidean z)) +
          (toEuclidean y - toEuclidean z)‖ := by congr 1; abel
      _ ≤ ‖Φ y - Φ z - (toEuclidean y - toEuclidean z)‖ + ‖toEuclidean y - toEuclidean z‖ :=
          norm_add_le _ _
      _ ≤ 3 * m := by linarith
  · -- the torsion test on `D_m(z)` and its stencil
    intro y hy
    have hyV : y ∈ infiniteCluster ω ∧ dist (toEuclidean y) (toEuclidean z) ≤ m + 1 := by
      rcases hy with hy | hy
      · exact ⟨(mem_clusterBall.1 hy).1, by linarith [(mem_clusterBall.1 hy).2]⟩
      · exact ⟨(hSten y hy).1, (hSten y hy).2.le⟩
    exact htors.1 y hyV.1 hyV.2

end SandpileBall
