import PercolationClusterHomogenization.Percolation.Pisztora.CubeEstimates
import PercolationClusterHomogenization.Percolation.Blocks.SlabConnectivity
import PercolationClusterHomogenization.Percolation.CrossingRadiusAdapter
import SandpilePercolationBall.Percolation.GoodCubeRooted

/-!
# Rooted cubes in dimension at least three

In dimension `d ≥ 3` above the critical point, the cube `z + [-N, N]^d` is rooted
(`IsRootedCubeLP`) at a displacement `a` with `10 d a < N`, except with probability at most
`A (N + 1)^k exp(-κ N)`, uniformly in the center `z` (`exists_rootedCubeLP_bound_of_three_le`).

The proof is Pisztora's crossing estimate from uniform slab connectivity (the Grimmett–Marstrand
theorem), in the vendored form `Rigidity.Percolation.crossing_fail_le`. It is applied once, to the
integer cube `cubeIC z N` with corner `z - N` and side `2N + 1`, whose vertex set is `cubeAt z N`.
The crossing root it provides meets all `2d` faces. With `t = N / (20 d)`, every open path of
`ℓ¹`-radius more than `8t / 10` joins the root inside the cube; by `of_l1_radius_le`, so does every
open path of coordinate diameter at least `2t`, which is the absorption clause with `a = 2t - 1`.
-/

namespace SandpileBall

open Rigidity.Percolation Rigidity.External LatticeProb.Percolation in
/-- A crossing root of the integer cube `cubeIC z N` to which every open path of coordinate
diameter at least `2t` is joined inside the cube roots the cube `z + [-N, N]^d` at displacement
`2t - 1`. -/
theorem isRootedCubeLP_of_hasCrossingComponentConnectingPaths {d : ℕ} {ω : Configuration d}
    {z : Vertex d} {N t : ℕ}
    (h : HasCrossingComponentConnectingPaths ω (↑(cubeIC z N).vertices : Set (Vertex d))
      (fun i => ↑((cubeIC z N).lowerFace i)) (fun i => ↑((cubeIC z N).upperFace i))
      (pathDiameterAtLeast (2 * (t : ℤ)))) :
    IsRootedCubeLP ω z N (2 * t - 1) := by
  obtain ⟨root, ⟨hroot, hfaces⟩, hpaths⟩ := h
  rw [coe_cubeIC] at hroot hfaces hpaths
  refine ⟨root, hroot, fun i => ?_, fun i => ?_, ?_⟩
  · obtain ⟨⟨y, hy, hyl, hry⟩, -⟩ := hfaces i
    exact ⟨y, hy, hry, (mem_cubeIC_lowerFace.1 (Finset.mem_coe.1 hyl)).2⟩
  · obtain ⟨-, ⟨y, hy, hyu, hry⟩⟩ := hfaces i
    exact ⟨y, hy, hry, (mem_cubeIC_upperFace.1 (Finset.mem_coe.1 hyu)).2⟩
  · intro x hx y hxy k hk
    obtain ⟨n, γ, h0, hlast, hadj⟩ := exists_finPath_of_reachable hxy
    obtain ⟨w, -, hxw, hrw⟩ := hpaths n γ ⟨0, Fin.last n, k, by rw [h0, hlast]; omega⟩
      (h0 ▸ hx) hadj
    exact hrw.trans (h0 ▸ hxw).symm

open Rigidity.Percolation Rigidity.External in
/-- **Rooted cubes for `d ≥ 3`.** Above the critical point, for `N ≥ N₀`, the cube
`z + [-N, N]^d` is rooted at a displacement `a ≥ 0` with `10 d a < N`, except with probability at
most `A (N + 1)^k exp(-κ N)`, uniformly in `z`. -/
theorem exists_rootedCubeLP_bound_of_three_le {d : ℕ} [NeZero d] (hd : 3 ≤ d) {p : unitInterval}
    (hpc : LatticeProb.Percolation.criticalProbability d < (p : ℝ)) :
    ∃ (A κ : ℝ) (k N₀ : ℕ), 0 ≤ A ∧ 0 < κ ∧
      ∀ (z : LatticeProb.Percolation.Vertex d) (N : ℕ), N₀ ≤ N →
        ∃ a : ℤ, 0 ≤ a ∧ 10 * (d : ℤ) * a < N ∧
          LatticeProb.Percolation.latticeBondLaw d p {ω | ¬ IsRootedCubeLP ω z N a} ≤
            ENNReal.ofReal (A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N))) := by
  have hd0 : 0 < d := by omega
  have hp0 : 0 < (p : ℝ) := (LatticeProb.Percolation.criticalProbability_nonneg d).trans_lt hpc
  obtain ⟨width, ρ, c, hP⟩ := (uniformCubeSlabConnectivity_of_criticalProbability_lt hd p
    hpc).exists_slabParams ⟨0, hd0⟩ hp0
  have hw : 0 < width := hP.1
  have hc : 0 < c := hP.2.2.2.1
  have hq0 : 0 < 10 * d * width := by positivity
  have hm0 : 0 < 20 * d := by positivity
  refine ⟨(d + 2) * 2 ^ (2 * d + 1) * Real.exp (3 * c), c / ((20 * d) * (10 * d * width)),
    2 * d + 1, (20 * d) * (10 * d * width), by positivity, by positivity, fun z N hN => ?_⟩
  obtain ⟨t, hqt, htN, hNt⟩ : ∃ t, 10 * d * width ≤ t ∧ t * (20 * d) ≤ N ∧
      N < t * (20 * d) + 20 * d :=
    ⟨N / (20 * d), (Nat.le_div_iff_mul_le hm0).2 ((Nat.mul_comm _ _).le.trans hN),
      Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hm0⟩
  have ht0 : 0 < t := hq0.trans_le hqt
  refine ⟨2 * t - 1, by omega, ?_, ?_⟩
  · have h : ((t * (20 * d) : ℕ) : ℤ) ≤ N := by exact_mod_cast htN
    push_cast at h
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd0
    linarith
  have hsize : (cubeIC z N).size = 2 * N + 1 := rfl
  have hfit : 8 * t < 10 * d * (cubeIC z N).size := by
    rw [hsize]
    have h1 : t ≤ N := le_of_mul_le_of_one_le_left htN (by omega)
    have h2 : 30 * (2 * N + 1) ≤ 10 * d * (2 * N + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hrad : 10 * d * width ≤ 8 * t := by omega
  have hfail := crossing_fail_le hP hd0 ⟨0, hd0⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    (cubeIC z N) (8 * t) hrad hfit
  refine le_trans (MeasureTheory.measure_mono ?_) (hfail.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω h
    exact hω (isRootedCubeLP_of_hasCrossingComponentConnectingPaths
      (h.of_l1_radius_le t (8 * t) ht0 le_rfl))
  obtain ⟨s, hs⟩ : ∃ s, 8 * t / (10 * d * width) - 1 = s := ⟨_, rfl⟩
  rw [hs, hsize]
  have hkey : N ≤ (20 * d) * (10 * d * width) * (s + 3) := by
    have h2 := Nat.lt_div_mul_add (a := 8 * t) hq0
    have h4 : 8 * t / (10 * d * width) * (10 * d * width) ≤ (s + 1) * (10 * d * width) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : t * (20 * d) ≤ (s + 2) * (10 * d * width) * (20 * d) :=
      Nat.mul_le_mul_right _ (by
        have : (s + 2) * (10 * d * width) = (s + 1) * (10 * d * width) + 10 * d * width := by
          ring
        omega)
    have h7 : 20 * d ≤ 10 * d * width * (20 * d) := Nat.le_mul_of_pos_left _ hq0
    have : (20 * d) * (10 * d * width) * (s + 3) =
        (s + 2) * (10 * d * width) * (20 * d) + 10 * d * width * (20 * d) := by ring
    omega
  have hexp : Real.exp (-(c * (s : ℝ))) ≤ Real.exp (3 * c) *
      Real.exp (-(c / ((20 * d) * (10 * d * width)) * N)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hmq : (0 : ℝ) < (20 * d) * (10 * d * width) := by positivity
    have hkeyR : (N : ℝ) ≤ (20 * d) * (10 * d * width) * (s + 3) := by exact_mod_cast hkey
    have : c / ((20 * d) * (10 * d * width)) * N ≤ c * (s + 3) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmq]
      calc c * N ≤ c * ((20 * d) * (10 * d * width) * (s + 3)) :=
            mul_le_mul_of_nonneg_left hkeyR hc.le
        _ = c * (s + 3) * ((20 * d) * (10 * d * width)) := by ring
    linarith
  have hpow : (((2 * N + 1 : ℕ) : ℝ) + 1) ^ (2 * d + 1) =
      2 ^ (2 * d + 1) * ((N : ℝ) + 1) ^ (2 * d + 1) := by
    rw [← mul_pow]
    push_cast
    ring
  rw [hpow]
  calc ((d : ℝ) + 2) * (2 ^ (2 * d + 1) * ((N : ℝ) + 1) ^ (2 * d + 1)) *
        Real.exp (-(c * (s : ℝ)))
      ≤ ((d : ℝ) + 2) * (2 ^ (2 * d + 1) * ((N : ℝ) + 1) ^ (2 * d + 1)) *
        (Real.exp (3 * c) * Real.exp (-(c / ((20 * d) * (10 * d * width)) * N))) := by
        gcongr
    _ = _ := by ring

end SandpileBall
