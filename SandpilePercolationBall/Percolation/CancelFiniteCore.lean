import SandpilePercolationBall.Percolation.CancelFiniteBlockBound
import SandpilePercolationBall.Percolation.CancelFiniteCoreBudget
import SandpilePercolationBall.Percolation.CancelFiniteCoreKilled
import SandpilePercolationBall.Percolation.CancelFiniteRegime
import SandpilePercolationBall.Percolation.CancelGradient
import SandpilePercolationBall.Percolation.CancelSlots
import SandpilePercolationBall.Percolation.CancelUnrevealed

/-!
# The estimate `(cancel)` for a finite family of poles at one reveal

Section 5 of the proof, Proposition `(cancel)` for the phase of `(finiteF)`,
`F = ⟨φ, H⟩_Q + ∑_{z ∈ Z} ⟨f_z, b_z · Φ⟩`, where `H` is the tangent solution on the cluster ball
`D_R = V ∩ B_{R ρ}(R X₀)` and `φ 1_Q = f = ∑_z f_z` is a neutral pole on `V ∩ Q_{D²}(o')` with
the display `(signal)` at level `W`. Take the reveal of scale `D` with bypass length `B`, a regular
reference `ω₀`, slopes `b_z` within `D^C` of `b₀`, a radius `R` with `log D ≤ (log R)^{0.7}`,
`|log W| ≤ (log R)^{0.9}`, `B_{R (ρ - δ)}(R X₀) ∋ o'`, and `h` with `|h| ≤ C R`,
`T = |b₀ + h| ≥ c_F R`, `D^{100 d} ≤ T W ≤ exp ((log D)^{1.9})` and the tangent approximation
`|D_q H - ⟪h, D_q Φ⟫| ≤ C R^{1 - γ}` at the unrevealed bonds. Then for `D` large, the conditional
characteristic function of `F` given the reveal has modulus at most `exp (-D^{0.1})`.

The proof follows `cancel_linear` with the slope `T v = b₀ + h`, `|v| = 1`, and the block bound
`RevealData.norm_blockExpect_finite_le` in place of `RevealData.norm_blockExpect_flip_le`:
* the local gradient, the slots, the selection, the kernel bounds at the unrevealed bonds and the
  numerical lemma are as in `cancel_linear`, with the constant `C_U` of the numerical lemma
  enlarged by `K_b = 4π + 2κ + (1 + κ + 1/4)`, `κ = 1 + 2 |C| C_ξ / (c_F c)`, to absorb the
  endpoint replacement (`cancelFinite_numeric_transfer`);
* the regime `exists_finite_mesh_regime` bounds the killed and mixed perturbations of the second
  reference, and one power `D^{K_p} ≤ a R`, `a = min ρ (δ/2)`, of `exists_finite_radius_regime`
  dominates the polynomial and polylogarithmic factors (`cancelFinite_pow_facts`);
* on `D_R`, the killed drops and kernels are within `(R ρ)^{-1/3} ≤ Diam^{-2d}` of the free ones
  (`RevealData.exists_killed_bounds`, `RevealData.killed_mesh_bounds`), and the bypasses of the
  unrevealed bonds lie in `D_R` (`RevealData.killedKernel_bounds_of_dist`);
* the error budget of the endpoint replacement is checked in `CancelFiniteCoreBudget`.

## Main statements

* `cancel_finite_reveal`: the estimate `(cancel)` for the phase of `(finiteF)` at one reveal.
-/

open Finset Function Metric Filter Real
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **The estimate `(cancel)` for a finite family of poles, at one reveal.** Let `d ≥ 2`,
`0 < p < 1`, fix the constants of the regularity, the supply data, the bypass length `B`, and
`C`, `c_F, γ, δ, ρ > 0`, `X₀`, `P`, `t`. For all large `D`: for every reveal of scale `D` with
bypass length `B` whose reference is regular, every neutral pole `f = ∑_{z ∈ Z} f_z` on
`S ⊆ Q_{D²}(o')` with the display `(signal)` at level `W`, neutral `f_z` with
`∑_z ‖f_z‖₁ ≤ D^C`, slopes `|b_z - b₀| ≤ D^C`, every `R > 0` with
`|o' - R X₀| ≤ R (ρ - δ)`, `log D ≤ (log R)^{0.7}`, `|log W| ≤ (log R)^{0.9}`, every `h` with
`|h| ≤ C R`, `c_F R ≤ |b₀ + h|` and `D^{100 d} ≤ |b₀ + h| W ≤ exp ((log D)^{1.9})`, every family
`Φ` of coordinate lifts of the completions with `|D_q H - ⟪h, D_q Φ⟫| ≤ C R^{1 - γ}` at the
unrevealed bonds for the tangent solution `H` of the reference, and every weight `φ` on `Q` with
`φ 1_Q = f`: the conditional characteristic function of
`F = ∑_{x ∈ Q} φ x H x + ∑_z ⟨f_z, b_z · Φ⟩` given the reveal has modulus at most
`exp (-D^{0.1})`. -/
theorem cancel_finite_reveal (hd : 2 ≤ d) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {a θ C₀ Cg CP : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hCP : 0 < CP) (sd : SupplyData d) (B : ℕ)
    {C cF γ δ ρt : ℝ} (hcF : 0 < cF) (hγ : 0 < γ) (hδ : 0 < δ) (hρt : 0 < ρt)
    (X₀ : Space d) (Ptan : Space d → ℝ) (t : ℝ) :
    ∃ D₀ : ℕ, ∀ rd : RevealData d, D₀ ≤ rd.D → rd.B = B →
      ∀ g : Site d → Site d → ℝ, rd.Regular sd g a θ C₀ Cg CP →
      ∀ (S : Finset (Site d)) (f : Site d → ℝ) (W : ℝ) (xs : Site d),
      rd.SignalWitness CP g S f W xs →
      (∀ y ∈ S, y ∈ latticeCube rd.o' (rd.D ^ 2)) → (∀ y, y ∉ S → f y = 0) →
      ∀ (Zs : Finset (Site d)) (fz : Site d → Site d → ℝ),
      (∀ z ∈ Zs, ∑ y ∈ S, fz z y = 0) → (∀ y, f y = ∑ z ∈ Zs, fz z y) →
      ∑ z ∈ Zs, ∑ y ∈ S, |fz z y| ≤ (rd.D : ℝ) ^ C →
      ∀ (b : Site d → Space d) (b₀ h : Space d), (∀ z ∈ Zs, ‖b z - b₀‖ ≤ (rd.D : ℝ) ^ C) →
      ∀ R : ℝ, 0 < R → dist (toEuclidean rd.o') (R • X₀) ≤ R * (ρt - δ) →
      Real.log rd.D ≤ Real.log R ^ (0.7 : ℝ) → |Real.log W| ≤ Real.log R ^ (0.9 : ℝ) →
      ‖h‖ ≤ C * R → cF * R ≤ ‖b₀ + h‖ →
      (rd.D : ℝ) ^ (100 * d) ≤ ‖b₀ + h‖ * W →
      ‖b₀ + h‖ * W ≤ Real.exp (Real.log rd.D ^ (1.9 : ℝ)) →
      ∀ Φ : Config d → Site d → Space d,
      (∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x))) →
      (∀ q : rd.unrevealed, |bondDiff (tangentSolution rd.ω₀ X₀ ρt Ptan t R) q -
        ⟪h, bondIncr (Φ rd.ω₀) q⟫| ≤ C * R ^ (1 - γ)) →
      ∀ (Q : Finset (Site d)) (φ : Site d → ℝ), (∀ x, (if x ∈ Q then φ x else 0) = f x) →
      ‖condChar p rd.ω₀ rd.unrevealed (fun ω =>
          ∑ x ∈ Q, φ x * tangentSolution ω X₀ ρt Ptan t R x +
            ∑ z ∈ Zs, linearPhase 1 (b z) S (fz z) (Φ ω))‖ ≤
        Real.exp (-(rd.D : ℝ) ^ (0.1 : ℝ)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  -- the constants of the ingredients
  obtain ⟨Cu, Tu, hCu, hTu, hunrev⟩ := RevealData.exists_unrevealed_bounds hd ha hθ C₀ Cg
  obtain ⟨C5, T5, hC5, hT5, hgradL⟩ := RevealData.exists_gradient hd ha hθ C₀ Cg
  obtain ⟨Rk, Tk, hRk, hTk, hkill⟩ := RevealData.exists_killed_bounds hd ha hθ C₀ Cg
  have hRk0 : 0 ≤ Rk := by linarith only [hRk]
  have hc := sd.c_pos
  obtain ⟨Cξ, hCξ⟩ : ∃ Cξ : ℝ, Cξ = ∑ b, (‖sd.ζ b‖ + |sd.r b|) := ⟨_, rfl⟩
  have hCξ0 : 0 ≤ Cξ := hCξ ▸ sum_nonneg fun b _ => by positivity
  have hvol := unitBallVolume_pos d
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hlam0 : 0 < 2 * (1 + (B : ℝ)) := by positivity
  obtain ⟨kap, hkap⟩ : ∃ kap : ℝ, kap = 1 + 2 * |C| * Cξ / (cF * sd.c) := ⟨_, rfl⟩
  have hkap0 : 0 ≤ kap := by rw [hkap]; positivity
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = 4 * π + 2 * kap + (1 + kap + 1 / 4) := ⟨_, rfl⟩
  have hKb1 : 1 ≤ Kb := by rw [hKb]; linarith only [Real.pi_pos, hkap0]
  have hcUCU : π * sd.c / 2 ≤ Kb * (2 * π * (Cξ + sd.c / 2)) := by
    have h₁ : 0 ≤ π * sd.c := by positivity
    have h₂ : 0 ≤ 2 * π * Cξ := by positivity
    exact (by linarith only [h₁, h₂] : π * sd.c / 2 ≤ 2 * π * (Cξ + sd.c / 2)).trans
      (le_mul_of_one_le_left (by positivity) hKb1)
  -- the numerical lemma and the regimes
  obtain ⟨Cstar, hCstar, ε₀, hε₀, Dnum, hnum⟩ := cancel_numeric hd hp₀ hp₁ (CP := 2 * CP + 1)
    (cU := π * sd.c / 2) (CU := Kb * (2 * π * (Cξ + sd.c / 2)))
    (cV := 2 * (1 + (B : ℝ)) * sd.c / 2)
    (CV := 2 * (1 + (B : ℝ)) * (Cξ + sd.c / 2)) (τ₀ := 1 / (2 * (2 * (1 + (B : ℝ)))))
    (cK := sd.c / (2 * (d * unitBallVolume d * a / (2 * (1 + (B : ℝ))))))
    (CK := ((1 + d) * Cξ ^ 2 + sd.c / 2) / (d * unitBallVolume d * a / (2 * (1 + (B : ℝ)))))
    (by positivity) (by positivity) hcUCU (by positivity)
    (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith only [hCξ0]) hlam0.le)
    (by positivity) (by rw [div_le_one (by positivity)]; linarith only [hB0]) (by positivity)
    (by positivity)
  obtain ⟨Dslots, hslotsD⟩ := exists_slots_reveal hd1 (C := CP * d + 2 * CP + 2)
    (Cstar := Cstar) (Cp := CP) (A₀ := d * unitBallVolume d * a) (Cmix := Cu) (C5 := C5)
    (c := sd.c) (Cξ := Cξ) (lam := 2 * (1 + (B : ℝ))) (by positivity) hCstar (by positivity)
    hCu hC5.le hc hlam0
  obtain ⟨Dreg, -, hregD⟩ := exists_slot_regime hd1 (C := CP * d + 2 * CP + 2) (Cp := CP)
    (δ₀ := sd.c / 2) (Λ := 0) (Λ' := 0) (by positivity) hCstar (by positivity) le_rfl
  obtain ⟨Dkl, hkl⟩ := slotCount_slotSpacing_bounds hd1 (C := CP * d + 2 * CP + 2)
    (by positivity) hCstar hε₀
  obtain ⟨Dmesh, hmesh⟩ := exists_mesh_regime hd B (CP := CP) (Ck := Cu) (Cl := Cu) (C5 := C5)
    (c := sd.c) (T₁ := max (max Tu T5) Tk) hCP hCu hCu hC5.le hc
  obtain ⟨Dband, hband⟩ := exists_band_regime d hd1 hCP hC5
  -- the finite regimes
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * |C| + 4 * d + 2 := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * √(d : ℝ)) ^ (2 * d) + 4 * √(d : ℝ) + B + 2 + Rk +
      4 * ρt / δ + 128 * (kap + 1) * C5 / sd.c + 64 * |C| / (cF * sd.c) +
      128 * B * Cu * C5 / (cF * sd.c ^ 2) + 4 * C5 / sd.c + 32 * |C| * Cu / (cF * sd.c) :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨Dfm, hfmesh⟩ := exists_finite_mesh_regime hd B (CP := CP) (Cu := Cu) (K₁ := 1)
    (cK := sd.c / (2 * (d * unitBallVolume d * a / (2 * (1 + (B : ℝ)))))) (kap := kap)
    (A := A) (Kc := Kc) (Kp := Kc + 1) hCP hCu zero_le_one (by positivity) hkap0 hA0 hKc0
    le_rfl
  obtain ⟨Drad, hrad⟩ := exists_finite_radius_regime (K := Kc + 1)
    (by linarith only [hKc0]) hγ (lt_min hρt (by linarith only [hδ]) : 0 < min ρt (δ / 2))
  refine ⟨max (max (max Dmesh Dband) (max Dfm Drad))
    ⌈max (max Dnum Dslots) (max Dreg Dkl)⌉₊, ?_⟩
  intro rd hD hB g hreg S f W xs hsig hSbox hfoff Zs fz hfz hfsum hfzC b b₀ h hbzC R hR hdist
    hlogD hlogW hh hcFR hTW₁ hTW₂ Φ hΦ htan Q φ hQφ
  subst hB
  have hD4 := le_of_max_le_left hD
  have hDceil : max (max Dnum Dslots) (max Dreg Dkl) ≤ (rd.D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hD)
  obtain ⟨hD1, hd₀, hd₀D, hBd₀, hPD2, hT₁PD, hPD1, hC5PD, hPf⟩ :=
    hmesh rd.D (le_of_max_le_left (le_of_max_le_left hD4))
  obtain ⟨Tg, hG, hgood⟩ := hreg.green
  have hPDl : Real.log (rd.D : ℝ) ^ CP = polylogThreshold CP rd.D := rfl
  rw [hPDl] at hPD2 hT₁PD hPD1 hC5PD hPf
  set PD := polylogThreshold CP rd.D with hPD
  have hPD0 : 0 < PD := by linarith only [hPD1]
  have hW := hsig.pos
  -- the coordinate lift of the reference and its uniqueness
  have hΦ₀ : IsCoordinateLift rd.ω₀ 0 (Φ rd.ω₀) := by
    have := hΦ fun q => rd.ω₀ q
    rwa [show rd.completion (fun q => rd.ω₀ q) = rd.ω₀ from overwrite_restrict _ _] at this
  have hxsA : xs ∈ rd.A' :=
    hsig.cube_subset xs (mem_latticeCube_ceil_of_dist_le (by rw [dist_self]; positivity))
  have hgxs : ∀ s ≥ PD, IsGoodScale rd.ω₀ θ C₀ Tg xs s :=
    hgood xs (rd.mem_cube_of_dist_le hxsA hD1 (by rw [dist_self]; positivity)) hsig.mem
  have hU : CoordinateLiftsUnique rd.ω₀ := fun _ _ _ _ h₁ h₂ =>
    exists_eq_add_of_isCoordinateLift hd ha hθ C₀ Cg hreg.normalized hG hgxs h₁.of_center h₂
  -- the local gradient at the witness (step F5)
  obtain ⟨g₁, hg₁n, hg₁lo, hgrad⟩ := hgradL rd sd g Tg CP PD S f W xs hreg hG hgood
    ((le_max_right _ _).trans ((le_max_left _ _).trans hT₁PD)) le_rfl hD1 hC5PD hsig
  have hg₁pos : 0 < ‖g₁‖ := lt_of_lt_of_le (by positivity) hg₁lo
  -- the radius regime and the slope `T v = b₀ + h`
  obtain ⟨-, hDK10, hDKa, hDKa1, hDKaW, hDKγ, hDKRW⟩ :=
    hrad rd.D (le_of_max_le_right (le_of_max_le_right hD4)) R W hR hW hlogD hlogW
  set T := ‖b₀ + h‖ with hTdef
  have hT : 0 < T := lt_of_lt_of_le (mul_pos hcF hR) hcFR
  have hbh : b₀ + h ≠ 0 := norm_pos_iff.1 hT
  set v : Space d := T⁻¹ • (b₀ + h) with hvdef
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hbh
  have hTv : T • v = b₀ + h := smul_inv_smul₀ hT.ne' _
  -- the scale `M = T |g₁|` and the slot regime
  obtain ⟨hM1, hlo, hhi⟩ := hband rd.D (le_of_max_le_right (le_of_max_le_left hD4)) T W ‖g₁‖
    hT hW hTW₁ hTW₂ hg₁lo hg₁n
  obtain ⟨hk2, hl₁, -, -, -, hsum, h2kl, h8ρ, -, -, hklog, -, -⟩ :=
    hregD (rd.D : ℝ) (le_of_max_le_left (le_of_max_le_right hDceil)) _ hM1 hlo hhi
  obtain ⟨-, hklogε, -, -, hl02, hl24⟩ :=
    hkl (rd.D : ℝ) (le_of_max_le_right (le_of_max_le_right hDceil)) _ hM1 hlo hhi
  obtain ⟨hNsq, hslotsR⟩ :=
    hslotsD (rd.D : ℝ) (le_of_max_le_right (le_of_max_le_left hDceil)) _ hM1 hlo hhi
  obtain ⟨n, hn⟩ : ∃ n, slotCount d (rd.D : ℝ) (T * ‖g₁‖) = n + 1 :=
    ⟨slotCount d (rd.D : ℝ) (T * ‖g₁‖) - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hkR : ((slotCount d (rd.D : ℝ) (T * ‖g₁‖) : ℕ) : ℝ) = (n : ℝ) + 1 := by
    rw [hn]
    push_cast
    ring
  rw [hkR] at hsum h2kl hklogε hklog
  have hl0 : 0 < (slotSpacing d Cstar (rd.D : ℝ) (T * ‖g₁‖) : ℝ) :=
    lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hl₁
  -- the supply neighbourhood and the selection
  obtain ⟨aa, hSv, hSg⟩ :=
    sd.fixedSign v (‖g₁‖⁻¹ • g₁) hv (norm_smul_inv_norm (norm_pos_iff.1 hg₁pos))
  obtain ⟨e₁, e₂, he₁, he₂, he⟩ := exists_orthonormal_pair hd
  obtain ⟨κ, τ, hopen, hpos, hξball, hnear⟩ := rd.exists_slot_selection sd hreg.supply aa hxsA
    (fun z hz => hsig.cube_subset z (mem_latticeCube_ceil_of_dist_le (hz.le.trans
      (by linarith only [(rpow_bounds_of_one_le hD1).2.1,
        Real.rpow_nonneg (Nat.cast_nonneg rd.D) (37 / 50 : ℝ)]))))
    hD1 hBd₀ hU hΦ₀ he₁ he₂ he (N := blockMeshSide (rd.D : ℝ)) hl0 hn1 hsum h2kl h8ρ
  -- the kernel bounds at the unrevealed bonds
  obtain ⟨hoff, hmixU, hincr⟩ := hunrev rd g Tg PD (Φ rd.ω₀) hreg.normalized hG hreg.symm
    ((le_max_left _ _).trans ((le_max_left _ _).trans hT₁PD)) hd₀ hPD2
    (fun q => hgood _ (rd.mem_box_of_mem_unrevealed q)
      (rd.mem_infiniteCluster_of_mem_unrevealed q).1) hΦ₀
  have hP0 : 0 ≤ Cu * PD ^ 2 := by positivity
  obtain ⟨hsmall, hdiag, -, hUs, hVs, hP'le⟩ := hPf (Cu * PD ^ 2) hP0 le_rfl
  have hw0 : ∀ q : rd.unrevealed, |⟪v, bondIncr (Φ rd.ω₀) q⟫| ≤ Cu * PD := fun q =>
    (abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul]; exact hincr q)
  -- the numerical conditions
  have hsand := slotSpacing_pow_bounds hd1 hCstar hM1 hn hn1
  obtain ⟨hq, hπ, htail, hfinal⟩ := hnum (rd.D : ℝ)
    (le_of_max_le_left (le_of_max_le_left hDceil)) n hn1 hklogε (T * ‖g₁‖) _ hM1 hl02 hl24
    hsand.1 hsand.2 (blockMeshSide (rd.D : ℝ) * blockMeshSide (rd.D : ℝ))
    (by rw [Nat.cast_mul, ← sq]; exact hNsq) (2 * (1 + (rd.B : ℝ)) * (Cu * PD ^ 2 + 1))
    (by positivity) hP'le
  obtain ⟨hH, htail', hfinal'⟩ := cancelFinite_numeric_transfer hp₀.le hp₁.le hc hCξ0 hlam0
    hkap0 (by positivity) (by positivity) (by positivity) hKb rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl hq hπ htail hfinal
  -- the finite mesh regime and the powers of `D`
  set ρm := meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) with hρm
  obtain ⟨-, hL1, -, hρm1, hρmlo, hsmallK, hdiagK', hPs, hPρ, hPKρ, hrelK0, hrelt, hXY,
    hApow⟩ := hfmesh rd.D (le_of_max_le_left (le_of_max_le_right hD4)) PD ρm _ _ _ n rfl rfl
      rfl rfl rfl (by rw [one_mul]; exact hklog)
  have hρm0 : 0 ≤ ρm := le_trans (by positivity) hρmlo
  set DK := (rd.D : ℝ) ^ (Kc + 1) with hDK
  obtain ⟨hPDK, hLK, hRkK, hρδK, hDCK, hDiamK, hC5K, hCK, hBK, hA4, hA32⟩ :=
    cancelFinite_pow_facts (d := d) hD1 hPD1 hL1 hB0 hRk0 hρt hδ hkap0 hC5.le hc hcF hCu hA
      hKc hApow
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hR
    linarith only [norm_nonneg h, this, hh]
  -- the killed kernel of the cluster ball
  have hSf : ∑ y ∈ S, |f y| ≤ DK :=
    (sum_abs_le_sum_sum_abs_of_eq_sum hfsum).trans (hfzC.trans hDCK)
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := cancelFinite_radius_facts hR hδ hρt rfl hDKa hDK10
    hρδK (L := √(d : ℝ) * ((rd.D : ℝ) ^ 2 + 3 * rd.D)) (B₁ := (rd.B : ℝ) + 1) (by positivity)
    (by linarith only [hLK]) hRkK hdist
  have hk := hkill rd g Tg PD hreg.normalized hG hreg.symm ((le_max_right _ _).trans hT₁PD)
    hgood (R • X₀) (R * ρt) (R * δ / 4) DK S f (fun y hy => ⟨hsig.subset y hy, hSbox y hy⟩)
    hfoff hsig.neutral hr1 hr2 hr3 hr4 hSf (by linarith only [hLK, hB0]) hPDK
  have hDiam0 : 0 < 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2 := by
    have : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    have : (0 : ℝ) < rd.D := by linarith only [hD1]
    positivity
  obtain ⟨hUD0, hKK, hoffK⟩ := rd.killed_mesh_bounds hd₀D hk hoff
    (cancelFinite_inv_mul_inv (pow_pos hDiam0 d) hDiamK hDKa1 hr6) hρmlo hρm1
  obtain ⟨hnnK, hdiagK⟩ := rd.killedKernel_bounds_of_dist (c := R • X₀) (r := R * ρt)
    (by linarith only [hr5])
  have hφf : (fun x => if x ∈ Q then φ x else 0) = f := funext hQφ
  have hu : (fun x => ∑ y ∈ S, g x y * ∑ z ∈ Zs, fz z y) = fun x => ∑ y ∈ S, g x y * f y :=
    funext fun x => sum_congr rfl fun y _ => by rw [hfsum]
  -- the error budget
  have hεr1 : 1 / (16 * (kap + 1) * ((n : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (kap + 1) * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hkap0])
        (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    linarith only [this]
  have hPKρ0 : 0 ≤ 2 * (Cu * PD ^ 2 + 1) * ρm * (1 + (rd.B : ℝ)) ^ 2 := by positivity
  have hPρ0 : 0 ≤ 2 * (Cu * PD ^ 2) * ρm * (1 + (rd.B : ℝ)) ^ 2 := by positivity
  have heU0 : 0 ≤ (R * ρt) ^ (-(1 : ℝ) / 3) := by positivity
  have hrelU := cancelFinite_relU hPKρ0 hPKρ hPρ0 heU0 hPD0 hC5 hc hW le_rfl hg₁lo hA4 hXY
    (cancelFinite_errU_le hC5.le hc hkap0 (by positivity) hklog heU0 hr6 hDKaW hC5K)
  have hη₁ := cancelFinite_eta_one hPKρ0 hPKρ hPρ0 (by positivity) hPD1 hC0 hCu hR hc hcF rfl
    (cancelFinite_tangent_err_le hR hc hcF hDKγ hCK) hXY hεr1 hA32 hcFR
  have hkapH := cancelFinite_kapH hc hcF hR hCξ0 hcFR hkap
  have hη₂ := cancelFinite_eta_two hPD0 hC5 hc hcF hR hW hcFR hg₁lo hDKRW hBK
  have hMhξ : ∀ q : rd.unrevealed, |⟪h, bondIncr (Φ rd.ω₀) q⟫| ≤ C * R * Cu * PD := fun q =>
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hh (hincr q) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hMH : ∀ q : rd.unrevealed, |bondDiff (tangentSolution rd.ω₀ X₀ ρt Ptan t R) q| ≤
      C * R ^ (1 - γ) + C * R * Cu * PD := fun q => by
    have h1 := htan q
    have h2 := hMhξ q
    have h3 := abs_sub_abs_le_abs_sub (bondDiff (tangentSolution rd.ω₀ X₀ ρt Ptan t R) q)
      ⟪h, bondIncr (Φ rd.ω₀) q⟫
    linarith only [h1, h2, h3]
  -- the bound for every value of the remaining bits
  refine norm_condChar_le_of_forall_blockExpect hp₀.le hp₁.le τ (fun q => rd.ω₀ q) fun y => ?_
  refine le_trans ?_ hfinal'
  refine rd.norm_blockExpect_finite_le hd ha hθ hreg.normalized hG hreg.symm hgxs hΦ hsig.subset
    hfz b hT hTv (Dc := clusterBallAt rd.ω₀ (R • X₀) (R * ρt)) (clusterBallAt_subset _ _ _)
    (H := fun ω => tangentSolution ω X₀ ρt Ptan t R)
    (fun x z hz => rd.tangentSolution_completion_of_notMem x hz)
    (fun x z hz => rd.laplacian_tangentSolution_completion x hz) Q φ hn1 τ hopen
    (ξ := fun i => bondIncr (Φ rd.ω₀) (rd.selected τ i))
    (yE := fun i => rd.unrevealedPos (rd.selected τ i)) (fun _ => rfl) (fun _ => rfl) hp₀ hp₁
    hρm rfl hd₀ hd₀D hP0 hoff hsmall hdiag (by positivity) hoffK hdiagK hnnK hsmallK hdiagK'
    hKK rfl hPs hPρ hPKρ (MU0 := PD * W) (Mw := Cu * PD) (eU := (R * ρt) ^ (-(1 : ℝ) / 3))
    (by positivity) (by positivity) heU0 ?hU0 ?hUD hw0
    (Mz := fun z => (rd.B : ℝ) * ∑ y ∈ S, |fz z y|) (MZ := (rd.B : ℝ) * (rd.D : ℝ) ^ C)
    (Mbξ := (rd.D : ℝ) ^ C * Cu * PD) ?hUz ?hMZ ?hbz
    (MH := C * R ^ (1 - γ) + C * R * Cu * PD) (Etan := C * R ^ (1 - γ))
    (Mhξ := C * R * Cu * PD) (Mh := C * R) hMH htan hMhξ hh
    (g₁ := g₁) (c := sd.c) (Cξ := Cξ) (A₀ := d * unitBallVolume d * a) (Cmix := Cu) (C5 := C5)
    (T₀ := PD) (Qg := PD ^ (d + 1) * (rd.D : ℝ) ^ (-(3 / 40 : ℝ)) * W) hc hCξ0 (by positivity)
    (by linarith only [hPD1]) ?hξC ?hUs hVs ?hmix ?hgrad ?hc₀ ?hC₁ ?hε ?hslots
    (εr := 1 / (16 * (kap + 1) * ((n : ℝ) + 1))) (kap := kap) (η₁ := 1 / 8) (η₂ := 1 / 8)
    (by positivity) hεr1 (by norm_num) (by norm_num) hkap0 ?hrelK hrelt hrelU hη₁ hkapH hη₂
    (kap_mul_one_add_pow_sub_one_le hkap0 n) rfl rfl rfl rfl rfl rfl rfl rfl hq hH htail' y
  case hU0 =>
    rw [hu]
    exact fun q => hsig.drop_le_unrevealed q q.2
  case hUD =>
    rw [hφf, hu]
    exact hUD0
  case hUz =>
    exact fun z _ q =>
      rd.abs_bondDiff_sum_mul_le_of_unrevealed hd ha hreg.normalized hsig.subset (fz z) q
  case hMZ =>
    show ∑ z ∈ Zs, (rd.B : ℝ) * ∑ y ∈ S, |fz z y| ≤ (rd.B : ℝ) * (rd.D : ℝ) ^ C
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hfzC hB0
  case hbz =>
    intro z hz q
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hbzC z hz) (hincr q) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  case hξC =>
    intro i
    rw [hCξ]
    exact sd.norm_le_of_mem_ball aa (hξball i)
  case hUs =>
    calc _ = 2 * (Cu * PD ^ 2) * ρm * (1 + (rd.B : ℝ)) ^ 2 * PD * W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hUs hW.le
  case hmix =>
    intro b' m m' hmm
    exact hmixU _ _ fun h' => hmm (Prod.ext_iff.1 (rd.selected_injective τ h')).2
  case hgrad =>
    intro i
    rw [hu]
    exact (hgrad (Φ rd.ω₀) hΦ₀ _ (hnear i) (rd.mem_infiniteCluster_of_mem_unrevealed _).1
      (rd.mem_infiniteCluster_of_mem_unrevealed _).2).trans_eq (by ring)
  case hslots =>
    have hS := hslotsR n hn (toEuclidean xs) e₁ e₂ (sd.n₀ aa) v g₁ (ball (sd.ζ aa) (sd.r aa))
      (fun i => rd.unrevealedPos (rd.selected τ i))
      (fun i => bondIncr (Φ rd.ω₀) (rd.selected τ i))
      PD PD W (Cu * PD ^ 2) (meshSpacing rd.D) he₁ he₂ he (sd.norm_n₀ aa) hv hpos hξball
      (fun ζ hζ => hCξ ▸ sd.norm_le_of_mem_ball aa hζ)
      (fun ζ hζ ζ' hζ' w hw => sd.le_form aa hζ hζ' hw) (sd.sign_comm aa hSv)
      (sd.sign_comm aa hSg) hPD0.le le_rfl hPD0 le_rfl hW.le
      ((div_le_div_of_nonneg_left hW.le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))).trans hg₁lo) hP0
    intro K U V t' h1 h2 h3 h4 h5
    have h6 := hS K U V t' h1 h2 h3 h4 h5
    refine ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · exact h6.2.2.2.2.2.2.1
    · exact h6.2.2.2.2.2.2.2.1
    · exact h6.2.2.2.2.2.2.2.2.1
    · exact h6.2.2.2.2.2.2.2.2.2
  case hrelK =>
    intro b' m m' hmm
    exact cancelFinite_relK hlam0.le (by positivity) hl0 (by positivity) hrelK0
      (meshKernel_le_inv_pow_of_le_dist (by linarith only [hl0])
        (slot_dist_bounds (sd.norm_n₀ aa) hl0.le h8ρ hpos b' hmm).1)
  all_goals positivity

end SandpileBall
