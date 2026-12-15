import SandpilePercolationBall.Green.SlotsBounds
import SandpilePercolationBall.Green.SlotsRowSums
import SandpilePercolationBall.Green.SlotsRegime

/-!
# Kernel bounds, signs and row sums for all large `D`

This file combines the choice of exponents, the geometry of the points `SandpileBall.slotPoint`,
`SandpileBall.slots_bounds` and the row sums. For all large `D`, with `k = slotCount d D M` points
per block, spacing `l = slotSpacing d C_* D M` and at most `N²` blocks, `N = blockMeshSide D`,
each point moved by at most `√d D^{0.16}`, one obtains the bounds on the kernel and on the numbers
`U` and `V` within each block, and bounds on the row sums of the kernel between blocks. These are
hypotheses of `SandpileBall.norm_blockExpect_exp_walk_phase_le`.
-/

open Finset Real RealInnerProductSpace

namespace SandpileBall

/-- If `W / (C_U P²) ≤ G` and `(2 C_U² / c) P^{d+3} ≤ D'`, then `C_U P^{d+1} D'⁻¹ W ≤ c G / 2`. -/
lemma mul_rpow_neg_mul_le {d : ℕ} {CU P W G c D' : ℝ} (hCU : 0 < CU) (hP : 0 < P) (hW : 0 ≤ W)
    (hc : 0 < c) (hD' : 0 < D') (hG : W / (CU * P ^ 2) ≤ G)
    (h : 2 * CU ^ 2 / c * P ^ (d + 3) ≤ D') :
    CU * P ^ (d + 1) * D'⁻¹ * W ≤ c * G / 2 := by
  have h₁ : 2 * CU ^ 2 * P ^ (d + 3) ≤ c * D' := by
    have := mul_le_mul_of_nonneg_left h hc.le
    rwa [show c * (2 * CU ^ 2 / c * P ^ (d + 3)) = 2 * CU ^ 2 * P ^ (d + 3) by
      field_simp] at this
  have e₁ : CU * P ^ (d + 1) * D'⁻¹ * W =
      (2 * CU ^ 2 * P ^ (d + 3)) * (W / (2 * CU * P ^ 2 * D')) := by
    field_simp
    ring
  have e₂ : c / 2 * (W / (CU * P ^ 2)) = (c * D') * (W / (2 * CU * P ^ 2 * D')) := by
    field_simp
  rw [e₁]
  calc 2 * CU ^ 2 * P ^ (d + 3) * (W / (2 * CU * P ^ 2 * D'))
      ≤ (c * D') * (W / (2 * CU * P ^ 2 * D')) :=
        mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = c / 2 * (W / (CU * P ^ 2)) := e₂.symm
    _ ≤ c / 2 * G := by gcongr
    _ = c * G / 2 := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Kernel bounds, signs and row sums for large `D`.** There is `D₀` such that for `D ≥ D₀` and
`M` in the range of `exists_slot_regime`, the number `N = blockMeshSide D` satisfies
`N² ≥ D^{0.44} / 256`, and for `J ≤ N²` blocks whose points are those of `slotPoint` moved by at
most `√d D^{0.16}`: under a form of (7.2) within blocks, an approximation `U i ≈ ⟪g₁, ξ i⟫` and a
decay bound for `K` between blocks, the points are distinct and lie in `B_{D^{37/50}/2}(x₀)`, `U`
and `V` have constant signs on each block, the kernel has two-sided bounds within blocks, and its
off-diagonal row sums are bounded. -/
theorem exists_slots_bounds {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d)
    {C Cstar Cp A₀ Cmix CU c Cξ δ₀ : ℝ} (hC : 0 ≤ C) (hCstar : 1 ≤ Cstar) (hA₀ : 0 < A₀)
    (hCmix : 0 ≤ Cmix) (hCU : 0 < CU) (hc : 0 < c) (hδ₀ : 0 < δ₀) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, ∀ M : ℝ, 1 ≤ M →
      100 * d * log D - C * log (log D) ≤ log M →
      log M ≤ log D ^ (1.9 : ℝ) + C * log (log D) →
      D ^ (0.44 : ℝ) / 256 ≤ (blockMeshSide D : ℝ) ^ 2 ∧
      ∀ (J k : ℕ), J ≤ blockMeshSide D * blockMeshSide D → k = slotCount d D M →
      ∀ (x₀ e₁ e₂ n₀ v g₁ : E) (S : Set E) (y ξ : Fin J × Fin k → E)
        (K : Fin J × Fin k → Fin J × Fin k → ℝ) (U V t : Fin J × Fin k → ℝ)
        (T₀ P W P' d₀ : ℝ),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫ = 0 → ‖n₀‖ = 1 →
      (∀ i, ‖y i - slotPoint x₀ e₁ e₂ n₀ (D ^ (0.52 : ℝ)) (slotSpacing d Cstar D M)
        (blockMeshSide D) i.1 i.2‖ ≤ √d * D ^ (0.16 : ℝ)) →
      (∀ i, ξ i ∈ S) → (∀ ζ ∈ S, ‖ζ‖ ≤ Cξ) →
      (∀ ζ ∈ S, ∀ ζ' ∈ S, ∀ w : E, ‖w‖ = 1 → ‖w - n₀‖ ≤ δ₀ →
        c ≤ ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫) →
      ((∀ ζ ∈ S, c ≤ ⟪ζ, v⟫) ∨ ∀ ζ ∈ S, ⟪ζ, v⟫ ≤ -c) →
      ((∀ ζ ∈ S, c ≤ ⟪ζ, ‖g₁‖⁻¹ • g₁⟫) ∨ ∀ ζ ∈ S, ⟪ζ, ‖g₁‖⁻¹ • g₁⟫ ≤ -c) →
      0 ≤ T₀ → T₀ ≤ P → 0 < P → P ≤ log D ^ Cp →
      (∀ b m m', m ≠ m' →
        |K (b, m) (b, m') - (⟪ξ (b, m), ξ (b, m')⟫ -
            d * ⟪ξ (b, m), (dist (y (b, m)) (y (b, m')))⁻¹ • (y (b, m) - y (b, m'))⟫ *
              ⟪ξ (b, m'), (dist (y (b, m)) (y (b, m')))⁻¹ • (y (b, m) - y (b, m'))⟫) /
            (A₀ * dist (y (b, m)) (y (b, m')) ^ d)| ≤
          Cmix * T₀ ^ 2 * dist (y (b, m)) (y (b, m')) ^ (-(d : ℝ) - 1 / 128)) →
      0 ≤ W → W / (CU * P ^ 2) ≤ ‖g₁‖ →
      (∀ i, |U i - ⟪g₁, ξ i⟫| ≤ CU * P ^ (d + 1) * D ^ (-(3 / 40 : ℝ)) * W) →
      (∀ i, V i = ⟪v, ξ i⟫) → 0 ≤ P' → (∀ i, |t i| ≤ 1) →
      (∀ i j, i.1 ≠ j.1 → |K i j| ≤ P' * meshKernel y d₀ d i j) →
      (∀ i, dist (y i) x₀ < D ^ (37 / 50 : ℝ) / 2) ∧ Function.Injective y ∧
      (∀ b m m', m ≠ m' → T₀ ^ 2 ≤ dist (y (b, m)) (y (b, m'))) ∧
      (∀ b, (∀ m, 0 ≤ U (b, m)) ∨ ∀ m, U (b, m) ≤ 0) ∧
      (∀ b, (∀ m, 0 ≤ V (b, m)) ∨ ∀ m, V (b, m) ≤ 0) ∧
      (∀ i, c * ‖g₁‖ / 2 ≤ |U i|) ∧ (∀ i, |U i| ≤ (Cξ + c / 2) * ‖g₁‖) ∧
      (∀ i, c ≤ |V i|) ∧ (∀ i, |V i| ≤ Cξ * ‖v‖) ∧
      (∀ b m m', m ≠ m' →
        c / (2 * A₀) / (k * slotSpacing d Cstar D M) ^ d ≤ K (b, m) (b, m')) ∧
      (∀ b m m', m ≠ m' → K (b, m) (b, m') ≤
        ((1 + d) * Cξ ^ 2 + c / 2) / A₀ / (3 * slotSpacing d Cstar D M / 4) ^ d) ∧
      (∀ i, ∑ j with j.1 ≠ i.1, |t i * K i j| ≤
        P' * k * 2 ^ d * (6 ^ d * (2 + 2 * log D) / (D ^ (0.52 : ℝ)) ^ d)) ∧
      ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤
        (k - 1) * (((1 + d) * Cξ ^ 2 + c / 2) / A₀ / (3 * slotSpacing d Cstar D M / 4) ^ d) +
          P' * k * 2 ^ d * (6 ^ d * (2 + 2 * log D) / (D ^ (0.52 : ℝ)) ^ d) := by
  obtain ⟨D₀, hD₀1, hreg⟩ := exists_slot_regime hd hC hCstar hδ₀ (Cp := Cp)
    (Λ := (4 * A₀ * Cmix / c) ^ 256) (Λ' := 2 * CU ^ 2 / c) (by positivity)
  refine ⟨D₀, fun D hD M hM hlo hhi => ?_⟩
  obtain ⟨-, hl₁, hN1, hNsq, -, hball, hsep, h8ρ, h4ρ, hΛ, -, h4N, hpoly⟩ :=
    hreg D hD M hM hlo hhi
  refine ⟨hNsq, fun J k hJ hk x₀ e₁ e₂ n₀ v g₁ S y ξ K U V t T₀ P W P' d₀ he₁ he₂ he hn₀ hy
    hξS hSC hform hSv hSg hT₀ hT₀P hP0 hPlog hK hW hg₁ hU hV hP' ht hKmesh => ?_⟩
  subst hk
  have hD0 : 0 < D := by linarith
  set l : ℝ := (slotSpacing d Cstar D M : ℝ) with hldef
  set N := blockMeshSide D with hN
  have hσ0 : 0 < D ^ (0.52 : ℝ) := rpow_pos_of_pos hD0 _
  have hl0 : 0 < l := lt_of_le_of_lt (rpow_nonneg hD0.le _) hl₁
  obtain ⟨hP2l, hP2l', hPd⟩ := hpoly P hP0.le hPlog
  have hT₀P2 : T₀ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hT₀ hT₀P 2
  have hsmall := mul_sq_le_rpow_of_sq_le (r₁ := 3 * l / 4) hA₀ hc hCmix hl0
    (hT₀P2.trans hP2l) (by linarith) hΛ
  have hεU : CU * P ^ (d + 1) * D ^ (-(3 / 40 : ℝ)) * W ≤ c * ‖g₁‖ / 2 := by
    rw [rpow_neg hD0.le]
    exact mul_rpow_neg_mul_le hCU hP0 hW hc (rpow_pos_of_pos hD0 _) hg₁ hPd
  obtain ⟨hUs, hVs, hUlo, hUhi, hVlo, hVhi, hKlo, hKhi⟩ := slots_bounds (Cm := Cmix * T₀ ^ 2)
    hn₀ hl0 h8ρ h4ρ hy hA₀ hc hξS hSC hform hSv hSg hK (by linarith) hU hεU hV
  set C₀ := ((1 + d) * Cξ ^ 2 + c / 2) / A₀ / (3 * l / 4) ^ d with hC₀
  have hC₀0 : 0 ≤ C₀ := by
    have : 0 ≤ Cξ ^ 2 := sq_nonneg _
    positivity
  have hblock : ∀ b m m', m ≠ m' → |K (b, m) (b, m')| ≤ C₀ := by
    intro b m m' hmm
    have h₁ : 0 ≤ K (b, m) (b, m') := le_trans (by positivity) (hKlo b m m' hmm)
    rw [abs_of_nonneg h₁]
    exact hKhi b m m' hmm
  have hρσ : ((slotCount d D M : ℝ) - 1) * l + 2 * (√d * D ^ (0.16 : ℝ)) < D ^ (0.52 : ℝ) := by
    linarith
  obtain ⟨hinter, hrow⟩ := slots_row_sums hdim he₁ he₂ he hn₀ hσ0 hl0.le hN1 hJ hsep hy hP' hC₀0
    ht hKmesh hblock
  have hlog : log (4 * N) ≤ log D := by
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    exact log_le_log (by linarith) h4N
  have hε : P' * (slotCount d D M : ℝ) * 2 ^ d *
      (6 ^ d * (2 + 2 * log (4 * N)) / (D ^ (0.52 : ℝ)) ^ d) ≤
      P' * (slotCount d D M : ℝ) * 2 ^ d *
        (6 ^ d * (2 + 2 * log D) / (D ^ (0.52 : ℝ)) ^ d) := by
    gcongr
  refine ⟨fun i => ?_, slot_injective he₁ he₂ he hn₀ hσ0.le hl0 h8ρ hρσ hy,
    fun b m m' hmm => ?_, hUs, hVs, hUlo, hUhi, hVlo, hVhi, hKlo, hKhi,
    fun i => (hinter i).trans hε, fun i => (hrow i).trans (by linarith)⟩
  · rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_slot_sub_le he₁ he₂ hn₀ hσ0.le hl0.le hJ hy i) hball
  · exact hT₀P2.trans (hP2l'.trans (slot_dist_bounds hn₀ hl0.le h8ρ hy b hmm).1)

end SandpileBall
