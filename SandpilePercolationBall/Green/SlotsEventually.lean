import SandpilePercolationBall.Green.SlotsBounds
import SandpilePercolationBall.Green.SlotsRowSums
import SandpilePercolationBall.Green.SlotsRegime

/-!
# The bounds `(slots)` for all large `D`

Section 5 of the proof, paragraph "Choice of positions and conditioning", assembled in the
source's regime. Fix the constants: `A₀ = d ω_d a` and `C_mix` of `(mixed)`, `C_U` of
`(localgrad)`, and `c, C_ξ, δ₀` of the chosen neighbourhood `S` of lift increments (Section 5,
"A supply of bonds"). For `D` large and `M` in the band, take `k = slotCount d D M`,
`l = slotSpacing d C_* D M`, `J ≤ N²` blocks with `N = blockMeshSide D ≥ D^{0.22} / 16`, the
slots `SandpileBall.slotPoint` with block spacing `σ = D^{0.52}` along the unit normal `n₀`, each
moved by at most `√d D^{0.16}`. Suppose `(mixed)` with error `C_mix T₀² r^{-d - 1/128}` within
the blocks, `0 ≤ T₀ ≤ P ≤ (log D)^{C_P}`, `(localgrad)` with error `C_U P^{d+1} D^{-3/40} W` and
`|g₁| ≥ W / (C_U P²)`, and `|K i j| ≤ P' (d₀ ∨ |y i - y j|)^{-d}` between blocks. Then
(`exists_slots_bounds`):

* the moved slots are distinct, lie in `B_{s/2}(x₀)`, `s = D^{37/50}`, and two slots of one block
  are at distance at least `T₀²` (so `(mixed)` applies);
* `(slots)`: `U`, `V` have constant signs on each block, `c |g₁| / 2 ≤ |U i| ≤ (C_ξ + c/2) |g₁|`,
  `c ≤ |V i| ≤ C_ξ |v|`, and `c / (2 A₀) (k l)^{-d} ≤ K_ij ≤ C₀ = C' (3 l / 4)^{-d}` within a block;
* the row sums of `|t i K i j|` between blocks are at most
  `ε = P' k 2^d 6^d (2 + 2 log D) D^{-0.52 d}`, and all off-diagonal row sums at most
  `(k - 1) C₀ + ε`;

which are the hypotheses on the kernel and the arrays of
`SandpileBall.norm_blockExpect_exp_walk_phase_le`; moreover `N² ≥ D^{0.44} / 256`.

## Main statements

* `SandpileBall.mul_rpow_neg_mul_le`: the error of `(localgrad)` against `c |g₁| / 2`.
* `SandpileBall.exists_slots_bounds`: the bounds `(slots)` and the row sums for large `D`.
-/

open Finset Real RealInnerProductSpace

namespace SandpileBall

/-- **The error of `(localgrad)`.** Let `C_U, P, c, D' > 0`, `W ≥ 0`, `W / (C_U P²) ≤ G` and
`(2 C_U² / c) P^{d+3} ≤ D'`. Then `C_U P^{d+1} D'⁻¹ W ≤ c G / 2`. -/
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

/-- **The bounds `(slots)` for large `D`.** Let `E` have dimension `d ≥ 1`, and let `C ≥ 0`,
`C_* ≥ 1`, `A₀ > 0`, `C_mix ≥ 0`, `C_U > 0`, `c > 0`, `δ₀ > 0`, `C_ξ`, `C_P` be fixed. There is
`D₀` such that for `D ≥ D₀` and `M ≥ 1` in the band, with `k = slotCount d D M`,
`l = slotSpacing d C_* D M` and `N = blockMeshSide D`: `N² ≥ D^{0.44} / 256`, and for `J ≤ N²`
blocks whose slots `y` are those of `slotPoint` (spacing `D^{0.52}`, normal `n₀`) moved by at most
`√d D^{0.16}`, under the hypotheses on `S`, `(mixed)` within blocks with error
`C_mix T₀² r^{-d - 1/128}`, `0 ≤ T₀ ≤ P ≤ (log D)^{C_P}`, `0 < P`, `(localgrad)` with error
`C_U P^{d+1} D^{-3/40} W` and `|g₁| ≥ W / (C_U P²)`, `V i = ⟪v, ξ i⟫`, `|t i| ≤ 1` and
`|K i j| ≤ P' (d₀ ∨ |y i - y j|)^{-d}` between blocks: the slots are distinct and lie in
`B_{D^{37/50}/2}(x₀)`, slots of one block are at distance `≥ T₀²`, `U` and `V` have constant signs
on each block, `c |g₁| / 2 ≤ |U i| ≤ (C_ξ + c / 2) |g₁|`, `c ≤ |V i| ≤ C_ξ |v|`,
`c / (2 A₀) (k l)^{-d} ≤ K_ij ≤ C₀ = ((1 + d) C_ξ² + c / 2) / A₀ (3 l / 4)^{-d}` within blocks,
the row sums of `|t i K i j|` between blocks are at most
`ε = P' k 2^d 6^d (2 + 2 log D) (D^{0.52})^{-d}`, and all off-diagonal ones at most
`(k - 1) C₀ + ε`. -/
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
