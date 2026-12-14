import SandpilePercolationBall.Green.SlotsEventually
import SandpilePercolationBall.Percolation.CancelReveal

/-!
# The bounds `(slots)` in the form used for one block expectation

The bounds `(slots)` of `exists_slots_bounds`, for `k = n + 1` slots per block and `N²` blocks,
with the mixed asymptotics of the rescaled kernel `λ K` (constant `A₀ / λ`, error
`λ (C_mix + 1) T₀² r^{-d - 1/128}`), the local gradient error `(C₅ + 1) P^{d+1} D^{-3/40} W`,
the coupling between blocks `λ (P₀ + 1) (d₀ ∨ |y_i - y_j|)^{-d}`, and a unit vector `v`.
-/

open Finset Real
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **The bounds `(slots)` for one block expectation.** For `d ≥ 1` and fixed constants, for `D`
large and `M ≥ 1` in the band, with `k = n + 1` slots per block, `l = slotSpacing d C_* D M` and
`N = blockMeshSide D`: `N² ≥ D^{0.44} / 256`, and for slots `y` within `√d D^{0.16}` of
`slotPoint`, increments `ξ` in a set `S` on which the pair form is at least `c` near `n₀` and
`⟪·, v⟫`, `⟪·, g₁ / |g₁|⟫` have fixed signs, the matrices `K` with the mixed asymptotics within
blocks and the coupling bound between blocks, `U` close to `⟪g₁, ξ⟫`, `V = ⟪v, ξ⟫` and `|t| ≤ 1`
satisfy the sign, size, kernel and row-sum bounds of `(slots)`. -/
theorem exists_slots_reveal (hd : 1 ≤ d) {C Cstar Cp A₀ Cmix C5 c Cξ lam : ℝ} (hC : 0 ≤ C)
    (hCstar : 1 ≤ Cstar) (hA₀ : 0 < A₀) (hCmix : 0 ≤ Cmix) (hC5 : 0 ≤ C5) (hc : 0 < c)
    (hlam : 0 < lam) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, ∀ M : ℝ, 1 ≤ M →
      100 * d * log D - C * log (log D) ≤ log M →
      log M ≤ log D ^ (1.9 : ℝ) + C * log (log D) →
      D ^ (0.44 : ℝ) / 256 ≤ (blockMeshSide D : ℝ) ^ 2 ∧
      ∀ n : ℕ, slotCount d D M = n + 1 →
      ∀ (x₀ e₁ e₂ n₀ v g₁ : Space d) (S : Set (Space d))
        (yE ξ : Fin (blockMeshSide D * blockMeshSide D) × Fin (n + 1) → Space d)
        (T₀ P W P₀ d₀ : ℝ),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫ = 0 → ‖n₀‖ = 1 → ‖v‖ = 1 →
      (∀ i, ‖yE i - slotPoint x₀ e₁ e₂ n₀ (D ^ (0.52 : ℝ)) (slotSpacing d Cstar D M)
        (blockMeshSide D) i.1 i.2‖ ≤ √(d : ℝ) * D ^ (0.16 : ℝ)) →
      (∀ i, ξ i ∈ S) → (∀ ζ ∈ S, ‖ζ‖ ≤ Cξ) →
      (∀ ζ ∈ S, ∀ ζ' ∈ S, ∀ w : Space d, ‖w - n₀‖ ≤ c / 2 →
        c ≤ ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫) →
      ((∀ ζ ∈ S, c ≤ ⟪ζ, v⟫) ∨ ∀ ζ ∈ S, ⟪ζ, v⟫ ≤ -c) →
      ((∀ ζ ∈ S, c ≤ ⟪ζ, ‖g₁‖⁻¹ • g₁⟫) ∨ ∀ ζ ∈ S, ⟪ζ, ‖g₁‖⁻¹ • g₁⟫ ≤ -c) →
      0 ≤ T₀ → T₀ ≤ P → 0 < P → P ≤ log D ^ Cp → 0 ≤ W → W / ((C5 + 1) * P ^ 2) ≤ ‖g₁‖ →
      0 ≤ P₀ →
      ∀ (K : Fin (blockMeshSide D * blockMeshSide D) × Fin (n + 1) →
          Fin (blockMeshSide D * blockMeshSide D) × Fin (n + 1) → ℝ)
        (U V t : Fin (blockMeshSide D * blockMeshSide D) × Fin (n + 1) → ℝ),
      (∀ b m m', m ≠ m' →
        |K (b, m) (b, m') - (⟪ξ (b, m), ξ (b, m')⟫ -
            d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
              ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) /
            (A₀ / lam * dist (yE (b, m)) (yE (b, m')) ^ d)| ≤
          lam * (Cmix + 1) * T₀ ^ 2 * dist (yE (b, m)) (yE (b, m')) ^ (-(d : ℝ) - 1 / 128)) →
      (∀ i, |U i - ⟪g₁, ξ i⟫| ≤ (C5 + 1) * (P ^ (d + 1) * D ^ (-(3 / 40 : ℝ)) * W)) →
      (∀ i, V i = ⟪v, ξ i⟫) → (∀ i, |t i| ≤ 1) →
      (∀ i j, i.1 ≠ j.1 → |K i j| ≤ lam * (P₀ + 1) * meshKernel yE d₀ d i j) →
      (∀ b, (∀ m, 0 ≤ U (b, m)) ∨ ∀ m, U (b, m) ≤ 0) ∧
      (∀ b, (∀ m, 0 ≤ V (b, m)) ∨ ∀ m, V (b, m) ≤ 0) ∧
      (∀ i, c * ‖g₁‖ / 2 ≤ |U i|) ∧ (∀ i, |U i| ≤ (Cξ + c / 2) * ‖g₁‖) ∧
      (∀ i, c ≤ |V i|) ∧ (∀ i, |V i| ≤ Cξ) ∧
      (∀ b m m', m ≠ m' → c / (2 * (A₀ / lam)) /
        (((n : ℝ) + 1) * (slotSpacing d Cstar D M : ℝ)) ^ d ≤ K (b, m) (b, m')) ∧
      (∀ b m m', m ≠ m' → K (b, m) (b, m') ≤
        ((1 + d) * Cξ ^ 2 + c / 2) / (A₀ / lam) / (3 * (slotSpacing d Cstar D M : ℝ) / 4) ^ d) ∧
      (∀ i, ∑ j with j.1 ≠ i.1, |t i * K i j| ≤
        lam * (P₀ + 1) * ((n : ℝ) + 1) * 2 ^ d * (6 ^ d * (2 + 2 * log D) / (D ^ (0.52 : ℝ)) ^ d)) ∧
      ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤
        ((n : ℝ) + 1 - 1) *
          (((1 + d) * Cξ ^ 2 + c / 2) / (A₀ / lam) / (3 * (slotSpacing d Cstar D M : ℝ) / 4) ^ d) +
        lam * (P₀ + 1) * ((n : ℝ) + 1) * 2 ^ d *
          (6 ^ d * (2 + 2 * log D) / (D ^ (0.52 : ℝ)) ^ d) := by
  obtain ⟨D₀, hD₀⟩ := exists_slots_bounds (E := Space d) hd finrank_euclideanSpace_fin (C := C)
    (Cstar := Cstar) (Cp := Cp) (A₀ := A₀ / lam) (Cmix := lam * (Cmix + 1)) (CU := C5 + 1)
    (c := c) (Cξ := Cξ) (δ₀ := c / 2) hC hCstar (div_pos hA₀ hlam)
    (mul_nonneg hlam.le (by linarith)) (by linarith) hc (by linarith)
  refine ⟨D₀, fun D hD M hM hlo hhi => ?_⟩
  obtain ⟨hNsq, hslots⟩ := hD₀ D hD M hM hlo hhi
  refine ⟨hNsq, fun n hn x₀ e₁ e₂ n₀ v g₁ S yE ξ T₀ P W P₀ d₀ he₁ he₂ he hn₀ hv hy hξS hSC
    hform hSv hSg hT₀ hT₀P hP0 hPlog hW hg₁ hP₀ K U V t hK hU hV ht hKm => ?_⟩
  obtain ⟨-, -, -, hUsg, hVsg, hUlo, hUhi, hVlo, hVhi, hKlo, hKhi, hinter, hrow⟩ :=
    hslots _ (n + 1) le_rfl hn.symm x₀ e₁ e₂ n₀ v g₁ S yE ξ K U V t T₀ P W (lam * (P₀ + 1)) d₀
      he₁ he₂ he hn₀ hy hξS hSC (fun ζ hζ ζ' hζ' w _ hw => hform ζ hζ ζ' hζ' w hw) hSv hSg
      hT₀ hT₀P hP0 hPlog hK hW hg₁ (fun i => (hU i).trans_eq (by ring)) hV
      (mul_nonneg hlam.le (by linarith)) ht hKm
  refine ⟨hUsg, hVsg, hUlo, hUhi, hVlo, fun i => by simpa [hv] using hVhi i,
    fun b m m' h => ?_, hKhi, fun i => ?_, fun i => ?_⟩
  · have := hKlo b m m' h
    push_cast at this
    exact this
  · have := hinter i
    push_cast at this
    exact this
  · have := hrow i
    push_cast at this
    exact this

end SandpileBall
