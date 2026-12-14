import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SandpilePercolationBall.LinearAlgebra.BlockWalksParams

/-!
# The exponents of the slot layout

Section 5 of the proof, paragraph "Choice of positions and conditioning": with
`k = slotCount d D M`, `l = slotSpacing d C_* D M` (display `(k)`), block spacing
`σ = D^{0.52}`, moves of size `ρ = √d D^{0.16}` (the diagonal of a cube of side `D^{0.16}`),
the radius `s = D^{0.74} = D^{37/50}` of `(localgrad)` and the mesh side `N = ⌊D^{0.22} / 8⌋`,
the following hold for all large `D`, uniformly over the band of `M` (`exists_slot_regime`):

* `k ≥ 2`, `k ≤ log D` and `D^{0.2} < l`;
* `N ≥ 1` and `J = N² ≥ D^{0.44} / 256`: `J ≍ D^{0.44}` blocks;
* `2 σ N ≤ s / 4` (the anchors lie in `B_{s/3}`) and `2 σ N + (k - 1) l + ρ < s / 2` (the moved
  slots lie in `B_{s/2}`);
* `2 ((k - 1) l + 2 ρ) ≤ σ` (slots of distinct blocks are `σ / 2`-separated);
* `8 ρ ≤ l` and `4 ρ ≤ δ₀ l` (moves change distances by at most `l / 4` and directions by at
  most `δ₀`), and `Λ ≤ l` for a fixed `Λ`;
* `4 N ≤ D` (so `log (4 N) ≤ log D` in the row sums);
* for `0 ≤ P ≤ (log D)^{C_P}`: `P² ≤ l^{1/256}`, `P² ≤ 3 l / 4` and `Λ' P^{d + 3} ≤ D^{3/40}` for a
  fixed `Λ'`. The first is the condition `T₀² ≤ l^{1/256}` under which the error of `(mixed)` is
  below the main term, the second makes `(mixed)` applicable at separation `≥ 3 l / 4`, and the
  third makes the error of `(localgrad)` at most `c |g₁| / 2`.

## Main definitions

* `SandpileBall.blockMeshSide D = ⌊D^{0.22} / 8⌋`.

## Main statements

* `SandpileBall.exists_slot_regime`: the exponent bookkeeping.
-/

open Real Filter

namespace SandpileBall

/-- The side `N = ⌊D^{0.22} / 8⌋` of the square mesh of blocks. -/
noncomputable def blockMeshSide (D : ℝ) : ℕ := ⌊D ^ (0.22 : ℝ) / 8⌋₊

/-- `A D^a ≤ D^b` for large `D` if `a < b`. -/
lemma eventually_mul_rpow_le (A : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ D : ℝ in atTop, A * D ^ a ≤ D ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop A,
    eventually_gt_atTop 0] with D h hD
  calc A * D ^ a ≤ D ^ (b - a) * D ^ a := mul_le_mul_of_nonneg_right h (rpow_nonneg hD.le a)
    _ = D ^ b := by rw [← rpow_add hD, sub_add_cancel]

/-- `A (log D)^r ≤ D^ε` for large `D` if `A ≥ 0` and `ε > 0`. -/
lemma eventually_mul_log_rpow_le {A : ℝ} (hA : 0 ≤ A) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, A * log D ^ r ≤ D ^ ε := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hε).bound (by positivity : 0 < 1 / (A + 1)),
    eventually_ge_atTop 1] with D h hD
  have hl : 0 ≤ log D ^ r := rpow_nonneg (log_nonneg hD) r
  have hx : 0 ≤ D ^ ε := rpow_nonneg (by linarith) ε
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hx] at h
  calc A * log D ^ r ≤ A * (1 / (A + 1) * D ^ ε) := mul_le_mul_of_nonneg_left h hA
    _ = A / (A + 1) * D ^ ε := by ring
    _ ≤ 1 * D ^ ε := by
        gcongr
        rw [div_le_one (by linarith)]
        linarith
    _ = D ^ ε := one_mul _

/-- **The slot regime.** Let `d ≥ 1`, `C ≥ 0`, `C_* ≥ 1`, `δ₀ > 0`, `Λ' ≥ 0` and `Λ`, `C_P`
real. There is `D₀ ≥ 1` such that for `D ≥ D₀` and every `M ≥ 1` in the band
`100 d log D - C log log D ≤ log M ≤ (log D)^{1.9} + C log log D`, with `k = slotCount d D M`,
`l = slotSpacing d C_* D M`, `N = blockMeshSide D`, `σ = D^{0.52}`, `ρ = √d D^{0.16}` and
`s = D^{37/50}`: `k ≥ 2`, `D^{0.2} < l`, `N ≥ 1`, `D^{0.44} / 256 ≤ N²`, `2 σ N ≤ s / 4`,
`2 σ N + (k - 1) l + ρ < s / 2`, `2 ((k - 1) l + 2 ρ) ≤ σ`, `8 ρ ≤ l`, `4 ρ ≤ δ₀ l`, `Λ ≤ l`,
`k ≤ log D`, `4 N ≤ D`, and for every `0 ≤ P ≤ (log D)^{C_P}`: `P² ≤ l^{1/256}`, `P² ≤ 3 l / 4`
and `Λ' P^{d + 3} ≤ D^{3/40}`. -/
theorem exists_slot_regime {d : ℕ} (hd : 1 ≤ d) {C Cstar Cp δ₀ Λ Λ' : ℝ} (hC : 0 ≤ C)
    (hCstar : 1 ≤ Cstar) (hδ₀ : 0 < δ₀) (hΛ' : 0 ≤ Λ') :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D ≥ D₀, ∀ M : ℝ, 1 ≤ M →
      100 * d * log D - C * log (log D) ≤ log M →
      log M ≤ log D ^ (1.9 : ℝ) + C * log (log D) →
      2 ≤ slotCount d D M ∧ D ^ (0.2 : ℝ) < slotSpacing d Cstar D M ∧
      1 ≤ blockMeshSide D ∧ D ^ (0.44 : ℝ) / 256 ≤ (blockMeshSide D : ℝ) ^ 2 ∧
      2 * D ^ (0.52 : ℝ) * blockMeshSide D ≤ D ^ (37 / 50 : ℝ) / 4 ∧
      2 * D ^ (0.52 : ℝ) * blockMeshSide D +
          ((slotCount d D M : ℝ) - 1) * slotSpacing d Cstar D M + √d * D ^ (0.16 : ℝ) <
        D ^ (37 / 50 : ℝ) / 2 ∧
      2 * (((slotCount d D M : ℝ) - 1) * slotSpacing d Cstar D M +
          2 * (√d * D ^ (0.16 : ℝ))) ≤ D ^ (0.52 : ℝ) ∧
      8 * (√d * D ^ (0.16 : ℝ)) ≤ slotSpacing d Cstar D M ∧
      4 * (√d * D ^ (0.16 : ℝ)) ≤ δ₀ * slotSpacing d Cstar D M ∧
      Λ ≤ slotSpacing d Cstar D M ∧ (slotCount d D M : ℝ) ≤ log D ∧
      4 * (blockMeshSide D : ℝ) ≤ D ∧
      ∀ P : ℝ, 0 ≤ P → P ≤ log D ^ Cp →
        P ^ 2 ≤ (slotSpacing d Cstar D M : ℝ) ^ (1 / 256 : ℝ) ∧
        P ^ 2 ≤ 3 * (slotSpacing d Cstar D M : ℝ) / 4 ∧
        Λ' * P ^ (d + 3) ≤ D ^ (3 / 40 : ℝ) := by
  obtain ⟨D₁, hD₁⟩ := slotCount_slotSpacing_bounds hd hC hCstar (ε := 1 / 2) (by norm_num)
  have hev := (eventually_ge_atTop D₁).and <| (eventually_ge_atTop (1 : ℝ)).and <|
    (eventually_mul_log_rpow_le zero_le_one 1 (by norm_num : (0 : ℝ) < 0.01)).and <|
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.22)).eventually_ge_atTop 16).and <|
    (eventually_mul_rpow_le (8 * √d) (by norm_num : (0.16 : ℝ) < 0.2)).and <|
    (eventually_mul_rpow_le (4 * √d / δ₀) (by norm_num : (0.16 : ℝ) < 0.2)).and <|
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.2)).eventually_ge_atTop Λ).and <|
    (eventually_mul_rpow_le 16 (by norm_num : (0.25 : ℝ) < 37 / 50)).and <|
    (eventually_mul_rpow_le (16 * √d) (by norm_num : (0.16 : ℝ) < 37 / 50)).and <|
    (eventually_mul_rpow_le 4 (by norm_num : (0.25 : ℝ) < 0.52)).and <|
    (eventually_mul_rpow_le (8 * √d) (by norm_num : (0.16 : ℝ) < 0.52)).and <|
    (eventually_mul_log_rpow_le zero_le_one (Cp * 2) (by norm_num : (0 : ℝ) < 1 / 1280)).and <|
    (eventually_mul_rpow_le (4 / 3) (by norm_num : (1 / 1280 : ℝ) < 0.2)).and <|
    eventually_mul_log_rpow_le hΛ' (Cp * ((d + 3 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) < 3 / 40)
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 hev
  refine ⟨max D₀ 1, le_max_right _ _, fun D hD M hM hlo hhi => ?_⟩
  obtain ⟨hDD₁, hD1, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12⟩ :=
    hD₀ D (le_of_max_le_left hD)
  obtain ⟨hk2, hklog, -, -, hl₁, hl₂⟩ := hD₁ D hDD₁ M hM hlo hhi
  have hD0 : 0 < D := by linarith
  have hsq : (0 : ℝ) ≤ √d := Real.sqrt_nonneg _
  set k : ℝ := (slotCount d D M : ℝ) with hkdef
  set l : ℝ := (slotSpacing d Cstar D M : ℝ) with hldef
  set N := blockMeshSide D with hN
  -- the number of slots
  have hk2' : (2 : ℝ) ≤ k := by rw [hkdef]; exact_mod_cast hk2
  have hlog2 : 1 / 2 ≤ log k := by
    have h₁ := Real.one_sub_inv_le_log_of_pos (x := 2) two_pos
    have h₂ : log 2 ≤ log k := log_le_log (by norm_num) hk2'
    norm_num at h₁
    linarith
  have hklogD : k ≤ log D := by
    have : k * (1 / 2) ≤ k * log k := mul_le_mul_of_nonneg_left hlog2 (by linarith)
    linarith
  rw [rpow_one] at E1
  have hk01 : k ≤ D ^ (0.01 : ℝ) := by linarith
  have hl0 : 0 < l := lt_of_le_of_lt (rpow_nonneg hD0.le _) hl₁
  have hkl : k * l ≤ D ^ (0.25 : ℝ) := by
    calc k * l ≤ D ^ (0.01 : ℝ) * D ^ (0.24 : ℝ) := by gcongr
      _ = D ^ (0.25 : ℝ) := by rw [← rpow_add hD0]; norm_num
  have hkl' : (k - 1) * l ≤ D ^ (0.25 : ℝ) := by
    have : (k - 1) * l = k * l - l := by ring
    linarith
  -- the mesh side
  set X := D ^ (0.22 : ℝ) / 8 with hX
  have hX0 : 0 ≤ X := by positivity
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hXN : X < N + 1 := Nat.lt_floor_add_one X
  have hN16 : D ^ (0.22 : ℝ) / 16 ≤ N := by linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNsq : D ^ (0.44 : ℝ) / 256 ≤ (N : ℝ) ^ 2 := by
    have h₁ : D ^ (0.44 : ℝ) / 256 = (D ^ (0.22 : ℝ) / 16) ^ 2 := by
      rw [div_pow, ← rpow_natCast, ← rpow_mul hD0.le]
      norm_num
    rw [h₁]
    exact pow_le_pow_left₀ (by positivity) hN16 2
  have hσN : 2 * D ^ (0.52 : ℝ) * N ≤ D ^ (37 / 50 : ℝ) / 4 := by
    calc 2 * D ^ (0.52 : ℝ) * N ≤ 2 * D ^ (0.52 : ℝ) * X := by gcongr
      _ = (D ^ (0.52 : ℝ) * D ^ (0.22 : ℝ)) / 4 := by rw [hX]; ring
      _ = D ^ (37 / 50 : ℝ) / 4 := by rw [← rpow_add hD0]; norm_num
  have hs0 : 0 < D ^ (37 / 50 : ℝ) := rpow_pos_of_pos hD0 _
  have h4N : 4 * (N : ℝ) ≤ D := by
    have h₁ : D ^ (0.22 : ℝ) ≤ D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    rw [rpow_one] at h₁
    linarith
  -- the polylogarithmic factors
  have hlogD : 0 ≤ log D := log_nonneg hD1
  have hpoly : ∀ P : ℝ, 0 ≤ P → P ≤ log D ^ Cp →
      P ^ 2 ≤ l ^ (1 / 256 : ℝ) ∧ P ^ 2 ≤ 3 * l / 4 ∧ Λ' * P ^ (d + 3) ≤ D ^ (3 / 40 : ℝ) := by
    intro P hP hPC
    have hP2 : P ^ 2 ≤ D ^ (1 / 1280 : ℝ) := by
      calc P ^ 2 ≤ (log D ^ Cp) ^ 2 := pow_le_pow_left₀ hP hPC 2
        _ = log D ^ (Cp * 2) := by
            rw [← rpow_natCast, ← rpow_mul hlogD]
            norm_num
        _ ≤ D ^ (1 / 1280 : ℝ) := by linarith
    refine ⟨hP2.trans ?_, ?_, ?_⟩
    · have h₁ : D ^ (1 / 1280 : ℝ) = (D ^ (0.2 : ℝ)) ^ (1 / 256 : ℝ) := by
        rw [← rpow_mul hD0.le]
        norm_num
      rw [h₁]
      exact rpow_le_rpow (rpow_nonneg hD0.le _) hl₁.le (by norm_num)
    · linarith
    · have h₁ : P ^ (d + 3) ≤ log D ^ (Cp * ((d + 3 : ℕ) : ℝ)) := by
        calc P ^ (d + 3) ≤ (log D ^ Cp) ^ (d + 3) := pow_le_pow_left₀ hP hPC _
          _ = log D ^ (Cp * ((d + 3 : ℕ) : ℝ)) := by
              rw [← rpow_natCast (log D ^ Cp), ← rpow_mul hlogD]
      calc Λ' * P ^ (d + 3) ≤ Λ' * log D ^ (Cp * ((d + 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h₁ hΛ'
        _ ≤ D ^ (3 / 40 : ℝ) := E12
  have hρ0 : 0 ≤ √d * D ^ (0.16 : ℝ) := by positivity
  refine ⟨hk2, hl₁, hN1, hNsq, hσN, ?_, ?_, ?_, ?_, by linarith, hklogD, h4N, hpoly⟩
  · linarith
  · linarith
  · linarith
  · have h₁ : 4 * √d * D ^ (0.16 : ℝ) = δ₀ * (4 * √d / δ₀ * D ^ (0.16 : ℝ)) := by
      field_simp
    calc 4 * (√d * D ^ (0.16 : ℝ)) = δ₀ * (4 * √d / δ₀ * D ^ (0.16 : ℝ)) := by
          rw [← h₁]; ring
      _ ≤ δ₀ * D ^ (0.2 : ℝ) := by gcongr
      _ ≤ δ₀ * l := by gcongr

end SandpileBall
