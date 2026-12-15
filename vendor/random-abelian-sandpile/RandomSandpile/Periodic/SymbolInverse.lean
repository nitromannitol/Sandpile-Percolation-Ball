/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/SymbolInverse.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.SymbolBlock


open SandpileBall

/-!
# The inverse symbol near the origin

Eliminating the zero-sum block `H θ` of `SymbolBlock.lean` by the Schur complement gives the
expansion `T(θ)⁻¹ = (p θ)⁻¹ • J₀ + O(‖θ‖⁻¹)` near `0`.

## Main results

* `PeriodicGraph.exists_norm_symbol_inv_sub_le`,
  `PeriodicGraph.exists_norm_symbol_inv_entry_sub_le`:
  the expansion `‖T(θ)⁻¹ - (p θ)⁻¹ • J₀‖ ≤ C / ‖θ‖` near `0`.
-/

namespace RandomSandpile

namespace PeriodicGraph

open Complex
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ} {F A : Type*}

/-! ### Expansion of the inverse symbol near the origin -/

section Expansion

variable [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)

theorem symbolQuadForm_smul (c : F → Fin d → ℝ) (r : ℝ) (θ : Fin d → ℝ) :
    G.symbolQuadForm c (r • θ) = r ^ 2 * G.symbolQuadForm c θ := by
  simp only [symbolQuadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem continuous_symbolQuadForm (c : F → Fin d → ℝ) :
    Continuous (G.symbolQuadForm c) := by
  have hfun : G.symbolQuadForm c =
      fun θ => (1 / 2 : ℝ) * ∑ a : A, (θ ⬝ᵥ G.arrowVec c a) * (θ ⬝ᵥ G.arrowVec c a) :=
    funext fun θ => G.dotProduct_bMatrix_mulVec c θ θ
  rw [hfun]
  refine continuous_const.mul (continuous_finsetSum _ fun a _ => ?_)
  have hdot : Continuous fun θ : Fin d → ℝ => θ ⬝ᵥ G.arrowVec c a :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
  exact hdot.mul hdot

theorem symbolQuadForm_pos (hc : G.IsConnected) (c : F → Fin d → ℝ) {θ : Fin d → ℝ} (hθ : θ ≠ 0) :
    0 < G.symbolQuadForm c θ := by
  have hpos := (G.bMatrix_posDef hc c).dotProduct_mulVec_pos hθ
  have hstar : star θ = θ := by ext i; simp
  simpa [symbolQuadForm, hstar] using hpos

/-- Coercivity of `p θ = θ ⬝ᵥ B *ᵥ θ`: there is `cB > 0` with `cB * ‖θ‖² ≤ p θ` for all `θ`. -/
theorem exists_symbolQuadForm_ge (hc : G.IsConnected) (c : F → Fin d → ℝ) :
    ∃ cB > 0, ∀ θ : Fin d → ℝ, cB * ‖θ‖ ^ 2 ≤ G.symbolQuadForm c θ := by
  by_cases hne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty
  · obtain ⟨ζ₀, hζ₀_mem, hζ₀_min⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hne
        (G.continuous_symbolQuadForm c).continuousOn
    have hζ₀_norm : ‖ζ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₀_mem
    have hζ₀_ne : ζ₀ ≠ 0 := by intro h; rw [h, norm_zero] at hζ₀_norm; norm_num at hζ₀_norm
    have hcB_pos : 0 < G.symbolQuadForm c ζ₀ := G.symbolQuadForm_pos hc c hζ₀_ne
    refine ⟨G.symbolQuadForm c ζ₀, hcB_pos, fun θ => ?_⟩
    by_cases hθ : θ = 0
    · subst hθ; simp [symbolQuadForm]
    · have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.2 hθ
      let ζ : Fin d → ℝ := ‖θ‖⁻¹ • θ
      have hζ_mem : ζ ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      have hθ_eq : θ = ‖θ‖ • ζ := by
        simp [ζ, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      rw [hθ_eq, G.symbolQuadForm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hnorm_pos]
      have hζ_norm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_mem
      rw [hζ_norm, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (hζ₀_min hζ_mem) (sq_nonneg ‖θ‖)
  · refine ⟨1, one_pos, fun θ => ?_⟩
    have hθ0 : θ = 0 := by
      by_contra hθ
      have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.2 hθ
      apply hne
      refine ⟨‖θ‖⁻¹ • θ, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    subst hθ0
    simp [symbolQuadForm]

theorem norm_zeroSumEmbed_le [Fintype F] (i₀ : F) (w : {i : F // i ≠ i₀} → ℂ) (i : F) :
    ‖zeroSumEmbed i₀ w i‖ ≤ max 1 (Fintype.card {k : F // k ≠ i₀} : ℝ) * ‖w‖ := by
  by_cases hi : i = i₀
  · rw [hi, zeroSumEmbed_self, norm_neg]
    calc ‖∑ j : {k : F // k ≠ i₀}, w j‖
        ≤ ∑ j : {k : F // k ≠ i₀}, ‖w j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : {k : F // k ≠ i₀}, ‖w‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm w j
      _ = (Fintype.card {k : F // k ≠ i₀} : ℝ) * ‖w‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ max 1 (Fintype.card {k : F // k ≠ i₀} : ℝ) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)
  · rw [zeroSumEmbed_ne hi]
    calc ‖w ⟨i, hi⟩‖ ≤ 1 * ‖w‖ := by rw [one_mul]; exact norm_le_pi_norm w ⟨i, hi⟩
      _ ≤ max 1 (Fintype.card {k : F // k ≠ i₀} : ℝ) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)

theorem norm_mulVec_le_card_mul_norm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖M *ᵥ v‖ ≤ (Fintype.card ι : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖∑ j : ι, M i j * v j‖
      ≤ ∑ j : ι, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm _ j).trans (norm_le_pi_norm M i))
          (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖M‖ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem norm_dotProduct_le_card_mul_norm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖u ⬝ᵥ v‖ ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by
  calc ‖∑ j : ι, u j * v j‖
      ≤ ∑ j : ι, ‖u j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u j) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Expansion of `T(θ)⁻¹` near `θ = 0` in the entrywise sup norm (`Matrix.Norms.Elementwise`):
there are `δ, C > 0` such that `‖T(θ)⁻¹ - (p θ)⁻¹ • J₀‖ ≤ C / ‖θ‖` for `0 < ‖θ‖ ≤ δ`. -/
theorem exists_norm_symbol_inv_sub_le [Fintype F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ δ > 0, ∃ C > 0, ∀ θ : Fin d → ℝ, 0 < ‖θ‖ → ‖θ‖ ≤ δ →
      ‖(G.symbol θ)⁻¹ - (G.symbolQuadForm c θ)⁻¹ • allOnesMatrix F‖ ≤ C / ‖θ‖ := by
  let i₀ : F := Classical.arbitrary F
  obtain ⟨cB, hcB_pos, hcB⟩ := G.exists_symbolQuadForm_ge hc c
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le1, M, hM_pos, hH⟩ := G.exists_conjBlockH_inv_bound hc hb hd c i₀
  obtain ⟨δ₂, hδ₂_pos, _, Cs, hCs_pos, hschur⟩ :=
    G.exists_norm_schurComp_sub_le hc hb hd hh i₀
  obtain ⟨CB, hCB_pos, hB⟩ := G.exists_norm_conjBlockB_le hb c i₀
  obtain ⟨CC, hCC_pos, hC⟩ := G.exists_norm_conjBlockC_le hh i₀
  let m : ℝ := (Fintype.card F : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.2 Fintype.card_pos
  have hm_ge1 : 1 ≤ m := Nat.one_le_cast.2 Fintype.card_pos
  have hmC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let n : ℝ := (Fintype.card {k : F // k ≠ i₀} : ℝ)
  let δ := min (min δ₁ δ₂) (cB / (2 * m * Cs))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans hδ₁_le1)
  let C_α : ℝ := 2 * m * Cs / cB ^ 2 + (2 * m / cB) * (2 * n ^ 2 * CB * M)
  let K_α : ℝ := 1 / cB + C_α
  let K_w : ℝ := n * M * (2 + K_α * CC)
  let C₁ : ℝ := C_α + max 1 n * K_w
  let Lc : ℝ := ∑ i : F, ∑ j : F, ∑ k : Fin d, |c j k - c i k|
  let C₂ : ℝ := (Lc * Real.exp Lc) / cB
  refine ⟨δ, hδ_pos, C₁ + C₂ + 1, by positivity, fun θ hθ_pos hθ_le => ?_⟩
  have hθ_le1 : ‖θ‖ ≤ 1 := hθ_le.trans hδ_le1
  have hθ_δ₁ : ‖θ‖ ≤ δ₁ := hθ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ_δ₂ : ‖θ‖ ≤ δ₂ := hθ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ_s : ‖θ‖ ≤ cB / (2 * m * Cs) := hθ_le.trans (min_le_right _ _)
  obtain ⟨hH_det, hH_norm⟩ := hH θ hθ_δ₁
  obtain ⟨_, hs_err⟩ := hschur θ hθ_δ₂
  have hp_ge : cB * ‖θ‖ ^ 2 ≤ G.symbolQuadForm c θ := hcB θ
  have hp_pos : 0 < G.symbolQuadForm c θ := lt_of_lt_of_le (by positivity) hp_ge
  have hs_err_half : ‖G.schurComp c i₀ θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)‖ ≤
      G.symbolQuadForm c θ / (2 * m) := by
    have h1 : Cs * ‖θ‖ ≤ cB / (2 * m) := by
      have := mul_le_mul_of_nonneg_left hθ_s hCs_pos.le
      rwa [show Cs * (cB / (2 * m * Cs)) = cB / (2 * m) by field_simp [hCs_pos.ne', hm_pos.ne']]
        at this
    calc ‖G.schurComp c i₀ θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)‖
        ≤ Cs * ‖θ‖ ^ 3 := hs_err
      _ = (Cs * ‖θ‖) * ‖θ‖ ^ 2 := by ring
      _ ≤ (cB / (2 * m)) * ‖θ‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖θ‖)
      _ = (cB * ‖θ‖ ^ 2) / (2 * m) := by ring
      _ ≤ G.symbolQuadForm c θ / (2 * m) := div_le_div_of_nonneg_right hp_ge (by positivity)
  have hs_norm_ge : G.symbolQuadForm c θ / (2 * m) ≤ ‖G.schurComp c i₀ θ‖ := by
    have htri := norm_sub_norm_le ((G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ))
      (G.schurComp c i₀ θ)
    have hpm : ‖(G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)‖ =
        G.symbolQuadForm c θ / m := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos, Complex.norm_natCast]
    rw [hpm, norm_sub_rev] at htri
    have hdiff : G.symbolQuadForm c θ / m - G.symbolQuadForm c θ / (2 * m) =
        G.symbolQuadForm c θ / (2 * m) := by field_simp [hm_pos.ne']; ring
    linarith
  have hs_norm_ge_cB : (cB / (2 * m)) * ‖θ‖ ^ 2 ≤ ‖G.schurComp c i₀ θ‖ := by
    calc (cB / (2 * m)) * ‖θ‖ ^ 2 = (cB * ‖θ‖ ^ 2) / (2 * m) := by ring
      _ ≤ G.symbolQuadForm c θ / (2 * m) := div_le_div_of_nonneg_right hp_ge (by positivity)
      _ ≤ ‖G.schurComp c i₀ θ‖ := hs_norm_ge
  have hs_pos : 0 < ‖G.schurComp c i₀ θ‖ := lt_of_lt_of_le (by positivity) hs_norm_ge_cB
  have hs_ne : G.schurComp c i₀ θ ≠ 0 := norm_pos_iff.1 hs_pos
  have hs_inv_le : ‖(G.schurComp c i₀ θ)⁻¹‖ ≤ (2 * m / cB) / ‖θ‖ ^ 2 := by
    rw [norm_inv]
    have h := inv_anti₀ (by positivity : (0 : ℝ) < (cB / (2 * m)) * ‖θ‖ ^ 2) hs_norm_ge_cB
    refine h.trans_eq ?_
    field_simp [hcB_pos.ne', hm_pos.ne', hθ_pos.ne']
  have hs_inv_m_sub : ‖(G.schurComp c i₀ θ)⁻¹ * (Fintype.card F : ℂ)⁻¹ -
      ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ ≤ (2 * m * Cs / cB ^ 2) / ‖θ‖ := by
    have hpC : ((G.symbolQuadForm c θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp_pos.ne'
    have hident : (G.schurComp c i₀ θ)⁻¹ * (Fintype.card F : ℂ)⁻¹ -
        ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹ =
        ((G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ) - G.schurComp c i₀ θ) /
          (G.schurComp c i₀ θ * (G.symbolQuadForm c θ : ℂ)) := by
      field_simp [hs_ne, hmC, hpC]
    rw [hident, norm_div, norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp_pos]
    have hden_ge : (cB ^ 2 / (2 * m)) * ‖θ‖ ^ 4 ≤
        ‖G.schurComp c i₀ θ‖ * G.symbolQuadForm c θ := by
      calc (cB ^ 2 / (2 * m)) * ‖θ‖ ^ 4
          = ((cB / (2 * m)) * ‖θ‖ ^ 2) * (cB * ‖θ‖ ^ 2) := by ring
        _ ≤ ‖G.schurComp c i₀ θ‖ * G.symbolQuadForm c θ :=
            mul_le_mul hs_norm_ge_cB hp_ge (by positivity) hs_pos.le
    calc ‖G.schurComp c i₀ θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)‖ /
            (‖G.schurComp c i₀ θ‖ * G.symbolQuadForm c θ)
        ≤ (Cs * ‖θ‖ ^ 3) / ((cB ^ 2 / (2 * m)) * ‖θ‖ ^ 4) :=
          div_le_div₀ (by positivity) hs_err (by positivity) hden_ge
      _ = (2 * m * Cs / cB ^ 2) / ‖θ‖ := by
          field_simp [hcB_pos.ne', hm_pos.ne', hθ_pos.ne']
  have hinv_eq := G.symbol_inv_eq_conj_schurInvMatrix c i₀ θ hH_det hs_ne
  rw [hinv_eq]
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  have h_entry : (conjDiag c θ * G.schurInvMatrix c i₀ θ * conjDiagInv c θ -
      (G.symbolQuadForm c θ)⁻¹ • allOnesMatrix F) i j =
      offsetPhase c i θ * (G.schurInvMatrix c i₀ θ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) *
        offsetPhase c j (-θ) +
      (offsetPhase c i θ * offsetPhase c j (-θ) - 1) * ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹ := by
    simp only [Matrix.sub_apply, conjDiag, conjDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.smul_apply, allOnesMatrix, Matrix.of_apply, Complex.real_smul, mul_one,
      Complex.ofReal_inv]
    ring
  rw [h_entry]
  -- Bound on `schurInvMatrix c i₀ θ i j - p(θ)⁻¹`
  have hschur_ij : ‖G.schurInvMatrix c i₀ θ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ ≤
      C₁ / ‖θ‖ := by
    let y : {k : F // k ≠ i₀} → ℂ :=
      fun k => (if k.1 = j then (1 : ℂ) else 0) - (Fintype.card F : ℂ)⁻¹
    let α : ℂ :=
      (G.schurComp c i₀ θ)⁻¹ *
        ((Fintype.card F : ℂ)⁻¹ - G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y))
    let w : {k : F // k ≠ i₀} → ℂ :=
      (G.conjBlockH c i₀ θ)⁻¹ *ᵥ (y - α • G.conjBlockC c i₀ θ)
    change ‖(α + zeroSumEmbed i₀ w i) - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ ≤ C₁ / ‖θ‖
    have hy_norm : ‖y‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro k
      calc ‖(if k.1 = j then (1 : ℂ) else 0) - (Fintype.card F : ℂ)⁻¹‖
          ≤ ‖(if k.1 = j then (1 : ℂ) else 0)‖ + ‖(Fintype.card F : ℂ)⁻¹‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
            refine add_le_add ?_ ?_
            · split_ifs <;> simp
            · rw [norm_inv, Complex.norm_natCast]
              exact inv_le_one_of_one_le₀ hm_ge1
        _ = 2 := by norm_num
    have hHy : ‖(G.conjBlockH c i₀ θ)⁻¹ *ᵥ y‖ ≤ 2 * n * M := by
      calc ‖(G.conjBlockH c i₀ θ)⁻¹ *ᵥ y‖
          ≤ n * ‖(G.conjBlockH c i₀ θ)⁻¹‖ * ‖y‖ := norm_mulVec_le_card_mul_norm _ _
        _ ≤ n * M * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hH_norm (by positivity))
            hy_norm (norm_nonneg _) (by positivity)
        _ = 2 * n * M := by ring
    have hbHy : ‖G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y)‖ ≤
        2 * n ^ 2 * CB * M * ‖θ‖ := by
      calc ‖G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y)‖
          ≤ n * ‖G.conjBlockB c i₀ θ‖ * ‖(G.conjBlockH c i₀ θ)⁻¹ *ᵥ y‖ :=
            norm_dotProduct_le_card_mul_norm _ _
        _ ≤ n * (CB * ‖θ‖) * (2 * n * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hB θ hθ_le1) (by positivity))
              hHy (norm_nonneg _) (by positivity)
        _ = 2 * n ^ 2 * CB * M * ‖θ‖ := by ring
    have hα_sub : ‖α - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ ≤ C_α / ‖θ‖ := by
      have hα_eq : α - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹ =
          ((G.schurComp c i₀ θ)⁻¹ * (Fintype.card F : ℂ)⁻¹ - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) -
            (G.schurComp c i₀ θ)⁻¹ * (G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y)) := by
        simp only [α]; ring
      rw [hα_eq]
      have hterm2 : ‖(G.schurComp c i₀ θ)⁻¹ *
          (G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y))‖ ≤
          ((2 * m / cB) * (2 * n ^ 2 * CB * M)) / ‖θ‖ := by
        rw [norm_mul]
        calc ‖(G.schurComp c i₀ θ)⁻¹‖ *
                ‖G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y)‖
            ≤ ((2 * m / cB) / ‖θ‖ ^ 2) * (2 * n ^ 2 * CB * M * ‖θ‖) :=
              mul_le_mul hs_inv_le hbHy (norm_nonneg _) (by positivity)
          _ = ((2 * m / cB) * (2 * n ^ 2 * CB * M)) / ‖θ‖ := by
              field_simp [hθ_pos.ne']
      calc ‖((G.schurComp c i₀ θ)⁻¹ * (Fintype.card F : ℂ)⁻¹ -
              ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) -
            (G.schurComp c i₀ θ)⁻¹ *
              (G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y))‖
          ≤ ‖(G.schurComp c i₀ θ)⁻¹ * (Fintype.card F : ℂ)⁻¹ -
              ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ +
            ‖(G.schurComp c i₀ θ)⁻¹ *
              (G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y))‖ := norm_sub_le _ _
        _ ≤ (2 * m * Cs / cB ^ 2) / ‖θ‖ + ((2 * m / cB) * (2 * n ^ 2 * CB * M)) / ‖θ‖ :=
            add_le_add hs_inv_m_sub hterm2
        _ = C_α / ‖θ‖ := by simp only [C_α]; ring
    have hα_norm : ‖α‖ ≤ K_α / ‖θ‖ ^ 2 := by
      have hp_inv_le : ‖((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ ≤ (1 / cB) / ‖θ‖ ^ 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
        have h := inv_anti₀ (by positivity : (0 : ℝ) < cB * ‖θ‖ ^ 2) hp_ge
        refine h.trans_eq ?_
        field_simp [hcB_pos.ne', hθ_pos.ne']
      have hCα_sq : C_α / ‖θ‖ ≤ C_α / ‖θ‖ ^ 2 := by
        have hsq : ‖θ‖ ^ 2 ≤ ‖θ‖ := by nlinarith [norm_nonneg θ]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      calc ‖α‖ = ‖(α - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) +
              ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ := by ring_nf
        _ ≤ ‖α - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ +
            ‖((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ := norm_add_le _ _
        _ ≤ C_α / ‖θ‖ + (1 / cB) / ‖θ‖ ^ 2 := add_le_add hα_sub hp_inv_le
        _ ≤ C_α / ‖θ‖ ^ 2 + (1 / cB) / ‖θ‖ ^ 2 := add_le_add hCα_sq le_rfl
        _ = K_α / ‖θ‖ ^ 2 := by simp only [K_α]; ring
    have hαC : ‖α • G.conjBlockC c i₀ θ‖ ≤ K_α * CC := by
      rw [norm_smul]
      calc ‖α‖ * ‖G.conjBlockC c i₀ θ‖ ≤ (K_α / ‖θ‖ ^ 2) * (CC * ‖θ‖ ^ 2) :=
            mul_le_mul hα_norm (hC θ hθ_le1) (norm_nonneg _) (by positivity)
        _ = K_α * CC := by field_simp [hθ_pos.ne']
    have hw_norm : ‖w‖ ≤ K_w := by
      calc ‖w‖ ≤ n * ‖(G.conjBlockH c i₀ θ)⁻¹‖ * ‖y - α • G.conjBlockC c i₀ θ‖ :=
            norm_mulVec_le_card_mul_norm _ _
        _ ≤ n * M * (2 + K_α * CC) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hH_norm (by positivity))
              ((norm_sub_le _ _).trans (add_le_add hy_norm hαC)) (norm_nonneg _) (by positivity)
        _ = K_w := rfl
    have hzw : ‖zeroSumEmbed i₀ w i‖ ≤ (max 1 n * K_w) / ‖θ‖ := by
      have h1 : ‖zeroSumEmbed i₀ w i‖ ≤ max 1 n * K_w :=
        (norm_zeroSumEmbed_le i₀ w i).trans (mul_le_mul_of_nonneg_left hw_norm (by positivity))
      exact h1.trans ((le_div_iff₀ hθ_pos).2 (mul_le_of_le_one_right (by positivity) hθ_le1))
    calc ‖(α + zeroSumEmbed i₀ w i) - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖
        = ‖(α - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) + zeroSumEmbed i₀ w i‖ := by ring_nf
      _ ≤ ‖α - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ + ‖zeroSumEmbed i₀ w i‖ := norm_add_le _ _
      _ ≤ C_α / ‖θ‖ + (max 1 n * K_w) / ‖θ‖ := add_le_add hα_sub hzw
      _ = C₁ / ‖θ‖ := by simp only [C₁]; ring
  -- Bound on `(offsetPhase c i θ * offsetPhase c j (-θ) - 1) * p(θ)⁻¹`
  have hphase_diff : ‖(offsetPhase c i θ * offsetPhase c j (-θ) - 1) *
      ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ ≤ C₂ / ‖θ‖ := by
    let v : Fin d → ℝ := fun k => c j k - c i k
    have hexp : offsetPhase c i θ * offsetPhase c j (-θ) =
        Complex.exp (-((v ⬝ᵥ θ : ℝ) : ℂ) * I) := by
      unfold offsetPhase
      rw [← Complex.exp_add, dotProduct_neg]
      congr 1
      have hdot : c i ⬝ᵥ θ + -(c j ⬝ᵥ θ) = -(v ⬝ᵥ θ) := by
        simp only [dotProduct, v, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hdotC := congrArg (fun r : ℝ => (r : ℂ) * I) hdot
      push_cast at hdotC ⊢
      linear_combination hdotC
    have hsub1 : offsetPhase c i θ * offsetPhase c j (-θ) - 1 =
        -((v ⬝ᵥ θ : ℝ) : ℂ) * expRem1 (v ⬝ᵥ θ) := by
      rw [hexp]
      have h := one_sub_exp_neg_mul_I (v ⬝ᵥ θ)
      linear_combination -h
    have hv_le : ∑ k : Fin d, |v k| ≤ Lc := by
      have h1 : ∑ k : Fin d, |c j k - c i k| ≤ ∑ j' : F, ∑ k : Fin d, |c j' k - c i k| :=
        Finset.single_le_sum (f := fun j' : F => ∑ k : Fin d, |c j' k - c i k|)
          (fun j' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j' : F, ∑ k : Fin d, |c j' k - c i k| ≤
          ∑ i' : F, ∑ j' : F, ∑ k : Fin d, |c j' k - c i' k| :=
        Finset.single_le_sum (f := fun i' : F => ∑ j' : F, ∑ k : Fin d, |c j' k - c i' k|)
          (fun i' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
      exact h1.trans h2
    have hdot : |v ⬝ᵥ θ| ≤ Lc * ‖θ‖ :=
      (abs_dotProduct_le_sum_abs_mul_norm v θ).trans
        (mul_le_mul_of_nonneg_right hv_le (norm_nonneg θ))
    have hdot1 : |v ⬝ᵥ θ| ≤ Lc := hdot.trans (mul_le_of_le_one_right (by positivity) hθ_le1)
    rw [hsub1, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
    have hp_inv : (G.symbolQuadForm c θ)⁻¹ ≤ (cB * ‖θ‖ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hp_ge
    calc |v ⬝ᵥ θ| * ‖expRem1 (v ⬝ᵥ θ)‖ * (G.symbolQuadForm c θ)⁻¹
        ≤ (Lc * ‖θ‖) * Real.exp Lc * (cB * ‖θ‖ ^ 2)⁻¹ := by
          refine mul_le_mul ?_ hp_inv (inv_nonneg.2 hp_pos.le) (by positivity)
          exact mul_le_mul hdot ((norm_expRem1_le _).trans (Real.exp_le_exp.2 hdot1))
            (norm_nonneg _) (by positivity)
      _ = C₂ / ‖θ‖ := by
          simp only [C₂]
          field_simp [hcB_pos.ne', hθ_pos.ne']
  have hterm1 : ‖offsetPhase c i θ *
      (G.schurInvMatrix c i₀ θ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) *
      offsetPhase c j (-θ)‖ ≤ C₁ / ‖θ‖ := by
    rw [norm_mul, norm_mul, norm_offsetPhase, norm_offsetPhase, one_mul, mul_one]
    exact hschur_ij
  calc ‖offsetPhase c i θ *
          (G.schurInvMatrix c i₀ θ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) *
          offsetPhase c j (-θ) +
        (offsetPhase c i θ * offsetPhase c j (-θ) - 1) * ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖
      ≤ ‖offsetPhase c i θ *
          (G.schurInvMatrix c i₀ θ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) *
          offsetPhase c j (-θ)‖ +
        ‖(offsetPhase c i θ * offsetPhase c j (-θ) - 1) * ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ :=
        norm_add_le _ _
    _ ≤ C₁ / ‖θ‖ + C₂ / ‖θ‖ := add_le_add hterm1 hphase_diff
    _ ≤ (C₁ + C₂ + 1) / ‖θ‖ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hθ_pos.le

/-- Entrywise form of the inverse symbol expansion near `θ = 0`, independent of any matrix norm. -/
theorem exists_norm_symbol_inv_entry_sub_le [Fintype F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ δ > 0, ∃ C > 0, ∀ θ : Fin d → ℝ, 0 < ‖θ‖ → ‖θ‖ ≤ δ → ∀ i j : F,
      ‖(G.symbol θ)⁻¹ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹‖ ≤ C / ‖θ‖ := by
  obtain ⟨δ, hδ, C, hC, hbound⟩ := G.exists_norm_symbol_inv_sub_le hc hb hd hh
  refine ⟨δ, hδ, C, hC, fun θ hθ0 hθδ i j => ?_⟩
  have h1 : ‖((G.symbol θ)⁻¹ - (G.symbolQuadForm c θ)⁻¹ • allOnesMatrix F) i j‖ ≤
      ‖(G.symbol θ)⁻¹ - (G.symbolQuadForm c θ)⁻¹ • allOnesMatrix F‖ :=
    Matrix.norm_entry_le_entrywise_sup_norm _
  have h2 := h1.trans (hbound θ hθ0 hθδ)
  simpa [Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix, Matrix.of_apply, Complex.real_smul,
    Complex.ofReal_inv] using h2

end Expansion

end PeriodicGraph

end RandomSandpile
