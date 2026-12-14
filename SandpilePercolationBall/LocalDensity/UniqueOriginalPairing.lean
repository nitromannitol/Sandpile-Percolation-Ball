import SandpilePercolationBall.Green.Flip
import SandpilePercolationBall.Percolation.LaplacianMap

/-!
# Pairing a relation between two dipoles with harmonic functions

Section 6 of the proof, uniqueness of the original after deleting one chosen bond. Let
`v : ℤ^d → ℝ` vanish off a finite set `A`, and suppose that on a finite set `B` containing `A`,
its exit set and the endpoints of two bonds `e₁, e₂`,

  `L v = c₁ b_{e₁} + c₂ b_{e₂} + h`,

where `b_e` is the dipole of the bond `e` (`IsDipoleRelation`). In the application `v = w' - w`
is the difference of two killed solutions, `L` is the Laplacian of the reference configuration,
and `h = h'_out - h_out` is the difference of the exterior Laplacians.

* **Pairing identity** (`sum_laplacian_mul_eq_zero`): if `Q` is harmonic at the sites of `A`,
  then `∑_{x ∈ B} L v (x) Q(x) = 0`. Indeed, with `Q̃ = Q 1_B`, symmetry of the Laplacian on
  functions vanishing off `B` gives `∑_B Q̃ L v = ∑_B v L Q̃`, and `L Q̃ = L Q = 0` on `A`
  since `B` contains the neighbours of `A`.
* Pairing the relation with `Q` (`IsDipoleRelation.pairing_eq_zero`) gives
  `c₁ D_{e₁} Q + c₂ D_{e₂} Q + ∑_{x ∈ B} h(x) Q(x) = 0`, where `D_e Q = Q(x) - Q(x + eᵢ)` for
  `e = (x, i)`. Hence, writing `m = ∑_{x ∈ B} |h(x)|`:
  - if `|Q| ≤ M` on the support of `h` in `B`, then `|c₁ D_{e₁} Q + c₂ D_{e₂} Q| ≤ M m`
    (`IsDipoleRelation.abs_pairing_le`);
  - if `Φ : ℤ^d → ℝ^d` is harmonic at the sites of `A` and `|Φ - Φ(z₀)| ≤ M` on the support of `h`
    in `B`, then `|c₁ D_{e₁} Φ + c₂ D_{e₂} Φ| ≤ M m` (`IsDipoleRelation.norm_pairing_le`), by
    pairing with `⟪u, Φ - Φ(z₀)⟫` for `u = c₁ D_{e₁} Φ + c₂ D_{e₂} Φ`.
* If `h` is carried in `B` by a finite set `E` on which `|h| ≤ ε`, then `m ≤ |E| ε`
  (`sum_abs_le_card_mul_of_ne_zero`).
-/

open Finset InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### The pairing identity -/

/-- **Pairing identity.** Let `v` vanish off a finite set `A` and let `Q` be harmonic at the sites
of `A`. If the finite set `B` contains `A` and its exit set, then `∑_{x ∈ B} L v (x) Q(x) = 0`. -/
theorem sum_laplacian_mul_eq_zero {A B : Finset (Site d)} {v Q : Site d → ℝ}
    (hv : ∀ x ∉ A, v x = 0) (hAB : A ⊆ B) (hexit : exitSet ω A ⊆ B)
    (hQ : ∀ x ∈ A, laplacian ω Q x = 0) :
    ∑ x ∈ B, laplacian ω v x * Q x = 0 := by
  classical
  set Q' : Site d → ℝ := fun x => if x ∈ B then Q x else 0 with hQ'
  have hQ'B : ∀ x, x ∉ B → Q' x = 0 := fun x hx => by simp only [hQ', hx, ↓reduceIte]
  have hvB : ∀ x, x ∉ B → v x = 0 := fun x hx => hv x fun h => hx (hAB h)
  have hcomm := sum_mul_laplacian_comm (ω := ω) hQ'B hvB
  calc ∑ x ∈ B, laplacian ω v x * Q x = ∑ x ∈ B, Q' x * laplacian ω v x :=
        sum_congr rfl fun x hx => by simp only [hQ', hx, ↓reduceIte, mul_comm]
    _ = ∑ x ∈ B, v x * laplacian ω Q' x := hcomm
    _ = 0 := sum_eq_zero fun x _ => by
        by_cases hxA : x ∈ A
        · have hL : laplacian ω Q' x = laplacian ω Q x := by
            refine laplacian_congr (by simp only [hQ', hAB hxA, ↓reduceIte]) fun y hxy => ?_
            have hyB : y ∈ B := by
              by_cases hyA : y ∈ A
              · exact hAB hyA
              · exact hexit (mem_exitSet_of_openAdj hxA hxy hyA)
            simp only [hQ', hyB, ↓reduceIte]
          rw [hL, hQ x hxA, mul_zero]
        · rw [hv x hxA, zero_mul]

/-- If `h` is carried in `B` by a finite set `E` on which `|h| ≤ ε`, then
`∑_{x ∈ B} |h(x)| ≤ |E| ε`. -/
theorem sum_abs_le_card_mul_of_ne_zero {B E : Finset (Site d)} {h : Site d → ℝ}
    (hE : ∀ x ∈ B, h x ≠ 0 → x ∈ E) {ε : ℝ} (hε : ∀ x ∈ E, |h x| ≤ ε) :
    ∑ x ∈ B, |h x| ≤ E.card * ε := by
  classical
  calc ∑ x ∈ B, |h x| = ∑ x ∈ B.filter (fun x => h x ≠ 0), |h x| :=
        (sum_filter_of_ne fun x _ hx => abs_ne_zero.1 hx).symm
    _ ≤ ∑ x ∈ E, |h x| := sum_le_sum_of_subset_of_nonneg
        (fun x hx => hE x (mem_filter.1 hx).1 (mem_filter.1 hx).2) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ _x ∈ E, ε := sum_le_sum hε
    _ = E.card * ε := by rw [sum_const, nsmul_eq_mul]

/-! ### A relation between two dipoles -/

/-- `L v = c₁ b_{e₁} + c₂ b_{e₂} + h` on a finite set `B` which contains a finite set `A` off which
`v` vanishes, the exit set of `A` and the endpoints of the bonds `e₁` and `e₂`; here `b_e` is the
dipole of the bond `e`. -/
structure IsDipoleRelation (ω : Config d) (A B : Finset (Site d)) (v h : Site d → ℝ)
    (e₁ e₂ : Bond d) (c₁ c₂ : ℝ) : Prop where
  eq_zero_of_notMem : ∀ x ∉ A, v x = 0
  subset : A ⊆ B
  exitSet_subset : exitSet ω A ⊆ B
  fst_mem_left : e₁.1 ∈ B
  snd_mem_left : e₁.1 + unitVec e₁.2 ∈ B
  fst_mem_right : e₂.1 ∈ B
  snd_mem_right : e₂.1 + unitVec e₂.2 ∈ B
  laplacian_eq : ∀ x ∈ B, laplacian ω v x = c₁ * bondDipole e₁ x + c₂ * bondDipole e₂ x + h x

namespace IsDipoleRelation

variable {A B : Finset (Site d)} {v h : Site d → ℝ} {e₁ e₂ : Bond d} {c₁ c₂ : ℝ}

/-- **Pairing the relation with a harmonic function.** If `L v = c₁ b_{e₁} + c₂ b_{e₂} + h` on `B`
and `Q` is harmonic at the sites of `A`, then
`c₁ D_{e₁} Q + c₂ D_{e₂} Q + ∑_{x ∈ B} h(x) Q(x) = 0`. -/
theorem pairing_eq_zero (hrel : IsDipoleRelation ω A B v h e₁ e₂ c₁ c₂) {Q : Site d → ℝ}
    (hQ : ∀ x ∈ A, laplacian ω Q x = 0) :
    c₁ * bondDiff Q e₁ + c₂ * bondDiff Q e₂ + ∑ x ∈ B, h x * Q x = 0 := by
  have h0 := sum_laplacian_mul_eq_zero hrel.eq_zero_of_notMem hrel.subset hrel.exitSet_subset hQ
  rw [sum_congr rfl fun x hx => by rw [hrel.laplacian_eq x hx]] at h0
  have h₁ := sum_mul_dipole hrel.fst_mem_left hrel.snd_mem_left Q
  have h₂ := sum_mul_dipole hrel.fst_mem_right hrel.snd_mem_right Q
  have hexp : ∑ x ∈ B, (c₁ * bondDipole e₁ x + c₂ * bondDipole e₂ x + h x) * Q x =
      c₁ * ∑ x ∈ B, Q x * bondDipole e₁ x + c₂ * ∑ x ∈ B, Q x * bondDipole e₂ x +
        ∑ x ∈ B, h x * Q x := by
    simp only [add_mul, sum_add_distrib, mul_sum]
    congr 2 <;> exact sum_congr rfl fun x _ => by ring
  rw [hexp] at h0
  simpa only [bondDipole, bondDiff, h₁, h₂] using h0

/-- **The jet of a harmonic function seen by the two dipoles.** If `L v = c₁ b_{e₁} + c₂ b_{e₂} + h`
on `B`, `Q` is harmonic at the sites of `A` and `|Q| ≤ M` at the sites of `B` where `h ≠ 0`, then
`|c₁ D_{e₁} Q + c₂ D_{e₂} Q| ≤ M ∑_{x ∈ B} |h(x)|`. -/
theorem abs_pairing_le (hrel : IsDipoleRelation ω A B v h e₁ e₂ c₁ c₂) {Q : Site d → ℝ}
    (hQ : ∀ x ∈ A, laplacian ω Q x = 0) {M : ℝ} (hM : ∀ x ∈ B, h x ≠ 0 → |Q x| ≤ M) :
    |c₁ * bondDiff Q e₁ + c₂ * bondDiff Q e₂| ≤ M * ∑ x ∈ B, |h x| := by
  have h0 := hrel.pairing_eq_zero hQ
  rw [show c₁ * bondDiff Q e₁ + c₂ * bondDiff Q e₂ = -∑ x ∈ B, h x * Q x by linarith, abs_neg,
    mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  by_cases hx0 : h x = 0
  · simp only [hx0, abs_zero, zero_mul, mul_zero, le_refl]
  · rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM x hx hx0) (abs_nonneg _)

/-- **The jet of a harmonic vector field seen by the two dipoles.** If
`L v = c₁ b_{e₁} + c₂ b_{e₂} + h` on `B`, `Φ : ℤ^d → ℝ^d` is harmonic at the sites of `A` and
`|Φ - Φ(z₀)| ≤ M` at the sites of `B` where `h ≠ 0`, with `M ≥ 0`, then
`|c₁ D_{e₁} Φ + c₂ D_{e₂} Φ| ≤ M ∑_{x ∈ B} |h(x)|`, where `D_e Φ = Φ(x) - Φ(x + eᵢ)` for
`e = (x, i)`. -/
theorem norm_pairing_le (hrel : IsDipoleRelation ω A B v h e₁ e₂ c₁ c₂) {Φ : Site d → Space d}
    (hΦ : ∀ x ∈ A, laplacian ω Φ x = 0) {z₀ : Site d} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x ∈ B, h x ≠ 0 → ‖Φ x - Φ z₀‖ ≤ M) :
    ‖c₁ • (Φ e₁.1 - Φ (e₁.1 + unitVec e₁.2)) + c₂ • (Φ e₂.1 - Φ (e₂.1 + unitVec e₂.2))‖ ≤
      M * ∑ x ∈ B, |h x| := by
  set u := c₁ • (Φ e₁.1 - Φ (e₁.1 + unitVec e₁.2)) + c₂ • (Φ e₂.1 - Φ (e₂.1 + unitVec e₂.2))
    with hu
  set m := ∑ x ∈ B, |h x|
  have hm : 0 ≤ m := sum_nonneg fun x _ => abs_nonneg _
  set Q : Site d → ℝ := fun x => ⟪u, Φ x - Φ z₀⟫_ℝ with hQdef
  have hQ : ∀ x ∈ A, laplacian ω Q x = 0 := fun x hx => by
    have h₁ := map_laplacian (innerSL ℝ u) ω (fun y => Φ y - Φ z₀) x
    rw [laplacian_sub_apply, laplacian_const, hΦ x hx, sub_zero, map_zero] at h₁
    simpa only [innerSL_apply_apply] using h₁.symm
  have hQb : ∀ x ∈ B, h x ≠ 0 → |Q x| ≤ ‖u‖ * M := fun x hx hx0 =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM x hx hx0) (norm_nonneg _))
  have h₁ := hrel.abs_pairing_le hQ hQb
  have hD : ∀ j : Bond d, bondDiff Q j = ⟪u, Φ j.1 - Φ (j.1 + unitVec j.2)⟫_ℝ := fun j => by
    simp only [bondDiff, hQdef, ← inner_sub_right, sub_sub_sub_cancel_right]
  rw [hD, hD, ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, ← hu,
    real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h₁
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [sq, mul_assoc] at h₁
    exact le_of_mul_le_mul_left h₁ hpos

end IsDipoleRelation

end SandpileBall
