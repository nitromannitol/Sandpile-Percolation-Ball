import SandpilePercolationBall.Percolation.BondSupplyBypass
import SandpilePercolationBall.Percolation.BondSupplySupport
import SandpilePercolationBall.Green.FlipLift
import SandpilePercolationBall.Green.FlipResistance

/-!
# Closing a bond with a bypass moves the drops

Section 5 of the proof, "A supply of bonds". Let `e₂ = (x₂, l)` be an open bond of the infinite
cluster `V` with a bypass of length at most `B`, and let `ω'` be `ω` with `e₂` closed. The bypass
keeps the infinite cluster unchanged, and the flip formula for coordinate lifts
(`flip_formula_lift_greenFunction`) gives, for every bond `e₁` with both endpoints in `V`,

  `ξ'_{e₁} = ξ_{e₁} + K₁₂ / (1 - K₂₂) · ξ_{e₂}`,

where `ξ`, `ξ'` are the drops of coordinate lifts of `ω`, `ω'`, and `K_{ij} = b_iᵀ G b_j` is the
kernel of the normalized Green function `g` of `ω` (`bondKernel`). The effective resistance
`K₂₂` is at most `B / (1 + B)` by the bypass, so `1 - K₂₂ ≥ 1 / (1 + B)`
(`liftDrop_deletion`).

Also: almost surely, a nonzero drop across an open bond of `V` forces a bypass
(`ae_exists_hasBypass_of_liftDrop_ne_zero`): closing the bond cannot leave two infinite
components, by finite energy and the uniqueness of the infinite cluster, and summing the
harmonicity of the lift over a finite component gives a zero drop.

## Main definitions

* `bondKernel g i j = b_iᵀ G b_j`.

## Main results

* `liftDrop_deletion`: the deletion identity.
* `ae_exists_hasBypass_of_liftDrop_ne_zero`: nonzero drops have bypasses.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- The kernel `K_{ij} = b_iᵀ G b_j = D_i (g(·, x_j) - g(·, y_j))` of a Green function `g`, for
bonds `i` and `j = (x_j, l)` with `y_j = x_j + e_l`. -/
noncomputable def bondKernel (g : Site d → Site d → ℝ) (i j : Bond d) : ℝ :=
  bondDiff (fun x => g x j.1 - g x (j.1 + unitVec j.2)) i

/-- The kernel is the mixed second difference `D_j D_i g`. -/
theorem bondKernel_eq_bondDiff_bondDiff (g : Site d → Site d → ℝ) (i j : Bond d) :
    bondKernel g i j = bondDiff (fun y => bondDiff (fun x => g x y) i) j := by
  simp only [bondKernel, bondDiff]
  ring

/-- **Deletion of a bond with a bypass.** Let `g` be a normalized Green function of `ω` with
`(dg)` beyond `T`, and let all scales `s ≥ T₀` be good at some center. Let `e₂` be an open bond
of the infinite cluster with a bypass of length at most `B`, `ω'` the configuration with `e₂`
closed, and `Φ`, `Φ'` coordinate lifts of `ω`, `ω'`. Then `K₂₂ ≤ B / (1 + B)` and for every bond
`e₁` with both endpoints in the infinite cluster,
`D_{e₁} Φ' = D_{e₁} Φ + K₁₂ / (1 - K₂₂) · D_{e₂} Φ`. -/
theorem liftDrop_deletion (hd : 2 ≤ d) {a θ C₀ Cg : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {z : Site d} {T₀ : ℝ} (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s)
    {e₁ e₂ : Bond d} (he₂ : ω e₂ = true) (hx₂ : e₂.1 ∈ infiniteCluster ω) {B : ℕ}
    (hB : HasBypass ω e₂ B) (hx₁ : e₁.1 ∈ infiniteCluster ω)
    (hy₁ : e₁.1 + unitVec e₁.2 ∈ infiniteCluster ω) {z₁ z₂ : Site d}
    {Φ Φ' : Site d → Space d} (hΦ : IsCoordinateLift ω z₁ Φ)
    (hΦ' : IsCoordinateLift (Function.update ω e₂ false) z₂ Φ') :
    bondKernel g e₂ e₂ ≤ B / (1 + B) ∧
      Φ' e₁.1 - Φ' (e₁.1 + unitVec e₁.2) = (Φ e₁.1 - Φ (e₁.1 + unitVec e₁.2)) +
        (bondKernel g e₁ e₂ / (1 - bondKernel g e₂ e₂)) • (Φ e₂.1 - Φ (e₂.1 + unitVec e₂.2)) := by
  classical
  set ω' := Function.update ω e₂ false with hω'
  have hy₂ : e₂.1 + unitVec e₂.2 ∈ infiniteCluster ω :=
    mem_infiniteCluster_of_openAdj hx₂ ⟨e₂.2, Or.inl ⟨rfl, he₂⟩⟩
  have hV : infiniteCluster ω' = infiniteCluster ω := infiniteCluster_update_false hB
  have hJ : ∀ j ∉ ({e₂} : Finset (Bond d)), ω' j = ω j := fun j hj =>
    Function.update_of_ne (Finset.notMem_singleton.1 hj) _ _
  have hJV : ∀ j ∈ ({e₂} : Finset (Bond d)), j.1 ∈ infiniteCluster ω ∧
      j.1 + unitVec j.2 ∈ infiniteCluster ω := fun j hj => by
    rw [Finset.mem_singleton.1 hj]
    exact ⟨hx₂, hy₂⟩
  obtain ⟨c, hc⟩ := flip_formula_lift_greenFunction hd ha hθ C₀ Cg hg hG hgood hJ hJV hV hΦ hΦ'
  have hσ : flipSign ω ω' e₂ = -1 := by
    simp [flipSign, hω', he₂]
  simp only [Finset.sum_singleton, hσ, neg_one_mul, neg_smul, sub_neg_eq_add] at hc
  -- the resistance bound
  obtain ⟨q, hqe, hqB⟩ := hB
  have hK₂ : bondKernel g e₂ e₂ ≤ B / (1 + B) :=
    hg.effResistance_le_of_open_bypass hd hx₂ he₂ q hqe (by exact_mod_cast hqB)
  refine ⟨hK₂, ?_⟩
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hpos : 0 < 1 - bondKernel g e₂ e₂ := by
    have : (B : ℝ) / (1 + B) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  obtain ⟨ξ₂', hξ₂'⟩ : ∃ v : Space d, v = Φ' e₂.1 - Φ' (e₂.1 + unitVec e₂.2) := ⟨_, rfl⟩
  rw [← hξ₂'] at hc
  -- the drop across `e₂` after closing it
  have h₃ : (1 - bondKernel g e₂ e₂) • ξ₂' = Φ e₂.1 - Φ (e₂.1 + unitVec e₂.2) := by
    have h₂ : ξ₂' = (Φ e₂.1 - Φ (e₂.1 + unitVec e₂.2)) + bondKernel g e₂ e₂ • ξ₂' := by
      conv_lhs => rw [hξ₂', hc _ hx₂, hc _ hy₂]
      simp only [bondKernel, bondDiff, sub_smul]
      abel
    rw [sub_smul, one_smul]
    nth_rewrite 1 [h₂]
    abel
  rw [hc _ hx₁, hc _ hy₁, ← h₃, smul_smul, div_mul_cancel₀ _ hpos.ne']
  simp only [bondKernel, bondDiff, sub_smul]
  abel

/-! ### Nonzero drops have a bypass -/

/-- **Nonzero drops have a bypass.** Almost surely, every open bond `e` of the infinite cluster
across which the drop of the coordinate lift is nonzero has a bypass: the endpoints of `e` are
joined by an open path avoiding `e`. -/
theorem ae_exists_hasBypass_of_liftDrop_ne_zero (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∀ᵐ ω ∂percolation d p, ∀ e : Bond d, ω e = true → e.1 ∈ infiniteCluster ω →
      liftDrop ω e ≠ 0 → ∃ B : ℕ, HasBypass ω e B := by
  have hθ := percolationProbability_pos (by omega) hgood
  have hp₀ := pos_of_percolationProbability_pos hθ
  filter_upwards [ae_coordinateLiftsUnique hd hκ hgood hdens hgreen,
    ae_forall_update hp₀ hp₁ (ae_reachable_of_mem_infiniteCluster hgood)] with ω ⟨hU, Φ, hΦ⟩
    hreach e he hx hne
  refine exists_hasBypass_of_ne he hx (hreach e false) (Φ := Φ) hΦ.laplacian_eq_zero fun h => ?_
  have hy : e.1 + unitVec e.2 ∈ infiniteCluster ω :=
    mem_infiniteCluster_of_openAdj hx ⟨e.2, Or.inl ⟨rfl, he⟩⟩
  exact hne (by rw [liftDrop_eq hU hΦ hx hy, h, sub_self])

end SandpileBall
