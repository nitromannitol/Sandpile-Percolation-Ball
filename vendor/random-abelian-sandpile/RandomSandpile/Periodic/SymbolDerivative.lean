/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/SymbolDerivative.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.SymbolInverse


set_option maxSynthPendingDepth 3

open SandpileBall

/-!
# Derivative bounds for the inverse symbol

Rescaling `θ = t • ζ` gives a smooth extension of `t² • T(t • ζ)⁻¹` to `t = 0` with value
`(p ζ)⁻¹ • J₀`, which implies the derivative bounds `O_a(‖θ‖⁻¹⁻ᵃ)` for the error of the
expansion of `SymbolInverse.lean`.

## Main definitions

* `PeriodicGraph.rescaledSymbolInv`: the smooth extension of `(t, ζ) ↦ t² • T(t • ζ)⁻¹` to `t = 0`.

## Main results

* `PeriodicGraph.exists_rescaledSymbolInv_smooth`,
  `PeriodicGraph.exists_norm_iteratedFDeriv_symbol_inv_sub_le`,
  `PeriodicGraph.exists_norm_iteratedFDeriv_symbol_inv_entry_sub_le`: smooth extension of
  `t² • T(t • ζ)⁻¹` to `t = 0` and iterated derivative bounds `O_a(‖θ‖⁻¹⁻ᵃ)`.
-/

namespace RandomSandpile

namespace PeriodicGraph

open Complex
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ} {F A : Type*}

/-! ### Smooth extension of `t² T(t ζ)⁻¹` and derivative bounds -/

section DerivativeBounds

/-- Linear isometry equivalence between `Matrix ι κ ℂ` (with entrywise sup norm) and
`ι → κ → ℂ`. -/
def matrixPiLinearIsometryEquiv (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix ι κ ℂ ≃ₗᵢ[ℝ] (ι → κ → ℂ) where
  toFun M i j := M i j
  invFun M := Matrix.of M
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' M := by
    change ‖(fun i j => M i j)‖ = ‖M‖
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]
      intro j
      exact Matrix.norm_entry_le_entrywise_sup_norm M
    · rw [Matrix.norm_le_iff (norm_nonneg (fun i j => M i j))]
      intro i j
      exact (norm_le_pi_norm (fun j => M i j) j).trans (norm_le_pi_norm (fun i j => M i j) i)

theorem contDiffOn_matrix_iff {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {U : Set E}
    {M : E → Matrix ι κ ℂ} :
    ContDiffOn ℝ n M U ↔ ∀ i j, ContDiffOn ℝ n (fun x => M x i j) U := by
  constructor
  · intro hM i j
    have hpi : ContDiffOn ℝ n (fun x => matrixPiLinearIsometryEquiv ι κ (M x)) U :=
      (matrixPiLinearIsometryEquiv ι κ).contDiff.comp_contDiffOn hM
    exact ((contDiffOn_pi.1 ((contDiffOn_pi.1 hpi) i)) j)
  · intro h
    have hpi : ContDiffOn ℝ n (fun x i j => M x i j) U :=
      contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => h i j
    exact (matrixPiLinearIsometryEquiv ι κ).symm.contDiff.comp_contDiffOn hpi

private theorem contDiff_finset_prod {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {s : Finset ι}
    {f : ι → E → ℂ} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ n fun _ : E => (1 : ℂ))
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem contDiff_matrix_det {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {M : E → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiff ℝ n (fun x => M x i j)) :
    ContDiff ℝ n (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finset_prod fun i _ => hM (σ i) i)

theorem contDiff_matrix_adjugate_entry {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {M : E → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiff ℝ n (fun x => M x i j)) (i j : ι) :
    ContDiff ℝ n (fun x => (M x).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiff_matrix_det fun r s => ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]
    exact hM r s

theorem contDiffOn_matrix_inv_entry {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {U : Set E} {M : E → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiff ℝ n (fun x => M x i j)) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ n (fun x => (M x)⁻¹ i j) U := by
  have heq : Set.EqOn (fun x => (M x)⁻¹ i j)
      (fun x => ((M x).det)⁻¹ * (M x).adjugate i j) U := by
    intro x _
    dsimp only
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine ContDiffOn.congr ?_ heq
  exact ((contDiff_matrix_det hM).contDiffOn.inv hdet).mul
    (contDiff_matrix_adjugate_entry hM i j).contDiffOn

/-- Precomposition of an `a`-multilinear map on `ℝ × E` with `inr : E →L[ℝ] ℝ × E`, as a
continuous linear map of norm at most `1`. -/
noncomputable def compInrCLM {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (a : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin a => ℝ × E) H →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin a => E) H :=
  LinearMap.mkContinuous
    { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E)
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl }
    1 (fun M => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg M) fun v => ?_
      calc ‖M (fun i => (0, v i))‖
          ≤ ‖M‖ * ∏ i, ‖((0 : ℝ), v i)‖ := M.le_opNorm _
        _ = ‖M‖ * ∏ i, ‖v i‖ := by
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [Prod.norm_def])

/-- The `a`-th partial Fréchet derivative in the second variable `ζ` equals the full `a`-th
Fréchet derivative restricted to `{0} × E`. -/
theorem iteratedFDeriv_comp_prod_mk_right {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {W : Set (ℝ × E)} (hW : IsOpen W)
    {f : ℝ × E → H} {a : ℕ} (hf : ContDiffOn ℝ a f W) {t : ℝ} {ζ : E} (hmem : (t, ζ) ∈ W) :
    iteratedFDeriv ℝ a (fun ζ' => f (t, ζ')) ζ =
      compInrCLM a (iteratedFDeriv ℝ a f (t, ζ)) := by
  induction a generalizing ζ with
  | zero =>
    ext v
    simp [compInrCLM, iteratedFDeriv_zero_apply]
  | succ a ih =>
    have hf_le : ContDiffOn ℝ a f W := hf.of_le (by exact_mod_cast Nat.le_succ a)
    have hU_open : IsOpen {ζ' : E | (t, ζ') ∈ W} :=
      hW.preimage (continuous_const.prodMk continuous_id)
    have hev : iteratedFDeriv ℝ a (fun ζ'' => f (t, ζ'')) =ᶠ[nhds ζ]
        fun ζ' => compInrCLM a (iteratedFDeriv ℝ a f (t, ζ')) := by
      filter_upwards [hU_open.mem_nhds hmem] with ζ' hζ'
      exact ih hf_le hζ'
    have hdiff_fa : DifferentiableAt ℝ (iteratedFDeriv ℝ a f) (t, ζ) := by
      have hat : ContDiffAt ℝ 1 (iteratedFDeriv ℝ a f) (t, ζ) :=
        (hf.contDiffAt (hW.mem_nhds hmem)).iteratedFDeriv_right (i := a) (m := 1) (by
          rw [add_comm]; exact le_rfl)
      exact hat.differentiableAt one_ne_zero
    have hprod : HasFDerivAt (fun ζ' : E => (t, ζ')) (ContinuousLinearMap.inr ℝ ℝ E) ζ :=
      (hasFDerivAt_const (𝕜 := ℝ) t ζ).prodMk (hasFDerivAt_id (𝕜 := ℝ) ζ)
    have hcomp : HasFDerivAt (fun ζ' : E => compInrCLM a (iteratedFDeriv ℝ a f (t, ζ')))
        ((compInrCLM a).comp ((fderiv ℝ (iteratedFDeriv ℝ a f) (t, ζ)).comp
          (ContinuousLinearMap.inr ℝ ℝ E))) ζ :=
      (compInrCLM (E := E) (H := H) a).hasFDerivAt.comp ζ
        (hdiff_fa.hasFDerivAt.comp ζ hprod)
    ext v
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, compInrCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.inr_apply]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := (t, ζ))
      (m := fun i => ((0 : ℝ), v i))).symm

/-- Scaling identity for `iteratedFDeriv`:
`D^a (ζ' ↦ f (t • ζ')) ζ = t^a • D^a f (t • ζ)` on an open domain of smoothness. -/
theorem iteratedFDeriv_comp_const_smul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {V : Set E} (hV : IsOpen V) {f : E → H} {a : ℕ}
    (hf : ContDiffOn ℝ a f V) (t : ℝ) {ζ : E} (hmem : t • ζ ∈ V) :
    iteratedFDeriv ℝ a (fun ζ' => f (t • ζ')) ζ =
      (t ^ a) • iteratedFDeriv ℝ a f (t • ζ) := by
  induction a generalizing ζ with
  | zero =>
    ext v
    simp [iteratedFDeriv_zero_apply]
  | succ a ih =>
    have hf_le : ContDiffOn ℝ a f V := hf.of_le (by exact_mod_cast Nat.le_succ a)
    have hU_open : IsOpen {ζ' : E | t • ζ' ∈ V} :=
      hV.preimage (continuous_const_smul t)
    have hev : iteratedFDeriv ℝ a (fun ζ'' => f (t • ζ'')) =ᶠ[nhds ζ]
        fun ζ' => (t ^ a) • iteratedFDeriv ℝ a f (t • ζ') := by
      filter_upwards [hU_open.mem_nhds hmem] with ζ' hζ'
      exact ih hf_le hζ'
    have hdiff_fa : DifferentiableAt ℝ (iteratedFDeriv ℝ a f) (t • ζ) := by
      have hat : ContDiffAt ℝ 1 (iteratedFDeriv ℝ a f) (t • ζ) :=
        (hf.contDiffAt (hV.mem_nhds hmem)).iteratedFDeriv_right (i := a) (m := 1) (by
          rw [add_comm]; exact le_rfl)
      exact hat.differentiableAt one_ne_zero
    have hsmul : HasFDerivAt (fun ζ' : E => t • ζ') (t • ContinuousLinearMap.id ℝ E) ζ :=
      (hasFDerivAt_id ζ).const_smul t
    have hcomp : HasFDerivAt (fun ζ' : E => (t ^ a) • iteratedFDeriv ℝ a f (t • ζ'))
        ((t ^ a) • ((fderiv ℝ (iteratedFDeriv ℝ a f) (t • ζ)).comp
          (t • ContinuousLinearMap.id ℝ E))) ζ :=
      (hdiff_fa.hasFDerivAt.comp ζ hsmul).const_smul (t ^ a)
    ext v
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq, hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_smul, ← pow_succ, iteratedFDeriv_succ_apply_left]

variable [Fintype F] [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)

/-- Rescaled corner block `ã(t, ζ) = t⁻² a(t • ζ)`, smooth on all of `ℝ × (Fin d → ℝ)`. -/
noncomputable def conjBlockATilde (c : F → Fin d → ℝ) (x : ℝ × (Fin d → ℝ)) : ℂ :=
  ((G.symbolQuadForm c x.2 : ℝ) : ℂ) / (Fintype.card F : ℂ) +
    (x.1 : ℂ) * (∑ a : A, ((G.arrowVec c a ⬝ᵥ x.2 : ℝ) : ℂ) ^ 3 *
      expRem3 (x.1 * (G.arrowVec c a ⬝ᵥ x.2))) / (Fintype.card F : ℂ)

/-- Rescaled top-right block `b̃(t, ζ) = t⁻¹ b(t • ζ)`, smooth on all of `ℝ × (Fin d → ℝ)`. -/
noncomputable def conjBlockBTilde (c : F → Fin d → ℝ) (i₀ : F) (x : ℝ × (Fin d → ℝ)) :
    {i : F // i ≠ i₀} → ℂ :=
  fun k =>
    (∑ a : A, ((G.arrowVec c a ⬝ᵥ x.2 : ℝ) : ℂ) *
      expRem1 (x.1 * (G.arrowVec c a ⬝ᵥ x.2)) *
      zeroSumEmbed i₀ (Pi.single k 1) (G.src a)) / (Fintype.card F : ℂ)

/-- Rescaled bottom-left block `c̃(t, ζ) = t⁻² c_blk(t • ζ)`, smooth on all of `ℝ × (Fin d → ℝ)`. -/
noncomputable def conjBlockCTilde (c : F → Fin d → ℝ) (i₀ : F) (x : ℝ × (Fin d → ℝ)) :
    {i : F // i ≠ i₀} → ℂ :=
  fun j =>
    (∑ a ∈ Finset.univ.filter (fun a => G.tgt a = j.1),
      ((G.arrowVec c a ⬝ᵥ x.2 : ℝ) : ℂ) ^ 2 * expRem2 (x.1 * (G.arrowVec c a ⬝ᵥ x.2))) -
    (∑ a : A, ((G.arrowVec c a ⬝ᵥ x.2 : ℝ) : ℂ) ^ 2 *
      expRem2 (x.1 * (G.arrowVec c a ⬝ᵥ x.2))) / (Fintype.card F : ℂ)

/-- Rescaled zero-sum block `H̃(t, ζ) = H(t • ζ)`. -/
noncomputable def conjBlockHTilde (c : F → Fin d → ℝ) (i₀ : F) (x : ℝ × (Fin d → ℝ)) :
    Matrix {i : F // i ≠ i₀} {i : F // i ≠ i₀} ℂ :=
  G.conjBlockH c i₀ (x.1 • x.2)

/-- Rescaled Schur complement `s̃(t, ζ) = t⁻² s(t • ζ) = ã(t, ζ) - t b̃(t, ζ) ⬝ᵥ H̃⁻¹ c̃(t, ζ)`. -/
noncomputable def schurCompTilde (c : F → Fin d → ℝ) (i₀ : F) (x : ℝ × (Fin d → ℝ)) : ℂ :=
  G.conjBlockATilde c x -
    (x.1 : ℂ) * (G.conjBlockBTilde c i₀ x ⬝ᵥ
      ((G.conjBlockHTilde c i₀ x)⁻¹ *ᵥ G.conjBlockCTilde c i₀ x))

/-- Rescaled Schur inverse matrix `t² • schurInvMatrix (t • ζ)`, extending smoothly to `t = 0`. -/
noncomputable def schurInvTilde (c : F → Fin d → ℝ) (i₀ : F) (x : ℝ × (Fin d → ℝ)) :
    Matrix F F ℂ :=
  Matrix.of fun i j =>
    let y : {k : F // k ≠ i₀} → ℂ :=
      fun k => (if k.1 = j then (1 : ℂ) else 0) - (Fintype.card F : ℂ)⁻¹
    let α : ℂ :=
      (G.schurCompTilde c i₀ x)⁻¹ *
        ((Fintype.card F : ℂ)⁻¹ -
          (x.1 : ℂ) * (G.conjBlockBTilde c i₀ x ⬝ᵥ ((G.conjBlockHTilde c i₀ x)⁻¹ *ᵥ y)))
    let w : {k : F // k ≠ i₀} → ℂ :=
      ((x.1 : ℂ) ^ 2) • ((G.conjBlockHTilde c i₀ x)⁻¹ *ᵥ (y - α • G.conjBlockCTilde c i₀ x))
    α + zeroSumEmbed i₀ w i

/-- Smooth extension of `(t, ζ) ↦ t² • T(t • ζ)⁻¹` to `t = 0` with value `(p ζ)⁻¹ • J₀`. -/
noncomputable def rescaledSymbolInv (c : F → Fin d → ℝ) (i₀ : F) (x : ℝ × (Fin d → ℝ)) :
    Matrix F F ℂ :=
  conjDiag c (x.1 • x.2) * G.schurInvTilde c i₀ x * conjDiagInv c (x.1 • x.2)

theorem conjBlockATilde_zero (c : F → Fin d → ℝ) (ζ : Fin d → ℝ) :
    G.conjBlockATilde c (0, ζ) = ((G.symbolQuadForm c ζ : ℝ) : ℂ) / (Fintype.card F : ℂ) := by
  simp [conjBlockATilde]

theorem schurCompTilde_zero (c : F → Fin d → ℝ) (i₀ : F) (ζ : Fin d → ℝ) :
    G.schurCompTilde c i₀ (0, ζ) = ((G.symbolQuadForm c ζ : ℝ) : ℂ) / (Fintype.card F : ℂ) := by
  simp [schurCompTilde, conjBlockATilde_zero]

theorem sq_mul_conjBlockATilde {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (t : ℝ)
    (ζ : Fin d → ℝ) :
    ((t : ℂ) ^ 2) * G.conjBlockATilde c (t, ζ) = G.conjBlockA c (t • ζ) := by
  have hsub := G.conjBlockA_sub_quadForm hh (t • ζ)
  have hA : G.conjBlockA c (t • ζ) =
      ((G.symbolQuadForm c (t • ζ) : ℝ) : ℂ) / (Fintype.card F : ℂ) +
      (∑ a : A, ((G.arrowVec c a ⬝ᵥ (t • ζ) : ℝ) : ℂ) ^ 3 *
        expRem3 (G.arrowVec c a ⬝ᵥ (t • ζ))) / (Fintype.card F : ℂ) := by
    linear_combination hsub
  rw [hA, G.symbolQuadForm_smul]
  simp only [conjBlockATilde, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    mul_add]
  congr 1
  · ring
  · rw [mul_div_assoc', ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring

theorem smul_conjBlockBTilde (hb : G.IsBalanced) (c : F → Fin d → ℝ) (i₀ : F) (t : ℝ)
    (ζ : Fin d → ℝ) :
    (t : ℂ) • G.conjBlockBTilde c i₀ (t, ζ) = G.conjBlockB c i₀ (t • ζ) := by
  funext k
  rw [Pi.smul_apply, smul_eq_mul, G.conjBlockB_apply_eq hb c i₀ (t • ζ) k]
  simp only [conjBlockBTilde, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

theorem sq_smul_conjBlockCTilde {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ : F) (t : ℝ)
    (ζ : Fin d → ℝ) :
    ((t : ℂ) ^ 2) • G.conjBlockCTilde c i₀ (t, ζ) = G.conjBlockC c i₀ (t • ζ) := by
  funext j
  rw [Pi.smul_apply, smul_eq_mul, G.conjBlockC_apply_eq hh i₀ (t • ζ) j]
  simp only [conjBlockCTilde, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul, mul_sub]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  · rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring

theorem sq_mul_schurCompTilde (hb : G.IsBalanced) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    (i₀ : F) (t : ℝ) (ζ : Fin d → ℝ) :
    ((t : ℂ) ^ 2) * G.schurCompTilde c i₀ (t, ζ) = G.schurComp c i₀ (t • ζ) := by
  rw [schurCompTilde, schurComp, mul_sub, G.sq_mul_conjBlockATilde hh t ζ]
  congr 1
  rw [← G.smul_conjBlockBTilde hb c i₀ t ζ, ← G.sq_smul_conjBlockCTilde hh i₀ t ζ,
    conjBlockHTilde, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]

theorem rescaledSymbolInv_zero [Nonempty F] (c : F → Fin d → ℝ) (i₀ : F) {ζ : Fin d → ℝ}
    (hp : G.symbolQuadForm c ζ ≠ 0) :
    G.rescaledSymbolInv c i₀ (0, ζ) = (G.symbolQuadForm c ζ)⁻¹ • allOnesMatrix F := by
  have hmC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hpC : ((G.symbolQuadForm c ζ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp
  ext i j
  simp only [rescaledSymbolInv, zero_smul, conjDiag_zero, conjDiagInv_zero, Matrix.one_mul,
    schurInvTilde, Matrix.of_apply, Complex.ofReal_zero, zero_mul, sub_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_smul, zeroSumEmbed_zero, Pi.zero_apply, add_zero,
    G.schurCompTilde_zero, Matrix.smul_apply, allOnesMatrix, Complex.real_smul, mul_one,
    Complex.ofReal_inv]
  field_simp [hmC, hpC]

theorem rescaledSymbolInv_eq_sq_smul_inv [Nonempty F] (hb : G.IsBalanced) {c : F → Fin d → ℝ}
    (hh : G.IsHarmonicOffset c) (i₀ : F) {t : ℝ} (ht : t ≠ 0) {ζ : Fin d → ℝ}
    (hH : (G.conjBlockHTilde c i₀ (t, ζ)).det ≠ 0) (hs : G.schurCompTilde c i₀ (t, ζ) ≠ 0) :
    G.rescaledSymbolInv c i₀ (t, ζ) = (t ^ 2) • (G.symbol (t • ζ))⁻¹ := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have hs' : G.schurComp c i₀ (t • ζ) ≠ 0 := by
    rw [← G.sq_mul_schurCompTilde hb hh i₀ t ζ]
    exact mul_ne_zero (pow_ne_zero 2 htC) hs
  have hinv := G.symbol_inv_eq_conj_schurInvMatrix c i₀ (t • ζ) hH hs'
  rw [hinv, rescaledSymbolInv]
  have hschur : G.schurInvTilde c i₀ (t, ζ) = (t ^ 2) • G.schurInvMatrix c i₀ (t • ζ) := by
    ext i j
    simp only [schurInvTilde, schurInvMatrix, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul,
      Complex.ofReal_pow]
    set y : {k : F // k ≠ i₀} → ℂ :=
      fun k => (if k.1 = j then (1 : ℂ) else 0) - (Fintype.card F : ℂ)⁻¹
    set αT : ℂ :=
      (G.schurCompTilde c i₀ (t, ζ))⁻¹ *
        ((Fintype.card F : ℂ)⁻¹ -
          (t : ℂ) * (G.conjBlockBTilde c i₀ (t, ζ) ⬝ᵥ
            ((G.conjBlockHTilde c i₀ (t, ζ))⁻¹ *ᵥ y)))
    set α : ℂ :=
      (G.schurComp c i₀ (t • ζ))⁻¹ *
        ((Fintype.card F : ℂ)⁻¹ -
          G.conjBlockB c i₀ (t • ζ) ⬝ᵥ ((G.conjBlockH c i₀ (t • ζ))⁻¹ *ᵥ y))
    have hα : αT = (t : ℂ) ^ 2 * α := by
      simp only [αT, α, ← G.sq_mul_schurCompTilde hb hh i₀ t ζ,
        ← G.smul_conjBlockBTilde hb c i₀ t ζ, conjBlockHTilde, smul_dotProduct, smul_eq_mul]
      field_simp [htC, hs]
    have hCeq : αT • G.conjBlockCTilde c i₀ (t, ζ) = α • G.conjBlockC c i₀ (t • ζ) := by
      rw [hα, ← G.sq_smul_conjBlockCTilde hh i₀ t ζ, smul_smul, mul_comm]
    have hzw : zeroSumEmbed i₀
        (((t : ℂ) ^ 2) • ((G.conjBlockHTilde c i₀ (t, ζ))⁻¹ *ᵥ
          (y - αT • G.conjBlockCTilde c i₀ (t, ζ)))) i =
        (t : ℂ) ^ 2 * zeroSumEmbed i₀
          ((G.conjBlockH c i₀ (t • ζ))⁻¹ *ᵥ (y - α • G.conjBlockC c i₀ (t • ζ))) i := by
      rw [hCeq, conjBlockHTilde]
      by_cases hi : i = i₀
      · rw [hi, zeroSumEmbed_self, zeroSumEmbed_self]
        simp [Finset.mul_sum]
      · rw [zeroSumEmbed_ne hi, zeroSumEmbed_ne hi]
        simp
    rw [hzw, hα]
    ring
  rw [hschur, Matrix.mul_smul, Matrix.smul_mul]

/-- Smoothness of `x ↦ v ⬝ᵥ x.2` on `ℝ × (Fin d → ℝ)`. -/
private theorem contDiff_dotProduct_snd (v : Fin d → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ × (Fin d → ℝ) => v ⬝ᵥ x.2) := by
  simp only [dotProduct]
  exact ContDiff.sum fun k _ => contDiff_const.mul ((contDiff_apply ℝ ℝ k).comp contDiff_snd)

/-- Smoothness of `x ↦ x.1 * (v ⬝ᵥ x.2)` on `ℝ × (Fin d → ℝ)`. -/
private theorem contDiff_fst_mul_dotProduct_snd (v : Fin d → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ × (Fin d → ℝ) => x.1 * (v ⬝ᵥ x.2)) :=
  contDiff_fst.mul (contDiff_dotProduct_snd v)

private theorem contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

theorem contDiff_conjBlockATilde (c : F → Fin d → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G.conjBlockATilde c) := by
  have hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ × (Fin d → ℝ) => G.symbolQuadForm c x.2) := by
    have hfun : (fun x : ℝ × (Fin d → ℝ) => G.symbolQuadForm c x.2) =
        fun x => (1 / 2 : ℝ) * ∑ a : A,
          (G.arrowVec c a ⬝ᵥ x.2) * (G.arrowVec c a ⬝ᵥ x.2) := by
      funext x
      rw [symbolQuadForm, G.dotProduct_bMatrix_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by rw [dotProduct_comm]
    rw [hfun]
    exact contDiff_const.mul (ContDiff.sum fun a _ =>
      (contDiff_dotProduct_snd (G.arrowVec c a)).mul (contDiff_dotProduct_snd (G.arrowVec c a)))
  unfold conjBlockATilde
  refine ((contDiff_ofReal_comp hp).div_const _).add ?_
  refine ((contDiff_ofReal_comp contDiff_fst).mul ?_).div_const _
  exact ContDiff.sum fun a _ =>
    ((contDiff_ofReal_comp (contDiff_dotProduct_snd (G.arrowVec c a))).pow 3).mul
      (contDiff_expRem3.comp (contDiff_fst_mul_dotProduct_snd (G.arrowVec c a)))

theorem contDiff_conjBlockBTilde_apply (c : F → Fin d → ℝ) (i₀ : F) (k : {i : F // i ≠ i₀}) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ × (Fin d → ℝ) => G.conjBlockBTilde c i₀ x k) := by
  unfold conjBlockBTilde
  refine (ContDiff.sum fun a _ => ?_).div_const _
  exact ((contDiff_ofReal_comp (contDiff_dotProduct_snd (G.arrowVec c a))).mul
    (contDiff_expRem1.comp (contDiff_fst_mul_dotProduct_snd (G.arrowVec c a)))).mul contDiff_const

theorem contDiff_conjBlockCTilde_apply (c : F → Fin d → ℝ) (i₀ : F) (j : {i : F // i ≠ i₀}) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ × (Fin d → ℝ) => G.conjBlockCTilde c i₀ x j) := by
  unfold conjBlockCTilde
  refine (ContDiff.sum fun a _ => ?_).sub ((ContDiff.sum fun a _ => ?_).div_const _)
  · exact ((contDiff_ofReal_comp (contDiff_dotProduct_snd (G.arrowVec c a))).pow 2).mul
      (contDiff_expRem2.comp (contDiff_fst_mul_dotProduct_snd (G.arrowVec c a)))
  · exact ((contDiff_ofReal_comp (contDiff_dotProduct_snd (G.arrowVec c a))).pow 2).mul
      (contDiff_expRem2.comp (contDiff_fst_mul_dotProduct_snd (G.arrowVec c a)))

theorem contDiff_conjSymbol_smul_apply (c : F → Fin d → ℝ) (i j : F) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ × (Fin d → ℝ) => G.conjSymbol c (x.1 • x.2) i j) := by
  simp_rw [G.conjSymbol_apply]
  refine ContDiff.sum fun a _ => contDiff_const.sub ?_
  by_cases hj : j = G.src a
  · simp only [hj, ↓reduceIte, arrowPhase, dotProduct_smul, smul_eq_mul]
    have hexp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => Complex.exp z) :=
      (contDiff_iff_contDiffAt.2 fun z =>
        (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).contDiffAt).of_le le_top
    exact hexp.comp
      ((contDiff_ofReal_comp (contDiff_fst_mul_dotProduct_snd (G.arrowVec c a))).neg.mul
        contDiff_const)
  · simp only [hj, ↓reduceIte]
    exact contDiff_const

theorem contDiff_conjBlockHTilde_apply (c : F → Fin d → ℝ) (i₀ : F)
    (j k : {i : F // i ≠ i₀}) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ × (Fin d → ℝ) => G.conjBlockHTilde c i₀ x j k) := by
  simp only [conjBlockHTilde, conjBlockH, Matrix.of_apply, conjBlockB, avgType]
  refine ((G.contDiff_conjSymbol_smul_apply c j.1 k.1).sub
    (G.contDiff_conjSymbol_smul_apply c j.1 i₀)).sub ?_
  exact (ContDiff.sum fun i _ =>
    (G.contDiff_conjSymbol_smul_apply c i k.1).sub
      (G.contDiff_conjSymbol_smul_apply c i i₀)).div_const _

/-- Smoothness of `schurCompTilde` on the open set where `det H̃ ≠ 0`. -/
theorem contDiffOn_schurCompTilde (c : F → Fin d → ℝ) (i₀ : F) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G.schurCompTilde c i₀)
      {x : ℝ × (Fin d → ℝ) | (G.conjBlockHTilde c i₀ x).det ≠ 0} := by
  have hHinv : ∀ j k : {i : F // i ≠ i₀},
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (G.conjBlockHTilde c i₀ x)⁻¹ j k)
        {x : ℝ × (Fin d → ℝ) | (G.conjBlockHTilde c i₀ x).det ≠ 0} :=
    fun j k => contDiffOn_matrix_inv_entry (G.contDiff_conjBlockHTilde_apply c i₀)
      (fun _ hx => hx) j k
  unfold schurCompTilde
  refine (G.contDiff_conjBlockATilde c).contDiffOn.sub ?_
  refine (contDiff_ofReal_comp contDiff_fst).contDiffOn.mul ?_
  simp only [dotProduct, Matrix.mulVec]
  refine ContDiffOn.sum fun j _ => ?_
  refine (G.contDiff_conjBlockBTilde_apply c i₀ j).contDiffOn.mul ?_
  exact ContDiffOn.sum fun k _ =>
    (hHinv j k).mul (G.contDiff_conjBlockCTilde_apply c i₀ k).contDiffOn

/-- Smoothness of `rescaledSymbolInv` on the open set `{det H̃ ≠ 0 ∧ s̃ ≠ 0}`. -/
theorem contDiffOn_rescaledSymbolInv (c : F → Fin d → ℝ) (i₀ : F) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G.rescaledSymbolInv c i₀)
      {x : ℝ × (Fin d → ℝ) |
        (G.conjBlockHTilde c i₀ x).det ≠ 0 ∧ G.schurCompTilde c i₀ x ≠ 0} := by
  let U : Set (ℝ × (Fin d → ℝ)) :=
    {x | (G.conjBlockHTilde c i₀ x).det ≠ 0 ∧ G.schurCompTilde c i₀ x ≠ 0}
  have hU_sub : U ⊆ {x | (G.conjBlockHTilde c i₀ x).det ≠ 0} := fun _ hx => hx.1
  have hHinv : ∀ j k : {i : F // i ≠ i₀},
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (G.conjBlockHTilde c i₀ x)⁻¹ j k) U :=
    fun j k => (contDiffOn_matrix_inv_entry (G.contDiff_conjBlockHTilde_apply c i₀)
      (fun _ hx => hx) j k).mono hU_sub
  have hs_inv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (G.schurCompTilde c i₀ x)⁻¹) U :=
    ((G.contDiffOn_schurCompTilde c i₀).mono hU_sub).inv fun _ hx => hx.2
  have hexp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => Complex.exp z) :=
    (contDiff_iff_contDiffAt.2 fun z =>
      (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).contDiffAt).of_le le_top
  have hphase : ∀ i : F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ × (Fin d → ℝ) => offsetPhase c i (x.1 • x.2)) := by
    intro i
    simp only [offsetPhase, dotProduct_smul, smul_eq_mul]
    exact hexp.comp ((contDiff_ofReal_comp (contDiff_fst_mul_dotProduct_snd (c i))).mul
      contDiff_const)
  have hphase_neg : ∀ j : F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ × (Fin d → ℝ) => offsetPhase c j (-(x.1 • x.2))) := by
    intro j
    simp only [offsetPhase, dotProduct_neg, dotProduct_smul, smul_eq_mul, Complex.ofReal_neg]
    exact hexp.comp ((contDiff_ofReal_comp (contDiff_fst_mul_dotProduct_snd (c j))).neg.mul
      contDiff_const)
  rw [contDiffOn_matrix_iff]
  intro i j
  have hentry : (fun x : ℝ × (Fin d → ℝ) => G.rescaledSymbolInv c i₀ x i j) =
      fun x => offsetPhase c i (x.1 • x.2) * G.schurInvTilde c i₀ x i j *
        offsetPhase c j (-(x.1 • x.2)) := by
    funext x
    simp [rescaledSymbolInv, conjDiag, conjDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hentry]
  refine ((hphase i).contDiffOn.mul ?_).mul (hphase_neg j).contDiffOn
  -- Smoothness of `schurInvTilde c i₀ x i j` on `U`
  let y : {k : F // k ≠ i₀} → ℂ :=
    fun k => (if k.1 = j then (1 : ℂ) else 0) - (Fintype.card F : ℂ)⁻¹
  have hα : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ × (Fin d → ℝ) =>
        (G.schurCompTilde c i₀ x)⁻¹ *
          ((Fintype.card F : ℂ)⁻¹ -
            (x.1 : ℂ) * (G.conjBlockBTilde c i₀ x ⬝ᵥ
              ((G.conjBlockHTilde c i₀ x)⁻¹ *ᵥ y)))) U := by
    refine hs_inv.mul (contDiffOn_const.sub ?_)
    refine (contDiff_ofReal_comp contDiff_fst).contDiffOn.mul ?_
    simp only [dotProduct, Matrix.mulVec]
    exact ContDiffOn.sum fun r _ =>
      (G.contDiff_conjBlockBTilde_apply c i₀ r).contDiffOn.mul
        (ContDiffOn.sum fun s _ => (hHinv r s).mul contDiffOn_const)
  have hw : ∀ r : {k : F // k ≠ i₀}, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ × (Fin d → ℝ) =>
        (((x.1 : ℂ) ^ 2) • ((G.conjBlockHTilde c i₀ x)⁻¹ *ᵥ
          (y - ((G.schurCompTilde c i₀ x)⁻¹ *
            ((Fintype.card F : ℂ)⁻¹ -
              (x.1 : ℂ) * (G.conjBlockBTilde c i₀ x ⬝ᵥ
                ((G.conjBlockHTilde c i₀ x)⁻¹ *ᵥ y)))) • G.conjBlockCTilde c i₀ x))) r) U := by
    intro r
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine ((contDiff_ofReal_comp contDiff_fst).pow 2).contDiffOn.mul ?_
    exact ContDiffOn.sum fun s _ =>
      (hHinv r s).mul (contDiffOn_const.sub
        (hα.mul (G.contDiff_conjBlockCTilde_apply c i₀ s).contDiffOn))
  have hzw : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ × (Fin d → ℝ) =>
        zeroSumEmbed i₀ (((x.1 : ℂ) ^ 2) • ((G.conjBlockHTilde c i₀ x)⁻¹ *ᵥ
          (y - ((G.schurCompTilde c i₀ x)⁻¹ *
            ((Fintype.card F : ℂ)⁻¹ -
              (x.1 : ℂ) * (G.conjBlockBTilde c i₀ x ⬝ᵥ
                ((G.conjBlockHTilde c i₀ x)⁻¹ *ᵥ y)))) • G.conjBlockCTilde c i₀ x))) i) U := by
    by_cases hi : i = i₀
    · simp_rw [hi, zeroSumEmbed_self]
      exact (ContDiffOn.sum fun r _ => hw r).neg
    · simp_rw [zeroSumEmbed_ne hi]
      exact hw ⟨i, hi⟩
  exact hα.add hzw

/-- Smooth extension of `t² • T(t • ζ)⁻¹` to `t = 0` on a neighborhood of
`[-δ, δ] × {1/2 ≤ ‖ζ‖ ≤ 2}` with value `(p ζ)⁻¹ • J₀` at `t = 0`. -/
theorem exists_rescaledSymbolInv_smooth [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ (δ : ℝ) (V₁ : Set ℝ) (V₂ : Set (Fin d → ℝ)) (F_ext : ℝ × (Fin d → ℝ) → Matrix F F ℂ),
      0 < δ ∧ IsOpen V₁ ∧ IsOpen V₂ ∧ Set.Icc (-δ) δ ⊆ V₁ ∧
      {ζ : Fin d → ℝ | 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2} ⊆ V₂ ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F_ext (V₁ ×ˢ V₂) ∧
      (∀ ζ ∈ V₂, F_ext (0, ζ) = (G.symbolQuadForm c ζ)⁻¹ • allOnesMatrix F) ∧
      (∀ t ∈ V₁, t ≠ 0 → ∀ ζ ∈ V₂, F_ext (t, ζ) = (t ^ 2) • (G.symbol (t • ζ))⁻¹) := by
  let i₀ : F := Classical.arbitrary F
  let U_H : Set (ℝ × (Fin d → ℝ)) := {x | (G.conjBlockHTilde c i₀ x).det ≠ 0}
  let U : Set (ℝ × (Fin d → ℝ)) :=
    {x | (G.conjBlockHTilde c i₀ x).det ≠ 0 ∧ G.schurCompTilde c i₀ x ≠ 0}
  have hU_H_open : IsOpen U_H :=
    isOpen_ne.preimage (contDiff_matrix_det (G.contDiff_conjBlockHTilde_apply c i₀)).continuous
  have hU_open : IsOpen U := by
    have hcont_s : ContinuousOn (G.schurCompTilde c i₀) U_H :=
      (G.contDiffOn_schurCompTilde c i₀).continuousOn
    exact hcont_s.isOpen_inter_preimage hU_H_open (isOpen_ne (x := (0 : ℂ)))
  let K_ann : Set (Fin d → ℝ) := {ζ : Fin d → ℝ | 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2}
  have hK_compact : IsCompact K_ann := by
    have hclosed : IsClosed K_ann :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hsub : K_ann ⊆ Metric.closedBall (0 : Fin d → ℝ) 2 := fun ζ hζ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hζ.2
    exact (isCompact_closedBall (0 : Fin d → ℝ) 2).of_isClosed_subset hclosed hsub
  have h0_sub : ({(0 : ℝ)} ×ˢ K_ann) ⊆ U := by
    rintro ⟨t, ζ⟩ ⟨ht, hζ⟩
    have ht0 : t = 0 := Set.mem_singleton_iff.1 ht
    subst ht0
    refine ⟨?_, ?_⟩
    · simpa [conjBlockHTilde] using G.det_conjBlockH_zero_ne_zero hc hb hd c i₀
    · rw [G.schurCompTilde_zero]
      have hζ_ne : ζ ≠ 0 := by
        intro h
        subst h
        have h1 : (1 / 2 : ℝ) ≤ ‖(0 : Fin d → ℝ)‖ := hζ.1
        rw [norm_zero] at h1
        linarith
      have hp_pos : 0 < G.symbolQuadForm c ζ := G.symbolQuadForm_pos hc c hζ_ne
      have hmC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      exact div_ne_zero (Complex.ofReal_ne_zero.2 hp_pos.ne') hmC
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, h0_mem, hK_sub, hV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_compact hU_open h0_sub
  have h0V₁ : (0 : ℝ) ∈ V₁ := h0_mem rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hV₁_open 0 h0V₁
  refine ⟨r / 2, V₁, V₂, G.rescaledSymbolInv c i₀, half_pos hr_pos, hV₁_open, hV₂_open, ?_,
    hK_sub, (G.contDiffOn_rescaledSymbolInv c i₀).mono hV_sub, ?_, ?_⟩
  · intro t ht
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro ζ hζ
    have hmem : ((0 : ℝ), ζ) ∈ U := hV_sub ⟨h0V₁, hζ⟩
    have hp : G.symbolQuadForm c ζ ≠ 0 := by
      intro h0
      have hs := hmem.2
      rw [G.schurCompTilde_zero, h0, Complex.ofReal_zero, zero_div] at hs
      exact hs rfl
    exact G.rescaledSymbolInv_zero c i₀ hp
  · intro t ht ht0 ζ hζ
    have hmem : (t, ζ) ∈ U := hV_sub ⟨ht, hζ⟩
    exact G.rescaledSymbolInv_eq_sq_smul_inv hb hh i₀ ht0 hmem.1 hmem.2

/-- Entrywise derivative bounds for the remainder near `θ = 0`, independent of any matrix norm:
there is `δ > 0` such that for every `a : ℕ` there is `C > 0` with
`‖iteratedFDeriv ℝ a (fun θ => (G.symbol θ)⁻¹ i j - ((p θ : ℝ) : ℂ)⁻¹) θ‖ ≤ C / ‖θ‖ ^ (1 + a)`
for all `0 < ‖θ‖ ≤ δ` and all `i j : F`. -/
theorem exists_norm_iteratedFDeriv_symbol_inv_entry_sub_le [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ δ > 0, ∀ a : ℕ, ∃ C > 0, ∀ θ : Fin d → ℝ, 0 < ‖θ‖ → ‖θ‖ ≤ δ → ∀ i j : F,
      ‖iteratedFDeriv ℝ a
        (fun θ => (G.symbol θ)⁻¹ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) θ‖ ≤
        C / ‖θ‖ ^ (1 + a) := by
  obtain ⟨δ, V₁, V₂, F_ext, hδ_pos, hV₁_open, hV₂_open, hIcc_sub, hK_sub, hF_smooth, hF_zero,
    hF_nz⟩ := G.exists_rescaledSymbolInv_smooth hc hb hd hh
  let W : Set (ℝ × (Fin d → ℝ)) := V₁ ×ˢ V₂
  have hW_open : IsOpen W := hV₁_open.prod hV₂_open
  have h0V₁ : (0 : ℝ) ∈ V₁ := hIcc_sub ⟨by linarith, by linarith⟩
  let K_ann : Set (Fin d → ℝ) := {ζ : Fin d → ℝ | 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2}
  have hK_ann_compact : IsCompact K_ann := by
    have hclosed : IsClosed K_ann :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hsub : K_ann ⊆ Metric.closedBall (0 : Fin d → ℝ) 2 := fun ζ hζ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hζ.2
    exact (isCompact_closedBall (0 : Fin d → ℝ) 2).of_isClosed_subset hclosed hsub
  have hcomp_sub : (Set.Icc 0 δ ×ˢ K_ann) ⊆ W := fun x hx =>
    ⟨hIcc_sub ⟨by linarith [hx.1.1], hx.1.2⟩, hK_sub hx.2⟩
  have hF_entry : ∀ i j : F,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F_ext x i j) W :=
    contDiffOn_matrix_iff.1 hF_smooth
  refine ⟨δ, hδ_pos, fun a => ?_⟩
  have h_entry_bound : ∀ i j : F, ∃ C > 0, ∀ θ : Fin d → ℝ, 0 < ‖θ‖ → ‖θ‖ ≤ δ →
      ‖iteratedFDeriv ℝ a
        (fun θ => (G.symbol θ)⁻¹ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹) θ‖ ≤
        C / ‖θ‖ ^ (1 + a) := by
    intro i j
    let R_ij : (Fin d → ℝ) → ℂ :=
      fun θ => (G.symbol θ)⁻¹ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹
    let K_ij : ℝ × (Fin d → ℝ) → ℂ := fun x => F_ext x i j - F_ext (0, x.2) i j
    have hK_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K_ij W := by
      refine (hF_entry i j).sub ((hF_entry i j).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        fun x hx => ⟨h0V₁, hx.2⟩)
    have hK_zero : ∀ ζ ∈ V₂, K_ij (0, ζ) = 0 := fun ζ _ => sub_self _
    have hK_eq_R : ∀ t ∈ V₁, t ≠ 0 → ∀ ζ ∈ V₂, K_ij (t, ζ) = (t ^ 2) • R_ij (t • ζ) := by
      intro t ht ht0 ζ hζ
      have h1 := congrFun (congrFun (hF_nz t ht ht0 ζ hζ) i) j
      have h0 := congrFun (congrFun (hF_zero ζ hζ) i) j
      dsimp only [K_ij, R_ij]
      rw [h1, h0]
      simp only [Matrix.smul_apply, allOnesMatrix, Matrix.of_apply, Complex.real_smul,
        Complex.ofReal_inv, mul_one, G.symbolQuadForm_smul]
      push_cast
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
      field_simp [htC]
    let Ψ : ℝ × (Fin d → ℝ) →
        ContinuousMultilinearMap ℝ (fun _ : Fin a => Fin d → ℝ) ℂ :=
      fun x => compInrCLM a (iteratedFDeriv ℝ a K_ij x)
    have hK_a1 : ContDiffOn ℝ ((a + 1 : ℕ) : WithTop ℕ∞) K_ij W :=
      hK_smooth.of_le (WithTop.coe_le_coe.2 le_top)
    have hiter_1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ a K_ij) W := fun x hx => by
      have hat : ContDiffAt ℝ 1 (iteratedFDeriv ℝ a K_ij) x :=
        (hK_a1.contDiffAt (hW_open.mem_nhds hx)).iteratedFDeriv_right (i := a) (m := 1) (by
          rw [add_comm]; exact le_rfl)
      exact hat.contDiffWithinAt
    have hΨ_1 : ContDiffOn ℝ 1 Ψ W :=
      ((compInrCLM (E := Fin d → ℝ) (H := ℂ) a).contDiff (n := 1)).comp_contDiffOn hiter_1
    have hΨ_fderiv_cont : ContinuousOn (fderiv ℝ Ψ) W :=
      hΨ_1.continuousOn_fderiv_of_isOpen hW_open le_rfl
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK_ann_compact).exists_bound_of_continuousOn
      (hΨ_fderiv_cont.mono hcomp_sub)
    refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun θ hθ_pos hθ_le => ?_⟩
    let t : ℝ := ‖θ‖
    let ζ : Fin d → ℝ := t⁻¹ • θ
    have ht_pos : 0 < t := hθ_pos
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have ht_le : t ≤ δ := hθ_le
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht_pos), inv_mul_cancel₀ ht_ne]
    have hζ_ann : ζ ∈ K_ann := ⟨by linarith, by linarith⟩
    have hζ_V₂ : ζ ∈ V₂ := hK_sub hζ_ann
    have htz : t • ζ = θ := by simp [ζ, smul_smul, mul_inv_cancel₀ ht_ne]
    have ht_V₁ : t ∈ V₁ := hIcc_sub ⟨by linarith, ht_le⟩
    have hΨ_zero : Ψ (0, ζ) = 0 := by
      have h1 := iteratedFDeriv_comp_prod_mk_right (a := a) hW_open
        (hK_smooth.of_le (WithTop.coe_le_coe.2 le_top)) (t := 0) (ζ := ζ) ⟨h0V₁, hζ_V₂⟩
      change compInrCLM a (iteratedFDeriv ℝ a K_ij (0, ζ)) = 0
      rw [← h1]
      have hev0 : (fun ζ' => K_ij (0, ζ')) =ᶠ[nhds ζ] fun _ => (0 : ℂ) := by
        filter_upwards [hV₂_open.mem_nhds hζ_V₂] with ζ' hζ'
        exact hK_zero ζ' hζ'
      rw [(hev0.iteratedFDeriv ℝ a).eq_of_nhds]
      simp
    have hΨ_bound : ‖Ψ (t, ζ)‖ ≤ max M 1 * t := by
      let γ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin a => Fin d → ℝ) ℂ :=
        fun s => Ψ (s, ζ)
      have hγ_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt γ (fderiv ℝ Ψ (s, ζ) (1, 0)) s := by
        intro s hs
        have hmem : (s, ζ) ∈ W := hcomp_sub ⟨⟨hs.1, hs.2.trans ht_le⟩, hζ_ann⟩
        have hdiff : DifferentiableAt ℝ Ψ (s, ζ) :=
          (hΨ_1.differentiableOn one_ne_zero).differentiableAt (hW_open.mem_nhds hmem)
        have hpair : HasDerivAt (fun s' : ℝ => (s', ζ)) (1, (0 : Fin d → ℝ)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s ζ)
        exact hdiff.hasFDerivAt.comp_hasDerivAt s hpair
      have hγ_norm : ∀ s ∈ Set.Icc 0 t, ‖deriv γ s‖ ≤ max M 1 := by
        intro s hs
        rw [(hγ_deriv s hs).deriv]
        have hmem : (s, ζ) ∈ Set.Icc 0 δ ×ˢ K_ann := ⟨⟨hs.1, hs.2.trans ht_le⟩, hζ_ann⟩
        calc ‖fderiv ℝ Ψ (s, ζ) (1, 0)‖
            ≤ ‖fderiv ℝ Ψ (s, ζ)‖ * ‖((1 : ℝ), (0 : Fin d → ℝ))‖ :=
              (fderiv ℝ Ψ (s, ζ)).le_opNorm _
          _ = ‖fderiv ℝ Ψ (s, ζ)‖ := by simp [Prod.norm_def]
          _ ≤ M := hM (s, ζ) hmem
          _ ≤ max M 1 := le_max_left _ _
      have hmvt := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hγ_deriv s hs).differentiableAt) hγ_norm
        ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩
      simpa [γ, hΨ_zero, Real.norm_eq_abs, abs_of_pos ht_pos] using hmvt
    have hΨ_eq : Ψ (t, ζ) = (t ^ (2 + a)) • iteratedFDeriv ℝ a R_ij θ := by
      have h1 := iteratedFDeriv_comp_prod_mk_right (a := a) hW_open
        (hK_smooth.of_le (WithTop.coe_le_coe.2 le_top)) (t := t) (ζ := ζ) ⟨ht_V₁, hζ_V₂⟩
      change compInrCLM a (iteratedFDeriv ℝ a K_ij (t, ζ)) = _
      rw [← h1]
      have hevR : (fun ζ' => K_ij (t, ζ')) =ᶠ[nhds ζ] fun ζ' => (t ^ 2) • R_ij (t • ζ') := by
        filter_upwards [hV₂_open.mem_nhds hζ_V₂] with ζ' hζ'
        exact hK_eq_R t ht_V₁ ht_ne ζ' hζ'
      rw [(hevR.iteratedFDeriv ℝ a).eq_of_nhds]
      let V_θ : Set (Fin d → ℝ) := {θ' : Fin d → ℝ | t⁻¹ • θ' ∈ V₂}
      have hVθ_open : IsOpen V_θ := hV₂_open.preimage (continuous_const_smul t⁻¹)
      have hR_smooth : ContDiffOn ℝ a R_ij V_θ := by
        have heq_Vθ : Set.EqOn R_ij (fun θ' => (t ^ 2)⁻¹ • K_ij (t, t⁻¹ • θ')) V_θ := by
          intro θ' hθ'
          dsimp only
          rw [hK_eq_R t ht_V₁ ht_ne (t⁻¹ • θ') hθ', smul_smul,
            inv_mul_cancel₀ (pow_ne_zero 2 ht_ne), one_smul, smul_smul, mul_inv_cancel₀ ht_ne,
            one_smul]
        refine ContDiffOn.congr ?_ heq_Vθ
        have hcomp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun θ' : Fin d → ℝ => K_ij (t, t⁻¹ • θ')) V_θ :=
          hK_smooth.comp (contDiff_const.prodMk (contDiff_const_smul t⁻¹)).contDiffOn
            fun _ hθ' => ⟨ht_V₁, hθ'⟩
        exact (hcomp.const_smul (t ^ 2)⁻¹).of_le (WithTop.coe_le_coe.2 le_top)
      have hconst_smul : iteratedFDeriv ℝ a (fun ζ' => (t ^ 2) • R_ij (t • ζ')) ζ =
          (t ^ 2) • iteratedFDeriv ℝ a (fun ζ' => R_ij (t • ζ')) ζ := by
        change iteratedFDeriv ℝ a ((t ^ 2) • fun ζ' => R_ij (t • ζ')) ζ =
          (t ^ 2) • iteratedFDeriv ℝ a (fun ζ' => R_ij (t • ζ')) ζ
        exact iteratedFDeriv_const_smul_apply (by
          have hcomp : ContDiffOn ℝ a (fun ζ' => R_ij (t • ζ')) V₂ :=
            hR_smooth.comp (contDiff_const_smul t).contDiffOn fun ζ' hζ' => by
              change t⁻¹ • (t • ζ') ∈ V₂
              simpa [smul_smul, inv_mul_cancel₀ ht_ne] using hζ'
          exact hcomp.contDiffAt (hV₂_open.mem_nhds hζ_V₂))
      rw [hconst_smul, iteratedFDeriv_comp_const_smul hVθ_open hR_smooth t (by rwa [htz]), htz,
        smul_smul, pow_add]
    rw [hΨ_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht_pos _)] at hΨ_bound
    have hpow : t ^ (2 + a) = t * t ^ (1 + a) := by
      rw [show 2 + a = 1 + (1 + a) by omega, pow_add, pow_one]
    rw [le_div_iff₀ (pow_pos ht_pos _)]
    have hmul : t * (‖iteratedFDeriv ℝ a R_ij θ‖ * t ^ (1 + a)) ≤ t * (max M 1) := by
      calc t * (‖iteratedFDeriv ℝ a R_ij θ‖ * t ^ (1 + a))
          = t ^ (2 + a) * ‖iteratedFDeriv ℝ a R_ij θ‖ := by rw [hpow]; ring
        _ ≤ max M 1 * t := hΨ_bound
        _ = t * max M 1 := mul_comm _ _
    exact le_of_mul_le_mul_left hmul ht_pos
  choose Cij hCij_pos hCij_bound using h_entry_bound
  let C : ℝ := 1 + ∑ i : F, ∑ j : F, Cij i j
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i : F, ∑ j : F, Cij i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hCij_pos i j).le
    linarith
  refine ⟨C, hC_pos, fun θ hθ0 hθδ i j => ?_⟩
  have hle : Cij i j ≤ C := by
    have h1 : Cij i j ≤ ∑ j' : F, Cij i j' :=
      Finset.single_le_sum (f := fun j' => Cij i j') (fun j' _ => (hCij_pos i j').le)
        (Finset.mem_univ j)
    have h2 : ∑ j' : F, Cij i j' ≤ ∑ i' : F, ∑ j' : F, Cij i' j' :=
      Finset.single_le_sum (f := fun i' => ∑ j' : F, Cij i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => (hCij_pos i' j').le) (Finset.mem_univ i)
    linarith
  exact (hCij_bound i j θ hθ0 hθδ).trans
    (div_le_div_of_nonneg_right hle (pow_nonneg hθ0.le _))

/-- Derivative bounds for the remainder `R θ = T(θ)⁻¹ - (p θ)⁻¹ • J₀` near `θ = 0` in the
entrywise sup norm (`Matrix.Norms.Elementwise`): there is `δ > 0` such that for every `a : ℕ`
there is `C > 0` with `‖iteratedFDeriv ℝ a R θ‖ ≤ C / ‖θ‖ ^ (1 + a)` for `0 < ‖θ‖ ≤ δ`. -/
theorem exists_norm_iteratedFDeriv_symbol_inv_sub_le [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ δ > 0, ∀ a : ℕ, ∃ C > 0, ∀ θ : Fin d → ℝ, 0 < ‖θ‖ → ‖θ‖ ≤ δ →
      ‖iteratedFDeriv ℝ a
        (fun θ => (G.symbol θ)⁻¹ - (G.symbolQuadForm c θ)⁻¹ • allOnesMatrix F) θ‖ ≤
        C / ‖θ‖ ^ (1 + a) := by
  obtain ⟨δ₁, V₁, V₂, F_ext, hδ₁_pos, _, hV₂_open, hIcc_sub, hK_sub, hF_smooth, hF_zero,
    hF_nz⟩ := G.exists_rescaledSymbolInv_smooth hc hb hd hh
  obtain ⟨δ₂, hδ₂_pos, hbound⟩ := G.exists_norm_iteratedFDeriv_symbol_inv_entry_sub_le hc hb hd hh
  let δ := min δ₁ δ₂
  refine ⟨δ, lt_min hδ₁_pos hδ₂_pos, fun a => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hbound a
  refine ⟨C, hC, fun θ hθ0 hθδ => ?_⟩
  let R : (Fin d → ℝ) → Matrix F F ℂ :=
    fun θ => (G.symbol θ)⁻¹ - (G.symbolQuadForm c θ)⁻¹ • allOnesMatrix F
  let g : (Fin d → ℝ) → (F → F → ℂ) :=
    fun θ i j => (G.symbol θ)⁻¹ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹
  have hθδ₁ : ‖θ‖ ≤ δ₁ := hθδ.trans (min_le_left _ _)
  have hθδ₂ : ‖θ‖ ≤ δ₂ := hθδ.trans (min_le_right _ _)
  have hg_at : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g θ := by
    let t : ℝ := ‖θ‖
    let ζ : Fin d → ℝ := t⁻¹ • θ
    have ht_ne : t ≠ 0 := hθ0.ne'
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hθ0), inv_mul_cancel₀ ht_ne]
    have hζ_V₂ : ζ ∈ V₂ := hK_sub ⟨by linarith, by linarith⟩
    have ht_V₁ : t ∈ V₁ := hIcc_sub ⟨by linarith, hθδ₁⟩
    let V_θ : Set (Fin d → ℝ) := {θ' : Fin d → ℝ | t⁻¹ • θ' ∈ V₂}
    have hVθ_open : IsOpen V_θ := hV₂_open.preimage (continuous_const_smul t⁻¹)
    have h0V₁ : (0 : ℝ) ∈ V₁ := hIcc_sub ⟨by linarith, by linarith⟩
    have hF_entry : ∀ i j : F,
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F_ext x i j) (V₁ ×ˢ V₂) :=
      contDiffOn_matrix_iff.1 hF_smooth
    have hsmooth_Vθ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g V_θ := by
      rw [contDiffOn_pi]
      intro i
      rw [contDiffOn_pi]
      intro j
      have heq_Vθ : Set.EqOn (fun θ' => g θ' i j)
          (fun θ' => (t ^ 2)⁻¹ • (F_ext (t, t⁻¹ • θ') i j - F_ext (0, t⁻¹ • θ') i j)) V_θ := by
        intro θ' hθ'
        dsimp only [g]
        have htz' : t • (t⁻¹ • θ') = θ' := by rw [smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
        have h1 := congrFun (congrFun (hF_nz t ht_V₁ ht_ne (t⁻¹ • θ') hθ') i) j
        have h0 := congrFun (congrFun (hF_zero (t⁻¹ • θ') hθ') i) j
        rw [h1, h0, htz']
        simp only [Matrix.smul_apply, allOnesMatrix, Matrix.of_apply, Complex.real_smul,
          Complex.ofReal_inv, mul_one]
        have hsq : G.symbolQuadForm c θ' = t ^ 2 * G.symbolQuadForm c (t⁻¹ • θ') := by
          conv_lhs => rw [← htz']
          exact G.symbolQuadForm_smul c t (t⁻¹ • θ')
        rw [hsq]
        push_cast
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht_ne
        field_simp [htC]
      refine ContDiffOn.congr ?_ heq_Vθ
      have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun θ' : Fin d → ℝ => F_ext (t, t⁻¹ • θ') i j) V_θ :=
        (hF_entry i j).comp (contDiff_const.prodMk (contDiff_const_smul t⁻¹)).contDiffOn
          fun _ hθ' => ⟨ht_V₁, hθ'⟩
      have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun θ' : Fin d → ℝ => F_ext (0, t⁻¹ • θ') i j) V_θ :=
        (hF_entry i j).comp (contDiff_const.prodMk (contDiff_const_smul t⁻¹)).contDiffOn
          fun _ hθ' => ⟨h0V₁, hθ'⟩
      exact (h1.sub h2).const_smul (t ^ 2)⁻¹
    exact hsmooth_Vθ.contDiffAt (hVθ_open.mem_nhds hζ_V₂)
  let e := (matrixPiLinearIsometryEquiv F F).symm
  have hR_eq : R = e ∘ g := by
    funext θ'
    ext i j
    change ((G.symbol θ')⁻¹ - (G.symbolQuadForm c θ')⁻¹ • allOnesMatrix F) i j =
      (G.symbol θ')⁻¹ i j - ((G.symbolQuadForm c θ' : ℝ) : ℂ)⁻¹
    simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix, Matrix.of_apply,
      Complex.real_smul, Complex.ofReal_inv, mul_one]
  change ‖iteratedFDeriv ℝ a R θ‖ ≤ C / ‖θ‖ ^ (1 + a)
  rw [hR_eq]
  have hcomp_e : iteratedFDeriv ℝ a (e ∘ g) θ =
      e.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ a g θ) :=
    e.toContinuousLinearMap.iteratedFDeriv_comp_left
      (hg_at.of_le (WithTop.coe_le_coe.2 le_top)) le_rfl
  rw [hcomp_e]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  change ‖e (iteratedFDeriv ℝ a g θ v)‖ ≤ C / ‖θ‖ ^ (1 + a) * ∏ k, ‖v k‖
  rw [e.norm_map, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  let proj_ij : (F → F → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => F → ℂ) i)
  have hproj_comp : iteratedFDeriv ℝ a (proj_ij ∘ g) θ =
      proj_ij.compContinuousMultilinearMap (iteratedFDeriv ℝ a g θ) :=
    proj_ij.iteratedFDeriv_comp_left (hg_at.of_le (WithTop.coe_le_coe.2 le_top)) le_rfl
  have heval : (iteratedFDeriv ℝ a g θ v) i j =
      iteratedFDeriv ℝ a (fun θ' => g θ' i j) θ v := by
    have h1 := congrFun (congrArg DFunLike.coe hproj_comp) v
    exact h1.symm
  rw [heval]
  calc ‖iteratedFDeriv ℝ a (fun θ' => g θ' i j) θ v‖
      ≤ ‖iteratedFDeriv ℝ a (fun θ' => g θ' i j) θ‖ * ∏ k, ‖v k‖ :=
        (iteratedFDeriv ℝ a (fun θ' => g θ' i j) θ).le_opNorm v
    _ ≤ (C / ‖θ‖ ^ (1 + a)) * ∏ k, ‖v k‖ :=
        mul_le_mul_of_nonneg_right (hCbound θ hθ0 hθδ₂ i j)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end DerivativeBounds

end PeriodicGraph

end RandomSandpile
