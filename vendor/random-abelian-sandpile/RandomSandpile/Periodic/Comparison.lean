/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/Comparison.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.ContactSet
import RandomSandpile.Periodic.Tests
import Mathlib.Algebra.Order.Star.Real


open SandpileBall

/-!
# Comparison principle for the Laplacian

This file proves the core comparison principle in the variables where the operator is the Laplacian
(Proposition 7.3, Steps 1–3 of the note on periodic digraphs):

* Downward closedness gives interior points (`mem_symInterior_of_posDef_sub`): if `Γ` is downward
  closed in the Loewner order, `S` and `S'` are symmetric, `S' ∈ Γ`, and `S' - S` is positive
  definite, then `S ∈ symInterior Γ`.
* The core comparison (`le_of_satisfiesQuadraticTests`): if `F₀ = u₁ - u₂` off zero is continuous,
  compactly supported, satisfies `Δ F₀ ≥ -K` weakly, `u₂ ≥ 0` admits quadratic approximations at one
  scale almost everywhere, and `u₁`, `u₂` satisfy the quadratic tests for a downward-closed set `Γ`,
  then `u₁ ≤ u₂` off zero.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function
open scoped RealInnerProductSpace Matrix

namespace RandomSandpile

variable {d : ℕ}

/-! ### Downward closedness gives interior points -/

/-- If `M` is a positive definite real `d × d` matrix with `0 < d`, then there exists `λ > 0`
such that `λ (x · x) ≤ xᵀ M x` for every `x : Fin d → ℝ`. -/
theorem exists_pos_mul_dotProduct_le_of_posDef (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin d → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Space d) := inferInstance
  set f : Space d → ℝ := fun x => (WithLp.ofLp x) ⬝ᵥ M *ᵥ (WithLp.ofLp x) with hf
  have hfc : Continuous f := by
    have heq : f = fun x => ∑ i : Fin d, x i * ∑ j : Fin d, M i j * x j := by
      funext x
      simp [hf, dotProduct, Matrix.mulVec]
    rw [heq]
    refine continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).mul ?_
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (PiLp.continuous_apply 2 _ j)
  obtain ⟨x₀, hx₀S, hx₀min⟩ := (isCompact_sphere (0 : Space d) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hfc.continuousOn
  have hx₀norm : ‖x₀‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hx₀S
  have hx₀ne : WithLp.ofLp x₀ ≠ 0 := by
    intro h
    have hx0 : x₀ = 0 := by
      ext i
      exact congrFun h i
    rw [hx0, norm_zero] at hx₀norm
    exact zero_ne_one hx₀norm
  have hlam : 0 < f x₀ := by
    have hpos := hM.dotProduct_mulVec_pos hx₀ne
    simpa [hf] using hpos
  refine ⟨f x₀, hlam, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  set v : Space d := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrArg (fun w : Space d => w i) h
    simpa [v] using this
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  set u : Space d := ‖v‖⁻¹ • v
  have huS : u ∈ sphere (0 : Space d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hmin : f x₀ ≤ f u := hx₀min huS
  have hfu : f u = ‖v‖⁻¹ ^ 2 * (x ⬝ᵥ M *ᵥ x) := by
    simp only [hf, u, v, WithLp.ofLp_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hnorm_sq : ‖v‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, dotProduct, sq]
  rw [hfu] at hmin
  have h1 := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
  have hcancel : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * (x ⬝ᵥ M *ᵥ x)) = x ⬝ᵥ M *ᵥ x := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hv_pos.ne', one_pow, one_mul]
  rw [hcancel, hnorm_sq, mul_comm] at h1
  exact h1

/-- If `Γ` is downward closed in the Loewner order, `S` and `S'` are symmetric, `S' ∈ Γ`, and
`S' - S` is positive definite, then `S` lies in the interior of `Γ` in the space of symmetric
matrices (used in Proposition 7.3, Step 3). -/
theorem mem_symInterior_of_posDef_sub {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΓ : ∀ S₁ S₂, S₂ ∈ Γ → (S₂ - S₁).PosSemidef → S₁ ∈ Γ)
    {S S' : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (hS' : S'.IsSymm)
    (hS'Γ : S' ∈ Γ) (hpos : (S' - S).PosDef) :
    S ∈ symInterior Γ := by
  refine ⟨⟨S, hS⟩, ?_, rfl⟩
  rw [mem_interior]
  by_cases hd : d = 0
  · subst hd
    refine ⟨Set.univ, fun T _ => ?_, isOpen_univ, mem_univ _⟩
    refine hΓ T.1 S' hS'Γ (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_)
    · refine Matrix.IsHermitian.ext fun i j => Fin.elim0 i
    · intro x
      simp [dotProduct]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  obtain ⟨lam, hlam, hlam_le⟩ := exists_pos_mul_dotProduct_le_of_posDef hd_pos hpos
  set η : ℝ := lam / d with hη_def
  have hη : 0 < η := div_pos hlam hd_real
  set U : Set {T : Matrix (Fin d) (Fin d) ℝ // T.IsSymm} :=
    {T | ∀ i j, |T.1 i j - S i j| < η} with hU_def
  refine ⟨U, ?_, ?_, ?_⟩
  · intro T hT
    refine hΓ T.1 S' hS'Γ (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_)
    · refine Matrix.IsHermitian.ext fun i j => ?_
      rw [star_trivial]
      simp only [Matrix.sub_apply]
      rw [hS'.apply i j, T.2.apply i j]
    · intro x
      have hstar : star x = x := by ext i; simp
      rw [hstar]
      have hdiff : x ⬝ᵥ (S' - T.1) *ᵥ x = x ⬝ᵥ (S' - S) *ᵥ x - x ⬝ᵥ (T.1 - S) *ᵥ x := by
        rw [show S' - T.1 = (S' - S) - (T.1 - S) by abel, Matrix.sub_mulVec, dotProduct_sub]
      rw [hdiff]
      have hbound : x ⬝ᵥ (T.1 - S) *ᵥ x ≤ lam * (x ⬝ᵥ x) := by
        have h1 : x ⬝ᵥ (T.1 - S) *ᵥ x = ∑ i, ∑ j, (T.1 i j - S i j) * (x i * x j) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ i, ∑ j, (T.1 i j - S i j) * (x i * x j) ≤
            ∑ i, ∑ j, η * (|x i| * |x j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          calc (T.1 i j - S i j) * (x i * x j)
              ≤ |(T.1 i j - S i j) * (x i * x j)| := le_abs_self _
            _ = |T.1 i j - S i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]
            _ ≤ η * (|x i| * |x j|) :=
                mul_le_mul_of_nonneg_right (hT i j).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have h3 : ∑ i : Fin d, ∑ j : Fin d, η * (|x i| * |x j|) =
            η * (∑ i : Fin d, |x i|) ^ 2 := by
          simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
        have h4 : (∑ i : Fin d, |x i|) ^ 2 ≤ (d : ℝ) * (x ⬝ᵥ x) := by
          have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (|x i| - |x j|) ^ 2 :=
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
          have hexp : ∑ i : Fin d, ∑ j : Fin d, (|x i| - |x j|) ^ 2 =
              2 * ((d : ℝ) * (x ⬝ᵥ x) - (∑ i : Fin d, |x i|) ^ 2) := by
            have hterm : ∀ i j : Fin d, (|x i| - |x j|) ^ 2 =
                x i * x i + x j * x j - 2 * (|x i| * |x j|) := fun i j => by
              have hsq : ∀ t : ℝ, |t| ^ 2 = t * t := fun t => by rw [sq_abs, sq]
              nlinarith [hsq (x i), hsq (x j)]
            simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            simp only [dotProduct, sq]
            ring
          linarith
        have h5 : η * ((d : ℝ) * (x ⬝ᵥ x)) = lam * (x ⬝ᵥ x) := by
          rw [hη_def, ← mul_assoc, div_mul_cancel₀ _ hd_real.ne']
        calc x ⬝ᵥ (T.1 - S) *ᵥ x
            = ∑ i, ∑ j, (T.1 i j - S i j) * (x i * x j) := h1
          _ ≤ ∑ i, ∑ j, η * (|x i| * |x j|) := h2
          _ = η * (∑ i, |x i|) ^ 2 := h3
          _ ≤ η * ((d : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h4 hη.le
          _ = lam * (x ⬝ᵥ x) := h5
      linarith [hlam_le x]
  · have hU_eq : U = ⋂ i : Fin d, ⋂ j : Fin d,
        {T : {M : Matrix (Fin d) (Fin d) ℝ // M.IsSymm} | |T.1 i j - S i j| < η} := by
      ext T
      simp [hU_def]
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hcont : Continuous (fun T : {M : Matrix (Fin d) (Fin d) ℝ // M.IsSymm} =>
        |T.1 i j - S i j|) := by
      have hproj : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact ((hproj.comp continuous_subtype_val).sub continuous_const).abs
    exact isOpen_lt hcont continuous_const
  · intro i j
    simpa using hη

/-! ### Quadratic polynomials and weak subharmonicity -/

/-- Every quadratic polynomial `quadPolyOn S v c` is continuous. -/
theorem continuous_quadPolyOn (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (c : ℝ) :
    Continuous (quadPolyOn S v c) := by
  have heq : quadPolyOn S v c = fun Y : Space d =>
      (∑ i : Fin d, Y i * ∑ j : Fin d, S i j * Y j) / 2 +
        (∑ i : Fin d, v i * Y i) + c := by
    funext Y
    simp [quadPolyOn, PeriodicGraph.quadForm, dotProduct, Matrix.mulVec]
  rw [heq]
  have h1 : Continuous fun Y : Space d => ∑ i : Fin d, Y i * ∑ j : Fin d, S i j * Y j :=
    continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (PiLp.continuous_apply 2 _ j))
  have h2 : Continuous fun Y : Space d => ∑ i : Fin d, v i * Y i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (PiLp.continuous_apply 2 _ i)
  exact ((h1.div_const 2).add h2).add continuous_const

/-- Evaluation of a quadratic polynomial whose Hessian is a scalar multiple of the identity. -/
theorem quadPolyOn_smul_one (α : ℝ) (v : Fin d → ℝ) (c : ℝ) (Y : Space d) :
    quadPolyOn (α • (1 : Matrix (Fin d) (Fin d) ℝ)) v c Y =
      α / 2 * ‖Y‖ ^ 2 + v ⬝ᵥ WithLp.ofLp Y + c := by
  have hnorm : ‖Y‖ ^ 2 = WithLp.ofLp Y ⬝ᵥ WithLp.ofLp Y := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [hnorm]
  simp only [quadPolyOn, PeriodicGraph.quadForm, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

/-- The radial quadratic `α ‖Y - a‖²` expressed as `quadPolyOn`. -/
theorem quadPolyOn_mul_norm_sub_sq (α : ℝ) (a Y : Space d) :
    α * ‖Y - a‖ ^ 2 =
      quadPolyOn ((2 * α) • (1 : Matrix (Fin d) (Fin d) ℝ))
        ((-2 * α) • WithLp.ofLp a) (α * ‖a‖ ^ 2) Y := by
  rw [quadPolyOn_smul_one, norm_sub_sq_real]
  have hinner : WithLp.ofLp a ⬝ᵥ WithLp.ofLp Y = ⟪Y, a⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  rw [smul_dotProduct, smul_eq_mul, hinner]
  ring

/-- Adding a nonnegative multiple of `‖·‖²` preserves weak subharmonicity. -/
theorem isWeakSubharmonicOn_add_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {W : E → ℝ} {O : Set E} {c : ℝ}
    (hWc : ContinuousOn W O) (hW : IsWeakSubharmonicOn W O μ) (hc : 0 ≤ c) :
    IsWeakSubharmonicOn (fun X => W X + c * ‖X‖ ^ 2) O μ := by
  intro φ hφ hφc hφO hφ0
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hint1 : Integrable (fun X => W X * Δ φ X) μ :=
    integrable_mul_of_continuousOn hWc hΔc hΔcs ((tsupport_laplacian_subset φ).trans hφO)
  have hint2 : Integrable (fun X => c * ‖X‖ ^ 2 * Δ φ X) μ :=
    ((continuous_const.mul (continuous_norm.pow 2)).mul hΔc).integrable_of_hasCompactSupport
      hΔcs.mul_left
  simp_rw [add_mul]
  rw [integral_add hint1 hint2]
  have h1 : 0 ≤ ∫ X, W X * Δ φ X ∂μ := hW φ hφ hφc hφO hφ0
  have h2 : ∫ X, c * ‖X‖ ^ 2 * Δ φ X ∂μ =
      c * (2 * (Module.finrank ℝ E : ℝ) * ∫ X, φ X ∂μ) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_mul_laplacian_eq (contDiff_norm_sq ℝ) hφ2 hφc]
    simp_rw [laplacian_norm_sq]
    rw [integral_const_mul]
    ring
  have hφ_nonneg : 0 ≤ ∫ X, φ X ∂μ := integral_nonneg hφ0
  have h2_nonneg : 0 ≤ ∫ X, c * ‖X‖ ^ 2 * Δ φ X ∂μ := by
    rw [h2]
    positivity
  linarith

/-! ### Step 1: choice of the contact point -/

/-- **Proposition 7.3, Step 1 (choice of the contact point, via Lemma 7.1).** If `F₀` is
continuous, vanishes outside a ball, satisfies `Δ F₀ ≥ -K` weakly, and is positive somewhere, then
outside any null set `N` there exist a point `a ≠ 0` with `a ∉ N`, `ε > 0`, `ρ₀ > 0`, and a
quadratic polynomial `P` with Hessian `-ε I` such that `F₀ a = P a > 0` and `F₀ ≤ P` on
`closedBall a ρ₀`. -/
theorem exists_contact_point_of_pos (hd : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    {F₀ : Space d → ℝ} (hF₀ : Continuous F₀)
    (hF₀s : ∃ ρ, ∀ Y : Space d, ρ < ‖Y‖ → F₀ Y = 0)
    (hF₀Δ : IsWeakSubharmonicOn (fun Y => F₀ Y + K / (2 * d) * ‖Y‖ ^ 2) Set.univ)
    (hpos : ∃ Y₀ : Space d, 0 < F₀ Y₀) {N : Set (Space d)} (hN : volume N = 0) :
    ∃ (a : Space d) (ε ρ₀ : ℝ) (v : Fin d → ℝ) (c : ℝ),
      a ≠ 0 ∧ a ∉ N ∧ 0 < ε ∧ 0 < ρ₀ ∧ 0 < F₀ a ∧
      F₀ a = quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) v c a ∧
      ∀ Y ∈ closedBall a ρ₀, F₀ Y ≤ quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) v c Y := by
  obtain ⟨ρ, hρ⟩ := hF₀s
  obtain ⟨Y₀, hY₀⟩ := hpos
  set ρ₀ : ℝ := max ρ 0 + 1 with hρ₀_def
  have hρ₀ : 0 < ρ₀ := by positivity
  have hvanish : ∀ Y : Space d, ρ₀ ≤ ‖Y‖ → F₀ Y = 0 := fun Y hY =>
    hρ Y (lt_of_lt_of_le (by linarith [le_max_left ρ 0]) hY)
  have hpos_ball : ∀ Y : Space d, 0 < F₀ Y → Y ∈ ball (0 : Space d) ρ₀ := by
    intro Y hY
    rw [mem_ball_zero_iff]
    by_contra hle
    exact hY.ne' (hvanish Y (not_lt.1 hle))
  obtain ⟨Xmax, hXmax_mem, hXmax⟩ := (isCompact_closedBall (0 : Space d) ρ₀).exists_isMaxOn
    ⟨0, mem_closedBall_self hρ₀.le⟩ hF₀.continuousOn
  set M : ℝ := F₀ Xmax with hM_def
  have hM : 0 < M := lt_of_lt_of_le hY₀ (hXmax (ball_subset_closedBall (hpos_ball Y₀ hY₀)))
  set ε : ℝ := M / (8 * ρ₀ ^ 2) with hε_def
  set τ : ℝ := M / (16 * ρ₀) with hτ_def
  have hε : 0 < ε := by positivity
  have hτ : 0 < τ := by positivity
  have hbound_ετ : 2 * ε * ρ₀ ^ 2 + 4 * τ * ρ₀ < M := by
    have h1 : 2 * ε * ρ₀ ^ 2 = M / 4 := by rw [hε_def]; field_simp; ring
    have h2 : 4 * τ * ρ₀ = M / 4 := by rw [hτ_def]; field_simp; ring
    linarith
  set g : Space d → ℝ := fun Y => F₀ Y + ε / 2 * ‖Y‖ ^ 2 with hg_def
  have hgc : ContinuousOn g (closedBall 0 (2 * ρ₀)) :=
    (hF₀.add (continuous_const.mul (continuous_norm.pow 2))).continuousOn
  have hsub : IsWeakSubharmonicOn
      (fun Y : Space d => g Y + K / (2 * (Module.finrank ℝ (Space d) : ℝ)) * ‖Y‖ ^ 2)
      (ball 0 (2 * ρ₀)) volume := by
    have hsub_univ := isWeakSubharmonicOn_add_mul_norm_sq
      (hF₀.add (continuous_const.mul (continuous_norm.pow 2))).continuousOn hF₀Δ (by positivity : 0 ≤ ε / 2)
    have heq : (fun Y : Space d => g Y + K / (2 * (Module.finrank ℝ (Space d) : ℝ)) * ‖Y‖ ^ 2) =
        fun Y : Space d => (F₀ Y + K / (2 * (d : ℝ)) * ‖Y‖ ^ 2) + ε / 2 * ‖Y‖ ^ 2 := by
      funext Y
      rw [finrank_euclideanSpace_fin, hg_def]
      ring
    rw [heq]
    exact hsub_univ.mono (subset_univ _)
  have hcontact_pos : ∀ p : Space d, ‖p‖ < τ → ∀ a : Space d,
      IsContactPoint g (2 * ρ₀) p a → 0 < F₀ a := by
    intro p hp a ha
    by_contra hle
    have hF₀a : F₀ a ≤ 0 := not_lt.1 hle
    have ha_norm : ‖a‖ ≤ 2 * ρ₀ := mem_closedBall_zero_iff.1 ha.1
    have hXmax_norm : ‖Xmax‖ ≤ ρ₀ := mem_closedBall_zero_iff.1 hXmax_mem
    have hXmax_2 : Xmax ∈ closedBall (0 : Space d) (2 * ρ₀) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hmax_ineq := ha.2 Xmax hXmax_2
    have h1 : ⟪p, Xmax⟫ ≤ τ * ρ₀ := by
      have hcs := (abs_le.1 (abs_real_inner_le_norm p Xmax)).2
      calc ⟪p, Xmax⟫ ≤ ‖p‖ * ‖Xmax‖ := hcs
        _ ≤ τ * ρ₀ := mul_le_mul hp.le hXmax_norm (norm_nonneg _) hτ.le
    have h2 : -⟪p, a⟫ ≤ 2 * τ * ρ₀ := by
      have hcs := (abs_le.1 (abs_real_inner_le_norm p a)).1
      have hmul : ‖p‖ * ‖a‖ ≤ τ * (2 * ρ₀) :=
        mul_le_mul hp.le ha_norm (norm_nonneg _) hτ.le
      linarith
    have h3 : g a - ⟪p, a⟫ ≤ 2 * ε * ρ₀ ^ 2 + 2 * τ * ρ₀ := by
      have hsq : ‖a‖ ^ 2 ≤ (2 * ρ₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha_norm 2
      have hεsq : ε / 2 * ‖a‖ ^ 2 ≤ 2 * ε * ρ₀ ^ 2 := by nlinarith
      simp only [hg_def]
      linarith
    have h4 : M - τ * ρ₀ ≤ g Xmax - ⟪p, Xmax⟫ := by
      simp only [hg_def, hM_def]
      have : 0 ≤ ε / 2 * ‖Xmax‖ ^ 2 := by positivity
      linarith
    have hτρ : 0 < τ * ρ₀ := by positivity
    linarith
  have hmax : ∀ p : Space d, ‖p‖ < τ → ∀ a : Space d,
      IsContactPoint g (2 * ρ₀) p a → a ∈ ball (0 : Space d) (2 * ρ₀ - ρ₀) := by
    intro p hp a ha
    rw [show 2 * ρ₀ - ρ₀ = ρ₀ by ring]
    exact hpos_ball a (hcontact_pos p hp a ha)
  have hzero_null : volume ({0} : Set (Space d)) = 0 := by
    rw [← closedBall_zero, Measure.addHaar_closedBall volume (0 : Space d) le_rfl,
      finrank_euclideanSpace_fin, zero_pow (by omega)]
    simp
  have hN' : volume (({0} : Set (Space d)) ∪ N) = 0 := by
    refine nonpos_iff_eq_zero.1 ?_
    calc volume (({0} : Set (Space d)) ∪ N)
        ≤ volume ({0} : Set (Space d)) + volume N := measure_union_le _ _
      _ = 0 := by rw [hzero_null, hN, add_zero]
  obtain ⟨a, ha_cs, ha_not⟩ := exists_mem_contactSet_diff (μ := volume)
    (by positivity : 0 < 2 * ρ₀) hρ₀ hτ hK hgc hsub hmax hN'
  have ha_ne : a ≠ 0 := fun h => ha_not (Or.inl h)
  have ha_notN : a ∉ N := fun h => ha_not (Or.inr h)
  obtain ⟨p, hp, hcp⟩ := ha_cs.2
  have ha_ball : a ∈ ball (0 : Space d) ρ₀ := by
    simpa [show 2 * ρ₀ - ρ₀ = ρ₀ by ring] using ha_cs.1
  have hF₀a_pos : 0 < F₀ a := hcontact_pos p hp a hcp
  set v : Fin d → ℝ := WithLp.ofLp p with hv_def
  set c : ℝ := F₀ a + ε / 2 * ‖a‖ ^ 2 - ⟪p, a⟫ with hc_def
  have hP_eval : ∀ Y : Space d,
      quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) v c Y =
        F₀ a + ⟪p, Y - a⟫ + ε / 2 * ‖a‖ ^ 2 - ε / 2 * ‖Y‖ ^ 2 := by
    intro Y
    rw [quadPolyOn_smul_one, hv_def, hc_def, inner_sub_right]
    have hinner : WithLp.ofLp p ⬝ᵥ WithLp.ofLp Y = ⟪p, Y⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hinner]
    ring
  refine ⟨a, ε, ρ₀, v, c, ha_ne, ha_notN, hε, hρ₀, hF₀a_pos, ?_, ?_⟩
  · rw [hP_eval a, sub_self, inner_zero_right]
    ring
  · intro Y hY
    have hY2 : Y ∈ closedBall (0 : Space d) (2 * ρ₀) := by
      rw [mem_closedBall_zero_iff]
      have ha_lt : ‖a‖ < ρ₀ := mem_ball_zero_iff.1 ha_ball
      have hYa : ‖Y - a‖ ≤ ρ₀ := by simpa [mem_closedBall, dist_eq_norm] using hY
      have htri : ‖Y‖ ≤ ‖Y - a‖ + ‖a‖ := by simpa using norm_add_le (Y - a) a
      linarith
    have hle := hcp.le_affine hY2
    simp only [hg_def] at hle
    rw [hP_eval Y]
    linarith

/-! ### Step 2: touching polynomials at one scale -/

/-- If `u - P` is continuous on `closedBall a r` and strictly larger on `sphere a r` than at `a`,
then a vertical translate of `P` touches `u` from below at an interior point `Y₀ ∈ ball a r`. -/
theorem exists_touchesBelow_of_strict_boundary {a : Space d} {r : ℝ} (hr : 0 < r)
    {u P : Space d → ℝ} (hcont : ContinuousOn (fun Y => u Y - P Y) (closedBall a r))
    (hbdy : ∀ Y ∈ sphere a r, u a - P a < u Y - P Y) :
    ∃ Y₀ ∈ ball a r, TouchesBelow (fun Y => P Y + (u Y₀ - P Y₀)) u Y₀ := by
  obtain ⟨Y₀, hY₀_mem, hY₀_min⟩ := (isCompact_closedBall a r).exists_isMinOn
    ⟨a, mem_closedBall_self hr.le⟩ hcont
  have hY₀_ball : Y₀ ∈ ball a r := by
    rw [mem_ball]
    have hle : dist Y₀ a ≤ r := mem_closedBall.1 hY₀_mem
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 := hbdy Y₀ (mem_sphere.2 heq)
    have h2 : u Y₀ - P Y₀ ≤ u a - P a := isMinOn_iff.1 hY₀_min a (mem_closedBall_self hr.le)
    linarith
  refine ⟨Y₀, hY₀_ball, by ring, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hY₀_ball] with Y hY
  have hmin : u Y₀ - P Y₀ ≤ u Y - P Y := isMinOn_iff.1 hY₀_min Y (ball_subset_closedBall hY)
  linarith

/-- If `u - P` is continuous on `closedBall a r` and strictly smaller on `sphere a r` than at `a`,
then a vertical translate of `P` touches `u` from above at an interior point `Y₀ ∈ ball a r`. -/
theorem exists_touchesAbove_of_strict_boundary {a : Space d} {r : ℝ} (hr : 0 < r)
    {u P : Space d → ℝ} (hcont : ContinuousOn (fun Y => u Y - P Y) (closedBall a r))
    (hbdy : ∀ Y ∈ sphere a r, u Y - P Y < u a - P a) :
    ∃ Y₀ ∈ ball a r, TouchesAbove (fun Y => P Y + (u Y₀ - P Y₀)) u Y₀ := by
  obtain ⟨Y₀, hY₀_mem, hY₀_max⟩ := (isCompact_closedBall a r).exists_isMaxOn
    ⟨a, mem_closedBall_self hr.le⟩ hcont
  have hY₀_ball : Y₀ ∈ ball a r := by
    rw [mem_ball]
    have hle : dist Y₀ a ≤ r := mem_closedBall.1 hY₀_mem
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 := hbdy Y₀ (mem_sphere.2 heq)
    have h2 : u a - P a ≤ u Y₀ - P Y₀ := isMaxOn_iff.1 hY₀_max a (mem_closedBall_self hr.le)
    linarith
  refine ⟨Y₀, hY₀_ball, by ring, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hY₀_ball] with Y hY
  have hmax : u Y - P Y ≤ u Y₀ - P Y₀ := isMaxOn_iff.1 hY₀_max Y (ball_subset_closedBall hY)
  linarith

/-- **Proposition 7.3, Step 2 (the two quadratic tests at one scale).** Given a quadratic
approximation `Q` to `u₂` of accuracy `δ r²` on `closedBall a r`, and a quadratic majorant `P` of
`u₁ - u₂` with Hessian `-ε I` touching at `a`, the quadratic tests give `A - 8 δ I ∈ Γ` and
`A - (ε - 8 δ) I ∉ symInterior Γ`, where `A` is the Hessian of `Q`. -/
theorem mem_and_notMem_symInterior_of_approx {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    {u₁ u₂ : Space d → ℝ} {a : Space d} {r δ ε : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (h0 : closedBall a r ⊆ ({0} : Set (Space d))ᶜ)
    (hu₁_pos : ∀ Y ∈ closedBall a r, 0 < u₁ Y)
    (hu₁c : ContinuousOn u₁ (closedBall a r)) (hu₂c : ContinuousOn u₂ (closedBall a r))
    {vP : Fin d → ℝ} {cP : ℝ}
    (hP_le : ∀ Y ∈ closedBall a r,
      u₁ Y - u₂ Y ≤ quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) vP cP Y)
    (hP_eq : u₁ a - u₂ a = quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) vP cP a)
    {S : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {c : ℝ} (hS : S.IsSymm)
    (hQ : ∀ Y ∈ closedBall a r, |u₂ Y - quadPolyOn S v c Y| ≤ δ * r ^ 2)
    (t₁ : SatisfiesQuadraticTests Γ u₁) (t₂ : SatisfiesQuadraticTests Γ u₂) :
    S - (8 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ Γ ∧
      S - (ε - 8 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∉ symInterior Γ := by
  have hδr : 0 < δ * r ^ 2 := by positivity
  -- Lower test on `u₂`
  set S₂ : Matrix (Fin d) (Fin d) ℝ := S - (8 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ) with hS₂_def
  set v₂ : Fin d → ℝ := v + (8 * δ) • WithLp.ofLp a with hv₂_def
  set c₂ : ℝ := c + (-4 * δ) * ‖a‖ ^ 2 with hc₂_def
  have hP₂_eq : ∀ Y : Space d,
      quadPolyOn S₂ v₂ c₂ Y = quadPolyOn S v c Y - 4 * δ * ‖Y - a‖ ^ 2 := by
    intro Y
    have h1 := quadPolyOn_mul_norm_sub_sq (-4 * δ) a Y
    have h2 := quadPolyOn_add S ((2 * (-4 * δ)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      v ((-2 * (-4 * δ)) • WithLp.ofLp a) c ((-4 * δ) * ‖a‖ ^ 2) Y
    have hSm : S + (2 * (-4 * δ)) • (1 : Matrix (Fin d) (Fin d) ℝ) = S₂ := by
      rw [hS₂_def, sub_eq_add_neg, ← neg_smul]
      congr 2
      ring
    have hvm : v + (-2 * (-4 * δ)) • WithLp.ofLp a = v₂ := by
      rw [hv₂_def]
      congr 2
      ring
    rw [← hSm, ← hvm, hc₂_def, ← h2, ← h1]
    ring
  have hlow : S₂ ∈ Γ := by
    have hcont₂ : ContinuousOn (fun Y => u₂ Y - quadPolyOn S₂ v₂ c₂ Y) (closedBall a r) :=
      hu₂c.sub (continuous_quadPolyOn S₂ v₂ c₂).continuousOn
    have hbdy₂ : ∀ Y ∈ sphere a r,
        u₂ a - quadPolyOn S₂ v₂ c₂ a < u₂ Y - quadPolyOn S₂ v₂ c₂ Y := by
      intro Y hY
      have hYa : ‖Y - a‖ = r := mem_sphere_iff_norm.1 hY
      have hQa := (abs_le.1 (hQ a (mem_closedBall_self hr.le))).2
      have hQY := (abs_le.1 (hQ Y (sphere_subset_closedBall hY))).1
      rw [hP₂_eq a, hP₂_eq Y, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, hYa]
      linarith
    obtain ⟨Y₂, hY₂_ball, htouch₂⟩ := exists_touchesBelow_of_strict_boundary hr hcont₂ hbdy₂
    have hY₂_ne : Y₂ ≠ 0 := h0 (ball_subset_closedBall hY₂_ball)
    have hS₂_symm : S₂.IsSymm := by
      refine Matrix.IsSymm.ext fun i j => ?_
      simp only [hS₂_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hS.apply i j]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    have hshift₂ : (fun Y => quadPolyOn S₂ v₂ c₂ Y + (u₂ Y₂ - quadPolyOn S₂ v₂ c₂ Y₂)) =
        quadPolyOn S₂ v₂ (c₂ + (u₂ Y₂ - quadPolyOn S₂ v₂ c₂ Y₂)) := by
      funext Y
      simp only [quadPolyOn]
      ring
    rw [hshift₂] at htouch₂
    exact (t₂ Y₂ hY₂_ne S₂ v₂ (c₂ + (u₂ Y₂ - quadPolyOn S₂ v₂ c₂ Y₂)) hS₂_symm).1 htouch₂
  -- Upper test on `u₁`
  set S₁ : Matrix (Fin d) (Fin d) ℝ :=
    S - (ε - 8 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ) with hS₁_def
  set v₁ : Fin d → ℝ := v + vP + (-8 * δ) • WithLp.ofLp a with hv₁_def
  set c₁ : ℝ := c + cP + 4 * δ * ‖a‖ ^ 2 with hc₁_def
  have hP₁_eq : ∀ Y : Space d,
      quadPolyOn S₁ v₁ c₁ Y = quadPolyOn S v c Y +
        quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) vP cP Y + 4 * δ * ‖Y - a‖ ^ 2 := by
    intro Y
    have h1 := quadPolyOn_mul_norm_sub_sq (4 * δ) a Y
    have h2 := quadPolyOn_add S ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) v vP c cP Y
    have h3 := quadPolyOn_add (S + (-ε) • (1 : Matrix (Fin d) (Fin d) ℝ))
      ((2 * (4 * δ)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (v + vP) ((-2 * (4 * δ)) • WithLp.ofLp a) (c + cP) (4 * δ * ‖a‖ ^ 2) Y
    have hSm : S + (-ε) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * (4 * δ)) • (1 : Matrix (Fin d) (Fin d) ℝ) = S₁ := by
      rw [hS₁_def, add_assoc, ← add_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      ring
    have hvm : v + vP + (-2 * (4 * δ)) • WithLp.ofLp a = v₁ := by
      rw [hv₁_def]
      congr 2
      ring
    rw [← hSm, ← hvm, hc₁_def, ← h3, ← h2, ← h1]
  have hup : S₁ ∉ symInterior Γ := by
    have hcont₁ : ContinuousOn (fun Y => u₁ Y - quadPolyOn S₁ v₁ c₁ Y) (closedBall a r) :=
      hu₁c.sub (continuous_quadPolyOn S₁ v₁ c₁).continuousOn
    have hbdy₁ : ∀ Y ∈ sphere a r,
        u₁ Y - quadPolyOn S₁ v₁ c₁ Y < u₁ a - quadPolyOn S₁ v₁ c₁ a := by
      intro Y hY
      have hYa : ‖Y - a‖ = r := mem_sphere_iff_norm.1 hY
      have hQa := (abs_le.1 (hQ a (mem_closedBall_self hr.le))).1
      have hQY := (abs_le.1 (hQ Y (sphere_subset_closedBall hY))).2
      have hPY := hP_le Y (sphere_subset_closedBall hY)
      rw [hP₁_eq a, hP₁_eq Y, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, hYa]
      linarith
    obtain ⟨Y₁, hY₁_ball, htouch₁⟩ := exists_touchesAbove_of_strict_boundary hr hcont₁ hbdy₁
    have hY₁_mem : Y₁ ∈ closedBall a r := ball_subset_closedBall hY₁_ball
    have hY₁_ne : Y₁ ≠ 0 := h0 hY₁_mem
    have hY₁_pos : 0 < u₁ Y₁ := hu₁_pos Y₁ hY₁_mem
    have hS₁_symm : S₁.IsSymm := by
      refine Matrix.IsSymm.ext fun i j => ?_
      simp only [hS₁_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hS.apply i j]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    have hshift₁ : (fun Y => quadPolyOn S₁ v₁ c₁ Y + (u₁ Y₁ - quadPolyOn S₁ v₁ c₁ Y₁)) =
        quadPolyOn S₁ v₁ (c₁ + (u₁ Y₁ - quadPolyOn S₁ v₁ c₁ Y₁)) := by
      funext Y
      simp only [quadPolyOn]
      ring
    rw [hshift₁] at htouch₁
    exact (t₁ Y₁ hY₁_ne S₁ v₁ (c₁ + (u₁ Y₁ - quadPolyOn S₁ v₁ c₁ Y₁)) hS₁_symm).2 hY₁_pos htouch₁
  exact ⟨hlow, hup⟩

/-! ### Step 3: the core comparison theorem -/

/-- **Core comparison principle for the Laplacian (Proposition 7.3, Steps 1–3).** If `F₀ = u₁ - u₂`
off zero is continuous, vanishes outside a ball, and satisfies `Δ F₀ ≥ -K` weakly, `u₁` is
continuous off zero, `u₂ ≥ 0` admits quadratic approximations at one scale almost everywhere, and
both `u₁` and `u₂` satisfy the quadratic tests for a downward-closed set `Γ`, then `u₁ ≤ u₂` off
zero. -/
theorem le_of_satisfiesQuadraticTests (hd : 2 ≤ d) {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΓ : ∀ S₁ S₂, S₂ ∈ Γ → (S₂ - S₁).PosSemidef → S₁ ∈ Γ) {K : ℝ} (hK : 0 ≤ K)
    {u₁ u₂ F₀ : Space d → ℝ} (hF₀ : Continuous F₀) (hF₀s : ∃ ρ, ∀ Y : Space d, ρ < ‖Y‖ → F₀ Y = 0)
    (hF₀Δ : IsWeakSubharmonicOn (fun Y => F₀ Y + K / (2 * d) * ‖Y‖ ^ 2) Set.univ)
    (hF₀u : ∀ Y, Y ≠ 0 → F₀ Y = u₁ Y - u₂ Y) (hu₂ : ∀ Y, Y ≠ 0 → 0 ≤ u₂ Y)
    (hu₁c : ContinuousOn u₁ {0}ᶜ)
    (happrox : ∀ᵐ a : Space d, a ≠ 0 → ∀ δ > 0, ∀ᶠ r in 𝓝[>] 0, ∃ (S : Matrix (Fin d) (Fin d) ℝ)
      (v : Fin d → ℝ) (c : ℝ), S.IsSymm ∧ ∀ Y ∈ Metric.closedBall a r,
        |u₂ Y - quadPolyOn S v c Y| ≤ δ * r ^ 2)
    (t₁ : SatisfiesQuadraticTests Γ u₁) (t₂ : SatisfiesQuadraticTests Γ u₂) :
    ∀ Y, Y ≠ 0 → u₁ Y ≤ u₂ Y := by
  intro Y₀ hY₀
  by_contra hlt
  have hF₀Y₀ : 0 < F₀ Y₀ := by
    rw [hF₀u Y₀ hY₀]
    linarith
  set N : Set (Space d) :=
    {a | ¬ (a ≠ 0 → ∀ δ > 0, ∀ᶠ r in 𝓝[>] 0, ∃ (S : Matrix (Fin d) (Fin d) ℝ)
      (v : Fin d → ℝ) (c : ℝ), S.IsSymm ∧ ∀ Y ∈ Metric.closedBall a r,
        |u₂ Y - quadPolyOn S v c Y| ≤ δ * r ^ 2)} with hN_def
  have hN : volume N = 0 := ae_iff.1 happrox
  obtain ⟨a, ε, ρ₀, vP, cP, ha_ne, ha_notN, hε, hρ₀, hF₀a_pos, hF₀a_eq, hF₀_le⟩ :=
    exists_contact_point_of_pos hd hK hF₀ hF₀s hF₀Δ ⟨Y₀, hF₀Y₀⟩ hN
  have hu₁a_pos : 0 < u₁ a := by
    have h1 := hF₀u a ha_ne
    have h2 := hu₂ a ha_ne
    linarith
  have ha_open : ({0} : Set (Space d))ᶜ ∈ 𝓝 a :=
    isClosed_singleton.isOpen_compl.mem_nhds ha_ne
  have hu₁_contAt : ContinuousAt u₁ a := hu₁c.continuousAt ha_open
  have hev_nhds : ∀ᶠ Y in 𝓝 a, Y ≠ 0 ∧ 0 < u₁ Y :=
    (Filter.eventually_iff.2 ha_open).and (hu₁_contAt.eventually (Ioi_mem_nhds hu₁a_pos))
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff_ball.1 hev_nhds
  set r₁ : ℝ := r₂ / 2 with hr₁_def
  have hr₁ : 0 < r₁ := by positivity
  have hr₁_sub : ∀ Y ∈ closedBall a r₁, Y ≠ 0 ∧ 0 < u₁ Y := fun Y hY =>
    hr₂_sub Y (closedBall_subset_ball (by linarith) hY)
  set δ : ℝ := ε / 32 with hδ_def
  have hδ : 0 < δ := by positivity
  have ha_approx : ∀ᶠ r in 𝓝[>] 0, ∃ (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (c : ℝ),
      S.IsSymm ∧ ∀ Y ∈ closedBall a r, |u₂ Y - quadPolyOn S v c Y| ≤ δ * r ^ 2 := by
    have h := ha_notN
    simp only [hN_def, mem_ofPred_eq, not_not] at h
    exact h ha_ne δ hδ
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min r₁ ρ₀) :=
    Ioo_mem_nhdsGT (lt_min hr₁ hρ₀)
  obtain ⟨r, ⟨hr, hr_lt⟩, S, v, c, hS, hQ⟩ := (hsmall.and ha_approx).exists
  have hr_le₁ : r ≤ r₁ := (lt_of_lt_of_le hr_lt (min_le_left _ _)).le
  have hr_le₀ : r ≤ ρ₀ := (lt_of_lt_of_le hr_lt (min_le_right _ _)).le
  have h0 : closedBall a r ⊆ ({0} : Set (Space d))ᶜ := fun Y hY =>
    (hr₁_sub Y (closedBall_subset_closedBall hr_le₁ hY)).1
  have hu₁_pos : ∀ Y ∈ closedBall a r, 0 < u₁ Y := fun Y hY =>
    (hr₁_sub Y (closedBall_subset_closedBall hr_le₁ hY)).2
  have hu₁c_ball : ContinuousOn u₁ (closedBall a r) := hu₁c.mono h0
  have hu₂c_ball : ContinuousOn u₂ (closedBall a r) := by
    refine (hu₁c_ball.sub hF₀.continuousOn).congr fun Y hY => ?_
    have hY_ne : Y ≠ 0 := h0 hY
    have := hF₀u Y hY_ne
    simp only [Pi.sub_apply]
    linarith
  have hP_le : ∀ Y ∈ closedBall a r,
      u₁ Y - u₂ Y ≤ quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) vP cP Y := fun Y hY => by
    rw [← hF₀u Y (h0 hY)]
    exact hF₀_le Y (closedBall_subset_closedBall hr_le₀ hY)
  have hP_eq : u₁ a - u₂ a = quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) vP cP a := by
    rw [← hF₀u a ha_ne]
    exact hF₀a_eq
  obtain ⟨hmem, hnot⟩ := mem_and_notMem_symInterior_of_approx hr hδ h0 hu₁_pos hu₁c_ball hu₂c_ball
    hP_le hP_eq hS hQ t₁ t₂
  set S' : Matrix (Fin d) (Fin d) ℝ := S - (8 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set S₁ : Matrix (Fin d) (Fin d) ℝ := S - (ε - 8 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS'_symm : S'.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [S', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hS.apply i j]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hS₁_symm : S₁.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [S₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hS.apply i j]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hdiff : S' - S₁ = (ε - 16 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [S', S₁]
    rw [sub_sub_sub_cancel_left, ← sub_smul]
    congr 1
    ring
  have hpos_diff : (S' - S₁).PosDef := by
    rw [hdiff]
    have hcoef : 0 < ε - 16 * δ := by rw [hδ_def]; linarith
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simp only [star_trivial, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    · intro x hx
      have hstar : star x = x := by ext i; simp
      rw [hstar, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hxx : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hx (funext hall)
        have hpos_i : 0 < x i * x i := mul_self_pos.2 hi
        have hle_sum : x i * x i ≤ ∑ j : Fin d, x j * x j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
        simpa [dotProduct] using lt_of_lt_of_le hpos_i hle_sum
      exact mul_pos hcoef hxx
  exact hnot (mem_symInterior_of_posDef_sub hΓ hS₁_symm hS'_symm hmem hpos_diff)

end RandomSandpile
