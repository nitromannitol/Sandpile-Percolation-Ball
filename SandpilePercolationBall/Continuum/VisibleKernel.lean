import SandpilePercolationBall.Continuum.DipoleHessianDeriv

/-!
# The field of one or two dipoles and its merged limit

Fix `d ≥ 2`, a conductivity `a ≠ 0` and write `κ = 1 / (d ω_d a)`. The *dipole kernel* with
pole `z` and moment `A` is `A · ∇_z Γ(|X - z|) = κ ⟪A, X - z⟫ / |X - z|^d` (`dipoleKernel`). When
the pole moves with velocity `n`, its derivative is the *Hessian term*
`(A ⊗ n) : D_z² Γ(|X - z|) = κ (d ⟪A, Y⟫ ⟪n, Y⟫ / |Y|^{d+2} - ⟪A, n⟫ / |Y|^d)`, `Y = X - z`
(`dipoleDerivKernel`, `hasDerivAt_dipoleKernel_add_smul`).

The *pair kernel* with parameters `(z, n, σ, B₁, w)` is
`K(X) = B₁ · ∇_z Γ(|X - z|) + w · Δ_σ(X)`, where
`Δ_σ(X) = (∇_z Γ(|X - z - σ n|) - ∇_z Γ(|X - z|)) / σ` for `σ ≠ 0` is the difference quotient
of the dipole field along the segment from `z` to `z + σ n`, and `Δ_0(X) = D_z² Γ(|X - z|) n`
is its limit (`dipolePairKernel`). For `σ ≠ 0` it is the field of two dipoles,
`A₁ · ∇_z Γ(|X - z|) + A₂ · ∇_z Γ(|X - z - σ n|)` with `A₂ = w / σ` and `A₁ = B₁ - A₂`
(`dipolePairKernel_of_ne_zero`); for `σ = 0` it is the field of a dipole plus a Hessian
functional at `z` (`dipolePairKernel_zero`).

## Main results

* `dipoleKernel_eq_fderiv`, `dipoleDerivKernel_eq_fderiv_fderiv`: the two kernels are the first
  and second derivatives of `w ↦ Γ(|X - w|)` in the pole.
* `continuousAt_dipolePairKernel`: the pair kernel is jointly continuous in `(z, n, σ, B₁, w, X)`
  at every point where `X ≠ z` and `X ≠ z + σ n`, including `σ = 0`
  (`continuousAt_slope_of_hasDerivAt`: a difference quotient extended by the derivative is
  continuous, by the mean value theorem).
* `tendstoUniformlyOn_dipolePairKernel`: on a compact set avoiding both poles, the pair kernel
  depends continuously on its parameters, uniformly in `X`.
-/

open Set Filter Topology Metric InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### The kernels -/

/-- The dipole kernel `A · ∇_z Γ(|X - z|) = κ ⟪A, X - z⟫ / |X - z|^d`, `κ = 1 / (d ω_d a)`
(`dipoleKernel_eq_fderiv`). -/
noncomputable def dipoleKernel (d : ℕ) (a : ℝ) (z A X : Space d) : ℝ :=
  (d * unitBallVolume d * a)⁻¹ * (⟪A, X - z⟫_ℝ / ‖X - z‖ ^ d)

/-- The derivative of the dipole kernel when the pole moves with velocity `n`:
`(A ⊗ n) : D_z² Γ(|X - z|) = κ (d ⟪A, Y⟫ ⟪n, Y⟫ / |Y|^{d+2} - ⟪A, n⟫ / |Y|^d)`, `Y = X - z`
(`hasDerivAt_dipoleKernel_add_smul`, `dipoleDerivKernel_eq_fderiv_fderiv`). -/
noncomputable def dipoleDerivKernel (d : ℕ) (a : ℝ) (z A n X : Space d) : ℝ :=
  (d * unitBallVolume d * a)⁻¹ *
    (d * ⟪A, X - z⟫_ℝ * ⟪n, X - z⟫_ℝ / ‖X - z‖ ^ (d + 2) - ⟪A, n⟫_ℝ / ‖X - z‖ ^ d)

/-- **The pair kernel.** With parameters `(z, n, σ, B₁, w)`:
`B₁ · ∇_z Γ(|X - z|) + w · (∇_z Γ(|X - z - σ n|) - ∇_z Γ(|X - z|)) / σ` for `σ ≠ 0`, and
`B₁ · ∇_z Γ(|X - z|) + (w ⊗ n) : D_z² Γ(|X - z|)` for `σ = 0`. -/
noncomputable def dipolePairKernel (d : ℕ) (a : ℝ) (z n : Space d) (σ : ℝ) (B₁ w X : Space d) :
    ℝ :=
  dipoleKernel d a z B₁ X +
    if σ = 0 then dipoleDerivKernel d a z w n X
    else (dipoleKernel d a (z + σ • n) w X - dipoleKernel d a z w X) / σ

theorem dipoleHessianKernel_zero_right (z A X : Space d) :
    dipoleHessianKernel d a z A 0 X = dipoleKernel d a z A X := by
  simp [dipoleHessianKernel, dipoleKernel]

theorem dipolePairKernel_zero (z n B₁ w X : Space d) :
    dipolePairKernel d a z n 0 B₁ w X =
      dipoleKernel d a z B₁ X + dipoleDerivKernel d a z w n X := by
  simp [dipolePairKernel]

/-- For `σ ≠ 0` the pair kernel is the field of two dipoles,
`A₁ · ∇_z Γ(|X - z|) + A₂ · ∇_z Γ(|X - z - σ n|)` with `A₂ = w / σ`, `A₁ = B₁ - A₂`. -/
theorem dipolePairKernel_of_ne_zero (z n : Space d) {σ : ℝ} (hσ : σ ≠ 0) (B₁ w X : Space d) :
    dipolePairKernel d a z n σ B₁ w X =
      dipoleKernel d a z (B₁ - σ⁻¹ • w) X + dipoleKernel d a (z + σ • n) (σ⁻¹ • w) X := by
  simp only [dipolePairKernel, hσ, ↓reduceIte, dipoleKernel, inner_sub_left, real_inner_smul_left]
  field_simp
  ring

/-! ### Identification with derivatives of the fundamental solution -/

/-- The dipole kernel is the derivative of `w ↦ Γ(|X - w|)` at the pole `z` in the
direction `A`. -/
theorem dipoleKernel_eq_fderiv (hd : 2 ≤ d) {z X : Space d} (hX : X ≠ z) (A : Space d) :
    dipoleKernel d a z A X = fderiv ℝ (fun w => fundamentalSolution d a ‖X - w‖) z A := by
  rw [fderiv_fundamentalSolution_norm_sub_apply hd X hX.symm, dipoleKernel, real_inner_comm]

/-- The Hessian term is the second derivative of `w ↦ Γ(|X - w|)` at the pole `z` in the
directions `n` and `A`. -/
theorem dipoleDerivKernel_eq_fderiv_fderiv (hd : 2 ≤ d) {z X : Space d} (hX : X ≠ z)
    (A n : Space d) :
    dipoleDerivKernel d a z A n X =
      fderiv ℝ (fderiv ℝ fun w => fundamentalSolution d a ‖X - w‖) z n A := by
  rw [fderiv_fderiv_fundamentalSolution_norm_sub_apply hd X hX.symm, dipoleDerivKernel,
    real_inner_comm (X - z) A, real_inner_comm (X - z) n, real_inner_comm A n]
  ring

/-! ### The derivative along a moving pole -/

/-- When the pole moves along `s ↦ z + s n`, the dipole kernel has derivative the Hessian term. -/
theorem hasDerivAt_dipoleKernel_add_smul {z A n X : Space d} {t : ℝ} (hX : X ≠ z + t • n) :
    HasDerivAt (fun s : ℝ => dipoleKernel d a (z + s • n) A X)
      (dipoleDerivKernel d a (z + t • n) A n X) t := by
  have hY : HasDerivAt (fun s : ℝ => X - (z + s • n)) (-n) t := by
    simpa using (((hasDerivAt_id t).smul_const n).const_add z).const_sub X
  have hY0 : X - (z + t • n) ≠ 0 := sub_ne_zero.mpr hX
  have hN0 : ‖X - (z + t • n)‖ ≠ 0 := norm_ne_zero_iff.mpr hY0
  have hN : HasDerivAt (fun s : ℝ => ‖X - (z + s • n)‖)
      (-⟪n, X - (z + t • n)⟫_ℝ / ‖X - (z + t • n)‖) t := by
    have h := hY.norm_sq.sqrt (pow_ne_zero 2 hN0)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    rw [inner_neg_right, real_inner_comm]
    field_simp
  have hI : HasDerivAt (fun s : ℝ => ⟪A, X - (z + s • n)⟫_ℝ) (-⟪A, n⟫_ℝ) t := by
    simpa using (hasDerivAt_const t A).inner ℝ hY
  have h := (hI.div (hN.pow d) (pow_ne_zero d hN0)).const_mul (d * unitBallVolume d * a)⁻¹
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, dipoleDerivKernel]
  generalize X - (z + t • n) = Y at hN0 ⊢
  cases d with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    field_simp
    ring

/-! ### Continuity -/

section Continuity

variable {α : Type*} [TopologicalSpace α] {x : α}

theorem continuousAt_dipoleKernel {z A X : α → Space d} (hz : ContinuousAt z x)
    (hA : ContinuousAt A x) (hX : ContinuousAt X x) (hzX : X x ≠ z x) :
    ContinuousAt (fun y => dipoleKernel d a (z y) (A y) (X y)) x := by
  have hY := hX.sub hz
  have hN : ‖X x - z x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzX)
  exact continuousAt_const.mul ((hA.inner hY).div (hY.norm.pow d) (pow_ne_zero d hN))

theorem continuousAt_dipoleDerivKernel {z A n X : α → Space d} (hz : ContinuousAt z x)
    (hA : ContinuousAt A x) (hn : ContinuousAt n x) (hX : ContinuousAt X x) (hzX : X x ≠ z x) :
    ContinuousAt (fun y => dipoleDerivKernel d a (z y) (A y) (n y) (X y)) x := by
  have hY := hX.sub hz
  have hN : ‖X x - z x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzX)
  exact continuousAt_const.mul
    ((((continuousAt_const.mul (hA.inner hY)).mul (hn.inner hY)).div (hY.norm.pow _)
      (pow_ne_zero _ hN)).sub ((hA.inner hn).div (hY.norm.pow d) (pow_ne_zero d hN)))

/-- **A difference quotient extended by the derivative is continuous.** Let `h y` have
derivative `g y t` at `t` for all `(y, t)` near `(x, 0)`, with `g` jointly continuous at
`(x, 0)`. Then `(y, t) ↦ (h y t - h y 0) / t`, extended by `g y 0` at `t = 0`, is continuous at
`(x, 0)`. -/
theorem continuousAt_slope_of_hasDerivAt {h g : α → ℝ → ℝ}
    (hd : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), HasDerivAt (h q.1) (g q.1 q.2) q.2)
    (hg : ContinuousAt (fun q : α × ℝ => g q.1 q.2) (x, 0)) :
    ContinuousAt (fun q : α × ℝ => if q.2 = 0 then g q.1 0 else (h q.1 q.2 - h q.1 0) / q.2)
      (x, 0) := by
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro s hs hxs
  simp only [↓reduceIte] at hxs
  have hW : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), HasDerivAt (h q.1) (g q.1 q.2) q.2 ∧ g q.1 q.2 ∈ s :=
    hd.and (hg.preimage_mem_nhds (hs.mem_nhds hxs))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.mp hv
  filter_upwards [prod_mem_nhds hu (ball_mem_nhds (0 : ℝ) hε)]
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  have ht' : |t| < ε := by simpa [Real.dist_eq] using ht
  have key : ∀ τ : ℝ, |τ| < ε → HasDerivAt (h y) (g y τ) τ ∧ g y τ ∈ s := fun τ hτ =>
    huv (show (y, τ) ∈ u ×ˢ v from ⟨hy, hεv (by simpa [Real.dist_eq] using hτ)⟩)
  have hcont : ∀ τ : ℝ, |τ| < ε → ContinuousAt (h y) τ := fun τ hτ =>
    (key τ hτ).1.continuousAt
  simp only [mem_preimage]
  rw [abs_lt] at ht'
  rcases lt_trichotomy t 0 with htn | rfl | htp
  · -- Mean value theorem on `[t, 0]`.
    have hsm : ∀ τ ∈ Icc t 0, |τ| < ε := fun τ hτ => by
      rw [abs_lt]
      constructor <;> linarith [hτ.1, hτ.2]
    obtain ⟨τ, hτ, heq⟩ := exists_hasDerivAt_eq_slope (h y) (g y) htn
      (fun τ hτ => (hcont τ (hsm τ hτ)).continuousWithinAt)
      (fun τ hτ => (key τ (hsm τ (Ioo_subset_Icc_self hτ))).1)
    have hτs := (key τ (hsm τ (Ioo_subset_Icc_self hτ))).2
    rw [heq, zero_sub, div_neg, ← neg_div, neg_sub] at hτs
    simpa only [htn.ne, ↓reduceIte] using hτs
  · simpa using (key 0 (by simpa using hε)).2
  · -- Mean value theorem on `[0, t]`.
    have hsm : ∀ τ ∈ Icc 0 t, |τ| < ε := fun τ hτ => by
      rw [abs_lt]
      constructor <;> linarith [hτ.1, hτ.2]
    obtain ⟨τ, hτ, heq⟩ := exists_hasDerivAt_eq_slope (h y) (g y) htp
      (fun τ hτ => (hcont τ (hsm τ hτ)).continuousWithinAt)
      (fun τ hτ => (key τ (hsm τ (Ioo_subset_Icc_self hτ))).1)
    have hτs := (key τ (hsm τ (Ioo_subset_Icc_self hτ))).2
    rw [heq, sub_zero] at hτs
    simpa only [htp.ne', ↓reduceIte] using hτs

/-- **Joint continuity of the pair kernel**, at every point where `X` differs from both poles
`z` and `z + σ n` (for `σ = 0`: where `X ≠ z`). -/
theorem continuousAt_dipolePairKernel {z n B₁ w X : α → Space d} {σ : α → ℝ}
    (hz : ContinuousAt z x) (hn : ContinuousAt n x) (hσ : ContinuousAt σ x)
    (hB₁ : ContinuousAt B₁ x) (hw : ContinuousAt w x) (hX : ContinuousAt X x)
    (h₁ : X x ≠ z x) (h₂ : X x ≠ z x + σ x • n x) :
    ContinuousAt (fun y => dipolePairKernel d a (z y) (n y) (σ y) (B₁ y) (w y) (X y)) x := by
  have hD := continuousAt_dipoleKernel (a := a) hz hB₁ hX h₁
  rcases eq_or_ne (σ x) 0 with h0 | h0
  · -- Merged limit: the difference quotient extended by the Hessian term.
    set H : α → ℝ → ℝ := fun y s => dipoleKernel d a (z y + s • n y) (w y) (X y)
    set G : α → ℝ → ℝ := fun y s => dipoleDerivKernel d a (z y + s • n y) (w y) (n y) (X y)
    have hz' : ContinuousAt (fun q : α × ℝ => z q.1 + q.2 • n q.1) (x, 0) :=
      (hz.comp continuousAt_fst).add (continuousAt_snd.smul (hn.comp continuousAt_fst))
    have hX' : ContinuousAt (fun q : α × ℝ => X q.1) (x, 0) := hX.comp continuousAt_fst
    have hne : X x ≠ z x + (0 : ℝ) • n x := by rwa [zero_smul, add_zero]
    have hd : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), HasDerivAt (H q.1) (G q.1 q.2) q.2 := by
      filter_upwards [(hX'.sub hz').eventually_ne (sub_ne_zero.mpr hne)] with q hq
      exact hasDerivAt_dipoleKernel_add_smul (sub_ne_zero.mp hq)
    have hG : ContinuousAt (fun q : α × ℝ => G q.1 q.2) (x, 0) :=
      continuousAt_dipoleDerivKernel hz' (hw.comp continuousAt_fst) (hn.comp continuousAt_fst)
        hX' hne
    have hS := continuousAt_slope_of_hasDerivAt hd hG
    have hS' := ContinuousAt.comp_of_eq hS (continuousAt_id.prodMk hσ) (by rw [h0]; rfl)
    convert hD.add hS' using 1
    funext y
    simp [dipolePairKernel, H, G]
  · -- Two separate poles: the difference quotient.
    have hD₂ := continuousAt_dipoleKernel (a := a) (hz.add (hσ.smul hn)) hw hX h₂
    have hD₃ := continuousAt_dipoleKernel (a := a) hz hw hX h₁
    refine (hD.add ((hD₂.sub hD₃).div hσ h0)).congr ?_
    filter_upwards [hσ.eventually_ne h0] with y hy
    simp [dipolePairKernel, hy]

end Continuity

/-- On a compact set `S` avoiding both poles `z` and `z + σ n`, the pair kernel with parameters
`q` converges uniformly to the pair kernel with parameters `p = (z, n, σ, B₁, w)` as `q → p`. -/
theorem tendstoUniformlyOn_dipolePairKernel {S : Set (Space d)} (hS : IsCompact S)
    {p : Space d × Space d × ℝ × Space d × Space d} (h₁ : p.1 ∉ S)
    (h₂ : p.1 + p.2.2.1 • p.2.1 ∉ S) :
    TendstoUniformlyOn
      (fun (q : Space d × Space d × ℝ × Space d × Space d) X =>
        dipolePairKernel d a q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 X)
      (dipolePairKernel d a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (𝓝 p) S := by
  intro u hu
  set W : Set (Space d × Space d × ℝ × Space d × Space d) :=
    {q | q.1 ∉ S ∧ q.1 + q.2.2.1 • q.2.1 ∉ S}
  have hW : W ∈ 𝓝 p :=
    ((hS.isClosed.isOpen_compl.preimage continuous_fst).inter
      (hS.isClosed.isOpen_compl.preimage (by fun_prop))).mem_nhds ⟨h₁, h₂⟩
  have hc : ContinuousOn
      (Function.uncurry fun (q : Space d × Space d × ℝ × Space d × Space d) X =>
        dipolePairKernel d a q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 X) (W ×ˢ S) := by
    rintro ⟨q, X⟩ ⟨⟨hq₁, hq₂⟩, hX⟩
    exact (continuousAt_dipolePairKernel continuousAt_fst.fst continuousAt_fst.snd.fst
      continuousAt_fst.snd.snd.fst continuousAt_fst.snd.snd.snd.fst
      continuousAt_fst.snd.snd.snd.snd continuousAt_snd (fun h => hq₁ (h ▸ hX))
      (fun h => hq₂ (h ▸ hX))).continuousWithinAt
  obtain ⟨v, hv, hvu⟩ := hS.mem_uniformity_of_prod hc (mem_of_mem_nhds hW) (symm_le_uniformity hu)
  rw [nhdsWithin_eq_nhds.mpr hW] at hv
  filter_upwards [hv] with q hq X hX
  exact hvu q hq X hX

end SandpileBall
