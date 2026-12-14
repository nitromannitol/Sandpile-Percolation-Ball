import SandpilePercolationBall.LocalDensity.PropTestInputs
import SandpilePercolationBall.LocalDensity.PropTestProduct

/-!
# The conditional probability of a list event

The bound `(2q)^{|Z|} + J^{|Z|} e^{-D^{0.1}}` for the probability of the event of a list with
centers `Z` and vectors `b_z`, as in Steps 2, 4 and 5 of Section 6.9. The indicator of the event
is at most the product of the majorants `p_z(r_z) = ∑_g c_{z,g} e^{2πi⟨g, r_z⟩}`, where
`r_z = θ_z - (H + b_z · Φ)` and `θ_z` is fixed. Expanding the product, the constant term is at
most `(2q)^{|Z|}`, every other term is bounded by `CancelFiniteInput`, and the coefficients sum to
at most `J^{|Z|}`. Averaging over the fixed bonds gives `list_event_prob_le`.
-/

open MeasureTheory Complex Finset
open scoped Real RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Characters and majorants -/

/-- The character `e^{2πi⟨g, θ - (H + b · Φ)⟩}` of the frequency `g` on the configuration `ω`,
with the pairing over `Q`, `H` the solution `tangentSolution` of `ω` and `Φ = Ψ ω`. -/
noncomputable def listChar (Ψ : Config d → Site d → Space d) (X₀ : Space d) (ρ : ℝ)
    (P : Space d → ℝ) (t R : ℝ) (Q : Finset (Site d)) (θ : Site d → ℝ) (b : Space d)
    (g : Site d → ℤ) (ω : Config d) : ℂ :=
  exp (2 * π * I * ((∑ s ∈ Q, (g s : ℝ) * (θ s - (tangentSolution ω X₀ ρ P t R s +
    ⟪b, Ψ ω s⟫)) : ℝ) : ℂ))

/-- A choice `σ` of one frequency per center of `Z`, extended by zero off `Z`. -/
noncomputable def piExtend (Z : Finset (Site d)) (σ : ∀ z ∈ Z, Site d → ℤ) :
    Site d → Site d → ℤ :=
  fun z => if hz : z ∈ Z then σ z hz else 0

theorem piExtend_of_mem {Z : Finset (Site d)} (σ : ∀ z ∈ Z, Site d → ℤ) {z : Site d}
    (hz : z ∈ Z) : piExtend Z σ z = σ z hz := by
  simp only [piExtend, hz, ↓reduceDIte]

/-- The majorants `p_z(r) = ∑_{g ∈ freq z} coeff z g e^{2πi⟨g, r⟩}` at the centers of a list, the
constant term being the frequency `0`, and the fixed functions `offset z = θ_z`. -/
structure ListMajorant (d : ℕ) where
  /-- The frequencies at each center. -/
  freq : Site d → Finset (Site d → ℤ)
  /-- The coefficients at each center. -/
  coeff : Site d → (Site d → ℤ) → ℂ
  /-- The fixed function `θ_z` at each center. -/
  offset : Site d → Site d → ℝ

/-- **The majorants of a list on a reference configuration `ω₀`**, for the event `T`:

* the frequency `0` is present at each center, with real coefficient `m_z ∈ [0, 2q]`, and the
  coefficients at each center sum to at most `J` in modulus;
* for every assignment of the random bonds, the indicator of `T` is at most the real part of the
  product of the majorants evaluated at `θ_z - (H + b_z · Φ)`;
* for every choice of frequencies, not all zero, `FiniteFData` holds on `ω₀` for the charges
  `f_z = -g_z`, with some `W`. -/
structure IsListMajorant (p : unitInterval) (a : ℝ) (Reg : ℕ → Site d → Set (Config d)) (B : ℕ)
    (Ψ : Config d → Site d → Space d) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ)
    (t C c γ δ : ℝ) (D : ℕ) (o' : Site d) (A' : Finset (Site d)) (R : ℝ) (Z : Finset (Site d))
    (b : Site d → Space d) (b₀ h : Space d) (q J : ℝ) (T : Set (Config d)) (M : ListMajorant d)
    (ω₀ : Config d) : Prop where
  zero_mem : ∀ z ∈ Z, (0 : Site d → ℤ) ∈ M.freq z
  coeff_zero : ∀ z ∈ Z, ∃ r : ℝ, M.coeff z 0 = r ∧ 0 ≤ r ∧ r ≤ 2 * q
  sum_norm_le : ∀ z ∈ Z, ∑ g ∈ M.freq z, ‖M.coeff z g‖ ≤ J
  indicator_le : ∀ x : revealBits A' D B ω₀ → Bool,
    T.indicator 1 (overwrite ω₀ (revealBits A' D B ω₀) x) ≤
      (∏ z ∈ Z, ∑ g ∈ M.freq z, M.coeff z g * listChar Ψ X₀ ρ P t R (siteCubeAt o' (D ^ 2))
        (M.offset z) (b z) g (overwrite ω₀ (revealBits A' D B ω₀) x)).re
  finiteF : ∀ σ ∈ Z.pi M.freq, (∃ z, ∃ hz : z ∈ Z, σ z hz ≠ 0) → ∃ W : ℝ,
    FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ
      { D := D, o' := o', A' := A', R := R, Z := Z, f := fun z s => -piExtend Z σ z s, b := b,
        b₀ := b₀, h := h, W := W } ω₀

/-! ### The nonconstant terms -/

/-- The product of the characters of a choice of frequencies is `e^{2πi c₀} e^{2πi F}`, with `c₀`
the pairing with the functions `θ_z` and `F` the sum `finiteFPhase` for the charges `-g_z`. -/
theorem prod_listChar_eq (Ψ : Config d → Site d → Space d) (X₀ : Space d) (ρ : ℝ)
    (P : Space d → ℝ) (t R : ℝ) (Q Z : Finset (Site d)) (θ : Site d → Site d → ℝ)
    (b : Site d → Space d) (σ : ∀ z ∈ Z, Site d → ℤ) (ω : Config d) :
    ∏ z ∈ Z.attach, listChar Ψ X₀ ρ P t R Q (θ z.1) (b z.1) (σ z.1 z.2) ω =
      exp (2 * π * I * ((∑ z ∈ Z, ∑ s ∈ Q, (piExtend Z σ z s : ℝ) * θ z s : ℝ) : ℂ)) *
        exp (2 * π * I *
          (finiteFPhase Ψ X₀ ρ P t R Z Q (fun z s => -piExtend Z σ z s) b ω : ℂ)) := by
  have h₁ : ∏ z ∈ Z.attach, listChar Ψ X₀ ρ P t R Q (θ z.1) (b z.1) (σ z.1 z.2) ω =
      ∏ z ∈ Z, listChar Ψ X₀ ρ P t R Q (θ z) (b z) (piExtend Z σ z) ω := by
    rw [← Finset.prod_attach Z]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [piExtend_of_mem σ z.2]
  rw [h₁, ← Complex.exp_add]
  simp only [listChar]
  rw [← Complex.exp_sum]
  congr 1
  simp only [finiteFPhase, Int.cast_neg, neg_mul]
  push_cast
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **The nonconstant terms**: the average over the random bonds of the product of the characters
of a choice of frequencies has modulus at most the bound on the conditional expectation of
`e^{2πi F}` for the charges `-g_z`. -/
theorem norm_sum_prod_listChar_le (p : unitInterval) (Ψ : Config d → Site d → Space d)
    (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t R : ℝ) (Q Z : Finset (Site d))
    (θ : Site d → Site d → ℝ) (b : Site d → Space d) (σ : ∀ z ∈ Z, Site d → ℤ) (ω₀ : Config d)
    (S : Finset (Bond d)) {ε : ℝ}
    (hε : ‖condChar p ω₀ S
      (finiteFPhase Ψ X₀ ρ P t R Z Q (fun z s => -piExtend Z σ z s) b)‖ ≤ ε) :
    ‖∑ x : S → Bool, ((∏ e, bitWeight p (x e) : ℝ) : ℂ) *
      ∏ z ∈ Z.attach, listChar Ψ X₀ ρ P t R Q (θ z.1) (b z.1) (σ z.1 z.2) (overwrite ω₀ S x)‖ ≤
        ε := by
  simp only [prod_listChar_eq]
  have h : ∑ x : S → Bool, ((∏ e, bitWeight p (x e) : ℝ) : ℂ) *
      (exp (2 * π * I * ((∑ z ∈ Z, ∑ s ∈ Q, (piExtend Z σ z s : ℝ) * θ z s : ℝ) : ℂ)) *
        exp (2 * π * I * (finiteFPhase Ψ X₀ ρ P t R Z Q (fun z s => -piExtend Z σ z s) b
          (overwrite ω₀ S x) : ℂ))) =
      exp (2 * π * I * ((∑ z ∈ Z, ∑ s ∈ Q, (piExtend Z σ z s : ℝ) * θ z s : ℝ) : ℂ)) *
        condChar p ω₀ S (finiteFPhase Ψ X₀ ρ P t R Z Q (fun z s => -piExtend Z σ z s) b) := by
    rw [condChar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h, norm_mul, norm_exp_two_pi_mul_I_mul, one_mul]
  exact hε

/-! ### The conditional probability -/

/-- **The conditional probability of a list event.** If `ω₀` carries majorants of the list and the
cancellation bound holds at scale `D`, then the average over the random bonds of the indicator of
`T` is at most `(2q)^{|Z|} + J^{|Z|} e^{-D^{0.1}}`. -/
theorem sum_indicator_le_of_isListMajorant {p : unitInterval} {a : ℝ}
    {Reg : ℕ → Site d → Set (Config d)} {B : ℕ} {Ψ : Config d → Site d → Space d} {X₀ : Space d}
    {ρ : ℝ} {P : Space d → ℝ} {t C c γ δ : ℝ} {D : ℕ} {o' : Site d} {A' : Finset (Site d)}
    {R : ℝ} {Z : Finset (Site d)} {b : Site d → Space d} {b₀ h : Space d} {q J : ℝ}
    {T : Set (Config d)} {M : ListMajorant d} {ω₀ : Config d}
    (hM : IsListMajorant p a Reg B Ψ X₀ ρ P t C c γ δ D o' A' R Z b b₀ h q J T M ω₀)
    (hcancel : ∀ (S : FiniteFSetup d), FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀ → S.D = D →
      ‖condChar p ω₀ (S.bits B ω₀) (finiteFPhase Ψ X₀ ρ P t S.R S.Z S.cube S.f S.b)‖ ≤
        Real.exp (-(S.D : ℝ) ^ (0.1 : ℝ))) :
    ∑ x : revealBits A' D B ω₀ → Bool, (∏ e, bitWeight p (x e)) *
        T.indicator 1 (overwrite ω₀ (revealBits A' D B ω₀) x) ≤
      (2 * q) ^ Z.card + J ^ Z.card * Real.exp (-(D : ℝ) ^ (0.1 : ℝ)) := by
  have hp₀ : (0 : ℝ) ≤ p := p.2.1
  have hp₁ : (p : ℝ) ≤ 1 := p.2.2
  have hε : 0 ≤ Real.exp (-(D : ℝ) ^ (0.1 : ℝ)) := (Real.exp_pos _).le
  have hterm : ∀ σ ∈ Z.pi M.freq, (∃ z, ∃ hz : z ∈ Z, σ z hz ≠ 0) →
      ‖∑ x : revealBits A' D B ω₀ → Bool, ((∏ e, bitWeight p (x e) : ℝ) : ℂ) *
        ∏ z ∈ Z.attach, listChar Ψ X₀ ρ P t R (siteCubeAt o' (D ^ 2)) (M.offset z.1) (b z.1)
          (σ z.1 z.2) (overwrite ω₀ (revealBits A' D B ω₀) x)‖ ≤
        Real.exp (-(D : ℝ) ^ (0.1 : ℝ)) := by
    intro σ hσ hne
    obtain ⟨W, hW⟩ := hM.finiteF σ hσ hne
    have hc := hcancel _ hW rfl
    exact norm_sum_prod_listChar_le p Ψ X₀ ρ P t R (siteCubeAt o' (D ^ 2)) Z M.offset b σ ω₀
      (revealBits A' D B ω₀) hc
  have hmain := sum_mul_le_re_prod_add (β := fun _ => Site d → ℤ) Z M.freq (fun _ => 0)
    hM.zero_mem M.coeff
    (fun z g x => listChar Ψ X₀ ρ P t R (siteCubeAt o' (D ^ 2)) (M.offset z) (b z) g
      (overwrite ω₀ (revealBits A' D B ω₀) x))
    (fun z _ x => by simp [listChar])
    (fun x : revealBits A' D B ω₀ → Bool => ∏ e, bitWeight p (x e))
    (fun x => prod_bitWeight_nonneg (fun _ => hp₀) (fun _ => hp₁) x)
    (sum_prod_bitWeight fun _ => (p : ℝ)) hε hterm
    (fun x => T.indicator 1 (overwrite ω₀ (revealBits A' D B ω₀) x)) hM.indicator_le
  refine hmain.trans ?_
  have h₁ : (∏ z ∈ Z, M.coeff z 0).re ≤ (2 * q) ^ Z.card := by
    choose! r hr using hM.coeff_zero
    exact re_prod_ofReal_le_pow Z (fun z => M.coeff z 0) r (fun z hz => (hr z hz).1)
      (fun z hz => (hr z hz).2.1) (fun z hz => (hr z hz).2.2)
  have h₂ : ∏ z ∈ Z, ∑ g ∈ M.freq z, ‖M.coeff z g‖ ≤ J ^ Z.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun z _ => Finset.sum_nonneg fun g _ => norm_nonneg _)
      hM.sum_norm_le
  have h₃ := mul_le_mul_of_nonneg_left h₂ hε
  linarith

/-- **The probability of a list event.** Assume `CancelFiniteInput`. For `D` large, let `T` be a
measurable event such that every `ω₀ ∈ T` carries majorants of the list, with constant terms at
most `2q` and coefficients summing to at most `J`. Then
`P(T) ≤ (2q)^{|Z|} + J^{|Z|} e^{-D^{0.1}}`. -/
theorem list_event_prob_le {p : unitInterval} {a : ℝ} {Reg : ℕ → Site d → Set (Config d)}
    {B : ℕ} (hcancel : CancelFiniteInput d p a Reg B) {X₀ : Space d} {ρ : ℝ}
    {P : Space d → ℝ} (t : ℝ) (hρ : 0 < ρ) (hP : IsHarmonicQuadratic P) (C c γ δ : ℝ)
    (hc : 0 < c) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (Ψ : Config d → Site d → Space d) (o' : Site d)
      (A' : Finset (Site d)) (R : ℝ) (Z : Finset (Site d)) (b : Site d → Space d)
      (b₀ h : Space d) (q J : ℝ) (T : Set (Config d)), MeasurableSet T → 0 ≤ q → 0 ≤ J →
      (∀ ω₀ ∈ T, ∃ M : ListMajorant d,
        IsListMajorant p a Reg B Ψ X₀ ρ P t C c γ δ D o' A' R Z b b₀ h q J T M ω₀) →
      (percolation d p).real T ≤ (2 * q) ^ Z.card + J ^ Z.card * Real.exp (-(D : ℝ) ^ (0.1 : ℝ))
    := by
  obtain ⟨D₀, hD₀⟩ := hcancel X₀ ρ P t hρ hP C c γ δ hc hγ hδ
  refine ⟨D₀, fun D hD Ψ o' A' R Z b b₀ h q J T hT hq hJ hmaj => ?_⟩
  have hε : 0 ≤ (2 * q) ^ Z.card + J ^ Z.card * Real.exp (-(D : ℝ) ^ (0.1 : ℝ)) := by positivity
  have key := measureReal_inter_le_of_revealAverage_indicator_le p (revealCandidates A' D) B
    (A := Set.univ) MeasurableSet.univ (fun _ _ => by simp) hT
    (ε := (2 * q) ^ Z.card + J ^ Z.card * Real.exp (-(D : ℝ) ^ (0.1 : ℝ))) ?_
  · simpa [Set.univ_inter, probReal_univ] using key
  intro ω _
  by_cases hex : ∃ x₀, overwrite ω (revealBits A' D B ω) x₀ ∈ T
  · obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨M, hM⟩ := hmaj _ hx₀
    have hbound := sum_indicator_le_of_isListMajorant hM fun S hdata hS => by
      have := hD₀ S (hS ▸ hD) Ψ _ hdata
      rw [hS] at this
      rw [hS]
      exact this
    have hS : revealBits A' D B (overwrite ω (revealBits A' D B ω) x₀) =
        revealBits A' D B ω :=
      retainedBondsInCluster_overwrite_retainedBondsInCluster x₀
    rw [hS] at hbound
    simp only [overwrite_overwrite] at hbound
    exact hbound
  · push Not at hex
    have h0 : ∀ x : revealBits A' D B ω → Bool, (∏ e, bitWeight p (x e)) *
        T.indicator 1 (overwrite ω (revealBits A' D B ω) x) = 0 := fun x => by
      rw [Set.indicator_of_notMem (hex x), mul_zero]
    exact (Finset.sum_eq_zero fun x _ => h0 x).le.trans hε

end SandpileBall
