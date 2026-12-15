import SandpilePercolationBall.LocalDensity.ListCatchHit
import SandpilePercolationBall.LocalDensity.ListCatchParts
import SandpilePercolationBall.LocalDensity.ListCatchCount
import SandpilePercolationBall.LocalDensity.ListCatchShell
import SandpilePercolationBall.LocalDensity.ListCatchErgodic
import SandpilePercolationBall.LocalDensity.ListCatchUnique

/-!
# Violations are caught by list events

A violation of the tests of a form of Proposition 3.6 (`PropTest`) lies in one of a controlled
number of list events (`ListCatch`). This is the counterpart of the counting of lists in Lemma 7.6
and of the reduction in Section 8.9. The proof combines the majorants on the list events, the
ergodic count of the centers where the local events fail, the estimate for the drops of the
solution `H`, the uniqueness of the harmonic coordinates after changing finitely many bonds, and
the count of the labels of the lists.
-/

open MeasureTheory Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-- The bound `J` on the sums of the coefficients of the majorants is at least `1`. -/
theorem one_le_listJ (d m : ℕ) : 1 ≤ listJ d m := by
  have h : (0 : ℝ) ≤ (2 * majorantDegree d m + 1 : ℝ) ^ (2 * m + 3) ^ d := by positivity
  unfold listJ
  linarith

/-- **Violations are caught by list events, from the parts.** Let `d ≥ 2`, `a > 0` and `K ≥ 1`.
Assume that almost surely harmonic coordinates exist and are unique, also after changing finitely
many bonds, that a normalized Green function exists, and that the ergodic count of the bad
centers, the estimate for the drops of `H`, and the majorants on the list events with their null
measurability hold. Then violations of the tests are caught by list events. -/
theorem listCatch_of_parts (hd : 2 ≤ d) {p : unitInterval} {Γ : ListEnv d} (ha : 0 < Γ.a)
    (hK : 1 ≤ Γ.K)
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (huniq : LiftsUniqueOnOverwrite d p)
    (hgreen : ∀ᵐ ω ∂percolation d p,
      ∃ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d Γ.a ω g)
    (herg : ListErgodicCount p Γ) (htan : TangentEventually d p Γ.κ)
    (hmaj : ListMajorantsProperty p Γ) (hmeas : ListGoodNullMeasurable p Γ) :
    ListCatch d p Γ.a Γ.Reg Γ.B Γ.κ Γ.A := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : d ≠ 0 := by omega
  intro X₀ ρ P hρ hP t lam α ζ η C hα hζ hη hC
  obtain ⟨γ₀, hγ₀, hδtan⟩ := htan X₀ ρ P t hρ hP
  set γ := min γ₀ (1 / 2) with hγdef
  have hγ : 0 < γ := lt_min hγ₀ (by norm_num)
  have hγ1 : γ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨δ, hδ, -, hshell⟩ :=
    exists_card_shell_le hd1 X₀ hρ (by positivity : 0 < α / 4) (‖X₀‖ + ρ)
  obtain ⟨Ctan, hCtan, hCtan_ae⟩ := hδtan (δ / 2) (by positivity)
  set τ : ℝ := (2 * (‖X₀‖ + ρ + 1) + 3) ^ d with hτ
  have hτ0 : 0 < τ := by positivity
  refine ⟨γ, δ, α / (2 * τ), entropyConst d (C / ζ * Γ.K), τ * (2 * (C / ζ) + 1) ^ d, hγ, hδ,
    by positivity, fun q hq => ?_⟩
  obtain ⟨m₁, hm₁⟩ := herg (‖X₀‖ + ρ) (α / 4) (by positivity)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 (eventually_six_le_mul_sq hη)
  refine ⟨max (max m₁ m₂) 1, fun m hm => ?_⟩
  have hm₁m : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm₂m : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨s₁, hs₁⟩ := hm₁ m hm₁m
  obtain ⟨s₀, hs₀s₁, hs₀1, hs₀b⟩ := ((eventually_ge_atTop s₁).and ((eventually_ge_atTop 1).and
    (eventually_isLargeBase (Γ.K * m)))).exists
  set Θ : ListData d := ⟨X₀, ρ, P, t, lam, ζ, η, C, q, m, s₀, δ, γ, Ctan⟩ with hΘdef
  have hΘ : Θ.IsValid Γ :=
    { ρ_pos := hρ, harmonic := hP, ζ_pos := hζ, η_pos := hη, C_pos := hC, q_pos := hq,
      six_le := hm₂ m hm₂m, one_le_m := hm1, one_le_s₀ := hs₀1, largeBase := hs₀b,
      δ_pos := hδ, γ_pos := hγ, γ_lt_one := hγ1, Ctan_nonneg := hCtan }
  obtain ⟨Cst, hCst⟩ := hmaj Θ hΘ
  refine ⟨listJ d m, Cst, s₀, one_le_listJ d m, hs₀1, fun cstar hcstar => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hCst cstar hcstar (α / (2 * τ))
  choose T hTsub hTmeas hTae using fun (ℓ : ListLabel d) (n : ℕ) =>
    (hmeas Θ hΘ ℓ n).exists_measurable_subset_ae_eq
  set labels : ℕ → Finset (ListLabel d) := fun n => listLabels Γ Θ cstar (α / (2 * τ)) n
    with hlabels
  set lab : ℕ → ℕ → ListLabel d := fun n k => (labels n).toList.getD k ⟨0, ∅, 0, 0, 0⟩
    with hlab
  have hlab_mem : ∀ n k, k < (labels n).card → lab n k ∈ labels n := by
    intro n k hk
    have hk' : k < (labels n).toList.length := by simpa using hk
    simp only [hlab, List.getD_eq_getElem _ _ hk']
    exact Finset.mem_toList.1 (List.getElem_mem hk')
  refine ⟨cstar / 2, fun n => if n₀ ≤ n then (labels n).card else 0,
    fun n k => listEventData Γ Θ n (lab n k) (T (lab n k) n), half_pos hcstar, ?_, ?_, ?_⟩
  · filter_upwards [eventually_card_listLabels_le hd1 hΘ hK cstar (α / (2 * τ)),
      eventually_ge_atTop n₀] with n hn hn₀n
    simp only [hn₀n, ↓reduceIte]
    exact hn
  · intro n k hk
    have hn : n₀ ≤ n := by
      by_contra h
      simp [h] at hk
    have hk' : k < (labels n).card := by simpa [hn] using hk
    have hmem := hlab_mem n k hk'
    refine ⟨hTmeas _ _, (isAdmissibleLabel_of_mem_listLabels hmem).le_card,
      by exact_mod_cast card_Z_le_of_mem_listLabels hmem, fun ω₀ hω₀ => ?_⟩
    obtain ⟨M, hM⟩ := hn₀ n hn _ hmem ω₀ (hTsub _ _ hω₀)
    exact ⟨M, hM.mono (hTsub _ _)⟩
  · have hnull : ∀ᵐ ω ∂percolation d p, ∀ n, ∀ ℓ ∈ labels n,
        ω ∈ listGood Γ Θ ℓ n → ω ∈ T ℓ n := by
      refine ae_all_iff.2 fun n => ?_
      refine (eventually_all_finset (labels n)).2 fun ℓ _ => ?_
      filter_upwards [(hTae ℓ n).mem_iff] with ω h hω using h.2 hω
    filter_upwards [hae, huniq, hgreen, hCtan_ae, hs₁ s₀ hs₀s₁, hnull]
      with ω hω hlifts hg htanω hergω hnullω hreg Φ hΦ
    filter_upwards [htanω (chosenLift ω) (isCoordinateLift_chosenLift hω.2), hergω,
      (tendsto_scale_atTop hd0).eventually hshell, eventually_listScaleGood hd1 (Θ := Θ) hs₀1 hδ,
      hreg ⌈‖X₀‖ + ρ + 1⌉₊, eventually_ge_atTop n₀]
      with n htann hergn hshelln hscalen hregn hn₀n hviol
    have hregΘ : ∀ o ∈ listTranslations Θ n, ω ∈ Γ.Reg (listD Θ n) o := by
      intro o ho
      refine hregn o (mem_siteCubeAt.2 fun i => (mem_siteCubeAt.1 ho i).trans ?_)
      have hR : 0 ≤ scale d n := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hR)
    have hpow : scale d n ^ (1 - γ₀) ≤ scale d n ^ (1 - γ) :=
      Real.rpow_le_rpow_of_exponent_le hscalen.one_le (by linarith [min_le_left γ₀ (1 / 2)])
    obtain ⟨ℓ, hℓ, hgood⟩ := exists_mem_listLabels_of_testViolation hd ha hK hΘ hα hΦ
      { unique := hω.1, lifts := hlifts, green := hg, regular := hregΘ,
        tangent := fun e h₁ h₂ h₃ =>
          (htann e h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_left hpow hCtan),
        bad := hergn, shell := hshelln, scale := hscalen } hviol
    rw [show listTransConst Θ = τ from rfl] at hℓ
    obtain ⟨k, hk, hkℓ⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hℓ)
    have hk' : k < (labels n).card := by simpa using hk
    refine ⟨k, by simpa only [hn₀n, ↓reduceIte] using hk', ?_⟩
    have hlabk : lab n k = ℓ := (List.getD_eq_getElem _ _ hk).trans hkℓ
    change ω ∈ T (lab n k) n
    rw [hlabk]
    exact hnullω n ℓ hℓ hgood

/-- The environment of the list events for the conductivity `θ(p) κ`, the regularity events
`Reg`, the path length `B`, the diffusivity `κ`, the integers `A, K` and events `E` of
`RowProperty`, and the second coordinate. -/
noncomputable def listEnvOf (hd : 2 ≤ d) (p : unitInterval) (κ : ℝ)
    (Reg : ℕ → Site d → Set (Config d)) (B A K : ℕ) (E : ℕ → Set (Config d)) : ListEnv d :=
  ⟨homogenizedConductivity d p κ, Reg, B, κ, A, K, E, ⟨1, by omega⟩⟩

/-- **Violations are caught by list events, from the inputs.** Let `d ≥ 2` and `0 < p < 1` with
the good cube and Green function estimates for the diffusivity `κ > 0` and the density tail.
Assume the failure bounds `ProtectFailureInput` for the second coordinate, a form of
Proposition 3.5 with `A, K, E`, the estimate for the drops of `H`, and the majorants on the list
events with their null measurability. Then violations of the tests are caught by list events, for
the conductivity `θ(p) κ`. -/
theorem listCatch_of_inputs (hd : 2 ≤ d) {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {κ : ℝ} (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) {A K : ℕ}
    {E : ℕ → Set (Config d)} {Reg : ℕ → Site d → Set (Config d)} {B : ℕ}
    (hprotect : ProtectFailureInput d p A K E ⟨1, by omega⟩) (hrow : RowProperty d p A K E)
    (htan : TangentEventually d p κ)
    (hmaj : ListMajorantsProperty p (listEnvOf hd p κ Reg B A K E))
    (hmeas : ListGoodNullMeasurable p (listEnvOf hd p κ Reg B A K E)) :
    ListCatch d p (homogenizedConductivity d p κ) Reg B κ A := by
  have hae := ae_coordinateLiftsUnique hd hκ hgood hdens hgreen
  have ha : 0 < homogenizedConductivity d p κ :=
    mul_pos (percolationProbability_pos (by omega) hgood) hκ
  obtain ⟨Cg, C₁, -, -, hG⟩ := ae_hasGreenAsymptotics hd hgreen
  have hK : 1 ≤ K := by have := hrow.lt; omega
  exact listCatch_of_parts (Γ := listEnvOf hd p κ Reg B A K E) hd ha hK hae
    (liftsUniqueOnOverwrite hd hp₀ hp₁ hκ hgood hdens hgreen)
    (hG.mono fun _ ⟨_, _, _, hg, _⟩ => hg)
    (listErgodicCount (by omega) hae hprotect hrow.measurableSet hrow.tendsto) htan hmaj hmeas

/-- **A form of Proposition 3.6.** Under the hypotheses of `listCatch_of_inputs`, assume also the
cancellation estimate `CancelFiniteInput` for the conductivity `θ(p) κ` with the regularity events
`Reg` and the path length `B`, and the regularity of these events. Then `PropTest` holds. -/
theorem prop_test_of_listInputs (hd : 2 ≤ d) {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {κ : ℝ} (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) {A K : ℕ}
    {E : ℕ → Set (Config d)} {Reg : ℕ → Site d → Set (Config d)} {B : ℕ}
    (hcancel : CancelFiniteInput d p (homogenizedConductivity d p κ) Reg B)
    (hprotect : ProtectFailureInput d p A K E ⟨1, by omega⟩) (hreg : RegularityInput d p Reg)
    (hrow : RowProperty d p A K E) (htan : TangentEventually d p κ)
    (hmaj : ListMajorantsProperty p (listEnvOf hd p κ Reg B A K E))
    (hmeas : ListGoodNullMeasurable p (listEnvOf hd p κ Reg B A K E)) :
    PropTest d p κ A :=
  prop_test_of_listCatch (by omega) hcancel hreg
    (listCatch_of_inputs hd hp₀ hp₁ hκ hgood hdens hgreen hprotect hrow htan hmaj hmeas)

end SandpileBall
