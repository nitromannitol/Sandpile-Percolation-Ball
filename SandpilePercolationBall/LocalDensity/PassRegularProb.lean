import SandpilePercolationBall.LocalDensity.PassRegular
import SandpilePercolationBall.LocalDensity.PassRegularTail
import SandpilePercolationBall.Percolation.BondSupplyDeletion
import SandpilePercolationBall.Percolation.FiniteEnergy

/-!
# The failure probability of the regularity for the passing layers

Section 6 of the proof, estimate `(pass)`: the regularity "fails at a cost which fits the claim".
We bound the probability that a configuration is not regular (`IsPassRegular`) in the box
`Q_R(z)`, uniformly in the center `z`.

* The almost sure properties fail on a null set: the Green function estimate with the thresholds
  `max (M(y), 1)` (given), pre-good large cubes (`ae_forall_eventually_isPreGoodCube`), the lift
  `Φ_ω` being a coordinate lift (given), uniqueness of coordinate lifts
  (`ae_coordinateLiftsUnique`) and bypasses of the bonds with nonzero lift drop
  (`ae_exists_hasBypass_of_liftDrop_ne_zero`).
* At each of the `(2R + 1)^d` sites of the box: the connectivity threshold exceeds `P_t` with
  probability at most `A exp(-(P_t + 1) / A)` (`exists_measureReal_le_connThreshold_le`); some
  scale `s ≥ T₀` is not good with probability at most `A exp(-T₀^b / A)`
  (`exists_measure_not_isGoodScale_le`); the cube of size `ρ` is not pre-good with probability
  at most `C exp(-ρ / C)` (the good-cube estimate), and, after closing one of the `d` bonds
  starting at the site, with probability at most `C exp(-ρ / C) / (1 - p)` (finite energy).

## Main statements

* `exists_measureReal_not_isPassRegular_le`: the probability that a configuration is not regular
  is at most `(2R + 1)^d A (exp(-(P_t + 1) / A) + exp(-T₀^b / A) + exp(-ρ / A))`.
-/

open MeasureTheory Filter Finset

namespace SandpileBall

variable {d : ℕ}

/-- The cube of center `z` and size `r` has `(2r + 1)^d` sites. -/
private lemma card_boxFinsetAt_passRegularProb (z : Site d) (r : ℕ) :
    #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- `B exp(-x / A₁) ≤ A exp(-x / A)` for `0 < A₁ ≤ A`, `0 ≤ B ≤ A` and `x ≥ 0`. -/
private lemma mul_exp_neg_div_le {A₁ A B x : ℝ} (hA₁ : 0 < A₁) (h : A₁ ≤ A) (hB : 0 ≤ B)
    (hBA : B ≤ A) (hx : 0 ≤ x) : B * Real.exp (-x / A₁) ≤ A * Real.exp (-x / A) := by
  have hexp : Real.exp (-x / A₁) ≤ Real.exp (-x / A) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx hA₁ h
  exact mul_le_mul hBA hexp (Real.exp_pos _).le (hB.trans hBA)

/-- A finite union over the sites of a box of events of probability at most `b` has probability
at most `(2R + 1)^d b`. -/
private lemma measureReal_biUnion_boxFinsetAt_le {p : unitInterval} (z : Site d) (R : ℕ)
    (E : Site d → Set (Config d)) {b : ℝ} (hE : ∀ x, (percolation d p).real (E x) ≤ b) :
    (percolation d p).real (⋃ x ∈ boxFinsetAt z R, E x) ≤ (2 * (R : ℝ) + 1) ^ d * b := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun x _ => hE x).trans ?_
  rw [sum_const, card_boxFinsetAt_passRegularProb, nsmul_eq_mul]
  push_cast
  rfl

/-- **The failure probability of the regularity.** In dimension `d ≥ 2`, for `p < 1` and
`κ > 0`, under the good-cube and Green function estimates and the density tail, let `M(y)` be
Green scales with tails `ℙ(M(y) ≥ R) ≤ C_g exp(-R^c / C_g)` such that almost surely a normalized
Green function exists and every one satisfies `(dg)` beyond the thresholds `max (M(y), 1)`.
There are `A, b > 0` such
that for every lift `Φ` which is almost surely a coordinate lift, every center `z`, box radius
`R`, lift threshold `T₀ ≥ 1`, cube radius `ρ` and connectivity bound `P_t`, the configurations
which are not regular have probability at most
`(2R + 1)^d A (exp(-(P_t + 1) / A) + exp(-T₀^b / A) + exp(-ρ / A))`. -/
theorem exists_measureReal_not_isPassRegular_le (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ)
    {a Cg c : ℝ} (hCg : 0 < Cg) (hc : 0 < c) {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    (hMae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ (Φ : Config d → Site d → Space d),
      (∀ᵐ ω ∂(percolation d p), ∃ z' : Site d, IsCoordinateLift ω z' (Φ ω)) →
      ∀ (z : Site d) (R : ℕ) (T₀ : ℝ) (ρ Pt : ℕ), 1 ≤ T₀ →
        (percolation d p).real {ω | ¬ IsPassRegular p a Cg M Φ z R T₀ ρ Pt ω} ≤
          (2 * (R : ℝ) + 1) ^ d * (A * (Real.exp (-((Pt : ℝ) + 1) / A) +
            Real.exp (-(T₀ ^ b) / A) + Real.exp (-(ρ : ℝ) / A))) := by
  obtain ⟨A₁, hA₁, hconn⟩ := exists_measureReal_le_connThreshold_le hgood
  obtain ⟨A₂, b, hA₂, hb, hscale⟩ := exists_measure_not_isGoodScale_le hd hdens hCg hc hM
  obtain ⟨C, hC, hest⟩ := id hgood
  have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 hp₁
  set C' : ℝ := C * (1 + d / (1 - p)) with hC'
  have hCC' : C ≤ C' := le_mul_of_one_le_right hC.le (le_add_of_nonneg_right (by positivity))
  set A : ℝ := max (max A₁ A₂) C' with hA
  have hA₁A : A₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂A : A₂ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hC'A : C' ≤ A := le_max_right _ _
  refine ⟨A, b, hA₁.trans_le hA₁A, hb, fun Φ hΦ z R T₀ ρ Pt hT₀ => ?_⟩
  set μ := percolation d p with hμ
  set θ := percolationProbability d p
  -- The almost sure properties.
  have hnull : ∀ᵐ ω ∂μ, ((∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1) ∧
      (∀ c : Site d, ∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧
      (∃ z' : Site d, IsCoordinateLift ω z' (Φ ω)) ∧ CoordinateLiftsUnique ω ∧
      ∀ e : Bond d, ω e = true → e.1 ∈ infiniteCluster ω → liftDrop ω e ≠ 0 →
        ∃ B : ℕ, HasBypass ω e B := by
    filter_upwards [hMae, ae_forall_eventually_isPreGoodCube hgood, hΦ,
      ae_coordinateLiftsUnique hd hκ hgood hdens hgreen,
      ae_exists_hasBypass_of_liftDrop_ne_zero hd hp₁ hκ hgood hdens hgreen]
      with ω h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄.1, h₅⟩
  set N := {ω | ¬ (((∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1) ∧
      (∀ c : Site d, ∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧
      (∃ z' : Site d, IsCoordinateLift ω z' (Φ ω)) ∧ CoordinateLiftsUnique ω ∧
      ∀ e : Bond d, ω e = true → e.1 ∈ infiniteCluster ω → liftDrop ω e ≠ 0 →
        ∃ B : ℕ, HasBypass ω e B)} with hN
  have hN0 : μ.real N = 0 := by rw [measureReal_def, ae_iff.1 hnull, ENNReal.toReal_zero]
  -- The failures at scale `D`.
  set box := boxFinsetAt z R
  set E₁ := ⋃ x ∈ box, {ω | ((Pt : ℝ) + 1) ≤ (connThreshold ω x : ℝ)}
  set E₂ := ⋃ x ∈ box, {ω | ∃ s ≥ T₀, ¬ IsGoodScale ω θ (densityConstant d 10)
    (fun y => max (M y ω) 1) x s}
  set E₃ := ⋃ x ∈ box, {ω | ¬ IsPreGoodCube ω x ρ}
  set E₄ := ⋃ x ∈ box, ⋃ i : Fin d, {ω | ¬ IsPreGoodCube (closeBond (x, i) ω) x ρ}
  have hsub : {ω | ¬ IsPassRegular p a Cg M Φ z R T₀ ρ Pt ω} ⊆ N ∪ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, not_or] at h
    obtain ⟨⟨⟨⟨hωN, h₁⟩, h₂⟩, h₃⟩, h₄⟩ := h
    have hQ := not_not.1 hωN
    simp only [E₁, E₂, E₃, E₄, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at h₁ h₂ h₃ h₄
    refine hω ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2, fun x hx => ?_,
      fun x hx s hs => ?_, fun x hx => ?_, fun j hj => ?_⟩
    · have h := h₁ x (mem_boxFinsetAt.2 hx)
      rw [not_le] at h
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h)
    · exact not_not.1 fun h => h₂ x (mem_boxFinsetAt.2 hx) s ⟨hs, h⟩
    · exact not_not.1 (h₃ x (mem_boxFinsetAt.2 hx))
    · exact not_not.1 (h₄ j.1 (mem_boxFinsetAt.2 hj) j.2)
  -- The bounds at one site.
  have hb₁ : ∀ x, μ.real {ω | ((Pt : ℝ) + 1) ≤ (connThreshold ω x : ℝ)} ≤
      A₁ * Real.exp (-((Pt : ℝ) + 1) / A₁) := fun x => hconn x _
  have hb₂ : ∀ x, μ.real {ω | ∃ s ≥ T₀, ¬ IsGoodScale ω θ (densityConstant d 10)
      (fun y => max (M y ω) 1) x s} ≤ A₂ * Real.exp (-(T₀ ^ b) / A₂) := fun x =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hscale x T₀ hT₀)
  have hb₃ : ∀ x, μ.real {ω | ¬ IsPreGoodCube ω x ρ} ≤ C * Real.exp (-(ρ : ℝ) / C) := fun x =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (measure_not_isPreGoodCube_le hC hest x ρ)
  have hb₄ : ∀ x, μ.real (⋃ i : Fin d, {ω | ¬ IsPreGoodCube (closeBond (x, i) ω) x ρ}) ≤
      d * (C * Real.exp (-(ρ : ℝ) / C) / (1 - p)) := by
    intro x
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have h : ∀ i : Fin d, μ.real {ω | ¬ IsPreGoodCube (closeBond (x, i) ω) x ρ} ≤
        C * Real.exp (-(ρ : ℝ) / C) / (1 - p) := fun i =>
      (measureReal_update_false_le hp₁ (x, i) {ω | ¬ IsPreGoodCube ω x ρ}).trans
        (div_le_div_of_nonneg_right (hb₃ x) hp1.le)
    refine (sum_le_sum fun i _ => h i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Summing up.
  have hE₁ := measureReal_biUnion_boxFinsetAt_le z R _ hb₁
  have hE₂ := measureReal_biUnion_boxFinsetAt_le z R _ hb₂
  have hE₃ := measureReal_biUnion_boxFinsetAt_le z R _ hb₃
  have hE₄ := measureReal_biUnion_boxFinsetAt_le z R _ hb₄
  have hU := (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)) le_rfl))
  refine hU.trans ?_
  rw [hN0, zero_add]
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have e₁ := mul_exp_neg_div_le hA₁ hA₁A hA₁.le hA₁A (x := (Pt : ℝ) + 1) (by positivity)
  have e₂ := mul_exp_neg_div_le hA₂ hA₂A hA₂.le hA₂A (x := T₀ ^ b) (by positivity)
  have e₃ : C * Real.exp (-(ρ : ℝ) / C) + d * (C * Real.exp (-(ρ : ℝ) / C) / (1 - p)) ≤
      A * Real.exp (-(ρ : ℝ) / A) := by
    have h₁ : C * Real.exp (-(ρ : ℝ) / C) + d * (C * Real.exp (-(ρ : ℝ) / C) / (1 - p)) =
        C' * Real.exp (-(ρ : ℝ) / C) := by
      rw [hC']
      field_simp
    rw [h₁]
    exact mul_exp_neg_div_le hC (hCC'.trans hC'A) (hC.le.trans hCC') hC'A hρ0
  have hpow : (0 : ℝ) ≤ (2 * (R : ℝ) + 1) ^ d := by positivity
  calc μ.real E₁ + μ.real E₂ + μ.real E₃ + μ.real E₄
      ≤ (2 * (R : ℝ) + 1) ^ d * (A₁ * Real.exp (-((Pt : ℝ) + 1) / A₁) +
          A₂ * Real.exp (-(T₀ ^ b) / A₂) + (C * Real.exp (-(ρ : ℝ) / C) +
            d * (C * Real.exp (-(ρ : ℝ) / C) / (1 - p)))) := by
        rw [mul_add, mul_add, mul_add, ← add_assoc]
        exact add_le_add (add_le_add (add_le_add hE₁ hE₂) hE₃) hE₄
    _ ≤ (2 * (R : ℝ) + 1) ^ d * (A * Real.exp (-((Pt : ℝ) + 1) / A) +
          A * Real.exp (-(T₀ ^ b) / A) + A * Real.exp (-(ρ : ℝ) / A)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add e₁ e₂) e₃) hpow
    _ = (2 * (R : ℝ) + 1) ^ d * (A * (Real.exp (-((Pt : ℝ) + 1) / A) +
          Real.exp (-(T₀ ^ b) / A) + Real.exp (-(ρ : ℝ) / A))) := by ring

end SandpileBall
