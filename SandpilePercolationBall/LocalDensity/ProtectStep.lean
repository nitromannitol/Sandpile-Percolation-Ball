import SandpilePercolationBall.LocalDensity.ProtectStepProb
import SandpilePercolationBall.LocalDensity.ProtectStepList
import SandpilePercolationBall.LocalDensity.ProtectStepNumeric
import SandpilePercolationBall.LocalDensity.ProtectBaseProb
import SandpilePercolationBall.LocalDensity.MassMomentProof

/-!
# The induction step of (protect)

Section 6, estimate (protect), the induction step. Let `d ≥ 2`, `p < 1`, `κ > 0` and assume the
good-cube and Green function estimates and the density tail. For the pattern of size `2^j s₀`,
`j ≥ 1`, with left endpoint `0`, write
`s = 2^j s₀ = 2 t`, `θ_{j-1} = exp(-P₀ - t^{1.3})` and `θ_j = exp(-P₀ - s^{1.3})`. The pattern is
exceptional if a child of an admissible list has `|β| ≥ θ_{j-1}` while the parent has
`|β| < θ_j`. At the scale `D = ⌈exp(0.8 s^{0.9})⌉` about the left endpoint of the large child,
the large child lies in `Q_{D/4}`, the other child outside `Q_{2D}`, and the conditional bound
of the cut identity, the doubling search and `(sinc)` with `b = s^{1.3} / 10` apply. Summing over
the positions of the witness, the pairs of children (with entries at most `2^{j-1} s₀ J₀` on the
supports of the halves) and the two cases, and adding the failures of the regularity events about
the two centres, the pattern is exceptional with probability at most `exp(-s^{1.3} / 40)` for `s₀`
large, uniformly in `j ≥ 1`.

This discharges the induction step of the failure bounds of (protect), and with the base case and
the mass moment estimate the failure bounds themselves.

## Main statements

* `protect_step_le`: the induction step of (protect).
* `protectFailureInput_of_all`: the failure bounds of (protect).
-/

open Filter Real MeasureTheory

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- The count of the pairs of children: if `u₁, u₂ ≤ t c` with `c ≥ 1`, then
`(2 t J + 1)^{u₁ + u₂} ≤ (A t + 1)^{A t}` for `A = 2 c (J + 1)`. -/
theorem protectStep_card_le (c J t u₁ u₂ : ℕ) (hc : 1 ≤ c) (h₁ : u₁ ≤ t * c)
    (h₂ : u₂ ≤ t * c) :
    (2 * (t * J) + 1) ^ (u₁ + u₂) ≤ (2 * c * (J + 1) * t + 1) ^ (2 * c * (J + 1) * t) := by
  have hb : 2 * (t * J) + 1 ≤ 2 * c * (J + 1) * t + 1 := by
    have : t * J ≤ c * (J + 1) * t :=
      calc t * J ≤ t * (J + 1) := Nat.mul_le_mul_left _ (Nat.le_succ J)
        _ ≤ t * (c * (J + 1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hc)
        _ = c * (J + 1) * t := by ring
    have h2 : 2 * (c * (J + 1) * t) = 2 * c * (J + 1) * t := by ring
    omega
  have he : u₁ + u₂ ≤ 2 * c * (J + 1) * t := by
    have : t * c ≤ c * (J + 1) * t :=
      calc t * c ≤ t * (c * (J + 1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
        _ = c * (J + 1) * t := by ring
    have h2 : 2 * (c * (J + 1) * t) = 2 * c * (J + 1) * t := by ring
    omega
  exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) he)

/-- The mass of the pairs of children: if `u₁, u₂ ≤ t c` with `t, J ≥ 0`, then
`(u₁ + u₂) t J ≤ (2 c J + 1) t²`. -/
theorem protectStep_mass_le {u₁ u₂ t c J : ℝ} (ht : 0 ≤ t) (hJ : 0 ≤ J) (h₁ : u₁ ≤ t * c)
    (h₂ : u₂ ≤ t * c) : (u₁ + u₂) * (t * J) ≤ (2 * c * J + 1) * t ^ 2 := by
  have h₃ : (u₁ + u₂) * (t * J) ≤ 2 * (t * c) * (t * J) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ht hJ)
  have h₄ : 2 * (t * c) * (t * J) + t ^ 2 = (2 * c * J + 1) * t ^ 2 := by ring
  nlinarith [sq_nonneg t]

/-- **The induction step of (protect).** Let `d ≥ 2`, `p < 1`, `κ > 0`, and assume the
good-cube and Green function estimates and the density tail. For every coordinate `i` and every
protect setup with axis `e₁`, there is `c > 0` such that, for all large `s₀` and all `j ≥ 1`,
the pattern of size `2^j s₀` with left endpoint `0` is exceptional for the moments
`β(f) = ∑_x f(x) Φ_i(x)` against the chosen coordinate lifts with probability at most
`exp(-c (2^j s₀)^{1.3})`; one may take `c = 1 / 40`. -/
theorem protect_step_le (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1) {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) (i : Fin d) (P : ProtectSetup d)
    (he : P.e = axisPoint 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s₀ : ℕ in atTop, ∀ j, 1 ≤ j →
      percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j 0} ≤
        ENNReal.ofReal (Real.exp (-(c * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ)))) := by
  have hd0 : 0 < d := zero_lt_two.trans_le hd
  have he' : P.e = Pi.single ⟨0, hd0⟩ 1 := he.trans (axisPoint_one_eq_single hd0)
  have hθ := percolationProbability_pos (by omega : 1 ≤ d) hgood
  have hp₀ : 0 < (p : ℝ) := pos_of_percolationProbability_pos hθ
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  have hae := ae_coordinateLiftsUnique hd hκ hgood hdens hgreen
  obtain ⟨sd, B, Cg, M, K₀, hRegK⟩ :=
    exists_regularityInput_cancelReg_of_supply hd hp₁ hθ hκ hgood hdens hgreen ⟨0, hd0⟩
  have hK : 1 ≤ max K₀ 1 := le_max_right _ _
  have hReg := hRegK (max K₀ 1) (le_max_left _ _)
  set Reg := cancelReg p (homogenizedConductivity d p κ) Cg M (max K₀ 1) sd ⟨0, hd0⟩ B
    with hReg_def
  set μ := percolation d p with hμ
  refine ⟨1 / 40, by norm_num, ?_⟩
  rcases Nat.eq_zero_or_pos P.b₀ with hb₀ | hb₀
  · -- for the spacing `b₀ = 0` no pattern is exceptional
    filter_upwards [eventually_ge_atTop 1] with s₀ hs₀ j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hE : {ω | IsExceptionalPattern P (liftMoment i) s₀ ω (j' + 1) 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h =>
        not_isExceptionalPattern_succ_of_b₀_eq_zero hb₀ hs₀ _ ω j' 0 h
    rw [hE, measure_empty]
    exact bot_le
  set Cm : ℝ := 2 * (2 * P.m + 3) ^ d * P.J₀ + 1 with hCm_def
  have hCm : 0 < Cm := by positivity
  set A : ℕ := 2 * (2 * P.m + 3) ^ d * (P.J₀ + 1) with hA_def
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1
    ((eventually_measureReal_protectStep_le hd hp₀ hp₁ ha hθ hK sd B hReg hae i).and
      hReg.measureReal_compl_le)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((eventually_le_protectStepScale D₁).and
    ((eventually_protectStep_gap P.b₀ P.m).and ((eventually_protectStep_threshold d).and
      (eventually_protectStep_moves d B A hCm))))
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with s₀ hs₀ j hj
  have hs₀1 : 1 ≤ s₀ := le_trans (le_max_right _ _) hs₀
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  set t := 2 ^ j' * s₀ with ht_def
  have hst : s₀ ≤ t := Nat.le_mul_of_pos_left _ (by positivity)
  set D := protectStepScale (2 * t) with hD_def
  obtain ⟨hDge, ⟨hgap₁, hgap₂⟩, ⟨hthr, hb19⟩, K', hmv₁, hmv₂, hmv₃⟩ :=
    hT₀ t (le_trans (le_max_left _ _) (hs₀.trans hst))
  obtain ⟨hprob, hcompl⟩ := hD₁ D hDge
  have hgap₂' : 2 * D + P.m + 1 + 2 * patternGap (2 ^ j' * s₀) <
      patternGap (2 ^ (j' + 1) * s₀) := by
    rw [two_pow_succ_mul]
    exact hgap₂
  have h2t : 2 ^ (j' + 1) * s₀ = 2 * t := two_pow_succ_mul j' s₀
  -- the thresholds and the parameters of the conditional bound
  set L := protectBound d s₀ j' with hL_def
  set θ' := protectBound d s₀ (j' + 1) with hθ'_def
  set b : ℝ := ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10 with hb_def
  set ε := π ^ 2 / 2 * ((D : ℝ) ^ (100 * d) * Real.exp (-b) +
    Real.exp (-(D : ℝ) ^ (0.1 : ℝ))) with hε_def
  set N := 2 ^ j' * s₀ * P.J₀ with hN_def
  set UL := patternSupport P s₀ j' 0 with hUL_def
  set UR := patternSupport P s₀ j' (patternShift s₀ P.b₀ j' • P.e) with hUR_def
  have hθL : θ' * (4 * (D : ℝ) ^ (2 * d + 1) * Real.exp b) ≤ L := by
    rw [hθ'_def, hL_def, protectBound, protectBound, h2t]
    exact exp_neg_sub_mul_le hthr
  have hLge : Real.exp (-protectP₀ d t - (t : ℝ) ^ (1.3 : ℝ)) ≤ L := by
    rw [hL_def, protectBound]
    exact Real.exp_le_exp.2 (by linarith [protectP₀_mono d hst])
  have hMK : Cm * (t : ℝ) ^ 2 * (D : ℝ) ^ (2 * d + 1) ≤ 2 ^ K' * L :=
    hmv₁.trans (mul_le_mul_of_nonneg_left hLge (by positivity))
  have hcardL : (#UL : ℝ) ≤ t * (2 * P.m + 3) ^ d := by
    exact_mod_cast card_patternSupport_le P s₀ j' 0
  have hcardR : (#UR : ℝ) ≤ t * (2 * P.m + 3) ^ d := by
    exact_mod_cast card_patternSupport_le P s₀ j' _
  have hmass : ∀ {U₁ U₂ : Finset (Site d)}, (#U₁ : ℝ) ≤ t * (2 * P.m + 3) ^ d →
      (#U₂ : ℝ) ≤ t * (2 * P.m + 3) ^ d → (#U₁ + #U₂ : ℝ) * (N : ℝ) ≤ Cm * (t : ℝ) ^ 2 := by
    intro U₁ U₂ h₁ h₂
    have hN : (N : ℝ) = t * P.J₀ := Nat.cast_mul _ _
    rw [hN, hCm_def]
    exact protectStep_mass_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) h₁ h₂
  -- the bound for each pair of children
  have hX : ∀ q ∈ boundedCharges UL N ×ˢ boundedCharges UR N,
      μ.real ({ω | IsNeutralPoleOn ω q.1 ∧ IsNeutralPoleOn ω (q.1 + q.2) ∧
          protectBound d s₀ j' ≤ |liftMoment i ω q.1| ∧
          |liftMoment i ω (q.1 + q.2)| < protectBound d s₀ (j' + 1)} ∩ Reg D 0) ≤
        (((4 * D + 1) ^ d : ℕ) : ℝ) * ε ∧
      μ.real ({ω | IsNeutralPoleOn ω q.2 ∧ IsNeutralPoleOn ω (q.2 + q.1) ∧
          protectBound d s₀ j' ≤ |liftMoment i ω q.2| ∧
          |liftMoment i ω (q.2 + q.1)| < protectBound d s₀ (j' + 1)} ∩
          Reg D (patternShift s₀ P.b₀ j' • P.e)) ≤ (((4 * D + 1) ^ d : ℕ) : ℝ) * ε := by
    intro q hq
    obtain ⟨hq₁, hq₂⟩ := mem_product.1 hq
    have h₁ := (mem_boundedCharges.1 hq₁).1
    have h₂ := (mem_boundedCharges.1 hq₂).1
    refine ⟨hprob 0 (UL ∪ UR) q.1 q.2 L θ' b (Cm * (t : ℝ) ^ 2) K'
      (fun x hx => h₁ x fun h => hx (mem_union_left _ h))
      (fun x hx => h₂ x fun h => hx (mem_union_right _ h))
      (fun x hx => h₁ x fun h => hx (patternSupport_subset_latticeCube hd0 he' hs₀1 j' 0
        hgap₁ h))
      (fun x hx => h₂ x fun h => notMem_latticeCube_of_mem_patternSupport_right hd0 he' hs₀1
        hb₀ j' hgap₂' h hx)
      (protectBound_pos d s₀ j') hθL hb19
      ((sum_abs_add_le_of_mem_boundedCharges hq₁ hq₂).trans (hmass hcardL hcardR)) hMK hmv₂,
      hprob _ (UR ∪ UL) q.2 q.1 L θ' b (Cm * (t : ℝ) ^ 2) K'
      (fun x hx => h₂ x fun h => hx (mem_union_left _ h))
      (fun x hx => h₁ x fun h => hx (mem_union_right _ h))
      (fun x hx => h₂ x fun h => hx (patternSupport_subset_latticeCube hd0 he' hs₀1 j' _
        hgap₁ h))
      (fun x hx => h₁ x fun h => notMem_latticeCube_of_mem_patternSupport_left hd0 he' hs₀1
        hb₀ j' hgap₂' h hx)
      (protectBound_pos d s₀ j') hθL hb19
      ((sum_abs_add_le_of_mem_boundedCharges hq₂ hq₁).trans (hmass hcardR hcardL)) hMK hmv₂⟩
  -- the number of the pairs of children
  have hcount : (#(boundedCharges UL N ×ˢ boundedCharges UR N) : ℝ) ≤
      (((A * t + 1) ^ (A * t) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((card_boundedCharges_product_le UL UR N).trans
      (protectStep_card_le _ P.J₀ t _ _ (Nat.one_le_pow _ _ (by omega))
        (card_patternSupport_le P s₀ j' 0) (card_patternSupport_le P s₀ j' _)))
  -- the union bound
  have hmain := measureReal_isExceptionalPattern_succ_le μ hs₀1 hb₀ i j' (Reg D) hX
  have hcompl₀ := hcompl 0
  have hcompl₁ := hcompl (patternShift s₀ P.b₀ j' • P.e)
  have hY : (0 : ℝ) ≤ (((4 * D + 1) ^ d : ℕ) : ℝ) * ε := by positivity
  have hK'1 : (1 : ℝ) ≤ K' + 1 := by linarith [(Nat.cast_nonneg K' : (0 : ℝ) ≤ K')]
  have hfin : μ.real {ω | IsExceptionalPattern P (liftMoment i) s₀ ω (j' + 1) 0} ≤
      Real.exp (-(1 / 40 * ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ))) := by
    refine hmain.trans (le_trans ?_ hmv₃)
    have h₁ := mul_le_mul_of_nonneg_right hcount (by positivity :
      (0 : ℝ) ≤ 2 * ((((4 * D + 1) ^ d : ℕ) : ℝ) * ε))
    have h₂ : (((A * t + 1) ^ (A * t) : ℕ) : ℝ) * (2 * ((((4 * D + 1) ^ d : ℕ) : ℝ) * ε)) ≤
        2 * (((A * t + 1) ^ (A * t) : ℕ) : ℝ) * (((4 * D + 1) ^ d : ℕ) : ℝ) * (K' + 1) * ε := by
      have h₃ : 0 ≤ (((A * t + 1) ^ (A * t) : ℕ) : ℝ) * (2 * ((((4 * D + 1) ^ d : ℕ) : ℝ) * ε)) :=
        by positivity
      calc (((A * t + 1) ^ (A * t) : ℕ) : ℝ) * (2 * ((((4 * D + 1) ^ d : ℕ) : ℝ) * ε))
          ≤ (((A * t + 1) ^ (A * t) : ℕ) : ℝ) * (2 * ((((4 * D + 1) ^ d : ℕ) : ℝ) * ε)) *
              (K' + 1) := le_mul_of_one_le_right h₃ hK'1
        _ = _ := by ring
    linarith
  rw [h2t, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hfin

/-- **The failure bounds of (protect).** Let `d ≥ 2`, `p < 1`, `κ > 0`, assume the good-cube
and Green function estimates, the density tail and Proposition `row` with the integers
`A, K` and the events `E`. Then the failure bounds of (protect) hold for the moments against the
chosen coordinate lifts in the coordinate `i = 1`. -/
theorem protectFailureInput_of_all (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1) {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) {A K : ℕ} {E : ℕ → Set (Config d)}
    (hrow : RowProperty d p A K E) {i : Fin d} (hi : (i : ℕ) = 1) :
    ProtectFailureInput d p A K E i :=
  protectFailureInput_of_step (massMomentInput hd hp₁ hκ hgood hdens hgreen) hrow
    ((ae_coordinateLiftsUnique hd hκ hgood hdens hgreen).mono fun _ h => h.2) hi
    fun P he _ _ _ => protect_step_le hd hp₁ hκ hgood hdens hgreen i P he

end SandpileBall
