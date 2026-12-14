import SandpilePercolationBall.LocalDensity.ProtectBaseList
import SandpilePercolationBall.LocalDensity.ProtectBaseNumeric
import SandpilePercolationBall.LocalDensity.PropTestInputs

/-!
# The probability of an exceptional pattern of the initial size

Take a setup on the first axis with spacing `b₀ = K m`, with `A, K` and the events `E_m` of
Proposition 3.5. A pattern of the initial size `s₀` is exceptional if some admissible list with a
nonzero charge has a sum `f` whose pairing with `Φ_2` is at most `exp(-P₀ - s₀^{1.3})` in absolute
value. Almost surely such an `f` is supported in `V` and has no compact potential. With
`D = ⌈exp (s₀^{0.78})⌉`, the event then lies, up to a null set, in the union of the events of
`MassMomentInput`, which bounds the pairing of one such charge from below, over at most
`exp (C' s₀)` possible sums. Each has probability at most `exp(-c (log D)^{1.8})`.

## Main statements

* `SandpileBall.protect_base_le`: the bound `exp(C s₀ - c s₀^{1.404})`.
* `SandpileBall.protectFailureInput_of_base`, `SandpileBall.protectFailureInput_of_step`:
  `ProtectFailureInput` from the bounds at the initial size and at the larger sizes.
-/

open MeasureTheory Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-- The point `e₁` on the first axis is the first coordinate vector. -/
theorem axisPoint_one_eq_single (hd : 0 < d) : (axisPoint 1 : Site d) = Pi.single ⟨0, hd⟩ 1 := by
  funext k
  by_cases hk : (k : ℕ) = 0
  · have hk' : k = ⟨0, hd⟩ := Fin.ext hk
    subst hk'
    simp [axisPoint]
  · have hk' : k ≠ ⟨0, hd⟩ := fun h => hk (by rw [h])
    simp [axisPoint, hk, hk']

/-- **The bound at the initial size.** Assume `MassMomentInput`, `RowProperty` with the integers
`A, K` and the events `E`, and that almost surely harmonic coordinates exist. Then for a setup on
the first axis with spacing `b₀ = K m` there are constants `C` and `c > 0` such that, for large
`s₀`, the pattern of size `s₀` at `0` is exceptional for the pairing with `Φ_2` with probability at
most `exp(C s₀ - c s₀^{1.404})`. -/
theorem protect_base_le {p : unitInterval} {A K : ℕ} {E : ℕ → Set (Config d)}
    (hmm : MassMomentInput d p) (hrow : RowProperty d p A K E)
    (hex : ∀ᵐ ω ∂percolation d p, ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    {i : Fin d} (hi : (i : ℕ) = 1) :
    ∀ P : ProtectSetup d, P.e = axisPoint 1 → P.A = A → P.b₀ = K * P.m → P.E = E P.m →
      ∃ C c : ℝ, 0 < c ∧ ∀ᶠ s₀ : ℕ in atTop,
        percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω 0 0} ≤
          ENNReal.ofReal (Real.exp (C * s₀ - c * (s₀ : ℝ) ^ (1.404 : ℝ))) := by
  classical
  intro P he hA hb₀ hE
  have hd : 0 < d := by have := i.2; omega
  have he' : P.e = Pi.single ⟨0, hd⟩ 1 := he.trans (axisPoint_one_eq_single hd)
  have hK : 5 ≤ K := by have := hrow.lt; omega
  obtain ⟨Cm, cm, -, hcm, D₀, hD⟩ := hmm
  set n₀ : ℕ := (2 * P.m + 3) ^ d
  set N : ℕ := D₀ + P.b₀ + P.m + 1 + n₀ * P.J₀ with hN
  refine ⟨(n₀ : ℝ) * Real.log (2 * P.J₀ + 1 : ℕ), cm, hcm, ?_⟩
  filter_upwards [eventually_mul_le_protectBaseScale N, eventually_mul_pow_le_protectP₀ d Cm,
    eventually_ge_atTop 1] with s₀ hND hP₀ hs₀
  set D := protectBaseScale s₀
  set F := protectBaseCharges P s₀ 0
  -- the events of `MassMomentInput`
  set M : (Site d → ℤ) → Set (Config d) := fun f => {ω | Function.support f ⊆ infiniteCluster ω ∧
    ¬ IsCompactCharge ω f ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ ∧
      |∑ x ∈ siteCubeAt 0 (D / 4), (f x : ℝ) * Φ x i| ≤ Real.exp (-(Cm * (D : ℝ) ^ d))}
  -- the scale is large
  have hN4 : N * (s₀ + 1) ≤ D / 4 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
  have hNs : N ≤ N * (s₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hD₀ : D₀ ≤ D := by omega
  have hrad : P.b₀ * s₀ + P.m + 1 ≤ D / 4 := by
    have h1 : P.b₀ * s₀ + P.m + 1 ≤ (P.b₀ + P.m + 1) * (s₀ + 1) := by nlinarith
    have h2 : (P.b₀ + P.m + 1) * (s₀ + 1) ≤ N * (s₀ + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hl1 : s₀ * n₀ * P.J₀ ≤ D ^ (2 * d) := by
    have h1 : s₀ * n₀ * P.J₀ ≤ N * (s₀ + 1) := by
      rw [hN]
      nlinarith
    have h2 : D ≤ D ^ (2 * d) := Nat.le_self_pow (by omega) D
    omega
  -- vanishing off the cube `Q_{D/4}(0)`
  have hcube : ∀ f ∈ F, ∀ x, x ∉ siteCubeAt 0 (D / 4) → f x = 0 := by
    intro f hf x hx
    refine (mem_protectBaseCharges.1 hf).1 x fun hxU => hx ?_
    refine mem_siteCubeAt_iff_mem_latticeCube.2 ?_
    exact latticeCube_mono hrad (protectBaseSupport_subset_latticeCube hd he' hxU)
  -- each of these events is small
  have hMf : ∀ f ∈ F, percolation d p (M f) ≤
      ENNReal.ofReal (Real.exp (-(cm * (s₀ : ℝ) ^ (1.404 : ℝ)))) := by
    intro f hf
    obtain ⟨hvan, hle, hsum⟩ := mem_protectBaseCharges.1 hf
    have hsupp : ∀ x, x ∉ latticeCube 0 (D / 4) → f x = 0 := fun x hx =>
      hcube f hf x fun h => hx (mem_siteCubeAt_iff_mem_latticeCube.1 h)
    have hsum' : ∑ x ∈ siteCubeAt 0 (D / 4), f x = 0 := by
      rw [sum_eq_sum_of_eq_zero_of_notMem (hcube f hf) hvan, hsum]
    have hl1' : ∑ x ∈ siteCubeAt 0 (D / 4), |f x| ≤ (D : ℤ) ^ (2 * d) := by
      have habs : ∀ x, x ∉ protectBaseSupport P s₀ 0 → |f x| = 0 := fun x hx => by
        rw [hvan x hx, abs_zero]
      have habs' : ∀ x, x ∉ siteCubeAt 0 (D / 4) → |f x| = 0 := fun x hx => by
        rw [hcube f hf x hx, abs_zero]
      rw [sum_eq_sum_of_eq_zero_of_notMem habs' habs]
      calc ∑ x ∈ protectBaseSupport P s₀ 0, |f x|
          ≤ ∑ _x ∈ protectBaseSupport P s₀ 0, (P.J₀ : ℤ) := sum_le_sum fun x _ => hle x
        _ = (#(protectBaseSupport P s₀ 0) * P.J₀ : ℕ) := by
            rw [sum_const, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ (s₀ * n₀ * P.J₀ : ℕ) := by
            exact_mod_cast Nat.mul_le_mul_right _ card_protectBaseSupport_le
        _ ≤ (D : ℤ) ^ (2 * d) := by exact_mod_cast hl1
    have hreal := hD D hD₀ f hsupp hsum' hl1' i hi
    rw [← ENNReal.ofReal_toReal (measure_ne_top (percolation d p) (M f))]
    refine ENNReal.ofReal_le_ofReal (hreal.trans (Real.exp_le_exp.2 ?_))
    have := mul_le_mul_of_nonneg_left (rpow_le_log_protectBaseScale_rpow s₀) hcm.le
    linarith
  -- the exceptional event lies in the union of these events
  have hsub : {ω | IsExceptionalPattern P (liftMoment i) s₀ ω 0 0} ≤ᵐ[percolation d p]
      (⋃ f ∈ F, M f : Set (Config d)) := by
    filter_upwards [hrow.split, hex] with ω hsplit hexω hω
    obtain ⟨c, hc, hne, hβ⟩ := hω
    have hfF := hc.listPole_mem_protectBaseCharges hd he' hK hb₀ hs₀
    simp only [Set.mem_iUnion]
    refine ⟨_, hfF, ?_, ?_, chosenLift ω, isCoordinateLift_chosenLift hexω, ?_⟩
    · obtain ⟨S, hSV, hS, -⟩ := hc.isNeutralPoleOn
      intro x hx
      by_contra hxS
      exact hx (hS x fun h => hxS (hSV h))
    · refine hc.not_isCompactCharge_listPole hd hK he' hb₀ hs₀
        (fun Z hZ hZE f hf z hz => ?_) hne
      rw [hA]
      exact hsplit P.m Z hZ (fun z hz => hE ▸ hZE z hz) f hf z hz
    · rw [← liftMoment_eq_sum (hcube _ hfF) i]
      refine hβ.le.trans (Real.exp_le_exp.2 ?_)
      have h13 : (0 : ℝ) ≤ ((2 ^ 0 * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ) := by positivity
      linarith
  -- the union bound
  have hcard : (#F : ℝ) ≤ Real.exp ((n₀ : ℝ) * Real.log (2 * P.J₀ + 1 : ℕ) * s₀) := by
    have h := natCast_pow_eq_exp_mul_log (a := 2 * P.J₀ + 1) (by omega) (s₀ * n₀)
    calc (#F : ℝ) ≤ ((2 * P.J₀ + 1) ^ (s₀ * n₀) : ℕ) := by
          exact_mod_cast card_protectBaseCharges_le
      _ = Real.exp ((n₀ : ℝ) * Real.log (2 * P.J₀ + 1 : ℕ) * s₀) := by
          rw [h]
          push_cast
          ring_nf
  calc percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω 0 0}
      ≤ percolation d p (⋃ f ∈ F, M f) := measure_mono_ae hsub
    _ ≤ ∑ f ∈ F, percolation d p (M f) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _f ∈ F, ENNReal.ofReal (Real.exp (-(cm * (s₀ : ℝ) ^ (1.404 : ℝ)))) :=
        sum_le_sum hMf
    _ = ENNReal.ofReal ((#F : ℝ) * Real.exp (-(cm * (s₀ : ℝ) ^ (1.404 : ℝ)))) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp ((n₀ : ℝ) * Real.log (2 * P.J₀ + 1 : ℕ) * s₀ -
          cm * (s₀ : ℝ) ^ (1.404 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sub_eq_add_neg, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-- **The bounds at the two ranges of sizes.** A bound `exp(C s₀ - c₀ s₀^{1.404})` for the pattern
of size `s₀` and a bound `exp(-c₁ (2^j s₀)^{1.3})` for the sizes `2^j s₀`, `j ≥ 1`, give
`ProtectFailureInput` with `c = min c₀ c₁`. -/
theorem protectFailureInput_of_base {p : unitInterval} {A K : ℕ} {E : ℕ → Set (Config d)}
    {i : Fin d}
    (h0 : ∀ P : ProtectSetup d, P.e = axisPoint 1 → P.A = A → P.b₀ = K * P.m → P.E = E P.m →
      ∃ C c : ℝ, 0 < c ∧ ∀ᶠ s₀ : ℕ in atTop,
        percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω 0 0} ≤
          ENNReal.ofReal (Real.exp (C * s₀ - c * (s₀ : ℝ) ^ (1.404 : ℝ))))
    (hj : ∀ P : ProtectSetup d, P.e = axisPoint 1 → P.A = A → P.b₀ = K * P.m → P.E = E P.m →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ s₀ : ℕ in atTop, ∀ j, 1 ≤ j →
        percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j 0} ≤
          ENNReal.ofReal (Real.exp (-(c * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ))))) :
    ProtectFailureInput d p A K E i := by
  intro P he hA hb₀ hE
  obtain ⟨C, c₀, hc₀, h0'⟩ := h0 P he hA hb₀ hE
  obtain ⟨c₁, hc₁, hj'⟩ := hj P he hA hb₀ hE
  refine ⟨C, min c₀ c₁, lt_min hc₀ hc₁, ?_, ?_⟩
  · filter_upwards [h0'] with s₀ hs
    refine hs.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have := mul_le_mul_of_nonneg_right (min_le_left c₀ c₁)
      (Real.rpow_nonneg (Nat.cast_nonneg s₀) (1.404 : ℝ))
    linarith
  · filter_upwards [hj'] with s₀ hs j hj1
    refine (hs j hj1).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have := mul_le_mul_of_nonneg_right (min_le_right c₀ c₁)
      (Real.rpow_nonneg (Nat.cast_nonneg (2 ^ j * s₀)) (1.3 : ℝ))
    linarith

/-- **The reduction to the larger sizes.** Assume `MassMomentInput`, `RowProperty` and the almost
sure existence of harmonic coordinates. Then the bounds `exp(-c (2^j s₀)^{1.3})` at the sizes
`2^j s₀`, `j ≥ 1`, give `ProtectFailureInput` for the second coordinate. -/
theorem protectFailureInput_of_step {p : unitInterval} {A K : ℕ} {E : ℕ → Set (Config d)}
    (hmm : MassMomentInput d p) (hrow : RowProperty d p A K E)
    (hex : ∀ᵐ ω ∂percolation d p, ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    {i : Fin d} (hi : (i : ℕ) = 1)
    (hj : ∀ P : ProtectSetup d, P.e = axisPoint 1 → P.A = A → P.b₀ = K * P.m → P.E = E P.m →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ s₀ : ℕ in atTop, ∀ j, 1 ≤ j →
        percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j 0} ≤
          ENNReal.ofReal (Real.exp (-(c * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ))))) :
    ProtectFailureInput d p A K E i :=
  protectFailureInput_of_base (protect_base_le hmm hrow hex hi) hj

end SandpileBall
