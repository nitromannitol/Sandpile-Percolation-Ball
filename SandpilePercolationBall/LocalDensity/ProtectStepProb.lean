import SandpilePercolationBall.LocalDensity.ProtectStepCore
import SandpilePercolationBall.LocalDensity.MassMomentProofMeas

/-!
# The probability bound of the induction step of (protect) for fixed charges

Section 6, the induction step of (protect). Fix `D` large, a centre `o'` and two integer charges:
`f_in`, vanishing off `Q_{D/4}(o')`, and `f_out`, vanishing on `Q_{2D}(o')`, both carried by a
finite set `U`. The event that `f_in` and `f = f_in + f_out` are neutral on the infinite cluster,
that `|β(f_in)| ≥ L` and that `|β(f)| < θ'` (with `β` the moment against the chosen coordinate
lift in the direction `i`), intersected with the regularity event at scale `D` about `o'`, has
probability at most `(4 D + 1)^d (π² / 2) (D^{100 d} e^{-b} + e^{-D^{0.1}})`, as soon as
`θ' · 4 D^{2d+1} e^b ≤ L`, `b ≤ (log D)^{1.9}`, `∑_U |f| ≤ M`, `M D^{2d+1} ≤ 2^K L` and
`(⌈D^{0.84}⌉ + B + 1)(K + 1) ≤ D / 8`.

The proof is the union, over the positions `w ∈ Q_{2D}(o')`, of the events that the conditional
probability of `|β(f)| < θ'` given the reveal about `w` is small, intersected with
`|β(f)| < θ'`. The latter is replaced by a measurable event which agrees with it almost surely.

## Main statements

* `eventually_measureReal_protectStep_le`: the probability bound.
-/

open Filter Real MeasureTheory

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- **The probability bound of the induction step of (protect) for fixed charges.** Let `d ≥ 2`,
`0 < p < 1`, `a > 0`, `θ(p) > 0`, `K ≥ 1`, let the regularity events `cancelReg` (first coordinate
direction, exponent `K`, bypass length `B`) satisfy the regularity input, and let coordinate lifts
exist and be unique up to constants almost surely. For all large `D`, for every centre `o'`,
every finite set `U`, integer charges `f_in, f_out` vanishing off `U` with `f_in = 0` off
`Q_{D/4}(o')` and `f_out = 0` on `Q_{2D}(o')`, and reals `L > 0`, `θ'`, `b`, `M` and an integer
`K' ≥ 0` with `θ' · 4 D^{2d+1} e^b ≤ L`, `b ≤ (log D)^{1.9}`, `∑_{x ∈ U} |f_in x + f_out x| ≤ M`,
`M D^{2d+1} ≤ 2^{K'} L` and `(⌈D^{0.84}⌉ + B + 1)(K' + 1) ≤ D / 8`: the probability that the
configuration is regular at scale `D` about `o'`, that `f_in` and `f_in + f_out` are neutral on
the infinite cluster, that `|β(f_in)| ≥ L` and that `|β(f_in + f_out)| < θ'` is at most
`(4 D + 1)^d (π² / 2) (D^{100 d} e^{-b} + e^{-D^{0.1}})`. -/
theorem eventually_measureReal_protectStep_le (hd : 2 ≤ d) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {a Cg : ℝ} (ha : 0 < a)
    (hθ : 0 < percolationProbability d p) {M : Site d → Config d → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (sd : SupplyData d) (B : ℕ)
    (hReg : RegularityInput d p (cancelReg p a Cg M K sd ⟨0, zero_lt_two.trans_le hd⟩ B))
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (i : Fin d) :
    ∀ᶠ D : ℕ in atTop, ∀ (o' : Site d) (U : Finset (Site d)) (f_in f_out : Site d → ℤ)
      (L θ' b Mx : ℝ) (K' : ℕ), (∀ x, x ∉ U → f_in x = 0) → (∀ x, x ∉ U → f_out x = 0) →
      (∀ x, x ∉ latticeCube o' (D / 4) → f_in x = 0) →
      (∀ x ∈ latticeCube o' (2 * D), f_out x = 0) → 0 < L →
      θ' * (4 * (D : ℝ) ^ (2 * d + 1) * Real.exp b) ≤ L → b ≤ Real.log D ^ (1.9 : ℝ) →
      ∑ x ∈ U, |((f_in x + f_out x : ℤ) : ℝ)| ≤ Mx →
      Mx * (D : ℝ) ^ (2 * d + 1) ≤ 2 ^ K' * L →
      (⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1) * (K' + 1) ≤ D / 8 →
      (percolation d p).real ({ω | IsNeutralPoleOn ω f_in ∧ IsNeutralPoleOn ω (f_in + f_out) ∧
          L ≤ |liftMoment i ω f_in| ∧ |liftMoment i ω (f_in + f_out)| < θ'} ∩
          cancelReg p a Cg M K sd ⟨0, zero_lt_two.trans_le hd⟩ B D o') ≤
        (((4 * D + 1) ^ d : ℕ) : ℝ) * (π ^ 2 / 2 * ((D : ℝ) ^ (100 * d) * Real.exp (-b) +
          Real.exp (-(D : ℝ) ^ (0.1 : ℝ)))) := by
  classical
  filter_upwards [eventually_exists_protect_revealAverage_le hd hp₀ hp₁ ha hθ hK sd B hReg i]
    with D hcore
  intro o' U f_in f_out L θ' b Mx K' hinU houtU hin hout hL hθL hb hMx hMK hroom
  set μ := percolation d p with hμ
  set f : Site d → ℤ := f_in + f_out with hf_def
  set ρ' := ⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ with hρ'
  set E : Set (Config d) := {ω | IsNeutralPoleOn ω f_in ∧ IsNeutralPoleOn ω f ∧
    L ≤ |liftMoment i ω f_in| ∧ |liftMoment i ω f| < θ'} ∩
    cancelReg p a Cg M K sd ⟨0, zero_lt_two.trans_le hd⟩ B D o' with hE_def
  set ε := π ^ 2 / 2 * ((D : ℝ) ^ (100 * d) * Real.exp (-b) +
    Real.exp (-(D : ℝ) ^ (0.1 : ℝ))) with hε_def
  have hε : 0 ≤ ε := by positivity
  have hff : ∀ x ∈ latticeCube o' (2 * D), f x = f_in x := fun x hx => by
    simp only [hf_def, Pi.add_apply, hout x hx, add_zero]
  have hfU : ∀ x, x ∉ U → f x = 0 := fun x hx => by
    simp only [hf_def, Pi.add_apply, hinU x hx, houtU x hx, add_zero]
  by_cases hzero : ∀ x, f x = 0
  · -- the charge `f_in` vanishes, so that its moment vanishes
    have hin0 : ∀ x, f_in x = 0 := fun x => by
      by_cases hx : x ∈ latticeCube o' (2 * D)
      · rw [← hff x hx, hzero x]
      · exact hin x fun h => hx (latticeCube_mono (by omega) h)
    have hE : E = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      have h₁ := hω.1.2.2.1
      rw [liftMoment_eq_sum (T := ∅) (fun x _ => hin0 x) i, Finset.sum_empty, abs_zero] at h₁
      linarith
    rw [hE, measureReal_empty]
    positivity
  push Not at hzero
  obtain ⟨x₀, hx₀⟩ := hzero
  set S := U.filter fun x => f x ≠ 0 with hS_def
  have hfS : ∀ x, x ∉ S → f x = 0 := fun x hx => by
    by_contra h
    exact hx (Finset.mem_filter.2 ⟨by_contra fun hxU => h (hfU x hxU), h⟩)
  -- the measurable event `|β(f)| < θ'` on a full event
  obtain ⟨G, hGae, hGm⟩ := exists_measurableSet_liftMoment p hae i hx₀ hfU
  set T : Set (Config d) :=
    {ω | ω ∈ G ∧ IsNeutralPoleOn ω f ∧ liftMoment i ω f ∈ Set.Ioo (-θ') θ'} with hT_def
  have hTm : MeasurableSet T := hGm _ measurableSet_Ioo
  have hT : ∀ ω' ∈ T, |∑ y ∈ S, (f y : ℝ) * chosenLift ω' y i| ≤ θ' := fun ω' hω' => by
    rw [← liftMoment_eq_sum hfS i]
    exact (abs_lt.2 hω'.2.2).le
  set A : Site d → Set (Config d) := fun w =>
    {ω | revealAverage p (revealBits (siteCubeAt w ρ') D B ω) (T.indicator 1) ω ≤ ε} with hA_def
  -- the good event of full probability
  have hH : ∀ᵐ ω ∂μ, ω ∈ G ∧ (∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) ∧
      ∀ (S' : Finset (Bond d)) (x : S' → Bool),
        ∃ Φ : Site d → Space d, IsCoordinateLift (overwrite ω S' x) 0 Φ := by
    filter_upwards [hGae, hae, ae_forall_overwrite_mem hp₀ hp₁
      (G := {ω | ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ}) (hae.mono fun _ h => h.2)]
      with ω h₁ h₂ h₃
    exact ⟨h₁, h₂.2, h₃⟩
  -- the event is almost surely in the union
  have hsub : E ≤ᵐ[μ] ⋃ w ∈ siteCubeAt o' (2 * D), A w ∩ T := by
    filter_upwards [hH] with ω ⟨hωG, hlift₀, hlift⟩ hωE
    obtain ⟨⟨hNin, hNf, hLm, hθm⟩, hωR⟩ := hωE
    have hSV : (S : Set (Site d)) ⊆ infiniteCluster ω := fun x hx => by
      by_contra h
      exact (Finset.mem_filter.1 hx).2 (hNf.eq_zero_of_notMem h)
    have hinS : ∀ x, x ∉ S → f_in x = 0 := fun x hx => by
      by_contra h
      have hxQ : x ∈ latticeCube o' (2 * D) :=
        latticeCube_mono (by omega) (by_contra fun h' => h (hin x h'))
      have hxU : x ∈ U := by_contra fun h' => h (hinU x h')
      exact hx (Finset.mem_filter.2 ⟨hxU, by rw [hff x hxQ]; exact h⟩)
    have hMx' : ∑ x ∈ S, |(f x : ℝ)| ≤ Mx :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ U)
        fun _ _ _ => abs_nonneg _).trans hMx
    have hmom : L ≤ |∑ x ∈ S, (f_in x : ℝ) * chosenLift ω x i| := by
      rw [← liftMoment_eq_sum hinS i]
      exact hLm
    obtain ⟨w, hw, hav⟩ := hcore o' ω hωR hlift₀ hlift S f f_in hSV hfS (hNf.sum_eq_zero hfS)
      hinS (hNin.sum_eq_zero hinS) hin hff L θ' b Mx K' hL hθL hb hMx' hMK hroom hmom T hT
    exact Set.mem_biUnion hw ⟨hav, hωG, hNf, abs_lt.1 hθm⟩
  -- the union bound
  have hcube : ∀ w ∈ siteCubeAt o' (2 * D), μ.real (A w ∩ T) ≤ ε :=
    fun w _ => measureReal_inter_le_of_forall_revealAverage_le p
      (revealCandidates (siteCubeAt w ρ') D) B hTm hε (A := A w) fun _ hω => hω
  have hsum : ∑ w ∈ siteCubeAt o' (2 * D), μ.real (A w ∩ T) ≤ (((4 * D + 1) ^ d : ℕ) : ℝ) * ε := by
    refine (Finset.sum_le_sum hcube).trans_eq ?_
    rw [Finset.sum_const, card_siteCubeAt, nsmul_eq_mul, show 2 * (2 * D) + 1 = 4 * D + 1 by ring]
  calc μ.real E ≤ μ.real (⋃ w ∈ siteCubeAt o' (2 * D), A w ∩ T) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ ∑ w ∈ siteCubeAt o' (2 * D), μ.real (A w ∩ T) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := hsum

end SandpileBall
