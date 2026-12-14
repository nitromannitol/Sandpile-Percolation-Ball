import SandpilePercolationBall.LocalDensity.RegularityBand
import SandpilePercolationBall.LocalDensity.RegularityBandTail
import SandpilePercolationBall.LocalDensity.PassRegularTail
import SandpilePercolationBall.LocalDensity.SignalWitnessLayer

/-!
# The regularity input

We prove the regularity input of Proposition `test` (`RegularityInput`) for the regularity events
`regBand` of `LocalDensity/RegularityBand.lean`, under the good-cube and Green function estimates
of Dario and Gu and the density tail.

## The failure probability

Write `S_D = (log D)^K`. The configurations which are not band-regular at scale `D` about `o'`
are contained in the union of

* a null set: the Green function estimate with the thresholds `max (M(y), 1)` and the eventual
  pre-goodness of the cubes at every centre hold almost surely;
* over the `(2 (D² + 3D) + 1)^d` sites `c` of `Q_{D² + 3D}(o')`: the connectivity threshold at `c`
  exceeds `⌊S_D⌋`, with probability at most `A exp(-S_D / A)`
  (`exists_measureReal_le_connThreshold_le`); the density estimate fails at `c` at some scale
  `s ≥ S_D`, with probability at most `A exp(-S_D^b / A)`
  (`measureReal_exists_not_hasDensityAt_le`); the Green thresholds fail at `c` at some scale
  `s ≥ S_D`, with outer probability at most `A exp(-S_D^c / A)`
  (`exists_measure_not_greenScaleAt_le`).

For `K b ≥ 9`, `K c ≥ 9` and `K ≥ 9` the total is at most `exp(-(log D)^8)` for large `D`
(`eventually_box_mul_exp_neg_le`).

## The deterministic properties

For `z ∈ Q_{D²}(o')` and `D ≤ r ≤ 2 D`, the band of sup radii `r ± ⌊D / 8⌋` about `z` and the
lattice shell of radius `r` about `z` lie in `Q_{D² + 3D}(o')`. Hence on a band-regular
configuration:

* every site `x` of `V` in the band has good scales beyond `S_D`, so coordinate lifts have drops
  at most `C (S_D + T₁) ≤ C (1 + T₁) (log D)^K` across the open bonds at `x`
  (`exists_norm_sub_le_of_isGoodScale`);
* the connectivity thresholds on the lattice shell are at most `⌊S_D⌋`, and
  `2 (⌊S_D⌋ + 1) ≤ ⌊D / 8⌋` for large `D` since `(log D)^K = o(D)`; so the cut edges of
  `V ∩ Q_r(z)` are linked inside the band (`exists_reachable_cutBand`).

## Main statements

* `exists_measure_not_isBandRegular_le`: the failure probability of band regularity.
* `exists_regularityInput_regBand_of_greenScales`: the regularity input for the events
  `regBand`, given Green scales with stretched exponential tails, for all large exponents `K`.
* `exists_regularityInput_regBand`, `exists_regularityInput`: the regularity input under the
  good-cube and Green function estimates of Dario and Gu and the density tail.
-/

open MeasureTheory Filter Finset

namespace SandpileBall

variable {d : ℕ} {p : unitInterval}

/-! ### The failure probability -/

/-- **The failure probability of band regularity.** In dimension `d ≥ 2`, assume the good-cube
estimate and the density tail, and random Green scales `M(y)` with
`ℙ(M(y) ≥ R) ≤ C_g exp(-R^c / C_g)` such that almost surely a normalized Green function exists
and every one satisfies `(dg)` beyond the thresholds `max (M(y), 1)`. There are
`A₁, A₂, A₃, b > 0` such that for every exponent `K`, scale `D` and centre `o'` with
`S_D = (log D)^K ≥ 10`, the outer probability that a configuration is not band-regular is at most
`(2 (D² + 3D) + 1)^d (A₁ exp(-S_D / A₁) + A₂ exp(-S_D^b / A₂) + A₃ exp(-S_D^c / A₃))`. -/
theorem exists_measure_not_isBandRegular_le (hd : 2 ≤ d) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) {a Cg c : ℝ} (hCg : 0 < Cg) (hc : 0 < c)
    {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    (hMae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1) :
    ∃ A₁ A₂ A₃ b : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < b ∧ ∀ (K D : ℕ) (o' : Site d),
      10 ≤ Real.log D ^ K →
      percolation d p {ω | ¬ IsBandRegular p a Cg M K D o' ω} ≤
        ENNReal.ofReal ((2 * ((D : ℝ) ^ 2 + 3 * D) + 1) ^ d *
          (A₁ * Real.exp (-(Real.log D ^ K) / A₁) +
            A₂ * Real.exp (-((Real.log D ^ K) ^ b) / A₂) +
            A₃ * Real.exp (-((Real.log D ^ K) ^ c) / A₃))) := by
  obtain ⟨A₁, hA₁, hconn⟩ := exists_measureReal_le_connThreshold_le hgood
  obtain ⟨A₂, b, hA₂, hb, hdensity⟩ := measureReal_exists_not_hasDensityAt_le (by omega) hdens 10
  obtain ⟨A₃, hA₃, hgreen⟩ := exists_measure_not_greenScaleAt_le hCg hc hM
  refine ⟨A₁, A₂, A₃, b, hA₁, hA₂, hA₃, hb, fun K D o' hS => ?_⟩
  set S := Real.log D ^ K with hSdef
  set μ := percolation d p with hμ
  set θ := percolationProbability d p with hθ
  have hS1 : 1 ≤ S := by linarith
  -- The almost sure properties fail on a null set.
  set N : Set (Config d) := {ω | ¬ (((∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1) ∧
      ∀ x : Site d, ∀ᶠ n in atTop, IsPreGoodCube ω x n)} with hN
  have hN0 : μ N = 0 := by
    rw [hN, ← ae_iff]
    filter_upwards [hMae, ae_forall_eventually_isPreGoodCube hgood] with ω h₁ h₂
    exact ⟨h₁, h₂⟩
  -- The failures at one site.
  set F : Site d → Set (Config d) := fun x =>
    {ω | ((⌊S⌋₊ : ℝ) + 1) ≤ (connThreshold ω x : ℝ)} ∪
      {ω | ∃ s ≥ S, ¬ HasDensityAt ω θ ((10 : ℕ) : ℝ) (densityConstant d ((10 : ℕ) : ℝ)) x s} ∪
      {ω | ∃ s ≥ S, ¬ GreenScaleAt ω (fun y => max (M y ω) 1) x s} with hF
  set box := siteCubeAt o' (D ^ 2 + 3 * D) with hbox
  have hsub : {ω | ¬ IsBandRegular p a Cg M K D o' ω} ⊆ N ∪ ⋃ x ∈ box, F x := by
    intro ω hω
    by_contra h
    have hωN : ω ∉ N := fun h' => h (Or.inl h')
    have hωF : ∀ x ∈ box, ω ∉ F x := fun x hx h' => h (Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, h'⟩))
    have hQ := not_not.1 hωN
    refine hω ⟨hQ.1, hQ.2, fun x hx => ?_, fun x hx s hs => ⟨?_, ?_⟩⟩
    · have h₁ : ¬ ((⌊S⌋₊ : ℝ) + 1 ≤ (connThreshold ω x : ℝ)) := fun h' =>
        hωF x (mem_siteCubeAt.2 hx) (Or.inl (Or.inl h'))
      rw [not_le] at h₁
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h₁)
    · by_contra h'
      exact hωF x (mem_siteCubeAt.2 hx) (Or.inl (Or.inr ⟨s, hs, by rwa [Nat.cast_ofNat]⟩))
    · by_contra h'
      exact hωF x (mem_siteCubeAt.2 hx) (Or.inr ⟨s, hs, h'⟩)
  -- The bound at one site.
  set τ : ℝ := A₁ * Real.exp (-S / A₁) + A₂ * Real.exp (-(S ^ b) / A₂) +
    A₃ * Real.exp (-(S ^ c) / A₃) with hτ
  have hFx : ∀ x, μ (F x) ≤ ENNReal.ofReal τ := by
    intro x
    have e₁ : μ {ω | ((⌊S⌋₊ : ℝ) + 1) ≤ (connThreshold ω x : ℝ)} ≤
        ENNReal.ofReal (A₁ * Real.exp (-S / A₁)) := by
      refine measure_le_ofReal_of_measureReal_le ((hconn x _).trans ?_)
      have h₁ : -((⌊S⌋₊ : ℝ) + 1) / A₁ ≤ -S / A₁ :=
        div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one S]) hA₁.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h₁) hA₁.le
    have e₂ := measure_le_ofReal_of_measureReal_le (hdensity x S hS1)
    have e₃ := hgreen x S hS1
    calc μ (F x) ≤ μ {ω | ((⌊S⌋₊ : ℝ) + 1) ≤ (connThreshold ω x : ℝ)} +
          μ {ω | ∃ s ≥ S, ¬ HasDensityAt ω θ ((10 : ℕ) : ℝ)
            (densityConstant d ((10 : ℕ) : ℝ)) x s} +
          μ {ω | ∃ s ≥ S, ¬ GreenScaleAt ω (fun y => max (M y ω) 1) x s} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (A₁ * Real.exp (-S / A₁)) +
          ENNReal.ofReal (A₂ * Real.exp (-(S ^ b) / A₂)) +
          ENNReal.ofReal (A₃ * Real.exp (-(S ^ c) / A₃)) :=
        add_le_add (add_le_add e₁ e₂) e₃
      _ = ENNReal.ofReal τ := by
        rw [hτ, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
  -- Summing over the box.
  have hU : μ (⋃ x ∈ box, F x) ≤
      ENNReal.ofReal ((2 * ((D : ℝ) ^ 2 + 3 * D) + 1) ^ d * τ) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => hFx x).trans ?_
    rw [Finset.sum_const, hbox, card_siteCubeAt, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    push_cast
    ring
  calc μ {ω | ¬ IsBandRegular p a Cg M K D o' ω} ≤ μ (N ∪ ⋃ x ∈ box, F x) := measure_mono hsub
    _ ≤ μ N + μ (⋃ x ∈ box, F x) := measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal ((2 * ((D : ℝ) ^ 2 + 3 * D) + 1) ^ d * τ) :=
        add_le_add hN0.le hU
    _ = ENNReal.ofReal ((2 * ((D : ℝ) ^ 2 + 3 * D) + 1) ^ d * τ) := zero_add _

/-! ### The regularity input -/

/-- `(log D)^K ≥ 10` for all large `D`, when `K ≥ 1`. -/
theorem eventually_ten_le_log_pow {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ D : ℕ in atTop, 10 ≤ Real.log D ^ K := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    10] with D hD
  exact hD.trans (le_self_pow₀ (by simp only [Function.comp_apply] at hD ⊢; linarith)
    (by omega))

/-- `16 (⌊(log D)^K⌋ + 1) ≤ D` for all large `D`. -/
theorem eventually_sixteen_mul_floor_log_pow_add_one_le (K : ℕ) :
    ∀ᶠ D : ℕ in atTop, 16 * (⌊Real.log D ^ K⌋₊ + 1) ≤ D := by
  have h := ((Real.isLittleO_pow_log_id_atTop (n := K)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (c := 1 / 32) (by norm_num)
  filter_upwards [h, eventually_ge_atTop 32, eventually_ge_atTop 1] with D hD hD32 hD1
  simp only [Function.comp_apply, id, Real.norm_eq_abs, Nat.abs_cast] at hD
  have hlog : 0 ≤ Real.log D ^ K := pow_nonneg (Real.log_natCast_nonneg D) K
  rw [abs_of_nonneg hlog] at hD
  have h₁ : (⌊Real.log D ^ K⌋₊ : ℝ) ≤ Real.log D ^ K := Nat.floor_le hlog
  have h₂ : (32 : ℝ) ≤ D := by exact_mod_cast hD32
  have h₃ : ((16 * (⌊Real.log D ^ K⌋₊ + 1) : ℕ) : ℝ) ≤ D := by
    push_cast
    linarith
  exact_mod_cast h₃

/-- `2 (D² + 3D) + 1 ≤ 9 D²` for `D ≥ 1`. -/
theorem two_mul_sq_add_add_one_le {D : ℝ} (hD : 1 ≤ D) : 2 * (D ^ 2 + 3 * D) + 1 ≤ 9 * D ^ 2 := by
  have h₁ : D ≤ D ^ 2 := by nlinarith
  nlinarith

/-- **The regularity input, given Green scales.** In dimension `d ≥ 2`, with `θ(p) > 0` and
`a > 0`, assume the good-cube estimate and the density tail, and random Green scales `M(y)` with
`ℙ(M(y) ≥ R) ≤ C_g exp(-R^c / C_g)` such that almost surely a normalized Green function exists
and every one satisfies `(dg)` beyond the thresholds `max (M(y), 1)`. Then for every large
exponent `K` the events `regBand p a C_g M K` satisfy the regularity input. -/
theorem exists_regularityInput_regBand_of_greenScales (hd : 2 ≤ d)
    (hθ : 0 < percolationProbability d p) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) {a Cg c : ℝ} (ha : 0 < a) (hCg : 0 < Cg) (hc : 0 < c)
    {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    (hMae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → RegularityInput d p (regBand p a Cg M K) := by
  obtain ⟨A₁, A₂, A₃, b, hA₁, hA₂, hA₃, hb, hfail⟩ :=
    exists_measure_not_isBandRegular_le hd hgood hdens hCg hc hM hMae
  obtain ⟨Cl, T₁, hCl, hT₁, hdrop⟩ :=
    exists_norm_sub_le_of_isGoodScale hd ha hθ (densityConstant d 10) Cg
  refine ⟨⌈9 / b⌉₊ + ⌈9 / c⌉₊ + 9, fun K hK => ?_⟩
  have hK9 : 9 ≤ K := by omega
  have hKmul : ∀ {e : ℝ}, 0 < e → ⌈9 / e⌉₊ ≤ K → 9 ≤ (K : ℝ) * e := fun {e} he hKe => by
    have h₁ : 9 / e ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast hKe)
    rwa [div_le_iff₀ he] at h₁
  have hKb : 9 ≤ (K : ℝ) * b := hKmul hb (by omega)
  have hKc : 9 ≤ (K : ℝ) * c := hKmul hc (by omega)
  have hK1 : 9 ≤ (K : ℝ) * 1 := by
    rw [mul_one]
    exact_mod_cast hK9
  have hS10 := eventually_ten_le_log_pow (K := K) (by omega)
  refine ⟨fun D o' => measurableSet_regBand, ?_, ?_, ?_⟩
  · -- The failure probability.
    filter_upwards [hS10, eventually_box_mul_exp_neg_le d hA₁ hK1,
      eventually_box_mul_exp_neg_le d hA₂ hKb, eventually_box_mul_exp_neg_le d hA₃ hKc,
      eventually_ge_atTop 1] with D hD e₁ e₂ e₃ hD1 o'
    rw [measureReal_def, measure_compl_regBand]
    refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      ((hfail K D o' hD).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Real.rpow_one] at e₁
    have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    set Y := (9 * (D : ℝ) ^ 2) ^ d with hY
    set t₁ := A₁ * Real.exp (-(Real.log D ^ K) / A₁)
    set t₂ := A₂ * Real.exp (-((Real.log D ^ K) ^ b) / A₂)
    set t₃ := A₃ * Real.exp (-((Real.log D ^ K) ^ c) / A₃)
    have ht : 0 ≤ t₁ + t₂ + t₃ := by positivity
    have hXY : (2 * ((D : ℝ) ^ 2 + 3 * D) + 1) ^ d ≤ Y :=
      pow_le_pow_left₀ (by positivity) (two_mul_sq_add_add_one_le hD1') d
    have h₁ := mul_le_mul_of_nonneg_right hXY ht
    have h₂ : Y * (t₁ + t₂ + t₃) = Y * t₁ + Y * t₂ + Y * t₃ := by ring
    have h₃ : 3 * Y * t₁ = 3 * (Y * t₁) := by ring
    have h₄ : 3 * Y * t₂ = 3 * (Y * t₂) := by ring
    have h₅ : 3 * Y * t₃ = 3 * (Y * t₃) := by ring
    linarith
  · -- The drops of the coordinate lifts.
    refine ⟨Cl * (1 + T₁), K, ?_⟩
    filter_upwards [hS10] with D hD o' ω hω Φ hΦ z hz r hDr hrD x y hxy hxV hxQ
    have hreg := isBandRegular_of_mem_regBand hω
    obtain ⟨⟨g, hg⟩, hG⟩ := hreg.green
    have hxbox : x ∈ latticeCube o' (D ^ 2 + 3 * D) :=
      latticeCube_mono (by omega)
        (latticeCube_subset_latticeCube_add hz (cutBand_subset_latticeCube z r (D / 8) hxQ))
    have hS0 : 0 ≤ Real.log D ^ K := by linarith
    have hS1 : 1 ≤ Real.log D ^ K := by linarith
    have h := hdrop ω g _ hg (hG g hg) x _ hS0 (hreg.goodScale x hxbox) hxV 0 Φ hΦ y hxy
    have hT : T₁ ≤ T₁ * Real.log D ^ K := le_mul_of_one_le_right hT₁ hS1
    calc ‖Φ x - Φ y‖ ≤ Cl * (Real.log D ^ K + T₁) := h
      _ ≤ Cl * ((1 + T₁) * Real.log D ^ K) :=
          mul_le_mul_of_nonneg_left (by linarith) hCl
      _ = Cl * (1 + T₁) * Real.log D ^ K := by ring
  · -- Linking the cut edges inside the band.
    filter_upwards [eventually_sixteen_mul_floor_log_pow_add_one_le K] with D hD o' ω hω z hz r
      hDr hrD
    have hreg := isBandRegular_of_mem_regBand hω
    refine exists_reachable_cutBand hd (P := ⌊Real.log D ^ K⌋₊) (by omega) fun x hx =>
      ⟨hreg.preGood x, hreg.connThreshold_le x ?_⟩
    exact latticeCube_mono (by omega) (latticeCube_subset_latticeCube_add hz hx.1)

/-- **The regularity input.** In dimension `d ≥ 2`, with `θ(p) > 0` and `κ > 0`, under the
good-cube and Green function estimates of Dario and Gu and the density tail, there are a constant
`C_g`, random Green scales `M(y)` and an exponent `K` such that the events `regBand p a C_g M K`,
with the conductivity `a = θ(p) κ`, satisfy the regularity input. -/
theorem exists_regularityInput_regBand (hd : 2 ≤ d) {κ : ℝ}
    (hθ : 0 < percolationProbability d p) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∃ (Cg : ℝ) (M : Site d → Config d → ℝ) (K : ℕ),
      RegularityInput d p (regBand p (homogenizedConductivity d p κ) Cg M K) := by
  obtain ⟨Cg, c, M, hCg, hc, hM, hMae⟩ := exists_greenThreshold hd hgreen
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  obtain ⟨K₀, hK₀⟩ :=
    exists_regularityInput_regBand_of_greenScales hd hθ hgood hdens ha hCg hc hM hMae
  exact ⟨Cg, M, K₀, hK₀ K₀ le_rfl⟩

/-- **The regularity input**, existence form: under the good-cube and Green function estimates of
Dario and Gu and the density tail in dimension `d ≥ 2`, with `θ(p) > 0` and `κ > 0`, some events
satisfy the regularity input. -/
theorem exists_regularityInput (hd : 2 ≤ d) {κ : ℝ} (hθ : 0 < percolationProbability d p)
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) :
    ∃ Reg : ℕ → Site d → Set (Config d), RegularityInput d p Reg := by
  obtain ⟨Cg, M, K, h⟩ := exists_regularityInput_regBand hd hθ hκ hgood hdens hgreen
  exact ⟨_, h⟩

end SandpileBall
