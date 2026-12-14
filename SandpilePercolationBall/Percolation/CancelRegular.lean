import SandpilePercolationBall.Percolation.CancelRegularSupply
import SandpilePercolationBall.LocalDensity.RegularityBandProb
import SandpilePercolationBall.LocalDensity.StationaryThresholdTail
import SandpilePercolationBall.Green.Symmetry

/-!
# The regularity input for the events of Sections 5 and 7

The regularity events `cancelReg` of `CancelRegularEvent` satisfy the regularity input: they are
measurable, they fail with probability at most `exp(-(log D)^8)` for all large `D`, uniformly in
the centre, and they inherit the drop and band properties of the band regularity events.

The failure probability is bounded by a union bound over

* band regularity about `o'` and about the `3^d` centres `bandCentre D o' ε`, each failing with
  probability `o(exp(-(log D)^8))` once the exponent `K` is large;
* the symmetry of the normalized Green functions, which fails with probability `0`;
* the supply condition for each of the `N` neighbourhoods, which fails on band-regular
  configurations with probability `o(exp(-(log D)^8))` by independent local tests on the mesh.

## Main statements

* `exists_eventually_mul_measureReal_not_isBandRegular_le`: band regularity fails with
  probability at most `exp(-(log D)^8) / Z`.
* `exists_regularityInput_cancelReg`: the regularity input for `cancelReg`.
* `exists_measureReal_compl_cancelReg_le`: the failure bound for fixed `D` and `o'`.
* `exists_regularityInput_cancelReg_of_estimates`: the same under the good-cube and Green function
  estimates of Dario and Gu and the density tail.
-/

open MeasureTheory Filter Metric

namespace SandpileBall

variable {d : ℕ}

/-- **Band regularity fails rarely, with room.** In dimension `d ≥ 2`, assume the good-cube
estimate and the density tail, and random Green scales `M(y)` with
`ℙ(M(y) ≥ R) ≤ C_g exp(-R^c / C_g)` such that almost surely a normalized Green function exists
and every one satisfies `(dg)` beyond the thresholds `max (M(y), 1)`. For every exponent `K`
large enough and every `Z ≥ 1`, for all large `D` and every centre `o'`, `Z` times the outer
probability that a configuration is not
band-regular about `o'` is at most `exp(-(log D)^8)`. -/
theorem exists_eventually_mul_measureReal_not_isBandRegular_le (hd : 2 ≤ d) {p : unitInterval}
    (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p) {a Cg c : ℝ}
    (hCg : 0 < Cg) (hc : 0 < c) {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    (hMae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ Z : ℝ, 1 ≤ Z → ∀ᶠ D : ℕ in atTop, ∀ o' : Site d,
      Z * (percolation d p).real {ω | ¬ IsBandRegular p a Cg M K D o' ω} ≤
        Real.exp (-Real.log D ^ 8) := by
  obtain ⟨A₁, A₂, A₃, b, hA₁, hA₂, hA₃, hb, hfail⟩ :=
    exists_measure_not_isBandRegular_le hd hgood hdens hCg hc hM hMae
  refine ⟨⌈9 / b⌉₊ + ⌈9 / c⌉₊ + 9, fun K hK Z hZ => ?_⟩
  have hKmul : ∀ {e : ℝ}, 0 < e → ⌈9 / e⌉₊ ≤ K → 9 ≤ (K : ℝ) * e := fun {e} he hKe => by
    have h₁ : 9 / e ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast hKe)
    rwa [div_le_iff₀ he] at h₁
  have hKb : 9 ≤ (K : ℝ) * b := hKmul hb (by omega)
  have hKc : 9 ≤ (K : ℝ) * c := hKmul hc (by omega)
  have hK1 : 9 ≤ (K : ℝ) * 1 := by
    rw [mul_one]
    exact_mod_cast (show 9 ≤ K by omega)
  have hZ0 : 0 < Z := by linarith
  have hscale : ∀ {A : ℝ}, 0 < A → ∀ S : ℝ, 0 ≤ S →
      Z * (A * Real.exp (-S / A)) ≤ Z * A * Real.exp (-S / (Z * A)) := by
    intro A hA S hS
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le)
      hZ0.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hS hA (le_mul_of_one_le_left hA.le hZ)
  filter_upwards [eventually_ten_le_log_pow (K := K) (by omega),
    eventually_box_mul_exp_neg_le d (mul_pos hZ0 hA₁) hK1,
    eventually_box_mul_exp_neg_le d (mul_pos hZ0 hA₂) hKb,
    eventually_box_mul_exp_neg_le d (mul_pos hZ0 hA₃) hKc,
    eventually_ge_atTop 1] with D hD e₁ e₂ e₃ hD1 o'
  rw [Real.rpow_one] at e₁
  set S := Real.log D ^ K with hS
  have hS0 : 0 ≤ S := by linarith
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  set X := (2 * ((D : ℝ) ^ 2 + 3 * D) + 1) ^ d with hX
  set Y := (9 * (D : ℝ) ^ 2) ^ d with hY
  set t₁ := A₁ * Real.exp (-S / A₁)
  set t₂ := A₂ * Real.exp (-(S ^ b) / A₂)
  set t₃ := A₃ * Real.exp (-(S ^ c) / A₃)
  have ht : 0 ≤ t₁ + t₂ + t₃ := by positivity
  have hreal : (percolation d p).real {ω | ¬ IsBandRegular p a Cg M K D o' ω} ≤
      X * (t₁ + t₂ + t₃) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hfail K D o' hD)
  have hXY : X ≤ Y := pow_le_pow_left₀ (by positivity) (two_mul_sq_add_add_one_le hD1') d
  have hY0 : 0 ≤ Y := by positivity
  have s₁ := mul_le_mul_of_nonneg_left (hscale hA₁ S hS0) hY0
  have s₂ := mul_le_mul_of_nonneg_left (hscale hA₂ _ (Real.rpow_nonneg hS0 b)) hY0
  have s₃ := mul_le_mul_of_nonneg_left (hscale hA₃ _ (Real.rpow_nonneg hS0 c)) hY0
  have h₁ := mul_le_mul_of_nonneg_left (hreal.trans (mul_le_mul_of_nonneg_right hXY ht)) hZ0.le
  have h₂ : Z * (Y * (t₁ + t₂ + t₃)) = Y * (Z * t₁) + Y * (Z * t₂) + Y * (Z * t₃) := by ring
  have h₃ : ∀ u : ℝ, 3 * Y * u = 3 * (Y * u) := fun u => by ring
  linarith [h₃ (Z * A₁ * Real.exp (-S / (Z * A₁))),
    h₃ (Z * A₂ * Real.exp (-(S ^ b) / (Z * A₂))), h₃ (Z * A₃ * Real.exp (-(S ^ c) / (Z * A₃)))]

/-- **The regularity input for the events of Sections 5 and 7.** In dimension `d ≥ 2`, with
`θ(p) > 0` and `a > 0`, assume the good-cube estimate and the density tail, random Green scales
`M(y)` with `ℙ(M(y) ≥ R) ≤ C_g exp(-R^c / C_g)` such that almost surely a normalized Green
function exists and every one satisfies `(dg)` beyond the thresholds `max (M(y), 1)`, and that
almost surely every normalized Green function is symmetric on the infinite cluster. Let `sd` be
supply data whose neighbourhoods `B(ζ_b, r_b)` have supply events of positive probability for the
orientation `i` and the bypass bound `B`. Then for every exponent `K` large enough the events
`cancelReg p a C_g M K sd i B` satisfy the regularity input. -/
theorem exists_regularityInput_cancelReg (hd : 2 ≤ d) {p : unitInterval}
    (hθ : 0 < percolationProbability d p) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) {a Cg c : ℝ} (ha : 0 < a) (hCg : 0 < Cg) (hc : 0 < c)
    {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    (hMae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1)
    (hsymm : ∀ᵐ ω ∂(percolation d p), ∀ g, IsNormalizedGreenFunction d a ω g →
      ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x)
    (sd : SupplyData d) (i : Fin d) (B : ℕ)
    (hsupp : ∀ b, 0 < percolation d p (supplyEvent i (ball (sd.ζ b) (sd.r b)) B)) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → RegularityInput d p (cancelReg p a Cg M K sd i B) := by
  obtain ⟨K₁, hK₁⟩ :=
    exists_regularityInput_regBand_of_greenScales hd hθ hgood hdens ha hCg hc hM hMae
  obtain ⟨K₂, hK₂⟩ :=
    exists_eventually_mul_measureReal_not_isBandRegular_le hd hgood hdens hCg hc hM hMae
  refine ⟨K₁ + K₂ + 1, fun K hK => ?_⟩
  have hreg := hK₁ K (by omega)
  set μ := percolation d p with hμ
  set Z : ℝ := 3 ^ d + 1 + sd.N with hZ
  have hZ1 : 1 ≤ Z := by
    have : (0 : ℝ) ≤ 3 ^ d := by positivity
    have : (0 : ℝ) ≤ sd.N := Nat.cast_nonneg _
    linarith
  have hZ0 : 0 < Z := by linarith
  refine ⟨fun D o' => measurableSet_cancelReg, ?_, ?_, ?_⟩
  · filter_upwards [hK₂ K (by omega) Z hZ1, eventually_all.2 fun b =>
      eventually_mul_measureReal_not_supplyHolds_le hd hθ hgood hdens ha hCg hc hM hMae i B
        (sd.ζ b) (hsupp b) (K := K) (by omega) hZ0] with D hband hsup o'
    set e := Real.exp (-Real.log D ^ 8) with he
    set Sε : (Fin d → Fin 3) → Set (Config d) := fun ε =>
      {ω | ¬ IsBandRegular p a Cg M K D (bandCentre D o' ε) ω} with hSε
    set N₀ : Set (Config d) := {ω | ¬ ∀ g, IsNormalizedGreenFunction d a ω g →
      ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x} with hN₀
    set Tb : Fin sd.N → Set (Config d) := fun b =>
      {ω | (∀ ε, IsBandRegular p a Cg M K D (bandCentre D o' ε) ω) ∧
        ¬ SupplyHolds (ball (sd.ζ b) (sd.r b)) i B D o' ω} with hTb
    have hN₀0 : μ.real N₀ = 0 := by
      rw [measureReal_def, hN₀, ae_iff.1 hsymm, ENNReal.toReal_zero]
    have hsub : {ω | ¬ IsCancelRegular p a Cg M K sd i B D o' ω} ⊆
        (⋃ ε, Sε ε) ∪ N₀ ∪ ⋃ b, Tb b := by
      intro ω hω
      by_cases h₁ : ∀ ε, IsBandRegular p a Cg M K D (bandCentre D o' ε) ω
      · by_cases h₂ : ∀ g, IsNormalizedGreenFunction d a ω g →
            ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x
        · obtain ⟨b, hb⟩ := not_forall.1 fun h₃ => hω ⟨h₁, h₂, h₃⟩
          exact Or.inr (Set.mem_iUnion.2 ⟨b, h₁, hb⟩)
        · exact Or.inl (Or.inr h₂)
      · obtain ⟨ε, hε⟩ := not_forall.1 h₁
        exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨ε, hε⟩))
    have hU : μ.real {ω | ¬ IsCancelRegular p a Cg M K sd i B D o' ω} ≤
        ∑ ε, μ.real (Sε ε) + ∑ b, μ.real (Tb b) := by
      calc _ ≤ μ.real ((⋃ ε, Sε ε) ∪ N₀ ∪ ⋃ b, Tb b) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ μ.real ((⋃ ε, Sε ε) ∪ N₀) + μ.real (⋃ b, Tb b) := measureReal_union_le _ _
        _ ≤ μ.real (⋃ ε, Sε ε) + μ.real N₀ + μ.real (⋃ b, Tb b) := by
          gcongr
          exact measureReal_union_le _ _
        _ ≤ ∑ ε, μ.real (Sε ε) + 0 + ∑ b, μ.real (Tb b) := by
          rw [hN₀0]
          gcongr <;> exact measureReal_iUnion_fintype_le _
        _ = _ := by ring
    have hσ₁ : Z * ∑ ε, μ.real (Sε ε) ≤ 3 ^ d * e := by
      rw [Finset.mul_sum]
      calc ∑ ε, Z * μ.real (Sε ε) ≤ ∑ _ε : Fin d → Fin 3, e :=
            Finset.sum_le_sum fun ε _ => hband (bandCentre D o' ε)
        _ = 3 ^ d * e := by simp
    have hσ₂ : Z * ∑ b, μ.real (Tb b) ≤ sd.N * e := by
      rw [Finset.mul_sum]
      calc ∑ b, Z * μ.real (Tb b) ≤ ∑ _b : Fin sd.N, e := Finset.sum_le_sum fun b _ => hsup b o'
        _ = sd.N * e := by simp
    have htot := (measureReal_compl_cancelReg_le_add (p := p) (a := a) (Cg := Cg) (M := M)
      (K := K) (sd := sd) (i := i) (B := B) (D := D) (o' := o')).trans
      (add_le_add_right hU _)
    have hfin : Z * μ.real (cancelReg p a Cg M K sd i B D o')ᶜ ≤ Z * e := by
      calc Z * μ.real (cancelReg p a Cg M K sd i B D o')ᶜ
          ≤ Z * (μ.real {ω | ¬ IsBandRegular p a Cg M K D o' ω} +
              (∑ ε, μ.real (Sε ε) + ∑ b, μ.real (Tb b))) :=
            mul_le_mul_of_nonneg_left htot hZ0.le
        _ = Z * μ.real {ω | ¬ IsBandRegular p a Cg M K D o' ω} +
              Z * ∑ ε, μ.real (Sε ε) + Z * ∑ b, μ.real (Tb b) := by ring
        _ ≤ e + 3 ^ d * e + sd.N * e := by linarith [hband o']
        _ = Z * e := by rw [hZ]; ring
    exact le_of_mul_le_mul_left hfin hZ0
  · obtain ⟨C, k, h⟩ := hreg.lift_drop
    exact ⟨C, k, h.mono fun D hD o' ω hω => hD o' ω (cancelReg_subset_regBand hω)⟩
  · exact hreg.band.mono fun D hD o' ω hω => hD o' ω (cancelReg_subset_regBand hω)

/-- **The failure bound for fixed scale and centre.** In dimension `d ≥ 2`, with `θ(p) > 0` and
`a > 0`, under the good-cube estimate and the density tail, Green scales `M(y)` as in `(dg)`,
almost sure symmetry of the normalized Green functions on the infinite cluster, and supply data
whose neighbourhoods have supply events of positive probability: for every exponent `K` large
enough, for all large `D` and every centre `o'`, the regularity event at scale `D` about `o'`
fails with probability at most `exp(-(log D)^8)`. -/
theorem exists_measureReal_compl_cancelReg_le (hd : 2 ≤ d) {p : unitInterval}
    (hθ : 0 < percolationProbability d p) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) {a Cg c : ℝ} (ha : 0 < a) (hCg : 0 < Cg) (hc : 0 < c)
    {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    (hMae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1)
    (hsymm : ∀ᵐ ω ∂(percolation d p), ∀ g, IsNormalizedGreenFunction d a ω g →
      ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x)
    (sd : SupplyData d) (i : Fin d) (B : ℕ)
    (hsupp : ∀ b, 0 < percolation d p (supplyEvent i (ball (sd.ζ b) (sd.r b)) B)) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ D : ℕ in atTop, ∀ o' : Site d,
      (percolation d p).real (cancelReg p a Cg M K sd i B D o')ᶜ ≤
        Real.exp (-Real.log D ^ 8) := by
  obtain ⟨K₀, h⟩ :=
    exists_regularityInput_cancelReg hd hθ hgood hdens ha hCg hc hM hMae hsymm sd i B hsupp
  exact ⟨K₀, fun K hK => (h K hK).measureReal_compl_le⟩

/-- **The regularity input under the cited estimates.** In dimension `d ≥ 2`, with `θ(p) > 0` and
`κ > 0`, under the good-cube and Green function estimates of Dario and Gu and the density tail,
let `sd` be supply data whose neighbourhoods have supply events of positive probability for the
orientation `i` and the bypass bound `B`. Then there are a constant `C_g` and random Green scales
`M(y)` such that, for the conductivity `a = θ(p) κ` and every exponent `K` large enough, the
events `cancelReg p a C_g M K sd i B` satisfy the regularity input. -/
theorem exists_regularityInput_cancelReg_of_estimates (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hθ : 0 < percolationProbability d p) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ)
    (sd : SupplyData d) (i : Fin d) (B : ℕ)
    (hsupp : ∀ b, 0 < percolation d p (supplyEvent i (ball (sd.ζ b) (sd.r b)) B)) :
    ∃ (Cg : ℝ) (M : Site d → Config d → ℝ) (K₀ : ℕ), ∀ K : ℕ, K₀ ≤ K →
      RegularityInput d p (cancelReg p (homogenizedConductivity d p κ) Cg M K sd i B) := by
  obtain ⟨Cg, c, M, hCg, hc, hM, hMae⟩ := exists_greenThreshold hd hgreen
  obtain ⟨K₀, hK₀⟩ := exists_regularityInput_cancelReg hd hθ hgood hdens (mul_pos hθ hκ) hCg hc
    hM hMae (ae_isNormalizedGreenFunction_symm hd hgreen) sd i B hsupp
  exact ⟨Cg, M, K₀, hK₀⟩

end SandpileBall
