import SandpilePercolationBall.LocalDensity.ListCatchParts
import SandpilePercolationBall.LocalDensity.Protect
import SandpilePercolationBall.Percolation.Ergodic
import SandpilePercolationBall.Shape.Representation

/-!
# Ergodic counts of the bad centres

The ergodic theorem for the two stationary events "the event `E_m` fails at `z`" and "`z` is
marked" bounds the number of bad centres in `Q_{⌈c R⌉}(0)` by `ε R^d`: the frequencies in the cubes
`Q_N(0)` converge almost surely to `P((E_m)ᶜ)` and to `P(origin marked)`, which are small for `m`
and then `s₀` large.

## Main results

* `listErgodicCount`: the ergodic count `ListErgodicCount` of the bad centres (S2(a)).
-/

open MeasureTheory Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-- If `F N ≤ (ε / κ) (2 N + 1)^d` for large `N`, with `κ = (2 |c| + 3)^d`, then
`F ⌈c R⌉ ≤ ε R^d` for large `n`, where `R = n^{1/d}` and `c > 0`. -/
private lemma listErgCore (hd : 1 ≤ d) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (F : ℕ → ℝ)
    (hF : ∀ᶠ N : ℕ in atTop, F N ≤ ε / (2 * |c| + 3) ^ d * (2 * (N : ℝ) + 1) ^ d) :
    ∀ᶠ n : ℕ in atTop, F ⌈c * scale d n⌉₊ ≤ ε * scale d n ^ d := by
  have hR := tendsto_scale_atTop (d := d) (by omega)
  have hN : Tendsto (fun n : ℕ => ⌈c * scale d n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (hR.const_mul_atTop hc)
  filter_upwards [hN.eventually hF, hR.eventually_ge_atTop 1] with n h1 h2
  refine h1.trans ?_
  have hκ : (0 : ℝ) < (2 * |c| + 3) ^ d := by positivity
  have hR0 : 0 ≤ scale d n := scale_nonneg d n
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ c * scale d n by positivity)
  have hcR : c * scale d n ≤ |c| * scale d n := mul_le_mul_of_nonneg_right (le_abs_self c) hR0
  have hN' : 2 * (⌈c * scale d n⌉₊ : ℝ) + 1 ≤ (2 * |c| + 3) * scale d n := by
    linarith
  have hpow : (2 * (⌈c * scale d n⌉₊ : ℝ) + 1) ^ d ≤ ((2 * |c| + 3) * scale d n) ^ d :=
    pow_le_pow_left₀ (by positivity) hN' d
  rw [mul_pow] at hpow
  calc ε / (2 * |c| + 3) ^ d * (2 * (⌈c * scale d n⌉₊ : ℝ) + 1) ^ d
      ≤ ε / (2 * |c| + 3) ^ d * ((2 * |c| + 3) ^ d * scale d n ^ d) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ε * scale d n ^ d := by field_simp

open Classical in
/-- Almost surely, for large `N`, the number of sites of `Q_N(0)` failing `E_m` or marked is at
most `4 δ (2 N + 1)^d`, if the probabilities of the two events are at most `δ`. -/
private lemma listErgAe {p : unitInterval} {Γ : ListEnv d}
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (hE : ∀ m, MeasurableSet (Γ.E m)) (m s₀ : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (h1 : (percolation d p).real (Γ.E m)ᶜ ≤ δ)
    (h2 : (percolation d p).real
      {ω | IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω 0} ≤ δ) :
    ∀ᵐ ω ∂percolation d p, ∀ᶠ N : ℕ in atTop,
      (((siteCubeAt 0 N).filter fun z => shiftConfig z ω ∉ Γ.E m ∨
        IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω z).card : ℝ) ≤
          4 * δ * (2 * (N : ℝ) + 1) ^ d := by
  filter_upwards [ae_tendsto_card_filter_shiftConfig_mem p (A := (Γ.E m)ᶜ) (hE m).compl,
    ae_tendsto_card_isMarkedSite_liftMoment hae (listProtectSetup Γ m) (hE m) s₀ Γ.coord]
    with ω hω1 hω2
  filter_upwards [hω1.eventually_lt_const (show (percolation d p).real (Γ.E m)ᶜ < 2 * δ by
      linarith), hω2.eventually_lt_const (show (percolation d p).real
      {ω | IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω 0} < 2 * δ by
      linarith)] with N hN1 hN2
  have hcube : siteCubeAt (0 : Site d) N = siteCube N := by
    ext z
    simp only [mem_siteCubeAt, mem_siteCube, Pi.zero_apply, sub_zero]
  have hcard : ((siteCube (d := d) N).card : ℝ) = (2 * (N : ℝ) + 1) ^ d := by
    rw [card_siteCube]
    push_cast
    ring
  have hpos : (0 : ℝ) < ((siteCube (d := d) N).card : ℝ) := by
    rw [hcard]
    positivity
  rw [inv_mul_lt_iff₀ hpos] at hN1 hN2
  have hsub : ((siteCubeAt 0 N).filter fun z => shiftConfig z ω ∉ Γ.E m ∨
        IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω z) ⊆
      ({x ∈ siteCube N | shiftConfig x ω ∈ (Γ.E m)ᶜ} ∪
        {x ∈ siteCube N | IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω x}) := by
    intro z hz
    simp only [mem_filter, mem_union, hcube, Set.mem_compl_iff] at hz ⊢
    tauto
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hle' : (((siteCubeAt 0 N).filter fun z => shiftConfig z ω ∉ Γ.E m ∨
        IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω z).card : ℝ) ≤
      ({x ∈ siteCube N | shiftConfig x ω ∈ (Γ.E m)ᶜ} : Finset (Site d)).card +
        ({x ∈ siteCube N | IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω x} :
          Finset (Site d)).card := by
    exact_mod_cast hle
  rw [hcard] at hN1 hN2
  linarith

/-- The ergodic count in the case `c ≤ 0`, where the cube is the origin alone. -/
private lemma listErgTrivial (hd : 1 ≤ d) {c ε : ℝ} (hc : c ≤ 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (((siteCubeAt (0 : Site d) ⌈c * scale d n⌉₊).card : ℕ) : ℝ) ≤
      ε * scale d n ^ d := by
  filter_upwards [eventually_ge_atTop ⌈1 / ε⌉₊] with n hn
  have h0 : ⌈c * scale d n⌉₊ = 0 :=
    Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hc (scale_nonneg d n))
  rw [h0, scale_pow (by omega)]
  have h1 : (siteCubeAt (0 : Site d) 0).card ≤ 1 := by
    rw [card_siteCubeAt]
    simp
  have h2 : 1 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h3 : 1 ≤ ε * n := by
    rw [div_le_iff₀ hε] at h2
    linarith
  exact (Nat.cast_le.2 h1).trans (by simpa using h3)

open Classical in
/-- **Ergodic counts of the bad centres** (S2(a)). If coordinate lifts exist and are unique almost
surely, the failure bounds of (protect) hold, and `P(E_m) → 1`, then for every `c` and `ε > 0`,
for `m` and then `s₀` large, almost surely for all large `n` at most `ε R^d` sites of
`Q_{⌈c R⌉}(0)` fail `E_m` or are marked. -/
theorem listErgodicCount (hd : 1 ≤ d) {p : unitInterval} {Γ : ListEnv d}
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (hprot : ProtectFailureInput d p Γ.A Γ.K Γ.E Γ.coord)
    (hE : ∀ m, MeasurableSet (Γ.E m))
    (hEt : Tendsto (fun m => percolation d p (Γ.E m)) atTop (𝓝 1)) :
    ListErgodicCount p Γ := by
  intro c ε hε
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨0, fun m _ => ⟨0, fun s₀ _ => ae_of_all _ fun ω => ?_⟩⟩
    refine (listErgTrivial (d := d) hd hc hε).mono fun n hn => ?_
    exact (Nat.cast_le.2 (card_filter_le _ _)).trans hn
  have hκ : (0 : ℝ) < (2 * |c| + 3) ^ d := by positivity
  have hδ : 0 < ε / (4 * (2 * |c| + 3) ^ d) := by positivity
  set δ : ℝ := ε / (4 * (2 * |c| + 3) ^ d) with hδdef
  have hcompl : Tendsto (fun m => (percolation d p).real (Γ.E m)ᶜ) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hEt
    have h2 : ∀ m, (percolation d p).real (Γ.E m)ᶜ = 1 - (percolation d p (Γ.E m)).toReal := by
      intro m
      rw [measureReal_compl (hE m)]
      simp [Measure.real]
    simpa [h2] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hcompl.eventually (ge_mem_nhds hδ))
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨C, c', hc', h0, hj⟩ := hprot (listProtectSetup Γ m) rfl rfl rfl rfl
  have hmark := tendsto_percolation_isMarkedSite_liftMoment hae (listProtectSetup Γ m) Γ.coord
    (0 : Site d) hc' h0 hj
  have hmark' : Tendsto (fun s₀ : ℕ => (percolation d p).real
      {ω | IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω 0}) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmark
    rw [ENNReal.toReal_zero] at h
    exact h
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hmark'.eventually (ge_mem_nhds hδ))
  refine ⟨s₁, fun s₀ hs => ?_⟩
  filter_upwards [listErgAe hae hE m s₀ hδ (hm₀ m hm) (hs₁ s₀ hs)] with ω hω
  refine listErgCore hd hc hε (fun N => (((siteCubeAt 0 N).filter fun z =>
    shiftConfig z ω ∉ Γ.E m ∨
      IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω z).card : ℝ)) ?_
  refine hω.mono fun N hN => hN.trans (le_of_eq ?_)
  rw [hδdef]
  field_simp

end SandpileBall
