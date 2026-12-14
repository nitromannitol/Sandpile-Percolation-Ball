import SandpilePercolationBall.Percolation.DensityTailIndep
import SandpilePercolationBall.Percolation.DensityTailCube
import SandpilePercolationBall.Percolation.DensityTailNumeric
import SandpilePercolationBall.Percolation.PatternTest
import SandpilePercolationBall.Percolation.DensityTail

/-!
# The density tail from the good-cube estimate

This file proves the density tail `DensityTail d p` from the good-cube estimate
`GoodCubeEstimate d p` in dimension `d ≥ 2` (`densityTail_of_goodCube`).

Fix a triadic cube `□ = □_m(z)` with `3^{dm}` sites, put `k = ⌊m/2⌋`, `L = 3^k = 2ℓ + 1` and
`M = 3^{m-k}`, so that `L M = 3^m`. Replace the membership `x ∈ C∞` by the local label `Y_x` of
`x` at the cube of center `x` and size `ℓ` (`selfLabelIndicator`):
* every site of `C∞` is labelled, and a site is labelled without being in `C∞` with probability
  at most `ε = A exp(-ℓ / A)` (`exists_measure_localLabel_notMem_le`); hence `|C∞ ∩ □| = ∑ Y_x`
  outside an event of probability at most `3^{dm} ε`, and `|𝔼 Y_x - θ(p)| ≤ ε`;
* `Y_x` only depends on the bonds near `x` at distance `ℓ`. Split `□` into the `L^d` classes of
  `M^d` sites `blockSite z n L a b`, `a` fixed; two sites of one class are at sup-distance at
  least `L > 2ℓ`, so the labels of one class are independent, and Hoeffding's inequality bounds
  the deviation of their sum by `δ M^d / 2` outside an event of probability
  `2 exp(-2 (δ M^d / 2)² / M^d)`.
If `2ε ≤ δ`, the density of `C∞` in `□` is then within `δ/2 + ε ≤ δ` of `θ(p)`. Otherwise the
probability is at most `1 ≤ 2ε / δ`. With `δ = 3^{-(m+1)/4}` the three error terms are at most
`K exp(-3^k / K)`, and `3^{m/2} ≤ 2 · 3^k`.

## Main statements

* `measureReal_lt_abs_clusterDensity_sub_le`: the bound for one triadic cube.
* `densityTail_of_goodCube`: the density tail.
-/

open MeasureTheory ProbabilityTheory Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Labels of sites at their own cube -/

/-- The indicator that the site `x` is labelled at the cube of center `x` and size `ℓ`. -/
noncomputable def selfLabelIndicator (ℓ : ℕ) (x : Site d) : Config d → ℝ :=
  {ω | localLabel ω x ℓ x}.indicator 1

/-- The event that `x` is labelled at the cube of center `x` and size `ℓ` is measurable. -/
lemma measurableSet_localLabel_self (ℓ : ℕ) (x : Site d) :
    MeasurableSet {ω : Config d | localLabel ω x ℓ x} :=
  measurableSet_of_local (finite_bondsNear_natCast x ℓ) fun _ _ h => localLabel_congr h x

/-- **Locality.** The label of `x` at its own cube of size `ℓ` only depends on the bonds near `x`
at distance `ℓ`. -/
lemma dependsOn_selfLabelIndicator (ℓ : ℕ) (x : Site d) :
    DependsOn (selfLabelIndicator ℓ x) (bondsNear x ℓ) := fun ω ω' h => by
  have hiff : localLabel ω x ℓ x ↔ localLabel ω' x ℓ x := localLabel_congr h x
  by_cases hl : localLabel ω x ℓ x
  · rw [selfLabelIndicator, Set.indicator_of_mem (show ω ∈ {ω | localLabel ω x ℓ x} from hl),
      Set.indicator_of_mem (show ω' ∈ {ω | localLabel ω x ℓ x} from hiff.1 hl)]
    rfl
  · rw [selfLabelIndicator, Set.indicator_of_notMem (show ω ∉ {ω | localLabel ω x ℓ x} from hl),
      Set.indicator_of_notMem (show ω' ∉ {ω | localLabel ω x ℓ x} from fun h' => hl (hiff.2 h'))]

/-- The label indicator takes values in `[0, 1]`. -/
lemma selfLabelIndicator_mem_Icc (ℓ : ℕ) (x : Site d) (ω : Config d) :
    selfLabelIndicator ℓ x ω ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [selfLabelIndicator, Set.indicator_apply]
  split_ifs <;> simp

/-- Outside the event that `x` is labelled without being in `C∞`, the label of `x` is the
membership of `x` in `C∞`. -/
lemma selfLabelIndicator_eq_indicator {ℓ : ℕ} {x : Site d} {ω : Config d}
    (h : ¬ (localLabel ω x ℓ x ∧ x ∉ infiniteCluster ω)) :
    selfLabelIndicator ℓ x ω = (infiniteCluster ω).indicator 1 x := by
  by_cases hx : x ∈ infiniteCluster ω
  · rw [selfLabelIndicator, Set.indicator_of_mem hx,
      Set.indicator_of_mem (show ω ∈ {ω | localLabel ω x ℓ x} from
        localLabel_of_mem_infiniteCluster hx)]
    rfl
  · rw [selfLabelIndicator, Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (show ω ∉ {ω | localLabel ω x ℓ x} from fun hl => h ⟨hl, hx⟩)]

/-- The expectation of the label of `x` is within `ε` of `θ(p)` when `x` is labelled without
being in `C∞` with probability at most `ε`. -/
lemma abs_integral_selfLabelIndicator_sub_le (p : unitInterval) {ℓ : ℕ} {x : Site d} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : percolation d p {ω | localLabel ω x ℓ x ∧ x ∉ infiniteCluster ω} ≤ ENNReal.ofReal ε) :
    |∫ ω, selfLabelIndicator ℓ x ω ∂(percolation d p) - percolationProbability d p| ≤ ε := by
  set μ := percolation d p
  have hint : ∫ ω, selfLabelIndicator ℓ x ω ∂μ = μ.real {ω | localLabel ω x ℓ x} :=
    integral_indicator_one (measurableSet_localLabel_self ℓ x)
  rw [hint, ← measureReal_mem_infiniteCluster p x]
  have h₁ : μ.real {ω | x ∈ infiniteCluster ω} ≤ μ.real {ω | localLabel ω x ℓ x} :=
    measureReal_mono fun ω hω => localLabel_of_mem_infiniteCluster hω
  have hsub : {ω | localLabel ω x ℓ x} ⊆
      {ω | x ∈ infiniteCluster ω} ∪ {ω | localLabel ω x ℓ x ∧ x ∉ infiniteCluster ω} := by
    intro ω hl
    by_cases hx : x ∈ infiniteCluster ω
    · exact Or.inl hx
    · exact Or.inr ⟨hl, hx⟩
  have h₂ := (measureReal_mono hsub).trans (measureReal_union_le (μ := μ) _ _)
  have h₃ : μ.real {ω | localLabel ω x ℓ x ∧ x ∉ infiniteCluster ω} ≤ ε :=
    ENNReal.toReal_le_of_le_ofReal hε h
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ### One triadic cube -/

/-- **Density deviation in one triadic cube.** Let `2n + 1 = L M = 3^m` and `2ℓ < L`, and suppose
that every site `x` is labelled at the cube of center `x` and size `ℓ` without being in `C∞` with
probability at most `ε`. Then for `δ > 0` the density of `C∞` in `□_m(z)` is further than `δ`
from `θ(p)` with probability at most
`3^{dm} ε + L^d · 2 exp(-2 (δ M^d / 2)² / M^d) + 2 ε / δ`. -/
theorem measureReal_lt_abs_clusterDensity_sub_le (p : unitInterval) {m n L M ℓ : ℕ}
    (hn : 2 * n + 1 = 3 ^ m) (hLM : L * M = 3 ^ m) (hℓ : 2 * ℓ < L) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hlab : ∀ x : Site d,
      percolation d p {ω | localLabel ω x ℓ x ∧ x ∉ infiniteCluster ω} ≤ ENNReal.ofReal ε)
    (z : Site d) :
    (percolation d p).real {ω | δ < |clusterDensity ω m z - percolationProbability d p|} ≤
      (3 : ℝ) ^ (d * m) * ε +
        (L : ℝ) ^ d * (2 * Real.exp (-2 * (δ / 2 * (M : ℝ) ^ d) ^ 2 / (M : ℝ) ^ d)) +
        2 * ε / δ := by
  classical
  set μ := percolation d p
  set θ := percolationProbability d p
  set T := Real.exp (-2 * (δ / 2 * (M : ℝ) ^ d) ^ 2 / (M : ℝ) ^ d)
  have hT : 0 ≤ T := (Real.exp_pos _).le
  have hN0 : (0 : ℝ) < 3 ^ (d * m) := by positivity
  have h2εδ : 0 ≤ 2 * ε / δ := by positivity
  have hLT : 0 ≤ (L : ℝ) ^ d * (2 * T) := by positivity
  by_cases hεδ : 2 * ε ≤ δ
  swap
  · have h1 : μ.real {ω | δ < |clusterDensity ω m z - θ|} ≤ 1 := measureReal_le_one
    have h2 : 1 ≤ 2 * ε / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have h3 : 0 ≤ (3 : ℝ) ^ (d * m) * ε := mul_nonneg hN0.le hε
    linarith
  -- the parameters of the decomposition
  have hcardα : ((Fintype.card (Fin d → Fin L) : ℕ) : ℝ) = (L : ℝ) ^ d := by simp
  have hcardβ : ((Fintype.card (Fin d → Fin M) : ℕ) : ℝ) = (M : ℝ) ^ d := by simp
  have hN : (3 : ℝ) ^ (d * m) = (L : ℝ) ^ d * (M : ℝ) ^ d := by
    have hLM' : (L : ℝ) * M = 3 ^ m := by exact_mod_cast hLM
    rw [← mul_pow, hLM', ← pow_mul, mul_comm]
  set Y : (Fin d → Fin L) → (Fin d → Fin M) → Config d → ℝ :=
    fun a b => selfLabelIndicator ℓ (blockSite z n L a b)
  set EY : (Fin d → Fin L) → (Fin d → Fin M) → ℝ := fun a b => ∫ ω, Y a b ω ∂μ
  set G : (Fin d → Fin L) × (Fin d → Fin M) → Set (Config d) := fun ab =>
    {ω | localLabel ω (blockSite z n L ab.1 ab.2) ℓ (blockSite z n L ab.1 ab.2) ∧
      blockSite z n L ab.1 ab.2 ∉ infiniteCluster ω}
  set H : (Fin d → Fin L) → Set (Config d) := fun a =>
    {ω | δ / 2 * (M : ℝ) ^ d ≤ |∑ b, (Y a b ω - EY a b)|}
  have hG : ∀ ab, μ.real (G ab) ≤ ε := fun ab => ENNReal.toReal_le_of_le_ofReal hε (hlab _)
  have hH : ∀ a, μ.real (H a) ≤ 2 * T := fun a => by
    have h := measureReal_le_abs_sum_sub_integral_le p (F := Y a)
      (S := fun b => bondsNear (blockSite z n L a b) ℓ) (fun b => finite_bondsNear_natCast _ _)
      (fun b => dependsOn_selfLabelIndicator ℓ _)
      (fun b b' hbb => disjoint_bondsNear_blockSite hℓ z a hbb)
      (fun b ω => selfLabelIndicator_mem_Icc ℓ _ ω) univ (ε := δ / 2 * (M : ℝ) ^ d)
      (by positivity)
    rw [card_univ, hcardβ] at h
    exact h
  -- outside the bad events, the density is close to `θ`
  have hsub : {ω | δ < |clusterDensity ω m z - θ|} ⊆
      (⋃ ab ∈ (univ : Finset _), G ab) ∪ ⋃ a ∈ (univ : Finset _), H a := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨hG', hH'⟩ := hcon
    have hY : ∀ a b, Y a b ω = (infiniteCluster ω).indicator 1 (blockSite z n L a b) :=
      fun a b => selfLabelIndicator_eq_indicator (hG' (a, b) (mem_univ _))
    have hcd : clusterDensity ω m z = (∑ a, ∑ b, Y a b ω) / (3 : ℝ) ^ (d * m) := by
      rw [clusterDensity, ncard_inter_triadicCube_eq_sum_blockSite hn hLM,
        Fintype.sum_prod_type]
      simp only [hY]
    have hdev : ∀ a, |∑ b, (Y a b ω - EY a b)| ≤ δ / 2 * (M : ℝ) ^ d := fun a =>
      (not_le.1 (hH' a (mem_univ a))).le
    have hbias : ∀ a b, |EY a b - θ| ≤ ε := fun a b =>
      abs_integral_selfLabelIndicator_sub_le p hε (hlab _)
    have hsplit : ∑ a, ∑ b, (Y a b ω - EY a b) + ∑ a, ∑ b, (EY a b - θ) =
        ∑ a, ∑ b, Y a b ω - (3 : ℝ) ^ (d * m) * θ := by
      rw [← sum_add_distrib]
      simp only [sub_add_sub_cancel, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul, hcardα, hcardβ, hN]
      ring
    have hb1 : |∑ a, ∑ b, (Y a b ω - EY a b)| ≤ (L : ℝ) ^ d * (δ / 2 * (M : ℝ) ^ d) := by
      calc _ ≤ ∑ a, |∑ b, (Y a b ω - EY a b)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin d → Fin L, δ / 2 * (M : ℝ) ^ d := sum_le_sum fun a _ => hdev a
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hcardα]
    have hb2 : |∑ a, ∑ b, (EY a b - θ)| ≤ (L : ℝ) ^ d * ((M : ℝ) ^ d * ε) := by
      calc _ ≤ ∑ a, |∑ b, (EY a b - θ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |EY a b - θ| := sum_le_sum fun a _ => abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin d → Fin L, ∑ _b : Fin d → Fin M, ε :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => hbias a b
        _ = _ := by
          rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul, hcardα,
            hcardβ]
    have hclose : |clusterDensity ω m z - θ| ≤ δ := by
      have hcd' : clusterDensity ω m z - θ =
          (∑ a, ∑ b, Y a b ω - (3 : ℝ) ^ (d * m) * θ) / (3 : ℝ) ^ (d * m) := by
        rw [hcd]
        field_simp
      rw [hcd', abs_div, abs_of_pos hN0, div_le_iff₀ hN0, ← hsplit]
      calc _ ≤ |∑ a, ∑ b, (Y a b ω - EY a b)| + |∑ a, ∑ b, (EY a b - θ)| := abs_add_le _ _
        _ ≤ (L : ℝ) ^ d * (δ / 2 * (M : ℝ) ^ d) + (L : ℝ) ^ d * ((M : ℝ) ^ d * ε) :=
          add_le_add hb1 hb2
        _ = (L : ℝ) ^ d * (M : ℝ) ^ d * (δ / 2 + ε) := by ring
        _ ≤ (L : ℝ) ^ d * (M : ℝ) ^ d * δ :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = δ * (3 : ℝ) ^ (d * m) := by rw [hN]; ring
    exact (not_lt.2 hclose) hω
  calc μ.real {ω | δ < |clusterDensity ω m z - θ|}
      ≤ μ.real ((⋃ ab ∈ (univ : Finset _), G ab) ∪ ⋃ a ∈ (univ : Finset _), H a) :=
        measureReal_mono hsub
    _ ≤ μ.real (⋃ ab ∈ (univ : Finset _), G ab) + μ.real (⋃ a ∈ (univ : Finset _), H a) :=
        measureReal_union_le _ _
    _ ≤ ∑ ab, μ.real (G ab) + ∑ a, μ.real (H a) :=
        add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _ab : (Fin d → Fin L) × (Fin d → Fin M), ε + ∑ _a : Fin d → Fin L, 2 * T :=
        add_le_add (sum_le_sum fun ab _ => hG ab) (sum_le_sum fun a _ => hH a)
    _ = (3 : ℝ) ^ (d * m) * ε + (L : ℝ) ^ d * (2 * T) := by
        rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_prod, nsmul_eq_mul,
          nsmul_eq_mul, Nat.cast_mul, hcardα, hcardβ, hN]
    _ ≤ _ := le_add_of_nonneg_right h2εδ

/-! ### The density tail -/

/-- **The density tail from the good-cube estimate.** In dimension `d ≥ 2`, the good-cube
estimate of Penrose and Pisztora implies the density tail: the density of the infinite cluster
in a triadic cube of size `3^m` is further than `3^{-(m+1)/4}` from `θ(p)` with probability at
most `A exp(-3^{m/2} / A)`. -/
theorem densityTail_of_goodCube (hd : 2 ≤ d) {p : unitInterval}
    (hgood : GoodCubeEstimate d p) : DensityTail d p := by
  obtain ⟨A, hA, hlab0⟩ := exists_measure_localLabel_notMem_le hgood
  have hlab : ∀ (ℓ : ℕ) (x : Site d),
      percolation d p {ω | localLabel ω x ℓ x ∧ x ∉ infiniteCluster ω} ≤
        ENNReal.ofReal (A * Real.exp (-(ℓ : ℝ) / A)) := by
    intro ℓ x
    have hsub : {ω | localLabel ω x ℓ x ∧ x ∉ infiniteCluster ω} ⊆
        {ω | ∃ y ∈ latticeCube x 0, localLabel ω x ℓ y ∧ y ∉ infiniteCluster ω} :=
      fun ω hω => ⟨x, center_mem_latticeCube x 0, hω⟩
    refine (measure_mono hsub).trans ?_
    simpa only [Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul, sub_zero] using hlab0 x 0 ℓ
  obtain ⟨K, hK, hnum⟩ := exists_densityTail_numeric hd hA
  refine ⟨2 * K, 1 / 2, by positivity, by norm_num, fun m z _ => ?_⟩
  set k := m / 2 with hk
  obtain ⟨ℓ, hℓ⟩ : Odd (3 ^ k) := Odd.pow (by decide)
  obtain ⟨n, hn⟩ : Odd (3 ^ m) := Odd.pow (by decide)
  have hLM : 3 ^ k * 3 ^ (m - k) = 3 ^ m := by
    rw [← pow_add]
    congr 1
    omega
  set δ : ℝ := ((3 : ℝ) ^ (m + 1)) ^ (-(1 / 4 : ℝ))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hbound := measureReal_lt_abs_clusterDensity_sub_le p hn.symm hLM (by omega)
    (ε := A * Real.exp (-(ℓ : ℝ) / A)) (by positivity) hδ (hlab ℓ) z
  set u : ℝ := ((3 ^ k : ℕ) : ℝ)
  have hu : u = (3 : ℝ) ^ k := by push_cast [u]; rfl
  have hu1 : 1 ≤ u := by rw [hu]; exact one_le_pow₀ (by norm_num)
  have hℓu : 2 * (ℓ : ℝ) + 1 = u := by
    simp only [u, hℓ]
    push_cast
    ring
  have hm : m ≤ 2 * k + 1 := by omega
  have hkm : k ≤ m - k := by omega
  have hNle : (3 : ℝ) ^ (d * m) ≤ 3 ^ d * u ^ (2 * d) := by
    rw [hu, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    calc d * m ≤ d * (2 * k + 1) := Nat.mul_le_mul_left d hm
      _ = d + k * (2 * d) := by ring
  have hXle : (3 : ℝ) ^ (m + 1) ≤ 9 * u ^ 2 := by
    rw [hu, ← pow_mul, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hPle : u ^ 2 ≤ (((3 ^ (m - k) : ℕ) : ℝ)) ^ d := by
    rw [hu, ← pow_mul]
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hkm hd)
  have hmain := hnum u ℓ ((3 : ℝ) ^ (d * m)) ((3 : ℝ) ^ (m + 1)) (((3 ^ (m - k) : ℕ) : ℝ) ^ d)
    hu1 hℓu (by positivity) hNle (one_le_pow₀ (by norm_num)) hXle hPle
  -- `3^{m/2} ≤ 2u`
  have hsqrt : (3 : ℝ) ^ (1 / 2 * (m : ℝ)) ≤ 2 * u := by
    have h₁ : ((3 : ℝ) ^ (1 / 2 * (m : ℝ))) ^ 2 = 3 ^ m := by
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have h₂ : (3 : ℝ) ^ m ≤ (2 * u) ^ 2 := by
      have h₃ : (3 : ℝ) ^ m ≤ 3 * u ^ 2 := by
        rw [hu, ← pow_mul, show (3 : ℝ) * 3 ^ (k * 2) = 3 ^ (k * 2 + 1) by ring]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    rw [← h₁] at h₂
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h₂
  have hfinal : K * Real.exp (-u / K) ≤
      2 * K * Real.exp (-((3 : ℝ) ^ (1 / 2 * (m : ℝ))) / (2 * K)) := by
    have hexp : Real.exp (-u / K) ≤ Real.exp (-((3 : ℝ) ^ (1 / 2 * (m : ℝ))) / (2 * K)) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hK]
      nlinarith
    exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
  calc percolation d p {ω | δ < |clusterDensity ω m z - percolationProbability d p|}
      = ENNReal.ofReal ((percolation d p).real
          {ω | δ < |clusterDensity ω m z - percolationProbability d p|}) :=
        (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((hbound.trans hmain).trans hfinal)

end SandpileBall
