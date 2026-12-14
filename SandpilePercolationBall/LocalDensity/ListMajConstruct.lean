import SandpilePercolationBall.LocalDensity.ListCatchParts
import SandpilePercolationBall.LocalDensity.MajorantFourier
import SandpilePercolationBall.LocalDensity.Recurrent

/-!
# The majorants of a list

Section 7 of the source (S2 of the blueprint). On a configuration `ω₀`, the majorant of the centre
`z` is the trigonometric polynomial `p_z` of `Majorant.lean` with `N = N(m, d)`: its frequencies
are `0` and the extensions by zero of the frequencies `𝒢_z` of `MajorantFourier.lean`, its constant
coefficient is `2 μ_z(B_z(η / 2))`, and the fixed part of its phase is `θ_z = t τ_z`, with `τ_z` the
local torsion function of `z`.

## Main definitions

* `listMajorant`: the majorants of a list on `ω₀`.

## Main statements

* `listMajorant_coeff_zero`, `listMajorant_sum_norm_le`: the constant coefficients lie in
  `[0, 2 q]`, and the coefficients sum to at most `J` in modulus.
* `listMajorant_freq_support`, `listMajorant_freq_sum`, `listMajorant_freq_abs_le`,
  `listMajorant_freq_notMem`: the frequencies are neutral poles on `S_z` with entries at most
  `N(m, d)`, outside the local lattice when nonzero.
* `listMajorant_sum_eq_majorant`: on the local group, the majorant is the trigonometric
  polynomial.
-/

open MeasureTheory Complex Finset UnitAddTorus
open scoped Real

namespace SandpileBall

variable {d : ℕ}

open Classical in
/-- **The majorants of a list** on `ω₀`. At the centre `z`, the frequencies are `0` and the
extensions by zero of the frequencies `𝒢_z` of `p_z`, with `N = N(m, d)`; the constant coefficient
is `2 μ_z(B_z(η / 2))`, the others are those of `p_z`; the fixed part of the phase is `t τ_z`. -/
noncomputable def listMajorant (Γ : ListEnv d) (Θ : ListData d) (ω₀ : Config d) :
    ListMajorant d where
  freq z := insert 0 ((majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m)).image
    (extendByZero (cubeSites ω₀ z (Θ.m + 1))))
  coeff z g := if g = 0 then
      ((2 * (localHaar ω₀ z Θ.m Γ.A).real (testEvent ω₀ z Θ.m Θ.lam (Θ.η / 2)) : ℝ) : ℂ)
    else majorantCoeff ω₀ z Θ.m Γ.A (majorantDegree d Θ.m) Θ.lam Θ.η fun x => g x
  offset z x := Θ.t * localTorsion ω₀ Γ.A Θ.m z x

variable {Γ : ListEnv d} {Θ : ListData d} {ω₀ : Config d} {z : Site d} {g : Site d → ℤ}

/-- The frequencies of the majorant at `z` are `0` and the extensions by zero of `𝒢_z`. -/
theorem mem_listMajorant_freq :
    g ∈ (listMajorant Γ Θ ω₀).freq z ↔ g = 0 ∨
      ∃ g' ∈ majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m),
        extendByZero (cubeSites ω₀ z (Θ.m + 1)) g' = g := by
  simp only [listMajorant, Finset.mem_insert, Finset.mem_image]

theorem listMajorant_zero_mem (Γ : ListEnv d) (Θ : ListData d) (ω₀ : Config d) (z : Site d) :
    (0 : Site d → ℤ) ∈ (listMajorant Γ Θ ω₀).freq z :=
  mem_listMajorant_freq.2 (Or.inl rfl)

private theorem extendByZero_restrict (D : Finset (Site d)) (g' : D → ℤ) :
    (fun x : D => extendByZero D g' x) = g' :=
  funext fun x => extendByZero_of_mem g' x.2

private theorem extendByZero_injective (D : Finset (Site d)) :
    Function.Injective (extendByZero D) := fun g₁ g₂ h => by
  rw [← extendByZero_restrict D g₁, ← extendByZero_restrict D g₂, h]

private theorem extendByZero_ne_zero (D : Finset (Site d)) {g' : D → ℤ} (h : g' ≠ 0) :
    extendByZero D g' ≠ 0 := fun h0 => h (by
  rw [← extendByZero_restrict D g', h0]
  rfl)

private theorem ne_zero_of_mem_majorantFreq {g' : cubeSites ω₀ z (Θ.m + 1) → ℤ}
    (h : g' ∈ majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m)) : g' ≠ 0 := fun h0 =>
  (mem_majorantFreq.1 h).2.2 (h0 ▸ (localLattice ω₀ z Θ.m Γ.A).zero_mem)

private theorem listMajorant_coeff_extend {g' : cubeSites ω₀ z (Θ.m + 1) → ℤ}
    (h : g' ∈ majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m)) :
    (listMajorant Γ Θ ω₀).coeff z (extendByZero (cubeSites ω₀ z (Θ.m + 1)) g') =
      majorantCoeff ω₀ z Θ.m Γ.A (majorantDegree d Θ.m) Θ.lam Θ.η g' := by
  have hne := extendByZero_ne_zero _ (ne_zero_of_mem_majorantFreq h)
  simp only [listMajorant, hne, ↓reduceIte, extendByZero_restrict]

open Classical in
private theorem zero_notMem_image :
    (0 : Site d → ℤ) ∉ (majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m)).image
      (extendByZero (cubeSites ω₀ z (Θ.m + 1))) := by
  intro h
  obtain ⟨g', hg', h0⟩ := Finset.mem_image.1 h
  exact extendByZero_ne_zero _ (ne_zero_of_mem_majorantFreq hg') h0

/-- The constant coefficient `2 μ_z(B_z(η / 2))` lies in `[0, 2 q]` when
`μ_z(B_z(η / 2)) ≤ q`. -/
theorem listMajorant_coeff_zero (hq : 0 ≤ Θ.q)
    (h : localHaar ω₀ z Θ.m Γ.A (testEvent ω₀ z Θ.m Θ.lam (Θ.η / 2)) ≤ ENNReal.ofReal Θ.q) :
    ∃ r : ℝ, (listMajorant Γ Θ ω₀).coeff z 0 = r ∧ 0 ≤ r ∧ r ≤ 2 * Θ.q := by
  refine ⟨2 * (localHaar ω₀ z Θ.m Γ.A).real (testEvent ω₀ z Θ.m Θ.lam (Θ.η / 2)), ?_,
    mul_nonneg zero_le_two measureReal_nonneg, ?_⟩
  · simp only [listMajorant, ↓reduceIte]
  · have : (localHaar ω₀ z Θ.m Γ.A).real (testEvent ω₀ z Θ.m Θ.lam (Θ.η / 2)) ≤ Θ.q :=
      ENNReal.toReal_le_of_le_ofReal hq h
    linarith

/-- The coefficients of the majorant at `z` sum to at most `J = 2 + 2 (2N + 1)^{(2m+3)^d}` in
modulus. -/
theorem listMajorant_sum_norm_le (Γ : ListEnv d) (Θ : ListData d) (ω₀ : Config d) (z : Site d) :
    ∑ g ∈ (listMajorant Γ Θ ω₀).freq z, ‖(listMajorant Γ Θ ω₀).coeff z g‖ ≤ listJ d Θ.m := by
  classical
  have hfreq : (listMajorant Γ Θ ω₀).freq z = insert 0
      ((majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m)).image
        (extendByZero (cubeSites ω₀ z (Θ.m + 1)))) := rfl
  rw [hfreq, Finset.sum_insert zero_notMem_image,
    Finset.sum_image fun _ _ _ _ h => extendByZero_injective _ h]
  have h0 : ‖(listMajorant Γ Θ ω₀).coeff z 0‖ ≤ 2 := by
    simp only [listMajorant, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg zero_le_two measureReal_nonneg)]
    have := measureReal_le_one (μ := localHaar ω₀ z Θ.m Γ.A)
      (s := testEvent ω₀ z Θ.m Θ.lam (Θ.η / 2))
    linarith
  have h1 : ∑ g' ∈ majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m),
      ‖(listMajorant Γ Θ ω₀).coeff z (extendByZero (cubeSites ω₀ z (Θ.m + 1)) g')‖ ≤
        2 * (2 * (majorantDegree d Θ.m : ℝ) + 1) ^ (2 * Θ.m + 3) ^ d := by
    rw [Finset.sum_congr rfl fun g' hg' => by rw [listMajorant_coeff_extend hg']]
    exact (sum_norm_majorantCoeff_le ω₀ z Θ.m Γ.A (majorantDegree d Θ.m) Θ.lam Θ.η).trans
      (two_div_integral_cosKernel_localHaar_le ω₀ z Θ.m Γ.A (majorantDegree d Θ.m))
  unfold listJ
  linarith

/-- The frequencies at `z` are supported on `S_z = V ∩ Q_{m+1}(z)`. -/
theorem listMajorant_freq_support (hg : g ∈ (listMajorant Γ Θ ω₀).freq z) {x : Site d}
    (hx : g x ≠ 0) : x ∈ cubeSites ω₀ z (Θ.m + 1) := by
  rcases mem_listMajorant_freq.1 hg with rfl | ⟨g', _, rfl⟩
  · exact absurd rfl hx
  · by_contra hx'
    exact hx (extendByZero_of_notMem g' hx')

/-- The frequencies at `z` are neutral on `S_z`. -/
theorem listMajorant_freq_sum (hg : g ∈ (listMajorant Γ Θ ω₀).freq z) :
    ∑ x ∈ cubeSites ω₀ z (Θ.m + 1), g x = 0 := by
  rcases mem_listMajorant_freq.1 hg with rfl | ⟨g', hg', rfl⟩
  · simp
  · rw [← Finset.sum_coe_sort, Finset.sum_congr rfl fun x _ => extendByZero_of_mem g' x.2]
    exact (mem_majorantFreq.1 hg').2.1

/-- The entries of the frequencies are at most `N(m, d)`. -/
theorem listMajorant_freq_abs_le (hg : g ∈ (listMajorant Γ Θ ω₀).freq z) (x : Site d) :
    |g x| ≤ majorantDegree d Θ.m := by
  rcases mem_listMajorant_freq.1 hg with rfl | ⟨g', hg', rfl⟩
  · simp
  · by_cases hx : x ∈ cubeSites ω₀ z (Θ.m + 1)
    · rw [extendByZero_of_mem g' hx]
      exact (mem_majorantFreq.1 hg').1 _
    · rw [extendByZero_of_notMem g' hx]
      simp

/-- The restriction to `S_z` of a nonzero frequency lies outside the local lattice. -/
theorem listMajorant_freq_notMem (hg : g ∈ (listMajorant Γ Θ ω₀).freq z) (hne : g ≠ 0) :
    (fun x : cubeSites ω₀ z (Θ.m + 1) => g x) ∉ localLattice ω₀ z Θ.m Γ.A := by
  rcases mem_listMajorant_freq.1 hg with rfl | ⟨g', hg', rfl⟩
  · exact absurd rfl hne
  · rw [extendByZero_restrict]
    exact (mem_majorantFreq.1 hg').2.2

/-- **The majorant as a trigonometric polynomial.** If the phase `r` lies in the local group and
`χ g = e(⟨g, r⟩)` for every frequency `g` at `z`, then `∑_g c_g χ g = p_z(r)`. -/
theorem listMajorant_sum_eq_majorant {r : cubeSites ω₀ z (Θ.m + 1) → UnitAddCircle}
    (hr : r ∈ torusAnnihilator (localLattice ω₀ z Θ.m Γ.A)) {χ : (Site d → ℤ) → ℂ}
    (hχ : ∀ g ∈ (listMajorant Γ Θ ω₀).freq z,
      χ g = mFourier (fun x : cubeSites ω₀ z (Θ.m + 1) => g x) r) :
    ∑ g ∈ (listMajorant Γ Θ ω₀).freq z, (listMajorant Γ Θ ω₀).coeff z g * χ g =
      (majorant ω₀ z Θ.m Γ.A (majorantDegree d Θ.m) Θ.lam Θ.η r : ℂ) := by
  classical
  have hfreq : (listMajorant Γ Θ ω₀).freq z = insert 0
      ((majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m)).image
        (extendByZero (cubeSites ω₀ z (Θ.m + 1)))) := rfl
  rw [hfreq, Finset.sum_insert zero_notMem_image,
    Finset.sum_image fun _ _ _ _ h => extendByZero_injective _ h,
    majorant_eq_trigPoly hr]
  have h0 : χ 0 = 1 := by
    rw [hχ 0 (listMajorant_zero_mem Γ Θ ω₀ z)]
    have : (fun x : cubeSites ω₀ z (Θ.m + 1) => (0 : Site d → ℤ) x) = 0 := rfl
    rw [this, mFourier_zero]
    rfl
  have h1 : ∀ g' ∈ majorantFreq ω₀ z Θ.m Γ.A (majorantDegree d Θ.m),
      (listMajorant Γ Θ ω₀).coeff z (extendByZero (cubeSites ω₀ z (Θ.m + 1)) g') *
        χ (extendByZero (cubeSites ω₀ z (Θ.m + 1)) g') =
      majorantCoeff ω₀ z Θ.m Γ.A (majorantDegree d Θ.m) Θ.lam Θ.η g' * mFourier g' r := by
    intro g' hg'
    rw [listMajorant_coeff_extend hg', hχ _ (mem_listMajorant_freq.2 (Or.inr ⟨g', hg', rfl⟩)),
      extendByZero_restrict]
  rw [Finset.sum_congr rfl h1, h0, mul_one]
  simp only [listMajorant, ↓reduceIte]

end SandpileBall
