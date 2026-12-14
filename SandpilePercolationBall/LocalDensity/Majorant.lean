import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import SandpilePercolationBall.LocalDensity.InterfacePairing
import SandpilePercolationBall.LocalDensity.MajorantMeasurable
import SandpilePercolationBall.LocalDensity.PhaseShift
import SandpilePercolationBall.Probability.CosKernel

/-!
# The trigonometric majorant of a test event

Fix a centre `z`, let `S_z = cubeSites ω z (m + 1)`, let `𝒯_z` be the local group, the
annihilator of `localLattice ω z m A` in `𝕋^{S_z}`, and `μ_z = localHaar ω z m A` its Haar
probability measure. The indicator of the test event `B_z(η) = testEvent ω z m lam η` is bounded
by the nonnegative function (display `(poly)`)
```
  1_{B_z(η)}(r) ≤ p_z(r) = (2 / Z) ∫_0^1 ∫ 1_{B_z(η/2)}(r + c 𝟙 + h) K_N(h) dμ_z(h) dc,
```
where `K_N(h) = ∏_x cos^{2N}(π h_x)` and `Z = ∫ K_N dμ_z`. On `𝒯_z`, `p_z` is a trigonometric
polynomial with mean `2 μ_z(B_z(η / 2))` (see `MajorantFourier.lean`).

* **Neutrality.** Every representable charge has total sum zero: if `f = L w` with `w` finitely
  supported, then `∑ f = ∑ w · L 𝟙 = 0`. Hence every constant phase `c 𝟙` lies in `𝒯_z`.
* **Stability under small translations.** If `r ∈ B_z(η)`, `c ∈ [0, 1]` and `h ∈ 𝒯_z` has all
  its coordinates within `1 / (8 d)` of `0`, then `r + c 𝟙 + h ∈ B_z(η / 2)` as soon as
  `η m² ≥ 6`. The translation by `c` moves the phase potential by `c` up to one. The translation
  by `h` moves it by `h̃` up to one, where `|h̃| < 1 / (8 d)` are signed representatives of `h`:
  their Laplacian is an integer of absolute value less than one on `D_m(z)`, hence zero. In
  total the phase potential moves by at most `3 ≤ η m² / 2`.
* **The bound.** At least half of the mass of `K_N` lies on such `h` once
  `cos^{2N}(π / (8 d)) ≤ (2N + 1)^{-(2m+3)^d} / 2`, since `Z ≥ (2N + 1)^{-|S_z|}` and
  `|S_z| ≤ (2m + 3)^d`; hence `1 ≤ p_z(r)` on `B_z(η)`.

## Main definitions

* `majorant ω z m A N lam η`: the majorant `p_z`.

## Main statements

* `sum_eq_zero_of_mem_representableLattice`, `const_mem_torusAnnihilator_localLattice`:
  neutrality, and constant phases in `𝒯_z`.
* `add_const_add_mem_testEvent`: stability of the test events under small translations.
* `eventually_six_le_mul_sq`, `eventually_cos_pow_le_majorant`: the conditions on `m` and `N`.
* `two_div_integral_cosKernel_localHaar_le`: `2 / Z ≤ 2 (2N + 1)^{(2m+3)^d}`.
* `indicator_le_majorant`: the bound `(poly)`.
-/

open MeasureTheory UnitAddTorus Filter
open scoped Real

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Neutrality of representable charges -/

section Neutral

variable {S : Finset (Site d)} {P : Set (Site d)}

/-- **Representable charges are neutral.** If the charge `f` on `S`, extended by zero, is `L w`
for a finitely supported `w`, then `∑_x f x = ∑_y w(y) (L 𝟙)(y) = 0`. -/
theorem sum_eq_zero_of_mem_representableLattice {f : S → ℤ}
    (hf : f ∈ representableLattice ω S P) : ∑ s, f s = 0 := by
  classical
  obtain ⟨w, hwf, -, hw⟩ := hf
  obtain ⟨B, hAB, hB⟩ := exists_finset_superset_openAdj (ω := ω) hwf.toFinset
  have hwA : ∀ y, y ∉ hwf.toFinset → w y = 0 := fun y hy => by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hy
  have hsum : ∑ s : S, (f s : ℝ) = 0 := by
    calc ∑ s : S, (f s : ℝ) = ∑ y ∈ S, (extendByZero S f y : ℝ) := by
          rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl fun s _ => by rw [extendByZero_of_mem f s.2]
      _ = ∑ y ∈ S ∪ B, (extendByZero S f y : ℝ) :=
          Finset.sum_subset Finset.subset_union_left fun y _ hy => by
            rw [extendByZero_of_notMem f hy, Int.cast_zero]
      _ = ∑ y ∈ S ∪ B, laplacian ω w y • (fun _ => (1 : ℝ)) y :=
          Finset.sum_congr rfl fun y _ => by rw [hw y, smul_eq_mul, mul_one]
      _ = ∑ y ∈ S ∪ B, w y • laplacian ω (fun _ => (1 : ℝ)) y :=
          sum_laplacian_smul_eq_sum_smul_laplacian hwA (hAB.trans Finset.subset_union_right)
            (fun x hx y hxy => Finset.subset_union_right (hB x hx y hxy)) _
      _ = 0 := Finset.sum_eq_zero fun y _ => by rw [laplacian_const, smul_zero]
  exact_mod_cast hsum

/-- The charges of the local lattice are neutral. -/
theorem sum_eq_zero_of_mem_localLattice {z : Site d} {m A : ℕ} {f : cubeSites ω z (m + 1) → ℤ}
    (hf : f ∈ localLattice ω z m A) : ∑ s, f s = 0 :=
  sum_eq_zero_of_mem_representableLattice hf

/-- Constant phases lie in the annihilator of the representable charges. -/
theorem const_mem_torusAnnihilator_representableLattice (a : UnitAddCircle) :
    (fun _ : S => a) ∈ torusAnnihilator (representableLattice ω S P) := fun f hf => by
  rw [← Finset.sum_smul, sum_eq_zero_of_mem_representableLattice hf, zero_smul]

/-- **Constant phases lie in the local group `𝒯_z`.** -/
theorem const_mem_torusAnnihilator_localLattice (z : Site d) (m A : ℕ) (a : UnitAddCircle) :
    (fun _ : cubeSites ω z (m + 1) => a) ∈ torusAnnihilator (localLattice ω z m A) :=
  const_mem_torusAnnihilator_representableLattice a

end Neutral

/-! ### Stability of the test events under small translations -/

section Translation

/-- **Stability of the test events under small translations.** Let `A ≥ 1` and
`η m² ≥ 6`. If `r ∈ B_z(η)`, `c ∈ [0, 1]`, and `h` lies in the local group `𝒯_z` with all its
coordinates at distance less than `1 / (8 d)` from `0`, then `r + c 𝟙 + h ∈ B_z(η / 2)`. -/
theorem add_const_add_mem_testEvent {z : Site d} {m A : ℕ} {lam η c : ℝ} (hA : 1 ≤ A)
    (hη : 6 ≤ η * m ^ 2) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {r h : cubeSites ω z (m + 1) → UnitAddCircle} (hr : r ∈ testEvent ω z m lam η)
    (hh : h ∈ torusAnnihilator (localLattice ω z m A)) (hsmall : ∀ x, ‖h x‖ < 1 / (8 * d)) :
    r + (fun _ => (c : UnitAddCircle)) + h ∈ testEvent ω z m lam (η / 2) := by
  obtain ⟨x, hx, hlt⟩ := hr
  have hDS : ∀ y, (y ∈ clusterBall ω z m ∨ y ∈ stencil ω (clusterBall ω z m)) →
      y ∈ cubeSites ω z (m + 1) := fun y hy =>
    hy.elim (fun hy => clusterBall_subset_cubeSites ω z m hy)
      (fun hy => stencil_clusterBall_subset_cubeSites ω z m hy)
  have hxS : x ∈ cubeSites ω z (m + 1) := hDS x (Or.inl hx)
  have hd : (0 : ℝ) < d := by
    have h8 : (0 : ℝ) < 1 / (8 * d) := (norm_nonneg _).trans_lt (hsmall ⟨x, hxS⟩)
    rw [one_div_pos] at h8
    linarith
  have hd₁ : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (by exact_mod_cast hd)
  have h84 : 1 / (8 * (d : ℝ)) ≤ 1 / (4 * d) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h81 : 1 / (8 * (d : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  -- Signed representatives `H` of `h`, extended by zero.
  choose t ht using fun y : cubeSites ω z (m + 1) => exists_coe_eq_and_abs_eq_norm (h y)
  let H : Site d → ℝ := fun y => if hy : y ∈ cubeSites ω z (m + 1) then t ⟨y, hy⟩ else 0
  have hHcoe : ∀ y, (H y : UnitAddCircle) = extendPhase h y := fun y => by
    by_cases hy : y ∈ cubeSites ω z (m + 1)
    · simp only [H, hy, ↓reduceDIte, extendPhase_of_mem _ hy]
      exact (ht ⟨y, hy⟩).1
    · simp only [H, hy, ↓reduceDIte, extendPhase_of_notMem _ hy, AddCircle.coe_zero]
  have hHS : ∀ y (hy : y ∈ cubeSites ω z (m + 1)), |H y| < 1 / (8 * d) := fun y hy => by
    simp only [H, hy, ↓reduceDIte]
    rw [(ht ⟨y, hy⟩).2]
    exact hsmall _
  -- Translation by the constant `c`.
  have h1 := phasePotential_add_const_close (ω := ω) (D := clusterBall ω z m)
    (r := extendPhase r) (r' := extendPhase (r + fun _ => (c : UnitAddCircle))) hc₀ hc₁
    (fun y hy => by
      rw [extendPhase_of_mem _ (hDS y hy), extendPhase_of_mem _ (hDS y hy)]
      rfl) x hx
  -- Translation by `h`, whose signed representatives have integer Laplacian on `D_m(z)`.
  have hLH : ∀ y ∈ clusterBall ω z m, ∃ k : ℤ, laplacian ω H y = k :=
    exists_int_laplacian_of_coe_eq (laplacian_extendPhase_eq_zero_of_localLattice hA hh)
      fun y _ => hHcoe y
  have h2 := phasePotential_add_small_close
    (r := extendPhase (r + fun _ => (c : UnitAddCircle)))
    (r' := extendPhase (r + (fun _ => (c : UnitAddCircle)) + h))
    hLH (fun y hy => (hHS y (hDS y hy)).trans_le h84) (fun y hy => by
      rw [extendPhase_of_mem _ (hDS y hy), extendPhase_of_mem _ (hDS y hy), Pi.add_apply,
        hHcoe y, extendPhase_of_mem _ (hDS y hy)]) x hx
  have hHx : |H x| ≤ 1 := (hHS x hxS).le.trans h81
  refine ⟨x, hx, ?_⟩
  set v₀ := phasePotential ω (clusterBall ω z m) (extendPhase r) x
  set v₁ := phasePotential ω (clusterBall ω z m) (extendPhase (r + fun _ => (c : UnitAddCircle))) x
  set v₂ := phasePotential ω (clusterBall ω z m)
    (extendPhase (r + (fun _ => (c : UnitAddCircle)) + h)) x
  set T := lam * torsion ω (clusterBall ω z m) x
  have h3 : |v₀ - T - (v₂ - T)| ≤ 3 := by
    rw [abs_le] at h2 hHx ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hHx.1, hHx.2]
  have h4 := abs_sub_abs_le_abs_sub (v₀ - T) (v₂ - T)
  linarith

/-- For `η > 0`, the condition `η m² ≥ 6` of `add_const_add_mem_testEvent` holds for all large
`m`. -/
theorem eventually_six_le_mul_sq {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, 6 ≤ η * m ^ 2 := by
  filter_upwards [eventually_ge_atTop ⌈6 / η⌉₊, eventually_ge_atTop 1] with m hm hm1
  have hm' : 6 / η ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h6 : 6 ≤ η * m := by
    rw [div_le_iff₀ hη] at hm'
    linarith
  calc (6 : ℝ) ≤ η * m := h6
    _ ≤ η * m * m := le_mul_of_one_le_right (by positivity) hm1'
    _ = η * m ^ 2 := by ring

end Translation

/-! ### The cosine-power kernel on the local group -/

section Kernel

/-- The cube `V ∩ Q_n(z)` has at most `(2n + 1)^d` sites. -/
theorem card_cubeSites_le (ω : Config d) (z : Site d) (n : ℕ) :
    (cubeSites ω z n).card ≤ (2 * n + 1) ^ d := by
  classical
  rw [← card_siteCubeAt z n]
  exact Finset.card_filter_le _ _

/-- The mass `Z = ∫ K_N dμ_z` of the cosine-power kernel on the local group is positive. -/
theorem integral_cosKernel_localHaar_pos (ω : Config d) (z : Site d) (m A N : ℕ) :
    0 < ∫ h, cosKernel N h ∂localHaar ω z m A :=
  lt_of_lt_of_le (by positivity)
    (integral_cosKernel_haarAnnihilator_ge (Λ := localLattice ω z m A) N)

/-- The normalization of the majorant is bounded uniformly in `ω`:
`2 / Z ≤ 2 (2N + 1)^{(2m+3)^d}`. -/
theorem two_div_integral_cosKernel_localHaar_le (ω : Config d) (z : Site d) (m A N : ℕ) :
    2 / ∫ h, cosKernel N h ∂localHaar ω z m A ≤ 2 * (2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d := by
  have hZ : ((2 * N + 1 : ℝ) ^ Fintype.card (cubeSites ω z (m + 1)))⁻¹ ≤
      ∫ h, cosKernel N h ∂localHaar ω z m A := integral_cosKernel_haarAnnihilator_ge N
  have hcard : Fintype.card (cubeSites ω z (m + 1)) ≤ (2 * m + 3) ^ d := by
    rw [Fintype.card_coe]
    exact card_cubeSites_le ω z (m + 1)
  have hpos : (0 : ℝ) < ((2 * N + 1 : ℝ) ^ Fintype.card (cubeSites ω z (m + 1)))⁻¹ := by
    positivity
  have hle : ((2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d)⁻¹ ≤
      ((2 * N + 1 : ℝ) ^ Fintype.card (cubeSites ω z (m + 1)))⁻¹ :=
    inv_pow_le_inv_pow_of_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hcard
  rw [div_le_iff₀ (hpos.trans_le hZ)]
  calc (2 : ℝ)
      = 2 * (2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d * ((2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d)⁻¹ := by
        field_simp
    _ ≤ 2 * (2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d * ∫ h, cosKernel N h ∂localHaar ω z m A := by
        gcongr
        exact hle.trans hZ

/-- **Choice of the degree.** For `d ≥ 1`, all large `N` satisfy
`cos^{2N}(π / (8 d)) ≤ (2N + 1)^{-(2m+3)^d} / 2`. -/
theorem eventually_cos_pow_le_majorant (hd : 0 < d) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      Real.cos (π / (8 * d)) ^ (2 * N) ≤ ((2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d)⁻¹ / 2 := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have h0 : (0 : ℝ) < 1 / (8 * d) := by positivity
  have h1 : 1 / (8 * (d : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  filter_upwards [eventually_cos_pow_le h0 h1 ((2 * m + 3) ^ d)] with N hN
  rwa [mul_one_div] at hN

end Kernel

/-! ### The majorant -/

section Majorant

/-- The indicator of a set, as a real function, takes values in `[0, 1]`. -/
theorem indicator_one_mem_Icc {X : Type*} (B : Set X) (x : X) :
    0 ≤ B.indicator (1 : X → ℝ) x ∧ B.indicator (1 : X → ℝ) x ≤ 1 := by
  by_cases hx : x ∈ B
  · simp [hx]
  · simp [hx]

variable {S : Type*} [Fintype S]

/-- The integrand of the majorant is jointly measurable in the constant `c` and the
translation `h`. -/
theorem measurable_indicator_add_const_add_mul_cosKernel {B : Set (S → UnitAddCircle)}
    (hB : MeasurableSet B) (N : ℕ) (r : S → UnitAddCircle) :
    Measurable fun p : ℝ × (S → UnitAddCircle) =>
      B.indicator 1 (r + (fun _ => (p.1 : UnitAddCircle)) + p.2) * cosKernel N p.2 :=
  ((measurable_one.indicator hB).comp (by fun_prop : Continuous fun p : ℝ × (S → UnitAddCircle) =>
      r + (fun _ => (p.1 : UnitAddCircle)) + p.2).measurable).mul
    ((continuous_cosKernel N).measurable.comp measurable_snd)

/-- The integrand `h ↦ 1_B(t + h) K_N(h)` of the majorant is integrable. -/
theorem integrable_indicator_add_mul_cosKernel {B : Set (S → UnitAddCircle)}
    (hB : MeasurableSet B) (N : ℕ) (μ : Measure (S → UnitAddCircle)) [IsFiniteMeasure μ]
    (t : S → UnitAddCircle) :
    Integrable (fun h => B.indicator 1 (t + h) * cosKernel N h) μ := by
  refine Integrable.of_bound (((measurable_one.indicator hB).comp
    (measurable_const.add measurable_id)).mul
      (continuous_cosKernel N).measurable).aestronglyMeasurable 1 (ae_of_all _ fun h => ?_)
  obtain ⟨h0, h1⟩ := indicator_one_mem_Icc B (t + h)
  rw [Real.norm_of_nonneg (mul_nonneg h0 (cosKernel_nonneg N h))]
  exact (mul_le_of_le_one_right h0 (cosKernel_le_one N h)).trans h1

end Majorant

variable (ω) in
/-- **The majorant** `p_z` (display `(poly)`): for a phase `r` on `S_z`,
`p_z(r) = (2 / Z) ∫_0^1 ∫ 1_{B_z(η/2)}(r + c 𝟙 + h) K_N(h) dμ_z(h) dc`, where `μ_z` is the Haar
probability measure of the local group, `K_N = cosKernel N` and `Z = ∫ K_N dμ_z`. -/
noncomputable def majorant (z : Site d) (m A N : ℕ) (lam η : ℝ)
    (r : cubeSites ω z (m + 1) → UnitAddCircle) : ℝ :=
  2 / (∫ h, cosKernel N h ∂localHaar ω z m A) *
    ∫ c in Set.Icc (0 : ℝ) 1, ∫ h, (testEvent ω z m lam (η / 2)).indicator 1
      (r + (fun _ => (c : UnitAddCircle)) + h) * cosKernel N h ∂localHaar ω z m A

/-- The majorant is nonnegative. -/
theorem majorant_nonneg (z : Site d) (m A N : ℕ) (lam η : ℝ)
    (r : cubeSites ω z (m + 1) → UnitAddCircle) : 0 ≤ majorant ω z m A N lam η r :=
  mul_nonneg (div_nonneg zero_le_two (integral_cosKernel_localHaar_pos ω z m A N).le)
    (integral_nonneg fun _ => integral_nonneg fun h =>
      mul_nonneg (indicator_one_mem_Icc _ _).1 (cosKernel_nonneg N h))

/-- **The majorant bounds the indicator of the test event** (display `(poly)`). Let
`A ≥ 1`, `η m² ≥ 6`, and let `N` satisfy `cos^{2N}(π / (8 d)) ≤ (2N + 1)^{-(2m+3)^d} / 2`. Then
`1_{B_z(η)} ≤ p_z` on all phases on `S_z`. -/
theorem indicator_le_majorant {z : Site d} {m A N : ℕ} {lam η : ℝ} (hA : 1 ≤ A)
    (hη : 6 ≤ η * m ^ 2)
    (hN : Real.cos (π / (8 * d)) ^ (2 * N) ≤ ((2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d)⁻¹ / 2)
    (r : cubeSites ω z (m + 1) → UnitAddCircle) :
    (testEvent ω z m lam η).indicator 1 r ≤ majorant ω z m A N lam η r := by
  by_cases hr : r ∈ testEvent ω z m lam η
  swap
  · rw [Set.indicator_of_notMem hr]
    exact majorant_nonneg z m A N lam η r
  rw [Set.indicator_of_mem hr, Pi.one_apply]
  set μ := localHaar ω z m A with hμ
  set Z := ∫ h, cosKernel N h ∂μ with hZ_def
  have hZ : 0 < Z := integral_cosKernel_localHaar_pos ω z m A N
  have hB := measurableSet_testEvent ω z m lam (η / 2)
  set F : ℝ → (cubeSites ω z (m + 1) → UnitAddCircle) → ℝ := fun c h =>
    (testEvent ω z m lam (η / 2)).indicator 1 (r + (fun _ => (c : UnitAddCircle)) + h) *
      cosKernel N h with hF
  -- The degree condition, for the actual number of sites of `S_z`.
  have hcard : Fintype.card (cubeSites ω z (m + 1)) ≤ (2 * m + 3) ^ d := by
    rw [Fintype.card_coe]
    exact card_cubeSites_le ω z (m + 1)
  have hN' : Real.cos (π * (1 / (8 * d))) ^ (2 * N) ≤
      ((2 * N + 1 : ℝ) ^ Fintype.card (cubeSites ω z (m + 1)))⁻¹ / 2 := by
    rw [mul_one_div]
    refine hN.trans (div_le_div_of_nonneg_right ?_ zero_le_two)
    exact inv_pow_le_inv_pow_of_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hcard
  have hhalf : Z ≤ 2 * ∫ h in {h | ∀ x, ‖h x‖ < 1 / (8 * d)}, cosKernel N h ∂μ :=
    integral_cosKernel_haarAnnihilator_le_two_mul_setIntegral N (by positivity) hN'
  -- The inner integral is at least `Z / 2` for `c ∈ [0, 1]`.
  have hinner : ∀ c ∈ Set.Icc (0 : ℝ) 1, Z / 2 ≤ ∫ h, F c h ∂μ := by
    intro c hc
    calc Z / 2 ≤ ∫ h in {h | ∀ x, ‖h x‖ < 1 / (8 * d)}, cosKernel N h ∂μ := by linarith
      _ = ∫ h in {h | ∀ x, ‖h x‖ < 1 / (8 * d)}, F c h ∂μ := by
          refine setIntegral_congr_ae (measurableSet_forall_norm_lt _) ?_
          filter_upwards [ae_mem_torusAnnihilator (localLattice ω z m A)] with h hh hE
          change cosKernel N h = (testEvent ω z m lam (η / 2)).indicator 1
            (r + (fun _ => (c : UnitAddCircle)) + h) * cosKernel N h
          rw [Set.indicator_of_mem (add_const_add_mem_testEvent hA hη hc.1 hc.2 hr hh hE),
            Pi.one_apply, one_mul]
      _ ≤ ∫ h, F c h ∂μ := setIntegral_le_integral
          (integrable_indicator_add_mul_cosKernel hB N μ _)
          (ae_of_all _ fun h => mul_nonneg (indicator_one_mem_Icc _ _).1 (cosKernel_nonneg N h))
  -- The inner integral is a bounded measurable function of `c`.
  have hmeas : StronglyMeasurable fun c => ∫ h, F c h ∂μ :=
    StronglyMeasurable.integral_prod_right'
      (measurable_indicator_add_const_add_mul_cosKernel hB N r).stronglyMeasurable
  have hint : IntegrableOn (fun c => ∫ h, F c h ∂μ) (Set.Icc (0 : ℝ) 1) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun c => ?_)
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun h => ?_)).trans ?_
    · obtain ⟨h0, h1⟩ := indicator_one_mem_Icc (testEvent ω z m lam (η / 2))
        (r + (fun _ => (c : UnitAddCircle)) + h)
      rw [hF, Real.norm_of_nonneg (mul_nonneg h0 (cosKernel_nonneg N h))]
      exact (mul_le_of_le_one_right h0 (cosKernel_le_one N h)).trans h1
    · rw [probReal_univ, one_mul]
  have hmono : ∫ _ in Set.Icc (0 : ℝ) 1, Z / 2 ≤ ∫ c in Set.Icc (0 : ℝ) 1, ∫ h, F c h ∂μ :=
    setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Icc hinner
  rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_smul]
    at hmono
  calc (1 : ℝ) = 2 / Z * (Z / 2) := by field_simp
    _ ≤ 2 / Z * ∫ c in Set.Icc (0 : ℝ) 1, ∫ h, F c h ∂μ := by gcongr
    _ = majorant ω z m A N lam η r := rfl

end SandpileBall
