/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/GreenRepresentation.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Green
import Mathlib.Algebra.BigOperators.Finprod


open SandpileBall

/-!
# Second Green identity and odometer representation

For a connected, balanced `ℤ^d`-periodic directed multigraph `G` with zero drift, `d ≥ 2`, finite
nonempty set of types `F`, and harmonic offsets `c`, this file proves the second identity of
Proposition 4.1(a) and the odometer representation (4.3) of the note on periodic digraphs.

## Main results

* `PeriodicGraph.sum_mul_laplacian`, `PeriodicGraph.sum_mul_neg_laplacian`: summation by parts
  relating the incoming Laplacian `L` and its transpose `L*` (`PeriodicGraph.laplacianT`) for
  finitely supported functions.
* `PeriodicGraph.neg_laplacianT_green`: applying `-L*` to `z ↦ G(x, z)` in the second variable
  yields `δ_x` (Proposition 4.1, Step 3).
* `PeriodicGraph.sum_green_mul_neg_laplacian`,
  `PeriodicGraph.sum_green_mul_neg_laplacian_of_finite_support`,
  `PeriodicGraph.finsum_green_mul_neg_laplacian`: the second identity of Proposition 4.1(a):
  `∑ y, G(x, y) * (-L v) y = v x` for every finitely supported `v : ℤ^d × F → ℝ` and every `x`.
* `PeriodicGraph.IsOdometer.sum_heights_eq`, `PeriodicGraph.IsOdometer.finsum_heights_eq`:
  conservation of total mass `∑ y, η y = n` for the final heights `η` of an odometer.
* `PeriodicGraph.IsOdometer.eq_green_sub_sum_heights`,
  `PeriodicGraph.IsOdometer.eq_green_sub_finsum_heights`: the odometer representation (4.3),
  `u x = n * G(x, o) - ∑ y, G(x, y) * η y` for every `x ∈ ℤ^d × F`.
* `PeriodicGraph.mul_sub_sum_add_const_kernel`,
  `PeriodicGraph.IsOdometer.green_add_const_sub_sum_heights_eq`,
  `PeriodicGraph.IsOdometer.eq_green_add_const_sub_sum_heights`,
  `PeriodicGraph.IsOdometer.eq_green_add_const_sub_finsum_heights`: adding a constant to the Green
  kernel does not change the right-hand side of (4.3).
-/

namespace RandomSandpile

namespace PeriodicGraph

open MeasureTheory Real Set Filter Topology Metric Complex
open scoped Matrix

variable {d : ℕ} {F A : Type*}

/-! ### Algebraic properties of `laplacianT` and summation by parts -/

section SummationByParts

variable [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)

theorem laplacianT_add {M : Type*} [AddCommGroup M] (p q : Site d × F → M) :
    G.laplacianT (p + q) = G.laplacianT p + G.laplacianT q := by
  funext y
  simp only [laplacianT, Pi.add_apply, Finset.sum_add_distrib, smul_add]
  abel

theorem laplacianT_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N)
    (p : Site d × F → M) (y : Site d × F) :
    G.laplacianT (fun z => φ (p z)) y = φ (G.laplacianT p y) := by
  simp only [laplacianT, map_sub, map_sum, map_nsmul]

/-- Under `IsBalanced` (H2), the transpose Laplacian `L*` kills constants (Proposition 4.1,
Step 3). -/
theorem laplacianT_const (hb : G.IsBalanced) {M : Type*} [AddCommGroup M] (m : M) :
    G.laplacianT (fun _ => m) = 0 := by
  funext y
  simp only [laplacianT, Finset.sum_const, Pi.zero_apply]
  change G.outDeg y.2 • m - G.inDeg y.2 • m = 0
  rw [hb y.2, sub_self]

/-- If `v` vanishes outside `S`, then `L v` vanishes outside `S ∪ ⋃_{z ∈ S} outNbrs z`. -/
theorem laplacian_eq_zero_of_notMem_union_outNbrs {M : Type*} [AddCommGroup M]
    {v : Site d × F → M} {S : Finset (Site d × F)} (hv : ∀ z, z ∉ S → v z = 0)
    {y : Site d × F} (hy : y ∉ S ∪ S.biUnion G.outNbrs) :
    G.laplacian v y = 0 := by
  have hyS : y ∉ S := fun h => hy (Finset.mem_union_left _ h)
  unfold laplacian
  refine Finset.sum_eq_zero fun a ha => ?_
  have hpred : (y.1 - G.shift a, G.src a) ∉ S := by
    intro hmem
    apply hy
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(y.1 - G.shift a, G.src a), hmem, ?_⟩)
    rw [mem_outNbrs]
    exact ⟨a, rfl, (Finset.mem_filter.1 ha).2, (sub_add_cancel _ _).symm⟩
  rw [hv _ hpred, hv _ hyS, sub_self]

/-- The incoming Laplacian of a finitely supported function has finite support. -/
theorem finite_support_laplacian {M : Type*} [AddCommGroup M]
    {v : Site d × F → M} (hv : (Function.support v).Finite) :
    (Function.support (G.laplacian v)).Finite := by
  classical
  let S : Finset (Site d × F) := hv.toFinset
  refine ((S ∪ S.biUnion G.outNbrs).finite_toSet).subset fun y hy => ?_
  rw [Finset.mem_coe]
  by_contra hnot
  exact hy (G.laplacian_eq_zero_of_notMem_union_outNbrs
    (fun z hz => by
      by_contra hvz
      exact hz (hv.mem_toFinset.2 hvz)) hnot)

/-- Summation by parts for the incoming Laplacian `L` and its transpose `L*` (Proposition 4.1,
Step 3): for any `p` and finitely supported `v` supported in `S`, and any finite set `T`
containing the support of `L v`, `∑ y ∈ T, p y * L v y = ∑ z ∈ S, L* p z * v z`. -/
theorem sum_mul_laplacian {R : Type*} [Ring R] (p v : Site d × F → R)
    {S T : Finset (Site d × F)} (hv : ∀ z, z ∉ S → v z = 0)
    (hT : ∀ y, G.laplacian v y ≠ 0 → y ∈ T) :
    ∑ y ∈ T, p y * G.laplacian v y = ∑ z ∈ S, G.laplacianT p z * v z := by
  classical
  let T' : Finset (Site d × F) := T ∪ (S ∪ S.biUnion G.outNbrs)
  have hT_sub : T ⊆ T' := Finset.subset_union_left
  have hS_sub : S ⊆ T' := Finset.subset_union_left.trans Finset.subset_union_right
  have hout_sub : S.biUnion G.outNbrs ⊆ T' :=
    Finset.subset_union_right.trans Finset.subset_union_right
  have hT_eq : ∑ y ∈ T, p y * G.laplacian v y = ∑ y ∈ T', p y * G.laplacian v y := by
    refine Finset.sum_subset hT_sub fun y _ hyT => ?_
    have h0 : G.laplacian v y = 0 := by
      by_contra hne
      exact hyT (hT y hne)
    rw [h0, mul_zero]
  rw [hT_eq]
  have hexpand : ∀ y : Site d × F,
      p y * G.laplacian v y =
        (∑ a ∈ Finset.univ.filter (fun a => G.tgt a = y.2),
          p y * v (y.1 - G.shift a, G.src a)) - (G.inDeg y.2 • p y) * v y := by
    intro y
    unfold laplacian inDeg
    rw [Finset.mul_sum]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← smul_mul_assoc]
  simp_rw [hexpand, Finset.sum_sub_distrib]
  have hdiag : ∑ y ∈ T', (G.inDeg y.2 • p y) * v y = ∑ z ∈ S, (G.inDeg z.2 • p z) * v z := by
    refine (Finset.sum_subset hS_sub fun y _ hyS => ?_).symm
    rw [hv y hyS, mul_zero]
  have hoff :
      ∑ y ∈ T', ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = y.2),
          p y * v (y.1 - G.shift a, G.src a) =
        ∑ z ∈ S, (∑ a ∈ Finset.univ.filter (fun a => G.src a = z.2),
          p (z.1 + G.shift a, G.tgt a)) * v z := by
    simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    refine Finset.sum_congr rfl fun a _ => ?_
    let U₁ : Finset (Site d × F) :=
      T'.filter fun y => G.tgt a = y.2 ∧ (y.1 - G.shift a, G.src a) ∈ S
    let U₂ : Finset (Site d × F) := S.filter fun z => G.src a = z.2
    have hU₁_sub : U₁ ⊆ T' := Finset.filter_subset _ T'
    have h1 :
        ∑ y ∈ T', (if G.tgt a = y.2 then p y * v (y.1 - G.shift a, G.src a) else 0) =
          ∑ y ∈ U₁, p y * v (y.1 - G.shift a, G.src a) := by
      rw [← Finset.sum_subset hU₁_sub]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have h := (Finset.mem_filter.1 hy).2
        simp [h.1]
      · intro y hyT' hyU₁
        by_cases ht : G.tgt a = y.2
        · have hnotS : (y.1 - G.shift a, G.src a) ∉ S := fun hmem =>
            hyU₁ (Finset.mem_filter.2 ⟨hyT', ht, hmem⟩)
          simp [ht, hv _ hnotS]
        · simp [ht]
    have h2 :
        ∑ z ∈ S, (if G.src a = z.2 then p (z.1 + G.shift a, G.tgt a) * v z else 0) =
          ∑ z ∈ U₂, p (z.1 + G.shift a, G.tgt a) * v z := by
      rw [Finset.sum_filter]
    rw [h1, h2]
    refine Finset.sum_nbij' (fun y => (y.1 - G.shift a, G.src a))
      (fun z => (z.1 + G.shift a, G.tgt a)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      have h := (Finset.mem_filter.1 hy).2
      exact Finset.mem_filter.2 ⟨h.2, rfl⟩
    · intro z hz
      obtain ⟨hzS, hsrc⟩ := Finset.mem_filter.1 hz
      refine Finset.mem_filter.2 ⟨?_, rfl, ?_⟩
      · refine hout_sub (Finset.mem_biUnion.2 ⟨z, hzS, mem_outNbrs.2 ⟨a, hsrc, rfl, rfl⟩⟩)
      · have hback : (z.1 + G.shift a - G.shift a, G.src a) = z :=
          Prod.ext (add_sub_cancel_right _ _) hsrc
        rwa [hback]
    · intro y hy
      have h := (Finset.mem_filter.1 hy).2
      exact Prod.ext (sub_add_cancel _ _) h.1
    · intro z hz
      have h := (Finset.mem_filter.1 hz).2
      exact Prod.ext (add_sub_cancel_right _ _) h
    · intro y hy
      have h := (Finset.mem_filter.1 hy).2
      have hback : (y.1 - G.shift a + G.shift a, G.tgt a) = y :=
        Prod.ext (sub_add_cancel _ _) h.1
      rw [hback]
  rw [hoff, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [laplacianT, sub_mul]

/-- Summation by parts with minus signs: `∑ y ∈ T, p y * (-L v y) = ∑ z ∈ S, (-L* p z) * v z`
(Proposition 4.1, Step 3). -/
theorem sum_mul_neg_laplacian {R : Type*} [Ring R] (p v : Site d × F → R)
    {S T : Finset (Site d × F)} (hv : ∀ z, z ∉ S → v z = 0)
    (hT : ∀ y, G.laplacian v y ≠ 0 → y ∈ T) :
    ∑ y ∈ T, p y * (-G.laplacian v y) = ∑ z ∈ S, (-G.laplacianT p z) * v z := by
  simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (G.sum_mul_laplacian p v hv hT)

end SummationByParts

/-! ### Right multiplication by the symbol and integrability of `ρ J T / p` -/

section RightSymbol

variable [Fintype A] (G : PeriodicGraph d F A)

/-- Right multiplication of a row vector `w` by the symbol `T θ`:
`(w ᵥ* T θ) j = inDeg j * w j - ∑_{src a = j} w (tgt a) * e^{-i⟪shift a, θ⟫}`. -/
theorem vecMul_symbol_apply [Fintype F] [DecidableEq F]
    (θ : Fin d → ℝ) (w : F → ℂ) (j : F) :
    (w ᵥ* G.symbol θ) j = (G.inDeg j : ℂ) * w j -
      ∑ a ∈ Finset.univ.filter (fun a => G.src a = j), w (G.tgt a) * phase (-G.shift a) θ := by
  have hT : ∀ l j, G.symbol θ l j = ∑ a : A, if G.tgt a = l then
      ((if j = l then (1 : ℂ) else 0) - if j = G.src a then phase (-G.shift a) θ else 0)
      else 0 := fun l j => by
    simp only [symbol, Matrix.of_apply, Finset.sum_filter]
  have h1 : ∑ a : A, (if j = G.tgt a then (1 : ℂ) else 0) * w (G.tgt a) =
      (G.inDeg j : ℂ) * w j := by
    rw [inDeg, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.tgt a = j
    · simp [h]
    · simp [h, Ne.symm h]
  have h2 : ∑ a : A, (if j = G.src a then phase (-G.shift a) θ else 0) * w (G.tgt a) =
      ∑ a ∈ Finset.univ.filter (fun a => G.src a = j), w (G.tgt a) * phase (-G.shift a) θ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.src a = j
    · simp [h, mul_comm]
    · simp [h, Ne.symm h]
  have h3 : ∀ a : A, ∑ l : F, w l * (if G.tgt a = l then
      ((if j = l then (1 : ℂ) else 0) - if j = G.src a then phase (-G.shift a) θ else 0)
      else 0) =
      (if j = G.tgt a then (1 : ℂ) else 0) * w (G.tgt a) -
        (if j = G.src a then phase (-G.shift a) θ else 0) * w (G.tgt a) := by
    intro a
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  simp only [Matrix.vecMul, dotProduct, hT, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ => h3 a).trans ?_
  rw [Finset.sum_sub_distrib, h1, h2]

/-- Under `IsBalanced` (H2), the column sums of `T θ` vanish at `0`:
`(J * T θ) i j = ∑_{src a = j} (1 - e^{-i⟪shift a, θ⟫})` (Proposition 4.1, Step 3). -/
theorem allOnesMatrix_mul_symbol_apply [Fintype F] [DecidableEq F]
    (hb : G.IsBalanced) (θ : Fin d → ℝ) (i j : F) :
    (allOnesMatrix F * G.symbol θ) i j =
      ∑ a ∈ Finset.univ.filter (fun a => G.src a = j), (1 - phase (-G.shift a) θ) := by
  have h : (allOnesMatrix F * G.symbol θ) i j = ((fun _ => (1 : ℂ)) ᵥ* G.symbol θ) j := by
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, allOnesMatrix]
  rw [h, G.vecMul_symbol_apply, mul_one, hb j]
  simp only [outDeg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul]

/-- Under `IsBalanced` (H2), `J * T θ = O(‖θ‖)` globally on `ℝ^d` (Proposition 4.1, Step 3). -/
theorem exists_norm_allOnesMatrix_mul_symbol_le [Fintype F] [DecidableEq F]
    (hb : G.IsBalanced) :
    ∃ C ≥ 0, ∀ (θ : Fin d → ℝ) (i j : F),
      ‖(allOnesMatrix F * G.symbol θ) i j‖ ≤ C * ‖θ‖ := by
  let C : ℝ := ∑ a : A, ∑ l : Fin d, |(G.shift a l : ℝ)|
  refine ⟨C, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun θ i j => ?_⟩
  rw [G.allOnesMatrix_mul_symbol_apply hb]
  calc ‖∑ a ∈ Finset.univ.filter (fun a => G.src a = j), (1 - phase (-G.shift a) θ)‖
      ≤ ∑ a ∈ Finset.univ.filter (fun a => G.src a = j), ‖1 - phase (-G.shift a) θ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a => G.src a = j),
          (∑ l : Fin d, |(G.shift a l : ℝ)|) * ‖θ‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_sub_rev]
        refine (norm_phase_sub_one_le (-G.shift a) θ).trans ?_
        rw [pairing_neg, abs_neg]
        exact abs_pairing_le (G.shift a) θ
    _ ≤ ∑ a : A, (∑ l : Fin d, |(G.shift a l : ℝ)|) * ‖θ‖ :=
        Finset.sum_le_univ_sum_of_nonneg fun a =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg θ)
    _ = C * ‖θ‖ := (Finset.sum_mul _ _ _).symm

/-- Under `IsBalanced` (H2), `θ ↦ ρ θ * (J * T θ) i j / p θ` is `O(‖θ‖⁻¹)` and hence integrable
on `Q = (-π, π]^d` in dimension `d ≥ 2` (Proposition 4.1, Step 3). -/
theorem integrableOn_greenCutoff_mul_allOnes_symbol_div [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (c : F → Fin d → ℝ) (i j : F) :
    IntegrableOn
      (fun θ : Fin d → ℝ =>
        ((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) i j /
          ((G.symbolQuadForm c θ : ℝ) : ℂ))
      (fourierCube d) volume := by
  obtain ⟨cB, hcB_pos, hcB⟩ := G.exists_symbolQuadForm_ge hc c
  obtain ⟨C, hC_nn, hJT⟩ := G.exists_norm_allOnesMatrix_mul_symbol_le hb
  have hmeas : Measurable fun θ : Fin d → ℝ =>
      ((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) i j /
        ((G.symbolQuadForm c θ : ℝ) : ℂ) := by
    have hJT_cont : Continuous fun θ : Fin d → ℝ => (allOnesMatrix F * G.symbol θ) i j := by
      simp_rw [G.allOnesMatrix_mul_symbol_apply hb]
      exact continuous_finsetSum _ fun a _ => continuous_const.sub (continuous_phase _)
    exact ((Complex.continuous_ofReal.comp (G.continuous_greenCutoff hc c)).measurable.mul
      hJT_cont.measurable).div
      (Complex.continuous_ofReal.comp (G.continuous_symbolQuadForm c)).measurable
  refine ((integrableOn_inv_norm_fourierCube hd).const_mul (C / cB)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume (by omega))] with θ hθ
  have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have hp_pos : 0 < G.symbolQuadForm c θ := G.symbolQuadForm_pos hc c hθ
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp_pos]
  calc |G.greenCutoff hc c θ| * ‖(allOnesMatrix F * G.symbol θ) i j‖ / G.symbolQuadForm c θ
      ≤ (1 * (C * ‖θ‖)) / (cB * ‖θ‖ ^ 2) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) (hcB θ)
        exact mul_le_mul (G.abs_greenCutoff_le_one hc c θ) (hJT θ i j) (norm_nonneg _) zero_le_one
    _ = (C / cB) * ‖θ‖⁻¹ := by field_simp [hcB_pos.ne', hnorm_pos.ne']

end RightSymbol

/-! ### Action of `-L*` on the Green function and the second identity of Proposition 4.1(a) -/

section SecondIdentity

variable [Fintype A] (G : PeriodicGraph d F A)

/-- Applying `-L*` in the second variable to `z ↦ H₀(k(x) - k(z))` produces the Fourier coefficient
of `ρ θ * (J * T θ) / p θ` (Proposition 4.1, Step 3). -/
theorem neg_laplacianT_scalarH0_site [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (c : F → Fin d → ℝ)
    (x y : Site d × F) :
    -G.laplacianT (fun z : Site d × F =>
        (scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c))
          (fun l => ((x.1 - z.1) l : ℝ)) : ℂ)) y =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ in fourierCube d,
          phase (x.1 - y.1) θ *
            (((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) x.2 y.2 /
              ((G.symbolQuadForm c θ : ℝ) : ℂ)) := by
  let r : (Fin d → ℝ) → ℂ := fun θ => ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ)
  have hint : ∀ k : Site d, IntegrableOn (fun θ => (phase k θ - 1) * r θ) (fourierCube d) volume :=
    fun k => (G.integrable_phase_sub_one_mul_greenCutoff_div hd hc c k).integrableOn
  unfold laplacianT
  rw [neg_sub, hb y.2]
  have hsum_const :
      G.outDeg y.2 • (scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c))
          (fun l => ((x.1 - y.1) l : ℝ)) : ℂ) =
        ∑ _a ∈ Finset.univ.filter (fun a => G.src a = y.2),
          (scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c))
            (fun l => ((x.1 - y.1) l : ℝ)) : ℂ) := by
    rw [Finset.sum_const]; rfl
  rw [hsum_const, ← Finset.sum_sub_distrib]
  simp_rw [G.scalarH0_site_eq_complex_integral hd hc c, ← mul_sub, ← Finset.mul_sum]
  congr 1
  have hsub : ∀ a ∈ Finset.univ.filter (fun a => G.src a = y.2),
      (∫ θ in fourierCube d, (phase (x.1 - y.1) θ - 1) * r θ) -
        (∫ θ in fourierCube d, (phase (x.1 - (y.1 + G.shift a)) θ - 1) * r θ) =
      ∫ θ in fourierCube d,
        ((phase (x.1 - y.1) θ - 1) * r θ - (phase (x.1 - (y.1 + G.shift a)) θ - 1) * r θ) :=
    fun a _ => (integral_sub (hint _) (hint _)).symm
  have hint_diff : ∀ a ∈ Finset.univ.filter (fun a => G.src a = y.2),
      IntegrableOn (fun θ =>
        (phase (x.1 - y.1) θ - 1) * r θ - (phase (x.1 - (y.1 + G.shift a)) θ - 1) * r θ)
        (fourierCube d) volume := fun a _ => (hint _).sub (hint _)
  rw [Finset.sum_congr rfl hsub, ← integral_finsetSum _ hint_diff]
  refine setIntegral_congr_fun measurableSet_fourierCube fun θ _ => ?_
  have hterm : ∀ a : A,
      (phase (x.1 - y.1) θ - 1) * r θ - (phase (x.1 - (y.1 + G.shift a)) θ - 1) * r θ =
        phase (x.1 - y.1) θ * (1 - phase (-G.shift a) θ) * r θ := by
    intro a
    have hshift : x.1 - (y.1 + G.shift a) = (x.1 - y.1) + (-G.shift a) := by abel
    rw [hshift, phase_add]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum,
    ← G.allOnesMatrix_mul_symbol_apply hb θ x.2 y.2]
  simp only [r, Complex.ofReal_div]
  ring

/-- Applying `-L*` in the second variable to the complex remainder
`z ↦ E_{i(x), i(z)}(k(x) - k(z))` multiplies its symbol on the right by `T θ`
(Proposition 4.1, Step 3). -/
theorem neg_laplacianT_greenRemainder [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (x y : Site d × F) :
    -G.laplacianT (fun z : Site d × F => G.greenRemainder hc c x.2 z.2 (x.1 - z.1)) y =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ in fourierCube d,
          phase (x.1 - y.1) θ *
            ∑ l : F, G.greenRemainderSymbol hc c x.2 l θ * G.symbol θ l y.2 := by
  have hint : ∀ j k,
      IntegrableOn (fun θ => phase k θ * G.greenRemainderSymbol hc c x.2 j θ)
        (fourierCube d) volume :=
    fun j k => G.integrableOn_phase_mul_greenRemainderSymbol hd hc hb hd_drift hh x.2 j k
  unfold laplacianT
  rw [neg_sub]
  simp_rw [greenRemainder, nsmul_eq_mul, ← Finset.mul_sum]
  rw [show (G.inDeg y.2 : ℂ) * (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ in fourierCube d, phase (x.1 - y.1) θ * G.greenRemainderSymbol hc c x.2 y.2 θ) =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * ((G.inDeg y.2 : ℂ) *
        ∫ θ in fourierCube d, phase (x.1 - y.1) θ * G.greenRemainderSymbol hc c x.2 y.2 θ) by ring,
    ← mul_sub]
  congr 1
  rw [← integral_const_mul, ← integral_finsetSum _ fun a _ => hint _ _]
  rw [← integral_sub ((hint _ _).const_mul _) (integrable_finsetSum _ fun a _ => hint _ _)]
  refine setIntegral_congr_fun measurableSet_fourierCube fun θ _ => ?_
  have hterm : ∀ a : A,
      phase (x.1 - (y.1 + G.shift a)) θ * G.greenRemainderSymbol hc c x.2 (G.tgt a) θ =
        phase (x.1 - y.1) θ *
          (G.greenRemainderSymbol hc c x.2 (G.tgt a) θ * phase (-G.shift a) θ) := by
    intro a
    have hshift : x.1 - (y.1 + G.shift a) = (x.1 - y.1) + (-G.shift a) := by abel
    rw [hshift, phase_add]
    ring
  calc (G.inDeg y.2 : ℂ) * (phase (x.1 - y.1) θ * G.greenRemainderSymbol hc c x.2 y.2 θ) -
          ∑ a ∈ Finset.univ.filter (fun a => G.src a = y.2),
            phase (x.1 - (y.1 + G.shift a)) θ * G.greenRemainderSymbol hc c x.2 (G.tgt a) θ
      = phase (x.1 - y.1) θ *
          ((G.inDeg y.2 : ℂ) * G.greenRemainderSymbol hc c x.2 y.2 θ -
            ∑ a ∈ Finset.univ.filter (fun a => G.src a = y.2),
              G.greenRemainderSymbol hc c x.2 (G.tgt a) θ * phase (-G.shift a) θ) := by
        simp_rw [hterm, ← Finset.mul_sum]
        ring
    _ = phase (x.1 - y.1) θ *
          ((fun l => G.greenRemainderSymbol hc c x.2 l θ) ᵥ* G.symbol θ) y.2 := by
        rw [G.vecMul_symbol_apply]
    _ = phase (x.1 - y.1) θ *
          ∑ l : F, G.greenRemainderSymbol hc c x.2 l θ * G.symbol θ l y.2 := rfl

/-- Integrability of the right-multiplied remainder integrand on `Q = (-π, π]^d`
(Proposition 4.1, Step 3). -/
theorem integrableOn_phase_mul_sum_greenRemainderSymbol_symbol
    [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i j : F) (k : Site d) :
    IntegrableOn
      (fun θ : Fin d → ℝ =>
        phase k θ * ∑ l : F, G.greenRemainderSymbol hc c i l θ * G.symbol θ l j)
      (fourierCube d) volume := by
  have h1 : IntegrableOn
      (fun θ : Fin d → ℝ =>
        (G.inDeg j : ℂ) * (phase k θ * G.greenRemainderSymbol hc c i j θ))
      (fourierCube d) volume :=
    (G.integrableOn_phase_mul_greenRemainderSymbol hd hc hb hd_drift hh i j k).const_mul _
  have h2 : IntegrableOn
      (fun θ : Fin d → ℝ =>
        ∑ a ∈ Finset.univ.filter (fun a => G.src a = j),
          phase (k + (-G.shift a)) θ * G.greenRemainderSymbol hc c i (G.tgt a) θ)
      (fourierCube d) volume :=
    integrable_finsetSum _ fun a _ =>
      G.integrableOn_phase_mul_greenRemainderSymbol hd hc hb hd_drift hh i (G.tgt a)
        (k + (-G.shift a))
  refine (h1.sub h2).congr (Eventually.of_forall fun θ => ?_)
  have hterm : ∀ a : A,
      phase (k + (-G.shift a)) θ * G.greenRemainderSymbol hc c i (G.tgt a) θ =
        phase k θ * (G.greenRemainderSymbol hc c i (G.tgt a) θ * phase (-G.shift a) θ) := by
    intro a
    rw [phase_add]
    ring
  calc (G.inDeg j : ℂ) * (phase k θ * G.greenRemainderSymbol hc c i j θ) -
          ∑ a ∈ Finset.univ.filter (fun a => G.src a = j),
            phase (k + (-G.shift a)) θ * G.greenRemainderSymbol hc c i (G.tgt a) θ
      = phase k θ * ((G.inDeg j : ℂ) * G.greenRemainderSymbol hc c i j θ -
          ∑ a ∈ Finset.univ.filter (fun a => G.src a = j),
            G.greenRemainderSymbol hc c i (G.tgt a) θ * phase (-G.shift a) θ) := by
        simp_rw [hterm, ← Finset.mul_sum]
        ring
    _ = phase k θ * ((fun l => G.greenRemainderSymbol hc c i l θ) ᵥ* G.symbol θ) j := by
        rw [G.vecMul_symbol_apply]
    _ = phase k θ * ∑ l : F, G.greenRemainderSymbol hc c i l θ * G.symbol θ l j := rfl

/-- Applying `-L*` to `z ↦ G(x, z)` in the second variable gives `δ_x`
(Proposition 4.1(a), Step 3). -/
theorem neg_laplacianT_green [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (x y : Site d × F) :
    -G.laplacianT (fun z => G.green hd hc c x z) y = if x = y then 1 else 0 := by
  let fH : Site d × F → ℂ := fun z =>
    (scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c))
      (fun l => ((x.1 - z.1) l : ℝ)) : ℂ)
  let fE : Site d × F → ℂ := fun z => G.greenRemainder hc c x.2 z.2 (x.1 - z.1)
  have hcomplex : -G.laplacianT (fH + fE) y = if x = y then (1 : ℂ) else 0 := by
    rw [G.laplacianT_add, Pi.add_apply, neg_add]
    rw [G.neg_laplacianT_scalarH0_site hd hc hb c x y,
      G.neg_laplacianT_greenRemainder hd hc hb hd_drift hh x y, ← mul_add]
    have hint1 : IntegrableOn
        (fun θ : Fin d → ℝ =>
          phase (x.1 - y.1) θ *
            (((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) x.2 y.2 /
              ((G.symbolQuadForm c θ : ℝ) : ℂ)))
        (fourierCube d) volume := by
      have hmeas : Measurable fun θ : Fin d → ℝ =>
          phase (x.1 - y.1) θ *
            (((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) x.2 y.2 /
              ((G.symbolQuadForm c θ : ℝ) : ℂ)) := by
        have hJT_cont : Continuous fun θ : Fin d → ℝ => (allOnesMatrix F * G.symbol θ) x.2 y.2 := by
          simp_rw [G.allOnesMatrix_mul_symbol_apply hb]
          exact continuous_finsetSum _ fun a _ => continuous_const.sub (continuous_phase _)
        exact (continuous_phase _).measurable.mul
          (((Complex.continuous_ofReal.comp (G.continuous_greenCutoff hc c)).measurable.mul
            hJT_cont.measurable).div
            (Complex.continuous_ofReal.comp (G.continuous_symbolQuadForm c)).measurable)
      refine Integrable.mono
        (G.integrableOn_greenCutoff_mul_allOnes_symbol_div hd hc hb c x.2 y.2)
        hmeas.aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
      rw [norm_mul, norm_phase, one_mul]
    have hint2 := G.integrableOn_phase_mul_sum_greenRemainderSymbol_symbol hd hc hb hd_drift hh
      x.2 y.2 (x.1 - y.1)
    rw [← integral_add hint1 hint2]
    have hae : ∫ θ in fourierCube d,
          (phase (x.1 - y.1) θ *
              (((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) x.2 y.2 /
                ((G.symbolQuadForm c θ : ℝ) : ℂ)) +
            phase (x.1 - y.1) θ *
              ∑ l : F, G.greenRemainderSymbol hc c x.2 l θ * G.symbol θ l y.2) =
        ∫ θ in fourierCube d,
          (if x.2 = y.2 then (1 : ℂ) else 0) * phase (x.1 - y.1) θ := by
      refine setIntegral_congr_ae measurableSet_fourierCube ?_
      filter_upwards [ae_ne_zero_volume (by omega)] with θ hθ_ne hθ_mem
      have hdet : (G.symbol θ).det ≠ 0 :=
        G.det_symbol_ne_zero_of_mem_closedBall_pi hc hb hd_drift
          (fourierCube_subset_closedBall hθ_mem) hθ_ne
      have hinv_mul : (G.symbol θ)⁻¹ * G.symbol θ = 1 :=
        Matrix.nonsing_inv_mul (G.symbol θ) (isUnit_iff_ne_zero.2 hdet)
      have hJT : (allOnesMatrix F * G.symbol θ) x.2 y.2 = ∑ l : F, G.symbol θ l y.2 := by
        simp [Matrix.mul_apply, allOnesMatrix]
      have hcancel :
          (((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) x.2 y.2 /
              ((G.symbolQuadForm c θ : ℝ) : ℂ)) +
            ∑ l : F, G.greenRemainderSymbol hc c x.2 l θ * G.symbol θ l y.2 =
          if x.2 = y.2 then (1 : ℂ) else 0 := by
        have h1 :
            ((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) x.2 y.2 /
                ((G.symbolQuadForm c θ : ℝ) : ℂ) =
              ∑ l : F,
                ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ) * G.symbol θ l y.2 := by
          rw [hJT, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Complex.ofReal_div]
          ring
        rw [h1, ← Finset.sum_add_distrib]
        have h2 : ∑ l : F,
              (((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ) * G.symbol θ l y.2 +
                G.greenRemainderSymbol hc c x.2 l θ * G.symbol θ l y.2) =
            ((G.symbol θ)⁻¹ * G.symbol θ) x.2 y.2 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [greenRemainderSymbol]
          ring
        rw [h2, hinv_mul, Matrix.one_apply]
      calc phase (x.1 - y.1) θ *
              (((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) x.2 y.2 /
                ((G.symbolQuadForm c θ : ℝ) : ℂ)) +
            phase (x.1 - y.1) θ *
              ∑ l : F, G.greenRemainderSymbol hc c x.2 l θ * G.symbol θ l y.2
          = phase (x.1 - y.1) θ *
              ((((G.greenCutoff hc c θ : ℝ) : ℂ) * (allOnesMatrix F * G.symbol θ) x.2 y.2 /
                  ((G.symbolQuadForm c θ : ℝ) : ℂ)) +
                ∑ l : F, G.greenRemainderSymbol hc c x.2 l θ * G.symbol θ l y.2) := by ring
        _ = phase (x.1 - y.1) θ * (if x.2 = y.2 then (1 : ℂ) else 0) := by rw [hcancel]
        _ = (if x.2 = y.2 then (1 : ℂ) else 0) * phase (x.1 - y.1) θ := mul_comm _ _
    rw [hae, integral_const_mul, ← mul_assoc, mul_comm ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ),
      mul_assoc, normalized_integral_phase_fourierCube]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ↓reduceIte]
      by_cases h2 : x.2 = y.2
      · have h1 : x.1 - y.1 ≠ 0 := by
          intro hsub
          exact hxy (Prod.ext (sub_eq_zero.1 hsub) h2)
        simp [h2, h1]
      · simp [h2]
  have hreal : (fun z : Site d × F => G.green hd hc c x z) =
      (fun z => ((fH + fE) z).re) + fun _ => G.greenConst hd hc c := by
    funext z
    simp [green, greenKernel, fH, fE, Pi.add_apply, add_comm, add_left_comm]
  rw [hreal, G.laplacianT_add, Pi.add_apply, G.laplacianT_const hb, Pi.zero_apply, add_zero]
  have hmap : G.laplacianT (fun z => ((fH + fE) z).re) y = (G.laplacianT (fH + fE) y).re :=
    G.laplacianT_map Complex.reAddGroupHom (fH + fE) y
  rw [hmap, ← Complex.neg_re, hcomplex]
  split_ifs <;> simp

/-- **Second identity of Proposition 4.1(a)** (explicit `Finset` form): for every function
`v : ℤ^d × F → ℝ` supported in a finite set `S`, every finite set `T` containing the support of
`L v`, and every `x ∈ ℤ^d × F`, `∑ y ∈ T, G(x, y) * (-L v) y = v x`. -/
theorem sum_green_mul_neg_laplacian [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {v : Site d × F → ℝ} {S T : Finset (Site d × F)}
    (hv : ∀ z, z ∉ S → v z = 0) (hT : ∀ y, G.laplacian v y ≠ 0 → y ∈ T)
    (x : Site d × F) :
    ∑ y ∈ T, G.green hd hc c x y * (-G.laplacian v y) = v x := by
  rw [G.sum_mul_neg_laplacian (fun z => G.green hd hc c x z) v hv hT]
  simp_rw [G.neg_laplacianT_green hd hc hb hd_drift hh x]
  have hsum : ∑ z ∈ S, (if x = z then (1 : ℝ) else 0) * v z = if x ∈ S then v x else 0 := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  rw [hsum]
  split_ifs with hx
  · rfl
  · exact (hv x hx).symm

/-- **Second identity of Proposition 4.1(a)** (`Finset` form with finite-support hypothesis):
for every finitely supported `v : ℤ^d × F → ℝ`, every finite set `T` containing the support of
`L v`, and every `x ∈ ℤ^d × F`, `∑ y ∈ T, G(x, y) * (-L v) y = v x`. -/
theorem sum_green_mul_neg_laplacian_of_finite_support [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {v : Site d × F → ℝ} (hv : (Function.support v).Finite)
    {T : Finset (Site d × F)} (hT : ∀ y, G.laplacian v y ≠ 0 → y ∈ T)
    (x : Site d × F) :
    ∑ y ∈ T, G.green hd hc c x y * (-G.laplacian v y) = v x :=
  G.sum_green_mul_neg_laplacian hd hc hb hd_drift hh
    (S := hv.toFinset) (fun z hz => by
      by_contra hvz
      exact hz (hv.mem_toFinset.2 hvz)) hT x

/-- **Second identity of Proposition 4.1(a)** (`finsum` form): for every finitely supported
`v : ℤ^d × F → ℝ` and every `x ∈ ℤ^d × F`, `∑ᶠ y, G(x, y) * (-L v) y = v x`. -/
theorem finsum_green_mul_neg_laplacian [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {v : Site d × F → ℝ} (hv : (Function.support v).Finite)
    (x : Site d × F) :
    ∑ᶠ y, G.green hd hc c x y * (-G.laplacian v y) = v x := by
  classical
  let hLv := G.finite_support_laplacian hv
  let T : Finset (Site d × F) := hLv.toFinset
  have hT : ∀ y, G.laplacian v y ≠ 0 → y ∈ T := fun y hy => hLv.mem_toFinset.2 hy
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun y hy => ?_]
  · exact G.sum_green_mul_neg_laplacian_of_finite_support hd hc hb hd_drift hh hv hT x
  · rw [Finset.mem_coe]
    refine hT y ?_
    intro h0
    apply hy
    simp [h0]

end SecondIdentity

/-! ### Odometer representation (4.3) and constant-shift invariance -/

section OdometerRepresentation

variable [Fintype A] [DecidableEq F] {G : PeriodicGraph d F A}

/-- The odometer of `n δ_o` is finitely supported. -/
theorem IsOdometer.finite_support {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ}
    (hu : G.IsOdometer o n u) : (Function.support u).Finite := by
  obtain ⟨xs, -, -, rfl⟩ := hu
  refine xs.toFinset.finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, List.mem_toFinset]
  exact List.count_pos_iff.1 (Nat.pos_of_ne_zero hx)

/-- Under `IsBalanced`, the final heights of an odometer are supported in a finite set `S`
containing `o` and the support of `u`, with total mass `∑ y ∈ S, η y = n`. -/
theorem IsOdometer.exists_support_finset_heights (hb : G.IsBalanced)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u) :
    ∃ S : Finset (Site d × F), o ∈ S ∧ (∀ x, u x ≠ 0 → x ∈ S) ∧
      (∀ y ∉ S, G.heights o n u y = 0) ∧
      ∑ y ∈ S, G.heights o n u y = n := by
  obtain ⟨xs, -, -, rfl⟩ := hu
  obtain ⟨S, hoS, hxsS, h0, hsum⟩ := exists_support_finset (G := G) o n xs
  rw [fireList_pointMass_eq_heights G hb] at h0 hsum
  refine ⟨S, hoS, fun x hx => hxsS x (List.count_pos_iff.1 (Nat.pos_of_ne_zero hx)), h0, hsum⟩

/-- Under `IsBalanced`, the final heights of an odometer are finitely supported. -/
theorem IsOdometer.finite_support_heights (hb : G.IsBalanced)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u) :
    (Function.support (G.heights o n u)).Finite := by
  obtain ⟨S, -, -, h0, -⟩ := hu.exists_support_finset_heights hb
  refine S.finite_toSet.subset fun y hy => ?_
  rw [Finset.mem_coe]
  by_contra hyS
  exact hy (h0 y hyS)

/-- Conservation of total mass for the final heights of an odometer: `∑ y ∈ S, η y = n` for
every finite set `S` containing the support of `η = G.heights o n u` (remark after (4.3)). -/
theorem IsOdometer.sum_heights_eq (hb : G.IsBalanced)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    {S : Finset (Site d × F)} (hS : ∀ y, G.heights o n u y ≠ 0 → y ∈ S) :
    ∑ y ∈ S, G.heights o n u y = n := by
  obtain ⟨S₀, -, -, h0, hsum⟩ := hu.exists_support_finset_heights hb
  have h1 : ∑ y ∈ S, G.heights o n u y = ∑ y ∈ S ∪ S₀, G.heights o n u y := by
    refine Finset.sum_subset Finset.subset_union_left fun y _ hyS => ?_
    by_contra hne
    exact hyS (hS y hne)
  have h2 : ∑ y ∈ S₀, G.heights o n u y = ∑ y ∈ S ∪ S₀, G.heights o n u y :=
    Finset.sum_subset Finset.subset_union_right fun y _ hyS₀ => h0 y hyS₀
  rw [h1, ← h2, hsum]

/-- Real-valued total mass of the final heights of an odometer: `∑ y ∈ S, (η y : ℝ) = n`
(remark after (4.3)). -/
theorem IsOdometer.sum_heights_cast_eq (hb : G.IsBalanced)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    {S : Finset (Site d × F)} (hS : ∀ y, G.heights o n u y ≠ 0 → y ∈ S) :
    ∑ y ∈ S, (G.heights o n u y : ℝ) = n := by
  exact_mod_cast hu.sum_heights_eq hb hS

/-- Total mass of the final heights of an odometer as a `finsum`: `∑ᶠ y, η y = n`
(remark after (4.3)). -/
theorem IsOdometer.finsum_heights_eq (hb : G.IsBalanced)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u) :
    ∑ᶠ y, G.heights o n u y = (n : ℤ) := by
  obtain ⟨S, -, -, h0, hsum⟩ := hu.exists_support_finset_heights hb
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun y hy => by
    rw [Finset.mem_coe]
    by_contra hyS
    exact hy (h0 y hyS)]
  exact hsum

/-- Real-valued total mass of the final heights of an odometer as a `finsum`:
`∑ᶠ y, (η y : ℝ) = n` (remark after (4.3)). -/
theorem IsOdometer.finsum_heights_cast_eq (hb : G.IsBalanced)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u) :
    ∑ᶠ y, (G.heights o n u y : ℝ) = n := by
  obtain ⟨S, -, -, h0, hsum⟩ := hu.exists_support_finset_heights hb
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun y hy => by
    rw [Finset.mem_coe]
    by_contra hyS
    apply hy
    simp [h0 y hyS]]
  exact_mod_cast hsum

/-- **Odometer representation (4.3)** (`Finset` form): if `u` is the odometer of `n δ_o` and
`η = G.heights o n u` is the final stable configuration, then for every finite set `S` containing
the support of `η` and every `x ∈ ℤ^d × F`,
`u x = n * G(x, o) - ∑ y ∈ S, G(x, y) * η y`. -/
theorem IsOdometer.eq_green_sub_sum_heights [Fintype F] [Nonempty F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    {S : Finset (Site d × F)} (hS : ∀ y, G.heights o n u y ≠ 0 → y ∈ S)
    (x : Site d × F) :
    (u x : ℝ) = (n : ℝ) * G.green hd hc c x o -
      ∑ y ∈ S, G.green hd hc c x y * (G.heights o n u y : ℝ) := by
  have hnegL : ∀ y : Site d × F,
      -G.laplacian (fun z => (u z : ℝ)) y =
        (if y = o then (n : ℝ) else 0) - (G.heights o n u y : ℝ) := by
    intro y
    have hdef : G.heights o n u y =
        pointMass o n y + G.laplacian (fun z => (u z : ℤ)) y := rfl
    have hcast : (G.heights o n u y : ℝ) =
        (pointMass o n y : ℝ) + G.laplacian (fun z => (u z : ℝ)) y := by
      have hmap := G.laplacian_map (Int.castAddHom ℝ) (fun z => (u z : ℤ)) y
      simp only [Int.coe_castAddHom, Int.cast_natCast] at hmap
      rw [hdef, Int.cast_add, hmap]
    have hpm : (pointMass o n y : ℝ) = if y = o then (n : ℝ) else 0 := by
      unfold pointMass
      split_ifs <;> simp
    linarith
  have hv_fin : (Function.support (fun z : Site d × F => (u z : ℝ))).Finite := by
    refine hu.finite_support.subset fun z hz => ?_
    intro hu0
    apply hz
    simp [hu0]
  have hT : ∀ y, G.laplacian (fun z => (u z : ℝ)) y ≠ 0 → y ∈ insert o S := by
    intro y hy
    by_cases hyo : y = o
    · exact Finset.mem_insert.2 (Or.inl hyo)
    · refine Finset.mem_insert_of_mem (hS y ?_)
      intro hη0
      have h0 := hnegL y
      simp only [hyo, ↓reduceIte, hη0, Int.cast_zero, sub_self, neg_eq_zero] at h0
      exact hy h0
  have hrep := G.sum_green_mul_neg_laplacian_of_finite_support hd hc hb hd_drift hh hv_fin hT x
  rw [← hrep]
  simp_rw [hnegL, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  have hdelta :
      ∑ y ∈ insert o S, (if y = o then G.green hd hc c x y * (n : ℝ) else 0) =
        (n : ℝ) * G.green hd hc c x o := by
    rw [Finset.sum_ite_eq']
    simp [mul_comm]
  have hS_eq :
      ∑ y ∈ insert o S, G.green hd hc c x y * (G.heights o n u y : ℝ) =
        ∑ y ∈ S, G.green hd hc c x y * (G.heights o n u y : ℝ) := by
    refine (Finset.sum_subset (Finset.subset_insert o S) fun y _ hyS => ?_).symm
    have h0 : G.heights o n u y = 0 := by
      by_contra hne
      exact hyS (hS y hne)
    simp [h0]
  rw [hdelta, hS_eq]

/-- **Odometer representation (4.3)** (`finsum` form): if `u` is the odometer of `n δ_o` and
`η = G.heights o n u` is the final stable configuration, then
`u x = n * G(x, o) - ∑ᶠ y, G(x, y) * η y` for every `x ∈ ℤ^d × F`. -/
theorem IsOdometer.eq_green_sub_finsum_heights [Fintype F] [Nonempty F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    (x : Site d × F) :
    (u x : ℝ) = (n : ℝ) * G.green hd hc c x o -
      ∑ᶠ y, G.green hd hc c x y * (G.heights o n u y : ℝ) := by
  obtain ⟨S, -, -, h0, -⟩ := hu.exists_support_finset_heights hb
  have hS : ∀ y, G.heights o n u y ≠ 0 → y ∈ S := fun y hy => by
    by_contra hyS
    exact hy (h0 y hyS)
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun y hy => by
    rw [Finset.mem_coe]
    refine hS y ?_
    intro hη0
    apply hy
    simp [hη0]]
  exact hu.eq_green_sub_sum_heights hd hc hb hd_drift hh hS x

/-- Adding a constant `a` to a kernel `K` does not change `n * K x o - ∑ y ∈ S, K x y * η y`
whenever `∑ y ∈ S, η y = n` (remark after (4.3)). -/
theorem mul_sub_sum_add_const_kernel {α : Type*} (K : α → α → ℝ) (η : α → ℝ)
    (S : Finset α) (x o : α) (n a : ℝ) (hsum : ∑ y ∈ S, η y = n) :
    n * (K x o + a) - ∑ y ∈ S, (K x y + a) * η y =
      n * K x o - ∑ y ∈ S, K x y * η y := by
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  ring

/-- Adding a constant `a` to the Green kernel does not change the right-hand side of (4.3), since
`∑ y ∈ S, η y = n`. -/
theorem IsOdometer.green_add_const_sub_sum_heights_eq [Fintype F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (c : F → Fin d → ℝ)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    {S : Finset (Site d × F)} (hS : ∀ y, G.heights o n u y ≠ 0 → y ∈ S)
    (x : Site d × F) (a : ℝ) :
    (n : ℝ) * (G.green hd hc c x o + a) -
        ∑ y ∈ S, (G.green hd hc c x y + a) * (G.heights o n u y : ℝ) =
      (n : ℝ) * G.green hd hc c x o -
        ∑ y ∈ S, G.green hd hc c x y * (G.heights o n u y : ℝ) :=
  mul_sub_sum_add_const_kernel (G.green hd hc c) (fun y => (G.heights o n u y : ℝ)) S x o n a
    (hu.sum_heights_cast_eq hb hS)

/-- **Odometer representation (4.3) with an additive constant** (`Finset` form): adding any
constant `a` to `G.green` leaves (4.3) unchanged, since `∑ y ∈ S, η y = n`. -/
theorem IsOdometer.eq_green_add_const_sub_sum_heights [Fintype F] [Nonempty F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    {S : Finset (Site d × F)} (hS : ∀ y, G.heights o n u y ≠ 0 → y ∈ S)
    (x : Site d × F) (a : ℝ) :
    (u x : ℝ) = (n : ℝ) * (G.green hd hc c x o + a) -
      ∑ y ∈ S, (G.green hd hc c x y + a) * (G.heights o n u y : ℝ) := by
  rw [hu.green_add_const_sub_sum_heights_eq hd hc hb c hS x a]
  exact hu.eq_green_sub_sum_heights hd hc hb hd_drift hh hS x

/-- **Odometer representation (4.3) with an additive constant** (`finsum` form): adding any
constant `a` to `G.green` leaves (4.3) unchanged, since `∑ᶠ y, η y = n`. -/
theorem IsOdometer.eq_green_add_const_sub_finsum_heights [Fintype F] [Nonempty F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    (x : Site d × F) (a : ℝ) :
    (u x : ℝ) = (n : ℝ) * (G.green hd hc c x o + a) -
      ∑ᶠ y, (G.green hd hc c x y + a) * (G.heights o n u y : ℝ) := by
  obtain ⟨S, -, -, h0, -⟩ := hu.exists_support_finset_heights hb
  have hS : ∀ y, G.heights o n u y ≠ 0 → y ∈ S := fun y hy => by
    by_contra hyS
    exact hy (h0 y hyS)
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun y hy => by
    rw [Finset.mem_coe]
    refine hS y ?_
    intro hη0
    apply hy
    simp [hη0]]
  exact hu.eq_green_add_const_sub_sum_heights hd hc hb hd_drift hh hS x a

end OdometerRepresentation

end PeriodicGraph

end RandomSandpile
