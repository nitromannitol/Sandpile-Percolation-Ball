/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/GreenAsymptotics.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Green
import RandomSandpile.Periodic.FourierDecay
import RandomSandpile.Periodic.SymbolDerivative


open SandpileBall

/-!
# Asymptotics and sign of the Green function (Proposition 4.1(b), (c))

For a connected, balanced `ℤ^d`-periodic directed multigraph `G` with zero drift, `d ≥ 2`, finite
nonempty set of types `F`, and harmonic offsets `c`, let `B = G.bMatrix c` be the positive definite
matrix of (1.2) and `Φ = ellipticFundamentalSolution (G.bMatrix_posDef hc c)` be the fundamental
solution of `-B : D²`.

This file proves Steps 4 and 5 of Proposition 4.1 of the note on periodic digraphs:
* Decay of the Fourier remainder `E_{ij}(k) = O((1 + ‖k‖)^{1-d})`.
* Proposition 4.1(b): `|G_{ij}(k) - Φ(k)| ≤ C / ‖k‖^{d-1}` for `k ≠ 0`.
* Proposition 4.1(c): `0 ≤ G(x, y)` for `d ≥ 3`.

## Main results

* `PeriodicGraph.exists_norm_greenRemainder_le`: the remainder satisfies
  `‖G.greenRemainder hc c i j k‖ ≤ C / (1 + ‖toEuclidean k‖) ^ (d - 1)` uniformly in `i, j : F`.
* `PeriodicGraph.exists_abs_greenKernel_sub_ellipticFundamentalSolution_le`,
  `PeriodicGraph.exists_abs_green_sub_ellipticFundamentalSolution_le`: Proposition 4.1(b),
  `|G_{ij}(k) - Φ(k)| ≤ C / ‖toEuclidean k‖ ^ (d - 1)` for `k ≠ 0`.
* `PeriodicGraph.tendsto_green_cofinite`: for `d ≥ 3`, `G(·, y) → 0` along `cofinite`.
* `PeriodicGraph.green_nonneg`, `PeriodicGraph.greenKernel_nonneg`: Proposition 4.1(c),
  `0 ≤ G(x, y)` for `d ≥ 3`.
-/

namespace RandomSandpile

namespace PeriodicGraph

open MeasureTheory Real Set Filter Topology Metric Complex
open scoped Matrix ContDiff

variable {d : ℕ} {F A : Type*}

/-! ### Smoothness of the symbol and remainder decay (Proposition 4.1, Step 4) -/

section RemainderDecay

variable [Fintype A] (G : PeriodicGraph d F A)

/-- Each entry `θ ↦ G.symbol θ i j` is smooth on `ℝ^d`. -/
theorem contDiff_symbol_apply [DecidableEq F] {n : WithTop ℕ∞} (i j : F) :
    ContDiff ℝ n (fun θ : Fin d → ℝ => G.symbol θ i j) := by
  simp only [symbol, Matrix.of_apply]
  refine ContDiff.sum fun a _ => contDiff_const.sub ?_
  by_cases h : j = G.src a
  · simp only [h, ↓reduceIte]
    exact contDiff_phase _
  · simp only [h, ↓reduceIte]
    exact contDiff_const

/-- Each entry `θ ↦ (G.symbol θ)⁻¹ i j` is smooth away from `2π ℤ^d` (Proposition 4.1, Step 4). -/
theorem contDiffAt_symbol_inv_entry [Fintype F] [DecidableEq F]
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {θ : Fin d → ℝ} (hθ : ¬ ∀ j, ∃ n : ℤ, θ j = 2 * Real.pi * n) (i j : F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun φ : Fin d → ℝ => (G.symbol φ)⁻¹ i j) θ := by
  let U : Set (Fin d → ℝ) := {φ | (G.symbol φ).det ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage G.continuous_symbol.matrix_det
  have hθ_mem : θ ∈ U := G.det_symbol_ne_zero hc hb hd_drift hθ
  have hOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun φ : Fin d → ℝ => (G.symbol φ)⁻¹ i j) U :=
    contDiffOn_matrix_inv_entry (fun r s => G.contDiff_symbol_apply r s) (fun _ h => h) i j
  exact hOn.contDiffAt (hU_open.mem_nhds hθ_mem)

/-- Entrywise decay of the Fourier remainder `E_{ij}(k) = O((1 + ‖k‖)^{1-d})`
(Proposition 4.1, Step 4). -/
theorem exists_norm_greenRemainder_le_entry [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i j : F) :
    ∃ C ≥ 0, ∀ k : Site d,
      ‖G.greenRemainder hc c i j k‖ ≤ C / (1 + ‖toEuclidean k‖) ^ (d - 1) := by
  let M₁ : (Fin d → ℝ) → ℂ := fun θ => (G.symbol θ)⁻¹ i j
  let M₂ : (Fin d → ℝ) → ℂ := fun θ =>
    ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ)
  have hM₁_per : ∀ (θ : Fin d → ℝ) (l : Fin d),
      M₁ (Function.update θ l (θ l + 2 * Real.pi)) = M₁ θ := by
    intro θ l
    simp only [M₁, G.symbol_update_add_two_pi]
  have hM₁_smooth : ∀ θ : Fin d → ℝ, (¬ ∀ l, ∃ n : ℤ, θ l = 2 * Real.pi * n) →
      ContDiffAt ℝ (⊤ : ℕ∞) M₁ θ :=
    fun θ hθ => G.contDiffAt_symbol_inv_entry hc hb hd_drift hθ i j
  have hM₂_smooth : ∀ θ : Fin d → ℝ, θ ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) M₂ θ := by
    intro θ hθ
    have hρ : ContDiffAt ℝ (⊤ : ℕ∞) (G.greenCutoff hc c) θ :=
      (contDiff_scalarCutoff (contDiff_scalarCutoffProfile (G.bMatrix_posDef hc c))).contDiffAt
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (G.symbolQuadForm c) θ :=
      (contDiff_scalarQuadForm (G.bMatrix c)).contDiffAt
    have hp_ne : G.symbolQuadForm c θ ≠ 0 := (G.symbolQuadForm_pos hc c hθ).ne'
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ (hρ.div hp hp_ne)
  have hM₂_supp : tsupport M₂ ⊆ Set.pi Set.univ fun _ => Set.Ioo (-Real.pi) Real.pi := by
    have hsub : Function.support M₂ ⊆ Function.support (G.greenCutoff hc c) := by
      intro θ hθ
      simp only [Function.mem_support, M₂] at hθ ⊢
      intro h0
      apply hθ
      simp [h0]
    have htsub : tsupport M₂ ⊆ tsupport (G.greenCutoff hc c) := closure_mono hsub
    intro θ hθ l _
    exact mem_Ioo_pi_of_mem_tsupport_scalarCutoff_profile (G.bMatrix_posDef hc c) (htsub hθ) l
  obtain ⟨δ₁, hδ₁_pos, hρ1⟩ := Metric.eventually_nhds_iff.1
    (scalarCutoff_profile_eventuallyEq_one (G.bMatrix_posDef hc c))
  obtain ⟨δ₂, hδ₂_pos, hderiv⟩ :=
    G.exists_norm_iteratedFDeriv_symbol_inv_entry_sub_le hc hb hd_drift hh
  choose Ca hCa_pos hCa_bound using hderiv
  let δ : ℝ := min (δ₁ / 2) δ₂
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) hδ₂_pos
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hδ_le_δ₂ : δ ≤ δ₂ := min_le_right _ _
  let C : ℝ := ∑ a ∈ Finset.range (d + 1), Ca a
  have hbound : ∀ a ≤ d, ∀ θ : Fin d → ℝ, 0 < ‖θ‖ → ‖θ‖ ≤ δ →
      ‖iteratedFDeriv ℝ a (fun φ => M₁ φ - M₂ φ) θ‖ ≤ C / ‖θ‖ ^ (1 + a) := by
    intro a ha θ hθ_pos hθ_le
    have hθ_ball : θ ∈ Metric.ball (0 : Fin d → ℝ) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hθ_le.trans_lt hδ_lt_δ₁
    have hev : (fun φ => M₁ φ - M₂ φ) =ᶠ[𝓝 θ]
        fun φ => (G.symbol φ)⁻¹ i j - ((G.symbolQuadForm c φ : ℝ) : ℂ)⁻¹ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hθ_ball] with φ hφ
      have hρφ : G.greenCutoff hc c φ = 1 := hρ1 (Metric.mem_ball.1 hφ)
      simp only [M₁, M₂, hρφ, one_div, Complex.ofReal_inv]
    rw [(hev.iteratedFDeriv ℝ a).eq_of_nhds]
    have hCa_le : Ca a ≤ C :=
      Finset.single_le_sum (f := Ca) (fun b _ => (hCa_pos b).le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le ha))
    exact (hCa_bound a θ hθ_pos (hθ_le.trans hδ_le_δ₂) i j).trans
      (div_le_div_of_nonneg_right hCa_le (pow_nonneg hθ_pos.le _))
  obtain ⟨_, C', hC'_nn, hdecay⟩ :=
    integrableOn_and_exists_norm_integral_fourierCube_phase_mul_le hd
      hM₁_per hM₁_smooth hM₂_smooth hM₂_supp hδ_pos hbound
  have hpi_pos : 0 < ((2 * Real.pi) ^ d)⁻¹ := by positivity
  refine ⟨((2 * Real.pi) ^ d)⁻¹ * C', mul_nonneg hpi_pos.le hC'_nn, fun k => ?_⟩
  unfold greenRemainder
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi_pos, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hdecay k) hpi_pos.le

/-- Uniform decay of the Fourier remainder `E_{ij}(k) = O((1 + ‖k‖)^{1-d})` across all types
`i, j : F` (Proposition 4.1, Step 4). -/
theorem exists_norm_greenRemainder_le [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ C ≥ 0, ∀ (i j : F) (k : Site d),
      ‖G.greenRemainder hc c i j k‖ ≤ C / (1 + ‖toEuclidean k‖) ^ (d - 1) := by
  have hall : ∀ i j : F, ∃ C ≥ 0, ∀ k : Site d,
      ‖G.greenRemainder hc c i j k‖ ≤ C / (1 + ‖toEuclidean k‖) ^ (d - 1) :=
    fun i j => G.exists_norm_greenRemainder_le_entry hd hc hb hd_drift hh i j
  choose Cij hCij_nn hCij using hall
  let C : ℝ := ∑ i : F, ∑ j : F, Cij i j
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCij_nn i j
  refine ⟨C, hC_nn, fun i j k => ?_⟩
  have hle : Cij i j ≤ C := by
    have h1 : Cij i j ≤ ∑ j' : F, Cij i j' :=
      Finset.single_le_sum (f := fun j' => Cij i j') (fun j' _ => hCij_nn i j') (Finset.mem_univ j)
    have h2 : ∑ j' : F, Cij i j' ≤ ∑ i' : F, ∑ j' : F, Cij i' j' :=
      Finset.single_le_sum (f := fun i' => ∑ j' : F, Cij i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hCij_nn i' j') (Finset.mem_univ i)
    exact h1.trans h2
  exact (hCij i j k).trans (div_le_div_of_nonneg_right hle (by positivity))

end RemainderDecay

/-! ### Asymptotics of the Green kernel (Proposition 4.1(b)) -/

section Asymptotics

variable [Fintype A] (G : PeriodicGraph d F A)

/-- **Proposition 4.1(b)**: for `d ≥ 2`, there exists `C ≥ 0` such that for all types `i, j : F`
and all nonzero sites `k : Site d`,
`|G_{ij}(k) - Φ(k)| ≤ C / ‖toEuclidean k‖ ^ (d - 1)`,
where `Φ = ellipticFundamentalSolution (G.bMatrix_posDef hc c)`. -/
theorem exists_abs_greenKernel_sub_ellipticFundamentalSolution_le
    [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ C ≥ 0, ∀ (i j : F) (k : Site d), k ≠ 0 →
      |G.greenKernel hd hc c i j k -
          ellipticFundamentalSolution (G.bMatrix_posDef hc c) (toEuclidean k)| ≤
        C / ‖toEuclidean k‖ ^ (d - 1) := by
  obtain ⟨C₁, hC₁_nn, hH0⟩ := G.greenConst_spec hd hc c (d - 1)
  obtain ⟨C₂, hC₂_nn, hE⟩ := G.exists_norm_greenRemainder_le hd hc hb hd_drift hh
  let C : ℝ := C₁ * (√(d : ℝ)) ^ (d - 1) + C₂
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun i j k hk => ?_⟩
  let X : Fin d → ℝ := fun l => (k l : ℝ)
  have hX_ge_one : 1 ≤ ‖X‖ := by
    have hne : ∃ l : Fin d, k l ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext h)
    obtain ⟨l, hl⟩ := hne
    have h1 : (1 : ℝ) ≤ |(k l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
    exact h1.trans (by simpa [Real.norm_eq_abs, X] using norm_le_pi_norm X l)
  have hX_pos : 0 < ‖X‖ := lt_of_lt_of_le zero_lt_one hX_ge_one
  have hk_euc_ne : toEuclidean k ≠ 0 := by
    intro h0
    exact hk (toEuclidean_injective (by simpa using h0))
  have hnorm_pos : 0 < ‖toEuclidean k‖ := norm_pos_iff.2 hk_euc_ne
  have hnorm_le : ‖toEuclidean k‖ ≤ √(d : ℝ) * ‖X‖ := by
    have hsq : ‖toEuclidean k‖ ^ 2 ≤ (√(d : ℝ) * ‖X‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ l : Fin d, ‖toEuclidean k l‖ ^ 2
          ≤ ∑ _l : Fin d, ‖X‖ ^ 2 := by
            refine Finset.sum_le_sum fun l _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _)
              (by simpa [toEuclidean_apply, X] using norm_le_pi_norm X l) 2
        _ = (d : ℝ) * ‖X‖ ^ 2 := by simp
    nlinarith [norm_nonneg (toEuclidean k), mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (norm_nonneg X)]
  have hH0_bound :
      |scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c)) X +
          G.greenConst hd hc c -
          ellipticFundamentalSolution (G.bMatrix_posDef hc c) (WithLp.toLp 2 X)| ≤
        (C₁ * (√(d : ℝ)) ^ (d - 1)) / ‖toEuclidean k‖ ^ (d - 1) := by
    refine (hH0 X hX_ge_one).trans ?_
    rw [div_le_div_iff₀ (pow_pos hX_pos _) (pow_pos hnorm_pos _)]
    have hpow : ‖toEuclidean k‖ ^ (d - 1) ≤ (√(d : ℝ) * ‖X‖) ^ (d - 1) :=
      pow_le_pow_left₀ hnorm_pos.le hnorm_le (d - 1)
    calc C₁ * ‖toEuclidean k‖ ^ (d - 1)
        ≤ C₁ * (√(d : ℝ) * ‖X‖) ^ (d - 1) := mul_le_mul_of_nonneg_left hpow hC₁_nn
      _ = C₁ * (√(d : ℝ)) ^ (d - 1) * ‖X‖ ^ (d - 1) := by rw [mul_pow]; ring
  have hE_bound :
      |(G.greenRemainder hc c i j k).re| ≤ C₂ / ‖toEuclidean k‖ ^ (d - 1) := by
    calc |(G.greenRemainder hc c i j k).re|
        ≤ ‖G.greenRemainder hc c i j k‖ := Complex.abs_re_le_norm _
      _ ≤ C₂ / (1 + ‖toEuclidean k‖) ^ (d - 1) := hE i j k
      _ ≤ C₂ / ‖toEuclidean k‖ ^ (d - 1) :=
          div_le_div_of_nonneg_left hC₂_nn (pow_pos hnorm_pos _)
            (pow_le_pow_left₀ hnorm_pos.le (by linarith) _)
  have hsplit : G.greenKernel hd hc c i j k -
        ellipticFundamentalSolution (G.bMatrix_posDef hc c) (toEuclidean k) =
      (scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c)) X +
          G.greenConst hd hc c -
          ellipticFundamentalSolution (G.bMatrix_posDef hc c) (WithLp.toLp 2 X)) +
        (G.greenRemainder hc c i j k).re := by
    simp only [greenKernel, SandpileBall.toEuclidean, X]
    ring
  rw [hsplit]
  calc |(scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c)) X +
            G.greenConst hd hc c -
            ellipticFundamentalSolution (G.bMatrix_posDef hc c) (WithLp.toLp 2 X)) +
          (G.greenRemainder hc c i j k).re|
      ≤ |scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c)) X +
            G.greenConst hd hc c -
            ellipticFundamentalSolution (G.bMatrix_posDef hc c) (WithLp.toLp 2 X)| +
          |(G.greenRemainder hc c i j k).re| := abs_add_le _ _
    _ ≤ (C₁ * (√(d : ℝ)) ^ (d - 1)) / ‖toEuclidean k‖ ^ (d - 1) +
          C₂ / ‖toEuclidean k‖ ^ (d - 1) := add_le_add hH0_bound hE_bound
    _ = C / ‖toEuclidean k‖ ^ (d - 1) := (add_div _ _ _).symm

/-- **Proposition 4.1(b)** (vertex form): for `d ≥ 2`, there exists `C ≥ 0` such that for all
vertices `x, y ∈ ℤ^d × F` with `x.1 ≠ y.1`,
`|G(x, y) - Φ(x.1 - y.1)| ≤ C / ‖toEuclidean (x.1 - y.1)‖ ^ (d - 1)`. -/
theorem exists_abs_green_sub_ellipticFundamentalSolution_le
    [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ C ≥ 0, ∀ x y : Site d × F, x.1 ≠ y.1 →
      |G.green hd hc c x y -
          ellipticFundamentalSolution (G.bMatrix_posDef hc c) (toEuclidean (x.1 - y.1))| ≤
        C / ‖toEuclidean (x.1 - y.1)‖ ^ (d - 1) := by
  obtain ⟨C, hC_nn, hC⟩ :=
    G.exists_abs_greenKernel_sub_ellipticFundamentalSolution_le hd hc hb hd_drift hh
  exact ⟨C, hC_nn, fun x y hxy => hC x.2 y.2 (x.1 - y.1) (sub_ne_zero.2 hxy)⟩

end Asymptotics

/-! ### Nonnegativity of the Green function for `d ≥ 3` (Proposition 4.1(c), Step 5) -/

section Sign

variable [Fintype A] (G : PeriodicGraph d F A)

/-- The Euclidean distance `‖toEuclidean (x.1 - y.1)‖` tends to `+∞` along `cofinite` on
`ℤ^d × F` when `F` is finite. -/
theorem tendsto_norm_toEuclidean_sub_cofinite [Fintype F] (y : Site d × F) :
    Tendsto (fun x : Site d × F => ‖toEuclidean (x.1 - y.1)‖) cofinite atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  rw [eventually_cofinite]
  have hsub : {x : Site d × F | ¬ M ≤ ‖toEuclidean (x.1 - y.1)‖} ⊆
      (Set.pi Set.univ fun l : Fin d =>
          Set.Icc (y.1 l - ⌈max M 0⌉) (y.1 l + ⌈max M 0⌉)) ×ˢ Set.univ := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_le] at hx
    refine ⟨fun l _ => ?_, Set.mem_univ _⟩
    have hsq : |((x.1 - y.1) l : ℝ)| ^ 2 ≤ ‖toEuclidean (x.1 - y.1)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hle := Finset.single_le_sum (f := fun j : Fin d => ‖toEuclidean (x.1 - y.1) j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ l)
      simpa [toEuclidean_apply, Real.norm_eq_abs] using hle
    have hcoord : |((x.1 - y.1) l : ℝ)| ≤ ‖toEuclidean (x.1 - y.1)‖ := by
      nlinarith [abs_nonneg ((x.1 - y.1) l : ℝ), norm_nonneg (toEuclidean (x.1 - y.1))]
    have hlt : |(x.1 l : ℝ) - (y.1 l : ℝ)| < M := by
      simpa [Pi.sub_apply, Int.cast_sub] using hcoord.trans_lt hx
    have hleM : |(x.1 l : ℝ) - (y.1 l : ℝ)| ≤ (⌈max M 0⌉ : ℝ) :=
      hlt.le.trans ((le_max_left M 0).trans (Int.le_ceil _))
    have habs : |x.1 l - y.1 l| ≤ ⌈max M 0⌉ := by
      exact_mod_cast (by simpa [Int.cast_abs, Int.cast_sub] using hleM :
        ((|x.1 l - y.1 l| : ℤ) : ℝ) ≤ (⌈max M 0⌉ : ℝ))
    rw [abs_le] at habs
    exact ⟨by omega, by omega⟩
  have hfin : ((Set.pi Set.univ fun l : Fin d =>
        Set.Icc (y.1 l - ⌈max M 0⌉) (y.1 l + ⌈max M 0⌉)) ×ˢ (Set.univ : Set F)).Finite :=
    (Set.Finite.pi fun _ => Set.finite_Icc _ _).prod Set.finite_univ
  exact hfin.subset hsub

/-- In dimension `d ≥ 3`, `G(·, y)` tends to `0` at infinity (Proposition 4.1, Step 5). -/
theorem tendsto_green_cofinite [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 3 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (y : Site d × F) :
    Tendsto (fun x : Site d × F => G.green (by omega) hc c x y) cofinite (𝓝 0) := by
  have hd2 : 2 ≤ d := by omega
  let hB := G.bMatrix_posDef hc c
  let Φ : Space d → ℝ := ellipticFundamentalSolution hB
  have hnorm : Tendsto (fun x : Site d × F => ‖toEuclidean (x.1 - y.1)‖) cofinite atTop :=
    tendsto_norm_toEuclidean_sub_cofinite y
  -- Step 1: `Φ(x.1 - y.1) → 0` along `cofinite` since `d ≥ 3`.
  have hΦ : Tendsto (fun x : Site d × F => Φ (toEuclidean (x.1 - y.1))) cofinite (𝓝 0) := by
    let T : Space d →L[ℝ] Space d := (ellipticSqrtCLE hB).toContinuousLinearMap
    have hT_pos : 0 < ‖T‖ + 1 := by positivity
    have hnorm_symm :
        Tendsto (fun x : Site d × F => ‖(ellipticSqrtEquiv hB).symm (toEuclidean (x.1 - y.1))‖)
          cofinite atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (hnorm.atTop_div_const hT_pos)
      rw [div_le_iff₀ hT_pos]
      have h1 : ‖toEuclidean (x.1 - y.1)‖ =
          ‖T ((ellipticSqrtEquiv hB).symm (toEuclidean (x.1 - y.1)))‖ := by
        change ‖toEuclidean (x.1 - y.1)‖ =
          ‖ellipticSqrtEquiv hB ((ellipticSqrtEquiv hB).symm (toEuclidean (x.1 - y.1)))‖
        rw [LinearEquiv.apply_symm_apply]
      calc ‖toEuclidean (x.1 - y.1)‖
          = ‖T ((ellipticSqrtEquiv hB).symm (toEuclidean (x.1 - y.1)))‖ := h1
        _ ≤ ‖T‖ * ‖(ellipticSqrtEquiv hB).symm (toEuclidean (x.1 - y.1))‖ := T.le_opNorm _
        _ ≤ (‖T‖ + 1) * ‖(ellipticSqrtEquiv hB).symm (toEuclidean (x.1 - y.1))‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = ‖(ellipticSqrtEquiv hB).symm (toEuclidean (x.1 - y.1))‖ * (‖T‖ + 1) := mul_comm _ _
    have hΓ : Tendsto (fundamentalSolution d 1) atTop (𝓝 0) := by
      have hpow : Tendsto (fun r : ℝ => (r ^ (d - 2))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : d - 2 ≠ 0))
      have hdiv : Tendsto
          (fun r : ℝ => (r ^ (d - 2))⁻¹ / ((d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d * 1))
          atTop (𝓝 0) := by
        simpa using hpow.div_const ((d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d * 1)
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [fundamentalSolution, show d ≠ 2 by omega, ↓reduceIte]
      have hexp : (2 : ℝ) - (d : ℝ) = -((d - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd2]
        ring
      rw [hexp, Real.rpow_neg hr.le, Real.rpow_natCast]
    have hmul : Tendsto (fun x : Site d × F =>
          (√(G.bMatrix c).det)⁻¹ *
            fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm (toEuclidean (x.1 - y.1))‖)
        cofinite (𝓝 0) := by
      simpa using (hΓ.comp hnorm_symm).const_mul (√(G.bMatrix c).det)⁻¹
    exact hmul
  -- Step 2: `G(x, y) - Φ(x.1 - y.1) → 0` along `cofinite` by Proposition 4.1(b).
  obtain ⟨C, _, hbound⟩ :=
    G.exists_abs_green_sub_ellipticFundamentalSolution_le hd2 hc hb hd_drift hh
  have hev_ne : ∀ᶠ x : Site d × F in cofinite, x.1 ≠ y.1 := by
    rw [eventually_cofinite]
    have hsub : {x : Site d × F | ¬ x.1 ≠ y.1} ⊆ ({y.1} : Set (Site d)) ×ˢ Set.univ := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_not] at hx
      exact ⟨hx, Set.mem_univ _⟩
    exact ((Set.finite_singleton y.1).prod Set.finite_univ).subset hsub
  have herr_tendsto :
      Tendsto (fun x : Site d × F => C / ‖toEuclidean (x.1 - y.1)‖ ^ (d - 1)) cofinite (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by omega : d - 1 ≠ 0)).comp hnorm)).const_mul C
  have hdiff : Tendsto
      (fun x : Site d × F => G.green hd2 hc c x y - Φ (toEuclidean (x.1 - y.1)))
      cofinite (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_tendsto
    filter_upwards [hev_ne] with x hx
    rw [Real.norm_eq_abs]
    exact hbound x y hx
  simpa using hdiff.add hΦ

/-- **Proposition 4.1(c)**: in dimension `d ≥ 3`, the Green function is nonnegative:
`0 ≤ G(x, y)` for all `x, y ∈ ℤ^d × F`. -/
theorem green_nonneg [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 3 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (x y : Site d × F) :
    0 ≤ G.green (by omega) hc c x y :=
  nonneg_of_neg_laplacian_eq_delta_of_tendsto_cofinite hc hb hd_drift (by omega)
    (G.neg_laplacian_green (by omega) hc hb hd_drift hh y)
    (G.tendsto_green_cofinite hd hc hb hd_drift hh y) x

/-- **Proposition 4.1(c)** (kernel form): in dimension `d ≥ 3`, `0 ≤ G_{ij}(k)` for all
`i, j : F` and `k : Site d`. -/
theorem greenKernel_nonneg [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 3 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i j : F) (k : Site d) :
    0 ≤ G.greenKernel (by omega) hc c i j k := by
  have h := G.green_nonneg hd hc hb hd_drift hh (k, i) (0, j)
  simpa [green] using h

end Sign

end PeriodicGraph

end RandomSandpile
