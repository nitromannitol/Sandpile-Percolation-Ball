/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Symbol.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Connectivity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix


open SandpileBall

/-!
# The symbol of the Laplacian of a periodic directed graph

Let `G` be a `ℤ^d`-periodic directed multigraph with finite sets `F` of types and `A` of labels.
For a frequency `θ ∈ ℝ^d` and a vector `a : F → ℂ` of amplitudes, the wave
`x = (k, i) ↦ e^{i⟪k, θ⟫} a_i` on `ℤ^d × F` is carried by the incoming Laplacian `L` to another
wave of the same frequency. The matrix of `-L` on waves of frequency `θ` is the symbol `T θ`:
`(T θ a)_i = ∑_{b : tgt b = i} (a_i - e^{-i⟪shift b, θ⟫} a_{src b})`.

## Main definitions

* `PeriodicGraph.pairing`, `PeriodicGraph.phase`: the pairing `⟪k, θ⟫` and the phase `e^{i⟪k, θ⟫}`.
* `PeriodicGraph.wave`: the wave `e^{i⟪k, θ⟫} a_i`.
* `PeriodicGraph.symbol`: the symbol `T θ`, a complex matrix indexed by the types.
* `PeriodicGraph.laplacianT`: the transpose `L*` of the incoming Laplacian.

## Main results

* `PeriodicGraph.neg_laplacian_wave`: `-L (wave θ a) = wave θ (T θ a)`.
* `PeriodicGraph.symbol_mem_trigSpan`, `PeriodicGraph.continuous_symbol`,
  `PeriodicGraph.symbol_add_two_pi_mul`, `PeriodicGraph.symbol_neg`: the symbol is a
  trigonometric polynomial, continuous, `2π`-periodic in each coordinate, and
  `T (-θ)` is the entrywise conjugate of `T θ`.
* `PeriodicGraph.eq_zero_or_forall_exists_int`: for a connected, balanced graph with zero drift,
  if `T θ a = 0` then `a = 0` or `θ ∈ 2π ℤ^d`; hence `PeriodicGraph.det_symbol_ne_zero`.
* `PeriodicGraph.symbol_zero_mulVec_eq_zero_iff`: the kernel of `T 0` is the constants.
* `PeriodicGraph.neg_laplacianT_wave`: the symbol of `L*` is the conjugate transpose `(T θ)ᴴ`.
-/

namespace RandomSandpile

namespace PeriodicGraph

open Complex
open scoped Matrix

variable {d : ℕ} {F A : Type*}

/-! ### Pairings, phases and waves -/

/-- The pairing `⟪k, θ⟫` of a lattice vector with a frequency. -/
def pairing (k : Site d) (θ : Fin d → ℝ) : ℝ := ∑ j, (k j : ℝ) * θ j

/-- The phase `e^{i⟪k, θ⟫}`. -/
noncomputable def phase (k : Site d) (θ : Fin d → ℝ) : ℂ := Complex.exp ((pairing k θ : ℂ) * I)

/-- The wave `(k, i) ↦ e^{i⟪k, θ⟫} a_i` of frequency `θ` and amplitudes `a`. -/
noncomputable def wave (θ : Fin d → ℝ) (a : F → ℂ) (x : Site d × F) : ℂ := phase x.1 θ * a x.2

theorem pairing_add (k l : Site d) (θ : Fin d → ℝ) :
    pairing (k + l) θ = pairing k θ + pairing l θ := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

theorem pairing_neg (k : Site d) (θ : Fin d → ℝ) : pairing (-k) θ = -pairing k θ := by
  simp [pairing, Finset.sum_neg_distrib]

theorem pairing_zero (θ : Fin d → ℝ) : pairing (0 : Site d) θ = 0 := by simp [pairing]

theorem pairing_zero_right (k : Site d) : pairing k (0 : Fin d → ℝ) = 0 := by simp [pairing]

theorem pairing_neg_right (k : Site d) (θ : Fin d → ℝ) : pairing k (-θ) = -pairing k θ := by
  simp [pairing, Finset.sum_neg_distrib]

theorem pairing_unitVec (j : Fin d) (θ : Fin d → ℝ) : pairing (unitVec j) θ = θ j := by
  simp [pairing, unitVec, Pi.single_apply]

theorem phase_add (k l : Site d) (θ : Fin d → ℝ) :
    phase (k + l) θ = phase k θ * phase l θ := by
  unfold phase
  rw [pairing_add]
  push_cast
  rw [add_mul, Complex.exp_add]

theorem phase_zero (θ : Fin d → ℝ) : phase (0 : Site d) θ = 1 := by
  simp [phase, pairing_zero]

theorem phase_zero_right (k : Site d) : phase k (0 : Fin d → ℝ) = 1 := by
  simp [phase, pairing_zero_right]

theorem norm_phase (k : Site d) (θ : Fin d → ℝ) : ‖phase k θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_mul_phase_neg (k : Site d) (θ : Fin d → ℝ) : phase k θ * phase (-k) θ = 1 := by
  rw [← phase_add, add_neg_cancel, phase_zero]

theorem star_phase (k : Site d) (θ : Fin d → ℝ) : star (phase k θ) = phase (-k) θ := by
  change starRingEnd ℂ (phase k θ) = _
  unfold phase
  rw [← Complex.exp_conj, pairing_neg]
  congr 1
  simp

theorem phase_neg_right (k : Site d) (θ : Fin d → ℝ) :
    phase k (-θ) = star (phase k θ) := by
  rw [star_phase]
  unfold phase
  rw [pairing_neg_right, pairing_neg]

/-- Shifting a frequency by `2π m` with `m ∈ ℤ^d` does not change the phases. -/
theorem phase_add_two_pi_mul (k : Site d) (θ : Fin d → ℝ) (m : Fin d → ℤ) :
    phase k (θ + fun j => 2 * Real.pi * (m j : ℝ)) = phase k θ := by
  have h : pairing k (θ + fun j => 2 * Real.pi * (m j : ℝ)) =
      pairing k θ + ((∑ j, k j * m j : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold pairing
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold phase
  rw [h]
  have h2 : ((pairing k θ + ((∑ j, k j * m j : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I =
      (pairing k θ : ℂ) * I + ((∑ j, k j * m j : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Trigonometric polynomials -/

/-- The trigonometric polynomials in `θ`: the finite linear combinations of `e^{-i⟪z, θ⟫}`. -/
noncomputable def trigSpan (d : ℕ) : Submodule ℂ ((Fin d → ℝ) → ℂ) :=
  Submodule.span ℂ (Set.range fun z : Site d => fun θ : Fin d → ℝ => phase (-z) θ)

theorem phase_neg_mem_trigSpan (z : Site d) : (fun θ : Fin d → ℝ => phase (-z) θ) ∈ trigSpan d :=
  Submodule.subset_span ⟨z, rfl⟩

theorem one_mem_trigSpan : (fun _ : Fin d → ℝ => (1 : ℂ)) ∈ trigSpan d := by
  have := phase_neg_mem_trigSpan (d := d) 0
  simpa [phase_zero] using this

/-- An element of `trigSpan` is a finite sum `∑_z c_z e^{-i⟪z, θ⟫}`. -/
theorem exists_sum_of_mem_trigSpan {f : (Fin d → ℝ) → ℂ} (hf : f ∈ trigSpan d) :
    ∃ (s : Finset (Site d)) (c : Site d → ℂ), ∀ θ, f θ = ∑ z ∈ s, c z * phase (-z) θ := by
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hf
  refine ⟨c.support, fun z => c z, fun θ => ?_⟩
  rw [← hc]
  simp [Finsupp.sum, Finset.sum_apply]

theorem continuous_pairing (k : Site d) : Continuous fun θ : Fin d → ℝ => pairing k θ := by
  unfold pairing
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem continuous_phase (k : Site d) : Continuous fun θ : Fin d → ℝ => phase k θ := by
  unfold phase
  exact (Complex.continuous_ofReal.comp (continuous_pairing k)).mul continuous_const |>.cexp

/-! ### The symbol -/

section Symbol

variable [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)

/-- The symbol `T θ`: the matrix of `-L` on waves of frequency `θ`. -/
noncomputable def symbol (θ : Fin d → ℝ) : Matrix F F ℂ :=
  Matrix.of fun i j => ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
    ((if j = i then (1 : ℂ) else 0) - if j = G.src a then phase (-G.shift a) θ else 0)

/-- Each entry of the symbol is a trigonometric polynomial in `θ`. -/
theorem symbol_mem_trigSpan (i j : F) : (fun θ => G.symbol θ i j) ∈ trigSpan d := by
  have hfun : (fun θ => G.symbol θ i j) = ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
      fun θ : Fin d → ℝ => ((if j = i then (1 : ℂ) else 0) -
        if j = G.src a then phase (-G.shift a) θ else 0) := by
    funext θ
    rw [Finset.sum_apply]
    rfl
  rw [hfun]
  refine Submodule.sum_mem _ fun a _ => ?_
  split_ifs
  · exact (trigSpan d).sub_mem one_mem_trigSpan (phase_neg_mem_trigSpan _)
  · convert one_mem_trigSpan (d := d) using 1
    funext θ
    simp
  · convert (trigSpan d).neg_mem (phase_neg_mem_trigSpan (G.shift a)) using 1
    funext θ
    simp
  · convert (trigSpan d).zero_mem using 1
    funext θ
    simp

theorem continuous_symbol : Continuous fun θ : Fin d → ℝ => G.symbol θ := by
  refine continuous_matrix fun i j => ?_
  simp only [symbol, Matrix.of_apply]
  refine continuous_finsetSum _ fun a _ => continuous_const.sub ?_
  by_cases h : j = G.src a
  · simp only [h, ↓reduceIte]
    exact continuous_phase _
  · simp only [h, ↓reduceIte]
    exact continuous_const

/-- The symbol is `2π`-periodic: translating `θ` by `2π m`, `m ∈ ℤ^d`, does not change it. -/
theorem symbol_add_two_pi_mul (θ : Fin d → ℝ) (m : Fin d → ℤ) :
    G.symbol (θ + fun j => 2 * Real.pi * (m j : ℝ)) = G.symbol θ := by
  ext i j
  simp only [symbol, Matrix.of_apply, phase_add_two_pi_mul]

/-- The symbol is `2π`-periodic in each coordinate. -/
theorem symbol_update_add_two_pi (θ : Fin d → ℝ) (j : Fin d) :
    G.symbol (Function.update θ j (θ j + 2 * Real.pi)) = G.symbol θ := by
  have : Function.update θ j (θ j + 2 * Real.pi) =
      θ + fun l => 2 * Real.pi * ((Pi.single j (1 : ℤ) : Fin d → ℤ) l : ℝ) := by
    funext l
    by_cases h : l = j
    · subst h
      simp
    · simp [h]
  rw [this, symbol_add_two_pi_mul]

/-- The symbol at `-θ` is the entrywise conjugate of the symbol at `θ`. -/
theorem symbol_neg (θ : Fin d → ℝ) : G.symbol (-θ) = (G.symbol θ).map star := by
  ext i j
  simp only [symbol, Matrix.of_apply, Matrix.map_apply, star_sum, star_sub, star_one,
    star_zero, apply_ite star, phase_neg_right]

section Waves

variable [Fintype F]

theorem symbol_mulVec_apply (θ : Fin d → ℝ) (v : F → ℂ) (i : F) :
    (G.symbol θ).mulVec v i = ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
      (v i - phase (-G.shift a) θ * v (G.src a)) := by
  simp only [Matrix.mulVec, dotProduct, symbol, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- The incoming Laplacian carries a wave to the wave whose amplitudes are given by the symbol. -/
theorem neg_laplacian_wave (θ : Fin d → ℝ) (a : F → ℂ) :
    -G.laplacian (wave θ a) = wave θ ((G.symbol θ).mulVec a) := by
  funext x
  simp only [Pi.neg_apply, laplacian, wave, symbol_mulVec_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sub_eq_add_neg x.1 (G.shift b), phase_add]
  ring

/-! ### The kernel of the symbol -/

theorem normSq_sub_le {z w : ℂ} (h : Complex.normSq w ≤ Complex.normSq z) :
    Complex.normSq (z - w) ≤ 2 * Complex.normSq z - 2 * (z * starRingEnd ℂ w).re := by
  rw [Complex.normSq_sub]
  linarith

/-- Equality in the triangle inequality: if `T θ a = 0` and `i` is a type at which `a` has largest
modulus, then every incoming value `e^{-i⟪shift b, θ⟫} a_{src b}` equals `a_i`. -/
theorem eq_of_symbol_mulVec_eq_zero {θ : Fin d → ℝ} {a : F → ℂ}
    (h : (G.symbol θ).mulVec a = 0) {i : F} (hmax : ∀ j, ‖a j‖ ≤ ‖a i‖) {b : A}
    (hb : G.tgt b = i) : phase (-G.shift b) θ * a (G.src b) = a i := by
  obtain ⟨S, hS⟩ : ∃ S : Finset A, S = Finset.univ.filter (fun c => G.tgt c = i) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : A → ℂ, ∀ c, t c = phase (-G.shift c) θ * a (G.src c) :=
    ⟨_, fun _ => rfl⟩
  have h0 : ∑ c ∈ S, (a i - t c) = 0 := by
    have := congrFun h i
    rw [symbol_mulVec_apply, ← hS] at this
    simpa [ht] using this
  have hsum : ∑ c ∈ S, t c = (S.card : ℂ) * a i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_eq_zero] at h0
    exact h0.symm
  have hle_c : ∀ c, Complex.normSq (t c) ≤ Complex.normSq (a i) := by
    intro c
    have hn : ‖t c‖ ≤ ‖a i‖ := by
      rw [ht, norm_mul, norm_phase, one_mul]
      exact hmax _
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have e1 : ∑ c ∈ S, (a i * starRingEnd ℂ (t c)).re =
      (a i * starRingEnd ℂ (∑ c ∈ S, t c)).re := by
    rw [map_sum, Finset.mul_sum, Complex.re_sum]
  have e2 : (a i * starRingEnd ℂ (∑ c ∈ S, t c)).re = S.card * Complex.normSq (a i) := by
    rw [hsum, map_mul, map_natCast]
    have : a i * ((S.card : ℂ) * starRingEnd ℂ (a i)) =
        ((S.card * Complex.normSq (a i) : ℝ) : ℂ) := by
      have hm := Complex.mul_conj (a i)
      push_cast
      linear_combination (S.card : ℂ) * hm
    rw [this, Complex.ofReal_re]
  have hle : ∑ c ∈ S, Complex.normSq (a i - t c) ≤ 0 := by
    calc ∑ c ∈ S, Complex.normSq (a i - t c)
        ≤ ∑ c ∈ S, (2 * Complex.normSq (a i) - 2 * (a i * starRingEnd ℂ (t c)).re) :=
          Finset.sum_le_sum fun c _ => normSq_sub_le (hle_c c)
      _ = 2 * S.card * Complex.normSq (a i) -
          2 * (a i * starRingEnd ℂ (∑ c ∈ S, t c)).re := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, e1]
          ring
      _ = 0 := by rw [e2]; ring
  have hnn : ∀ c ∈ S, 0 ≤ Complex.normSq (a i - t c) := fun c _ => Complex.normSq_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hle (Finset.sum_nonneg hnn))
  have hbS : b ∈ S := by rw [hS]; simp [hb]
  have hb0 := Complex.normSq_eq_zero.1 (hz b hbS)
  calc phase (-G.shift b) θ * a (G.src b) = t b := (ht b).symm
    _ = a i := (sub_eq_zero.1 hb0).symm

/-- Along an arrow `x → y` into a vertex whose type has largest modulus, the wave takes the same
value at both ends, and the type of `x` also has largest modulus. -/
theorem wave_eq_of_arrow {θ : Fin d → ℝ} {a : F → ℂ} (h : (G.symbol θ).mulVec a = 0) {i : F}
    (hmax : ∀ j, ‖a j‖ ≤ ‖a i‖) {x y : Site d × F} (hxy : G.Arrow x y) (hy : ‖a y.2‖ = ‖a i‖) :
    wave θ a x = wave θ a y ∧ ‖a x.2‖ = ‖a i‖ := by
  obtain ⟨b, hb1, hb2, hb3⟩ := hxy
  have key := G.eq_of_symbol_mulVec_eq_zero h (i := y.2) (fun j => by rw [hy]; exact hmax j) hb2
  constructor
  · simp only [wave]
    rw [hb3, phase_add, ← key, hb1]
    have hm := phase_mul_phase_neg (G.shift b) θ
    linear_combination (-(phase x.1 θ * a x.2)) * hm
  · rw [← hb1, ← hy, ← key, norm_mul, norm_phase, one_mul]

/-- If `T θ a = 0` for a connected, balanced graph with zero drift, the wave `wave θ a` is constant
on `ℤ^d × F` (its value is `a_i` for a type `i` of largest modulus). -/
theorem wave_eq_wave_zero (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift)
    {θ : Fin d → ℝ} {a : F → ℂ} (h : (G.symbol θ).mulVec a = 0) {i : F}
    (hmax : ∀ j, ‖a j‖ ≤ ‖a i‖) (x : Site d × F) : wave θ a x = wave θ a (0, i) := by
  have key : ∀ x, Relation.ReflTransGen G.Arrow x (0, i) →
      wave θ a x = wave θ a (0, i) ∧ ‖a x.2‖ = ‖a i‖ := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨rfl, rfl⟩
    | @head u v hxy _ ih =>
      obtain ⟨h1, h2⟩ := G.wave_eq_of_arrow h hmax hxy ih.2
      exact ⟨h1.trans ih.1, h2⟩
  exact (key x (G.reflTransGen_arrow hc hb hd x (0, i))).1

/-- The core of the kernel computation: a nonzero solution of `T θ a = 0` has a type `i` with
`a_i ≠ 0` such that `e^{i⟪k, θ⟫} a_j = a_i` for all `k` and `j`. -/
theorem exists_phase_mul_eq (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift)
    {θ : Fin d → ℝ} {a : F → ℂ} (h : (G.symbol θ).mulVec a = 0) (ha : a ≠ 0) :
    ∃ i, a i ≠ 0 ∧ ∀ (k : Site d) (j : F), phase k θ * a j = a i := by
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 ha
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖a j‖) ⟨j0, Finset.mem_univ _⟩
  have hmax : ∀ j, ‖a j‖ ≤ ‖a i‖ := fun j => hi j (Finset.mem_univ _)
  refine ⟨i, ?_, fun k j => ?_⟩
  · intro hai
    have := hmax j0
    rw [hai, norm_zero] at this
    exact hj0 (norm_le_zero_iff.1 this)
  · have := G.wave_eq_wave_zero hc hb hd h hmax (k, j)
    simpa [wave, phase_zero] using this

/-- If `T θ a = 0` for a connected, balanced graph with zero drift, then `a = 0` or every
coordinate of `θ` is an integer multiple of `2π`. -/
theorem eq_zero_or_forall_exists_int (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {θ : Fin d → ℝ} {a : F → ℂ} (h : (G.symbol θ).mulVec a = 0) :
    a = 0 ∨ ∀ j, ∃ n : ℤ, θ j = 2 * Real.pi * n := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  obtain ⟨i, hi, hall⟩ := G.exists_phase_mul_eq hc hb hd h ha
  intro j
  have h1 : phase (unitVec j) θ = 1 := by
    have := hall (unitVec j) i
    exact mul_right_cancel₀ hi (this.trans (one_mul _).symm)
  rw [phase, pairing_unitVec, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, ?_⟩
  have : (θ j : ℂ) = ((2 * Real.pi * n : ℝ) : ℂ) := by
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]
    ring
  exact Complex.ofReal_injective this

/-- The symbol is invertible away from `2π ℤ^d`: its determinant does not vanish. -/
theorem det_symbol_ne_zero (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift)
    {θ : Fin d → ℝ} (hθ : ¬ ∀ j, ∃ n : ℤ, θ j = 2 * Real.pi * n) : (G.symbol θ).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rcases G.eq_zero_or_forall_exists_int hc hb hd hmul with h | h
  · exact hv h
  · exact hθ h

theorem isUnit_symbol (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift)
    {θ : Fin d → ℝ} (hθ : ¬ ∀ j, ∃ n : ℤ, θ j = 2 * Real.pi * n) : IsUnit (G.symbol θ) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (G.det_symbol_ne_zero hc hb hd hθ))

/-- At `θ = 0` the kernel of the symbol is the constants. -/
theorem symbol_zero_mulVec_eq_zero_iff (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {a : F → ℂ} :
    (G.symbol 0).mulVec a = 0 ↔ ∃ c : ℂ, a = fun _ => c := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ⟨0, ha⟩
    obtain ⟨i, -, hall⟩ := G.exists_phase_mul_eq hc hb hd h ha
    refine ⟨a i, funext fun j => ?_⟩
    simpa [phase_zero] using hall 0 j
  · rintro ⟨c, rfl⟩
    funext i
    simp [symbol_mulVec_apply, phase_zero_right]

/-! ### The outgoing symbol -/

/-- The transpose `L*` of the incoming Laplacian: `(L* p)(y) = ∑_{y → x} p x - D⁻(y) p(y)`, where
`D⁻` is the number of arrows entering `y`. For a balanced graph this is `∑_{y → x} (p x - p y)`. -/
def laplacianT {M : Type*} [AddCommGroup M] (p : Site d × F → M) (y : Site d × F) : M :=
  ∑ a ∈ Finset.univ.filter (fun a => G.src a = y.2), p (y.1 + G.shift a, G.tgt a) -
    G.inDeg y.2 • p y

theorem symbol_conjTranspose_mulVec_apply (θ : Fin d → ℝ) (b : F → ℂ) (i : F) :
    (G.symbol θ)ᴴ.mulVec b i = (G.inDeg i : ℂ) * b i -
      ∑ a ∈ Finset.univ.filter (fun a => G.src a = i), phase (G.shift a) θ * b (G.tgt a) := by
  have hT : ∀ i j, G.symbol θ i j = ∑ a, if G.tgt a = i then
      ((if j = i then (1 : ℂ) else 0) - if j = G.src a then phase (-G.shift a) θ else 0)
      else 0 := by
    intro i j
    simp only [symbol, Matrix.of_apply, Finset.sum_filter]
  have h1 : ∑ a, (if i = G.tgt a then (1 : ℂ) else 0) * b (G.tgt a) = (G.inDeg i : ℂ) * b i := by
    rw [inDeg, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.tgt a = i
    · simp [h]
    · simp [h, Ne.symm h]
  have h2 : ∑ a, (if i = G.src a then phase (G.shift a) θ else 0) * b (G.tgt a) =
      ∑ a ∈ Finset.univ.filter (fun a => G.src a = i), phase (G.shift a) θ * b (G.tgt a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.src a = i
    · simp [h]
    · simp [h, Ne.symm h]
  have h3 : ∀ a, ∑ j, (if G.tgt a = j then ((if i = j then (1 : ℂ) else 0) -
      if i = G.src a then phase (G.shift a) θ else 0) else 0) * b j =
      (if i = G.tgt a then (1 : ℂ) else 0) * b (G.tgt a) -
        (if i = G.src a then phase (G.shift a) θ else 0) * b (G.tgt a) := by
    intro a
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hT, star_sum, apply_ite star,
    star_sub, star_one, star_zero, star_phase, neg_neg, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ => h3 a).trans ?_
  rw [Finset.sum_sub_distrib, h1, h2]

/-- The outgoing symbol: the matrix of `-L*` on waves is the conjugate transpose of `T θ`. -/
theorem neg_laplacianT_wave (θ : Fin d → ℝ) (b : F → ℂ) :
    -G.laplacianT (wave θ b) = wave θ ((G.symbol θ)ᴴ.mulVec b) := by
  funext y
  have hs : ∑ a ∈ Finset.univ.filter (fun a => G.src a = y.2),
      phase (y.1 + G.shift a) θ * b (G.tgt a) =
      phase y.1 θ * ∑ a ∈ Finset.univ.filter (fun a => G.src a = y.2),
        phase (G.shift a) θ * b (G.tgt a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [phase_add]; ring
  simp only [Pi.neg_apply, laplacianT, wave, symbol_conjTranspose_mulVec_apply, nsmul_eq_mul, hs]
  ring

end Waves

end Symbol

end PeriodicGraph

end RandomSandpile
