import SandpilePercolationBall.Walk.Diffusivity

/-!
# The diffusivity of the walk on the full lattice

When every bond is open, the walk is the continuous-time simple random walk on `ℤ^d` with rate
one along each bond. Plane waves are eigenfunctions of its generator:
`L e_ξ = (∑ᵢ (2 - 2 cos ξᵢ)) e_ξ` where `e_ξ(x) = exp(i ⟪ξ, x⟫)`, hence
`exp(-tL) e_ξ (0) = exp(-t ∑ᵢ (2 - 2 cos ξᵢ))`. With the frequency scaled by `1 / √t`, this
tends to `exp(-|ξ|²)` as `t → ∞`, because `t (2 - 2 cos (a / √t)) → a²`.

Since bond percolation with parameter `1` opens every bond almost surely, the homogenized
diffusivity at `p = 1` is `κ = 1`: the homogenized generator is the Laplacian `Δ`.

## Main results

* `ae_eq_allOpen_percolation_one`: under `percolation d 1`, almost every configuration has
  every bond open.
* `heatSemigroup_allOpen_scaledPlaneWave`: the closed form of `exp(-tL) e_{ξ/√t} (0)` on the
  full lattice.
* `isHomogenizedDiffusivity_one`: the homogenized diffusivity at `p = 1` is `1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### The all-open configuration -/

/-- The configuration in which every bond is open. -/
def allOpen (d : ℕ) : Config d := fun _ => true

@[simp]
lemma allOpen_apply (b : Bond d) : allOpen d b = true := rfl

/-- Under bond percolation with parameter `1`, almost every configuration has every bond open. -/
theorem ae_eq_allOpen_percolation_one : ∀ᵐ ω ∂(percolation d 1), ω = allOpen d := by
  have h : ∀ b : Bond d, ∀ᵐ ω ∂(percolation d 1), ω b = true := by
    intro b
    have hb : ∀ᵐ x ∂(bernoulliMeasure true false (1 : unitInterval)), x = true := by
      rw [bernoulliMeasure_one, ae_dirac_eq]
      exact eventually_pure.2 rfl
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : Bond d => bernoulliMeasure true false (1 : unitInterval)) b
    exact hmp.quasiMeasurePreserving.ae hb
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact funext hω

/-! ### Linearity of the Laplacian and of the lazy step -/

/-- On the full lattice, every bond at `x` contributes to the Laplacian. -/
lemma laplacian_allOpen {G : Type*} [AddCommGroup G] (h : Site d → G) (x : Site d) :
    laplacian (allOpen d) h x =
      ∑ i : Fin d, ((h x - h (x + unitVec i)) + (h x - h (x - unitVec i))) := by
  simp [laplacian]

/-- The Laplacian commutes with multiplication by a constant. -/
lemma laplacian_const_mul (ω : Config d) (c : ℂ) (f : Site d → ℂ) (x : Site d) :
    laplacian ω (fun y => c * f y) x = c * laplacian ω f x := by
  simp only [laplacian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The lazy step commutes with multiplication by a constant. -/
lemma lazyStep_const_mul (ω : Config d) (c : ℂ) (f : Site d → ℂ) :
    lazyStep ω (fun y => c * f y) = fun x => c * lazyStep ω f x := by
  funext x
  simp only [lazyStep, laplacian_const_mul]
  ring

/-- An eigenfunction of the lazy step with eigenvalue `μ` is an eigenfunction of its `k`-th
iterate with eigenvalue `μ ^ k`. -/
lemma iterate_lazyStep_of_eq_mul {ω : Config d} {f : Site d → ℂ} {μ : ℂ}
    (hf : lazyStep ω f = fun x => μ * f x) (k : ℕ) :
    (lazyStep ω)^[k] f = fun x => μ ^ k * f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lazyStep_const_mul, hf]
    funext x
    ring

/-! ### Plane waves -/

/-- `⟪ξ, eᵢ⟫ = ξᵢ`. -/
lemma inner_toEuclidean_unitVec (ξ : Space d) (i : Fin d) :
    inner ℝ ξ (toEuclidean (unitVec i)) = ξ i := by
  simp [PiLp.inner_apply, unitVec, Pi.single_apply]

/-- Plane waves equal `1` at the origin. -/
lemma scaledPlaneWave_zero (ξ : Space d) (t : ℝ) : scaledPlaneWave ξ t 0 = 1 := by
  simp [scaledPlaneWave]

/-- A plane wave is multiplied by `exp(i ξᵢ / √t)` along a step `+eᵢ`. -/
lemma scaledPlaneWave_add_unitVec (ξ : Space d) (t : ℝ) (x : Site d) (i : Fin d) :
    scaledPlaneWave ξ t (x + unitVec i) =
      scaledPlaneWave ξ t x * Complex.exp (((ξ i / Real.sqrt t : ℝ) : ℂ) * Complex.I) := by
  simp only [scaledPlaneWave, toEuclidean_add, inner_add_right, inner_toEuclidean_unitVec,
    add_div, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

/-- A plane wave is multiplied by `exp(-i ξᵢ / √t)` along a step `-eᵢ`. -/
lemma scaledPlaneWave_sub_unitVec (ξ : Space d) (t : ℝ) (x : Site d) (i : Fin d) :
    scaledPlaneWave ξ t (x - unitVec i) =
      scaledPlaneWave ξ t x * Complex.exp (-((ξ i / Real.sqrt t : ℝ) : ℂ) * Complex.I) := by
  simp only [scaledPlaneWave, toEuclidean_sub, inner_sub_right, inner_toEuclidean_unitVec,
    sub_div, Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

/-- On the full lattice, plane waves are eigenfunctions of the Laplacian:
`L e_θ = (∑ᵢ (2 - 2 cos θᵢ)) e_θ`, here with `θ = ξ / √t`. -/
theorem laplacian_allOpen_scaledPlaneWave (ξ : Space d) (t : ℝ) (x : Site d) :
    laplacian (allOpen d) (scaledPlaneWave ξ t) x =
      ((∑ i : Fin d, (2 - 2 * Real.cos (ξ i / Real.sqrt t)) : ℝ) : ℂ) *
        scaledPlaneWave ξ t x := by
  rw [laplacian_allOpen, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaledPlaneWave_add_unitVec, scaledPlaneWave_sub_unitVec]
  have h := Complex.two_cos ((ξ i / Real.sqrt t : ℝ) : ℂ)
  push_cast at h ⊢
  linear_combination scaledPlaneWave ξ t x * h

/-! ### The heat semigroup on a plane wave -/

/-- The Poisson average of `m ^ k` with mean `c` is `exp(c (m - 1))`. -/
lemma tsum_poisson_mul_pow (c m : ℝ) :
    ∑' k : ℕ, ((Real.exp (-c) * c ^ k / k.factorial : ℝ) : ℂ) * (m : ℂ) ^ k =
      (Real.exp (c * (m - 1)) : ℂ) := by
  have h : HasSum (fun k : ℕ => Real.exp (-c) * ((c * m) ^ k / k.factorial))
      (Real.exp (-c) * Real.exp (c * m)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (c * m)).mul_left _
  calc ∑' k : ℕ, ((Real.exp (-c) * c ^ k / k.factorial : ℝ) : ℂ) * (m : ℂ) ^ k
      = ∑' k : ℕ, ((Real.exp (-c) * ((c * m) ^ k / k.factorial) : ℝ) : ℂ) := by
        congr 1
        funext k
        push_cast
        ring
    _ = (Real.exp (c * (m - 1)) : ℂ) := by
        rw [← Complex.ofReal_tsum, h.tsum_eq, ← Real.exp_add]
        congr 2
        ring

/-- On the full lattice, `exp(-tL) e_{ξ/√t} (0) = exp(-t ∑ᵢ (2 - 2 cos (ξᵢ / √t)))`. -/
theorem heatSemigroup_allOpen_scaledPlaneWave (hd : d ≠ 0) (ξ : Space d) (t : ℝ) :
    heatSemigroup (allOpen d) t (scaledPlaneWave ξ t) 0 =
      (Real.exp (-(t * ∑ i : Fin d, (2 - 2 * Real.cos (ξ i / Real.sqrt t)))) : ℂ) := by
  set e := ∑ i : Fin d, (2 - 2 * Real.cos (ξ i / Real.sqrt t)) with he
  have hstep : lazyStep (allOpen d) (scaledPlaneWave ξ t) =
      fun x => ((1 - 1 / (2 * d) * e : ℝ) : ℂ) * scaledPlaneWave ξ t x := by
    funext x
    simp only [lazyStep, laplacian_allOpen_scaledPlaneWave, ← he]
    push_cast
    ring
  simp only [heatSemigroup, iterate_lazyStep_of_eq_mul hstep, scaledPlaneWave_zero, mul_one]
  rw [tsum_poisson_mul_pow]
  congr 2
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  field_simp
  ring

/-! ### The limit `t → ∞` -/

/-- The algebraic core of `t (2 - 2 cos (a / √t)) → a²`, from the Taylor bound on `cos`. -/
lemma abs_mul_two_sub_two_cos_sub_sq_le {a t : ℝ} (ht : 0 < t) (ha : a ^ 2 ≤ t) :
    |t * (2 - 2 * Real.cos (a / Real.sqrt t)) - a ^ 2| ≤ 5 / 48 * a ^ 4 * t⁻¹ := by
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set y := a / Real.sqrt t with hy
  have hy2 : y ^ 2 = a ^ 2 / t := by rw [hy, div_pow, hs]
  have hty : t * y ^ 2 = a ^ 2 := by rw [hy2]; field_simp
  have hy1 : |y| ≤ 1 := by
    rw [hy, abs_div, abs_of_pos hspos, div_le_one hspos]
    exact Real.abs_le_sqrt ha
  have hb := Real.cos_bound hy1
  have key : t * (2 - 2 * Real.cos y) - a ^ 2 = -(2 * t) * (Real.cos y - (1 - y ^ 2 / 2)) := by
    rw [← hty]
    ring
  have hy4 : |y| ^ 4 = (a ^ 2 / t) ^ 2 := by
    rw [← hy2, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
  rw [key, abs_mul, abs_neg, abs_of_pos (by positivity)]
  calc 2 * t * |Real.cos y - (1 - y ^ 2 / 2)| ≤ 2 * t * (|y| ^ 4 * (5 / 96)) := by gcongr
    _ = 5 / 48 * a ^ 4 * t⁻¹ := by
      rw [hy4]
      field_simp
      ring

/-- `t (2 - 2 cos (a / √t)) → a²` as `t → ∞`. -/
theorem tendsto_mul_two_sub_two_cos_div_sqrt (a : ℝ) :
    Tendsto (fun t : ℝ => t * (2 - 2 * Real.cos (a / Real.sqrt t))) atTop (𝓝 (a ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t => 5 / 48 * a ^ 4 * t⁻¹)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 (a ^ 2))] with t ht
    rw [Real.norm_eq_abs]
    exact abs_mul_two_sub_two_cos_sub_sq_le
      (lt_of_lt_of_le one_pos (le_of_max_le_left ht)) (le_of_max_le_right ht)
  · have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (5 / 48 * a ^ 4)
    rwa [mul_zero] at h

/-- On the full lattice, `exp(-tL) e_{ξ/√t} (0) → exp(-|ξ|²)` as `t → ∞`. -/
theorem tendsto_heatSemigroup_allOpen_scaledPlaneWave (hd : d ≠ 0) (ξ : Space d) :
    Tendsto (fun t : ℝ => heatSemigroup (allOpen d) t (scaledPlaneWave ξ t) 0) atTop
      (𝓝 (Complex.exp (-(‖ξ‖ ^ 2 : ℝ)))) := by
  simp only [heatSemigroup_allOpen_scaledPlaneWave hd]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  refine (Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp (Tendsto.neg ?_))
  simp only [Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  exact tendsto_finsetSum _ fun i _ => tendsto_mul_two_sub_two_cos_div_sqrt (ξ i)

/-! ### The homogenized diffusivity at `p = 1` -/

/-- On the full lattice (bond percolation with `p = 1`), the homogenized diffusivity is `κ = 1`:
the walk with rate one along each bond has homogenized generator `Δ`. -/
theorem isHomogenizedDiffusivity_one (hd : 1 ≤ d) : IsHomogenizedDiffusivity d 1 1 := by
  refine ⟨one_pos, ?_⟩
  filter_upwards [ae_eq_allOpen_percolation_one] with ω hω _ ξ
  subst hω
  simpa only [one_mul] using
    tendsto_heatSemigroup_allOpen_scaledPlaneWave (Nat.one_le_iff_ne_zero.1 hd) ξ

end SandpileBall
