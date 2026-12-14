import SandpilePercolationBall.Percolation.RiemannSum
import SandpilePercolationBall.Percolation.DensityAt

/-!
# Density at a given center and scale: the deterministic estimate

Let `V ⊆ ℤ^d`, `θ ∈ [0, 1]`, `K ≥ 0`, a center `z ∈ ℤ^d` and a scale `s` with `9^m ≤ s`.
Suppose that every triadic cube `□_m(3^m k)` with `|3^m k - z|_∞ ≤ (K + 5) s` has density of
`V` within `s^{-1/8}` of `θ`. Then, for every `L`-Lipschitz `φ` bounded by `B` and every open ball
`B(c, ρ)` with `|c| + ρ ≤ K`,
`|s^{-d} ∑_{x ∈ V, (x - z)/s ∈ B(c, ρ)} φ((x - z)/s) - θ ∫_{B(c, ρ)} φ| ≤ C (L + B) s^{-1/8}`
with `C = C(d, K)` (`abs_finsum_ball_sub_integral_le`). For `V = C∞` this is
`HasDensityAt ω θ K C z s`. This is the deterministic half of input (ii) of Section 2 of the
manuscript: partition into triadic cubes of side `3^m ≤ s^{1/2}`, compare the densities with `θ`,
and bound the boundary layer of the ball.

* `abs_finsum_sub_integral_le_of_lipschitz`: for a Lipschitz test `ψ` supported in the ball of
  radius `R`, the rescaled sum around `z` is within
  `(2R + 7)^d ((1 + |θ|) Λ d 3^m / s + M δ)` of `θ ∫ ψ`. The lattice is first translated by a
  multiple of `3^m` close to `z`, so that the triadic cubes are permuted and the number of cubes
  involved does not depend on `z`; then `abs_finsum_sub_integral_le` applies.
* For the restriction to `B(c, ρ)`, the indicator of the ball is compared with the radial bumps
  `χ_in`, equal to `1` on `B̄(c, ρ - τ)` and to `0` outside `B(c, ρ)`, and `χ_out`, equal to `1` on
  `B̄(c, ρ)` and to `0` outside `B(c, ρ + τ)`, of width `τ = s^{-1/8}`:
  `|1_{B(c, ρ)} φ - χ_in φ| ≤ B (χ_out - χ_in)` pointwise, both for the lattice sums and for the
  integrals. The tests `χ_in φ`, `χ_in` and `χ_out` are `(L + B/τ)`-, respectively
  `1/τ`-Lipschitz; with `d 3^m / s ≤ d τ^4` all the errors are `O((L + B) τ)`, and the volume of
  the annulus `B̄(c, ρ + τ) \ B̄(c, ρ - τ)` is `O(τ)`.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Auxiliary facts -/

/-- The Euclidean norm is at most `d` times the sup norm. -/
lemma norm_toLp_le_of_forall_abs_le {v : Fin d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hv : ∀ i, |v i| ≤ a) : ‖(WithLp.toLp 2 v : Space d)‖ ≤ d * a := by
  rw [EuclideanSpace.norm_eq]
  have h₁ : ∑ i, ‖(WithLp.toLp 2 v : Space d) i‖ ^ 2 ≤ (d * a) ^ 2 := by
    calc ∑ i, ‖(WithLp.toLp 2 v : Space d) i‖ ^ 2 ≤ ∑ _i : Fin d, a ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = d * a ^ 2 := by simp
      _ ≤ (d * a) ^ 2 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg a)
          exact_mod_cast Nat.le_self_pow two_ne_zero d
  calc √(∑ i, ‖(WithLp.toLp 2 v : Space d) i‖ ^ 2) ≤ √((d * a) ^ 2) := Real.sqrt_le_sqrt h₁
    _ = d * a := Real.sqrt_sq (by positivity)

/-- The index of a triadic cube of level `m` containing `z`. -/
def triadicIndex (m : ℕ) (z : Site d) : Site d := fun i => (z i + triadicHalf m) / 3 ^ m

lemma abs_sub_three_pow_mul_triadicIndex_le (m : ℕ) (z : Site d) (i : Fin d) :
    |z i - 3 ^ m * triadicIndex m z i| ≤ triadicHalf m := by
  have hpos : (0 : ℤ) < 3 ^ m := by positivity
  have h := two_mul_triadicHalf_add_one m
  have h₁ := Int.emod_add_mul_ediv (z i + triadicHalf m) (3 ^ m)
  have h₂ := Int.emod_nonneg (z i + triadicHalf m) hpos.ne'
  have h₃ := Int.emod_lt_of_pos (z i + triadicHalf m) hpos
  simp only [triadicIndex]
  rw [abs_le]
  constructor <;> linarith

lemma abs_sub_three_pow_mul_triadicIndex_le_real (m : ℕ) (z : Site d) (i : Fin d) :
    |((z i - 3 ^ m * triadicIndex m z i : ℤ) : ℝ)| ≤ 3 ^ m / 2 := by
  have h := abs_sub_three_pow_mul_triadicIndex_le m z i
  have h' := two_mul_triadicHalf_add_one m
  have h'' : 2 * |z i - 3 ^ m * triadicIndex m z i| ≤ 3 ^ m := by omega
  have h''' : (2 : ℝ) * |((z i - 3 ^ m * triadicIndex m z i : ℤ) : ℝ)| ≤ 3 ^ m := by
    exact_mod_cast h''
  linarith

/-- Translating a set of sites permutes the triadic cubes. -/
lemma ncard_preimage_add_inter_triadicCube (V : Set (Site d)) (m : ℕ) (w z : Site d) :
    (((· + w) ⁻¹' V) ∩ triadicCube m z).ncard = (V ∩ triadicCube m (z + w)).ncard := by
  have h : ((· + w) ⁻¹' V) ∩ triadicCube m z = (· + w) ⁻¹' (V ∩ triadicCube m (z + w)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, triadicCube, Set.mem_ofPred_eq,
      Pi.add_apply, add_sub_add_right_eq_sub]
  rw [h, Set.ncard_preimage_of_injective_subset_range (add_left_injective w)
    fun y _ => ⟨y - w, sub_add_cancel y w⟩]

/-! ### Lipschitz tests around a center -/

/-- **Riemann sums of Lipschitz tests around a center.** Let `ψ` be `Λ`-Lipschitz, bounded by
`M` and supported in the ball of radius `R`, and let `9^m ≤ s`. If every triadic cube
`□_m(3^m k)` with `|3^m k - z|_∞ ≤ (R + 4) s` has density of `V` within `δ` of `θ`, then
`s^{-d} ∑_{x ∈ V} ψ((x - z)/s)` is within `(2R + 7)^d ((1 + |θ|) Λ d 3^m / s + M δ)` of
`θ ∫ ψ`. -/
theorem abs_finsum_sub_integral_le_of_lipschitz (V : Set (Site d)) (θ : ℝ) {ψ : Space d → ℝ}
    {Λ M R δ s : ℝ} {m : ℕ} (z : Site d) (hΛ : 0 ≤ Λ)
    (hψ : ∀ X Y, |ψ X - ψ Y| ≤ Λ * dist X Y) (hM : ∀ X, |ψ X| ≤ M)
    (hR : ∀ X, ψ X ≠ 0 → ‖X‖ ≤ R) (hR0 : 0 ≤ R) (hs : (9 : ℝ) ^ m ≤ s)
    (hdens : ∀ k : Site d, (∀ i, |(3 : ℝ) ^ m * k i - z i| ≤ (R + 4) * s) →
      |((V ∩ triadicCube m (fun i => 3 ^ m * k i)).ncard : ℝ) / 3 ^ (d * m) - θ| ≤ δ) :
    |s ^ (-(d : ℝ)) * ∑ᶠ x ∈ V, ψ (s⁻¹ • (toEuclidean x - toEuclidean z)) - θ * ∫ X, ψ X| ≤
      (2 * R + 7) ^ d * ((1 + |θ|) * (Λ * (d * 3 ^ m / s)) + M * δ) := by
  classical
  have h3pos : (0 : ℝ) < 3 ^ m := by positivity
  have h3s : (3 : ℝ) ^ m ≤ s := (pow_le_pow_left₀ (by norm_num) (by norm_num) m).trans hs
  have hspos : 0 < s := h3pos.trans_le h3s
  set k₀ := triadicIndex m z
  set w : Site d := fun i => 3 ^ m * k₀ i with hw
  set r : Site d := z - w with hr
  have hr' : ∀ i, |(r i : ℝ)| ≤ 3 ^ m / 2 := fun i => by
    have := abs_sub_three_pow_mul_triadicIndex_le_real m z i
    simpa [hr, hw] using this
  set V' : Set (Site d) := (· + w) ⁻¹' V with hV'
  set ψ' : (Fin d → ℝ) → ℝ := fun y => ψ (WithLp.toLp 2 y) with hψ'
  set G : (Fin d → ℝ) → ℝ := fun y => ψ' (s⁻¹ • (y - siteVec r)) with hG
  set N : ℕ := ⌈R * s / 3 ^ m⌉₊ + 2 with hN
  have hN₁ : R * s / 3 ^ m ≤ (⌈R * s / 3 ^ m⌉₊ : ℝ) := Nat.le_ceil _
  have hN₂ : (⌈R * s / 3 ^ m⌉₊ : ℝ) < R * s / 3 ^ m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hRs : R * s / 3 ^ m * 3 ^ m = R * s := div_mul_cancel₀ _ h3pos.ne'
  have hN3 : R * s + 2 * 3 ^ m ≤ (N : ℝ) * 3 ^ m := by
    have := mul_le_mul_of_nonneg_right hN₁ h3pos.le
    rw [hN]
    push_cast
    linarith
  have hN4 : (N : ℝ) * 3 ^ m ≤ R * s + 3 * 3 ^ m := by
    have := mul_le_mul_of_nonneg_right hN₂.le h3pos.le
    rw [hN]
    push_cast
    linarith
  -- Continuity and integrability.
  have hψc : Continuous ψ :=
    (LipschitzWith.of_dist_le' (K := Λ) fun X Y => by
      rw [Real.dist_eq]
      exact hψ X Y).continuous
  have hψs : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun X hX => by
      by_contra h
      exact hX (mem_closedBall_zero_iff.2 (hR X h))
  have hψ'c : Continuous ψ' := hψc.comp (PiLp.continuous_toLp 2 _)
  have hψ's : HasCompactSupport ψ' :=
    hψs.comp_homeomorph (PiLp.homeomorph 2 fun _ : Fin d => ℝ).symm
  have hGi : Integrable G :=
    ((hψ'c.integrable_of_hasCompactSupport hψ's).comp_smul
      (inv_ne_zero hspos.ne')).comp_sub_right (siteVec r)
  have hsmul : ∀ v : Fin d → ℝ, ∀ i, |(s⁻¹ • v) i| = s⁻¹ * |v i| := fun v i => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hspos)]
  -- Support of `G`.
  have hsupp : ∀ y, G y ≠ 0 → ∀ i, |y i| + 3 ^ m ≤ N * 3 ^ m := by
    intro y hy i
    have h₁ := hR _ hy
    have h₂ : |(s⁻¹ • (y - siteVec r)) i| ≤ R := by
      have := PiLp.norm_apply_le (WithLp.toLp 2 (s⁻¹ • (y - siteVec r)) : Space d) i
      rw [Real.norm_eq_abs] at this
      exact this.trans h₁
    rw [hsmul, inv_mul_le_iff₀ hspos] at h₂
    have h₃ : |y i| ≤ |y i - r i| + |(r i : ℝ)| := by
      simpa using abs_add_le (y i - r i) (r i)
    simp only [Pi.sub_apply, siteVec_apply] at h₂
    have := hr' i
    linarith
  -- Oscillation of `G`.
  have hosc : ∀ y y', (∀ i, |y i - y' i| ≤ 3 ^ m) → |G y - G y'| ≤ Λ * (d * 3 ^ m / s) := by
    intro y y' hyy'
    refine (hψ _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    rw [dist_eq_norm, ← WithLp.toLp_sub, ← smul_sub, sub_sub_sub_cancel_right, mul_div_assoc]
    refine norm_toLp_le_of_forall_abs_le (by positivity) fun i => ?_
    rw [hsmul, Pi.sub_apply, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hyy' i) (inv_nonneg.2 hspos.le)
  -- Densities of the translated set.
  have hdens' : ∀ k : Site d, (∀ i, |k i| ≤ N) →
      |((V' ∩ triadicCube m (fun i => 3 ^ m * k i)).ncard : ℝ) / 3 ^ (d * m) - θ| ≤ δ := by
    intro k hk
    rw [hV', ncard_preimage_add_inter_triadicCube]
    have e : ((fun i => 3 ^ m * k i) + w : Site d) = fun i => 3 ^ m * (k + k₀) i := by
      funext i
      simp only [hw, Pi.add_apply]
      ring
    rw [e]
    refine hdens (k + k₀) fun i => ?_
    have h₁ : |(k i : ℝ)| ≤ N := by exact_mod_cast hk i
    have h₂ : (3 : ℝ) ^ m * ((k + k₀) i : ℤ) - z i = 3 ^ m * k i - r i := by
      simp only [hr, hw, Pi.add_apply, Pi.sub_apply]
      push_cast
      ring
    rw [h₂]
    have h₃ : |(3 : ℝ) ^ m * k i - r i| ≤ 3 ^ m * |(k i : ℝ)| + |(r i : ℝ)| := by
      have := abs_sub (3 ^ m * (k i : ℝ)) (r i)
      rwa [abs_mul, abs_of_pos h3pos] at this
    have h₄ := mul_le_mul_of_nonneg_left h₁ h3pos.le
    have h₅ := hr' i
    have h₆ : (R + 4) * s = R * s + 4 * s := by ring
    rw [h₆]
    linarith
  have key := abs_finsum_sub_integral_le V' θ hGi hsupp hosc (fun y => hM _) hdens'
  -- The lattice sum and the integral in the original coordinates.
  have hsum : ∑ᶠ x ∈ V', G (siteVec x) =
      ∑ᶠ x ∈ V, ψ (s⁻¹ • (toEuclidean x - toEuclidean z)) := by
    refine finsum_mem_eq_of_bijOn (· + w)
      ⟨fun x hx => hx, (add_left_injective w).injOn,
        fun y hy => ⟨y - w, by simpa [hV'] using hy, sub_add_cancel y w⟩⟩ fun x _ => ?_
    simp only [hG, hψ']
    congr 1
    ext i
    simp only [hr, Pi.smul_apply, Pi.sub_apply, siteVec_apply, smul_eq_mul, toEuclidean_apply,
      Pi.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    push_cast
    ring
  have hint : ∫ y, G y = s ^ d * ∫ X, ψ X := by
    have h₁ : ∫ y, ψ' y = ∫ X, ψ X :=
      (PiLp.volume_preserving_toLp (Fin d)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding ψ
    simp only [hG]
    rw [integral_sub_right_eq_self (fun y => ψ' (s⁻¹ • y)) (siteVec r),
      Measure.integral_comp_inv_smul_of_nonneg _ _ hspos.le, Module.finrank_fin_fun, smul_eq_mul,
      h₁]
  rw [hsum, hint] at key
  -- The counting factor.
  have hfac : (2 * (N : ℝ) + 1) ^ d * 3 ^ (d * m) ≤ (2 * R + 7) ^ d * s ^ d := by
    have h₁ : (2 * (N : ℝ) + 1) * 3 ^ m ≤ (2 * R + 7) * s := by linarith
    rw [mul_comm d m, pow_mul, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ d
  -- The final estimate.
  have hsd : 0 < s ^ d := pow_pos hspos d
  set η := Λ * (d * 3 ^ m / s)
  have hη0 : 0 ≤ η := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hdens' 0 fun i => by simp)
  rw [Real.rpow_neg hspos.le, Real.rpow_natCast]
  have e : ∀ X I : ℝ, (s ^ d)⁻¹ * X - θ * I = (s ^ d)⁻¹ * (X - θ * (s ^ d * I)) :=
    fun X I => by field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hsd)]
  calc (s ^ d)⁻¹ * |∑ᶠ x ∈ V, ψ (s⁻¹ • (toEuclidean x - toEuclidean z)) -
        θ * (s ^ d * ∫ X, ψ X)|
      ≤ (s ^ d)⁻¹ * ((2 * (N : ℝ) + 1) ^ d * 3 ^ (d * m) * (η + M * δ + |θ| * η)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 hsd.le)
    _ ≤ (s ^ d)⁻¹ * ((2 * R + 7) ^ d * s ^ d * (η + M * δ + |θ| * η)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (by positivity))
          (inv_nonneg.2 hsd.le)
    _ = (2 * R + 7) ^ d * ((1 + |θ|) * η + M * δ) := by
        field_simp
        ring

/-! ### Restriction to balls -/

/-- The radial bump `radialBump X a b` is `(b - a)⁻¹`-Lipschitz. -/
lemma abs_radialBump_sub_le (X : Space d) {a b : ℝ} (hab : a < b) (Y Y' : Space d) :
    |radialBump X a b Y - radialBump X a b Y'| ≤ (b - a)⁻¹ * dist Y Y' := by
  have hba : 0 < b - a := sub_pos.2 hab
  unfold radialBump
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hba,
    div_eq_inv_mul, sub_sub_sub_cancel_left, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le Y Y' X) (inv_nonneg.2 hba.le)

lemma abs_radialBump_le_one (X : Space d) (a b : ℝ) (Y : Space d) : |radialBump X a b Y| ≤ 1 := by
  rw [abs_of_nonneg (radialBump_nonneg X a b Y)]
  exact radialBump_le_one X a b Y

/-- The volume of the annulus `B̄(c, ρ + τ) \ B̄(c, ρ - τ)` is at most
`2 d τ A^{d-1} |B(0, 1)|` when `ρ + τ ≤ A`, `0 < τ ≤ 1` and `A ≥ 2`. -/
lemma measureReal_closedBall_sub_closedBall_le (hd : 1 ≤ d) (c : Space d) {ρ τ A : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hA : 2 ≤ A) (hρ : ρ + τ ≤ A) :
    volume.real (closedBall c (ρ + τ)) - volume.real (closedBall c (ρ - τ)) ≤
      2 * d * τ * A ^ (d - 1) * volume.real (ball (0 : Space d) 1) := by
  have hω : 0 ≤ volume.real (ball (0 : Space d) 1) := measureReal_nonneg
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rcases le_or_gt 0 (ρ - τ) with hρτ | hρτ
  · rw [measureReal_closedBall c (by linarith), measureReal_closedBall c hρτ, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hω
    have h := abs_pow_sub_pow_le (ρ + τ) (ρ - τ) (n + 1)
    rw [Nat.add_sub_cancel, abs_of_nonneg (by linarith : 0 ≤ ρ + τ - (ρ - τ)),
      abs_of_nonneg (by linarith : 0 ≤ ρ + τ), abs_of_nonneg hρτ,
      max_eq_left (by linarith)] at h
    have h₁ : (ρ + τ) ^ n ≤ A ^ n := pow_le_pow_left₀ (by linarith) hρ n
    have h₂ : (ρ + τ - (ρ - τ)) * ((n + 1 : ℕ) : ℝ) * (ρ + τ) ^ n ≤
        2 * ((n + 1 : ℕ) : ℝ) * τ * A ^ n := by
      rw [show ρ + τ - (ρ - τ) = 2 * τ by ring, mul_right_comm 2 τ]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    exact (le_abs_self _).trans (h.trans h₂)
  · have h₁ : volume.real (closedBall c (ρ + τ)) ≤ volume.real (closedBall c (2 * τ)) :=
      measureReal_mono (closedBall_subset_closedBall (by linarith)) measure_closedBall_lt_top.ne
    rw [measureReal_closedBall c (ρ := 2 * τ) (by positivity)] at h₁
    have h₂ : 0 ≤ volume.real (closedBall c (ρ - τ)) := measureReal_nonneg
    have h₃ : (2 * τ) ^ (n + 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) * τ * A ^ n := by
      have h₄ : (2 * τ) ^ n ≤ A ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      calc (2 * τ) ^ (n + 1) = 2 * τ * (2 * τ) ^ n := by ring
        _ ≤ 2 * τ * A ^ n := mul_le_mul_of_nonneg_left h₄ (by positivity)
        _ = 1 * (2 * τ * A ^ n) := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * τ * A ^ n) :=
            mul_le_mul_of_nonneg_right hn (by positivity)
        _ = 2 * ((n + 1 : ℕ) : ℝ) * τ * A ^ n := by ring
    have h₄ := mul_le_mul_of_nonneg_right h₃ hω
    linarith

/-- The constant `C(d, K)` of the density estimate at one scale. -/
noncomputable def densityConstant (d : ℕ) (K : ℝ) : ℝ :=
  3 * (2 * K + 9) ^ d * (2 * d + 1) +
    4 * d * (K + 2) ^ (d - 1) * volume.real (ball (0 : Space d) 1)

lemma densityConstant_pos (d : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 < densityConstant d K := by
  have h₁ : 0 ≤ 4 * (d : ℝ) * (K + 2) ^ (d - 1) * volume.real (ball (0 : Space d) 1) := by
    positivity
  have h₂ : 0 < 3 * (2 * K + 9) ^ d * (2 * (d : ℝ) + 1) := by positivity
  unfold densityConstant
  linarith

/-- The scalar bound `(Λ₀ + Λ₁/τ) d τ^4 ≤ d (Λ₀ + Λ₁) τ` for `0 < τ ≤ 1`. -/
lemma add_mul_inv_mul_le {Λ₀ Λ₁ τ : ℝ} (n : ℕ) (hΛ₀ : 0 ≤ Λ₀) (hΛ₁ : 0 ≤ Λ₁) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) : (Λ₀ + Λ₁ * τ⁻¹) * (n * τ ^ 4) ≤ n * ((Λ₀ + Λ₁) * τ) := by
  have e : (Λ₀ + Λ₁ * τ⁻¹) * (n * τ ^ 4) = n * (Λ₀ * τ ^ 4 + Λ₁ * τ ^ 3) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ n.cast_nonneg
  have h₄ : τ ^ 4 ≤ τ := pow_le_of_le_one hτ.le hτ1 (by norm_num)
  have h₃ : τ ^ 3 ≤ τ := pow_le_of_le_one hτ.le hτ1 (by norm_num)
  have := mul_le_mul_of_nonneg_left h₄ hΛ₀
  have := mul_le_mul_of_nonneg_left h₃ hΛ₁
  linarith

/-- The combination of the estimates in the proof of `abs_finsum_ball_sub_integral_le`: the
lattice sum `S₀` and the integral `I₀` over the ball are compared with `S₁` and `I₁` (inner bump
times the test), and the errors are controlled by the bumps (`S₂, I₂` inner, `S₃, I₃` outer). -/
lemma abs_sub_le_of_sandwich {S₀ S₁ S₂ S₃ I₀ I₁ I₂ I₃ θ B F₁ F₂ F₃ Δ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (hB : 0 ≤ B) (E₁ : |S₁ - θ * I₁| ≤ F₁) (E₂ : |S₂ - θ * I₂| ≤ F₂)
    (E₃ : |S₃ - θ * I₃| ≤ F₃) (hS : |S₀ - S₁| ≤ B * (S₃ - S₂)) (hI : |I₀ - I₁| ≤ B * (I₃ - I₂))
    (hΔ : I₃ - I₂ ≤ Δ) (hΔ0 : 0 ≤ Δ) :
    |S₀ - θ * I₀| ≤ F₁ + B * (F₂ + F₃) + 2 * B * Δ := by
  rw [abs_le] at E₂ E₃
  have k₁ : S₃ - S₂ ≤ θ * (I₃ - I₂) + F₂ + F₃ := by linarith [E₂.1, E₃.2]
  have k₂ := mul_le_mul_of_nonneg_left k₁ hB
  have k₃ : θ * (I₃ - I₂) ≤ Δ :=
    (mul_le_mul_of_nonneg_left hΔ hθ₀).trans (mul_le_of_le_one_left hΔ0 hθ₁)
  have k₄ := mul_le_mul_of_nonneg_left k₃ hB
  have k₅ : |θ * I₁ - θ * I₀| ≤ θ * (B * (I₃ - I₂)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hθ₀, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hI hθ₀
  have k₆ : θ * (B * (I₃ - I₂)) = B * (θ * (I₃ - I₂)) := by ring
  have t₁ := abs_sub_le S₀ S₁ (θ * I₀)
  have t₂ := abs_sub_le S₁ (θ * I₁) (θ * I₀)
  linarith

/-- **The density estimate at one scale.** Let `θ ∈ [0, 1]`, `K ≥ 0` and `9^m ≤ s`. If every
triadic cube `□_m(3^m k)` with `|3^m k - z|_∞ ≤ (K + 5) s` has density of `V` within `s^{-1/8}` of
`θ`, then for every `L`-Lipschitz `φ` bounded by `B` and every ball `B(c, ρ)` with
`|c| + ρ ≤ K`, the rescaled sum of `φ` over the sites of `V` in the ball is within
`C(d, K) (L + B) s^{-1/8}` of `θ ∫_{B(c, ρ)} φ`. -/
theorem abs_finsum_ball_sub_integral_le (V : Set (Site d)) (hd : 1 ≤ d) {θ K s : ℝ} {m : ℕ}
    {z : Site d} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hK : 0 ≤ K) (hs : (9 : ℝ) ^ m ≤ s)
    (hV : ∀ k : Site d, (∀ i, |(3 : ℝ) ^ m * k i - z i| ≤ (K + 5) * s) →
      |((V ∩ triadicCube m (fun i => 3 ^ m * k i)).ncard : ℝ) / 3 ^ (d * m) - θ| ≤
        s ^ (-(1 / 8 : ℝ)))
    {φ : Space d → ℝ} {L : NNReal} {B : ℝ} {c : Space d} {ρ : ℝ}
    (hφ : LipschitzWith L φ) (hB : ∀ X, |φ X| ≤ B) (hc : ‖c‖ + ρ ≤ K) :
    |s ^ (-(d : ℝ)) * ∑ᶠ x ∈ {x | x ∈ V ∧ s⁻¹ • (toEuclidean x - toEuclidean z) ∈ ball c ρ},
        φ (s⁻¹ • (toEuclidean x - toEuclidean z)) - θ * ∫ X in ball c ρ, φ X| ≤
      densityConstant d K * ((L : ℝ) + B) * s ^ (-(1 / 8 : ℝ)) := by
  classical
  -- The scales `τ = s^{-1/8}` and `d 3^m / s ≤ d τ^4`.
  have h9 : (1 : ℝ) ≤ 9 ^ m := one_le_pow₀ (by norm_num)
  have hs1 : 1 ≤ s := h9.trans hs
  have hspos : 0 < s := by linarith
  set τ := s ^ (-(1 / 8 : ℝ)) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hspos _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
  have hτ8 : τ ^ 8 = s⁻¹ := by
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hspos.le, ← Real.rpow_neg_one]
    norm_num
  have hu : (d : ℝ) * 3 ^ m / s ≤ d * τ ^ 4 := by
    have h₁ : ((3 : ℝ) ^ m * τ ^ 4) ^ 2 ≤ 1 := by
      have e : ((3 : ℝ) ^ m * τ ^ 4) ^ 2 = 9 ^ m * τ ^ 8 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show (9 : ℝ) ^ m = 3 ^ (m * 2) by
          rw [mul_comm, pow_mul]; norm_num]
      rw [e, hτ8, ← div_eq_mul_inv, div_le_one hspos]
      exact hs
    have h₂ : (3 : ℝ) ^ m * τ ^ 4 ≤ 1 := (sq_le_one_iff₀ (by positivity)).1 h₁
    have e : (d : ℝ) * 3 ^ m / s = d * ((3 ^ m * τ ^ 4) * τ ^ 4) := by
      rw [mul_assoc, ← pow_add, hτ8]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h₂) d.cast_nonneg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- The bumps and the tests.
  set e : Site d → Space d := fun x => s⁻¹ • (toEuclidean x - toEuclidean z) with he
  set χi : Space d → ℝ := radialBump c (ρ - τ) ρ
  set χo : Space d → ℝ := radialBump c ρ (ρ + τ)
  have hlt₁ : ρ - τ < ρ := by linarith
  have hlt₂ : ρ < ρ + τ := by linarith
  have hχo1 : ∀ X, dist X c ≤ ρ → χo X = 1 := fun X h => radialBump_eq_one hlt₂ h
  have hχi0 : ∀ X, ρ ≤ dist X c → χi X = 0 := fun X h => radialBump_eq_zero hlt₁ h
  have hχi01 : ∀ X, 0 ≤ χi X ∧ χi X ≤ 1 := fun X =>
    ⟨radialBump_nonneg _ _ _ _, radialBump_le_one _ _ _ _⟩
  have hχo0 : ∀ X, 0 ≤ χo X := fun X => radialBump_nonneg _ _ _ _
  have hLi : ∀ X Y, |χi X - χi Y| ≤ τ⁻¹ * dist X Y := fun X Y => by
    have := abs_radialBump_sub_le c hlt₁ X Y
    rwa [sub_sub_cancel] at this
  have hLo : ∀ X Y, |χo X - χo Y| ≤ τ⁻¹ * dist X Y := fun X Y => by
    have := abs_radialBump_sub_le c hlt₂ X Y
    rwa [add_sub_cancel_left] at this
  have hLφ : ∀ X Y, |φ X * χi X - φ Y * χi Y| ≤ (L + B * τ⁻¹) * dist X Y := by
    intro X Y
    have e₁ : φ X * χi X - φ Y * χi Y = (φ X - φ Y) * χi X + φ Y * (χi X - χi Y) := by ring
    have h₁ : |φ X - φ Y| ≤ L * dist X Y := by
      rw [← Real.dist_eq]
      exact hφ.dist_le_mul X Y
    have h₂ := abs_radialBump_le_one c (ρ - τ) ρ X
    rw [e₁]
    calc |(φ X - φ Y) * χi X + φ Y * (χi X - χi Y)|
        ≤ |φ X - φ Y| * |χi X| + |φ Y| * |χi X - χi Y| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ L * dist X Y * 1 + B * (τ⁻¹ * dist X Y) :=
          add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
            (mul_le_mul (hB Y) (hLi X Y) (abs_nonneg _) hB0)
      _ = (L + B * τ⁻¹) * dist X Y := by ring
  have hball : ∀ X, dist X c < ρ + τ → ‖X‖ ≤ K + 1 := by
    intro X hX
    have := norm_le_norm_add_norm_sub' X c
    rw [← dist_eq_norm] at this
    linarith
  have hsi : ∀ X, χi X ≠ 0 → ‖X‖ ≤ K + 1 := fun X hX => hball X (by
    by_contra h
    exact hX (radialBump_eq_zero hlt₁ (by linarith [not_lt.1 h])))
  have hso : ∀ X, χo X ≠ 0 → ‖X‖ ≤ K + 1 := fun X hX => hball X (by
    by_contra h
    exact hX (radialBump_eq_zero hlt₂ (not_lt.1 h)))
  have hsφ : ∀ X, φ X * χi X ≠ 0 → ‖X‖ ≤ K + 1 := fun X hX => hsi X (right_ne_zero_of_mul hX)
  have hMφ : ∀ X, |φ X * χi X| ≤ B := fun X => by
    rw [abs_mul]
    calc |φ X| * |χi X| ≤ B * 1 :=
          mul_le_mul (hB X) (abs_radialBump_le_one _ _ _ _) (abs_nonneg _) hB0
      _ = B := mul_one B
  have hV' : ∀ k : Site d, (∀ i, |(3 : ℝ) ^ m * k i - z i| ≤ (K + 1 + 4) * s) →
      |((V ∩ triadicCube m (fun i => 3 ^ m * k i)).ncard : ℝ) / 3 ^ (d * m) - θ| ≤ τ :=
    fun k hk => hV k fun i => by
      have := hk i
      linarith
  have hK1 : 0 ≤ K + 1 := by linarith
  have E₁ := abs_finsum_sub_integral_le_of_lipschitz V θ (ψ := fun X => φ X * χi X) z
    (by positivity) hLφ hMφ hsφ hK1 hs hV'
  have E₂ := abs_finsum_sub_integral_le_of_lipschitz V θ z (inv_nonneg.2 hτ0.le) hLi
    (abs_radialBump_le_one _ _ _) hsi hK1 hs hV'
  have E₃ := abs_finsum_sub_integral_le_of_lipschitz V θ z (inv_nonneg.2 hτ0.le) hLo
    (abs_radialBump_le_one _ _ _) hso hK1 hs hV'
  -- The lattice sums as sums over a finite set of sites.
  set T := (finite_setOf_norm_toEuclidean_sub_le (toEuclidean z) (s * (K + 1))).toFinset
    with hTdef
  have hT : ∀ x, ‖e x‖ ≤ K + 1 → x ∈ T := by
    intro x hx
    rw [hTdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hspos), inv_mul_le_iff₀ hspos] at hx
    exact hx
  have hS₀ : ∑ᶠ x ∈ {x | x ∈ V ∧ e x ∈ ball c ρ}, φ (e x) =
      ∑ x ∈ T, V.indicator (fun x => (ball c ρ).indicator φ (e x)) x := by
    rw [← finsum_mem_eq_sum_indicator V fun x hx => hT x (hball _ (by
      have := Set.mem_of_indicator_ne_zero hx
      rw [mem_ball] at this
      linarith)), finsum_mem_def, finsum_mem_def]
    congr 1
    funext x
    by_cases hx : x ∈ V <;> by_cases hb : dist (e x) c < ρ <;>
      simp [Set.indicator, hx, hb, mem_ball]
  have hS₁ := finsum_mem_eq_sum_indicator V (F := fun x => φ (e x) * χi (e x)) (T := T)
    fun x hx => hT x (hsφ _ hx)
  have hS₂ := finsum_mem_eq_sum_indicator V (F := fun x => χi (e x)) (T := T)
    fun x hx => hT x (hsi _ hx)
  have hS₃ := finsum_mem_eq_sum_indicator V (F := fun x => χo (e x)) (T := T)
    fun x hx => hT x (hso _ hx)
  simp only [he] at hS₀ hS₁ hS₂ hS₃
  rw [hS₁] at E₁
  rw [hS₂] at E₂
  rw [hS₃] at E₃
  rw [hS₀]
  -- The pointwise comparison of the ball with the bumps.
  have hpt : ∀ X, |(ball c ρ).indicator φ X - φ X * χi X| ≤ B * (χo X - χi X) := by
    intro X
    by_cases hX : X ∈ ball c ρ
    · rw [Set.indicator_of_mem hX, hχo1 X (mem_ball.1 hX).le]
      obtain ⟨h₁, h₂⟩ := hχi01 X
      rw [show φ X - φ X * χi X = φ X * (1 - χi X) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 1 - χi X)]
      exact mul_le_mul_of_nonneg_right (hB X) (by linarith)
    · rw [Set.indicator_of_notMem hX, hχi0 X (not_lt.1 hX), mul_zero, sub_zero,
        sub_zero, abs_zero]
      exact mul_nonneg hB0 (hχo0 X)
  set a := s ^ (-(d : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hspos _
  have hsumdiff : |a * ∑ x ∈ T, V.indicator (fun x => (ball c ρ).indicator φ
        (s⁻¹ • (toEuclidean x - toEuclidean z))) x -
      a * ∑ x ∈ T, V.indicator (fun x => φ (s⁻¹ • (toEuclidean x - toEuclidean z)) *
        χi (s⁻¹ • (toEuclidean x - toEuclidean z))) x| ≤
      B * (a * ∑ x ∈ T, V.indicator (fun x => χo (s⁻¹ • (toEuclidean x - toEuclidean z))) x -
        a * ∑ x ∈ T, V.indicator (fun x => χi (s⁻¹ • (toEuclidean x - toEuclidean z))) x) := by
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_pos ha0, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hx : x ∈ V
    · simp only [Set.indicator_of_mem hx]
      exact hpt _
    · simp [Set.indicator_of_notMem hx]
  -- The integrals.
  have hφc : Continuous φ := hφ.continuous
  have hint₀ : Integrable ((ball c ρ).indicator φ) :=
    ((hφc.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hint₁ : Integrable fun X => φ X * χi X :=
    (hφc.mul (continuous_radialBump c _ _)).integrable_of_hasCompactSupport
      (hasCompactSupport_radialBump c hlt₁).mul_left
  have hint₂ : Integrable χi := (continuous_radialBump c _ _).integrable_of_hasCompactSupport
    (hasCompactSupport_radialBump c hlt₁)
  have hint₃ : Integrable χo := (continuous_radialBump c _ _).integrable_of_hasCompactSupport
    (hasCompactSupport_radialBump c hlt₂)
  have hIdiff : |(∫ X, (ball c ρ).indicator φ X) - ∫ X, φ X * χi X| ≤
      B * ((∫ X, χo X) - ∫ X, χi X) := by
    have e₁ : (∫ X, (ball c ρ).indicator φ X) - ∫ X, φ X * χi X =
        ∫ X, ((ball c ρ).indicator φ X - φ X * χi X) := (integral_sub hint₀ hint₁).symm
    have e₂ : (∫ X, χo X) - ∫ X, χi X = ∫ X, (χo X - χi X) := (integral_sub hint₃ hint₂).symm
    rw [e₁, e₂, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((hint₃.sub hint₂).const_mul B)
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hpt X)
  have hvol : (∫ X, χo X) - ∫ X, χi X ≤
      volume.real (closedBall c (ρ + τ)) - volume.real (closedBall c (ρ - τ)) := by
    have h₁ : ∫ X, χo X ≤ volume.real (closedBall c (ρ + τ)) := integral_radialBump_le c hlt₂
    have h₂ : volume.real (closedBall c (ρ - τ)) ≤ ∫ X, χi X := le_integral_radialBump c hlt₁
    exact sub_le_sub h₁ h₂
  have hann := measureReal_closedBall_sub_closedBall_le hd c (ρ := ρ) hτ0 hτ1 (A := K + 2)
    (by linarith) (by linarith [norm_nonneg c])
  rw [← integral_indicator measurableSet_ball]
  have hΔ0 : 0 ≤ 2 * (d : ℝ) * τ * (K + 2) ^ (d - 1) * volume.real (ball (0 : Space d) 1) := by
    positivity
  refine (abs_sub_le_of_sandwich hθ₀ hθ₁ hB0 E₁ E₂ E₃ hsumdiff hIdiff (hvol.trans hann)
    hΔ0).trans ?_
  -- The scalar bounds.
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have hθa : 1 + |θ| ≤ 2 := by
    rw [abs_of_nonneg hθ₀]
    linarith
  have hF₁ : (1 + |θ|) * ((L + B * τ⁻¹) * (d * 3 ^ m / s)) + B * τ ≤
      (2 * d + 1) * ((L + B) * τ) := by
    have h₁ : ((L : ℝ) + B * τ⁻¹) * (d * 3 ^ m / s) ≤ d * ((L + B) * τ) :=
      (mul_le_mul_of_nonneg_left hu (by positivity)).trans
        (add_mul_inv_mul_le d hL0 hB0 hτ0 hτ1)
    have h₂ : (1 + |θ|) * (((L : ℝ) + B * τ⁻¹) * (d * 3 ^ m / s)) ≤ 2 * (d * ((L + B) * τ)) :=
      mul_le_mul hθa h₁ (by positivity) (by norm_num)
    have h₃ : B * τ ≤ (L + B) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ0.le
    linarith
  have hF₂ : (1 + |θ|) * (τ⁻¹ * (d * 3 ^ m / s)) + 1 * τ ≤ (2 * d + 1) * τ := by
    have h₁ : τ⁻¹ * (d * 3 ^ m / s) ≤ d * τ := by
      calc τ⁻¹ * (d * 3 ^ m / s) ≤ τ⁻¹ * (d * τ ^ 4) :=
            mul_le_mul_of_nonneg_left hu (inv_nonneg.2 hτ0.le)
        _ = d * τ ^ 3 := by field_simp
        _ ≤ d * τ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hτ0.le hτ1 (by norm_num))
            d.cast_nonneg
    have h₂ : (1 + |θ|) * (τ⁻¹ * (d * 3 ^ m / s)) ≤ 2 * (d * τ) :=
      mul_le_mul hθa h₁ (by positivity) (by norm_num)
    linarith
  have hP : (2 * (K + 1) + 7 : ℝ) = 2 * K + 9 := by ring
  rw [hP]
  have hP0 : (0 : ℝ) ≤ (2 * K + 9) ^ d := by positivity
  have m₁ := mul_le_mul_of_nonneg_left hF₁ hP0
  have m₂ := mul_le_mul_of_nonneg_left hF₂ hP0
  have m₃ : B * ((2 * K + 9) ^ d * ((1 + |θ|) * (τ⁻¹ * (d * 3 ^ m / s)) + 1 * τ) +
      (2 * K + 9) ^ d * ((1 + |θ|) * (τ⁻¹ * (d * 3 ^ m / s)) + 1 * τ)) ≤
      (L + B) * (2 * ((2 * K + 9) ^ d * ((2 * d + 1) * τ))) :=
    (mul_le_mul_of_nonneg_left (by linarith) hB0).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have m₄ : 2 * B * (2 * (d : ℝ) * τ * (K + 2) ^ (d - 1) * volume.real (ball (0 : Space d) 1)) ≤
      2 * (L + B) *
        (2 * (d : ℝ) * τ * (K + 2) ^ (d - 1) * volume.real (ball (0 : Space d) 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) hΔ0
  unfold densityConstant
  linarith


/-! ### Density of the infinite cluster at a center -/

/-- **Density at a center from the densities in triadic cubes.** Let `θ ∈ [0, 1]`, `K ≥ 0` and
`9^m ≤ s`. If every triadic cube `□_m(3^m k)` with `|3^m k - z|_∞ ≤ (K + 5) s` has density of
`C∞` within `s^{-1/8}` of `θ`, then `HasDensityAt ω θ K C z s` with `C = densityConstant d K`. -/
theorem hasDensityAt_of_forall_abs_clusterDensity_sub_le {ω : Config d} (hd : 1 ≤ d)
    {θ K s : ℝ} {m : ℕ} {z : Site d} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hK : 0 ≤ K)
    (hs : (9 : ℝ) ^ m ≤ s)
    (h : ∀ k : Site d, (∀ i, |(3 : ℝ) ^ m * k i - z i| ≤ (K + 5) * s) →
      |clusterDensity ω m (fun i => 3 ^ m * k i) - θ| ≤ s ^ (-(1 / 8 : ℝ))) :
    HasDensityAt ω θ K (densityConstant d K) z s :=
  fun _ _ _ _ _ hφ hB _ hc => abs_finsum_ball_sub_integral_le _ hd hθ₀ hθ₁ hK hs h hφ hB hc

/-- `HasDensityAt` for a radius `K` and a constant `C` implies it for a smaller radius and a
larger constant. -/
theorem HasDensityAt.mono {ω : Config d} {θ K K' C C' s : ℝ} {z : Site d}
    (h : HasDensityAt ω θ K C z s) (hK : K' ≤ K) (hC : C ≤ C') (hs : 0 ≤ s) :
    HasDensityAt ω θ K' C' z s := by
  intro φ L B c ρ hφ hB hφK hc
  refine (h φ L B c ρ hφ hB (fun X hX => hφK X (hK.trans_lt hX)) (hc.trans hK)).trans ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
    (Real.rpow_nonneg hs _)

end SandpileBall
