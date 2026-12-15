import SandpilePercolationBall.Percolation.CancelFiniteKilledBall
import SandpilePercolationBall.Green.CancelKernel

/-!
# Drops and kernels for a ball with any center

Let `g` be a symmetric Green function of the infinite cluster `V` normalized at infinity by `Γ`,
with (2.4) beyond the minimal scales `T`, and let `D_R = V ∩ B_R(c)` (`clusterBallAt`) for a point
`c ∈ ℝ^d`. For bonds `i = (x_i, k)`, `j = (x_j, l)` with all four endpoints in `V` and good scales
from `T₀` at `x_i` and `x_j`, compare the mixed kernel `K_ij = D_i G b_j = D_j D_i g`
(`mixedKernel`) with the kernel `K^D_ij = D_i G_D b_j = D_j D_i G_D` of the Green function of `D`
with zero values on `∂D` (`killedKernel`).

*Kernels.* If `|x_i - c| + m ≤ R` and `|x_j - c| + 2 m ≤ R` for a margin `m ≥ T₀`, then
`|K_ij - K^D_ij| ≤ C T₀² R / m^{d+1}`
(`exists_abs_bondDiff_bondDiff_green_sub_killedGreen_clusterBallAt_le`). The function
`g(·, y) - Γ(R) - G_D(·, y)` is at most `C R / m^{d-1}` on `D` for the charges at `y` at distance
at least `m` from the complement of `B_R(c)`. Differencing across `i` at the scale `m`, and then,
by the symmetry of `g` and of `G_D`, in the second variable across `j` at the scale `m`, gives two
factors `C T₀ / m`.

*Drops.* For a neutral charge `f` on `S ⊆ V` within distance `L` of `o'`, with
`|o' - c| + L + m ≤ R`, write `U_i = D_i ∑_y g(·, y) f(y)` and `U^D_i = D_i G_{D_R} f`. If
`|x_i - c| + 2 m ≤ R`, `|x_j - c| + 2 m ≤ R`, the quantities `‖f‖₁`, `L`, `T₀` and the minimal
scales at the points of `S` are at most `P`, the margin satisfies `R ≤ P m`, and `P ≤ R^{1/10}`,
then `|U^D_i - U_i| + |K^D_ij - K_ij| ≤ K P⁵ / R ≤ R^{-1/3}` for all `R ≥ R₀`
(`exists_abs_killedAt_sub_add_le_rpow`). The constants `R₀` and `T₁` do not depend on `c`, `P` or
`m`.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### Kernels -/

/-- The bound `C (T₀ / m) · C (T₀ / m) · E ≤ C² (|Cg| + 2 / A) T₀² R / m^{d+1}` of the two
harmonic differencings, for `1 ≤ m ≤ R`. -/
private theorem killedAt_kernel_scalar_bound {C Cg A R T₀ m : ℝ} (hd : 2 ≤ d) (hA : 0 < A)
    (hm : 1 ≤ m) (hmR : m ≤ R) :
    C * (T₀ / m) * (C * (T₀ / m) *
        (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + (R + 1) / (A * m ^ (d - 1)))) ≤
      C ^ 2 * (|Cg| + 2 / A) * T₀ ^ 2 * R / m ^ (d + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hm0 : 0 < m := by linarith
  set X := R * m ^ 2 / m ^ (k + 3) with hX
  -- the error of (2.4)
  have h₁ : (m : ℝ) ^ (2 - ((k + 2 : ℕ) : ℝ) - 1 / 2) ≤ X := by
    calc m ^ (2 - ((k + 2 : ℕ) : ℝ) - 1 / 2)
        ≤ m ^ (2 - ((k + 2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hm (by linarith)
      _ = m ^ 2 / m ^ (k + 2) := by
          rw [Real.rpow_sub hm0, Real.rpow_two, Real.rpow_natCast]
      _ = m * m ^ 2 / m ^ (k + 3) := by
          field_simp
          ring
      _ ≤ X := by
          rw [hX]
          gcongr
  -- the variation of `Γ`
  have h₂ : (R + 1) / (A * m ^ (k + 2 - 1)) ≤ 2 / A * X := by
    have e : 2 / A * X = 2 * R / (A * m ^ (k + 1)) := by
      rw [hX]
      field_simp
      ring
    rw [e, show k + 2 - 1 = k + 1 by omega]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hE : |Cg| * m ^ (2 - ((k + 2 : ℕ) : ℝ) - 1 / 2) + (R + 1) / (A * m ^ (k + 2 - 1)) ≤
      (|Cg| + 2 / A) * X := by
    have := mul_le_mul_of_nonneg_left h₁ (abs_nonneg Cg)
    linarith
  have hsq : 0 ≤ C * (T₀ / m) * (C * (T₀ / m)) := by
    rw [← sq]
    exact sq_nonneg _
  have e : C * (T₀ / m) * (C * (T₀ / m) * ((|Cg| + 2 / A) * X)) =
      C ^ 2 * (|Cg| + 2 / A) * T₀ ^ 2 * R / m ^ (k + 2 + 1) := by
    rw [hX]
    field_simp
  rw [← e]
  have := mul_le_mul_of_nonneg_left hE hsq
  linarith

/-- **The kernel of the Green function of a ball with any center.** There are `C` and `T₁ ≥ 2`,
depending only on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be a
symmetric Green function normalized at infinity with (2.4) beyond the minimal scales `T`, let
`i = (x_i, k)` and `j = (x_j, l)` be bonds with all four endpoints in the infinite cluster, such
that all scales `s ≥ T₀` are good at `x_i` and at `x_j`, with `T₀ ≥ T₁`, and let `D = V ∩ B_R(c)`
with `|x_i - c| + m ≤ R` and `|x_j - c| + 2 m ≤ R` for some `m ≥ T₀`. Then
`|D_j D_i g - D_j D_i G_D| ≤ C T₀² R / m^{d+1}`. -/
theorem exists_abs_bondDiff_bondDiff_green_sub_killedGreen_clusterBallAt_le {a θ : ℝ}
    (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (i j : Bond d) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T j.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      j.1 ∈ infiniteCluster ω → j.1 + unitVec j.2 ∈ infiniteCluster ω →
      ∀ (c : Space d) (R m : ℝ), T₀ ≤ m →
      dist (toEuclidean i.1) c + m ≤ R →
      dist (toEuclidean j.1) c + 2 * m ≤ R →
      |bondDiff (fun y => bondDiff (fun x => g x y) i) j -
          bondDiff (fun y => bondDiff (fun x => killedGreen ω (clusterBallAt ω c R) x y) i) j| ≤
        C * T₀ ^ 2 * R / m ^ (d + 1) := by
  obtain ⟨C, T₁, hC, hT₁, hdrop⟩ := exists_abs_bondDiff_le_of_harmonic hd ha hθ C₀ Cg
  have hA : 0 < (d : ℝ) * unitBallVolume d * a := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  refine ⟨C ^ 2 * (|Cg| + 2 / (d * unitBallVolume d * a)), T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hxi hyi hxj hyj c R m hm hic hjc
  set D := clusterBallAt ω c R with hD_def
  have hD : (D : Set (Site d)) ⊆ infiniteCluster ω := clusterBallAt_subset ω c R
  have hT₀2 : 2 ≤ T₀ := hT₁.trans hT₀
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hj0 := dist_nonneg (x := toEuclidean j.1) (y := c)
  have hmR : m ≤ R := by linarith
  set E := |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
    (R + 1) / (d * unitBallVolume d * a * m ^ (d - 1)) with hE_def
  have hE : 0 ≤ E := by
    have := unitBallVolume_pos d
    have : 0 ≤ R + 1 := by linarith
    positivity
  have hM : 0 ≤ C * (T₀ / m) * E := by
    have : 0 ≤ T₀ / m := div_nonneg (by linarith) hm0.le
    positivity
  -- one charge: the drop across `i` of `g(·, y) - G_D(·, y)`
  have hone : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) c + m ≤ R →
      T y ≤ m → |(g i.1 y - killedGreen ω D i.1 y) -
        (g (i.1 + unitVec i.2) y - killedGreen ω D (i.1 + unitVec i.2) y)| ≤
        C * (T₀ / m) * E := by
    intro y hy hyc hTy
    have hball : clusterBall ω i.1 m ⊆ D := clusterBall_subset_clusterBallAt hic
    have key := hdrop ω g T hg hG i T₀ hT₀ hgi hxi hyi m E
      (fun x => g x y - fundamentalSolution d a R - killedGreen ω D x y) hm hE
      (fun w hw => ?_)
      (fun w hw => hG.abs_green_sub_sub_killedGreen_clusterBallAt_le hd ha hg hm0 hy hyc hTy
        (hball hw))
    · refine le_of_eq_of_le ?_ key
      simp only [bondDiff]
      ring_nf
    · have hwD := hball hw
      have hK : laplacian ω (fun x => killedGreen ω D x y) w = if w = y then 1 else 0 :=
        laplacian_killedPotential hD _ hwD
      rw [laplacian_sub_apply ω (fun x => g x y - fundamentalSolution d a R), hK,
        laplacian_sub_apply ω (fun x => g x y), laplacian_const, sub_zero,
        (hg y hy).1 w (hD hwD), sub_self]
  -- the second variable
  set Ψ : Site d → ℝ := fun w => (g w i.1 - killedGreen ω D w i.1) -
    (g w (i.1 + unitVec i.2) - killedGreen ω D w (i.1 + unitVec i.2)) with hΨ
  have hball : clusterBall ω j.1 m ⊆ D := clusterBall_subset_clusterBallAt (by linarith)
  have hΨharm : ∀ w ∈ clusterBall ω j.1 m, laplacian ω Ψ w = 0 := by
    intro w hw
    have hwD := hball hw
    have hK : ∀ b, laplacian ω (fun x => killedGreen ω D x b) w = if w = b then 1 else 0 :=
      fun b => laplacian_killedPotential hD _ hwD
    rw [hΨ, laplacian_sub_apply ω (fun w => g w i.1 - killedGreen ω D w i.1),
      laplacian_sub_apply ω (fun w => g w i.1), laplacian_sub_apply ω (fun w => g w _),
      hK, hK, (hg _ hxi).1 w (hD hwD), (hg _ hyi).1 w (hD hwD)]
    simp
  have hΨbd : ∀ w ∈ clusterBall ω j.1 m, |Ψ w| ≤ C * (T₀ / m) * E := by
    intro w hw
    obtain ⟨hwV, hwj⟩ := mem_clusterBall.1 hw
    have hwc : dist (toEuclidean w) c + m ≤ R := by
      have := dist_triangle (toEuclidean w) (toEuclidean j.1) c
      linarith
    have hTw : T w ≤ m := by
      refine (threshold_le_of_forall_isGoodScale hgj hwV).trans ?_
      have : max T₀ (dist (toEuclidean w) (toEuclidean j.1)) ≤ m := max_le hm hwj.le
      linarith
    have h := hone w hwV hwc hTw
    rw [hΨ]
    dsimp only
    rw [hsymm w hwV _ hxi, hsymm w hwV _ hyi, killedGreen_comm hD w, killedGreen_comm hD w]
    exact h
  have key := hdrop ω g T hg hG j T₀ hT₀ hgj hxj hyj m _ Ψ hm hM hΨharm hΨbd
  have e : bondDiff Ψ j =
      bondDiff (fun y => bondDiff (fun x => g x y) i) j -
        bondDiff (fun y => bondDiff (fun x => killedGreen ω D x y) i) j := by
    simp only [bondDiff, hΨ]
    rw [hsymm j.1 hxj _ hxi, hsymm j.1 hxj _ hyi, hsymm _ hyj _ hxi, hsymm _ hyj _ hyi,
      killedGreen_comm hD j.1, killedGreen_comm hD j.1 (i.1 + unitVec i.2),
      killedGreen_comm hD (j.1 + unitVec j.2), killedGreen_comm hD (j.1 + unitVec j.2) (_ + _)]
    ring
  rw [e] at key
  refine key.trans ((killedAt_kernel_scalar_bound hd hA hm1 hmR).trans_eq ?_)
  ring

/-! ### The regime of polynomial data -/

/-- `x ≤ R^{1/6}` whenever `0 ≤ x` and `x⁶ ≤ R`. -/
private theorem killedAt_le_rpow_one_sixth {x R : ℝ} (hx : 0 ≤ x) (h : x ^ 6 ≤ R) :
    x ≤ R ^ ((1 : ℝ) / 6) := by
  have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have e : (x ^ 6) ^ ((1 : ℝ) / 6) = x := by
    rw [show ((1 : ℝ) / 6) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hx (by norm_num)
  rwa [e] at this

/-- For `R ≥ max 1 ((K + 1)⁶)`, `0 ≤ P ≤ R^{1/10}` and `R ≤ P m`: `P ≤ m` and
`K P⁵ / R ≤ R^{-1/3}`. -/
private theorem killedAt_regime_scalar {K P R m : ℝ} (hK : 0 ≤ K) (hR : max 1 ((K + 1) ^ 6) ≤ R)
    (hP0 : 0 ≤ P) (hP : P ≤ R ^ ((1 : ℝ) / 10)) (hRm : R ≤ P * m) :
    P ≤ m ∧ K * P ^ 5 / R ≤ R ^ (-(1 : ℝ) / 3) := by
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have h10 : 0 < R ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hR0 _
  have hm0 : 0 ≤ m := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hP0 h.le
    linarith
  refine ⟨?_, ?_⟩
  · have hsplit : R ^ ((1 : ℝ) / 10) * R ^ ((9 : ℝ) / 10) = R := by
      rw [← Real.rpow_add hR0]
      norm_num
    have h9 : R ^ ((9 : ℝ) / 10) ≤ m := by
      refine le_of_mul_le_mul_left ?_ h10
      rw [hsplit]
      exact hRm.trans (mul_le_mul_of_nonneg_right hP hm0)
    exact hP.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans h9)
  · have hK1 : K + 1 ≤ R ^ ((1 : ℝ) / 6) :=
      killedAt_le_rpow_one_sixth (by linarith) ((le_max_right _ _).trans hR)
    have hP5 : P ^ 5 ≤ R ^ ((1 : ℝ) / 2) := by
      calc P ^ 5 ≤ (R ^ ((1 : ℝ) / 10)) ^ 5 := pow_le_pow_left₀ hP0 hP 5
        _ = R ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
            norm_num
    have hKP : K * P ^ 5 ≤ R ^ ((2 : ℝ) / 3) := by
      calc K * P ^ 5 ≤ R ^ ((1 : ℝ) / 6) * R ^ ((1 : ℝ) / 2) :=
            mul_le_mul (by linarith) hP5 (by positivity) (by linarith)
        _ = R ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hR0]
            norm_num
    calc K * P ^ 5 / R ≤ R ^ ((2 : ℝ) / 3) / R := div_le_div_of_nonneg_right hKP hR0.le
      _ = R ^ (-(1 : ℝ) / 3) := by
          rw [← Real.rpow_sub_one hR0.ne']
          norm_num

/-- The bound of the drops at the scale `m` by `C (|Cg| + 1 / A) P⁴ / R`, for `F, L, T₀ ≤ P`,
`P ≥ 1`, `m ≥ 1` and `R ≤ P m`. -/
private theorem killedAt_drop_scalar {C Cg A R T₀ F L P m : ℝ} (hd : 2 ≤ d) (hC : 0 ≤ C)
    (hA : 0 < A) (hm : 1 ≤ m) (hR : 0 < R) (hF : 0 ≤ F) (hL : 0 ≤ L) (hP1 : 1 ≤ P)
    (hFP : F ≤ P) (hLP : L ≤ P) (hTP : T₀ ≤ P) (hRm : R ≤ P * m) :
    C * (T₀ / m) * (F * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + L / (A * m ^ (d - 1)))) ≤
      C * (|Cg| + 1 / A) * P ^ 4 / R := by
  have hm0 : 0 < m := by linarith
  have hp : (2 - (d : ℝ) - 1 / 2) ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h₁ : |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) ≤ P * |Cg| :=
    (mul_le_of_le_one_right (abs_nonneg Cg) (Real.rpow_le_one_of_one_le_of_nonpos hm hp)).trans
      (le_mul_of_one_le_left (abs_nonneg Cg) hP1)
  have h₂ : L / (A * m ^ (d - 1)) ≤ P * (1 / A) := by
    calc L / (A * m ^ (d - 1)) ≤ L / A :=
          div_le_div_of_nonneg_left hL hA (le_mul_of_one_le_right hA.le (one_le_pow₀ hm))
      _ ≤ P / A := div_le_div_of_nonneg_right hLP hA.le
      _ = P * (1 / A) := by ring
  have hin0 : 0 ≤ |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + L / (A * m ^ (d - 1)) := by positivity
  have hF' : F * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + L / (A * m ^ (d - 1))) ≤
      P * (P * (|Cg| + 1 / A)) :=
    mul_le_mul hFP (by linarith) hin0 (by linarith)
  have hT' : C * (T₀ / m) ≤ C * (P * P / R) := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [div_le_div_iff₀ hm0 hR]
    have : 0 ≤ P := by linarith
    calc T₀ * R ≤ P * R := mul_le_mul_of_nonneg_right hTP hR.le
      _ ≤ P * (P * m) := mul_le_mul_of_nonneg_left hRm this
      _ = P * P * m := by ring
  calc C * (T₀ / m) * (F * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + L / (A * m ^ (d - 1))))
      ≤ C * (P * P / R) * (P * (P * (|Cg| + 1 / A))) :=
        mul_le_mul hT' hF' (mul_nonneg hF hin0) (by positivity)
    _ = C * (|Cg| + 1 / A) * P ^ 4 / R := by ring

/-- The bound of the kernels `C T₀² R / m^{d+1} ≤ C P⁵ / R`, for `0 ≤ T₀ ≤ P`, `m ≥ 1`,
`R ≥ 1` and `R ≤ P m`. -/
private theorem killedAt_kernel_scalar {C T₀ P R m : ℝ} (hd : 2 ≤ d) (hC : 0 ≤ C)
    (hT₀ : 0 ≤ T₀) (hTP : T₀ ≤ P) (hm : 1 ≤ m) (hR : 1 ≤ R) (hRm : R ≤ P * m) :
    C * T₀ ^ 2 * R / m ^ (d + 1) ≤ C * P ^ 5 / R := by
  have hm0 : 0 < m := by linarith
  have hR0 : 0 < R := by linarith
  have hP0 : 0 < P := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hm0.le
    linarith
  have hm3 : m ^ 3 ≤ m ^ (d + 1) := pow_le_pow_right₀ hm (by omega)
  have hRm' : R ^ 3 ≤ P ^ 3 * m ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hR0.le hRm 3
  rw [div_le_div_iff₀ (by positivity) hR0]
  have hT2 : T₀ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hT₀ hTP 2
  calc C * T₀ ^ 2 * R * R = C * T₀ ^ 2 * R ^ 2 * 1 := by ring
    _ ≤ C * P ^ 2 * R ^ 2 * R := by
        gcongr
    _ = C * P ^ 2 * R ^ 3 := by ring
    _ ≤ C * P ^ 2 * (P ^ 3 * m ^ 3) := by gcongr
    _ ≤ C * P ^ 2 * (P ^ 3 * m ^ (d + 1)) := by gcongr
    _ = C * P ^ 5 * m ^ (d + 1) := by ring

/-- **Drops and kernels for a ball with any center.** There are `R₀ ≥ 1` and `T₁ ≥ 2`,
depending only on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be a
symmetric Green function normalized at infinity with (2.4) beyond the minimal scales `T`, and let
`i = (x_i, k)`, `j = (x_j, l)` be bonds with all four endpoints in the infinite cluster, such
that all scales `s ≥ T₀` are good at `x_i` and at `x_j`, with `T₀ ≥ T₁`, and
`|x_i - c| + 2 m ≤ R`, `|x_j - c| + 2 m ≤ R` for a point `c ∈ ℝ^d`. Let `f` be a neutral charge
vanishing off a finite set `S ⊆ V` within distance `L ≥ 0` of `o'`, with `|o' - c| + L + m ≤ R`.
If `‖f‖₁`, `L`, `T₀` and the minimal scales `T(y)`, `y ∈ S`, are at most `P`, `R ≤ P m`,
`P ≤ R^{1/10}` and `R ≥ R₀`, then on `D_R = V ∩ B_R(c)`
`|U^D_i - U_i| + |K^D_ij - K_ij| ≤ R^{-1/3}`, where `U_i = D_i ∑_y g(·, y) f(y)`,
`U^D_i = D_i G_{D_R} f`, `K^D_ij = D_i G_{D_R} b_j` and `K_ij = D_i G b_j` is the mixed kernel. -/
theorem exists_abs_killedAt_sub_add_le_rpow {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ R₀ T₁ : ℝ, 1 ≤ R₀ ∧ 2 ≤ T₁ ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (i j : Bond d) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T j.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      j.1 ∈ infiniteCluster ω → j.1 + unitVec j.2 ∈ infiniteCluster ω →
      ∀ (c : Space d) (o' : Site d) (R L m P : ℝ) (S : Finset (Site d)) (f : Site d → ℝ),
      (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ y, y ∉ S → f y = 0) → ∑ y ∈ S, f y = 0 →
      (∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L) → 0 ≤ L →
      dist (toEuclidean o') c + L + m ≤ R →
      dist (toEuclidean i.1) c + 2 * m ≤ R →
      dist (toEuclidean j.1) c + 2 * m ≤ R →
      R₀ ≤ R → P ≤ R ^ ((1 : ℝ) / 10) → R ≤ P * m →
      ∑ y ∈ S, |f y| ≤ P → L ≤ P → T₀ ≤ P → (∀ y ∈ S, T y ≤ P) →
      |bondDiff (killedPotential ω (clusterBallAt ω c R) f) i -
          bondDiff (fun x => ∑ y ∈ S, g x y * f y) i| +
        |killedKernel ω (clusterBallAt ω c R) i j - mixedKernel g i j| ≤ R ^ (-(1 : ℝ) / 3) := by
  obtain ⟨C₁, T₁, hC₁, hT₁, h₁⟩ :=
    exists_abs_bondDiff_sum_mul_sub_killedPotential_clusterBallAt_le hd ha hθ C₀ Cg
  obtain ⟨C₂, T₂, hC₂, -, h₂⟩ :=
    exists_abs_bondDiff_bondDiff_green_sub_killedGreen_clusterBallAt_le hd ha hθ C₀ Cg
  have hA : 0 < (d : ℝ) * unitBallVolume d * a := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  set K := C₁ * (|Cg| + 1 / (d * unitBallVolume d * a)) + C₂ with hK_def
  have hK : 0 ≤ K := by positivity
  refine ⟨max 1 ((K + 1) ^ 6), max T₁ T₂, le_max_left _ _, le_max_of_le_left hT₁, ?_⟩
  intro ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hxi hyi hxj hyj c o' R L m P S f hS hf hneutral hSL
    hL hR hic hjc hR₀ hP hRm hfP hLP hTP hTS
  rw [killedKernel_eq_bondDiff_bondDiff_killedGreen (clusterBallAt_subset ω c R),
    mixedKernel_eq_bondDiff_bondDiff]
  have hT₀2 : 2 ≤ T₀ := (le_max_of_le_left hT₁).trans hT₀
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨hPm, hfin⟩ := killedAt_regime_scalar hK hR₀ (by linarith) hP hRm
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR₀
  have hm1 : 1 ≤ m := by linarith
  have hs : T₀ ≤ m := hTP.trans hPm
  have hF : 0 ≤ ∑ y ∈ S, |f y| := Finset.sum_nonneg fun y _ => abs_nonneg _
  -- the drops
  have hU := h₁ ω g T hg hG i T₀ ((le_max_left _ _).trans hT₀) hgi hxi hyi c o' R L m m S f
    hS hf hneutral hSL hL hR (by linarith) (fun y hy => (hTS y hy).trans hPm) hs (by linarith)
  rw [abs_sub_comm] at hU
  have hU' := hU.trans
    (killedAt_drop_scalar hd hC₁ hA hm1 (by linarith) hF hL hP1 hfP hLP hTP hRm)
  -- the kernels
  have hKer := h₂ ω g T hg hG hsymm i j T₀ ((le_max_right _ _).trans hT₀) hgi hgj hxi hyi hxj hyj
    c R m hs (by linarith) hjc
  rw [abs_sub_comm] at hKer
  have hKer' := hKer.trans (killedAt_kernel_scalar hd hC₂ (by linarith) hTP hm1 hR1 hRm)
  have hP45 : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
  have hsum : C₁ * (|Cg| + 1 / (d * unitBallVolume d * a)) * P ^ 4 / R + C₂ * P ^ 5 / R ≤
      K * P ^ 5 / R := by
    rw [hK_def, add_mul, add_div]
    gcongr
  linarith

end SandpileBall
