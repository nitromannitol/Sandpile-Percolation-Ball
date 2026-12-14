import SandpilePercolationBall.Green.KilledKernel

/-!
# Killed drops and kernels in the regime of polynomial data

Let `g` be a symmetric Green function of the infinite cluster `V` normalized at infinity by `Γ`,
with the bound `(dg)` beyond the thresholds `T`, and let `D_R = V ∩ B_R(o)`. For a neutral charge
`f` on `S ⊆ V` within distance `L` of `o'`, with `|o' - o| + L + m ≤ R` for a margin `m`, write
`U_i = D_i u` for the drops of its potential `u = ∑_y g(·, y) f(y)` and `U^D_i = D_i G_{D_R} f`
for those of its killed potential; write `K_ij = D_j D_i g` and `K^D_ij = D_j D_i G_{D_R}`. For
bonds `i`, `j` with endpoints in `V`, good scales from `T₀ ≤ m` at their initial sites, and
initial sites at distance at least `2 m` from the complement of `B_R(o)`:

* `|U^D_i - U_i| ≤ C (T₀ / m) ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))`
  (`exists_abs_bondDiff_sum_mul_sub_killedPotential_le`, at the scale `m`);
* `|K^D_ij - K_ij| ≤ C T₀² R / m^{d+1}`
  (`exists_abs_bondDiff_bondDiff_green_sub_killedGreen_le`).

Hence, if `‖f‖₁, L, T₀` and the thresholds at the sources are at most `P`, the margin satisfies
`R ≤ P m`, and `P ≤ R^{1/10}`, then `|U^D_i - U_i| + |K^D_ij - K_ij| ≤ K P⁵ / R ≤ R^{-1/3}` for
all `R ≥ R₀` (`exists_abs_bondDiff_killed_sub_add_le_rpow`). This covers a margin `m = c R` at a
fixed scaled distance from the boundary as soon as `P ≥ 1 / c`. In the regime of the source,
`‖f‖₁ ≤ D^C`, `L ≤ D²`, `T₀ ≤ (log D)^C` and the thresholds are at most `(log D)^C`, so
`P = D^{C + 2}` applies as soon as `R ≤ D^C m` and `D^{C + 2} ≤ R^{1/10}`, that is
`D^C = R^{o(1)}` (`exists_abs_bondDiff_killed_sub_add_le_rpow_of_pow`). The thresholds `R₀` and
`T₁` do not depend on `P`, `m`, `C` or `D`.
-/

namespace SandpileBall

variable {d : ℕ}

/-- `x ≤ R^{1/6}` whenever `0 ≤ x` and `x⁶ ≤ R`. -/
private theorem le_rpow_one_sixth {x R : ℝ} (hx : 0 ≤ x) (h : x ^ 6 ≤ R) :
    x ≤ R ^ ((1 : ℝ) / 6) := by
  have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have e : (x ^ 6) ^ ((1 : ℝ) / 6) = x := by
    rw [show ((1 : ℝ) / 6) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hx (by norm_num)
  rwa [e] at this

/-- For `R ≥ max 1 ((K + 1)⁶)`, `0 ≤ P ≤ R^{1/10}` and `R ≤ P m`: `P ≤ m` and
`K P⁵ / R ≤ R^{-1/3}`. -/
private theorem regime_scalar {K P R m : ℝ} (hK : 0 ≤ K) (hR : max 1 ((K + 1) ^ 6) ≤ R)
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
      le_rpow_one_sixth (by linarith) ((le_max_right _ _).trans hR)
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
private theorem drop_scalar {C Cg A R T₀ F L P m : ℝ} (hd : 2 ≤ d) (hC : 0 ≤ C) (hA : 0 < A)
    (hm : 1 ≤ m) (hR : 0 < R) (hF : 0 ≤ F) (hL : 0 ≤ L) (hP1 : 1 ≤ P) (hFP : F ≤ P)
    (hLP : L ≤ P) (hTP : T₀ ≤ P) (hRm : R ≤ P * m) :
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
private theorem kernel_scalar {C T₀ P R m : ℝ} (hd : 2 ≤ d) (hC : 0 ≤ C) (hT₀ : 0 ≤ T₀)
    (hTP : T₀ ≤ P) (hm : 1 ≤ m) (hR : 1 ≤ R) (hRm : R ≤ P * m) :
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

/-- **Killed drops and kernels.** There are `R₀ ≥ 1` and `T₁ ≥ 2`, depending only on `d`, `a`,
`θ`, `C₀` and `Cg`, with the following property. Let `g` be a symmetric normalized Green function
with `(dg)` beyond the thresholds `T`, and let `i = (x_i, k)`, `j = (x_j, l)` be bonds with all
four endpoints in the infinite cluster, such that all scales `s ≥ T₀` are good at `x_i` and at
`x_j`, with `T₀ ≥ T₁`, and `|x_i - o| + 2 m ≤ R`, `|x_j - o| + 2 m ≤ R`. Let `f` be a neutral
charge vanishing off a finite set `S ⊆ V` within distance `L ≥ 0` of `o'`, with
`|o' - o| + L + m ≤ R`. If `‖f‖₁`, `L`, `T₀` and the thresholds `T(y)`, `y ∈ S`, are at most `P`,
`R ≤ P m`, `P ≤ R^{1/10}` and `R ≥ R₀`, then on `D_R = V ∩ B_R(o)`
`|U^D_i - U_i| + |K^D_ij - K_ij| ≤ R^{-1/3}`, where `U_i = D_i ∑_y g(·, y) f(y)`,
`U^D_i = D_i G_{D_R} f`, `K_ij = D_j D_i g` and `K^D_ij = D_j D_i G_{D_R}`. -/
theorem exists_abs_bondDiff_killed_sub_add_le_rpow {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ R₀ T₁ : ℝ, 1 ≤ R₀ ∧ 2 ≤ T₁ ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (i j : Bond d) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T j.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      j.1 ∈ infiniteCluster ω → j.1 + unitVec j.2 ∈ infiniteCluster ω →
      ∀ (o o' : Site d) (R L m P : ℝ) (S : Finset (Site d)) (f : Site d → ℝ),
      (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ y, y ∉ S → f y = 0) → ∑ y ∈ S, f y = 0 →
      (∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L) → 0 ≤ L →
      dist (toEuclidean o') (toEuclidean o) + L + m ≤ R →
      dist (toEuclidean i.1) (toEuclidean o) + 2 * m ≤ R →
      dist (toEuclidean j.1) (toEuclidean o) + 2 * m ≤ R →
      R₀ ≤ R → P ≤ R ^ ((1 : ℝ) / 10) → R ≤ P * m →
      ∑ y ∈ S, |f y| ≤ P → L ≤ P → T₀ ≤ P → (∀ y ∈ S, T y ≤ P) →
      |bondDiff (killedPotential ω (clusterBall ω o R) f) i -
          bondDiff (fun x => ∑ y ∈ S, g x y * f y) i| +
        |bondDiff (fun y => bondDiff (fun x => killedGreen ω (clusterBall ω o R) x y) i) j -
          bondDiff (fun y => bondDiff (fun x => g x y) i) j| ≤ R ^ (-(1 : ℝ) / 3) := by
  obtain ⟨C₁, T₁, hC₁, hT₁, h₁⟩ :=
    exists_abs_bondDiff_sum_mul_sub_killedPotential_le hd ha hθ C₀ Cg
  obtain ⟨C₂, T₂, hC₂, -, h₂⟩ :=
    exists_abs_bondDiff_bondDiff_green_sub_killedGreen_le hd ha hθ C₀ Cg
  have hA : 0 < (d : ℝ) * unitBallVolume d * a := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  set K := C₁ * (|Cg| + 1 / (d * unitBallVolume d * a)) + C₂ with hK_def
  have hK : 0 ≤ K := by positivity
  refine ⟨max 1 ((K + 1) ^ 6), max T₁ T₂, le_max_left _ _, le_max_of_le_left hT₁, ?_⟩
  intro ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hxi hyi hxj hyj o o' R L m P S f hS hf hneutral hSL
    hL hR hio hjo hR₀ hP hRm hfP hLP hTP hTS
  have hT₀2 : 2 ≤ T₀ := (le_max_of_le_left hT₁).trans hT₀
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨hPm, hfin⟩ := regime_scalar hK hR₀ (by linarith) hP hRm
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR₀
  have hm1 : 1 ≤ m := by linarith
  have hs : T₀ ≤ m := hTP.trans hPm
  have hF : 0 ≤ ∑ y ∈ S, |f y| := Finset.sum_nonneg fun y _ => abs_nonneg _
  -- the drops
  have hU := h₁ ω g T hg hG i T₀ ((le_max_left _ _).trans hT₀) hgi hxi hyi o o' R L m m S f
    hS hf hneutral hSL hL hR (by linarith) (fun y hy => (hTS y hy).trans hPm) hs (by linarith)
  rw [abs_sub_comm] at hU
  have hU' := hU.trans (drop_scalar hd hC₁ hA hm1 (by linarith) hF hL hP1 hfP hLP hTP hRm)
  -- the kernels
  have hKer := h₂ ω g T hg hG hsymm i j T₀ ((le_max_right _ _).trans hT₀) hgi hgj hxi hyi hxj hyj
    o R m hs (by linarith) hjo
  rw [abs_sub_comm] at hKer
  have hKer' := hKer.trans (kernel_scalar hd hC₂ (by linarith) hTP hm1 hR1 hRm)
  have hP45 : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
  have hsum : C₁ * (|Cg| + 1 / (d * unitBallVolume d * a)) * P ^ 4 / R + C₂ * P ^ 5 / R ≤
      K * P ^ 5 / R := by
    rw [hK_def, add_mul, add_div]
    gcongr
  linarith

/-- **Killed drops and kernels for polynomial data.** With `R₀` and `T₁` as in
`exists_abs_bondDiff_killed_sub_add_le_rpow` (independent of `m`, `C` and `D`): if
`‖f‖₁ ≤ D^C`, `L ≤ D²`, `T₀ ≤ (log D)^C` and `T(y) ≤ (log D)^C` on `S`, for some `D ≥ 1` and
`C ∈ ℕ`, and `R ≤ D^C m`, `D^{C + 2} ≤ R^{1/10}`, `R ≥ R₀`, then
`|U^D_i - U_i| + |K^D_ij - K_ij| ≤ R^{-1/3}`. -/
theorem exists_abs_bondDiff_killed_sub_add_le_rpow_of_pow {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ R₀ T₁ : ℝ, 1 ≤ R₀ ∧ 2 ≤ T₁ ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (i j : Bond d) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T j.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      j.1 ∈ infiniteCluster ω → j.1 + unitVec j.2 ∈ infiniteCluster ω →
      ∀ (o o' : Site d) (R L m D : ℝ) (C : ℕ) (S : Finset (Site d)) (f : Site d → ℝ),
      (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ y, y ∉ S → f y = 0) → ∑ y ∈ S, f y = 0 →
      (∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L) → 0 ≤ L →
      dist (toEuclidean o') (toEuclidean o) + L + m ≤ R →
      dist (toEuclidean i.1) (toEuclidean o) + 2 * m ≤ R →
      dist (toEuclidean j.1) (toEuclidean o) + 2 * m ≤ R →
      R₀ ≤ R → 1 ≤ D → D ^ (C + 2) ≤ R ^ ((1 : ℝ) / 10) → R ≤ D ^ C * m →
      ∑ y ∈ S, |f y| ≤ D ^ C → L ≤ D ^ 2 → T₀ ≤ Real.log D ^ C →
      (∀ y ∈ S, T y ≤ Real.log D ^ C) →
      |bondDiff (killedPotential ω (clusterBall ω o R) f) i -
          bondDiff (fun x => ∑ y ∈ S, g x y * f y) i| +
        |bondDiff (fun y => bondDiff (fun x => killedGreen ω (clusterBall ω o R) x y) i) j -
          bondDiff (fun y => bondDiff (fun x => g x y) i) j| ≤ R ^ (-(1 : ℝ) / 3) := by
  obtain ⟨R₀, T₁, hR₀, hT₁, h⟩ := exists_abs_bondDiff_killed_sub_add_le_rpow hd ha hθ C₀ Cg
  refine ⟨R₀, T₁, hR₀, hT₁, ?_⟩
  intro ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hxi hyi hxj hyj o o' R L m D C S f hS hf hneutral hSL
    hL hR hio hjo hRR hD hDR hRm hfD hLD hTD hTSD
  have hlog : Real.log D ^ C ≤ D ^ (C + 2) :=
    (pow_le_pow_left₀ (Real.log_nonneg hD) (Real.log_le_self (by linarith)) C).trans
      (pow_le_pow_right₀ hD (by omega))
  have hm : 0 ≤ m := by
    by_contra hm
    push Not at hm
    have := mul_neg_of_pos_of_neg (pow_pos (by linarith : (0 : ℝ) < D) C) hm
    linarith
  refine h ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hxi hyi hxj hyj o o' R L m (D ^ (C + 2)) S f hS hf
    hneutral hSL hL hR hio hjo hRR hDR ?_ ?_ ?_ (hTD.trans hlog) fun y hy => (hTSD y hy).trans hlog
  · exact hRm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by omega)) hm)
  · exact hfD.trans (pow_le_pow_right₀ hD (by omega))
  · exact hLD.trans (pow_le_pow_right₀ hD (by omega))

end SandpileBall
