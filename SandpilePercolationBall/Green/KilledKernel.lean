import SandpilePercolationBall.Green.KilledComparison

/-!
# The killed mixed kernel on a large ball

Let `g` be a symmetric Green function of the infinite cluster `V` normalized at infinity by `Γ`,
with the bound `(dg)` beyond the thresholds `T`, let `D = V ∩ B_R(o)` and let `G_D` be the
killed Green function of `D` (`killedGreen`). For bonds `i = (x_i, k)`, `j = (x_j, l)` with all
four endpoints in `V`, compare the mixed kernel `K_ij = D_j D_i g` with the killed mixed kernel
`K^D_ij = D_j D_i G_D`: if all scales `s ≥ T₀` are good at `x_i` and at `x_j`, and
`|x_i - o| + m ≤ R`, `|x_j - o| + 2 m ≤ R` for a margin `m ≥ T₀`, then

  `|K_ij - K^D_ij| ≤ C T₀² R / m^{d+1}`

(`exists_abs_bondDiff_bondDiff_green_sub_killedGreen_le`). For `m = R / 4` this is
`C' T₀² / R^d = C' (T₀ / R)² R^{2-d}`.

## Proof

*One pole.* For a pole `y ∈ V` with `|y - o| + m ≤ R` and `T(y) ≤ m`, the function
`g(·, y) - Γ(R) - G_D(·, y)` is harmonic on `D` and equals `g(·, y) - Γ(R)` on the exit set, where
`|z - y| ∈ [m, 2R + 1)`. By `(dg)` and the Lipschitz bound of `Γ` beyond `m`, it is at most
`E = |Cg| m^{2 - d - 1/2} + (R + 1) / (d ω_d a m^{d-1}) ≤ C R / m^{d-1}` on `D`
(`HasGreenAsymptotics.abs_green_sub_sub_killedGreen_le`). Differencing across `i` at the scale
`m` gives `|D_i g(·, y) - D_i G_D(·, y)| ≤ C (T₀ / m) E`.

*Second variable.* By the symmetry of `g` and of `G_D`, `y ↦ D_i g(·, y) - D_i G_D(·, y)` agrees
on `V` with `y ↦ (g(y, x_i) - G_D(y, x_i)) - (g(y, y_i) - G_D(y, y_i))`, which is harmonic on `D`:
the unit charges at `x_i` and `y_i` cancel. Differencing across `j` at the scale `m`, where the
poles satisfy `|y - o| + m < R` and, by the good scales at `x_j`, `T(y) ≤ m / 10`, gives a second
factor `C T₀ / m`.
-/

namespace SandpileBall

variable {d : ℕ}

section OnePole

variable {a Cg : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **The Green function on the exit set of a ball.** For a pole `y ∈ V` with `|y - o| + m ≤ R`,
`m > 0`, and `T(y) ≤ m`, and every site `z` of the exit set of `V ∩ B_R(o)`,
`|g(z, y) - Γ(R)| ≤ |Cg| m^{2 - d - 1/2} + (R + 1) / (d ω_d a m^{d-1})`. -/
theorem HasGreenAsymptotics.abs_green_sub_le_of_mem_exitSet (hd : 2 ≤ d) (ha : 0 < a)
    (hG : HasGreenAsymptotics d a Cg ω g T) {o y z : Site d} {R m : ℝ} (hm : 0 < m)
    (hy : y ∈ infiniteCluster ω) (hyo : dist (toEuclidean y) (toEuclidean o) + m ≤ R)
    (hT : T y ≤ m) (hz : z ∈ exitSet ω (clusterBall ω o R)) :
    |g z y - fundamentalSolution d a R| ≤
      |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + (R + 1) / (d * unitBallVolume d * a * m ^ (d - 1)) := by
  set Z := toEuclidean z
  have hzV := coe_exitSet_subset_infiniteCluster (coe_clusterBall_subset o R) hz
  have hzo := le_dist_of_mem_exitSet_clusterBall hz
  have hzo₁ := dist_lt_of_mem_exitSet_clusterBall hz
  have hy0 := dist_nonneg (x := toEuclidean y) (y := toEuclidean o)
  have hzy : m ≤ dist Z (toEuclidean y) := by
    have := dist_triangle Z (toEuclidean y) (toEuclidean o)
    linarith
  have hzy₁ : dist Z (toEuclidean y) ≤ 2 * R + 1 := by
    have := dist_triangle Z (toEuclidean o) (toEuclidean y)
    rw [dist_comm (toEuclidean o)] at this
    linarith
  have hne : z ≠ y := by
    rintro rfl
    rw [dist_self] at hzy
    linarith
  have hp : (2 - (d : ℝ) - 1 / 2) ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h₁ : |g z y - fundamentalSolution d a (dist Z (toEuclidean y))| ≤
      |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) := by
    refine (hG y hy z hzV hne (hT.trans hzy)).trans ?_
    calc Cg * dist Z (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2)
        ≤ |Cg| * dist Z (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cg) (Real.rpow_nonneg dist_nonneg _)
      _ ≤ |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hzy hp) (abs_nonneg Cg)
  have h₂ : |fundamentalSolution d a (dist Z (toEuclidean y)) - fundamentalSolution d a R| ≤
      (R + 1) / (d * unitBallVolume d * a * m ^ (d - 1)) := by
    have hω := unitBallVolume_pos d
    refine (abs_fundamentalSolution_sub_le hd ha hm hzy (by linarith)).trans ?_
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- **The killed Green function on a large ball.** For a pole `y ∈ V` with `|y - o| + m ≤ R`,
`m > 0`, and `T(y) ≤ m`, and every site `x` of `D = V ∩ B_R(o)`,
`|g(x, y) - Γ(R) - G_D(x, y)| ≤ |Cg| m^{2 - d - 1/2} + (R + 1) / (d ω_d a m^{d-1})`: the left
side is harmonic in `x` on `D` and equals `g(·, y) - Γ(R)` on the exit set. -/
theorem HasGreenAsymptotics.abs_green_sub_sub_killedGreen_le (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {o y x : Site d} {R m : ℝ} (hm : 0 < m) (hy : y ∈ infiniteCluster ω)
    (hyo : dist (toEuclidean y) (toEuclidean o) + m ≤ R) (hT : T y ≤ m)
    (hx : x ∈ clusterBall ω o R) :
    |g x y - fundamentalSolution d a R - killedGreen ω (clusterBall ω o R) x y| ≤
      |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + (R + 1) / (d * unitBallVolume d * a * m ^ (d - 1)) := by
  refine abs_sub_killedPotential_le (F := fun x => g x y - fundamentalSolution d a R)
    (coe_clusterBall_subset o R) (fun w hw => ?_)
    (fun z hz => hG.abs_green_sub_le_of_mem_exitSet hd ha hm hy hyo hT hz) hx
  rw [laplacian_sub_apply ω (fun x => g x y), laplacian_const, sub_zero,
    (hg y hy).1 w (coe_clusterBall_subset o R hw)]

end OnePole

/-- The bound `C (T₀ / m) · C (T₀ / m) · E ≤ C² (|Cg| + 2 / A) T₀² R / m^{d+1}` of the two
harmonic differencings, for `1 ≤ m ≤ R`. -/
private theorem kernel_scalar_bound {C Cg A R T₀ m : ℝ} (hd : 2 ≤ d) (hA : 0 < A) (hm : 1 ≤ m)
    (hmR : m ≤ R) :
    C * (T₀ / m) * (C * (T₀ / m) *
        (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + (R + 1) / (A * m ^ (d - 1)))) ≤
      C ^ 2 * (|Cg| + 2 / A) * T₀ ^ 2 * R / m ^ (d + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hm0 : 0 < m := by linarith
  set X := R * m ^ 2 / m ^ (k + 3) with hX
  -- the error of `(dg)`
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

/-- **The killed mixed kernel.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`,
`C₀` and `Cg`, with the following property. Let `g` be a symmetric normalized Green function with
`(dg)` beyond the thresholds `T`, let `i = (x_i, k)` and `j = (x_j, l)` be bonds with all four
endpoints in the infinite cluster (open or closed), such that all scales `s ≥ T₀` are good at
`x_i` and at `x_j`, with `T₀ ≥ T₁`, and let `D = V ∩ B_R(o)` with `|x_i - o| + m ≤ R` and
`|x_j - o| + 2 m ≤ R` for some `m ≥ T₀`. Then the mixed kernel `K_ij = D_j D_i g` and the killed
mixed kernel `K^D_ij = D_j D_i G_D` satisfy `|K_ij - K^D_ij| ≤ C T₀² R / m^{d+1}`. -/
theorem exists_abs_bondDiff_bondDiff_green_sub_killedGreen_le {a θ : ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (i j : Bond d) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T j.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      j.1 ∈ infiniteCluster ω → j.1 + unitVec j.2 ∈ infiniteCluster ω →
      ∀ (o : Site d) (R m : ℝ), T₀ ≤ m →
      dist (toEuclidean i.1) (toEuclidean o) + m ≤ R →
      dist (toEuclidean j.1) (toEuclidean o) + 2 * m ≤ R →
      |bondDiff (fun y => bondDiff (fun x => g x y) i) j -
          bondDiff (fun y => bondDiff (fun x => killedGreen ω (clusterBall ω o R) x y) i) j| ≤
        C * T₀ ^ 2 * R / m ^ (d + 1) := by
  obtain ⟨C, T₁, hC, hT₁, hdrop⟩ := exists_abs_bondDiff_le_of_harmonic hd ha hθ C₀ Cg
  have hA : 0 < (d : ℝ) * unitBallVolume d * a := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  refine ⟨C ^ 2 * (|Cg| + 2 / (d * unitBallVolume d * a)), T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hxi hyi hxj hyj o R m hm hio hjo
  set D := clusterBall ω o R with hD_def
  have hD : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset o R
  have hT₀2 : 2 ≤ T₀ := hT₁.trans hT₀
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hj0 := dist_nonneg (x := toEuclidean j.1) (y := toEuclidean o)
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
  -- one pole: the drop across `i` of `g(·, y) - G_D(·, y)`
  have hone : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean o) + m ≤ R →
      T y ≤ m → |(g i.1 y - killedGreen ω D i.1 y) -
        (g (i.1 + unitVec i.2) y - killedGreen ω D (i.1 + unitVec i.2) y)| ≤
        C * (T₀ / m) * E := by
    intro y hy hyo hTy
    have hball : clusterBall ω i.1 m ⊆ D := clusterBall_subset_clusterBall hio
    have key := hdrop ω g T hg hG i T₀ hT₀ hgi hxi hyi m E
      (fun x => g x y - fundamentalSolution d a R - killedGreen ω D x y) hm hE
      (fun w hw => ?_)
      (fun w hw => hG.abs_green_sub_sub_killedGreen_le hd ha hg hm0 hy hyo hTy (hball hw))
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
  have hball : clusterBall ω j.1 m ⊆ D := clusterBall_subset_clusterBall (by linarith)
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
    have hwo : dist (toEuclidean w) (toEuclidean o) + m ≤ R := by
      have := dist_triangle (toEuclidean w) (toEuclidean j.1) (toEuclidean o)
      linarith
    have hTw : T w ≤ m := by
      refine (threshold_le_of_forall_isGoodScale hgj hwV).trans ?_
      have : max T₀ (dist (toEuclidean w) (toEuclidean j.1)) ≤ m := max_le hm hwj.le
      linarith
    have h := hone w hwV hwo hTw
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
  refine key.trans ((kernel_scalar_bound hd hA hm1 hmR).trans_eq ?_)
  ring

end SandpileBall
