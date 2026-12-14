import SandpilePercolationBall.Shape.Representation
import SandpilePercolationBall.Green.Asymptotics
import SandpilePercolationBall.Green.NearSource
import SandpilePercolationBall.Green.PotentialLimitKernel
import SandpilePercolationBall.Sandpile.Growth

/-!
# The pole term of the Green representation

The Green representation of the odometer (`IsOdometer.natCast_div_scale_sq_eq`) has the pole
term `R^{d-2} g_R(x, o)`, where `g_R = shiftedGreen d a R g`. This file compares it with the
scaled fundamental solution `Γ(|X_x|)`, `X_x = (x - o) / R`, as in the compactness step of
Section 1 of the source.

* Scaling (`rpow_mul_shiftedGreen_sub_fundamentalSolution_div`): for `R, r > 0`,
  `R^{d-2} g_R(x, y) - Γ(r / R) = R^{d-2} (g(x, y) - Γ(r))`, by the scaling identity
  `Γ(r / R) = R^{d-2} (Γ(r) + 1_{d=2} log R / (2π a))` (`fundamentalSolution_div_eq`).
* **Far field** (`HasGreenAsymptotics.abs_rpow_mul_shiftedGreen_sub_le`): beyond the threshold at
  the pole, the bound `(dg)` gives
  `|R^{d-2} g_R(x, o) - Γ(|x - o| / R)| ≤ C R^{d-2} |x - o|^{2-d-1/2}`.
  The same bound with natural powers and in scaled positions follows. At scaled distance at least
  `ε`, the right side is at most `C ε^{2-d} (ε R)^{-1/2}`
  (`HasGreenAsymptotics.abs_rpow_mul_shiftedGreen_sub_le_of_le_dist`); this is the Green bound
  used for `(pole)` outside a large fixed scaled ball.
* **Near the pole** (`HasGreenAsymptotics.fundamentalSolution_sub_le`): since `L g(·, o) = δ_o ≥ 0`
  on the cluster ball `B` of radius `r` about `o`, the minimum principle bounds `g(·, o)` on `B`
  from below by its minimum at the open neighbours of `B` outside `B`. These lie at distance
  between `r` and `r + 1` from `o`, so for `r ≥ T(o)` the bound `(dg)` there gives
  `g(x, o) ≥ Γ(r + 1) - C r^{2-d-1/2}` on `B`, and after scaling
  `R^{d-2} g_R(x, o) ≥ Γ((r + 1) / R) - C R^{d-2} r^{2-d-1/2}`.
  With `r = ε R`, eventually in `n`, every cluster site with `|X_x| < ε` has
  `R^{d-2} g_R(x, o) ≥ Γ(2ε) - 1`
  (`HasGreenAsymptotics.eventually_fundamentalSolution_two_mul_sub_one_le`). Together with
  `Γ(ρ) → ∞` as `ρ ↓ 0` (`tendsto_fundamentalSolution_nhdsGT_zero`), this gives the divergence of
  the pole term as `X_x → 0`.
-/

open Filter Topology Set

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### Scaling -/

/-- **Scaling of the fundamental solution.** For `R, r > 0`,
`Γ(r / R) = R^{d-2} (Γ(r) + 1_{d=2} log R / (2π a))`. -/
theorem fundamentalSolution_div_eq {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    fundamentalSolution d a (r / R) = R ^ ((d : ℝ) - 2) *
      (fundamentalSolution d a r + if d = 2 then Real.log R / (2 * Real.pi * a) else 0) := by
  have h := inv_pow_mul_fundamentalSolution_inv_mul (d := d) (a := a) hR hr
  have hRd : R ^ d ≠ 0 := pow_ne_zero _ hR.ne'
  rw [Real.rpow_sub hR, Real.rpow_natCast, Real.rpow_two, div_eq_inv_mul r R]
  calc fundamentalSolution d a (R⁻¹ * r)
      = R ^ d * (R⁻¹ ^ d * fundamentalSolution d a (R⁻¹ * r)) := by
        rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hRd, one_mul]
    _ = _ := by
        rw [h]
        ring

/-- The pole term at scale `R` minus the scaled fundamental solution is `R^{d-2}` times the error
of the Green function: for `R, r > 0`, `R^{d-2} g_R(x, y) - Γ(r / R) = R^{d-2} (g(x, y) - Γ(r))`. -/
theorem rpow_mul_shiftedGreen_sub_fundamentalSolution_div (g : Site d → Site d → ℝ)
    (x y : Site d) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    R ^ ((d : ℝ) - 2) * shiftedGreen d a R g x y - fundamentalSolution d a (r / R) =
      R ^ ((d : ℝ) - 2) * (g x y - fundamentalSolution d a r) := by
  rw [fundamentalSolution_div_eq hR hr, shiftedGreen]
  ring

/-- For `d ≥ 2`, `ε, R > 0` and `r ≥ ε R`, `R^{d-2} r^{2-d-1/2} ≤ ε^{2-d} (ε R)^{-1/2}`. -/
theorem rpow_sub_two_mul_rpow_le (hd : 2 ≤ d) {ε R r : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hr : ε * R ≤ r) :
    R ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ) - 1 / 2) ≤
      ε ^ (2 - (d : ℝ)) * (ε * R) ^ (-(1 / 2 : ℝ)) := by
  have hεR : 0 < ε * R := mul_pos hε hR
  have hr₀ : 0 < r := hεR.trans_le hr
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e₁ : r ^ (2 - (d : ℝ) - 1 / 2) = r ^ (2 - (d : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hr₀]
    ring_nf
  have e₂ : R ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ)) = (r / R) ^ (2 - (d : ℝ)) := by
    rw [Real.div_rpow hr₀.le hR.le, show (d : ℝ) - 2 = -(2 - (d : ℝ)) by ring,
      Real.rpow_neg hR.le, div_eq_mul_inv, mul_comm]
  have h₁ : (r / R) ^ (2 - (d : ℝ)) ≤ ε ^ (2 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hε ((le_div_iff₀ hR).2 hr) (by linarith)
  have h₂ : r ^ (-(1 / 2 : ℝ)) ≤ (ε * R) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hεR hr (by norm_num)
  calc R ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ) - 1 / 2)
      = (R ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ))) * r ^ (-(1 / 2 : ℝ)) := by
        rw [e₁, mul_assoc]
    _ = (r / R) ^ (2 - (d : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by rw [e₂]
    _ ≤ ε ^ (2 - (d : ℝ)) * (ε * R) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul h₁ h₂ (Real.rpow_nonneg hr₀.le _) (Real.rpow_nonneg hε.le _)

/-- For `d ≥ 2` and `a > 0`, `Γ(ρ) → ∞` as `ρ ↓ 0`. -/
theorem tendsto_fundamentalSolution_nhdsGT_zero (hd : 2 ≤ d) (ha : 0 < a) :
    Tendsto (fundamentalSolution d a) (𝓝[>] 0) atTop := by
  rcases eq_or_ne d 2 with rfl | hd₂
  · refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const
      (by positivity : 0 < 2 * Real.pi * a) |>.congr fun ρ => ?_
    rw [fundamentalSolution_two, Function.comp_apply]
  · have hd' : (2 : ℝ) < d := by
      have : 2 < d := lt_of_le_of_ne hd (Ne.symm hd₂)
      exact_mod_cast this
    have hc : 0 < (d : ℝ) * (d - 2) * unitBallVolume d * a := by
      have := unitBallVolume_pos d
      have : (0 : ℝ) < d - 2 := by linarith
      positivity
    refine (tendsto_rpow_neg_nhdsGT_zero (by linarith : (2 : ℝ) - d < 0)).atTop_div_const hc
      |>.congr fun ρ => ?_
    rw [fundamentalSolution_of_ne_two hd₂]

/-! ### The far field -/

namespace HasGreenAsymptotics

variable {C : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ} {o x : Site d}

/-- **The pole term in the far field.** Beyond the threshold at the pole `o`, for every `R > 0`,
`|R^{d-2} g_R(x, o) - Γ(|x - o| / R)| ≤ C R^{d-2} |x - o|^{2-d-1/2}`. -/
theorem abs_rpow_mul_shiftedGreen_sub_le (h : HasGreenAsymptotics d a C ω g T)
    (ho : o ∈ infiniteCluster ω) (hx : x ∈ infiniteCluster ω) (hxo : x ≠ o)
    (hT : T o ≤ dist (toEuclidean x) (toEuclidean o)) {R : ℝ} (hR : 0 < R) :
    |R ^ ((d : ℝ) - 2) * shiftedGreen d a R g x o -
        fundamentalSolution d a (dist (toEuclidean x) (toEuclidean o) / R)| ≤
      C * R ^ ((d : ℝ) - 2) * dist (toEuclidean x) (toEuclidean o) ^ (2 - (d : ℝ) - 1 / 2) := by
  have hr : 0 < dist (toEuclidean x) (toEuclidean o) :=
    one_pos.trans_le (one_le_dist_toEuclidean hxo)
  have hRp : 0 < R ^ ((d : ℝ) - 2) := Real.rpow_pos_of_pos hR _
  rw [rpow_mul_shiftedGreen_sub_fundamentalSolution_div g x o hR hr, abs_mul, abs_of_pos hRp,
    mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h o ho x hx hxo hT) hRp.le

/-- **The pole term in the far field, natural powers.** For `d ≥ 2`, beyond the threshold at the
pole `o`, for every `R > 0`,
`|R^{d-2} g_R(x, o) - Γ(|x - o| / R)| ≤ C R^{d-2} |x - o|^{2-d-1/2}`. -/
theorem abs_pow_mul_shiftedGreen_sub_le (hd : 2 ≤ d) (h : HasGreenAsymptotics d a C ω g T)
    (ho : o ∈ infiniteCluster ω) (hx : x ∈ infiniteCluster ω) (hxo : x ≠ o)
    (hT : T o ≤ dist (toEuclidean x) (toEuclidean o)) {R : ℝ} (hR : 0 < R) :
    |R ^ (d - 2) * shiftedGreen d a R g x o -
        fundamentalSolution d a (dist (toEuclidean x) (toEuclidean o) / R)| ≤
      C * R ^ (d - 2) * dist (toEuclidean x) (toEuclidean o) ^ (2 - (d : ℝ) - 1 / 2) := by
  simpa only [rpow_natCast_sub_two hd] using h.abs_rpow_mul_shiftedGreen_sub_le ho hx hxo hT hR

/-- **The pole term in the far field, scaled positions.** For `n ≥ 1` grains, `R = n^{1/d}` and
`X_x = (x - o) / R`, beyond the threshold at the pole `o`,
`|R^{d-2} g_R(x, o) - Γ(|X_x|)| ≤ C R^{d-2} |x - o|^{2-d-1/2}`. -/
theorem abs_scale_rpow_mul_shiftedGreen_sub_le (h : HasGreenAsymptotics d a C ω g T)
    (ho : o ∈ infiniteCluster ω) (hx : x ∈ infiniteCluster ω) (hxo : x ≠ o)
    (hT : T o ≤ dist (toEuclidean x) (toEuclidean o)) {n : ℕ} (hn : 0 < n) :
    |scale d n ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d n) g x o -
        fundamentalSolution d a ‖scaledPosition d o n x‖| ≤
      C * scale d n ^ ((d : ℝ) - 2) *
        dist (toEuclidean x) (toEuclidean o) ^ (2 - (d : ℝ) - 1 / 2) := by
  rw [norm_scaledPosition]
  exact h.abs_rpow_mul_shiftedGreen_sub_le ho hx hxo hT (scale_pos d hn)

/-- **The pole term at scaled distance at least `ε`.** For `d ≥ 2`, `C ≥ 0`, `ε, R > 0` and a
site `x` of the infinite cluster with `|x - o| ≥ ε R` and `|x - o| ≥ T(o)`,
`|R^{d-2} g_R(x, o) - Γ(|x - o| / R)| ≤ C ε^{2-d} (ε R)^{-1/2}`. -/
theorem abs_rpow_mul_shiftedGreen_sub_le_of_le_dist (hd : 2 ≤ d) (hC : 0 ≤ C)
    (h : HasGreenAsymptotics d a C ω g T) (ho : o ∈ infiniteCluster ω)
    (hx : x ∈ infiniteCluster ω) (hT : T o ≤ dist (toEuclidean x) (toEuclidean o))
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (hεR : ε * R ≤ dist (toEuclidean x) (toEuclidean o)) :
    |R ^ ((d : ℝ) - 2) * shiftedGreen d a R g x o -
        fundamentalSolution d a (dist (toEuclidean x) (toEuclidean o) / R)| ≤
      C * (ε ^ (2 - (d : ℝ)) * (ε * R) ^ (-(1 / 2 : ℝ))) := by
  have hxo : x ≠ o := by
    rintro rfl
    rw [dist_self] at hεR
    exact absurd hεR (not_le.2 (mul_pos hε hR))
  refine (h.abs_rpow_mul_shiftedGreen_sub_le ho hx hxo hT hR).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_sub_two_mul_rpow_le hd hε hR hεR) hC

/-- **The pole term at scaled distance at least `ε`, scaled positions.** For `d ≥ 2`, `C ≥ 0`,
`n ≥ 1` grains, `R = n^{1/d}` and a site `x` of the infinite cluster with `|X_x| ≥ ε > 0` and
`|x - o| ≥ T(o)`, `|R^{d-2} g_R(x, o) - Γ(|X_x|)| ≤ C ε^{2-d} (ε R)^{-1/2}`. -/
theorem abs_scale_rpow_mul_shiftedGreen_sub_le_of_le_norm (hd : 2 ≤ d) (hC : 0 ≤ C)
    (h : HasGreenAsymptotics d a C ω g T) (ho : o ∈ infiniteCluster ω)
    (hx : x ∈ infiniteCluster ω) (hT : T o ≤ dist (toEuclidean x) (toEuclidean o))
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (hεX : ε ≤ ‖scaledPosition d o n x‖) :
    |scale d n ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d n) g x o -
        fundamentalSolution d a ‖scaledPosition d o n x‖| ≤
      C * (ε ^ (2 - (d : ℝ)) * (ε * scale d n) ^ (-(1 / 2 : ℝ))) := by
  have hR := scale_pos d hn
  rw [norm_scaledPosition, le_div_iff₀ hR] at hεX
  rw [norm_scaledPosition]
  exact h.abs_rpow_mul_shiftedGreen_sub_le_of_le_dist hd hC ho hx hT hε hR hεX

end HasGreenAsymptotics

/-! ### Near the pole -/

/-- **Minimum principle for the Green function.** Let `A` be a finite set of sites of the
infinite cluster and `o` a pole in the infinite cluster. Since `L g(·, o) = δ_o ≥ 0` on `A`, if
`g(·, o) ≥ m` at every open neighbour of `A` outside `A`, then `g(·, o) ≥ m` on `A`. -/
theorem IsNormalizedGreenFunction.le_of_forall_openAdj_notMem {ω : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {o : Site d}
    (ho : o ∈ infiniteCluster ω) {A : Finset (Site d)}
    (hA : (A : Set (Site d)) ⊆ infiniteCluster ω) {m : ℝ}
    (hbd : ∀ y ∈ A, ∀ z, OpenAdj ω y z → z ∉ A → m ≤ g z o) {x : Site d} (hx : x ∈ A) :
    m ≤ g x o := by
  have hL : ∀ y ∈ A, laplacian ω (fun z => -g z o) y ≤ 0 := by
    intro y hy
    rw [laplacian_neg_apply, (hg o ho).1 y (hA hy), neg_nonpos]
    split_ifs <;> norm_num
  exact neg_le_neg_iff.1 (le_of_laplacian_nonpos hA (M := -m) hL
    (fun y hy z hyz hz => neg_le_neg (hbd y hy z hyz hz)) hx)

namespace HasGreenAsymptotics

variable {C : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ} {o x : Site d}

/-- **Lower bound near the pole.** For `d ≥ 2`, `a > 0` and `C ≥ 0`, let `r` be at least the
threshold `T(o)` at the pole. Then every site `x` of the infinite cluster with `|x - o| < r` has
`g(x, o) ≥ Γ(r + 1) - C r^{2-d-1/2}`. By the minimum principle on the cluster ball of radius `r`
about `o`, it suffices to bound `g(·, o)` at the open neighbours of the ball outside it; these lie
at distance between `r` and `r + 1` from `o`, where `(dg)` applies. -/
theorem fundamentalSolution_sub_le (hd : 2 ≤ d) (ha : 0 < a) (hC : 0 ≤ C)
    (hg : IsNormalizedGreenFunction d a ω g) (h : HasGreenAsymptotics d a C ω g T)
    (ho : o ∈ infiniteCluster ω) {r : ℝ} (hT : T o ≤ r) (hx : x ∈ infiniteCluster ω)
    (hxr : dist (toEuclidean x) (toEuclidean o) < r) :
    fundamentalSolution d a (r + 1) - C * r ^ (2 - (d : ℝ) - 1 / 2) ≤ g x o := by
  have hr : 0 < r := dist_nonneg.trans_lt hxr
  refine hg.le_of_forall_openAdj_notMem ho (coe_clusterBall_subset o r)
    (fun y hy z hyz hz => ?_) (mem_clusterBall.2 ⟨hx, hxr⟩)
  obtain ⟨hyV, hyr⟩ := mem_clusterBall.1 hy
  have hzV : z ∈ infiniteCluster ω := mem_infiniteCluster_of_openAdj hyV hyz
  have hrz : r ≤ dist (toEuclidean z) (toEuclidean o) :=
    not_lt.1 fun hlt => hz (mem_clusterBall.2 ⟨hzV, hlt⟩)
  have hz₁ : dist (toEuclidean z) (toEuclidean o) ≤ r + 1 := by
    calc dist (toEuclidean z) (toEuclidean o)
        ≤ dist (toEuclidean z) (toEuclidean y) + dist (toEuclidean y) (toEuclidean o) :=
          dist_triangle _ _ _
      _ ≤ r + 1 := by
          rw [dist_comm, hyz.dist_toEuclidean]
          linarith
  have hz₀ : 0 < dist (toEuclidean z) (toEuclidean o) := hr.trans_le hrz
  have hzo : z ≠ o := by
    rintro rfl
    rw [dist_self] at hz₀
    exact lt_irrefl 0 hz₀
  have hdg := abs_le.1 (h o ho z hzV hzo (hT.trans hrz))
  have hΓ : fundamentalSolution d a (r + 1) ≤
      fundamentalSolution d a (dist (toEuclidean z) (toEuclidean o)) :=
    antitoneOn_fundamentalSolution hd ha (mem_Ioi.2 hz₀) (mem_Ioi.2 (by linarith)) hz₁
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : dist (toEuclidean z) (toEuclidean o) ^ (2 - (d : ℝ) - 1 / 2) ≤
      r ^ (2 - (d : ℝ) - 1 / 2) :=
    Real.rpow_le_rpow_of_nonpos hr hrz (by linarith)
  have hCpow := mul_le_mul_of_nonneg_left hpow hC
  linarith [hdg.1]

/-- **Lower bound near the pole, scaled.** Under the hypotheses of `fundamentalSolution_sub_le`,
for every `R > 0`, `R^{d-2} g_R(x, o) ≥ Γ((r + 1) / R) - C R^{d-2} r^{2-d-1/2}`. -/
theorem fundamentalSolution_div_sub_le (hd : 2 ≤ d) (ha : 0 < a) (hC : 0 ≤ C)
    (hg : IsNormalizedGreenFunction d a ω g) (h : HasGreenAsymptotics d a C ω g T)
    (ho : o ∈ infiniteCluster ω) {r : ℝ} (hT : T o ≤ r) (hx : x ∈ infiniteCluster ω)
    (hxr : dist (toEuclidean x) (toEuclidean o) < r) {R : ℝ} (hR : 0 < R) :
    fundamentalSolution d a ((r + 1) / R) - C * R ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ) - 1 / 2) ≤
      R ^ ((d : ℝ) - 2) * shiftedGreen d a R g x o := by
  have hr : 0 < r := dist_nonneg.trans_lt hxr
  have key := rpow_mul_shiftedGreen_sub_fundamentalSolution_div (a := a) g x o hR
    (by linarith : 0 < r + 1)
  have hlow := h.fundamentalSolution_sub_le hd ha hC hg ho hT hx hxr
  have hRp : 0 ≤ R ^ ((d : ℝ) - 2) := Real.rpow_nonneg hR.le _
  have h₂ : R ^ ((d : ℝ) - 2) * (-(C * r ^ (2 - (d : ℝ) - 1 / 2))) ≤
      R ^ ((d : ℝ) - 2) * (g x o - fundamentalSolution d a (r + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hRp
  linarith

/-- **Lower bound near the pole at scale `ε R`.** For `d ≥ 2`, `a > 0`, `C ≥ 0` and `ε, R > 0`
with `T(o) ≤ ε R`, `1 ≤ ε R` and `C ε^{2-d} (ε R)^{-1/2} ≤ 1`, every site `x` of the infinite
cluster with `|x - o| < ε R` has `R^{d-2} g_R(x, o) ≥ Γ(2ε) - 1`. -/
theorem fundamentalSolution_two_mul_sub_one_le (hd : 2 ≤ d) (ha : 0 < a) (hC : 0 ≤ C)
    (hg : IsNormalizedGreenFunction d a ω g) (h : HasGreenAsymptotics d a C ω g T)
    (ho : o ∈ infiniteCluster ω) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (hT : T o ≤ ε * R)
    (hεR : 1 ≤ ε * R) (hCR : C * (ε ^ (2 - (d : ℝ)) * (ε * R) ^ (-(1 / 2 : ℝ))) ≤ 1)
    (hx : x ∈ infiniteCluster ω) (hxε : dist (toEuclidean x) (toEuclidean o) < ε * R) :
    fundamentalSolution d a (2 * ε) - 1 ≤ R ^ ((d : ℝ) - 2) * shiftedGreen d a R g x o := by
  have h₁ := h.fundamentalSolution_div_sub_le hd ha hC hg ho hT hx hxε hR
  have hle : (ε * R + 1) / R ≤ 2 * ε := by
    rw [div_le_iff₀ hR]
    linarith
  have hΓ : fundamentalSolution d a (2 * ε) ≤ fundamentalSolution d a ((ε * R + 1) / R) :=
    antitoneOn_fundamentalSolution hd ha (mem_Ioi.2 (by positivity))
      (mem_Ioi.2 (by positivity)) hle
  have h₂ : C * R ^ ((d : ℝ) - 2) * (ε * R) ^ (2 - (d : ℝ) - 1 / 2) ≤ 1 := by
    calc C * R ^ ((d : ℝ) - 2) * (ε * R) ^ (2 - (d : ℝ) - 1 / 2)
        = C * (R ^ ((d : ℝ) - 2) * (ε * R) ^ (2 - (d : ℝ) - 1 / 2)) := mul_assoc _ _ _
      _ ≤ C * (ε ^ (2 - (d : ℝ)) * (ε * R) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (rpow_sub_two_mul_rpow_le hd hε hR le_rfl) hC
      _ ≤ 1 := hCR
  linarith

/-- **Lower bound near the pole, eventually in `n`.** Let `d ≥ 2`, `a > 0`, `C ≥ 0`, let `o n` be
sources in the infinite cluster, and let `ε > 0` be such that eventually the threshold `T(o n)`
is at most `ε R`, `R = n^{1/d}`. Then eventually, every site `x` of the infinite cluster with
`|X_x| < ε` has `R^{d-2} g_R(x, o n) ≥ Γ(2ε) - 1`. -/
theorem eventually_fundamentalSolution_two_mul_sub_one_le (hd : 2 ≤ d) (ha : 0 < a)
    (hC : 0 ≤ C) (hg : IsNormalizedGreenFunction d a ω g) (h : HasGreenAsymptotics d a C ω g T)
    {o : ℕ → Site d} (ho : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω) {ε : ℝ} (hε : 0 < ε)
    (hT : ∀ᶠ n in atTop, T (o n) ≤ ε * scale d n) :
    ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x‖ < ε →
      fundamentalSolution d a (2 * ε) - 1 ≤
        scale d n ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d n) g x (o n) := by
  have hεR : Tendsto (fun n : ℕ => ε * scale d n) atTop atTop :=
    (tendsto_scale_atTop (by omega)).const_mul_atTop hε
  have hlim : Tendsto (fun n : ℕ => C * (ε ^ (2 - (d : ℝ)) * (ε * scale d n) ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hεR).const_mul
      (C * ε ^ (2 - (d : ℝ)))
    rw [mul_zero] at this
    exact this.congr fun n => by rw [Function.comp_apply, mul_assoc]
  filter_upwards [ho, hT, hεR.eventually_ge_atTop 1, (hlim.eventually (gt_mem_nhds one_pos)),
    eventually_gt_atTop 0] with n hon hTn h₁ h₂ hn x hx hxε
  have hR := scale_pos d hn
  rw [norm_scaledPosition, div_lt_iff₀ hR] at hxε
  exact h.fundamentalSolution_two_mul_sub_one_le hd ha hC hg hon hε hR hTn h₁ h₂.le hx hxε

end HasGreenAsymptotics

end SandpileBall
