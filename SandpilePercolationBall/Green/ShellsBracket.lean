import SandpilePercolationBall.Green.Shells
import SandpilePercolationBall.Green.Symmetry

/-!
# Potentials of neutral charges bracket zero on shells

Let `V = infiniteCluster ω`, `g` the Green function of `V` normalized at infinity by `Γ`, with
`a > 0`, and `u` the potential of a neutral charge `f` carried by a finite set `S ⊆ V`: `L u = f`
on `V` and `u → 0` at infinity along `V`. If `S` lies in the cube `Q_t(z)`, then on the shell
`S_t(z) = V ∩ {x : |x - z|_∞ = t}` the values of `u` take both signs or vanish, as soon as
`V ∩ Q_t(z)` is nonempty. Suppose that `u > 0` on the shell, take a pole `y ∈ V ∩ Q_t(z)`, and
compare in the exterior `V ∖ Q_t(z)`, where `u` and `g(·, y)` are harmonic.

* For `d ≥ 3`, `u ≥ ε g(·, y)` on the exterior for a small `ε > 0`, by the exterior maximum
  principle with decay. By the asymptotics `(dg)` of `g`, `g(x, z) |x - y|^{d-2}` tends to the
  same positive constant `K = 1 / (d (d - 2) ω_d a)` for every pole `z`, so by neutrality
  `u(x) |x - y|^{d-2} → 0`, while `ε g(x, y) |x - y|^{d-2} → ε K > 0`: a contradiction.
* For `d = 2`, let `0 < c₁ ≤ min_{S_t(z)} u` and `C₁ ≥ max_{S_t(z)} |g(·, y)|`. For every `ε > 0`
  the function `c₁ + ε (g(·, y) - C₁)` lies below `u` on the shell and tends to `-∞`, so it lies
  below `u` on the exterior. Letting `ε → 0`, `u ≥ c₁ > 0` on the exterior, which contradicts
  the decay of `u`. Here neutrality is not used beyond the decay of `u`.

Combined with the exterior maximum principle, the oscillation of `u` on the shell is at least
`M(t) = sup_{V ∖ Q_t(z)} |u|`.

## Main statements

* `IsNormalizedGreenFunction.eq_sum_mul_of_tendsto_zero`: the potential of a neutral charge
  vanishing at infinity is `∑_{y ∈ S} g(·, y) f(y)` on `V`.
* `HasGreenAsymptotics.tendsto_mul_dist_pow`, `HasGreenAsymptotics.tendsto_sum_mul_mul_dist_pow`:
  for `d ≥ 3`, `g(x, z) |x - y|^{d-2} → K`, and `u(x) |x - y|^{d-2} → 0` for neutral charges.
* `exists_mem_shellSites_nonpos_of_three_le`, `exists_mem_shellSites_nonpos_two`,
  `exists_mem_shellSites_nonpos`: `u ≤ 0` at some site of the shell.
* `shell_brackets_zero`: `u ≤ 0` and `u ≥ 0` at some sites of the shell.
* `shell_osc_ge`: `M(t) ≤ u x₁ - u x₂` for some sites `x₁, x₂` of the shell.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {a C : ℝ} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-! ### Representation and asymptotics of potentials -/

/-- **Potentials of neutral charges.** Let `f` be a neutral charge carried by a finite subset `S`
of the infinite cluster, and `u` a function with `L u = f` on the infinite cluster that tends to
zero at infinity along it. Then `u = ∑_{y ∈ S} g(·, y) f(y)` on the infinite cluster. -/
theorem IsNormalizedGreenFunction.eq_sum_mul_of_tendsto_zero (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ y ∈ S, f y = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {x : Site d}
    (hx : x ∈ infiniteCluster ω) : u x = ∑ y ∈ S, g x y * f y := by
  have hharm : ∀ z ∈ infiniteCluster ω,
      laplacian ω (fun z => u z - ∑ y ∈ S, g z y * f y) z = 0 := by
    intro z hz
    rw [laplacian_sub_apply, hu z hz, hg.laplacian_sum_mul hS f hz]
    split_ifs with hzS
    · exact sub_self _
    · rw [hf z hz hzS, sub_zero]
  have hlim := hu0.sub (hg.tendsto_sum_mul hd hS hneutral)
  rw [sub_zero] at hlim
  exact sub_eq_zero.1 (eq_zero_of_harmonic_of_tendsto_zero hharm hlim x hx)

/-- For `d ≥ 2` and `r > 0`, `r^{2-d} = (r^{d-2})⁻¹`. -/
lemma rpow_two_sub_eq_inv_pow (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    r ^ ((2 : ℝ) - d) = (r ^ (d - 2))⁻¹ := by
  rw [show (2 : ℝ) - d = -((d - 2 : ℕ) : ℝ) by push_cast [Nat.cast_sub hd]; ring,
    Real.rpow_neg hr.le, Real.rpow_natCast]

/-- **Asymptotics of the Green function.** In dimension `d ≥ 3`, under `(dg)`, for every pole `z`
of the infinite cluster and every site `y`, `g(x, z) |x - y|^{d-2} → 1 / (d (d - 2) ω_d a)` as
`x → ∞` along the infinite cluster. -/
theorem HasGreenAsymptotics.tendsto_mul_dist_pow (hd : 3 ≤ d)
    (h : HasGreenAsymptotics d a C ω g T) (y : Site d) {z : Site d}
    (hz : z ∈ infiniteCluster ω) :
    Tendsto (fun x : infiniteCluster ω =>
        g x z * dist (toEuclidean (x : Site d)) (toEuclidean y) ^ (d - 2))
      cofinite (𝓝 ((d : ℝ) * (d - 2) * unitBallVolume d * a)⁻¹) := by
  set ρy : infiniteCluster ω → ℝ := fun x => dist (toEuclidean (x : Site d)) (toEuclidean y)
    with hρy
  set ρz : infiniteCluster ω → ℝ := fun x => dist (toEuclidean (x : Site d)) (toEuclidean z)
    with hρz
  set K : ℝ := ((d : ℝ) * (d - 2) * unitBallVolume d * a)⁻¹ with hK
  have hd2 : d ≠ 2 := by omega
  have hlimz : Tendsto ρz cofinite atTop := tendsto_dist_cofinite ω z
  -- `|x - y| / |x - z| → 1`, since `||x - y| - |x - z|| ≤ |y - z|`.
  have hratio : Tendsto (fun x => ρy x / ρz x) cofinite (𝓝 1) := by
    have hdiff : ∀ x, |ρy x - ρz x| ≤ dist (toEuclidean y) (toEuclidean z) := fun x => by
      simp only [hρy, hρz]
      rw [dist_comm _ (toEuclidean y), dist_comm _ (toEuclidean z)]
      exact abs_dist_sub_le _ _ _
    have hb : Tendsto (fun x => dist (toEuclidean y) (toEuclidean z) * (ρz x)⁻¹) cofinite
        (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hlimz).const_mul
        (dist (toEuclidean y) (toEuclidean z))
    have h0 : Tendsto (fun x => (ρy x - ρz x) / ρz x) cofinite (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hlimz.eventually_gt_atTop 0] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hdiff x) (inv_nonneg.2 hx.le)
    have := h0.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hlimz.eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have hpow : Tendsto (fun x => (ρy x / ρz x) ^ (d - 2)) cofinite (𝓝 1) := by
    simpa using hratio.pow (d - 2)
  -- The main term `Γ(|x - z|) |x - y|^{d-2} = K (|x - y| / |x - z|)^{d-2}`.
  have hmain : Tendsto (fun x => fundamentalSolution d a (ρz x) * ρy x ^ (d - 2)) cofinite
      (𝓝 K) := by
    have := hpow.const_mul K
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hlimz.eventually_gt_atTop 0] with x hx
    simp only [fundamentalSolution, hd2, ↓reduceIte]
    rw [rpow_two_sub_eq_inv_pow (by omega) hx, div_pow, hK]
    ring
  -- The error term is `O(|x - z|^{-1/2})`.
  have herr : Tendsto (fun x : infiniteCluster ω =>
      (g x z - fundamentalSolution d a (ρz x)) * ρy x ^ (d - 2)) cofinite (𝓝 0) := by
    have hb : Tendsto (fun x => C * ρz x ^ (-(1 / 2 : ℝ)) * (ρy x / ρz x) ^ (d - 2)) cofinite
        (𝓝 0) := by
      have h₁ : Tendsto (fun x => ρz x ^ (-(1 / 2 : ℝ))) cofinite (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num)).comp hlimz
      simpa using (h₁.const_mul C).mul hpow
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hlimz.eventually_ge_atTop (max (T z) 1)] with x hx
    have hx₁ : 1 ≤ ρz x := (le_max_right _ _).trans hx
    have hxpos : 0 < ρz x := by linarith
    have hxz : (x : Site d) ≠ z := by
      rintro hxz
      simp only [hρz, hxz, dist_self] at hx₁
      norm_num at hx₁
    have hbound := h z hz x x.2 hxz ((le_max_left _ _).trans hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg dist_nonneg _)]
    calc |g x z - fundamentalSolution d a (ρz x)| * ρy x ^ (d - 2)
        ≤ C * ρz x ^ (2 - (d : ℝ) - 1 / 2) * ρy x ^ (d - 2) :=
          mul_le_mul_of_nonneg_right hbound (pow_nonneg dist_nonneg _)
      _ = C * ρz x ^ (-(1 / 2 : ℝ)) * (ρy x / ρz x) ^ (d - 2) := by
          rw [show (2 : ℝ) - d - 1 / 2 = -(1 / 2) + (2 - d) by ring, Real.rpow_add hxpos,
            rpow_two_sub_eq_inv_pow (by omega) hxpos, div_pow]
          ring
  have := herr.add hmain
  rw [zero_add] at this
  exact this.congr fun x => by ring

/-- **Decay of potentials of neutral charges.** In dimension `d ≥ 3`, under `(dg)`, the potential
`∑_{z ∈ S} g(·, z) f(z)` of a neutral charge carried by a finite subset `S` of the infinite
cluster is `o(|x - y|^{2-d})` at infinity along the infinite cluster, for every site `y`. -/
theorem HasGreenAsymptotics.tendsto_sum_mul_mul_dist_pow (hd : 3 ≤ d)
    (h : HasGreenAsymptotics d a C ω g T) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ} (hneutral : ∑ z ∈ S, f z = 0)
    (y : Site d) :
    Tendsto (fun x : infiniteCluster ω =>
        (∑ z ∈ S, g x z * f z) * dist (toEuclidean (x : Site d)) (toEuclidean y) ^ (d - 2))
      cofinite (𝓝 0) := by
  have := tendsto_finsetSum S fun z hz => (h.tendsto_mul_dist_pow hd y (hS hz)).mul_const (f z)
  rw [← Finset.mul_sum, hneutral, mul_zero] at this
  refine this.congr fun x => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

/-! ### Shells bracket zero -/

/-- A finite set on which `u` is positive carries a positive lower bound for `u`. -/
lemma exists_pos_forall_le_of_forall_pos {s : Finset (Site d)} {u : Site d → ℝ}
    (h : ∀ x ∈ s, 0 < u x) : ∃ m > 0, ∀ x ∈ s, m ≤ u x := by
  by_cases hne : s.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image _ u hne
    exact ⟨u x₀, h x₀ hx₀, hmin⟩
  · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hne⟩

/-- The infinite cluster, as a type, is infinite as soon as it is nonempty. -/
lemma infinite_coe_infiniteCluster {y : Site d} (hy : y ∈ infiniteCluster ω) :
    Infinite (infiniteCluster ω) :=
  (infinite_infiniteCluster hy).to_subtype

/-- **Shells bracket zero, `d ≥ 3`.** Let `g` satisfy `(dg)` with `a > 0`, and let `u` be the
potential of a neutral charge `f` carried by a finite set `S` of sites of the infinite cluster in
the cube `Q_t(z)`: `L u = f` on the infinite cluster and `u → 0` at infinity. If the infinite
cluster meets `Q_t(z)`, then `u ≤ 0` at some site of the shell `S_t(z)`. -/
theorem exists_mem_shellSites_nonpos_of_three_le (hd : 3 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d} {t : ℕ}
    (hSt : ∀ x ∈ S, x ∈ latticeCube z t) {y : Site d} (hy : y ∈ infiniteCluster ω)
    (hyt : y ∈ latticeCube z t) : ∃ x ∈ shellSites ω z t, u x ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm, hmu⟩ := exists_pos_forall_le_of_forall_pos hcon
  set B : ℝ := ∑ x ∈ shellSites ω z t, |g x y| + 1 with hB
  have hBpos : 0 < B := by positivity
  have hgB : ∀ x ∈ shellSites ω z t, |g x y| ≤ B := fun x hx => by
    have := Finset.single_le_sum (f := fun x => |g x y|) (fun _ _ => abs_nonneg _) hx
    linarith
  set ε : ℝ := m / B with hε
  have hεpos : 0 < ε := div_pos hm hBpos
  -- Comparison on the exterior: `ε g(·, y) ≤ u`.
  have hcomp : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → ε * g x y - u x ≤ 0 := by
    intro x hx hxt
    refine le_of_forall_shellSites_le (h := fun x => ε * g x y - u x) (fun w hw hwt => ?_)
      (fun w hw => ?_) (fun δ hδ => ?_) hx hxt
    · have hwy : w ≠ y := fun hwy => hwt (hwy ▸ hyt)
      rw [laplacian_sub_apply, laplacian_const_mul_apply ω ε (fun w => g w y),
        (hg y hy).1 w hw, hu w hw, hf w hw fun hwS => hwt (hSt w hwS)]
      simp [hwy]
    · have h₁ : ε * g w y ≤ ε * B :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hgB w hw)) hεpos.le
      have h₂ : ε * B = m := div_mul_cancel₀ m hBpos.ne'
      linarith [hmu w hw]
    · have hlim := ((hg.tendsto_zero_of_three_le hd hy).const_mul ε).sub hu0
      rw [mul_zero, sub_zero] at hlim
      exact hlim.eventually (gt_mem_nhds (by linarith))
  -- Compare the rates of decay along the exterior.
  have := infinite_coe_infiniteCluster hy
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (0 : ℝ) < d - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hKpos : 0 < ((d : ℝ) * (d - 2) * unitBallVolume d * a)⁻¹ :=
    inv_pos.2 (mul_pos (mul_pos (mul_pos hd0 hd2) (unitBallVolume_pos d)) ha)
  have hlim₁ := (hasym.tendsto_mul_dist_pow hd y hy).const_mul ε
  have hlim₂ : Tendsto (fun x : infiniteCluster ω =>
      u x * dist (toEuclidean (x : Site d)) (toEuclidean y) ^ (d - 2)) cofinite (𝓝 0) :=
    (hasym.tendsto_sum_mul_mul_dist_pow hd hS hneutral y).congr fun x => by
      rw [hg.eq_sum_mul_of_tendsto_zero (by omega) hS hf hneutral hu hu0 x.2]
  have hle := le_of_tendsto_of_tendsto hlim₁ hlim₂ <| by
    filter_upwards [eventually_notMem_latticeCube ω z t] with x hxt
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [hcomp x x.2 hxt])
      (pow_nonneg dist_nonneg _)
  linarith [mul_pos hεpos hKpos]

/-- **Shells bracket zero, `d = 2`.** Let `g` be the normalized Green function with `a > 0`, and
let `u` be harmonic on the sites of the infinite cluster outside the cube `Q_t(z)` and tend to
zero at infinity. If the infinite cluster meets `Q_t(z)`, then `u ≤ 0` at some site of the shell
`S_t(z)`. -/
theorem exists_mem_shellSites_nonpos_two (ha : 0 < a) {ω : Config 2} {g : Site 2 → Site 2 → ℝ}
    (hg : IsNormalizedGreenFunction 2 a ω g) {u : Site 2 → ℝ} {z : Site 2} {t : ℕ}
    (hharm : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → laplacian ω u x = 0)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {y : Site 2}
    (hy : y ∈ infiniteCluster ω) (hyt : y ∈ latticeCube z t) :
    ∃ x ∈ shellSites ω z t, u x ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm, hmu⟩ := exists_pos_forall_le_of_forall_pos hcon
  set B : ℝ := ∑ x ∈ shellSites ω z t, |g x y| + 1 with hB
  have hgB : ∀ x ∈ shellSites ω z t, |g x y| ≤ B := fun x hx => by
    have := Finset.single_le_sum (f := fun x => |g x y|) (fun _ _ => abs_nonneg _) hx
    linarith
  -- For every `ε > 0`, `m + ε (g(·, y) - B) ≤ u` on the exterior.
  have hcomp : ∀ ε > 0, ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t →
      m + ε * (g x y - B) - u x ≤ 0 := by
    intro ε hε x hx hxt
    refine le_of_forall_shellSites_le (h := fun x => m + ε * (g x y - B) - u x)
      (fun w hw hwt => ?_) (fun w hw => ?_) (fun δ _ => ?_) hx hxt
    · have hwy : w ≠ y := fun hwy => hwt (hwy ▸ hyt)
      rw [laplacian_sub_apply, laplacian_add_apply,
        laplacian_const_mul_apply ω ε (fun w => g w y - B), laplacian_sub_apply,
        (hg y hy).1 w hw, hharm w hw hwt]
      simp [laplacian_const, hwy]
    · have : ε * (g w y - B) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith [le_abs_self (g w y), hgB w hw])
      linarith [hmu w hw]
    · have hbot : Tendsto (fun x : infiniteCluster ω => m + ε * (g x y - B)) cofinite atBot :=
        tendsto_atBot_add_const_left _ m
          (((hg.tendsto_atBot_two ha hy).atBot_add tendsto_const_nhds).const_mul_atBot hε)
      have := hbot.atBot_add hu0.neg
      exact (this.eventually (eventually_lt_atBot (0 + δ))).mono fun x hx => by
        simpa [sub_eq_add_neg] using hx
  -- Letting `ε → 0`, `m ≤ u` on the exterior.
  have hge : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → m ≤ u x := by
    intro x hx hxt
    have hlim : Tendsto (fun ε : ℝ => m + ε * (g x y - B)) (𝓝[>] 0) (𝓝 m) := by
      have : Tendsto (fun ε : ℝ => m + ε * (g x y - B)) (𝓝 0) (𝓝 (m + 0 * (g x y - B))) :=
        tendsto_const_nhds.add (tendsto_id.mul_const _)
      rw [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    linarith [hcomp ε hε x hx hxt]
  have := infinite_coe_infiniteCluster hy
  obtain ⟨x, hxt, hxu⟩ := ((eventually_notMem_latticeCube ω z t).and
    (hu0.eventually (gt_mem_nhds hm))).exists
  linarith [hge x x.2 hxt]

/-- `L u = f` with `f` vanishing on the infinite cluster outside `Q_t(z)` makes `u` harmonic
there. -/
lemma laplacian_eq_zero_of_notMem_latticeCube {S : Finset (Site d)} {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x) {z : Site d} {t : ℕ}
    (hSt : ∀ x ∈ S, x ∈ latticeCube z t) :
    ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → laplacian ω u x = 0 :=
  fun x hx hxt => by rw [hu x hx, hf x hx fun hxS => hxt (hSt x hxS)]

/-- In dimension `d ≥ 2`, the potential of a neutral charge in `Q_t(z)` is nonpositive at some
site of the shell `S_t(z)`. -/
theorem exists_mem_shellSites_nonpos (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d} {t : ℕ}
    (hSt : ∀ x ∈ S, x ∈ latticeCube z t) {y : Site d} (hy : y ∈ infiniteCluster ω)
    (hyt : y ∈ latticeCube z t) : ∃ x ∈ shellSites ω z t, u x ≤ 0 := by
  obtain rfl | hd3 : d = 2 ∨ 3 ≤ d := by omega
  · exact exists_mem_shellSites_nonpos_two ha hg
      (laplacian_eq_zero_of_notMem_latticeCube hf hu hSt) hu0 hy hyt
  · exact exists_mem_shellSites_nonpos_of_three_le hd3 ha hg hasym hS hf hneutral hu hu0 hSt
      hy hyt

/-- **Shells bracket zero.** In dimension `d ≥ 2`, let `g` be the normalized Green function with
`a > 0`, satisfying `(dg)`. Let `u` be the potential of a neutral charge `f` carried by a finite
set `S` of sites of the infinite cluster in the cube `Q_t(z)`: `L u = f` on the infinite cluster
and `u → 0` at infinity along it. If the infinite cluster meets `Q_t(z)`, then the values of `u`
on the shell `S_t(z) = V ∩ {x : |x - z|_∞ = t}` take both signs or vanish. -/
theorem shell_brackets_zero (hd : 2 ≤ d) (ha : 0 < a) (hg : IsNormalizedGreenFunction d a ω g)
    (hasym : HasGreenAsymptotics d a C ω g T) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d} {t : ℕ}
    (hSt : ∀ x ∈ S, x ∈ latticeCube z t) {y : Site d} (hy : y ∈ infiniteCluster ω)
    (hyt : y ∈ latticeCube z t) :
    (∃ x ∈ shellSites ω z t, u x ≤ 0) ∧ ∃ x ∈ shellSites ω z t, 0 ≤ u x := by
  refine ⟨exists_mem_shellSites_nonpos hd ha hg hasym hS hf hneutral hu hu0 hSt hy hyt, ?_⟩
  obtain ⟨x, hx, hux⟩ := exists_mem_shellSites_nonpos hd ha hg hasym hS (f := fun x => -f x)
    (u := fun x => -u x) (fun x hx hxS => by rw [hf x hx hxS, neg_zero])
    (by rw [Finset.sum_neg_distrib, hneutral, neg_zero])
    (fun x hx => by rw [laplacian_neg_apply, hu x hx]) (by simpa using hu0.neg) hSt hy hyt
  exact ⟨x, hx, neg_nonpos.1 hux⟩

/-- **Oscillation on a shell.** Under the hypotheses of `shell_brackets_zero`, the oscillation of
`u` on the shell `S_t(z)` is at least `M(t) = sup_{V ∖ Q_t(z)} |u|`: there are sites `x₁, x₂` of
the shell with `M(t) ≤ u x₁ - u x₂`. -/
theorem shell_osc_ge (hd : 2 ≤ d) (ha : 0 < a) (hg : IsNormalizedGreenFunction d a ω g)
    (hasym : HasGreenAsymptotics d a C ω g T) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d} {t : ℕ}
    (hSt : ∀ x ∈ S, x ∈ latticeCube z t) {y : Site d} (hy : y ∈ infiniteCluster ω)
    (hyt : y ∈ latticeCube z t) :
    ∃ x₁ ∈ shellSites ω z t, ∃ x₂ ∈ shellSites ω z t, exteriorSup ω z t u ≤ u x₁ - u x₂ := by
  obtain ⟨⟨xn, hxn, hun⟩, ⟨xp, hxp, hup⟩⟩ :=
    shell_brackets_zero hd ha hg hasym hS hf hneutral hu hu0 hSt hy hyt
  obtain ⟨x₀, hx₀, hM⟩ := exists_mem_shellSites_exteriorSup_le
    (laplacian_eq_zero_of_notMem_latticeCube hf hu hSt) hu0 ⟨xn, hxn⟩
  rcases le_or_gt 0 (u x₀) with h₀ | h₀
  · rw [abs_of_nonneg h₀] at hM
    exact ⟨x₀, hx₀, xn, hxn, by linarith⟩
  · rw [abs_of_neg h₀] at hM
    exact ⟨xp, hxp, x₀, hx₀, by linarith⟩

end SandpileBall
