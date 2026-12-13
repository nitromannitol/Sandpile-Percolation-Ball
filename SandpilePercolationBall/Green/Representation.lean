import SandpilePercolationBall.Green.Normalized

/-!
# Potentials and the Green representation

Let `g` be the Green function of the infinite cluster `V` normalized at infinity by `Γ`
(`IsNormalizedGreenFunction`), so that `L g(·, y) = δ_y` on `V` and `g(x, y) - Γ(|x - y|) → 0`
as `x → ∞` in `V`. This file develops the potential theory of `g`.

## Main results

* `tendsto_fundamentalSolution_norm_sub_sub`, `tendsto_fundamentalSolution_dist_sub`: for `d ≥ 2`
  and fixed `Y, Y'`, `Γ(|X - Y|) - Γ(|X - Y'|) → 0` as `X → ∞`. In dimension `d ≥ 3` both terms
  tend to zero. In dimension two the difference is `-log (|X - Y| / |X - Y'|) / (2π a)`, and the
  ratio tends to one since `||X - Y| - |X - Y'|| ≤ |Y - Y'|`.
* `IsNormalizedGreenFunction.laplacian_sum_mul`, `IsNormalizedGreenFunction.tendsto_sum_mul`:
  the potential `∑_{y ∈ S} g(·, y) f(y)` of a charge `f` carried by a finite set `S ⊆ V` has
  Laplacian `f` on `V`. If the charge is neutral, `∑_{y ∈ S} f(y) = 0`, the potential tends to
  zero at infinity: it equals `∑_{y ∈ S} (g(·, y) - Γ(|· - y|) + Γ(|· - y|) - Γ(|·|)) f(y)`.
* `IsNormalizedGreenFunction.eq_sum_mul_laplacian`: **Green representation.** A function `u`
  vanishing at all but finitely many sites of `V` is the potential of its Laplacian,
  `u = ∑_{y ∈ S} g(·, y) L u(y)` on `V`, for every finite `S ⊆ V` outside of which `L u`
  vanishes on `V`. By the flux identity the charge `L u` is neutral, so the difference is
  harmonic on `V` and tends to zero at infinity, and it vanishes by the maximum principle.
* Bounds on `g` in dimension `d ≥ 3`: `g ≥ 0` on `V` (`nonneg_of_three_le`, by the minimum
  principle), `g(x, y) > 0` for `x` in the cluster of `y` (`pos_of_three_le`), and the
  superlevel sets `{t ≤ g(·, y)}`, `t > 0`, are finite (`finite_setOf_le_of_three_le`).
  Positivity can fail off the cluster of `y`: on another infinite cluster, `g(·, y)` is harmonic
  and tends to zero, hence vanishes.
* Bounds on `g` in dimension two, `a > 0`: `g(·, y) → -∞` (`tendsto_atBot_two`), so every
  superlevel set is finite (`finite_setOf_le_two`).
* `IsNormalizedGreenFunction.abs_sub_le_one`: along an open bond `g(·, y)` changes by at most
  one. If `g(z, y) < g(x, y)`, sum `L g(·, y) = δ_y` over the finite set
  `A = {w ∈ V | g(x, y) ≤ g(w, y)}`: by the flux identity, `1_{y ∈ A}` is a sum of nonnegative
  drops `g(w, y) - g(w', y)` along the open bonds leaving `A`, one of which is
  `g(x, y) - g(z, y)`.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Decay of differences of the fundamental solution -/

/-- In dimension `d ≥ 3`, `Γ(r) → 0` as `r → ∞`. -/
theorem tendsto_fundamentalSolution_atTop_of_three_le (hd : 3 ≤ d) (a : ℝ) :
    Tendsto (fundamentalSolution d a) atTop (𝓝 0) := by
  have hk : (0 : ℝ) < d - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := (tendsto_rpow_neg_atTop hk).div_const (d * (d - 2) * unitBallVolume d * a)
  rw [zero_div] at this
  refine this.congr fun r => ?_
  rw [fundamentalSolution, ite_eq_right (show d ≠ 2 by omega), neg_sub]

/-- In dimension two with `a > 0`, `Γ(r) = -log r / (2π a) → -∞` as `r → ∞`. -/
theorem tendsto_fundamentalSolution_two_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fundamentalSolution 2 a) atTop atBot := by
  have := (tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop).atBot_div_const
    (by positivity : 0 < 2 * Real.pi * a)
  refine this.congr fun r => ?_
  simp [fundamentalSolution]

/-- For `d ≥ 2` and fixed `Y, Y'`, `Γ(|X - Y|) - Γ(|X - Y'|) → 0` as `X → ∞` in `ℝ^d`. -/
theorem tendsto_fundamentalSolution_norm_sub_sub (hd : 2 ≤ d) (a : ℝ) (Y Y' : Space d) :
    Tendsto (fun X : Space d =>
        fundamentalSolution d a ‖X - Y‖ - fundamentalSolution d a ‖X - Y'‖)
      (cocompact (Space d)) (𝓝 0) := by
  have hnorm : ∀ Z : Space d, Tendsto (fun X : Space d => ‖X - Z‖) (cocompact _) atTop :=
    fun Z => by simpa only [dist_eq_norm] using tendsto_dist_right_cocompact_atTop Z
  rcases hd.eq_or_lt with rfl | hd₃
  · -- In dimension two, `|X - Y| / |X - Y'| → 1`.
    have hsmall : Tendsto (fun X : Space 2 => (‖X - Y‖ - ‖X - Y'‖) / ‖X - Y'‖)
        (cocompact _) (𝓝 0) := by
      have hinv := (tendsto_inv_atTop_zero.comp (hnorm Y')).const_mul ‖Y - Y'‖
      rw [mul_zero] at hinv
      refine squeeze_zero_norm (fun X => ?_) hinv
      rw [Function.comp_apply, Real.norm_eq_abs, abs_div, abs_norm, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (norm_nonneg _))
      exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_left, norm_sub_rev])
    have hratio : Tendsto (fun X : Space 2 => ‖X - Y‖ / ‖X - Y'‖) (cocompact _) (𝓝 1) := by
      have := hsmall.const_add 1
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [(hnorm Y').eventually_gt_atTop 0] with X hX
      field_simp
      ring
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hlog
    have := hlog.neg.div_const (2 * Real.pi * a)
    rw [neg_zero, zero_div] at this
    refine this.congr' ?_
    filter_upwards [(hnorm Y).eventually_gt_atTop 0, (hnorm Y').eventually_gt_atTop 0]
      with X h₁ h₂
    simp only [Function.comp_apply, fundamentalSolution, ↓reduceIte,
      Real.log_div h₁.ne' h₂.ne']
    ring
  · have h₀ := tendsto_fundamentalSolution_atTop_of_three_le hd₃ a
    simpa using (h₀.comp (hnorm Y)).sub (h₀.comp (hnorm Y'))

/-- Along the infinite cluster, sites tend to infinity in `ℝ^d`. -/
theorem tendsto_toEuclidean_cofinite_cocompact (ω : Config d) :
    Tendsto (fun x : infiniteCluster ω => toEuclidean (x : Site d)) cofinite
      (cocompact (Space d)) :=
  tendsto_cocompact_of_tendsto_dist_comp_atTop (toEuclidean 0) (tendsto_dist_cofinite ω 0)

/-- For `d ≥ 2` and fixed sites `y, y'`, `Γ(|x - y|) - Γ(|x - y'|) → 0` as `x → ∞` in the
infinite cluster. -/
theorem tendsto_fundamentalSolution_dist_sub (hd : 2 ≤ d) (a : ℝ) (ω : Config d)
    (y y' : Site d) :
    Tendsto (fun x : infiniteCluster ω =>
        fundamentalSolution d a (dist (toEuclidean (x : Site d)) (toEuclidean y)) -
          fundamentalSolution d a (dist (toEuclidean (x : Site d)) (toEuclidean y')))
      cofinite (𝓝 0) := by
  simpa only [Function.comp_def, dist_eq_norm] using
    (tendsto_fundamentalSolution_norm_sub_sub hd a (toEuclidean y) (toEuclidean y')).comp
      (tendsto_toEuclidean_cofinite_cocompact ω)

/-- A function on the infinite cluster that is eventually below `t` has a finite superlevel set
at height `t`. -/
lemma finite_setOf_le_of_eventually_lt {ω : Config d} {φ : Site d → ℝ} {t : ℝ}
    (h : ∀ᶠ x : infiniteCluster ω in cofinite, φ x < t) :
    {x | x ∈ infiniteCluster ω ∧ t ≤ φ x}.Finite := by
  rw [eventually_cofinite] at h
  exact (h.image Subtype.val).subset fun x hx => ⟨⟨x, hx.1⟩, not_lt.2 hx.2, rfl⟩

namespace IsNormalizedGreenFunction

/-! ### Potentials -/

/-- The potential `∑_{y ∈ S} g(·, y) f(y)` of a charge `f` carried by a finite subset `S` of the
infinite cluster has Laplacian `f` on `S` and `0` on the rest of the infinite cluster. -/
theorem laplacian_sum_mul {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) (f : Site d → ℝ) {x : Site d}
    (hx : x ∈ infiniteCluster ω) :
    laplacian ω (fun z => ∑ y ∈ S, g z y * f y) x = if x ∈ S then f x else 0 := by
  rw [laplacian_finset_sum_apply ω S (fun y z => g z y * f y),
    Finset.sum_congr rfl fun y hy => by
      rw [laplacian_mul_const_apply ω (fun z => g z y), (hg y (hS hy)).1 x hx]]
  simp only [ite_mul, one_mul, zero_mul]
  exact Finset.sum_ite_eq S x f

/-- The potential `∑_{y ∈ S} g(·, y) f(y)` of a neutral charge (`∑_{y ∈ S} f(y) = 0`) carried
by a finite subset `S` of the infinite cluster tends to zero at infinity. -/
theorem tendsto_sum_mul (hd : 2 ≤ d) {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ} (hf : ∑ y ∈ S, f y = 0) :
    Tendsto (fun x : infiniteCluster ω => ∑ y ∈ S, g x y * f y) cofinite (𝓝 0) := by
  -- Compare `g(x, y)` with `Γ(|x - y|)`, and then `Γ(|x - y|)` with `Γ(|x|)`.
  have hlim := tendsto_finsetSum S fun y hy =>
    (((hg y (hS hy)).2.add (tendsto_fundamentalSolution_dist_sub hd a ω y 0)).mul_const (f y))
  simp only [add_zero, zero_mul, Finset.sum_const_zero] at hlim
  refine hlim.congr fun x => ?_
  -- The term `Γ(|x|) ∑_{y ∈ S} f(y)` vanishes by neutrality.
  have h₀ : ∑ y ∈ S,
      -fundamentalSolution d a (dist (toEuclidean (x : Site d)) (toEuclidean 0)) * f y = 0 := by
    rw [← Finset.mul_sum, hf, mul_zero]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun y _ => ?_).trans h₀
  ring

/-! ### The Green representation -/

/-- **Green representation.** Let `u` vanish at all but finitely many sites of the infinite
cluster, and let `S` be a finite subset of the infinite cluster such that `L u` vanishes on the
rest of the infinite cluster. Then `u = ∑_{y ∈ S} g(·, y) L u(y)` on the infinite cluster. -/
theorem eq_sum_mul_laplacian (hd : 2 ≤ d) {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) {u : Site d → ℝ}
    (hu : {x | x ∈ infiniteCluster ω ∧ u x ≠ 0}.Finite) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω)
    (hLS : ∀ y ∈ infiniteCluster ω, y ∉ S → laplacian ω u y = 0) {x : Site d}
    (hx : x ∈ infiniteCluster ω) :
    u x = ∑ y ∈ S, g x y * laplacian ω u y := by
  -- `v = u 1_V` has the Laplacian of `u` on `V`, vanishes off a finite set, and its Laplacian
  -- vanishes off `V`.
  set v : Site d → ℝ := (infiniteCluster ω).indicator u with hv
  have hLv : ∀ y ∈ infiniteCluster ω, laplacian ω v y = laplacian ω u y := fun y hy =>
    laplacian_congr (Set.indicator_of_mem hy u) fun z hz =>
      Set.indicator_of_mem (mem_infiniteCluster_of_openAdj hy hz) u
  have hLv₀ : ∀ y ∉ infiniteCluster ω, laplacian ω v y = 0 := by
    intro y hy
    rw [laplacian_congr (g := fun _ => (0 : ℝ)) (Set.indicator_of_notMem hy u) fun z hz =>
      Set.indicator_of_notMem (fun hzV => hy (mem_infiniteCluster_of_openAdj hzV hz.symm)) u,
      laplacian_const]
  have hvA : ∀ z ∉ hu.toFinset, v z = 0 := by
    intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    by_cases hzV : z ∈ infiniteCluster ω
    · rw [hv, Set.indicator_of_mem hzV]
      by_contra h
      exact hz ⟨hzV, h⟩
    · exact Set.indicator_of_notMem hzV u
  have hvS : ∀ z ∉ S, laplacian ω v z = 0 := by
    intro z hz
    by_cases hzV : z ∈ infiniteCluster ω
    · rw [hLv z hzV, hLS z hzV hz]
    · exact hLv₀ z hzV
  -- The charge `L u` on `S` is neutral.
  have hneutral : ∑ y ∈ S, laplacian ω u y = 0 := by
    rw [← sum_laplacian_eq_zero hvA hvS]
    exact Finset.sum_congr rfl fun y hy => (hLv y (hS hy)).symm
  -- The difference between `u` and the potential of `L u` is harmonic on `V` and tends to zero.
  have hharm : ∀ z ∈ infiniteCluster ω,
      laplacian ω (fun z => u z - ∑ y ∈ S, g z y * laplacian ω u y) z = 0 := by
    intro z hz
    rw [laplacian_sub_apply, hg.laplacian_sum_mul hS _ hz]
    split_ifs with hzS
    · exact sub_self _
    · rw [hLS z hz hzS, sub_zero]
  have hu₀ : Tendsto (fun z : infiniteCluster ω => u z) cofinite (𝓝 0) := by
    refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
    rw [EventuallyEq, eventually_cofinite]
    exact (hu.preimage Subtype.val_injective.injOn).subset fun z hz => ⟨z.2, hz⟩
  have hlim := hu₀.sub (hg.tendsto_sum_mul hd hS hneutral)
  rw [sub_zero] at hlim
  exact sub_eq_zero.1 (eq_zero_of_harmonic_of_tendsto_zero hharm hlim x hx)

/-! ### Bounds in dimension `d ≥ 3` -/

/-- In dimension `d ≥ 3`, `g(x, y) → 0` as `x → ∞` in the infinite cluster. -/
theorem tendsto_zero_of_three_le (hd : 3 ≤ d) {a : ℝ} {ω : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {y : Site d}
    (hy : y ∈ infiniteCluster ω) :
    Tendsto (fun x : infiniteCluster ω => g x y) cofinite (𝓝 0) := by
  simpa using (hg y hy).2.add
    ((tendsto_fundamentalSolution_atTop_of_three_le hd a).comp (tendsto_dist_cofinite ω y))

/-- In dimension `d ≥ 3`, `g ≥ 0` on the infinite cluster: `g(·, y)` is superharmonic and tends
to zero at infinity. -/
theorem nonneg_of_three_le (hd : 3 ≤ d) {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) {x y : Site d} (hx : x ∈ infiniteCluster ω)
    (hy : y ∈ infiniteCluster ω) : 0 ≤ g x y :=
  nonneg_of_laplacian_nonneg_of_tendsto_zero (h := fun z => g z y)
    (fun z hz => by rw [(hg y hy).1 z hz]; split_ifs <;> norm_num)
    (hg.tendsto_zero_of_three_le hd hy) x hx

/-- In dimension `d ≥ 3`, `g(x, y) > 0` for every site `x` of the open cluster of `y`. If
`g(·, y)` vanished somewhere on this cluster, then, being nonnegative and superharmonic, it would
vanish on the whole cluster, contradicting `L g(·, y)(y) = 1`. -/
theorem pos_of_three_le (hd : 3 ≤ d) {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) {x y : Site d} (hy : y ∈ infiniteCluster ω)
    (hx : x ∈ cluster ω y) : 0 < g x y := by
  have hreach : (openGraph ω).Reachable y x := hx
  have hclosed : ∀ z ∈ infiniteCluster ω, ∀ w, OpenAdj ω z w → w ∈ infiniteCluster ω :=
    fun z hz w hzw => mem_infiniteCluster_of_openAdj hz hzw
  have hxV : x ∈ infiniteCluster ω := mem_of_reachable_of_closed hclosed hy hreach
  have hnn : ∀ z ∈ infiniteCluster ω, 0 ≤ g z y := fun z hz => hg.nonneg_of_three_le hd hz hy
  refine lt_of_le_of_ne (hnn x hxV) fun hx₀ => ?_
  -- The zero set of `g(·, y)` in `V` is closed under open neighbours.
  set Z : Set (Site d) := {z | z ∈ infiniteCluster ω ∧ g z y = 0} with hZdef
  have hZ : ∀ z ∈ Z, ∀ w, OpenAdj ω z w → w ∈ Z := by
    rintro z ⟨hzV, hz₀⟩ w hzw
    refine ⟨hclosed z hzV w hzw, ?_⟩
    have := eq_of_openAdj_of_laplacian_nonpos (h := fun v => -g v y) (x := z) ?_ ?_ w hzw
    · rw [hz₀, neg_zero, neg_eq_zero] at this
      exact this
    · rw [laplacian_neg_apply, (hg y hy).1 z hzV, neg_nonpos]
      split_ifs <;> norm_num
    · intro v hzv
      rw [hz₀, neg_zero, neg_nonpos]
      exact hnn v (hclosed z hzV v hzv)
  have hyZ : y ∈ Z := mem_of_reachable_of_closed hZ ⟨hxV, hx₀.symm⟩ hreach.symm
  -- Then `g(·, y)` vanishes at `y` and at its open neighbours, so `L g(·, y)(y) = 0`.
  have h₁ := (hg y hy).1 y hy
  rw [laplacian_congr (f := fun z => g z y) (g := fun _ => (0 : ℝ)) hyZ.2
    fun w hw => (hZ y hyZ w hw).2, laplacian_const] at h₁
  simp at h₁

/-- In dimension `d ≥ 3`, the superlevel sets `{x ∈ V | t ≤ g(x, y)}`, `t > 0`, are finite. -/
theorem finite_setOf_le_of_three_le (hd : 3 ≤ d) {a : ℝ} {ω : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {y : Site d}
    (hy : y ∈ infiniteCluster ω) {t : ℝ} (ht : 0 < t) :
    {x | x ∈ infiniteCluster ω ∧ t ≤ g x y}.Finite :=
  finite_setOf_le_of_eventually_lt
    ((hg.tendsto_zero_of_three_le hd hy).eventually (gt_mem_nhds ht))

/-! ### Bounds in dimension two -/

/-- In dimension two with `a > 0`, `g(x, y) → -∞` as `x → ∞` in the infinite cluster. -/
theorem tendsto_atBot_two {a : ℝ} (ha : 0 < a) {ω : Config 2} {g : Site 2 → Site 2 → ℝ}
    (hg : IsNormalizedGreenFunction 2 a ω g) {y : Site 2} (hy : y ∈ infiniteCluster ω) :
    Tendsto (fun x : infiniteCluster ω => g x y) cofinite atBot := by
  have := (hg y hy).2.add_atBot
    ((tendsto_fundamentalSolution_two_atTop ha).comp (tendsto_dist_cofinite ω y))
  refine this.congr fun x => ?_
  simp

/-- In dimension two with `a > 0`, every superlevel set `{x ∈ V | t ≤ g(x, y)}` is finite. -/
theorem finite_setOf_le_two {a : ℝ} (ha : 0 < a) {ω : Config 2} {g : Site 2 → Site 2 → ℝ}
    (hg : IsNormalizedGreenFunction 2 a ω g) {y : Site 2} (hy : y ∈ infiniteCluster ω)
    (t : ℝ) : {x | x ∈ infiniteCluster ω ∧ t ≤ g x y}.Finite :=
  finite_setOf_le_of_eventually_lt ((hg.tendsto_atBot_two ha hy).eventually (eventually_lt_atBot t))

end IsNormalizedGreenFunction

/-! ### Drops along open bonds -/

/-- If `L g(·, y) = δ_y` on the infinite cluster, `z` is an open neighbour of `x ∈ V` with
`g(z, y) < g(x, y)`, and the superlevel set `A = {w ∈ V | g(x, y) ≤ g(w, y)}` is finite, then
`g(x, y) - g(z, y) ≤ 1`. Summing `L g(·, y)` over `A` gives `1_{y ∈ A} ≤ 1`, and by the flux
identity this sum is the total drop of `g(·, y)` along the open bonds leaving `A`; each of these
drops is nonnegative, and `g(x, y) - g(z, y)` is one of them. -/
theorem sub_le_one_of_openAdj_of_finite {ω : Config d} {g : Site d → Site d → ℝ} {y : Site d}
    (hlap : ∀ x ∈ infiniteCluster ω, laplacian ω (fun z => g z y) x = if x = y then 1 else 0)
    {x z : Site d} (hx : x ∈ infiniteCluster ω) (hxz : OpenAdj ω x z) (hlt : g z y < g x y)
    (hfin : {w | w ∈ infiniteCluster ω ∧ g x y ≤ g w y}.Finite) : g x y - g z y ≤ 1 := by
  set A := hfin.toFinset
  have hmem : ∀ w, w ∈ A ↔ w ∈ infiniteCluster ω ∧ g x y ≤ g w y := fun w => hfin.mem_toFinset
  -- Summing `L g(·, y) = δ_y` over `A` gives at most `1`.
  have hsum : ∑ w ∈ A, laplacian ω (fun z => g z y) w ≤ 1 := by
    rw [Finset.sum_congr rfl fun w hw => hlap w ((hmem w).1 hw).1, Finset.sum_ite_eq']
    split_ifs <;> norm_num
  rw [sum_laplacian_eq_sum_boundary] at hsum
  -- A bond leaving `A` joins `w ∈ A` to a site of `V` with a smaller value.
  have hdrop : ∀ w ∈ A, ∀ w', OpenAdj ω w w' → w' ∉ A → 0 ≤ g w y - g w' y := by
    intro w hw w' hww' hw'
    have hwA := (hmem w).1 hw
    have hlt' : g w' y < g x y := not_le.1 fun hle =>
      hw' ((hmem w').2 ⟨mem_infiniteCluster_of_openAdj hwA.1 hww', hle⟩)
    linarith [hwA.2]
  set T₁ : Site d → Fin d → ℝ := fun w i =>
    if ω (w, i) ∧ w + unitVec i ∉ A then g w y - g (w + unitVec i) y else 0 with hT₁
  set T₂ : Site d → Fin d → ℝ := fun w i =>
    if ω (w - unitVec i, i) ∧ w - unitVec i ∉ A then g w y - g (w - unitVec i) y else 0
    with hT₂
  change ∑ w ∈ A, ∑ i, (T₁ w i + T₂ w i) ≤ 1 at hsum
  have h₁ : ∀ w ∈ A, ∀ i, 0 ≤ T₁ w i := by
    intro w hw i
    simp only [hT₁]
    split_ifs with h
    · exact hdrop w hw _ (openAdj_add_unitVec h.1) h.2
    · exact le_rfl
  have h₂ : ∀ w ∈ A, ∀ i, 0 ≤ T₂ w i := by
    intro w hw i
    simp only [hT₂]
    split_ifs with h
    · exact hdrop w hw _ (openAdj_sub_unitVec h.1) h.2
    · exact le_rfl
  have hxA : x ∈ A := (hmem x).2 ⟨hx, le_rfl⟩
  have hzA : z ∉ A := fun hz => (not_le.2 hlt) ((hmem z).1 hz).2
  -- The bond from `x` to `z` is one of the bonds leaving `A`.
  obtain ⟨i, hi⟩ : ∃ i, g x y - g z y ≤ T₁ x i + T₂ x i := by
    obtain ⟨i, ⟨hzeq, hb⟩ | ⟨hxeq, hb⟩⟩ := hxz
    · refine ⟨i, le_add_of_le_of_nonneg (le_of_eq ?_) (h₂ x hxA i)⟩
      simp only [hT₁]
      rw [← hzeq, ite_eq_left ⟨hb, hzA⟩]
    · refine ⟨i, le_add_of_nonneg_of_le (h₁ x hxA i) (le_of_eq ?_)⟩
      have hz : x - unitVec i = z := by rw [hxeq, add_sub_cancel_right]
      simp only [hT₂]
      rw [hz, ite_eq_left ⟨hz ▸ hb, hzA⟩]
  have hA₁ : T₁ x i + T₂ x i ≤ ∑ j, (T₁ x j + T₂ x j) :=
    Finset.single_le_sum (f := fun j => T₁ x j + T₂ x j)
      (fun j _ => add_nonneg (h₁ x hxA j) (h₂ x hxA j)) (Finset.mem_univ i)
  have hA₂ : ∑ j, (T₁ x j + T₂ x j) ≤ ∑ w ∈ A, ∑ j, (T₁ w j + T₂ w j) :=
    Finset.single_le_sum (f := fun w => ∑ j, (T₁ w j + T₂ w j))
      (fun w hw => Finset.sum_nonneg fun j _ => add_nonneg (h₁ w hw j) (h₂ w hw j)) hxA
  linarith

/-- If `L g(·, y) = δ_y` on the infinite cluster and the superlevel set of `g(·, y)` at each value
`g(w, y)` exceeding the value at an open neighbour of `w` is finite, then `g(·, y)` changes by
at most one along every open bond at a site of the infinite cluster. -/
theorem abs_sub_le_one_of_openAdj_of_finite {ω : Config d} {g : Site d → Site d → ℝ}
    {y : Site d}
    (hlap : ∀ x ∈ infiniteCluster ω, laplacian ω (fun z => g z y) x = if x = y then 1 else 0)
    (hfin : ∀ w ∈ infiniteCluster ω, ∀ w', OpenAdj ω w w' → g w' y < g w y →
      {v | v ∈ infiniteCluster ω ∧ g w y ≤ g v y}.Finite)
    {x z : Site d} (hx : x ∈ infiniteCluster ω) (hxz : OpenAdj ω x z) :
    |g x y - g z y| ≤ 1 := by
  have key : ∀ x z, x ∈ infiniteCluster ω → OpenAdj ω x z → g x y - g z y ≤ 1 := by
    intro x z hx hxz
    rcases le_or_gt (g x y) (g z y) with hle | hlt
    · linarith
    · exact sub_le_one_of_openAdj_of_finite hlap hx hxz hlt (hfin x hx z hxz hlt)
  exact abs_sub_le_iff.2
    ⟨key x z hx hxz, key z x (mem_infiniteCluster_of_openAdj hx hxz) hxz.symm⟩

namespace IsNormalizedGreenFunction

/-- In dimension `d ≥ 3`, `g(·, y)` changes by at most one along every open bond at a site of
the infinite cluster. -/
theorem abs_sub_le_one_of_three_le (hd : 3 ≤ d) {a : ℝ} {ω : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {x y z : Site d}
    (hy : y ∈ infiniteCluster ω) (hx : x ∈ infiniteCluster ω) (hxz : OpenAdj ω x z) :
    |g x y - g z y| ≤ 1 :=
  abs_sub_le_one_of_openAdj_of_finite (hg y hy).1
    (fun _ hw _ hww' hlt => hg.finite_setOf_le_of_three_le hd hy
      ((hg.nonneg_of_three_le hd (mem_infiniteCluster_of_openAdj hw hww') hy).trans_lt hlt))
    hx hxz

/-- In dimension two with `a > 0`, `g(·, y)` changes by at most one along every open bond at a
site of the infinite cluster. -/
theorem abs_sub_le_one_two {a : ℝ} (ha : 0 < a) {ω : Config 2} {g : Site 2 → Site 2 → ℝ}
    (hg : IsNormalizedGreenFunction 2 a ω g) {x y z : Site 2} (hy : y ∈ infiniteCluster ω)
    (hx : x ∈ infiniteCluster ω) (hxz : OpenAdj ω x z) : |g x y - g z y| ≤ 1 :=
  abs_sub_le_one_of_openAdj_of_finite (hg y hy).1
    (fun _ _ _ _ _ => hg.finite_setOf_le_two ha hy _) hx hxz

/-- For `d ≥ 2` and `a > 0`, `g(·, y)` changes by at most one along every open bond at a site of
the infinite cluster. -/
theorem abs_sub_le_one (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) {ω : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {x y z : Site d}
    (hy : y ∈ infiniteCluster ω) (hx : x ∈ infiniteCluster ω) (hxz : OpenAdj ω x z) :
    |g x y - g z y| ≤ 1 := by
  rcases hd.eq_or_lt with rfl | hd₃
  · exact hg.abs_sub_le_one_two ha hy hx hxz
  · exact hg.abs_sub_le_one_of_three_le hd₃ hy hx hxz

end IsNormalizedGreenFunction

end SandpileBall
