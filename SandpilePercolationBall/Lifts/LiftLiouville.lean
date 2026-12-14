import SandpilePercolationBall.Lifts.LiftExistence

/-!
# Harmonic functions of polynomial growth on the infinite cluster

Section 2.1 of the proof, paragraph "Lifts", consequences (a) and (b). Fix a center `z` and lifts
`L` of the harmonic polynomials of degree at most `j` beyond the scale `T₀ > 0`
(`IsLift ω z T₀ C j L`).

* (a) The space `A_j = harmonicGrowth ω z j` of functions harmonic on the infinite cluster `V`
  with `N_s(f) = O(s^j)` consists exactly of the lifts, up to their values off `V`
  (`IsLift.mem_harmonicGrowth_iff`); the polynomial is determined by the lift
  (`IsLift.eq_of_eqOn`). Indeed, by `(ad)` with `h = f` at scale `s`,
  `N_r(f - liftOf L j P_s) ≤ C (r / s)^{j + 1 - ν} N_s(f) = O(s^{ν - 1}) → 0`, so on each ball
  `V ∩ B_r(z)` the function `f` lies in the closure of the finite-dimensional space of
  restrictions of lifts, which is closed; the polynomials obtained for different `r` coincide by
  uniqueness.
* (b) Liouville: a function harmonic on `V` with `N_s(f) = o(s)` is constant on `V`
  (`IsLift.exists_eq_const`, `exists_eq_const_of_isLittleO`). By (a) with `j = 1` it is the lift
  of a polynomial `P` of degree at most one, and `t ‖P₁‖ ≤ C N_t(f) = o(t)` forces `P₁ = 0`.

Since lifts are only constrained on `V`, statement (a) identifies the elements of `A_j` with lifts
on `V`, not everywhere.
-/

open Asymptotics Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The space `A_j` of functions harmonic on the infinite cluster with `N_s(f) = O(s^j)` as
`s → ∞`, where `N_s` is the supremum over `V ∩ B_s(z)`. -/
def harmonicGrowth (ω : Config d) (z : Site d) (j : ℕ) : Submodule ℝ (Site d → ℝ) where
  carrier := {f | (∀ x ∈ infiniteCluster ω, laplacian ω f x = 0) ∧
    (fun s => ballSup ω z s f) =O[atTop] fun s => s ^ j}
  add_mem' {f g} hf hg := by
    refine ⟨fun x hx => ?_, ?_⟩
    · change laplacian ω (fun y => f y + g y) x = 0
      rw [laplacian_add_apply, hf.1 x hx, hg.1 x hx, add_zero]
    refine IsBigO.trans ?_ (hf.2.add hg.2)
    refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg ballSup_nonneg,
      Real.norm_of_nonneg (add_nonneg ballSup_nonneg ballSup_nonneg), one_mul]
    exact ballSup_add_le
  zero_mem' := by
    refine ⟨fun x _ => laplacian_const ω (0 : ℝ) x, ?_⟩
    simp only [ballSup_zero]
    exact isBigO_zero _ _
  smul_mem' c f hf := by
    refine ⟨fun x hx => ?_, ?_⟩
    · change laplacian ω (fun y => c • f y) x = 0
      rw [laplacian_smul_apply, hf.1 x hx, smul_zero]
    · exact (hf.2.const_mul_left |c|).congr_left fun s => (ballSup_smul c).symm

theorem mem_harmonicGrowth {ω : Config d} {z : Site d} {j : ℕ} {f : Site d → ℝ} :
    f ∈ harmonicGrowth ω z j ↔ (∀ x ∈ infiniteCluster ω, laplacian ω f x = 0) ∧
      (fun s => ballSup ω z s f) =O[atTop] fun s => s ^ j :=
  Iff.rfl

/-- Two functions agreeing on the infinite cluster have the same Laplacian there: the open
neighbours of a site of `V` lie in `V`. -/
theorem laplacian_eq_of_eqOn_infiniteCluster {ω : Config d} {f g : Site d → ℝ}
    (hfg : ∀ x ∈ infiniteCluster ω, f x = g x) {x : Site d} (hx : x ∈ infiniteCluster ω) :
    laplacian ω f x = laplacian ω g x :=
  laplacian_congr (hfg x hx) fun _ hy => hfg _ (mem_infiniteCluster_of_openAdj hx hy)

/-- Two functions agreeing on the infinite cluster have the same suprema `N_s`. -/
theorem ballSup_eq_of_eqOn_infiniteCluster {ω : Config d} {z : Site d} {s : ℝ}
    {f g : Site d → ℝ} (hfg : ∀ x ∈ infiniteCluster ω, f x = g x) :
    ballSup ω z s f = ballSup ω z s g :=
  ballSup_congr fun x hx => hfg x (mem_clusterBall.1 hx).1

/-- `A (r / s)^{j + 1 - 1/16} (c s^j) = A c r^{j + 1 - 1/16} s^{-15/16}`. -/
private lemma mul_div_rpow_mul_pow {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (j : ℕ) (A c : ℝ) :
    A * (r / s) ^ ((j : ℝ) + 1 - 1 / 16) * (c * s ^ j) =
      A * c * r ^ ((j : ℝ) + 1 - 1 / 16) * s ^ (-(15 / 16 : ℝ)) := by
  have h₁ : s ^ j = s ^ ((j : ℝ) + 1 - 1 / 16) * s ^ (-(15 / 16 : ℝ)) := by
    rw [← Real.rpow_add hs, ← Real.rpow_natCast]
    congr 1
    ring
  have h₂ : 0 < s ^ ((j : ℝ) + 1 - 1 / 16) := Real.rpow_pos_of_pos hs _
  rw [Real.div_rpow hr.le hs.le, h₁, div_eq_mul_inv]
  calc A * (r ^ ((j : ℝ) + 1 - 1 / 16) * (s ^ ((j : ℝ) + 1 - 1 / 16))⁻¹) *
        (c * (s ^ ((j : ℝ) + 1 - 1 / 16) * s ^ (-(15 / 16 : ℝ))))
      = A * c * r ^ ((j : ℝ) + 1 - 1 / 16) * s ^ (-(15 / 16 : ℝ)) *
          (s ^ ((j : ℝ) + 1 - 1 / 16) * (s ^ ((j : ℝ) + 1 - 1 / 16))⁻¹) := by ring
    _ = A * c * r ^ ((j : ℝ) + 1 - 1 / 16) * s ^ (-(15 / 16 : ℝ)) := by
        rw [mul_inv_cancel₀ h₂.ne', mul_one]

namespace IsLift

variable {ω : Config d} {z : Site d} {T₀ C : ℝ} {j : ℕ}
  {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}

/-- The lifts are harmonic on the infinite cluster. -/
theorem laplacian_liftOf_eq_zero (hL : IsLift ω z T₀ C j L) (P : harmonicPolys d j) {x : Site d}
    (hx : x ∈ infiniteCluster ω) : laplacian ω (liftOf L j P) x = 0 :=
  laplacian_liftOf hL.isHomLift P hx

/-- **Uniqueness of the polynomial.** A lift is determined by its values on `V ∩ B_{T₀}(z)`. -/
theorem eq_of_eqOn (hL : IsLift ω z T₀ C j L) (hT₀ : 0 < T₀) {P Q : harmonicPolys d j}
    (h : ∀ x ∈ clusterBall ω z T₀, liftOf L j P x = liftOf L j Q x) : P = Q := by
  have h₁ : ballSup ω z T₀ (liftOf L j (P - Q)) = 0 := by
    rw [map_sub, ← ballSup_zero (ω := ω) (z := z) (s := T₀)]
    exact ballSup_congr fun x hx => by rw [Pi.sub_apply, h x hx, sub_self, Pi.zero_apply]
  have h₂ := hL.sum_pow_mul_polyNorm_le T₀ le_rfl (P - Q)
  rw [h₁] at h₂
  exact sub_eq_zero.1 (eq_zero_of_sum_pow_mul_polyNorm_le hT₀ _ h₂)

/-- The lifts belong to `A_j`. -/
theorem liftOf_mem_harmonicGrowth (hL : IsLift ω z T₀ C j L) (hT₀ : 0 < T₀)
    (P : harmonicPolys d j) : liftOf L j P ∈ harmonicGrowth ω z j := by
  refine ⟨fun x hx => hL.laplacian_liftOf_eq_zero P hx, ?_⟩
  refine IsBigO.of_bound (C * ballSup ω z T₀ (liftOf L j P) / T₀ ^ j) ?_
  filter_upwards [eventually_ge_atTop T₀] with s hs
  have hs0 : 0 < s := hT₀.trans_le hs
  rw [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg (pow_nonneg hs0.le j)]
  refine (hL.ballSup_le_mul_ballSup T₀ s le_rfl hs P).trans (le_of_eq ?_)
  rw [div_pow]
  ring

/-- On each ball `V ∩ B_r(z)`, `r ≥ T₀`, a function of `A_j` agrees with a lift. -/
private theorem exists_eqOn_clusterBall (hL : IsLift ω z T₀ C j L) (hT₀ : 0 < T₀)
    {f : Site d → ℝ} (hf : f ∈ harmonicGrowth ω z j) {r : ℝ} (hr : T₀ ≤ r) :
    ∃ P : harmonicPolys d j, ∀ x ∈ clusterBall ω z r, f x = liftOf L j P x := by
  obtain ⟨c, hc⟩ := hf.2.bound
  have hr0 : 0 < r := hT₀.trans_le hr
  -- restriction to the ball, a map into a finite-dimensional normed space
  set ρ : (Site d → ℝ) →ₗ[ℝ] (clusterBall ω z r → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
    with hρdef
  set U : Submodule ℝ (clusterBall ω z r → ℝ) := LinearMap.range (ρ ∘ₗ liftOf L j) with hUdef
  have hU : IsClosed (U : Set (clusterBall ω z r → ℝ)) := U.closed_of_finiteDimensional
  have hρ : ∀ g, ‖ρ g‖ ≤ ballSup ω z r g := fun g =>
    (pi_norm_le_iff_of_nonneg ballSup_nonneg).2 fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le_ballSup x.2
  have hmem : ρ f ∈ closure (U : Set (clusterBall ω z r → ℝ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set κ : ℝ := (j : ℝ) + 1 - 1 / 16 with hκ
    have hlim : Tendsto (fun s : ℝ => C * c * r ^ κ * s ^ (-(15 / 16 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15 / 16)).const_mul (C * c * r ^ κ)
    obtain ⟨s, hs₁, hs₂, hs₃⟩ :=
      (((tendsto_order.1 hlim).2 ε hε).and (hc.and (eventually_ge_atTop r))).exists
    have hs0 : 0 < s := hr0.trans_le hs₃
    rw [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg (pow_nonneg hs0.le j)] at hs₂
    obtain ⟨P, hP₁, -⟩ := hL.exists_ballSup_sub_le s (hr.trans hs₃) f
      fun x hx => hf.1 x (mem_clusterBall.1 hx).1
    refine ⟨ρ (liftOf L j P), ⟨P, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have h₀ : 0 ≤ C * (r / s) ^ κ :=
      mul_nonneg hL.nonneg (Real.rpow_nonneg (div_nonneg hr0.le hs0.le) κ)
    calc ‖ρ (f - liftOf L j P)‖ ≤ ballSup ω z r (f - liftOf L j P) := hρ _
      _ ≤ C * (r / s) ^ κ * ballSup ω z s f := hP₁ r hr hs₃
      _ ≤ C * (r / s) ^ κ * (c * s ^ j) := mul_le_mul_of_nonneg_left hs₂ h₀
      _ = C * c * r ^ κ * s ^ (-(15 / 16 : ℝ)) := mul_div_rpow_mul_pow hr0 hs0 j C c
      _ < ε := hs₁
  rw [hU.closure_eq] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, fun x hx => (congrFun hP ⟨x, hx⟩).symm⟩

/-- **(a), the functions of `A_j` are lifts.** A function harmonic on the infinite cluster with
`N_s(f) = O(s^j)` agrees on `V` with the lift of a harmonic polynomial of degree at most `j`. -/
theorem exists_eq_liftOf (hL : IsLift ω z T₀ C j L) (hT₀ : 0 < T₀) {f : Site d → ℝ}
    (hf : f ∈ harmonicGrowth ω z j) :
    ∃ P : harmonicPolys d j, ∀ x ∈ infiniteCluster ω, f x = liftOf L j P x := by
  obtain ⟨P, hP⟩ := hL.exists_eqOn_clusterBall hT₀ hf le_rfl
  refine ⟨P, fun x hx => ?_⟩
  set r : ℝ := max T₀ (dist (toEuclidean x) (toEuclidean z) + 1) with hr
  obtain ⟨Q, hQ⟩ := hL.exists_eqOn_clusterBall (r := r) hT₀ hf (le_max_left _ _)
  have hxr : x ∈ clusterBall ω z r :=
    mem_clusterBall.2 ⟨hx, by linarith [le_max_right T₀ (dist (toEuclidean x) (toEuclidean z) + 1)]⟩
  have hQP : Q = P := hL.eq_of_eqOn hT₀ fun y hy => by
    rw [← hQ y (clusterBall_mono z (le_max_left _ _) hy), hP y hy]
  rw [hQ x hxr, hQP]

/-- **(a), `A_j` is the space of lifts.** A function belongs to `A_j` if and only if it agrees on
the infinite cluster with the lift of a harmonic polynomial of degree at most `j`. -/
theorem mem_harmonicGrowth_iff (hL : IsLift ω z T₀ C j L) (hT₀ : 0 < T₀) {f : Site d → ℝ} :
    f ∈ harmonicGrowth ω z j ↔
      ∃ P : harmonicPolys d j, ∀ x ∈ infiniteCluster ω, f x = liftOf L j P x := by
  refine ⟨hL.exists_eq_liftOf hT₀, ?_⟩
  rintro ⟨P, hP⟩
  have hPm := hL.liftOf_mem_harmonicGrowth hT₀ P
  refine ⟨fun x hx => (laplacian_eq_of_eqOn_infiniteCluster hP hx).trans (hPm.1 x hx), ?_⟩
  exact hPm.2.congr_left fun s => (ballSup_eq_of_eqOn_infiniteCluster hP).symm

/-- **(b), Liouville.** A function harmonic on the infinite cluster with `N_s(f) = o(s)` is
constant on the infinite cluster. -/
theorem exists_eq_const (hL : IsLift ω z T₀ C 1 L) (hT₀ : 0 < T₀) {f : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, laplacian ω f x = 0)
    (hfo : (fun s => ballSup ω z s f) =o[atTop] fun s => s) :
    ∃ c : ℝ, ∀ x ∈ infiniteCluster ω, f x = c := by
  have hf' : f ∈ harmonicGrowth ω z 1 := ⟨hf, by simpa only [pow_one] using hfo.isBigO⟩
  obtain ⟨P, hP⟩ := hL.exists_eq_liftOf hT₀ hf'
  have hC : 0 ≤ C := hL.nonneg
  -- the linear part of `P` vanishes
  have h₁ : polyNorm (homComponent 1 (P : Space d → ℝ)) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (polyNorm_nonneg _)
    rw [zero_add]
    have hC1 : 0 < C + 1 := by linarith
    have hε' : 0 < ε / (C + 1) := div_pos hε hC1
    obtain ⟨t, ht₁, ht₂, ht₃⟩ :=
      ((isLittleO_iff.1 hfo hε').and ((eventually_ge_atTop T₀).and (eventually_gt_atTop 0))).exists
    rw [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg ht₃.le] at ht₁
    have h₂ := hL.sum_pow_mul_polyNorm_le t ht₂ P
    rw [ballSup_eq_of_eqOn_infiniteCluster (g := f) fun x hx => (hP x hx).symm] at h₂
    have h₃ : t ^ 1 * polyNorm (homComponent 1 (P : Space d → ℝ)) ≤
        ∑ k ∈ Finset.range (1 + 1), t ^ k * polyNorm (homComponent k (P : Space d → ℝ)) :=
      Finset.single_le_sum (f := fun k => t ^ k * polyNorm (homComponent k (P : Space d → ℝ)))
        (fun k _ => mul_nonneg (pow_nonneg ht₃.le k) (polyNorm_nonneg _))
        (Finset.mem_range.2 (by norm_num))
    have h₄ : t * polyNorm (homComponent 1 (P : Space d → ℝ)) ≤ t * (C * (ε / (C + 1))) := by
      rw [pow_one] at h₃
      calc t * polyNorm (homComponent 1 (P : Space d → ℝ)) ≤ C * ballSup ω z t f := h₃.trans h₂
        _ ≤ C * (ε / (C + 1) * t) := mul_le_mul_of_nonneg_left ht₁ hC
        _ = t * (C * (ε / (C + 1))) := by ring
    have h₅ : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hC1]
      linarith
    exact (le_of_mul_le_mul_left h₄ ht₃).trans h₅
  have h₂ : homComponentLinearMap d 1 1 P = 0 :=
    Subtype.ext (eq_zero_of_polyNorm_eq_zero
      (homComponent_mem_homHarmonicPolys (P.2.1 0 (Set.mem_univ 0)) 1) h₁)
  refine ⟨homComponent 0 (P : Space d → ℝ) 0, fun x hx => ?_⟩
  rw [hP x hx, liftOf_apply, Finset.sum_range_succ, Finset.sum_range_one, h₂, map_zero,
    Pi.zero_apply, add_zero, hL.zero_eq]
  rfl

end IsLift

/-- **Liouville theorem on the infinite cluster.** At a center `z` all of whose scales `s ≥ T₀` are
good, a function harmonic on the infinite cluster with `N_s(f) = o(s)` is constant there. -/
theorem exists_eq_const_of_isLittleO {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {z : Site d} {T₀ : ℝ} (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) {f : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, laplacian ω f x = 0)
    (hfo : (fun s => ballSup ω z s f) =o[atTop] fun s => s) :
    ∃ c : ℝ, ∀ x ∈ infiniteCluster ω, f x = c := by
  obtain ⟨C, T₁, -, hT₁, hC⟩ := exists_isLift hd ha hθ C₀ Cg 1
  obtain ⟨L, hL⟩ := hC ω g T hg hG z (max T₀ T₁) (le_max_right _ _)
    fun s hs => hgood s ((le_max_left _ _).trans hs)
  exact hL.exists_eq_const (by linarith [le_max_right T₀ T₁]) hf hfo

end SandpileBall
