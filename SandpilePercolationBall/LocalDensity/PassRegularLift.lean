import SandpilePercolationBall.LocalDensity.StationaryThresholdLocal
import SandpilePercolationBall.LocalDensity.LocalExtension
import SandpilePercolationBall.Lifts.Differences
import SandpilePercolationBall.Sandpile.HarmonicMeasure

/-!
# Lifts at a regular center and the local extensions of the coordinates

Fix a center `x` of the infinite cluster `V` all of whose scales `s ≥ T₀` are good, with `T₀`
beyond a deterministic threshold. Then:

* *Lifts.* There are lifts of the harmonic polynomials of degree at most one, and of the
  homogeneous harmonic polynomials of degree two, with a common constant `C`
  (`exists_isLift_one_two`); the constant of a lift may always be enlarged (`IsLift.mono`).
* *Linear growth.* Every coordinate lift `Φ` (at any center) satisfies
  `|Φ(y) - Φ(x) - (y - x)| ≤ |y - x| / 4 + K T₀` for `y ∈ V` (`exists_norm_lift_sub_le`): with
  `Φ₀` the coordinate lift built from the lifts at `x`, the increments of `Φ` are those of `Φ₀`,
  and `|Φ₀(w) - (w - x)| ≤ d C r^{7/8}` on `V ∩ B_r(x)`; at the radius `r = s + 2`,
  `s = T₀ + R + |y - x|`, this is at most `s / 4` once `R` is large.
* *Drops across a bond.* Let `n ≥ 4 T₀`, let every site of `V ∩ Q_{n/4}(x)` be joined to `x`
  inside `Q_n(x)`, and let `H` be the local extension of the coordinate `X_l` from outside the
  component `D` of `x` in `Q_n(x)`. For the bond `e = (x, i)` with `x + eᵢ ∈ V`,
  `|(Φ x - Φ (x + eᵢ))_l - D_e H| ≤ K T₀ n^{-1/8}`
  (`exists_abs_liftDrop_sub_bondDiff_localExtension_le`). Indeed `Φ = Φ₀ + c` on `V`, and
  `u = Φ_l - H - c'`, with `c' = c_l - x_l`, equals `(Φ₀ - (· - x))_l` off `D`. The exit set of
  `D` lies in `V ∩ Q_{n+1}(x) ⊆ V ∩ B_r(x)`, `r = (2 √d + 1) n`, so `|u| ≤ d C r^{7/8}` there;
  `u` is harmonic on `D`, so the comparison principle gives the same bound on `D`. The ball
  `V ∩ B_{n/4}(x)` lies in `D`, and `(dif)` at the scale `n / 4` bounds the increment of `u`
  across `e` by `K₁ (4 T₀ / n) d C r^{7/8} ≤ K T₀ n^{-1/8}`.

## Main results

* `IsLift.mono`, `exists_isLift_one_two`.
* `exists_norm_lift_sub_le`.
* `exists_abs_liftDrop_sub_bondDiff_localExtension_le`.
-/

namespace SandpileBall

variable {d : ℕ}

/-- The two endpoints of a bond are at Euclidean distance at most one. -/
private theorem dist_toEuclidean_add_unitVec_le_one (x : Site d) (i : Fin d) :
    dist (toEuclidean (x + unitVec i)) (toEuclidean x) ≤ 1 := by
  have h : toEuclidean (unitVec i) = EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [toEuclidean_apply, unitVec, PiLp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [dist_eq_norm, toEuclidean_add, add_sub_cancel_left, h]
  simp

/-- Enlarging the constant of a lift. -/
theorem IsLift.mono {ω : Config d} {z : Site d} {T₀ C C' : ℝ} {j : ℕ}
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω z T₀ C j L)
    (hT₀ : 0 < T₀) (hC : C ≤ C') : IsLift ω z T₀ C' j L where
  nonneg := hL.nonneg.trans hC
  zero_eq := hL.zero_eq
  isHomLift k hk := (hL.isHomLift k hk).mono hC le_rfl
  sum_pow_mul_polyNorm_le t ht P :=
    (hL.sum_pow_mul_polyNorm_le t ht P).trans (mul_le_mul_of_nonneg_right hC ballSup_nonneg)
  ballSup_le_mul_ballSup t r ht htr P := by
    have h₁ : 0 ≤ (r / t) ^ j := pow_nonneg (div_nonneg (by linarith) (by linarith)) j
    exact (hL.ballSup_le_mul_ballSup t r ht htr P).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC h₁) ballSup_nonneg)
  exists_ballSup_sub_le s hs h hh := by
    obtain ⟨P, hP₁, hP₂⟩ := hL.exists_ballSup_sub_le s hs h hh
    refine ⟨P, fun r hr hrs => (hP₁ r hr hrs).trans ?_,
      hP₂.trans (mul_le_mul_of_nonneg_right hC ballSup_nonneg)⟩
    have h₁ : 0 ≤ (r / s) ^ ((j : ℝ) + 1 - 1 / 16) :=
      Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC h₁) ballSup_nonneg

/-- **Lifts of degrees one and two.** There are `C ≥ 0` and `T₁ ≥ 2`, depending only on `d`,
`a`, `θ`, `C₀` and `Cg`, such that at a center all of whose scales `s ≥ T₀ ≥ T₁` are good there
are lifts of the harmonic polynomials of degree at most one and lifts of the homogeneous harmonic
polynomials of degree two, both with constant `C` beyond `T₀`. -/
theorem exists_isLift_one_two {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      (∃ L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ), IsLift ω x T₀ C 1 L) ∧
        ∃ L₂ : homHarmonicPolys d 2 →ₗ[ℝ] (Site d → ℝ), IsHomLift ω x T₀ C (1 / 8) 2 L₂ := by
  obtain ⟨C₁, T₁, hC₁, -, hL₁⟩ := exists_isLift hd ha hθ C₀ Cg 1
  obtain ⟨C₂, T₂, -, -, hL₂⟩ := exists_isLift hd ha hθ C₀ Cg 2
  refine ⟨max C₁ C₂, max (max T₁ T₂) 2, le_max_of_le_left hC₁, le_max_right _ _, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood
  have hT₀₁ : T₁ ≤ T₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hT₀)
  have hT₀₂ : T₂ ≤ T₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hT₀)
  have hT₀2 : (2 : ℝ) ≤ T₀ := (le_max_right _ _).trans hT₀
  obtain ⟨L, hL⟩ := hL₁ ω g T hg hG x T₀ hT₀₁ hgood
  obtain ⟨L', hL'⟩ := hL₂ ω g T hg hG x T₀ hT₀₂ hgood
  exact ⟨⟨L, hL.mono (by linarith) (le_max_left _ _)⟩,
    L' 2, (hL'.isHomLift 2 le_rfl).mono (le_max_right _ _) le_rfl⟩

/-- **Coordinate lifts grow linearly.** There are `K ≥ 0` and `T₁ ≥ 2`, depending only on `d`,
`a`, `θ`, `C₀` and `Cg`, with the following property. Let `x` be a site of the infinite cluster
all of whose scales `s ≥ T₀ ≥ T₁` are good. Then every coordinate lift `Φ` satisfies
`|Φ(y) - Φ(x) - (y - x)| ≤ |y - x| / 4 + K T₀` for every site `y` of the infinite cluster. -/
theorem exists_norm_lift_sub_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ K T₁ : ℝ, 0 ≤ K ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ (z' : Site d) (Φ : Site d → Space d),
      IsCoordinateLift ω z' Φ → ∀ y ∈ infiniteCluster ω,
        ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤
          1 / 4 * ‖toEuclidean y - toEuclidean x‖ + K * T₀ := by
  obtain ⟨C, T₁, hC, hT₁, hLex⟩ := exists_isLift_one hd ha hθ C₀ Cg
  set R : ℝ := (9 * (2 * d * C) / (1 / 4)) ^ (8 : ℕ) with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨(1 + R) / 4, T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hx z' Φ hΦ y hy
  obtain ⟨L, hL⟩ := hLex ω g T hg hG x T₀ hT₀ hgood
  have hT₀1 : 1 ≤ T₀ := by linarith
  have hT₀0 : 0 < T₀ := by linarith
  set ρ : ℝ := ‖toEuclidean y - toEuclidean x‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  set s : ℝ := T₀ + R + ρ with hs
  have hs1 : 1 ≤ s := by linarith
  have hr : T₀ ≤ s + 2 := by linarith
  have hyr : y ∈ clusterBall ω x (s + 2) :=
    mem_clusterBall.2 ⟨hy, by rw [dist_eq_norm]; linarith⟩
  have hxr : x ∈ clusterBall ω x (s + 2) := mem_clusterBall.2 ⟨hx, by rw [dist_self]; linarith⟩
  have h₁ := hL.norm_coordinateLift_sub_le hr hyr
  have h₂ := hL.norm_coordinateLift_sub_le hr hxr
  rw [sub_self, sub_zero] at h₂
  have h₃ := mul_rpow_add_two_le (A := 2 * d * C) (q := 7 / 8) (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 4) hs1 (by norm_num) (by norm_num) (by linarith)
  rw [show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one] at h₃
  rw [hL.sub_eq_of_isCoordinateLift hT₀0 hΦ.of_center hy hx]
  set Φ₀ := coordinateLift (L 1)
  have h₄ : Φ₀ y - Φ₀ x - (toEuclidean y - toEuclidean x) =
      (Φ₀ y - (toEuclidean y - toEuclidean x)) - Φ₀ x := by abel
  have h₅ : R ≤ R * T₀ := le_mul_of_one_le_right hR0 hT₀1
  rw [h₄]
  calc ‖(Φ₀ y - (toEuclidean y - toEuclidean x)) - Φ₀ x‖
      ≤ ‖Φ₀ y - (toEuclidean y - toEuclidean x)‖ + ‖Φ₀ x‖ := norm_sub_le _ _
    _ ≤ d * C * (s + 2) ^ (7 / 8 : ℝ) + d * C * (s + 2) ^ (7 / 8 : ℝ) := add_le_add h₁ h₂
    _ ≤ 1 / 4 * s := by linarith
    _ ≤ 1 / 4 * ρ + (1 + R) / 4 * T₀ := by rw [hs]; linarith

/-- **The drop of a coordinate lift across a bond and the local extension.** There are `K ≥ 0`
and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let
`x` be a site of the infinite cluster all of whose scales `s ≥ T₀ ≥ T₁` are good, let `n ≥ 4 T₀`
be such that every site of the infinite cluster in `Q_{n/4}(x)` is joined to `x` inside
`Q_n(x)`, and let `Φ` be a coordinate lift. For every bond `e = (x, i)` with `x + eᵢ` in the
infinite cluster and every coordinate `l`, the drop of `Φ_l` across `e` differs from the drop
`D_e H` of the local extension `H` of the coordinate `X_l` by at most `K T₀ n^{-1/8}`. -/
theorem exists_abs_liftDrop_sub_bondDiff_localExtension_le {a θ : ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ K T₁ : ℝ, 0 ≤ K ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ n : ℕ, 4 * T₀ ≤ n →
      (∀ y ∈ infiniteCluster ω, y ∈ latticeCube x (n / 4) → y ∈ reachSites ω x n {x}) →
      ∀ (z' : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z' Φ →
      ∀ i : Fin d, x + unitVec i ∈ infiniteCluster ω → ∀ l : Fin d,
        |(Φ x - Φ (x + unitVec i)) l - bondDiff (localExtension ω x n l) (x, i)| ≤
          K * T₀ * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨C, T₁, hC, hT₁, hLex⟩ := exists_isLift_one hd ha hθ C₀ Cg
  have hB1 : (1 : ℝ) ≤ 2 * √(d : ℝ) + 1 := by linarith [Real.sqrt_nonneg (d : ℝ)]
  refine ⟨4 * (C ^ 2 * (1 + 2 * C) + 2 * C) * (d * C) * (2 * √(d : ℝ) + 1), T₁,
    by positivity, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hx n hn hcube z' Φ hΦ i hxi l
  obtain ⟨L, hL⟩ := hLex ω g T hg hG x T₀ hT₀ hgood
  have hT₀1 : 1 < T₀ := by linarith
  have hT₀0 : 0 < T₀ := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hr0 : 0 < (2 * √(d : ℝ) + 1) * n := by positivity
  have hrT₀ : T₀ ≤ (2 * √(d : ℝ) + 1) * n := by
    linarith [le_mul_of_one_le_left hn0.le hB1]
  set D := reachSites ω x n {x} with hDdef
  set H := localExtension ω x n l with hH
  set Φ₀ := coordinateLift (L 1) with hΦ₀
  obtain ⟨c, hc⟩ := hL.exists_eq_add hT₀0 (hL.isCoordinateLift hT₀0) hΦ.of_center
  set u : Site d → ℝ := fun y => Φ y l - H y - (c l - (x l : ℝ)) with hu
  set M : ℝ := d * C * ((2 * √(d : ℝ) + 1) * n) ^ (7 / 8 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_reachSites_singleton_subset hx
  -- `u` is harmonic on `D`.
  have hlap : ∀ z ∈ D, laplacian ω u z = 0 := by
    intro z hz
    have h₁ : laplacian ω (fun y => Φ y l) z = 0 := by
      rw [← laplacian_apply_coord, hΦ.laplacian_eq_zero z (hDV hz), PiLp.zero_apply]
    have h₂ : laplacian ω H z = 0 := laplacian_localExtension hx hz
    have h₃ := laplacian_sub_apply ω (fun y => Φ y l - H y) (fun _ => c l - (x l : ℝ)) z
    rw [laplacian_const, sub_zero, laplacian_sub_apply ω (fun y => Φ y l) H z, h₁, h₂,
      sub_zero] at h₃
    exact h₃
  -- `u` is small on the exit set of `D`.
  have hexit : ∀ z ∈ exitSet ω D, |u z| ≤ M := by
    intro z hz
    obtain ⟨hzD, w, hwD, hwz⟩ := mem_exitSet.1 hz
    have hzV : z ∈ infiniteCluster ω := coe_exitSet_subset_infiniteCluster hDV hz
    have hwQ : w ∈ latticeCube x n := reachSites_subset_latticeCube hwD
    have hzQ : z ∈ latticeCube x (n + 1) := fun k => by
      have h₁ := hwQ k
      have h₂ := hwz.abs_sub_apply_le k
      rw [abs_le] at h₁ h₂ ⊢
      push_cast
      constructor <;> linarith
    have hzr : z ∈ clusterBall ω x ((2 * √(d : ℝ) + 1) * n) := by
      refine mem_clusterBall.2 ⟨hzV, (dist_toEuclidean_le_of_mem_latticeCube hzQ).trans_lt ?_⟩
      have h₁ : √(d : ℝ) ≤ √(d : ℝ) * n := le_mul_of_one_le_right (Real.sqrt_nonneg _) hn1
      push_cast
      linarith
    have h₁ := hL.norm_coordinateLift_sub_le hrT₀ hzr
    have h₂ : u z = (Φ₀ z - (toEuclidean z - toEuclidean x)) l := by
      simp only [hu, hH, localExtension_eq_of_notMem hzD, hc z hzV, PiLp.add_apply,
        PiLp.sub_apply, toEuclidean_apply, hΦ₀]
      ring
    rw [h₂, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ l).trans h₁
  -- Comparison principle on `D`.
  have hDbound : ∀ z ∈ D, |u z| ≤ M := by
    intro z hz
    rw [abs_le]
    constructor
    · exact le_of_laplacian_le_of_le_on_exitSet hDV (u := fun _ => -M) (v := u)
        (fun w hw => by rw [laplacian_const, hlap w hw])
        (fun w hw => (abs_le.1 (hexit w hw)).1) hz
    · exact le_of_laplacian_le_of_le_on_exitSet hDV (u := u) (v := fun _ => M)
        (fun w hw => by rw [laplacian_const, hlap w hw])
        (fun w hw => (abs_le.1 (hexit w hw)).2) hz
  -- The ball of radius `n / 4` lies in `D`.
  have hsub : ∀ y ∈ clusterBall ω x ((n : ℝ) / 4), y ∈ D := by
    intro y hy
    obtain ⟨hyV, hyx⟩ := mem_clusterBall.1 hy
    refine hcube y hyV fun k => ?_
    have h₁ := (abs_sub_apply_le_dist y x k).trans_lt hyx
    rw [abs_lt] at h₁
    have h₂ : 4 * (y k - x k) < (n : ℤ) := by
      have h₃ : (4 : ℝ) * ((y k : ℝ) - x k) < n := by linarith
      exact_mod_cast h₃
    have h₃ : -(n : ℤ) < 4 * (y k - x k) := by
      have h₄ : -(n : ℝ) < 4 * ((y k : ℝ) - x k) := by linarith
      exact_mod_cast h₄
    rw [abs_le]
    constructor <;> omega
  have hball : ballSup ω x ((n : ℝ) / 4) u ≤ M :=
    ballSup_le hM0 fun y hy => hDbound y (hsub y hy)
  have hs : T₀ ≤ (n : ℝ) / 4 := by linarith
  have hdif := hL.abs_sub_le_mul_ballSup hT₀1 hx hs (fun y hy => hlap y (hsub y hy)) hxi
    (dist_toEuclidean_add_unitVec_le_one x i)
  have heq : (Φ x - Φ (x + unitVec i)) l - bondDiff H (x, i) = u x - u (x + unitVec i) := by
    simp only [hu, bondDiff, PiLp.sub_apply]
    ring
  -- Numerics.
  have hrpow : ((2 * √(d : ℝ) + 1) * n) ^ (7 / 8 : ℝ) ≤
      (2 * √(d : ℝ) + 1) * n * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.mul_rpow (by linarith) hn0.le]
    have h₁ : (2 * √(d : ℝ) + 1) ^ (7 / 8 : ℝ) ≤ 2 * √(d : ℝ) + 1 := by
      calc (2 * √(d : ℝ) + 1) ^ (7 / 8 : ℝ) ≤ (2 * √(d : ℝ) + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        _ = 2 * √(d : ℝ) + 1 := Real.rpow_one _
    have h₂ : (n : ℝ) ^ (7 / 8 : ℝ) = n * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [show (7 / 8 : ℝ) = 1 + -(1 / 8) by norm_num, Real.rpow_add hn0, Real.rpow_one]
    rw [h₂, mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hq : 0 ≤ (C ^ 2 * (1 + 2 * C) + 2 * C) * (T₀ / ((n : ℝ) / 4)) := by positivity
  have hdC : 0 ≤ (d : ℝ) * C := by positivity
  rw [heq]
  calc |u x - u (x + unitVec i)|
      ≤ (C ^ 2 * (1 + 2 * C) + 2 * C) * (T₀ / ((n : ℝ) / 4)) * ballSup ω x ((n : ℝ) / 4) u :=
        hdif
    _ ≤ (C ^ 2 * (1 + 2 * C) + 2 * C) * (T₀ / ((n : ℝ) / 4)) *
        ((d * C) * ((2 * √(d : ℝ) + 1) * n * (n : ℝ) ^ (-(1 / 8 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hball.trans (mul_le_mul_of_nonneg_left hrpow hdC)) hq
    _ = 4 * (C ^ 2 * (1 + 2 * C) + 2 * C) * (d * C) * (2 * √(d : ℝ) + 1) * T₀ *
        (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
        field_simp

end SandpileBall
