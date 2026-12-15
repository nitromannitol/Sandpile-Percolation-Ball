import SandpilePercolationBall.LocalDensity.StationaryThresholdProps
import SandpilePercolationBall.LocalDensity.StationaryThresholdQuadratic
import SandpilePercolationBall.Lifts.LiftExistence
import SandpilePercolationBall.Green.TorsionUpper

/-!
# The local properties beyond the good scales

Let `g` be the Green function of the infinite cluster `V` normalized at infinity, with the
estimate (2.4) beyond minimal scales `T ≥ 1`, and let `z ∈ V` be a center such that, at every
scale `s ≥ S`, the density estimate of Lemma 2.1(c) holds at `z` and scale `s` for tests supported
in the scaled ball of radius `10`, and the minimal scales are at most `s^μ`, `μ = 1 / (4 d)`, at
the sites of `V` within distance `10 (s + 1)` of `z`.

Then `LocalLiftProps ω z s ε C` holds at every radius `s ≥ max S S₁` (`exists_localLiftProps`),
where `C` only depends on `d`, the conductivity `a` and the constant of (2.4), and `S₁` only
depends on these, on the density `θ` and the constant `C₀` of Lemma 2.1(c), and on `ε`. This
gives the three properties below.

* Torsion: `exists_torsion_clusterBall_le_mul_sq`.
* For `s ≥ 100` the bound `s^μ ≤ s / 10` makes every scale beyond `T₀ = max S S₁` good in the
  sense of `IsGoodScale`, so lifts of the harmonic polynomials of degree one and two exist
  beyond `T₀` (`exists_isLift`), with errors `C₁ ‖P‖ r^{k - 1/8}` on `V ∩ B_r(z)`.
* Linear: every harmonic coordinate differs from the lift of the coordinates by a constant
  (`IsLift.exists_eq_add`), so `|Φ(y) - Φ(z) - (y - z)| ≤ 2 d C₁ (s + 2)^{7/8} ≤ ε s` at the
  sites of `V ∩ B_{s+2}(z)`.
* Quadratic: the lift `Q` of `X ↦ ⟪v, X⟫² - ‖X‖² / d` has
  `|Q(y) - (⟪v, y - z⟫² - |y - z|² / d)| ≤ 2 C₂ (s + 2)^{15/8} ≤ ε s²` on `V ∩ B_{s+2}(z)`.
-/

open scoped InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Scalar inequalities -/

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
lemma norm_le_sum_abs (w : Space d) : ‖w‖ ≤ ∑ i, |w i| := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖w i‖ ^ 2) ≤ √((∑ i, ‖w i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, ‖w i‖ := Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, |w i| := by simp only [Real.norm_eq_abs]

/-- For `s ≥ 100` and `d ≥ 1`, `s^{1/(4d)} ≤ s / 10`. -/
lemma rpow_one_div_four_mul_le_div_ten (hd : 1 ≤ d) {s : ℝ} (hs : 100 ≤ s) :
    s ^ (1 / (4 * (d : ℝ))) ≤ s / 10 := by
  have hs₁ : 1 ≤ s := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ : 1 / (4 * (d : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h₁ : s ^ (1 / (4 * (d : ℝ))) ≤ s ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs₁ hμ
  rw [← Real.sqrt_eq_rpow] at h₁
  have h₂ : 10 ≤ √s := by
    have h₅ : √100 = (10 : ℝ) := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h₅]
    exact Real.sqrt_le_sqrt hs
  have h₃ : √s * √s = s := Real.mul_self_sqrt (by linarith)
  have h₄ : √s * 10 ≤ √s * √s := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg s)
  linarith

/-- If `s ≥ 1`, `0 ≤ q ≤ 2` and `s ≥ (9 A / ε)^8`, then `A (s + 2)^q ≤ ε s^{q + 1/8}`. -/
lemma mul_rpow_add_two_le {A ε s q : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hs : 1 ≤ s) (hq₀ : 0 ≤ q)
    (hq : q ≤ 2) (hsA : (9 * A / ε) ^ (8 : ℕ) ≤ s) : A * (s + 2) ^ q ≤ ε * s ^ (q + 1 / 8) := by
  have hs₀ : 0 < s := by linarith
  have h₁ : (s + 2) ^ q ≤ 9 * s ^ q := by
    calc (s + 2) ^ q ≤ (3 * s) ^ q := Real.rpow_le_rpow (by linarith) (by linarith) hq₀
      _ = 3 ^ q * s ^ q := Real.mul_rpow (by norm_num) hs₀.le
      _ ≤ 3 ^ (2 : ℝ) * s ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs₀.le _)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
      _ = 9 * s ^ q := by norm_num
  have h₂ : 9 * A / ε ≤ s ^ (1 / 8 : ℝ) := by
    have h₃ : ((9 * A / ε) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤ s ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hsA (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h₃
  have h₄ : 9 * A ≤ ε * s ^ (1 / 8 : ℝ) := by
    rw [div_le_iff₀ hε] at h₂
    linarith
  rw [Real.rpow_add hs₀]
  calc A * (s + 2) ^ q ≤ A * (9 * s ^ q) := mul_le_mul_of_nonneg_left h₁ hA
    _ = 9 * A * s ^ q := by ring
    _ ≤ ε * s ^ (1 / 8 : ℝ) * s ^ q := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = ε * (s ^ q * s ^ (1 / 8 : ℝ)) := by ring

/-! ### The local lift properties -/

/-- The harmonic coordinates built from lifts of degree one are close to the identity:
`|Φ(w) - (w - z)| ≤ d C r^{7/8}` on `V ∩ B_r(z)` for `r ≥ T₀`. -/
lemma IsLift.norm_coordinateLift_sub_le {ω : Config d} {z : Site d} {T₀ C : ℝ}
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω z T₀ C 1 L) {r : ℝ}
    (hr : T₀ ≤ r) {w : Site d} (hw : w ∈ clusterBall ω z r) :
    ‖coordinateLift (L 1) w - (toEuclidean w - toEuclidean z)‖ ≤ d * C * r ^ (7 / 8 : ℝ) := by
  have hr₀ : 0 ≤ r := dist_nonneg.trans (mem_clusterBall.1 hw).2.le
  have hL₁ := hL.isHomLift 1 le_rfl
  refine (norm_le_sum_abs _).trans ?_
  have h₁ : ∀ i : Fin d, |(coordinateLift (L 1) w - (toEuclidean w - toEuclidean z)) i| ≤
      C * r ^ (7 / 8 : ℝ) := by
    intro i
    have h₂ := hL₁.abs_sub_le (coordPoly i) r hr w hw
    rw [coordPoly_apply, Nat.cast_one, show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at h₂
    rw [PiLp.sub_apply, coordinateLift_apply]
    refine h₂.trans ?_
    have h₃ := polyNorm_coordPoly_le (d := d) i
    calc C * polyNorm (coordPoly i : Space d → ℝ) * r ^ (7 / 8 : ℝ)
        ≤ C * 1 * r ^ (7 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hL.nonneg)
            (Real.rpow_nonneg hr₀ _)
      _ = C * r ^ (7 / 8 : ℝ) := by rw [mul_one]
  calc ∑ i, |(coordinateLift (L 1) w - (toEuclidean w - toEuclidean z)) i|
      ≤ ∑ _i : Fin d, C * r ^ (7 / 8 : ℝ) := Finset.sum_le_sum fun i _ => h₁ i
    _ = d * C * r ^ (7 / 8 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **The local properties beyond the good scales.** Let `d ≥ 2` and `a, θ > 0`. There is a
constant `C > 0`, depending only on `d`, `a` and `Cg`, such that for every `ε > 0` there is
`S₁ ≥ 1`, depending only on `d`, `a`, `θ`, `C₀`, `Cg` and `ε`, with the following property.
Let `g` be a Green function normalized at infinity satisfying (2.4) with constant `Cg` beyond
minimal scales `T ≥ 1`, and `z` a site of the infinite cluster such that at every scale `s ≥ S`
the density estimate holds at `z` (radius `10`, constant `C₀`) and `T ≤ s^{1/(4d)}` at the sites of
the infinite cluster within distance `10 (s + 1)` of `z`. Then `LocalLiftProps ω z s ε C` holds
for every `s ≥ max S S₁`. -/
theorem exists_localLiftProps (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ S₁ : ℝ, 1 ≤ S₁ ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T → (∀ y, 1 ≤ T y) →
      ∀ z ∈ infiniteCluster ω, ∀ S : ℝ,
      (∀ s ≥ S, HasDensityAt ω θ 10 C₀ z s ∧ ∀ y ∈ infiniteCluster ω,
        dist (toEuclidean y) (toEuclidean z) ≤ 10 * (s + 1) → T y ≤ s ^ (1 / (4 * (d : ℝ)))) →
      ∀ s ≥ max S S₁, LocalLiftProps ω z s ε C := by
  obtain ⟨K, hK, hKτ⟩ := exists_torsion_clusterBall_le_mul_sq hd ha Cg
  obtain ⟨C₁, T₁, hC₁, hT₁, hL₁⟩ := exists_isLift hd ha hθ C₀ Cg 1
  obtain ⟨C₂, T₂, hC₂, hT₂, hL₂⟩ := exists_isLift hd ha hθ C₀ Cg 2
  refine ⟨K, hK, fun ε hε => ?_⟩
  set S₁ : ℝ := max (max T₁ T₂) (max 100 (max ((9 * (2 * d * C₁) / ε) ^ (8 : ℕ))
    ((9 * (2 * C₂) / ε) ^ (8 : ℕ)))) with hS₁
  have hS₁T₁ : T₁ ≤ S₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hS₁T₂ : T₂ ≤ S₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hS₁100 : 100 ≤ S₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hS₁lin : (9 * (2 * d * C₁) / ε) ^ (8 : ℕ) ≤ S₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS₁quad : (9 * (2 * C₂) / ε) ^ (8 : ℕ) ≤ S₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨S₁, hT₁.trans hS₁T₁, fun ω g T hg hG hT1 z hz S hgood s hs => ?_⟩
  set T₀ : ℝ := max S S₁ with hT₀
  have hT₀S₁ : S₁ ≤ T₀ := le_max_right _ _
  have hT₀pos : 0 < T₀ := by linarith
  have hsT₀ : T₀ ≤ s := hs
  have hs₁ : 1 ≤ s := by linarith
  have hs₀ : 0 ≤ s := by linarith
  have hsS : S ≤ s := (le_max_left _ _).trans hs
  -- Every scale beyond `T₀` is good.
  have hgoodScale : ∀ t ≥ T₀, IsGoodScale ω θ C₀ T z t := by
    intro t ht
    have htS : S ≤ t := (le_max_left _ _).trans ht
    refine ⟨(hgood t htS).1, fun y hy hyz => ?_⟩
    exact ((hgood t htS).2 y hy (by linarith)).trans
      (rpow_one_div_four_mul_le_div_ten (by omega) (by linarith))
  obtain ⟨L, hL⟩ := hL₁ ω g T hg hG z T₀ (hS₁T₁.trans hT₀S₁) hgoodScale
  obtain ⟨L', hL'⟩ := hL₂ ω g T hg hG z T₀ (hS₁T₂.trans hT₀S₁) hgoodScale
  have hr : T₀ ≤ s + 2 := by linarith
  have hzr : z ∈ clusterBall ω z (s + 2) :=
    mem_clusterBall.2 ⟨hz, by rw [dist_self]; linarith⟩
  have hyr : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean z) ≤ s + 1 →
      y ∈ clusterBall ω z (s + 2) := fun y hy hyz => mem_clusterBall.2 ⟨hy, by linarith⟩
  refine ⟨?_, ⟨_, hL.isCoordinateLift hT₀pos⟩, ?_, ?_⟩
  · -- The torsion bound.
    exact hKτ ω g T hg hG z hz s hs₁ fun y hy hyz =>
      ⟨zero_le_one.trans (hT1 y), (hgood s hsS).2 y hy (by linarith)⟩
  · -- The linear approximation.
    intro Φ hΦ y hy hyz
    obtain ⟨c, hc⟩ := hL.exists_eq_add hT₀pos (hL.isCoordinateLift hT₀pos) hΦ
    set Φ₀ := coordinateLift (L 1)
    have h₁ := hL.norm_coordinateLift_sub_le hr (hyr y hy hyz)
    have h₂ := hL.norm_coordinateLift_sub_le hr hzr
    rw [sub_self] at h₂
    have h₃ : Φ y - Φ z - (toEuclidean y - toEuclidean z) =
        (Φ₀ y - (toEuclidean y - toEuclidean z)) - (Φ₀ z - 0) := by
      rw [hc y hy, hc z hz]
      abel
    have h₄ := mul_rpow_add_two_le (A := 2 * d * C₁) (q := 7 / 8) (by positivity) hε hs₁
      (by norm_num) (by norm_num) (hS₁lin.trans (hT₀S₁.trans hsT₀))
    rw [show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one] at h₄
    rw [h₃]
    calc ‖(Φ₀ y - (toEuclidean y - toEuclidean z)) - (Φ₀ z - 0)‖
        ≤ ‖Φ₀ y - (toEuclidean y - toEuclidean z)‖ + ‖Φ₀ z - 0‖ := norm_sub_le _ _
      _ ≤ d * C₁ * (s + 2) ^ (7 / 8 : ℝ) + d * C₁ * (s + 2) ^ (7 / 8 : ℝ) := add_le_add h₁ h₂
      _ = 2 * d * C₁ * (s + 2) ^ (7 / 8 : ℝ) := by ring
      _ ≤ ε * s := h₄
  · -- The quadratic lifts.
    intro v hv
    set P : homHarmonicPolys d 2 :=
      ⟨directionalQuadratic v, directionalQuadratic_mem_homHarmonicPolys hv⟩
    have hL'₂ := hL'.isHomLift 2 le_rfl
    have h₄ := mul_rpow_add_two_le (A := 2 * C₂) (q := 15 / 8) (by positivity) hε hs₁
      (by norm_num) (by norm_num) (hS₁quad.trans (hT₀S₁.trans hsT₀))
    rw [show (15 / 8 : ℝ) + 1 / 8 = (2 : ℕ) by norm_num, Real.rpow_natCast] at h₄
    have hbound : ∀ w ∈ clusterBall ω z (s + 2),
        |L' 2 P w - directionalQuadratic v (toEuclidean w - toEuclidean z)| ≤ ε * s ^ 2 := by
      intro w hw
      have h₅ := hL'₂.abs_sub_le P (s + 2) hr w hw
      rw [Nat.cast_ofNat, show (2 : ℝ) - 1 / 8 = 15 / 8 by norm_num] at h₅
      refine h₅.trans (le_trans ?_ h₄)
      have h₆ := polyNorm_directionalQuadratic_le hv
      calc C₂ * polyNorm (P : Space d → ℝ) * (s + 2) ^ (15 / 8 : ℝ)
          ≤ C₂ * 2 * (s + 2) ^ (15 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ hC₂)
              (Real.rpow_nonneg (by linarith) _)
        _ = 2 * C₂ * (s + 2) ^ (15 / 8 : ℝ) := by ring
    refine ⟨L' 2 P, fun y hy => hL'₂.laplacian_eq_zero P y hy, ?_, fun y hy hyz => ?_⟩
    · have h₅ := hbound z hzr
      rwa [sub_self, directionalQuadratic_zero, sub_zero] at h₅
    · have h₅ := hbound y (hyr y hy hyz)
      rwa [directionalQuadratic_apply] at h₅

end SandpileBall
