import SandpilePercolationBall.Green.VisibleDiscrete
import SandpilePercolationBall.Green.MixedKernelGradient

/-!
# The field of one or two distant pairs

Let `g` be a normalized Green function, symmetric on the infinite cluster and satisfying (2.4), let
`f = ∑_i a_i b_i` be a charge carried by pairs, and `ξ_i` the drops of the harmonic coordinates. Far
from the pairs, `G f(x)` is close to `-∑_i (a_i ξ_i) · ∇Γ(x - x_i)`, where
`∇Γ(y) = -y / (d ω_d a |y|^d)`. This follows from the gradient estimate
`exists_abs_bondDiff_green_sub_le`. The file gives scaled forms with errors in terms of `jetsNorm`,
the quantity `𝔪(f)` of Definition 4.2. When `s = |x₂ - x₁| ≥ l^{1 - ε'}`, `T₀ ≤ K₁ l^μ` and
`|ξ_i| ≥ l^{-α/4}`, the error for `l^{d-2} G f` is at most
`C κ₁^{1 - d - 1/32} K₁ l^{μ + ε' + α/4 - 1/32} 𝔪(f)`.
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-- **The field of finitely many pairs.** Let `g` be a normalized Green function, symmetric on the
infinite cluster, satisfying (2.4), and let all scales `≥ T₀` be good at the points `x_i`. For
`r ≥ T₀²` and every vertex `x` of the infinite cluster with `|x - x_i| ≥ r / 2` for all `i`,
`|G f(x) + ∑_i (a_i ξ_i) · ∇Γ(x - x_i)| ≤ C T₀ r^{1 - d - 1/32} ∑_i |a_i|`. -/
theorem exists_abs_dipolePotential_sub_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ {n : ℕ} (b : Fin n → Bond d) (c : Fin n → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ r : ℝ, T₀ ^ 2 ≤ r → ∀ x ∈ infiniteCluster ω,
        (∀ i, r ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1)) →
        |dipolePotential g b c x - ∑ i, dipoleHessianKernel d a (toEuclidean (b i).1)
            (c i • liftDiff Φ (b i)) 0 (toEuclidean x)| ≤
          C * T₀ * r ^ (1 - (d : ℝ) - 1 / 32) * ∑ i, |c i| := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_bondDiff_green_sub_le hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG hsymm n b c T₀ hT₀ hgood hx hy z Φ hΦ r hr x hxV hrx
  rw [dipolePotential_eq_sum_bondDiff hsymm c hx hy hxV, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi := hK ω g T hg hG (b i) T₀ hT₀ (hgood i) (hx i) (hy i) z Φ hΦ r hr x hxV (hrx i)
  have he : c i * bondDiff (fun w => g w x) (b i) - dipoleHessianKernel d a
      (toEuclidean (b i).1) (c i • liftDiff Φ (b i)) 0 (toEuclidean x) =
      c i * (bondDiff (fun w => g w x) (b i) - (d * unitBallVolume d * a)⁻¹ *
        (⟪Φ (b i).1 - Φ ((b i).1 + unitVec (b i).2), toEuclidean x - toEuclidean (b i).1⟫_ℝ /
          ‖toEuclidean x - toEuclidean (b i).1‖ ^ d)) := by
    rw [dipoleHessianKernel_zero_eq, real_inner_smul_left, liftDiff]
    ring
  rw [he, abs_mul]
  calc |c i| * |bondDiff (fun w => g w x) (b i) - (d * unitBallVolume d * a)⁻¹ *
        (⟪Φ (b i).1 - Φ ((b i).1 + unitVec (b i).2), toEuclidean x - toEuclidean (b i).1⟫_ℝ /
          ‖toEuclidean x - toEuclidean (b i).1‖ ^ d)|
      ≤ |c i| * (C * T₀ * r ^ (1 - (d : ℝ) - 1 / 32)) :=
        mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    _ = C * T₀ * r ^ (1 - (d : ℝ) - 1 / 32) * |c i| := by ring

/-- **The scaled field of finitely many pairs.** Under the hypotheses of
`exists_abs_dipolePotential_sub_le`, with `X = (x - o) / l` and `z_i = (x_i - o) / l`,
`|l^{d-2} G f(x) + ∑_i (a_i ξ_i / l) · ∇Γ(X - z_i)| ≤ C T₀ r^{1 - d - 1/32} l^{d-2} ∑_i |a_i|`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ {n : ℕ} (b : Fin n → Bond d) (c : Fin n → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l r : ℝ), 0 < l → T₀ ^ 2 ≤ r → ∀ x ∈ infiniteCluster ω,
        (∀ i, r ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1)) →
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            ∑ i, dipoleHessianKernel d a (l⁻¹ • (toEuclidean (b i).1 - toEuclidean o))
              (l⁻¹ • (c i • liftDiff Φ (b i))) 0 (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * T₀ * r ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) * ∑ i, |c i| := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_dipolePotential_sub_le hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG hsymm n b c T₀ hT₀ hgood hx hy z Φ hΦ o l r hl hr x hxV hrx
  have hK' := hK ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ r hr x hxV hrx
  have hlp : 0 < l ^ ((d : ℝ) - 2) := Real.rpow_pos_of_pos hl _
  simp only [← rpow_mul_dipoleHessianKernel_eq a hl, ← Finset.mul_sum, ← mul_sub, abs_mul,
    abs_of_pos hlp]
  calc l ^ ((d : ℝ) - 2) * |dipolePotential g b c x - ∑ i, dipoleHessianKernel d a
        (toEuclidean (b i).1) (c i • liftDiff Φ (b i)) 0 (toEuclidean x)|
      ≤ l ^ ((d : ℝ) - 2) * (C * T₀ * r ^ (1 - (d : ℝ) - 1 / 32) * ∑ i, |c i|) :=
        mul_le_mul_of_nonneg_left hK' hlp.le
    _ = C * T₀ * r ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) * ∑ i, |c i| := by ring

/-! ### Distant pairs -/

/-- `(κ₁ l)^{1 - d - 1/32} l^{d-2} l = κ₁^{1 - d - 1/32} l^{-1/32}` for `κ₁, l > 0`. -/
private theorem rpow_mul_rpow_mul_eq {κ₁ l : ℝ} (hκ₁ : 0 < κ₁) (hl : 0 < l) :
    (κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) * l =
      κ₁ ^ (1 - (d : ℝ) - 1 / 32) * l ^ (-(1 / 32 : ℝ)) := by
  rw [Real.mul_rpow hκ₁.le hl.le, mul_assoc, mul_assoc]
  congr 1
  have h₁ : l ^ (1 - (d : ℝ) - 1 / 32) * (l ^ ((d : ℝ) - 2) * l) =
      l ^ (1 - (d : ℝ) - 1 / 32) * (l ^ ((d : ℝ) - 2) * l ^ (1 : ℝ)) := by
    rw [Real.rpow_one]
  rw [h₁, ← Real.rpow_add hl, ← Real.rpow_add hl]
  congr 1
  ring

/-- **Two distant pairs.** Under the hypotheses of `exists_abs_dipolePotential_sub_le`, let
`s = |x₂ - x₁| > 0`, `T₀² ≤ κ₁ l`, `|ξ_i| ≥ m > 0` and `|x - x_i| ≥ κ₁ l / 2`. With
`N = jetsNorm l s (a₁ ξ₁) (a₂ ξ₂)`,
`|l^{d-2} G f(x) + ∑_i (a_i ξ_i / l) · ∇Γ(X - z_i)| ≤
  C κ₁^{1 - d - 1/32} T₀ (l / s) l^{-1/32} N / m`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_le_jetsNorm {a θ : ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l κ₁ m : ℝ), 0 < l → 0 < κ₁ → T₀ ^ 2 ≤ κ₁ * l → 0 < m →
      (∀ i, m ≤ ‖liftDiff Φ (b i)‖) →
      0 < dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      ∀ x ∈ infiniteCluster ω, (∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1)) →
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            ∑ i, dipoleHessianKernel d a (l⁻¹ • (toEuclidean (b i).1 - toEuclidean o))
              (l⁻¹ • (c i • liftDiff Φ (b i))) 0 (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ *
            (l / dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)) * l ^ (-(1 / 32 : ℝ)) *
            jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
              (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) / m := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_rpow_mul_dipolePotential_sub_le hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ m hl hκ₁ hr hm hξ hs x hxV hrx
  set s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
  set N := jetsNorm l s (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1))
  refine (hK ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l (κ₁ * l) hl hr x hxV
    hrx).trans ?_
  have hT₀0 : 0 ≤ T₀ := by linarith
  have hsum : ∑ i, |c i| ≤ l ^ 2 * N / (s * m) := by
    rw [Fin.sum_univ_two]
    exact sum_abs_le_jetsNorm hl hs hm (hξ 0) (hξ 1)
  have hpow := rpow_mul_rpow_mul_eq (d := d) hκ₁ hl
  have hp : 0 ≤ (κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) := Real.rpow_nonneg (by positivity) _
  have hq : 0 ≤ l ^ ((d : ℝ) - 2) := Real.rpow_nonneg hl.le _
  calc C * T₀ * (κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) * ∑ i, |c i|
      ≤ C * T₀ * (κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) *
          (l ^ 2 * N / (s * m)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * T₀ * ((κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) * l) *
          (l / s) * N / m := by
        field_simp
    _ = C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ * (l / s) * l ^ (-(1 / 32 : ℝ)) * N / m := by
        rw [hpow]
        ring

/-- **One pair.** Under the hypotheses of `exists_abs_dipolePotential_sub_le`, let `T₀² ≤ κ₁ l`,
`|ξ₁| ≥ m > 0` and `|x - x₁| ≥ κ₁ l / 2`. With `N = |a₁ ξ₁| / l`,
`|l^{d-2} G f(x) + (a₁ ξ₁ / l) · ∇Γ(X - z₁)| ≤ C κ₁^{1 - d - 1/32} T₀ l^{-1/32} N / m`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_le_jetsNorm_single {a θ : ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 1 → Bond d) (c : Fin 1 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l κ₁ m : ℝ), 0 < l → 0 < κ₁ → T₀ ^ 2 ≤ κ₁ * l → 0 < m →
      m ≤ ‖liftDiff Φ (b 0)‖ →
      ∀ x ∈ infiniteCluster ω, (∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1)) →
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            ∑ i, dipoleHessianKernel d a (l⁻¹ • (toEuclidean (b i).1 - toEuclidean o))
              (l⁻¹ • (c i • liftDiff Φ (b i))) 0 (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ * l ^ (-(1 / 32 : ℝ)) *
            jetsNorm l 0 (c 0 • liftDiff Φ (b 0)) 0 / m := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_rpow_mul_dipolePotential_sub_le hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ m hl hκ₁ hr hm hξ x hxV hrx
  set N := jetsNorm l 0 (c 0 • liftDiff Φ (b 0)) 0
  refine (hK ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l (κ₁ * l) hl hr x hxV
    hrx).trans ?_
  have hT₀0 : 0 ≤ T₀ := by linarith
  have hsum : ∑ i, |c i| ≤ l * N / m := by
    rw [Fin.sum_univ_one]
    exact abs_le_jetsNorm_single hl hm hξ
  have hpow := rpow_mul_rpow_mul_eq (d := d) hκ₁ hl
  have hp : 0 ≤ (κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) := Real.rpow_nonneg (by positivity) _
  have hq : 0 ≤ l ^ ((d : ℝ) - 2) := Real.rpow_nonneg hl.le _
  calc C * T₀ * (κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) * ∑ i, |c i|
      ≤ C * T₀ * (κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) * (l * N / m) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * T₀ * ((κ₁ * l) ^ (1 - (d : ℝ) - 1 / 32) * l ^ ((d : ℝ) - 2) * l) * N / m := by
        ring
    _ = C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ * l ^ (-(1 / 32 : ℝ)) * N / m := by
        rw [hpow]
        ring

/-- `T₀ (l / s) l^{-1/32} / m ≤ K₁ l^{μ + ε' + α/4 - 1/32}` when `T₀ ≤ K₁ l^μ`, `s ≥ l^{1 - ε'}` and
`m = l^{-α/4}`, for `l > 0`. -/
private theorem error_le_rpow {T₀ K₁ l s μ ε' α : ℝ} (hl : 0 < l) (hT₀ : 0 ≤ T₀)
    (hT : T₀ ≤ K₁ * l ^ μ) (hs : l ^ (1 - ε') ≤ s) :
    T₀ * (l / s) * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4)) ≤
      K₁ * l ^ (μ + ε' + α / 4 - 1 / 32) := by
  have hs0 : 0 < s := (Real.rpow_pos_of_pos hl _).trans_le hs
  have hls : l / s ≤ l ^ ε' := by
    rw [div_le_iff₀ hs0]
    calc l = l ^ ε' * l ^ (1 - ε') := by
          rw [← Real.rpow_add hl, add_sub_cancel, Real.rpow_one]
      _ ≤ l ^ ε' * s := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hl.le _)
  have h₁ : 0 ≤ l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4)) := by positivity
  calc T₀ * (l / s) * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))
      = T₀ * (l / s) * (l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) := by ring
    _ ≤ K₁ * l ^ μ * l ^ ε' * (l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) := by
        gcongr
        · exact le_trans hT₀ hT
    _ = K₁ * l ^ (μ + ε' + α / 4 - 1 / 32) := by
        rw [← Real.rpow_sub hl, mul_assoc K₁, mul_assoc K₁, ← Real.rpow_add hl,
          ← Real.rpow_add hl]
        congr 2
        ring

/-- **Distant pairs with an explicit rate.** In the setting of
`exists_abs_rpow_mul_dipolePotential_sub_le_jetsNorm`, if `T₀ ≤ K₁ l^μ`, `|ξ_i| ≥ l^{-α/4}` and
`s = |x₂ - x₁| ≥ l^{1 - ε'}`, then `|l^{d-2} G f(x) + ∑_i (a_i ξ_i / l) · ∇Γ(X - z_i)| ≤ ε(l) N`
with `ε(l) = C κ₁^{1 - d - 1/32} K₁ l^{μ + ε' + α/4 - 1/32}`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_le_rpow {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l κ₁ K₁ μ ε' α : ℝ), 0 < l → 0 < κ₁ → T₀ ^ 2 ≤ κ₁ * l →
      T₀ ≤ K₁ * l ^ μ → (∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b i)‖) →
      l ^ (1 - ε') ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      ∀ x ∈ infiniteCluster ω, (∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1)) →
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            ∑ i, dipoleHessianKernel d a (l⁻¹ • (toEuclidean (b i).1 - toEuclidean o))
              (l⁻¹ • (c i • liftDiff Φ (b i))) 0 (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * K₁ * l ^ (μ + ε' + α / 4 - 1 / 32) *
            jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
              (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ :=
    exists_abs_rpow_mul_dipolePotential_sub_le_jetsNorm hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ ε' α hl hκ₁ hr hTμ hξ hs
    x hxV hrx
  set s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
  set N := jetsNorm l s (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1))
  have hs0 : 0 < s := (Real.rpow_pos_of_pos hl _).trans_le hs
  have hm : 0 < l ^ (-(α / 4)) := Real.rpow_pos_of_pos hl _
  refine (hK ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ _ hl hκ₁ hr hm hξ hs0 x hxV
    hrx).trans ?_
  have hT₀0 : 0 ≤ T₀ := by linarith
  have hN : 0 ≤ N := jetsNorm_nonneg hl.le hs0.le _ _
  have hκ : 0 ≤ κ₁ ^ (1 - (d : ℝ) - 1 / 32) := Real.rpow_nonneg hκ₁.le _
  have he := error_le_rpow (α := α) hl hT₀0 hTμ hs
  calc C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ * (l / s) * l ^ (-(1 / 32 : ℝ)) * N /
        l ^ (-(α / 4))
      = C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) *
          (T₀ * (l / s) * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) * N := by ring
    _ ≤ C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * (K₁ * l ^ (μ + ε' + α / 4 - 1 / 32)) * N := by
        gcongr
    _ = C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * K₁ * l ^ (μ + ε' + α / 4 - 1 / 32) * N := by ring

end SandpileBall
