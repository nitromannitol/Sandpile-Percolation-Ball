import SandpilePercolationBall.LocalDensity.AssemblyTangent
import SandpilePercolationBall.Lifts.TangentRate
import SandpilePercolationBall.Lifts.TangentRateShift

/-!
# The tangent solution on balls with any centre, values at a power rate

The values in display `(tangent)` of the linear estimates, for the tangent solution `H_R`
(`tangentSolution`) on `D_R = V ∩ B_{R ρ}(R X₀)` (`clusterBallAt`), whose centre `R X₀` need not
be a site. If every scale `s ≥ T₀` is good at every site within `R (ρ + 1)` of `R X₀`, with
`T₀ ≤ R^μ`, `μ = 1/(256 d²)`, then `|H_R - R² P_t(· / R)| ≤ C R^{2 - 1/(16 d)}` on `D_R`.

## Proof

Let `z₀` be a site with `|z₀ - R X₀| ≤ d`, let `k = 2 d + 2` and `S = R + k / ρ`, so that
`S ρ = R ρ + k`. The ball `D₁ = V ∩ B_{S ρ}(z₀)` contains `D_R` and its exit set, and
`|z₀ - S X₀|` is bounded. Let `H₁` solve `L H₁ = t` on `D₁` with `H₁ = S² P(· / S)` off `D₁`. The
values estimate at the lattice centre `z₀` and scale `S` (`exists_abs_sub_sq_mul_tangentProfile_le`)
gives `H₁ = S² P_t(· / S) + O(R^{2 - 1/(16 d)})` on `D₁`, and moving the scale from `S` to `R`
costs `O(R)` (`exists_abs_sq_mul_tangentProfile_shift_le`). On the exit set of `D_R`, where
`R ρ ≤ |y - R X₀| < R ρ + 1`, `H_R(y) = R² P(y / R)` is within `O(R)` of `R² P_t(y / R)`. So
`H_R - H₁`, harmonic on `D_R`, is `O(R^{2 - 1/(16 d)})` on the exit set, hence on `D_R` by the
comparison principle.

## Main results

* `abs_sub_le_of_laplacian_eq_of_exitSet`: the comparison principle for differences.
* `exists_abs_tangentSolution_sub_le_rpow`: the values of the tangent solution.
-/

open Metric

namespace SandpileBall

variable {d : ℕ}

/-- **Comparison of two solutions.** Let `D` be a finite set of sites of the infinite cluster. If
`u` and `v` have the same Laplacian on `D` and differ by at most `E` on the exit set of `D`, then
they differ by at most `E` on `D`. -/
theorem abs_sub_le_of_laplacian_eq_of_exitSet {ω : Config d} {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {u v : Site d → ℝ} {E : ℝ}
    (hL : ∀ z ∈ D, laplacian ω u z = laplacian ω v z)
    (hb : ∀ z ∈ exitSet ω D, |u z - v z| ≤ E) {x : Site d} (hx : x ∈ D) : |u x - v x| ≤ E := by
  have h₁ := le_of_laplacian_le_of_le_on_exitSet hD (u := u) (v := fun z => v z + E)
    (fun z hz => by rw [laplacian_add_apply, laplacian_const, add_zero, hL z hz])
    (fun z hz => by linarith [(abs_le.1 (hb z hz)).2]) hx
  have h₂ := le_of_laplacian_le_of_le_on_exitSet hD (u := fun z => v z - E) (v := u)
    (fun z hz => by rw [laplacian_sub_apply, laplacian_const, sub_zero, hL z hz])
    (fun z hz => by linarith [(abs_le.1 (hb z hz)).1]) hx
  rw [abs_le]
  constructor <;> linarith

/-- **`(tangent)`, values, for balls with any centre.** Let `d ≥ 2`, `θ, κ > 0`, let `P` be a
harmonic quadratic, `X₀ ∈ ℝ^d`, `ρ > 0` and `t` real. There are `C ≥ 0`, `R₁ ≥ 1` and `T₁`,
depending only on these data and on `C₀`, `C_g`, with the following property. Let `g` be the
normalized Green function for the conductivity `θ κ` with `(dg)` beyond the thresholds `T`. Let
`R ≥ R₁` and `T₁ ≤ T₀ ≤ R^μ`, `μ = 1/(256 d²)`, and suppose that at every site within `R (ρ + 1)`
of `R X₀` all scales `s ≥ T₀` are good. Then on `V ∩ B_{R ρ}(R X₀)` the tangent solution `H`
satisfies `|H - R² P_t(· / R)| ≤ C R^{2 - 1/(16 d)}`, where `P_t = tangentProfile d κ t ρ X₀ P`. -/
theorem exists_abs_tangentSolution_sub_le_rpow (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (C₀ Cg : ℝ) {P : Space d → ℝ} (hP : IsHarmonicQuadratic P) (X₀ : Space d)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ∃ C R₁ T₁ : ℝ, 0 ≤ C ∧ 1 ≤ R₁ ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d (θ * κ) ω g → HasGreenAsymptotics d (θ * κ) Cg ω g T →
      ∀ R T₀ : ℝ, R₁ ≤ R → T₁ ≤ T₀ → T₀ ≤ R ^ (1 / (256 * d ^ 2 : ℝ)) →
      (∀ z : Site d, dist (toEuclidean z) (R • X₀) ≤ R * (ρ + 1) →
        ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) →
      ∀ w ∈ clusterBallAt ω (R • X₀) (R * ρ),
        |tangentSolution ω X₀ ρ P t R w -
            R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean w)| ≤
          C * R ^ (2 - 1 / (16 * d : ℝ)) := by
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set μ : ℝ := 1 / (256 * d ^ 2) with hμ_def
  set ε : ℝ := 1 / (16 * d : ℝ) with hε_def
  have hε : ε ≤ 1 / 32 := by
    rw [hε_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hε0 : 0 < ε := by positivity
  have hμ8 : μ ≤ 1 / (8 * d) := by
    rw [hμ_def, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (8 * (d : ℝ)) = 8 * d * 1 := by ring
      _ ≤ 8 * d * (32 * d) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 * (256 * d ^ 2) := by ring
  have hd4 : 1 / (4 * d : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  set k : ℝ := 2 * d + 2 with hk
  set h : ℝ := k / ρ with hh
  have hh0 : 0 ≤ h := by positivity
  have hhρ : h * ρ = k := by rw [hh]; field_simp
  set Cz : ℝ := d + h * ‖X₀‖ with hCz
  obtain ⟨Cv, T₁V, hCv, -, hval⟩ := exists_abs_sub_sq_mul_tangentProfile_le hd hθ hκ C₀ Cg
    ⟨P, hP.mem_harmonicPolys_two⟩ X₀ hρ t 0 Cz
  obtain ⟨Cs, hCs, hshift⟩ :=
    exists_abs_sq_mul_tangentProfile_shift_le hP κ t ρ X₀ hh0 (‖X₀‖ + ρ + 1)
  set Ce : ℝ := |t| * (2 * ρ + 1) / (2 * d * κ) with hCe
  have hCe0 : 0 ≤ Ce := by positivity
  refine ⟨8 * Cv + 2 * Cs + Ce, max (max 1 h) (max (k + d) (ρ⁻¹ ^ 2)), max T₁V 0,
    by positivity, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro ω g T hg hasym R T₀ hR₁ hT₀ hT₀μ hgood w hw
  -- scalar facts
  have hR : 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR₁
  have hR0 : 0 < R := by linarith
  have hRh : h ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR₁
  have hRk : k + d ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR₁
  have hT₀0 : 0 ≤ T₀ := (le_max_right _ _).trans hT₀
  have hT₁V : T₁V ≤ T₀ := (le_max_left _ _).trans hT₀
  set S := R + h with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hSρ : S * ρ = R * ρ + k := by rw [hS, add_mul, hhρ]
  have hRρ2 : 1 ≤ R * ρ ^ 2 := by
    have hρ₁ : ρ⁻¹ ^ 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR₁
    have h₁ := mul_le_mul_of_nonneg_right hρ₁ (sq_nonneg ρ)
    rwa [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow] at h₁
  have hRρsq : R ≤ (R * ρ) ^ 2 := by
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * (R * ρ ^ 2) := mul_le_mul_of_nonneg_left hRρ2 hR0.le
      _ = (R * ρ) ^ 2 := by ring
  have hRρ1 : 1 ≤ R * ρ := by
    by_contra h₁
    push Not at h₁
    have h₂ := pow_lt_one₀ (by positivity) h₁ two_ne_zero
    linarith
  have hμRρ : R ^ μ ≤ (R * ρ) ^ (1 / (4 * d : ℝ)) := by
    calc R ^ μ ≤ R ^ (1 / (8 * d : ℝ)) := Real.rpow_le_rpow_of_exponent_le hR hμ8
      _ ≤ ((R * ρ) ^ 2) ^ (1 / (8 * d : ℝ)) :=
          Real.rpow_le_rpow hR0.le hRρsq (by positivity)
      _ = (R * ρ) ^ (1 / (4 * d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          field_simp
          ring
  have hRρSρ : R * ρ ≤ S * ρ := by rw [hSρ]; linarith
  have hT₀Sρ' : T₀ ≤ (S * ρ) ^ (1 / (4 * d : ℝ)) :=
    hT₀μ.trans (hμRρ.trans (Real.rpow_le_rpow (by positivity) hRρSρ (by positivity)))
  have hT₀Sρ : T₀ ≤ S * ρ := by
    refine hT₀Sρ'.trans ?_
    calc (S * ρ) ^ (1 / (4 * d : ℝ)) ≤ (S * ρ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hRρ1.trans hRρSρ) hd4
      _ = S * ρ := Real.rpow_one _
  have hSpow : S ^ (2 - ε) ≤ 4 * R ^ (2 - ε) := by
    have h₁ : S ≤ 2 * R := by linarith
    calc S ^ (2 - ε) ≤ (2 * R) ^ (2 - ε) := Real.rpow_le_rpow hS0.le h₁ (by linarith)
      _ = 2 ^ (2 - ε) * R ^ (2 - ε) := Real.mul_rpow (by norm_num) hR0.le
      _ ≤ 2 ^ (2 : ℝ) * R ^ (2 - ε) := by
          gcongr
          · norm_num
          · linarith
      _ = 4 * R ^ (2 - ε) := by norm_num
  have hRpow : R ≤ R ^ (2 - ε) := by
    conv_lhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  -- the lattice centre `z₀` and the enlarged ball `D₁`
  obtain ⟨z₀, hz₀⟩ := exists_dist_toEuclidean_le (R • X₀)
  have hdR : (d : ℝ) ≤ R := by linarith
  have hz₀S : dist (toEuclidean z₀) (S • X₀) ≤ Cz := by
    have h₁ : dist (R • X₀) (S • X₀) = h * ‖X₀‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
        show R - S = -h by rw [hS]; ring, abs_neg, abs_of_nonneg hh0]
    linarith [dist_triangle (toEuclidean z₀) (R • X₀) (S • X₀)]
  have hgood' : ∀ y : Site d, dist (toEuclidean y) (R • X₀) < R * ρ + k + d →
      ∀ s ≥ T₀, IsGoodScale ω θ C₀ T y s := fun y hy =>
    hgood y (by rw [mul_add, mul_one]; linarith)
  have hT : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (R • X₀) < R * ρ + k + d →
      T y ≤ T₀ := fun y hyV hy => by
    have h₁ := (hgood' y hy T₀ le_rfl).2 y hyV (by rw [dist_self]; positivity)
    linarith
  set D₁ := clusterBall ω z₀ (S * ρ) with hD₁
  have hD₁V : (D₁ : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset _ _
  have hmemD₁ : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (R • X₀) < R * ρ + k - d →
      y ∈ D₁ := fun y hyV hy => by
    refine mem_clusterBall.2 ⟨hyV, ?_⟩
    rw [hSρ]
    linarith [dist_triangle (toEuclidean y) (R • X₀) (toEuclidean z₀),
      dist_comm (toEuclidean z₀) (R • X₀)]
  have hthr : ∀ y ∈ D₁, T y ≤ (S * ρ) ^ (1 / (4 * d : ℝ)) := fun y hy => by
    obtain ⟨hyV, hyz⟩ := mem_clusterBall.1 hy
    refine (hT y hyV ?_).trans hT₀Sρ'
    rw [hSρ] at hyz
    linarith [dist_triangle (toEuclidean y) (toEuclidean z₀) (R • X₀)]
  set H₁ := dirichletSolution ω D₁ (fun _ => t) fun x => S ^ 2 * P (S⁻¹ • toEuclidean x)
    with hH₁
  have hval₁ : ∀ y ∈ D₁, |H₁ y - S ^ 2 * tangentProfile d κ t ρ X₀ P (S⁻¹ • toEuclidean y)| ≤
      Cv * S ^ (2 - ε) :=
    hval ω g T hg hasym S T₀ z₀ hS1 hT₁V hT₀Sρ hz₀S
      (hgood' z₀ (by have := mul_pos hR0 hρ; linarith)) hthr H₁
      (fun z hz => laplacian_dirichletSolution hD₁V _ _ hz)
      (fun y hy => by
        rw [hH₁, dirichletSolution_of_notMem _ _ (notMem_of_mem_exitSet hy)]
        simp)
  -- the shift of the scale and the exterior values
  have hnorm : ∀ y : Site d, dist (toEuclidean y) (R • X₀) < R * ρ + 1 →
      ‖toEuclidean y‖ ≤ (‖X₀‖ + ρ + 1) * R := fun y hy => by
    have h₁ := norm_le_norm_add_norm_sub' (toEuclidean y) (R • X₀)
    rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR0] at h₁
    have h₂ : (‖X₀‖ + ρ + 1) * R = R * ‖X₀‖ + R * ρ + R := by ring
    linarith
  have hsh : ∀ y : Site d, dist (toEuclidean y) (R • X₀) < R * ρ + 1 →
      |S ^ 2 * tangentProfile d κ t ρ X₀ P (S⁻¹ • toEuclidean y) -
        R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean y)| ≤ Cs * R :=
    fun y hy => hshift R hR _ (hnorm y hy)
  set D := clusterBallAt ω (R • X₀) (R * ρ) with hD
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := clusterBallAt_subset ω _ _
  set H := tangentSolution ω X₀ ρ P t R with hH
  have hext : ∀ y ∈ exitSet ω D, |H y - H₁ y| ≤ Ce * R + Cs * R + 4 * Cv * R ^ (2 - ε) := by
    intro y hy
    have hyV := coe_exitSet_subset_infiniteCluster hDV hy
    have hyD := notMem_of_mem_exitSet hy
    have hy₁ : dist (toEuclidean y) (R • X₀) < R * ρ + 1 :=
      dist_lt_of_mem_exitSet_clusterBallAt hy
    have hy₂ : R * ρ ≤ dist (toEuclidean y) (R • X₀) := by
      by_contra h₁
      push Not at h₁
      exact hyD (mem_clusterBallAt.2 ⟨h₁, hyV⟩)
    have hHy : H y = R ^ 2 * P (R⁻¹ • toEuclidean y) := by
      rw [hH, tangentSolution, dirichletSolution_of_notMem _ _ hyD]
    have e₁ := hval₁ y (hmemD₁ y hyV (by linarith))
    have e₂ := hsh y hy₁
    have e₃ : |R ^ 2 * P (R⁻¹ • toEuclidean y) -
        R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean y)| ≤ Ce * R := by
      rw [sq_mul_tangentProfile_inv_smul hR0, ← dist_eq_norm, sub_add_cancel_left, abs_neg,
        abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d * κ)]
      set a := dist (toEuclidean y) (R • X₀)
      have h₁ : |(R * ρ) ^ 2 - a ^ 2| ≤ (2 * ρ + 1) * R := by
        have hRρ0 : 0 ≤ R * ρ := by positivity
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hRρ0 hy₂ 2)),
          sq_sub_sq]
        have h₂ : a - R * ρ ≤ 1 := by linarith
        have h₃ : 0 ≤ a + R * ρ := by positivity
        have h₄ : (2 * ρ + 1) * R = 2 * (R * ρ) + R := by ring
        calc (a + R * ρ) * (a - R * ρ) ≤ (a + R * ρ) * 1 := mul_le_mul_of_nonneg_left h₂ h₃
          _ ≤ (2 * ρ + 1) * R := by rw [h₄]; linarith
      calc |t| * |(R * ρ) ^ 2 - a ^ 2| / (2 * d * κ) ≤ |t| * ((2 * ρ + 1) * R) / (2 * d * κ) := by
            gcongr
        _ = Ce * R := by rw [hCe]; ring
    rw [hHy]
    calc |R ^ 2 * P (R⁻¹ • toEuclidean y) - H₁ y|
        = |(R ^ 2 * P (R⁻¹ • toEuclidean y) -
            R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean y)) -
          (S ^ 2 * tangentProfile d κ t ρ X₀ P (S⁻¹ • toEuclidean y) -
            R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean y)) -
          (H₁ y - S ^ 2 * tangentProfile d κ t ρ X₀ P (S⁻¹ • toEuclidean y))| := by
          congr 1
          ring
      _ ≤ Ce * R + Cs * R + Cv * S ^ (2 - ε) := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e₃ e₂)) e₁)
      _ ≤ Ce * R + Cs * R + 4 * Cv * R ^ (2 - ε) := by
          have := mul_le_mul_of_nonneg_left hSpow hCv
          linarith
  -- the comparison principle on `D`
  have hwV : w ∈ infiniteCluster ω := hDV hw
  have hwd : dist (toEuclidean w) (R • X₀) < R * ρ := (mem_clusterBallAt.1 hw).1
  have hcmp := abs_sub_le_of_laplacian_eq_of_exitSet hDV (u := H) (v := H₁)
    (fun z hz => by
      rw [hH, tangentSolution, laplacian_dirichletSolution hDV _ _ hz,
        laplacian_dirichletSolution hD₁V _ _ (hmemD₁ z (hDV hz) (by
          linarith [(mem_clusterBallAt.1 hz).1]))])
    hext hw
  have e₁ := hval₁ w (hmemD₁ w hwV (by linarith))
  have e₂ := hsh w (by linarith)
  calc |H w - R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean w)|
      = |(H w - H₁ w) + (H₁ w - S ^ 2 * tangentProfile d κ t ρ X₀ P (S⁻¹ • toEuclidean w)) +
          (S ^ 2 * tangentProfile d κ t ρ X₀ P (S⁻¹ • toEuclidean w) -
            R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean w))| := by
        congr 1
        ring
    _ ≤ (Ce * R + Cs * R + 4 * Cv * R ^ (2 - ε)) + Cv * S ^ (2 - ε) + Cs * R :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hcmp e₁)) e₂)
    _ ≤ (8 * Cv + 2 * Cs + Ce) * R ^ (2 - ε) := by
        have h₁ := mul_le_mul_of_nonneg_left hSpow hCv
        have h₂ := mul_le_mul_of_nonneg_left hRpow hCs
        have h₃ := mul_le_mul_of_nonneg_left hRpow hCe0
        have h₄ : Cv * (4 * R ^ (2 - ε)) = 4 * (Cv * R ^ (2 - ε)) := by ring
        have h₅ : (8 * Cv + 2 * Cs + Ce) * R ^ (2 - ε) =
            8 * (Cv * R ^ (2 - ε)) + 2 * (Cs * R ^ (2 - ε)) + Ce * R ^ (2 - ε) := by ring
        have h₆ : 4 * Cv * R ^ (2 - ε) = 4 * (Cv * R ^ (2 - ε)) := by ring
        rw [h₅, h₆]
        rw [h₄] at h₁
        linarith

end SandpileBall
