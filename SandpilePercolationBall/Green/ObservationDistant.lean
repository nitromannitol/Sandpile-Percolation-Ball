import SandpilePercolationBall.Green.Observation
import SandpilePercolationBall.Green.ObservationTest
import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Lifts.LiftLiouville
import SandpilePercolationBall.Continuum.NewtonRadial

/-!
# Observations of distant charges

End of Section 4.3 of the proof ("Seeing one or two changes"). Let `g` be the Green function of
the infinite cluster `V` normalized at infinity by `Γ`, symmetric on `V`, with the bound `(dg)`
with constant `Cg` beyond the thresholds `T`. Let `f` be a neutral charge carried by a finite set
`S ⊆ V ∩ B_R(c)`, with potential `G f = ∑_{y ∈ S} g(·, y) f(y)`, and let `M_R(f)` be its test
norm at scale `R` about `c`.

*The distant field.* At a site `x ∈ V` with `D = |x - c| ≥ max(2R, 2)` and `T(x) ≤ D/2`,
`|G f(x)| ≤ C D^{2-d} M_R(f)`, `C = (|Cg| + 1/(d ω_d a)) 2^d`. By symmetry and neutrality
`G f(x) = ∑_y f(y) h(y)` with `h = g(·, x) - Γ(D)`, which is harmonic on `V ∩ B_R(c)` (the pole
`x` lies outside). There `|y - x| ≥ D/2`, so `(dg)` with pole `x` and the Lipschitz bound of `Γ`
beyond `D/2` give `|h| ≤ |Cg| (D/2)^{2-d-1/2} + R / (d ω_d a (D/2)^{d-1}) ≤ C D^{2-d}`.
Subtracting the constant `Γ(D)` matters in the plane, where `Γ` is a logarithm.

*The distant observation.* Let `o` be a center at distance `D = |o - c|` with `4R ≤ D` and
`l ≤ 2D`, `l ≥ 10`, at which lifts of the harmonic polynomials of degree `d + 3` exist beyond
`T₀ ≤ l/10` with constant `CL`, and let `T ≤ D/4` on `V ∩ B_{D/4}(o)`. Then `G f` is harmonic on
`V ∩ B_{D/4}(o)` and at most `2^d C D^{2-d} M_R(f)` there. The approximation property `(ad)` at
order `d + 3`, with exponent `d + 4 - 1/16 ≥ d + 3 + 1/2`, gives a lift `a ∈ A_{d+3}` with
`N_{l/10}(G f - a) ≤ CL (2l/5D)^{d+4-1/16} N_{D/4}(G f)`. Hence the output norm of the
observation of `G f` on `V ∩ B_{l/10}(o)` is at most `C' D^{2-d} M_R(f) (l/D)^{d+3+1/2}`,
`C' = 5^d CL 2^d C`.

## Main definitions

* `distantFieldConst d a Cg`, `distantObsConst d a Cg CL`: the constants `C` and `C'` above.

## Main statements

* `abs_sum_mul_le_distantFieldConst`: the distant field.
* `obsNorm_le_distantObsConst`: the distant observation.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Numerical facts -/

/-- `(D/2)^{2-d} ≤ 2^d D^{2-d}` for `D > 0`. -/
lemma half_rpow_two_sub_le {D : ℝ} (hD : 0 < D) (d : ℕ) :
    (D / 2) ^ (2 - (d : ℝ)) ≤ 2 ^ d * D ^ (2 - (d : ℝ)) := by
  rw [Real.div_rpow hD.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hD.le _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- `ρ / ρ^{d-1} = ρ^{2-d}` for `ρ > 0` and `d ≥ 1`. -/
lemma div_pow_pred_eq_rpow {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ} (hd : 1 ≤ d) :
    ρ / ρ ^ (d - 1) = ρ ^ (2 - (d : ℝ)) := by
  rw [show (2 - (d : ℝ)) = 1 - ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd]; ring,
    Real.rpow_sub hρ, Real.rpow_one, Real.rpow_natCast]

/-! ### The distant field -/

/-- The constant `(|Cg| + 1/(d ω_d a)) 2^d` of the distant field. -/
noncomputable def distantFieldConst (d : ℕ) (a Cg : ℝ) : ℝ :=
  (|Cg| + 1 / (d * unitBallVolume d * a)) * 2 ^ d

theorem distantFieldConst_nonneg {a : ℝ} (ha : 0 < a) (Cg : ℝ) :
    0 ≤ distantFieldConst d a Cg := by
  have : 0 ≤ 1 / (d * unitBallVolume d * a) :=
    div_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (unitBallVolume_pos d).le) ha.le)
  unfold distantFieldConst
  positivity

variable {a Cg : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **The distant field.** Let `g` be a normalized Green function, symmetric on `V`, with `(dg)`
with constant `Cg` beyond the thresholds `T`, and let `f` be a neutral charge vanishing off
`S ⊆ V ∩ B_R(c)`. At a site `x ∈ V` with `D = |x - c| ≥ 2R`, `D ≥ 2` and `T(x) ≤ D/2`,
`|∑_y g(x, y) f(y)| ≤ C D^{2-d} M_R(f)` with `C = (|Cg| + 1/(d ω_d a)) 2^d`. -/
theorem abs_sum_mul_le_distantFieldConst (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    (hsymm : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x)
    {c x : Site d} {R : ℝ} {S : Finset (Site d)} (hS : S ⊆ clusterBall ω c R)
    {f : Site d → ℝ} (hf : ∀ y, y ∉ S → f y = 0) (hneutral : ∑ y ∈ S, f y = 0)
    (hx : x ∈ infiniteCluster ω) (hRx : 2 * R ≤ dist (toEuclidean x) (toEuclidean c))
    (h2x : 2 ≤ dist (toEuclidean x) (toEuclidean c))
    (hTx : T x ≤ dist (toEuclidean x) (toEuclidean c) / 2) :
    |∑ y ∈ S, g x y * f y| ≤
      distantFieldConst d a Cg * dist (toEuclidean x) (toEuclidean c) ^ (2 - (d : ℝ)) *
        testNorm ω c R f := by
  set D := dist (toEuclidean x) (toEuclidean c) with hD
  set γ := fundamentalSolution d a D
  set K := |Cg| + 1 / (d * unitBallVolume d * a)
  have hD0 : 0 < D := by linarith
  have hρ : 1 ≤ D / 2 := by linarith
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (div_nonneg zero_le_one (by positivity))
  -- the potential as a pairing with `h = g(·, x) - Γ(D)`
  have hpair : ∑ y ∈ S, g x y * f y =
      ∑ y ∈ clusterBall ω c R, f y * (fun z => g z x - γ) y := by
    rw [← sum_mul_eq_sum_clusterBall hS hf]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hneutral, zero_mul, sub_zero]
    exact sum_congr rfl fun y hy => by
      rw [hsymm x hx y (mem_clusterBall.1 (hS hy)).1, mul_comm]
  -- the sites of `V ∩ B_R(c)` are at distance at least `D/2` from `x`
  have hfar : ∀ y ∈ clusterBall ω c R, dist (toEuclidean y) (toEuclidean c) < D / 2 ∧
      D / 2 ≤ dist (toEuclidean y) (toEuclidean x) := by
    intro y hy
    have hyc := (mem_clusterBall.1 hy).2
    have := dist_triangle (toEuclidean x) (toEuclidean y) (toEuclidean c)
    rw [dist_comm (toEuclidean x) (toEuclidean y)] at this
    constructor <;> linarith
  have hharm : ∀ y ∈ clusterBall ω c R, laplacian ω (fun z => g z x - γ) y = 0 := by
    intro y hy
    have hyx : y ≠ x := by
      rintro rfl
      linarith [(hfar y hy).2, dist_self (toEuclidean y)]
    rw [laplacian_sub_apply, (hg x hx).1 y (mem_clusterBall.1 hy).1, laplacian_const]
    simp only [hyx, ↓reduceIte, sub_zero]
  -- the bound on `V ∩ B_R(c)`
  have hbound : ballSup ω c R (fun z => g z x - γ) ≤ K * (D / 2) ^ (2 - (d : ℝ)) := by
    refine ballSup_le (mul_nonneg hK (Real.rpow_nonneg (by linarith) _)) fun y hy => ?_
    obtain ⟨hyc, hyx⟩ := hfar y hy
    set r := dist (toEuclidean y) (toEuclidean x)
    have hne : y ≠ x := by
      rintro rfl
      linarith [dist_self (toEuclidean y)]
    have h₁ : |g y x - fundamentalSolution d a r| ≤ |Cg| * (D / 2) ^ (2 - (d : ℝ)) := by
      refine (hG x hx y (mem_clusterBall.1 hy).1 hne (hTx.trans hyx)).trans ?_
      calc Cg * r ^ (2 - (d : ℝ) - 1 / 2) ≤ |Cg| * r ^ (2 - (d : ℝ) - 1 / 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cg) (Real.rpow_nonneg dist_nonneg _)
        _ ≤ |Cg| * (D / 2) ^ (2 - (d : ℝ) - 1 / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by linarith) hyx (by linarith)) (abs_nonneg Cg)
        _ ≤ |Cg| * (D / 2) ^ (2 - (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ (by linarith))
              (abs_nonneg Cg)
    have h₂ : |fundamentalSolution d a r - γ| ≤
        (D / 2) ^ (2 - (d : ℝ)) / (d * unitBallVolume d * a) := by
      have hdist : |r - D| ≤ D / 2 := by
        have := abs_dist_sub_le (toEuclidean y) (toEuclidean c) (toEuclidean x)
        rw [dist_comm (toEuclidean c) (toEuclidean x)] at this
        linarith
      refine (abs_fundamentalSolution_sub_le hd ha (by linarith) hyx (by linarith)).trans ?_
      rw [← div_pow_pred_eq_rpow (by linarith) (by omega), div_div,
        mul_comm ((D / 2) ^ (d - 1))]
      exact div_le_div_of_nonneg_right hdist (by positivity)
    calc |g y x - γ| ≤ |g y x - fundamentalSolution d a r| + |fundamentalSolution d a r - γ| :=
          abs_sub_le _ _ _
      _ ≤ |Cg| * (D / 2) ^ (2 - (d : ℝ)) +
            (D / 2) ^ (2 - (d : ℝ)) / (d * unitBallVolume d * a) := add_le_add h₁ h₂
      _ = K * (D / 2) ^ (2 - (d : ℝ)) := by ring
  rw [hpair]
  calc |∑ y ∈ clusterBall ω c R, f y * (fun z => g z x - γ) y| ≤
        testNorm ω c R f * ballSup ω c R (fun z => g z x - γ) :=
        abs_sum_mul_le_testNorm_mul hharm
    _ ≤ testNorm ω c R f * (K * (2 ^ d * D ^ (2 - (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (hbound.trans (mul_le_mul_of_nonneg_left (half_rpow_two_sub_le hD0 d) hK))
          testNorm_nonneg
    _ = distantFieldConst d a Cg * D ^ (2 - (d : ℝ)) * testNorm ω c R f := by
        rw [distantFieldConst]
        ring

/-! ### The distant observation -/

/-- The constant `5^d CL 2^d C` of the distant observation, `C = distantFieldConst d a Cg`. -/
noncomputable def distantObsConst (d : ℕ) (a Cg CL : ℝ) : ℝ :=
  5 ^ d * CL * 2 ^ d * distantFieldConst d a Cg

theorem distantObsConst_nonneg (ha : 0 < a) (Cg : ℝ) {CL : ℝ} (hCL : 0 ≤ CL) :
    0 ≤ distantObsConst d a Cg CL := by
  have := distantFieldConst_nonneg (d := d) ha Cg
  unfold distantObsConst
  positivity

/-- `(l/10 / (D/4))^{d+4-1/16} ≤ (l/D)^{d+3+1/2}` for `0 < l ≤ 2D`. -/
lemma rpow_obs_le {l D : ℝ} (hl : 0 < l) (hD : 0 < D) (hlD : l ≤ 2 * D) (d : ℕ) :
    (l / 10 / (D / 4)) ^ (((d + 3 : ℕ) : ℝ) + 1 - 1 / 16) ≤ (l / D) ^ ((d : ℝ) + 3 + 1 / 2) := by
  have ht : l / 10 / (D / 4) = 2 / 5 * (l / D) := by
    field_simp
    ring
  have hlD' : l / D ≤ 2 := by rw [div_le_iff₀ hD]; linarith
  have hlD0 : 0 < l / D := div_pos hl hD
  rw [ht]
  calc (2 / 5 * (l / D)) ^ (((d + 3 : ℕ) : ℝ) + 1 - 1 / 16) ≤
        (2 / 5 * (l / D)) ^ ((d : ℝ) + 3 + 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by push_cast; linarith)
    _ ≤ (l / D) ^ ((d : ℝ) + 3 + 1 / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)

/-- **The distant observation.** Under the hypotheses of the distant field, let `o` be a center
at distance `D = |o - c|` with `4R ≤ D`, `10 ≤ l ≤ 2D`, carrying lifts of the harmonic polynomials
of degree `d + 3` beyond `T₀ ≤ l/10` with constant `CL`, and let `T ≤ D/4` on `V ∩ B_{D/4}(o)`.
Then the output norm of the observation of `G f = ∑_y g(·, y) f(y)` on `V ∩ B_{l/10}(o)`, off
`A_{d+3}`, is at most `C' D^{2-d} M_R(f) (l/D)^{d+3+1/2}` with `C' = 5^d CL 2^d C`. -/
theorem obsNorm_le_distantObsConst (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    (hsymm : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x)
    {c o : Site d} {R l T₀ CL : ℝ} {S : Finset (Site d)} (hS : S ⊆ clusterBall ω c R)
    {f : Site d → ℝ} (hf : ∀ y, y ∉ S → f y = 0) (hneutral : ∑ y ∈ S, f y = 0)
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω o T₀ CL (d + 3) L)
    (hT₀ : 0 < T₀) (hT₀l : T₀ ≤ l / 10) (hl : 10 ≤ l)
    (hRD : 4 * R ≤ dist (toEuclidean o) (toEuclidean c))
    (hlD : l ≤ 2 * dist (toEuclidean o) (toEuclidean c))
    (hT : ∀ x ∈ clusterBall ω o (dist (toEuclidean o) (toEuclidean c) / 4),
      T x ≤ dist (toEuclidean o) (toEuclidean c) / 4) :
    obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
        (fun x => ∑ y ∈ S, g x y * f y) ≤
      distantObsConst d a Cg CL * dist (toEuclidean o) (toEuclidean c) ^ (2 - (d : ℝ)) *
        testNorm ω c R f * (l / dist (toEuclidean o) (toEuclidean c)) ^ ((d : ℝ) + 3 + 1 / 2) := by
  set D := dist (toEuclidean o) (toEuclidean c) with hD
  set u : Site d → ℝ := fun x => ∑ y ∈ S, g x y * f y with hu
  set M := testNorm ω c R f
  set C := distantFieldConst d a Cg
  have hD0 : 0 < D := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : 0 ≤ C := distantFieldConst_nonneg ha Cg
  have hM : 0 ≤ M := testNorm_nonneg
  have hSV : (S : Set (Site d)) ⊆ infiniteCluster ω := fun y hy =>
    (mem_clusterBall.1 (hS (Finset.mem_coe.1 hy))).1
  -- the sites of `V ∩ B_{D/4}(o)` are at distance at least `3D/4` from `c`
  have hfar : ∀ x ∈ clusterBall ω o (D / 4), 3 * D / 4 ≤ dist (toEuclidean x) (toEuclidean c) := by
    intro x hx
    have hxo := (mem_clusterBall.1 hx).2
    have := dist_triangle (toEuclidean o) (toEuclidean x) (toEuclidean c)
    rw [dist_comm (toEuclidean o) (toEuclidean x)] at this
    linarith
  have hharm : ∀ x ∈ clusterBall ω o (D / 4), laplacian ω u x = 0 := by
    intro x hx
    rw [hu, hg.laplacian_sum_mul hSV f (mem_clusterBall.1 hx).1]
    have hxS : x ∉ S := fun hxS => by
      have := (mem_clusterBall.1 (hS hxS)).2
      linarith [hfar x hx]
    simp only [hxS, ↓reduceIte]
  -- the bound on `V ∩ B_{D/4}(o)`
  have hsup : ballSup ω o (D / 4) u ≤ C * (2 ^ d * D ^ (2 - (d : ℝ))) * M := by
    refine ballSup_le (by positivity) fun x hx => ?_
    have h₁ := hfar x hx
    refine (abs_sum_mul_le_distantFieldConst hd ha hg hG hsymm hS hf hneutral
      (mem_clusterBall.1 hx).1 (by linarith) (by linarith) (by linarith [hT x hx])).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) hM
    exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)).trans
      (half_rpow_two_sub_le hD0 d)
  -- the approximation property `(ad)` at order `d + 3`
  obtain ⟨P, hP, -⟩ := hL.exists_ballSup_sub_le (D / 4) (by linarith) u hharm
  have hobs := obsNorm_clusterBall_le (ω := ω) (o := o) hl
    (hL.liftOf_mem_harmonicGrowth hT₀ P) u
  have hP' := hP (l / 10) hT₀l (by linarith)
  have hpow := rpow_obs_le (by linarith) hD0 hlD d
  have hCL := hL.nonneg
  calc obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3)) u
      ≤ 5 ^ d * ballSup ω o (l / 10) (u - liftOf L (d + 3) P) := hobs
    _ ≤ 5 ^ d * (CL * (l / 10 / (D / 4)) ^ (((d + 3 : ℕ) : ℝ) + 1 - 1 / 16) *
          ballSup ω o (D / 4) u) := mul_le_mul_of_nonneg_left hP' (by positivity)
    _ ≤ 5 ^ d * (CL * (l / D) ^ ((d : ℝ) + 3 + 1 / 2) *
          (C * (2 ^ d * D ^ (2 - (d : ℝ))) * M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow hCL) hsup
          ballSup_nonneg (mul_nonneg hCL (Real.rpow_nonneg (by positivity) _))) (by positivity)
    _ = distantObsConst d a Cg CL * D ^ (2 - (d : ℝ)) * M *
          (l / D) ^ ((d : ℝ) + 3 + 1 / 2) := by
        rw [distantObsConst]
        ring

end SandpileBall
