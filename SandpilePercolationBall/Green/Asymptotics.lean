import SandpilePercolationBall.Green.Normalized
import SandpilePercolationBall.Green.Threshold

/-!
# Asymptotics of the Green function beyond a threshold

Let `g` be the Green function of the infinite cluster `V` normalized at infinity by `Γ`
(`IsNormalizedGreenFunction`). The estimate of Dario and Gu with `δ = 1/2` gives the display
`(dg)` of the manuscript: beyond a random threshold `T(y)` at the pole `y`,
`|g(x, y) - Γ(|x - y|)| ≤ C |x - y|^{2 - d - 1/2}` (`HasGreenAsymptotics`). In dimension two
the normalized Green function is the one of Dario and Gu minus the constant `K(y)`, which cancels
the constant of their estimate.

The thresholds have stretched exponential tails, so they are polylogarithmic in polynomial boxes,
eventually almost surely (`Green/Threshold.lean`).

## Main statements

* `HasGreenAsymptotics d a C ω g T`: the bound `(dg)` with constant `C` and thresholds `T`.
* `HasGreenAsymptotics.of_isNormalizedGreenFunction`: since the normalized Green function is
  unique on `V`, the bound passes from one normalized Green function to any other.
* `HasGreenAsymptotics.isNormalizedGreenFunction`: conversely, the bound and the equation
  `L g(·, y) = δ_y` on `V` imply the normalization at infinity, as `2 - d - 1/2 < 0`.
* `ae_hasGreenAsymptotics`: given the Green function estimate of Dario and Gu, there are
  constants `C, C₁ > 0` such that almost surely there are thresholds `T ≥ 1`, polylogarithmic
  (`T(y) ≤ (log l)^{C₁}`) in every polynomial box `{|y|_∞ ≤ l^{C₀}}` for `l` large, a normalized
  Green function exists, and every normalized Green function satisfies `(dg)` with constant `C`
  and thresholds `T`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The bound `(dg)`: for poles `y` and sites `x ≠ y` of the infinite cluster at distance at
least the threshold `T(y)` from `y`, `|g(x, y) - Γ(|x - y|)| ≤ C |x - y|^{2 - d - 1/2}`. -/
def HasGreenAsymptotics (d : ℕ) (a C : ℝ) (ω : Config d) (g : Site d → Site d → ℝ)
    (T : Site d → ℝ) : Prop :=
  ∀ y ∈ infiniteCluster ω, ∀ x ∈ infiniteCluster ω, x ≠ y →
    T y ≤ dist (toEuclidean x) (toEuclidean y) →
    |g x y - fundamentalSolution d a (dist (toEuclidean x) (toEuclidean y))| ≤
      C * dist (toEuclidean x) (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2)

namespace HasGreenAsymptotics

variable {a C : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- The bound `(dg)` holds for every normalized Green function as soon as it holds for one:
normalized Green functions agree on the infinite cluster. -/
theorem of_isNormalizedGreenFunction (h : HasGreenAsymptotics d a C ω g T)
    (hg : IsNormalizedGreenFunction d a ω g) {g' : Site d → Site d → ℝ}
    (hg' : IsNormalizedGreenFunction d a ω g') : HasGreenAsymptotics d a C ω g' T := by
  intro y hy x hx hxy hT
  rw [← hg.eq hg' hx hy]
  exact h y hy x hx hxy hT

/-- Under `(dg)`, `g(x, y) - Γ(|x - y|) → 0` as `x → ∞` in the infinite cluster. -/
theorem tendsto (hd : 2 ≤ d) (h : HasGreenAsymptotics d a C ω g T) {y : Site d}
    (hy : y ∈ infiniteCluster ω) :
    Tendsto (fun x : infiniteCluster ω =>
        g x y - fundamentalSolution d a (dist (toEuclidean (x : Site d)) (toEuclidean y)))
      cofinite (𝓝 0) := by
  have hdist := tendsto_dist_cofinite ω y
  have hexp : (0 : ℝ) < (d : ℝ) - 3 / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlim := ((tendsto_rpow_neg_atTop hexp).comp hdist).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hdist.eventually_ge_atTop (max (T y) 1)] with x hx
  have hx₁ : 1 ≤ dist (toEuclidean (x : Site d)) (toEuclidean y) := (le_max_right _ _).trans hx
  have hxy : (x : Site d) ≠ y := by
    rintro hxy
    rw [hxy, dist_self] at hx₁
    exact absurd hx₁ (by norm_num)
  rw [Real.norm_eq_abs, Function.comp_apply,
    show -((d : ℝ) - 3 / 2) = 2 - (d : ℝ) - 1 / 2 by ring]
  exact h y hy x x.2 hxy ((le_max_left _ _).trans hx)

/-- The bound `(dg)` together with `L g(·, y) = δ_y` on the infinite cluster implies that `g` is
the normalized Green function. -/
theorem isNormalizedGreenFunction (hd : 2 ≤ d) (h : HasGreenAsymptotics d a C ω g T)
    (hlap : ∀ y ∈ infiniteCluster ω, ∀ x ∈ infiniteCluster ω,
      laplacian ω (fun z => g z y) x = if x = y then 1 else 0) :
    IsNormalizedGreenFunction d a ω g :=
  fun y hy => ⟨hlap y hy, h.tendsto hd hy⟩

end HasGreenAsymptotics

/-- The right-hand side of the estimate of Dario and Gu with `δ = 1/2`,
`C / r^{1/2} · (1 if d = 2 else 1 / r^{d-2})`, is `C r^{2 - d - 1/2}`. -/
lemma div_rpow_mul_ite_eq {r : ℝ} (hr : 0 < r) (C : ℝ) (d : ℕ) :
    C / r ^ (1 - 1 / 2 : ℝ) * (if d = 2 then 1 else 1 / r ^ ((d : ℝ) - 2)) =
      C * r ^ (2 - (d : ℝ) - 1 / 2) := by
  have hite : (if d = 2 then (1 : ℝ) else 1 / r ^ ((d : ℝ) - 2)) = 1 / r ^ ((d : ℝ) - 2) := by
    split_ifs with h
    · subst h
      norm_num
    · rfl
  rw [hite, show (2 - (d : ℝ) - 1 / 2) = -((1 - 1 / 2) + ((d : ℝ) - 2)) by ring,
    Real.rpow_neg hr.le, Real.rpow_add hr]
  field_simp

/-- **The Green function beyond polylogarithmic thresholds.** Given the Green function estimate
of Dario and Gu in dimension `d ≥ 2`, there are constants `C, C₁ > 0` such that almost surely
there are thresholds `T ≥ 1` with the following properties.
* For every `C₀` and all large `l`, `T(y) ≤ (log l)^{C₁}` for all sites `y` with
  `|y|_∞ ≤ l^{C₀}`.
* There is a Green function `g` of the infinite cluster normalized at infinity by `Γ`, for the
  conductivity `a = θκ`.
* Every such `g` satisfies `(dg)`: `|g(x, y) - Γ(|x - y|)| ≤ C |x - y|^{2 - d - 1/2}` for `x ≠ y`
  in the infinite cluster with `|x - y| ≥ T(y)`.

The thresholds are `T(y) = max (M(y), 1)` for the random scales `M(y)` of Dario and Gu with
`δ = 1/2`, and `C₁ = 2 / s` for their tail exponent `s`. -/
theorem ae_hasGreenAsymptotics (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hgreen : GreenFunctionEstimate d p κ) :
    ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧ ∀ᵐ ω ∂(percolation d p),
      ∃ T : Site d → ℝ, (∀ y, 1 ≤ T y) ∧
        (∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
          (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → T y ≤ Real.log l ^ C₁) ∧
        (∃ g, IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g) ∧
        ∀ g, IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
          HasGreenAsymptotics d (homogenizedConductivity d p κ) C ω g T := by
  obtain ⟨C, s, hC, hs, hy⟩ := hgreen (1 / 2) (by norm_num)
  choose M K _ hMtail _ hae using hy
  refine ⟨C, 2 / s, hC, by positivity, ?_⟩
  filter_upwards [ae_all_iff.2 hae, ae_forall_eventually_le_log_rpow hC hs hMtail]
    with ω hω hpoly
  choose! gDG hgDG using hω
  set a := homogenizedConductivity d p κ
  set T : Site d → ℝ := fun y => max (M y ω) 1
  set g : Site d → Site d → ℝ := fun x y => gDG y x - (if d = 2 then K y ω else 0)
  -- The estimate of Dario and Gu is `(dg)` for `g`.
  have hasym : HasGreenAsymptotics d a C ω g T := by
    intro y hy x hx hxy hTxy
    have hr : 0 < dist (toEuclidean x) (toEuclidean y) :=
      lt_of_lt_of_le one_pos ((le_max_right _ _).trans hTxy)
    have hbound := (hgDG y hy).2.2 x hx hxy ((le_max_left _ _).trans hTxy)
    rw [div_rpow_mul_ite_eq hr, homogenizedGreen_eq_fundamentalSolution, ← dist_eq_norm,
      sub_right_comm] at hbound
    exact hbound
  have hlap : ∀ y ∈ infiniteCluster ω, ∀ x ∈ infiniteCluster ω,
      laplacian ω (fun z => g z y) x = if x = y then 1 else 0 := by
    intro y hy x hx
    rw [laplacian_sub_apply, laplacian_const, sub_zero]
    exact (hgDG y hy).1.1 x hx
  have hnorm : IsNormalizedGreenFunction d a ω g := hasym.isNormalizedGreenFunction hd hlap
  refine ⟨T, fun y => le_max_right _ _, fun C₀ => ?_, ⟨g, hnorm⟩,
    fun g' hg' => hasym.of_isNormalizedGreenFunction hnorm hg'⟩
  have hlog : ∀ᶠ l : ℕ in atTop, 1 ≤ Real.log l :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hpoly C₀, hlog] with l hl hl1 y hy
  exact max_le (hl y hy) (Real.one_le_rpow hl1 (by positivity))

end SandpileBall
