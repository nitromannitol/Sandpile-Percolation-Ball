import SandpilePercolationBall.Lifts.LiftBallSup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entire harmonic functions from local approximations

Section 2.1 of the proof (harmonic polynomials from the Green estimate) produces functions
harmonic on the whole infinite cluster `V` out of functions which are only harmonic on balls, by
summing dyadic corrections. Fix a center `z` and a smallest scale `T₀ ≥ 1`, and measure functions
by `N_s(h) = sup_{V ∩ B_s(z)} |h|` (`ballSup`). Let `ν < δ < 1`. The input is

* a space `S` of functions harmonic on `V` with growth of degree `j`, that is
  `N_r(Q) ≤ K_d (r / t)^j N_t(Q)` for `Q ∈ S` and `T₀ ≤ t ≤ r`, which approximates harmonic
  functions (property `(ad)`): every `h` harmonic on `V ∩ B_s(z)`, `s ≥ T₀`, has some `Q ∈ S`
  with `N_r(h - Q) ≤ K_a (r / s)^{j+1-ν} N_s(h)` for `T₀ ≤ r ≤ s`;
* local approximations `G_s` (`s ≥ T₀`) of a target `p`, harmonic on `V ∩ B_{2s}(z)` with
  `N_s(G_s - p) ≤ A s^{j+1-δ}`.

Write `e = j + 1 - δ` and `s_i = 2^i T₀`. The difference `D_i = G_{s_{i+1}} - G_{s_i}` is
harmonic on `V ∩ B_{s_i}(z)` with `N_{s_i}(D_i) ≤ (2^e + 1) A s_i^e`; let `Q_i ∈ S` approximate it
by `(ad)`. Then:

* for `T₀ ≤ r ≤ s_i`, `N_r(D_i - Q_i) ≤ K_a (2^e + 1) A r^{j+1-ν} s_i^{ν-δ}`, a geometric
  sequence of ratio `2^{ν-δ} < 1`, so that `F = G_{T₀} + ∑_i (D_i - Q_i)` converges on `V`;
* the partial sums are `G_{s_n} - ∑_{i<n} Q_i`, harmonic on `V ∩ B_{2 s_n}(z)`, so that `F` is
  harmonic on `V` (`laplacian_eq_zero_of_tendsto`);
* for `T₀ ≤ s_i ≤ r`, `N_r(Q_i) ≤ K_d (1 + K_a) (2^e + 1) A r^j s_i^{1-δ}`, a geometric sequence
  of ratio `2^{1-δ} > 1`.

At a radius `r ≥ T₀`, splitting the series at the first scale `s_n ≥ r`, so that `s_n ≤ 2 r`,
writes `F - p = (G_{s_n} - p) - ∑_{i<n} Q_i + ∑_{i≥n} (D_i - Q_i)` on `V`. The three terms are
bounded by `2^e A r^e`, by the last term of the increasing geometric sum, and by the first term of
the decreasing one, which gives `N_r(F - p) ≤ C A r^e`.

## Main results

* `exists_harmonic_ballSup_sub_le_of_local`: the function `F`, harmonic on `V` with
  `N_r(F - p) ≤ C A r^{j+1-δ}` for `r ≥ T₀`.
-/

open Filter Topology Finset

namespace SandpileBall

/-! ### Scalar estimates -/

/-- `(2^i T)^γ = (2^γ)^i T^γ`. -/
private lemma rpow_two_pow_mul (i : ℕ) {T : ℝ} (hT : 0 ≤ T) (γ : ℝ) :
    ((2 : ℝ) ^ i * T) ^ γ = ((2 : ℝ) ^ γ) ^ i * T ^ γ := by
  rw [Real.mul_rpow (by positivity) hT, Real.rpow_pow_comm zero_le_two]

/-- `(r / t)^α t^e = r^α t^(e - α)`. -/
private lemma div_rpow_mul_rpow {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (α e : ℝ) :
    (r / t) ^ α * t ^ e = r ^ α * t ^ (e - α) := by
  rw [Real.div_rpow hr ht.le, Real.rpow_sub ht]
  ring

/-- `(r / t)^j t^e = r^j t^(e - j)`. -/
private lemma div_pow_mul_rpow {r t : ℝ} (ht : 0 < t) (j : ℕ) (e : ℝ) :
    (r / t) ^ j * t ^ e = r ^ j * t ^ (e - j) := by
  rw [div_pow, Real.rpow_sub ht, Real.rpow_natCast]
  ring

/-- `r^α r^(e - α) = r^e`. -/
private lemma rpow_mul_rpow_sub {r : ℝ} (hr : 0 < r) (α e : ℝ) :
    r ^ α * r ^ (e - α) = r ^ e := by
  rw [← Real.rpow_add hr]
  congr 1
  ring

/-- A geometric sum of ratio `ρ > 1` is at most `ρ^n / (ρ - 1)`. -/
private lemma geom_sum_le_div {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) :
    ∑ i ∈ range n, ρ ^ i ≤ ρ ^ n / (ρ - 1) := by
  rw [le_div_iff₀ (sub_pos.2 hρ), geom_sum_mul]
  linarith

/-- Every radius `r ≥ T > 0` lies below a dyadic scale `2^n T ≤ 2 r` such that all the smaller
dyadic scales are at most `r`. -/
private lemma exists_dyadic_scale {T r : ℝ} (hT : 0 < T) (hTr : T ≤ r) :
    ∃ n : ℕ, r ≤ 2 ^ n * T ∧ 2 ^ n * T ≤ 2 * r ∧ ∀ i < n, 2 ^ i * T ≤ r := by
  classical
  have hex : ∃ n : ℕ, r ≤ 2 ^ n * T := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / T) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, ((div_lt_iff₀ hT).1 hn).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_,
    fun i hi => (not_le.1 (Nat.find_min hex hi)).le⟩
  cases hn : Nat.find hex with
  | zero => rw [pow_zero, one_mul]; linarith
  | succ m =>
    have hm : ¬r ≤ 2 ^ m * T := Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self m)
    rw [pow_succ, mul_comm ((2 : ℝ) ^ m) 2, mul_assoc]
    linarith [not_le.1 hm]

/-! ### The dyadic construction -/

/-- **Entire harmonic functions from local approximations by dyadic corrections.** Let
`ν < δ < 1` and `T₀ ≥ 1`. Let `S` be a space of functions harmonic on the infinite cluster
`V` with growth of degree `j`, `N_r(Q) ≤ K_d (r / t)^j N_t(Q)` for `Q ∈ S` and `T₀ ≤ t ≤ r`, and
with the approximation property `(ad)` with exponent `j + 1 - ν`: every `h` harmonic on
`V ∩ B_s(z)`, `s ≥ T₀`, has some `Q ∈ S` with `N_r(h - Q) ≤ K_a (r / s)^{j+1-ν} N_s(h)` for
`T₀ ≤ r ≤ s`. Let `G_s`, for `s ≥ T₀`, be harmonic on `V ∩ B_{2s}(z)` and within
`A s^{j+1-δ}` of a target `p` on `V ∩ B_s(z)`. Then the corrected dyadic approximants
`G_{2^n T₀} - ∑_{i<n} Q_i`, where `Q_i ∈ S` approximates `G_{2^{i+1} T₀} - G_{2^i T₀}` by `(ad)`,
converge on `V` to a function `F` harmonic on `V` with `N_r(F - p) ≤ C A r^{j+1-δ}` for every
`r ≥ T₀`. The constant `C` only depends on `j`, `ν`, `δ`, `K_d` and `K_a`. -/
theorem exists_harmonic_ballSup_sub_le_of_local {d : ℕ} (j : ℕ) {ν δ Kd Ka : ℝ}
    (hνδ : ν < δ) (hδ : δ < 1) (hKd : 0 ≤ Kd) (hKa : 0 ≤ Ka) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config d) (z : Site d) (T₀ A : ℝ) (S : Submodule ℝ (Site d → ℝ))
      (p : Site d → ℝ) (G : ℝ → Site d → ℝ), 1 ≤ T₀ → 0 ≤ A →
      (∀ Q ∈ S, ∀ x ∈ infiniteCluster ω, laplacian ω Q x = 0) →
      (∀ Q ∈ S, ∀ t r, T₀ ≤ t → t ≤ r →
        ballSup ω z r Q ≤ Kd * (r / t) ^ j * ballSup ω z t Q) →
      (∀ s, T₀ ≤ s → ∀ h : Site d → ℝ, (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
        ∃ Q ∈ S, ∀ r, T₀ ≤ r → r ≤ s →
          ballSup ω z r (h - Q) ≤ Ka * (r / s) ^ ((j : ℝ) + 1 - ν) * ballSup ω z s h) →
      (∀ s, T₀ ≤ s → ∀ x ∈ clusterBall ω z (2 * s), laplacian ω (G s) x = 0) →
      (∀ s, T₀ ≤ s → ballSup ω z s (G s - p) ≤ A * s ^ ((j : ℝ) + 1 - δ)) →
      ∃ F : Site d → ℝ, (∀ x ∈ infiniteCluster ω, laplacian ω F x = 0) ∧
        ∀ r, T₀ ≤ r → ballSup ω z r (F - p) ≤ C * A * r ^ ((j : ℝ) + 1 - δ) := by
  classical
  -- The exponents `e = j + 1 - δ` and `α = j + 1 - ν`, and the ratios `ρ = 2^(e - j) > 1` and
  -- `q = 2^(e - α) < 1` of the two geometric series.
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (j : ℝ) + 1 - δ := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (j : ℝ) + 1 - ν := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 ^ (e - j) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ (e - α) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hej : 0 ≤ e - j := by rw [he]; linarith
  have heα : e - α ≤ 0 := by rw [he, hα]; linarith
  have hρ1 : 1 < ρ := by rw [hρ]; exact Real.one_lt_rpow one_lt_two (by rw [he]; linarith)
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg zero_le_two _
  have hq1 : q < 1 := by
    rw [hq]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by rw [he, hα]; linarith)
  have h2e : (0 : ℝ) ≤ 2 ^ e := Real.rpow_nonneg zero_le_two e
  have hB : (0 : ℝ) ≤ 2 ^ e + 1 := by linarith
  have hKa1 : 0 ≤ 1 + Ka := by linarith
  have hc₁ : 0 ≤ ρ / (ρ - 1) := div_nonneg (by linarith) (by linarith)
  have hc₂ : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
  have hC : 0 ≤ 2 ^ e + Kd * (1 + Ka) * (2 ^ e + 1) * (ρ / (ρ - 1)) +
      Ka * (2 ^ e + 1) * (1 - q)⁻¹ :=
    add_nonneg (add_nonneg h2e (mul_nonneg (mul_nonneg (mul_nonneg hKd hKa1) hB) hc₁))
      (mul_nonneg (mul_nonneg hKa hB) hc₂)
  refine ⟨_, hC, ?_⟩
  intro ω z T₀ A S p G hT₀ hA hSharm hSdoub had hGharm hGp
  rw [← hα] at had
  rw [← he] at hGp ⊢
  have hT₀pos : 0 < T₀ := by linarith
  -- The dyadic scales `s i = 2^i T₀`.
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ i, s i = 2 ^ i * T₀ := ⟨fun i => 2 ^ i * T₀, fun _ => rfl⟩
  have hs_pos : ∀ i, 0 < s i := fun i => by rw [hs]; positivity
  have hs_ge : ∀ i, T₀ ≤ s i := fun i => by
    rw [hs]; exact le_mul_of_one_le_left hT₀pos.le (one_le_pow₀ one_le_two)
  have hs_add : ∀ i m, s (i + m) = 2 ^ i * s m := fun i m => by rw [hs, hs, pow_add, mul_assoc]
  have hs_succ : ∀ i, s (i + 1) = 2 * s i := fun i => by rw [add_comm, hs_add, pow_one]
  have hs_mono : ∀ m n, m ≤ n → s m ≤ s n := fun m n hmn => by
    rw [hs, hs]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hmn) hT₀pos.le
  have hscale : ∀ r, T₀ ≤ r → ∃ n, r ≤ s n ∧ s n ≤ 2 * r ∧ ∀ i < n, s i ≤ r := fun r hr => by
    simpa only [hs] using exists_dyadic_scale hT₀pos hr
  have hball : ∀ x ∈ infiniteCluster ω, ∃ r, T₀ ≤ r ∧ x ∈ clusterBall ω z r := fun x hxV =>
    ⟨max T₀ (dist (toEuclidean x) (toEuclidean z) + 1), le_max_left _ _,
      mem_clusterBall.2 ⟨hxV, (lt_add_one _).trans_le (le_max_right _ _)⟩⟩
  -- The differences `D i = G_{s_{i+1}} - G_{s_i}` and their approximations `Q i ∈ S`.
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Site d → ℝ, ∀ i, D i = G (s (i + 1)) - G (s i) :=
    ⟨fun i => G (s (i + 1)) - G (s i), fun _ => rfl⟩
  have hD_harm : ∀ i, ∀ x ∈ clusterBall ω z (s i), laplacian ω (D i) x = 0 := by
    intro i x hx
    rw [hD, show G (s (i + 1)) - G (s i) = fun y => G (s (i + 1)) y - G (s i) y from rfl,
      laplacian_sub_apply,
      hGharm _ (hs_ge _) x (clusterBall_mono z (by rw [hs_succ]; linarith [hs_pos i]) hx),
      hGharm _ (hs_ge _) x (clusterBall_mono z (by linarith [hs_pos i]) hx), sub_zero]
  have hD_bound : ∀ i, ballSup ω z (s i) (D i) ≤ A * (2 ^ e + 1) * s i ^ e := by
    intro i
    have h₁ : ballSup ω z (s i) (G (s (i + 1)) - p) ≤ A * (2 ^ e * s i ^ e) :=
      calc ballSup ω z (s i) (G (s (i + 1)) - p)
          ≤ ballSup ω z (s (i + 1)) (G (s (i + 1)) - p) :=
            ballSup_mono (by rw [hs_succ]; linarith [hs_pos i])
        _ ≤ A * s (i + 1) ^ e := hGp _ (hs_ge _)
        _ = A * (2 ^ e * s i ^ e) := by rw [hs_succ, Real.mul_rpow zero_le_two (hs_pos i).le]
    have h₂ : ballSup ω z (s i) (p - G (s i)) ≤ A * s i ^ e := by
      rw [ballSup_sub_comm]; exact hGp _ (hs_ge i)
    rw [hD]
    calc ballSup ω z (s i) (G (s (i + 1)) - G (s i))
        ≤ ballSup ω z (s i) (G (s (i + 1)) - p) + ballSup ω z (s i) (p - G (s i)) :=
          ballSup_sub_le_add
      _ ≤ A * (2 ^ e * s i ^ e) + A * s i ^ e := add_le_add h₁ h₂
      _ = A * (2 ^ e + 1) * s i ^ e := by ring
  choose Q hQS hQ using fun i => had (s i) (hs_ge i) (D i) (hD_harm i)
  -- The corrections `D i - Q i` decay geometrically on `V ∩ B_r(z)` once `s i ≥ r`.
  have hK₁ : ∀ m r, T₀ ≤ r → r ≤ s m → ∀ x ∈ clusterBall ω z r, ∀ i,
      |(D (i + m) - Q (i + m)) x| ≤ Ka * (A * (2 ^ e + 1)) * r ^ α * s m ^ (e - α) * q ^ i := by
    intro m r hr hrm x hx i
    have hrpos : 0 < r := by linarith
    have hri : r ≤ s (i + m) := hrm.trans (hs_mono m (i + m) (Nat.le_add_left m i))
    calc |(D (i + m) - Q (i + m)) x| ≤ ballSup ω z r (D (i + m) - Q (i + m)) := abs_le_ballSup hx
      _ ≤ Ka * (r / s (i + m)) ^ α * ballSup ω z (s (i + m)) (D (i + m)) := hQ _ r hr hri
      _ ≤ Ka * (r / s (i + m)) ^ α * (A * (2 ^ e + 1) * s (i + m) ^ e) :=
        mul_le_mul_of_nonneg_left (hD_bound _)
          (mul_nonneg hKa (Real.rpow_nonneg (div_nonneg hrpos.le (hs_pos _).le) _))
      _ = Ka * (A * (2 ^ e + 1)) * ((r / s (i + m)) ^ α * s (i + m) ^ e) := by ring
      _ = Ka * (A * (2 ^ e + 1)) * r ^ α * s m ^ (e - α) * q ^ i := by
        rw [div_rpow_mul_rpow hrpos.le (hs_pos _), hs_add, rpow_two_pow_mul i (hs_pos m).le,
          ← hq]
        ring
  -- The approximations `Q i` grow like `r^j s_i^(1 - δ)` on `V ∩ B_r(z)` once `r ≥ s i`.
  have hK₂ : ∀ i r, s i ≤ r → ∀ x ∈ clusterBall ω z r,
      |Q i x| ≤ Kd * (1 + Ka) * (A * (2 ^ e + 1)) * r ^ j * T₀ ^ (e - j) * ρ ^ i := by
    intro i r hir x hx
    have hrpos : 0 < r := (hs_pos i).trans_le hir
    have hQi : ballSup ω z (s i) (Q i) ≤ (1 + Ka) * (A * (2 ^ e + 1) * s i ^ e) := by
      have h₁ := hQ i (s i) (hs_ge i) le_rfl
      rw [div_self (hs_pos i).ne', Real.one_rpow, mul_one] at h₁
      calc ballSup ω z (s i) (Q i)
          ≤ ballSup ω z (s i) (D i) + ballSup ω z (s i) (Q i - D i) := ballSup_le_add_sub
        _ = ballSup ω z (s i) (D i) + ballSup ω z (s i) (D i - Q i) := by rw [ballSup_sub_comm]
        _ ≤ (1 + Ka) * ballSup ω z (s i) (D i) := by linarith
        _ ≤ (1 + Ka) * (A * (2 ^ e + 1) * s i ^ e) :=
          mul_le_mul_of_nonneg_left (hD_bound i) hKa1
    calc |Q i x| ≤ ballSup ω z r (Q i) := abs_le_ballSup hx
      _ ≤ Kd * (r / s i) ^ j * ballSup ω z (s i) (Q i) := hSdoub _ (hQS i) _ _ (hs_ge i) hir
      _ ≤ Kd * (r / s i) ^ j * ((1 + Ka) * (A * (2 ^ e + 1) * s i ^ e)) :=
        mul_le_mul_of_nonneg_left hQi
          (mul_nonneg hKd (pow_nonneg (div_nonneg hrpos.le (hs_pos i).le) j))
      _ = Kd * (1 + Ka) * (A * (2 ^ e + 1)) * ((r / s i) ^ j * s i ^ e) := by ring
      _ = Kd * (1 + Ka) * (A * (2 ^ e + 1)) * r ^ j * T₀ ^ (e - j) * ρ ^ i := by
        rw [div_pow_mul_rpow (hs_pos i), hs, rpow_two_pow_mul i hT₀pos.le, ← hρ]
        ring
  -- The series `∑ (D i - Q i)` converges on `V`.
  have hsum : ∀ x ∈ infiniteCluster ω, Summable fun i => (D i - Q i) x := by
    intro x hxV
    obtain ⟨r, hr, hx⟩ := hball x hxV
    obtain ⟨m, hrm, -, -⟩ := hscale r hr
    refine (summable_nat_add_iff m).1 ?_
    exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
      fun i => (Real.norm_eq_abs _).trans_le (hK₁ m r hr hrm x hx i)
  obtain ⟨F, hF⟩ : ∃ F : Site d → ℝ, ∀ y, F y = G (s 0) y + ∑' i, (D i - Q i) y :=
    ⟨fun y => G (s 0) y + ∑' i, (D i - Q i) y, fun _ => rfl⟩
  -- The partial sums telescope to `G_{s_n} - ∑_{i < n} Q i`, harmonic on `V ∩ B_{2 s_n}(z)`.
  have htel : ∀ n y, G (s 0) y + ∑ i ∈ range n, (D i - Q i) y =
      G (s n) y - ∑ i ∈ range n, Q i y := by
    intro n y
    have h₁ : ∑ i ∈ range n, D i y = G (s n) y - G (s 0) y := by
      simp only [hD, Pi.sub_apply]
      exact sum_range_sub (fun i => G (s i) y) n
    simp only [Pi.sub_apply, sum_sub_distrib, h₁]
    ring
  have hharm : ∀ n, ∀ x ∈ clusterBall ω z (2 * s n),
      laplacian ω (fun y => G (s n) y - ∑ i ∈ range n, Q i y) x = 0 := by
    intro n x hx
    rw [laplacian_sub_apply, laplacian_finset_sum_apply, hGharm _ (hs_ge n) x hx,
      sum_eq_zero fun i _ => hSharm _ (hQS i) x (mem_clusterBall.1 hx).1, sub_zero]
  refine ⟨F, fun x hxV => ?_, fun r hr => ?_⟩
  · -- Harmonicity: on `V`, `F` is the limit of the partial sums, which are eventually harmonic
    -- at `x`; off `V` the approximants are taken equal to `F`.
    obtain ⟨u, hu⟩ : ∃ u : ℕ → Site d → ℝ, ∀ n y, u n y =
        if y ∈ infiniteCluster ω then G (s n) y - ∑ i ∈ range n, Q i y else F y :=
      ⟨fun n y => if y ∈ infiniteCluster ω then G (s n) y - ∑ i ∈ range n, Q i y else F y,
        fun _ _ => rfl⟩
    have hlim : ∀ y, Tendsto (fun n => u n y) atTop (𝓝 (F y)) := by
      intro y
      by_cases hy : y ∈ infiniteCluster ω
      · simp only [hu, hy, ↓reduceIte]
        have h₁ : Tendsto (fun n => G (s 0) y + ∑ i ∈ range n, (D i - Q i) y) atTop
            (𝓝 (G (s 0) y + ∑' i, (D i - Q i) y)) :=
          tendsto_const_nhds.add (hsum y hy).hasSum.tendsto_sum_nat
        rw [hF]
        exact h₁.congr fun n => htel n y
      · simp only [hu, hy, ↓reduceIte]
        exact tendsto_const_nhds
    refine laplacian_eq_zero_of_tendsto hlim ?_
    obtain ⟨r, hr, hx⟩ := hball x hxV
    obtain ⟨m, hrm, -, -⟩ := hscale r hr
    refine eventually_atTop.2 ⟨m, fun n hn => ?_⟩
    have hxn : x ∈ clusterBall ω z (2 * s n) :=
      clusterBall_mono z (hrm.trans ((hs_mono m n hn).trans (by linarith [hs_pos n]))) hx
    rw [laplacian_congr (g := fun y => G (s n) y - ∑ i ∈ range n, Q i y)
      (by simp only [hu, hxV, ↓reduceIte])
      fun y hy => by simp only [hu, mem_infiniteCluster_of_openAdj hxV hy, ↓reduceIte]]
    exact hharm n x hxn
  · -- The error bound, splitting the series at the first scale `s n ≥ r`.
    have hrpos : 0 < r := by linarith
    obtain ⟨n, hrn, hn2, hlt⟩ := hscale r hr
    refine ballSup_le (mul_nonneg (mul_nonneg hC hA) (Real.rpow_nonneg hrpos.le _))
      fun x hx => ?_
    have hxV := (mem_clusterBall.1 hx).1
    have hxn : x ∈ clusterBall ω z (s n) := clusterBall_mono z hrn hx
    have hsplit : (F - p) x = (G (s n) x - p x) - ∑ i ∈ range n, Q i x +
        ∑' i, (D (i + n) - Q (i + n)) x := by
      rw [Pi.sub_apply, hF, ← (hsum x hxV).sum_add_tsum_nat_add n, ← add_assoc, htel]
      ring
    have hb₁ : |G (s n) x - p x| ≤ A * (2 ^ e * r ^ e) :=
      calc |G (s n) x - p x| ≤ ballSup ω z (s n) (G (s n) - p) :=
            abs_le_ballSup (h := G (s n) - p) hxn
        _ ≤ A * s n ^ e := hGp _ (hs_ge n)
        _ ≤ A * (2 * r) ^ e :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hs_pos n).le hn2 he0) hA
        _ = A * (2 ^ e * r ^ e) := by rw [Real.mul_rpow zero_le_two hrpos.le]
    have hb₂ : |∑ i ∈ range n, Q i x| ≤
        Kd * (1 + Ka) * (A * (2 ^ e + 1)) * (ρ / (ρ - 1)) * r ^ e := by
      have hK : 0 ≤ Kd * (1 + Ka) * (A * (2 ^ e + 1)) * r ^ j :=
        mul_nonneg (mul_nonneg (mul_nonneg hKd hKa1) (mul_nonneg hA hB)) (pow_nonneg hrpos.le j)
      calc |∑ i ∈ range n, Q i x| ≤ ∑ i ∈ range n, |Q i x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range n, Kd * (1 + Ka) * (A * (2 ^ e + 1)) * r ^ j * T₀ ^ (e - j) * ρ ^ i :=
          sum_le_sum fun i hi => hK₂ i r (hlt i (mem_range.1 hi)) x hx
        _ = Kd * (1 + Ka) * (A * (2 ^ e + 1)) * r ^ j * T₀ ^ (e - j) *
            ∑ i ∈ range n, ρ ^ i := by rw [mul_sum]
        _ ≤ Kd * (1 + Ka) * (A * (2 ^ e + 1)) * r ^ j * T₀ ^ (e - j) * (ρ ^ n / (ρ - 1)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_div hρ1 n)
            (mul_nonneg hK (Real.rpow_nonneg hT₀pos.le _))
        _ = Kd * (1 + Ka) * (A * (2 ^ e + 1)) * r ^ j * (ρ - 1)⁻¹ * s n ^ (e - j) := by
          rw [hs n, rpow_two_pow_mul n hT₀pos.le, ← hρ]
          ring
        _ ≤ Kd * (1 + Ka) * (A * (2 ^ e + 1)) * r ^ j * (ρ - 1)⁻¹ * (2 * r) ^ (e - j) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hs_pos n).le hn2 hej)
            (mul_nonneg hK (inv_nonneg.2 (by linarith)))
        _ = Kd * (1 + Ka) * (A * (2 ^ e + 1)) * (ρ / (ρ - 1)) * (r ^ j * r ^ (e - j)) := by
          rw [Real.mul_rpow zero_le_two hrpos.le, ← hρ]
          ring
        _ = Kd * (1 + Ka) * (A * (2 ^ e + 1)) * (ρ / (ρ - 1)) * r ^ e := by
          rw [← Real.rpow_natCast, rpow_mul_rpow_sub hrpos]
    have hb₃ : |∑' i, (D (i + n) - Q (i + n)) x| ≤
        Ka * (A * (2 ^ e + 1)) * (1 - q)⁻¹ * r ^ e := by
      have hK : 0 ≤ Ka * (A * (2 ^ e + 1)) * r ^ α :=
        mul_nonneg (mul_nonneg hKa (mul_nonneg hA hB)) (Real.rpow_nonneg hrpos.le _)
      have h₁ := tsum_of_norm_bounded
        ((hasSum_geometric_of_lt_one hq0 hq1).mul_left
          (Ka * (A * (2 ^ e + 1)) * r ^ α * s n ^ (e - α)))
        fun i => (Real.norm_eq_abs _).trans_le (hK₁ n r hr hrn x hx i)
      rw [Real.norm_eq_abs] at h₁
      calc |∑' i, (D (i + n) - Q (i + n)) x|
          ≤ Ka * (A * (2 ^ e + 1)) * r ^ α * s n ^ (e - α) * (1 - q)⁻¹ := h₁
        _ ≤ Ka * (A * (2 ^ e + 1)) * r ^ α * r ^ (e - α) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hrpos hrn heα) hK) hc₂
        _ = Ka * (A * (2 ^ e + 1)) * (1 - q)⁻¹ * (r ^ α * r ^ (e - α)) := by ring
        _ = Ka * (A * (2 ^ e + 1)) * (1 - q)⁻¹ * r ^ e := by rw [rpow_mul_rpow_sub hrpos]
    rw [hsplit]
    calc |G (s n) x - p x - ∑ i ∈ range n, Q i x + ∑' i, (D (i + n) - Q (i + n)) x|
        ≤ |G (s n) x - p x| + |∑ i ∈ range n, Q i x| +
            |∑' i, (D (i + n) - Q (i + n)) x| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ A * (2 ^ e * r ^ e) + Kd * (1 + Ka) * (A * (2 ^ e + 1)) * (ρ / (ρ - 1)) * r ^ e +
            Ka * (A * (2 ^ e + 1)) * (1 - q)⁻¹ * r ^ e :=
          add_le_add (add_le_add hb₁ hb₂) hb₃
      _ = (2 ^ e + Kd * (1 + Ka) * (2 ^ e + 1) * (ρ / (ρ - 1)) +
            Ka * (2 ^ e + 1) * (1 - q)⁻¹) * A * r ^ e := by ring

end SandpileBall
