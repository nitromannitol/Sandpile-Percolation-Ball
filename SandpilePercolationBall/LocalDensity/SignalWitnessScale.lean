import SandpilePercolationBall.LocalDensity.SignalWitnessLayer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The signal witness in a passing layer at scale `D`

Let `V = infiniteCluster ω`, `u` the potential of a neutral charge carried by `V ∩ Q_r(z)`, and
`M(s) = sup_{V ∖ Q_s(z)} |u|`. Consider a layer at scale `D ≥ 1` with radii `r < t ≤ b ≤ 2 D`,
the shell at `t`, satisfying the passing condition `(pass)`: `M(b) ≥ D^{-J} M(r)`, with
`M(b) > 0`.

* *Budget of moves.* The drop of the starting edge near the shell is at least `M(b) / K` with
  `K = (2 (t + 2 (P + 1)) + 1)^d ≤ (5 D)^d`, and drops outside `Q_r(z)` are at most `2 M(r)`.
  Since `2 · 5^d · D^{d + J} < 2^n` for `n = 3 d + 1 + (⌊log₂ D⌋ + 1)(d + J) = O(log D)`
  (`signalMoves`), the passing condition gives `2 K M(r) < 2^n M(b)`, so the doubling search
  stops after fewer than `n` moves.
* *The witness.* The final edge `(x_*, y_*)` carries `Δ = |u x_* - u y_*| ≥ 5^{-d} D^{-d} M(b)`,
  `Q_ρ(x_*)` lies in `Q_b(z) ∖ Q_r(z)` and `L u = 0` there, every open bond of `V` with an
  endpoint in `Q_ρ(x_*)` has drop at most `2 Δ`, and drops along open paths of length `B` in
  `Q_ρ(x_*)` are at most `2 B Δ`. With `W = 2^{⌊log₂ Δ⌋}`: `0 < W ≤ Δ < 2 W`, and for
  `P_D ≥ 4`, `Δ ≥ W / P_D` and the drops near `x_*` are at most `P_D W`. Moreover
  `W > Δ / 2 ≥ M(r) / (2 · 5^d · D^{d + J})`.
* *Room in the layer.* The search needs `r + 2 (P + 1) + ρ n + 1 < t` and
  `t + 2 (P + 1) + ρ n ≤ b`. For the layer `(a, b]`, `r = ⌊(a + b) / 2⌋`,
  `t = a + ⌊3 (b - a) / 4⌋`, `ρ = ⌈4 D^{0.84}⌉`, this holds when the width is at least
  `4 (2 (P + 1) + ρ n + 1) + 8`. For widths `b - a ≥ c₀ D / log D` and `P ≤ (log D)^{C₁}` this
  holds for all large `D`, since `(log D)^{C} D^{0.84} = o(D)`.

## Main definitions

* `signalMoves d J D = 3 d + 1 + (⌊log₂ D⌋ + 1)(d + J)`: the budget of moves.

## Main statements

* `two_mul_five_pow_mul_pow_lt_two_pow_signalMoves`: `2 · 5^d · D^{d + J} < 2^n`.
* `exists_signal_witness_of_pass`: the signal witness in a passing layer.
* `eventually_mul_log_lt`, `eventually_layer_width`: the room in the layer for large `D`.
-/

open Filter Topology Asymptotics

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### The budget of moves -/

/-- The budget of moves of the doubling search at scale `D`:
`3 d + 1 + (⌊log₂ D⌋ + 1)(d + J)`. -/
def signalMoves (d J D : ℕ) : ℕ := 3 * d + 1 + (Nat.log 2 D + 1) * (d + J)

/-- `2 · 5^d · D^{d + J} < 2^n` for `n = 3 d + 1 + (⌊log₂ D⌋ + 1)(d + J)`, when `d + J ≠ 0`. -/
theorem two_mul_five_pow_mul_pow_lt_two_pow_signalMoves {J : ℕ} (hdJ : d + J ≠ 0) (D : ℕ) :
    2 * 5 ^ d * D ^ (d + J) < 2 ^ signalMoves d J D := by
  have h5 : 5 ^ d ≤ 2 ^ (3 * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) d
  have hD : D ^ (d + J) < 2 ^ ((Nat.log 2 D + 1) * (d + J)) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) D) hdJ
  calc 2 * 5 ^ d * D ^ (d + J) ≤ 2 * 2 ^ (3 * d) * D ^ (d + J) := by gcongr
    _ < 2 * 2 ^ (3 * d) * 2 ^ ((Nat.log 2 D + 1) * (d + J)) :=
      mul_lt_mul_of_pos_left hD (by positivity)
    _ = 2 ^ signalMoves d J D := by
      rw [signalMoves, pow_add, pow_add, pow_one]
      ring

/-! ### The signal witness -/

variable {a C : ℝ} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **The signal witness in a passing layer.** In dimension `d ≥ 2`, let `g` be the normalized
Green function with `a > 0` satisfying `(dg)`, and `u` the potential of a neutral charge `f`
carried by a finite set `S` of sites of the infinite cluster in `Q_r(z)`: `L u = f` on the
infinite cluster and `u → 0` at infinity along it. Let `M(s) = sup_{V ∖ Q_s(z)} |u|`, assume the
infinite cluster meets `Q_t(z)` and that at every site `c` of the lattice shell
`{|c - z|_∞ = t}` only finitely many cubes of center `c` fail to be pre-good and `T(c) ≤ P`. Let
`D ≥ 1`, `b ≤ 2 D`, `n = 3 d + 1 + (⌊log₂ D⌋ + 1)(d + J)`, and assume
* `r + 2 (P + 1) + ρ n + 1 < t` and `t + 2 (P + 1) + ρ n ≤ b`;
* `M(b) > 0` and the passing condition `D^{-J} M(r) ≤ M(b)`.

Let `P_D ≥ 4`. Then there is an open bond `(x_*, y_*)` of the infinite cluster, with drop
`Δ = |u x_* - u y_*|` and dyadic rounding `W = 2^{⌊log₂ Δ⌋}`, such that
* `Q_ρ(x_*)` lies in `Q_b(z) ∖ Q_r(z)`, and `L u = 0` on the infinite cluster in `Q_ρ(x_*)`;
* `0 < W ≤ Δ < 2 W` and `W / P_D ≤ Δ`;
* every open bond of the infinite cluster with an endpoint in `Q_ρ(x_*)` has drop at most
  `P_D W`;
* if a site `x` of the infinite cluster is joined to `y` by an open path of length at most `B`
  inside `Q_ρ(x_*)`, then `|u x - u y| ≤ 2 B Δ`;
* `Δ ≥ M(b) / (5^d D^d)` and `W ≥ M(r) / (2 · 5^d · D^{d + J})`. -/
theorem exists_signal_witness_of_pass (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d}
    {D J r t b P ρ : ℕ} (hD : 1 ≤ D) (hb : b ≤ 2 * D) (hSr : ∀ x ∈ S, x ∈ latticeCube z r)
    {y₀ : Site d} (hy₀ : y₀ ∈ infiniteCluster ω) (hy₀t : y₀ ∈ latticeCube z t)
    (hT : ∀ c ∈ latticeShell z t,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P)
    (hrt : r + (2 * (P + 1) + ρ * signalMoves d J D + 1) < t)
    (htb : t + (2 * (P + 1) + ρ * signalMoves d J D) ≤ b)
    (hMb : 0 < exteriorSup ω z b u)
    (hpass : ((D : ℝ) ^ J)⁻¹ * exteriorSup ω z r u ≤ exteriorSup ω z b u)
    {PD : ℝ} (hPD : 4 ≤ PD) :
    ∃ xs ys W, OpenAdj ω xs ys ∧ xs ∈ infiniteCluster ω ∧
      (∀ y ∈ latticeCube xs ρ, y ∈ latticeCube z b ∧ y ∉ latticeCube z r) ∧
      (∀ x ∈ infiniteCluster ω, x ∈ latticeCube xs ρ → laplacian ω u x = 0) ∧
      W = dyadicFloor |u xs - u ys| ∧ 0 < W ∧ W ≤ |u xs - u ys| ∧ |u xs - u ys| < 2 * W ∧
      W / PD ≤ |u xs - u ys| ∧
      (∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω →
        (x ∈ latticeCube xs ρ ∨ y ∈ latticeCube xs ρ) → |u x - u y| ≤ PD * W) ∧
      (∀ (B : ℕ) (x y : Site d) (p : (openGraphIn ω (latticeCube xs ρ)).Walk x y),
        x ∈ infiniteCluster ω → p.length ≤ B → |u x - u y| ≤ 2 * B * |u xs - u ys|) ∧
      exteriorSup ω z b u / (5 ^ d * D ^ d) ≤ |u xs - u ys| ∧
      exteriorSup ω z r u / (2 * 5 ^ d * D ^ (d + J)) ≤ W := by
  set Mb := exteriorSup ω z b u with hMb_def
  set Mr := exteriorSup ω z r u with hMr_def
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hMr0 : 0 ≤ Mr := exteriorSup_nonneg ω z r u
  have hK : (0 : ℝ) < (2 * (t + 2 * (P + 1)) + 1 : ℝ) ^ d := by positivity
  -- `K ≤ (5 D)^d`.
  have hK5 : (2 * (t + 2 * (P + 1)) + 1 : ℝ) ^ d ≤ 5 ^ d * D ^ d := by
    rw [← mul_pow]
    have : 2 * (t + 2 * (P + 1)) + 1 ≤ 5 * D := by omega
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) d
  have hMr : Mr ≤ D ^ J * Mb := by
    rwa [inv_mul_le_iff₀ (by positivity)] at hpass
  -- The budget of moves.
  have hbud : (2 : ℝ) * 5 ^ d * D ^ (d + J) < 2 ^ signalMoves d J D := by
    exact_mod_cast two_mul_five_pow_mul_pow_lt_two_pow_signalMoves (by omega) D
  have hn : 2 * (2 * (t + 2 * (P + 1)) + 1 : ℝ) ^ d * Mr < 2 ^ signalMoves d J D * Mb := by
    calc 2 * (2 * (t + 2 * (P + 1)) + 1 : ℝ) ^ d * Mr ≤ 2 * (5 ^ d * D ^ d) * (D ^ J * Mb) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK5 (by norm_num)) hMr hMr0 (by positivity)
      _ = 2 * 5 ^ d * D ^ (d + J) * Mb := by ring
      _ < 2 ^ signalMoves d J D * Mb := mul_lt_mul_of_pos_right hbud hMb
  obtain ⟨xs, ys, hxy, hxsV, hloc, hharm, hdrop, hnear⟩ := exists_doubling_witness hd ha hg
    hasym hS hf hneutral hu hu0 hSr hy₀ hy₀t hT hrt htb hMb hn
  have hΔ : 0 < |u xs - u ys| := lt_of_lt_of_le (div_pos hMb hK) hdrop
  obtain ⟨hW, hWle, hWlt, hWP, hWbd⟩ := dyadicFloor_signal hΔ hPD
  have hdrop5 : Mb / (5 ^ d * D ^ d) ≤ |u xs - u ys| :=
    (div_le_div_of_nonneg_left hMb.le hK hK5).trans hdrop
  refine ⟨xs, ys, dyadicFloor |u xs - u ys|, hxy, hxsV, hloc, hharm, rfl, hW, hWle, hWlt, hWP,
    fun x y h hx hQ => hWbd _ (hnear x y h hx hQ), fun B x y p hx hB => ?_, hdrop5, ?_⟩
  · -- Drops along open paths in `Q_ρ(x_*)`.
    have := abs_sub_le_of_walk (by positivity : 0 ≤ 2 * |u xs - u ys|)
      (fun x y h hx hxQ => hnear x y h hx (Or.inl hxQ)) hx p hB
    linarith
  · -- `W ≥ M(r) / (2 · 5^d · D^{d + J})`.
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hdrop5
    calc Mr ≤ D ^ J * Mb := hMr
      _ ≤ D ^ J * (|u xs - u ys| * (5 ^ d * D ^ d)) :=
          mul_le_mul_of_nonneg_left hdrop5 (by positivity)
      _ ≤ D ^ J * (2 * dyadicFloor |u xs - u ys| * (5 ^ d * D ^ d)) := by gcongr
      _ = dyadicFloor |u xs - u ys| * (2 * 5 ^ d * D ^ (d + J)) := by ring

/-! ### Room in the layer for large `D` -/

/-- For constants `A, B ≥ 0`, `C₁` and `c₀ > 0`, for all large `D`: `log D ≥ 1` and
`(4 (2 ((log D)^{C₁} + 1) + (4 D^{0.84} + 1)(A + B log D) + 1) + 8) log D < c₀ D`. -/
theorem eventually_mul_log_lt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (C₁ : ℝ) {c₀ : ℝ}
    (hc₀ : 0 < c₀) :
    ∀ᶠ D : ℝ in atTop, 1 ≤ Real.log D ∧
      (4 * (2 * (Real.log D ^ C₁ + 1) + (4 * D ^ (0.84 : ℝ) + 1) * (A + B * Real.log D) + 1) +
        8) * Real.log D < c₀ * D := by
  set C' := |C₁| + 2 with hC'
  set K := 28 + 20 * (A + B) with hK_def
  have hK : 0 < K := by positivity
  -- `(log D)^{C'} D^{0.84} = o(D)`.
  have ho : (fun D : ℝ => Real.log D ^ C' * D ^ (0.84 : ℝ)) =o[atTop] fun D => D := by
    refine ((isLittleO_log_rpow_rpow_atTop C' (by norm_num : (0 : ℝ) < 0.16)).mul_isBigO
      (isBigO_refl (fun D : ℝ => D ^ (0.84 : ℝ)) atTop)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    rw [← Real.rpow_add hD]
    norm_num
  filter_upwards [ho.bound (show 0 < c₀ / (2 * K) by positivity),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1] with D hDb hL hD1
  refine ⟨hL, ?_⟩
  set L := Real.log D with hL_def
  have hD0 : 0 < D := by linarith
  have hD84 : 1 ≤ D ^ (0.84 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have hLC : 0 ≤ L ^ C' := Real.rpow_nonneg (by linarith) _
  have hE1 : L ^ C' ≤ L ^ C' * D ^ (0.84 : ℝ) := le_mul_of_one_le_right hLC hD84
  have hEb : L ^ C' * D ^ (0.84 : ℝ) ≤ c₀ / (2 * K) * D := by
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_pos hD0] at hDb
  -- Powers of `log D ≥ 1` below `(log D)^{C'}`.
  have hLC₁ : L ^ C₁ * L ≤ L ^ C' := by
    rw [← Real.rpow_add_one (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith [le_abs_self C₁])
  have hL1 : L ≤ L ^ C' := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ C' := Real.rpow_le_rpow_of_exponent_le hL (by linarith [abs_nonneg C₁])
  have hL2 : L ^ 2 ≤ L ^ C' := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith [abs_nonneg C₁])
  have hAL : A * L + B * L ^ 2 ≤ (A + B) * L ^ C' := by
    have h₁ := mul_le_mul_of_nonneg_left hL1 hA
    have h₂ := mul_le_mul_of_nonneg_left hL2 hB
    linarith
  have hprod : (4 * D ^ (0.84 : ℝ) + 1) * (A * L + B * L ^ 2) ≤
      5 * (A + B) * (L ^ C' * D ^ (0.84 : ℝ)) := by
    calc (4 * D ^ (0.84 : ℝ) + 1) * (A * L + B * L ^ 2) ≤
          (5 * D ^ (0.84 : ℝ)) * ((A + B) * L ^ C') :=
          mul_le_mul (by linarith) hAL (by positivity) (by positivity)
      _ = 5 * (A + B) * (L ^ C' * D ^ (0.84 : ℝ)) := by ring
  have hKE : K * (L ^ C' * D ^ (0.84 : ℝ)) ≤ c₀ * D / 2 := by
    calc K * (L ^ C' * D ^ (0.84 : ℝ)) ≤ K * (c₀ / (2 * K) * D) :=
          mul_le_mul_of_nonneg_left hEb hK.le
      _ = c₀ * D / 2 := by field_simp
  have hc₀D : 0 < c₀ * D := mul_pos hc₀ hD0
  calc (4 * (2 * (L ^ C₁ + 1) + (4 * D ^ (0.84 : ℝ) + 1) * (A + B * L) + 1) + 8) * L =
        8 * (L ^ C₁ * L) + 20 * L + 4 * ((4 * D ^ (0.84 : ℝ) + 1) * (A * L + B * L ^ 2)) := by
        ring
    _ ≤ K * (L ^ C' * D ^ (0.84 : ℝ)) := by
        rw [hK_def]
        nlinarith
    _ < c₀ * D := by linarith

/-- **Room in the layer for large `D`.** Let `c₀ > 0` and `C₁` be constants. For all large `D`,
every layer `(a, b]` of width `b - a ≥ c₀ D / log D` and every `P ≤ (log D)^{C₁}` leave room for
the doubling search with `ρ = ⌈4 D^{0.84}⌉` and `n = 3 d + 1 + (⌊log₂ D⌋ + 1)(d + J)` moves about
the shell at `t = a + ⌊3 (b - a) / 4⌋`: with `r = ⌊(a + b) / 2⌋`,
`r + 2 (P + 1) + ρ n + 1 < t` and `t + 2 (P + 1) + ρ n ≤ b`. -/
theorem eventually_layer_width (d J : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) (C₁ : ℝ) :
    ∀ᶠ D : ℕ in atTop, ∀ a b P : ℕ, c₀ * D / Real.log D ≤ ((b - a : ℕ) : ℝ) →
      (P : ℝ) ≤ Real.log D ^ C₁ →
      (a + b) / 2 + (2 * (P + 1) + ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ * signalMoves d J D + 1) <
          a + 3 * (b - a) / 4 ∧
        a + 3 * (b - a) / 4 + (2 * (P + 1) + ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ * signalMoves d J D) ≤
          b := by
  have hreal := eventually_mul_log_lt (A := 4 * d + J + 1) (B := 2 * (d + J)) (by positivity)
    (by positivity) C₁ hc₀
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hreal] with D hDreal a b P hw hP
  obtain ⟨hL, hlt⟩ := hDreal
  set L := Real.log D with hL_def
  set ρ := ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ with hρ_def
  set n := signalMoves d J D with hn_def
  have hD0 : (0 : ℝ) < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · simp [hL_def, h] at hL
      linarith
    · exact_mod_cast h
  have hL0 : 0 < L := by linarith
  -- `ρ ≤ 4 D^{0.84} + 1` and `n ≤ (4 d + J + 1) + 2 (d + J) log D`.
  have hρ : (ρ : ℝ) ≤ 4 * (D : ℝ) ^ (0.84 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hnlog : (Nat.log 2 D : ℝ) ≤ 2 * L := by
    have h₁ := Real.natLog_le_logb D 2
    rw [Nat.cast_ofNat, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num)), ← hL_def] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (Nat.log 2 D) : (0 : ℝ) ≤ _)
    linarith
  have hn : (n : ℝ) ≤ (4 * d + J + 1 : ℝ) + 2 * (d + J) * L := by
    simp only [hn_def, signalMoves]
    push_cast
    have : (0 : ℝ) ≤ d + J := by positivity
    nlinarith
  have hρn : (ρ : ℝ) * n ≤ (4 * (D : ℝ) ^ (0.84 : ℝ) + 1) * ((4 * d + J + 1 : ℝ) +
      2 * (d + J) * L) := mul_le_mul hρ hn (Nat.cast_nonneg _) (by positivity)
  -- The width exceeds `4 (2 (P + 1) + ρ n + 1) + 8`.
  have hwidth : 4 * (2 * (P + 1) + ρ * n + 1) + 8 < b - a := by
    have h₁ : (4 * (2 * (P + 1) + ρ * n + 1) + 8 : ℝ) < c₀ * D / L := by
      rw [lt_div_iff₀ hL0]
      calc (4 * (2 * (P + 1) + ρ * n + 1) + 8 : ℝ) * L ≤
            (4 * (2 * (L ^ C₁ + 1) + (4 * (D : ℝ) ^ (0.84 : ℝ) + 1) *
              ((4 * d + J + 1 : ℝ) + 2 * (d + J) * L) + 1) + 8) * L := by
            gcongr
        _ < c₀ * D := hlt
    exact_mod_cast h₁.trans_le hw
  constructor <;> omega

end SandpileBall
