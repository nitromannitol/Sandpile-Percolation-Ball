import SandpilePercolationBall.LocalDensity.FluxChoices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Choices along the heavy path in the source's parameters

At scale `D`, a layer `(n, b]` of the radii from `D` to `2D` has width `b - n ≥ c₁ D / log D`,
and pieces are cut at displacement `t = ⌈D^γ⌉`. The bounds of `exists_fluxChoices` then read as
follows, for `D` large depending on `d, γ, β₀, c₁`.

* *Count.* With `S = ⌊(b - n) / 16⌋ ≥ (b - n - 15) / 16`, `t + 1 ≤ D^γ + 2` and
  `κ = 1/10 - γ > 0`, write `D = D^{9/10} D^γ D^κ`. Since `log D = o(D^κ)`, eventually
  `111 log D ≤ c₁ D^κ`, so that `S ≥ (111 D^{9/10 + γ} - 15) / 16 ≥ 6 D^{9/10 + γ}
  ≥ (D^{9/10} + 1)(t + 1)`, and `⌊S / (t + 1)⌋ ≥ D^{9/10}`. This needs `γ < 1/10`.
* *Current.* For `b ≤ 2D`, `8 d (2 b + 1)^{2d} ≤ 8 d 5^{2d} D^{2d} ≤ D^{3d}` once
  `D ≥ 8 d 5^{2d}`, so `A / (8 d (2 b + 1)^{2d}) ≥ D^{-3d} A`.
* *Lift drop.* With `v = D^γ ≤ t ≤ 2 v`, `2 (2t + 3)^d ≤ 2 · 5^d t^d ≤ 10^d v^{d-1} t`, so
  `t / (2 (2t + 3)^d) ≥ 10^{-d} D^{-γ (d - 1)} ≥ D^{-β₀}` once `D^{β₀ - γ (d - 1)} ≥ 10^d`. This
  needs the exponent relation `γ (d - 1) < β₀`.

## Main statements

* `eventually_rpow_le_floor_fluxCount`, `eventually_one_div_pow_le_fluxCurrent`,
  `eventually_rpow_neg_le_fluxLift`: the three numeric bounds.
* `eventually_exists_fluxChoices`: at least `D^{9/10}` distinct open bonds of the infinite cluster
  well inside the first half-layer, with `|D_e w| ≥ D^{-3d} A`, `|ξ_e| ≥ D^{-β₀}` and a bypass.
-/

open Filter Topology Finset Asymptotics

namespace SandpileBall

variable {d : ℕ}

/-! ### Numeric cores -/

/-- Numeric core of the count: if `D = X Y Z` with `X, Y ≥ 1`, `111 ℓ ≤ c₁ Z`,
`c₁ D / ℓ ≤ W ≤ 16 S + 15` and `0 < t ≤ Y + 2`, then `X + 1 ≤ S / t`. -/
private theorem add_one_le_div_of_log_le {c₁ D X Y Z ℓ W S t : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hD : D = X * Y * Z) (hℓ : 0 < ℓ) (hlog : 111 * ℓ ≤ c₁ * Z) (hW : c₁ * D / ℓ ≤ W)
    (hS : W ≤ 16 * S + 15) (ht : 0 < t) (ht' : t ≤ Y + 2) : X + 1 ≤ S / t := by
  have hXY : 1 ≤ X * Y := one_le_mul_of_one_le_of_one_le hX hY
  have hXXY : X ≤ X * Y := le_mul_of_one_le_right (by linarith) hY
  have hYXY : Y ≤ X * Y := le_mul_of_one_le_left (by linarith) hX
  have h₁ : 111 * (X * Y) ≤ c₁ * D / ℓ := by
    rw [le_div_iff₀ hℓ, hD]
    calc 111 * (X * Y) * ℓ = X * Y * (111 * ℓ) := by ring
      _ ≤ X * Y * (c₁ * Z) := mul_le_mul_of_nonneg_left hlog (by linarith)
      _ = c₁ * (X * Y * Z) := by ring
  have h₂ : (X + 1) * t ≤ (X + 1) * (Y + 2) := mul_le_mul_of_nonneg_left ht' (by linarith)
  have h₃ : (X + 1) * (Y + 2) = X * Y + 2 * X + Y + 2 := by ring
  rw [le_div_iff₀ ht]
  linarith

/-- Numeric core of the lift drop: if `1 ≤ t ≤ 2 v` and `10^{k+1} v^k ≤ K`, then
`1 / K ≤ t / (2 (2t + 3)^{k+1})`. -/
private theorem one_div_le_div_of_pow_le {k : ℕ} {t v K : ℝ} (ht : 1 ≤ t) (htv : t ≤ 2 * v)
    (hK : 10 ^ (k + 1) * v ^ k ≤ K) (hK0 : 0 < K) :
    1 / K ≤ t / (2 * (2 * t + 3) ^ (k + 1)) := by
  rw [div_le_div_iff₀ hK0 (by positivity), one_mul]
  have h₁ : (2 * t + 3) ^ (k + 1) ≤ (5 * t) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ : t ^ k ≤ (2 * v) ^ k := pow_le_pow_left₀ (by linarith) htv _
  calc 2 * (2 * t + 3) ^ (k + 1) ≤ 2 * (5 * t) ^ (k + 1) := by gcongr
    _ = 2 * 5 ^ (k + 1) * t ^ k * t := by rw [mul_pow, pow_succ t]; ring
    _ ≤ 2 * 5 ^ (k + 1) * (2 * v) ^ k * t := by gcongr
    _ = 10 ^ (k + 1) * v ^ k * t := by
        rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_pow, mul_pow, pow_succ (2 : ℝ)]
        ring
    _ ≤ K * t := by gcongr
    _ = t * K := mul_comm _ _

/-! ### The three bounds -/

/-- **The count.** For `0 < γ < 1/10` and `c₁ > 0`, for `D` large, every width
`W ≥ c₁ D / log D` gives `⌊⌊W / 16⌋ / (⌈D^γ⌉ + 1)⌋ ≥ D^{9/10}`. -/
theorem eventually_rpow_le_floor_fluxCount {γ c₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 10)
    (hc₁ : 0 < c₁) :
    ∀ᶠ D : ℝ in atTop, ∀ W : ℕ, c₁ * D / Real.log D ≤ W →
      D ^ (9 / 10 : ℝ) ≤ (⌊((W / 16 : ℕ) : ℝ) / (⌈D ^ γ⌉₊ + 1)⌋₊ : ℝ) := by
  have hκ : 0 < 1 / 10 - γ := by linarith
  have hlog := (isLittleO_log_rpow_atTop hκ).bound (show 0 < c₁ / 111 by positivity)
  filter_upwards [eventually_gt_atTop 1, hlog] with D hD hlogD W hW
  have hD0 : 0 < D := by linarith
  have hX : 1 ≤ D ^ (9 / 10 : ℝ) := Real.one_le_rpow hD.le (by norm_num)
  have hY : 1 ≤ D ^ γ := Real.one_le_rpow hD.le hγ.le
  have hZ : 0 < D ^ (1 / 10 - γ) := Real.rpow_pos_of_pos hD0 _
  have hXYZ : D = D ^ (9 / 10 : ℝ) * D ^ γ * D ^ (1 / 10 - γ) := by
    rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]
    conv_lhs => rw [← Real.rpow_one D]
    congr 1
    ring
  have hℓ : 0 < Real.log D := Real.log_pos hD
  have hlog' : 111 * Real.log D ≤ c₁ * D ^ (1 / 10 - γ) := by
    rw [Real.norm_of_nonneg hℓ.le, Real.norm_of_nonneg hZ.le] at hlogD
    calc 111 * Real.log D ≤ 111 * (c₁ / 111 * D ^ (1 / 10 - γ)) := by linarith
      _ = c₁ * D ^ (1 / 10 - γ) := by ring
  have hS : (W : ℝ) ≤ 16 * ((W / 16 : ℕ) : ℝ) + 15 := by
    have : W ≤ 16 * (W / 16) + 15 := by omega
    exact_mod_cast this
  have ht' : (⌈D ^ γ⌉₊ : ℝ) + 1 ≤ D ^ γ + 2 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ D ^ γ)]
  have hcore := add_one_le_div_of_log_le hX hY hXYZ hℓ hlog' hW hS (by positivity) ht'
  linarith [Nat.sub_one_lt_floor (((W / 16 : ℕ) : ℝ) / (⌈D ^ γ⌉₊ + 1))]

/-- **The current.** For `d ≥ 1` and `D` large, every `b ≤ 2D` gives
`D^{-3d} ≤ 1 / (8 d (2 b + 1)^{2d})`. -/
theorem eventually_one_div_pow_le_fluxCurrent (hd : 1 ≤ d) :
    ∀ᶠ D : ℝ in atTop, ∀ b : ℕ, (b : ℝ) ≤ 2 * D →
      1 / D ^ (3 * d) ≤ 1 / (8 * d * (2 * b + 1) ^ (2 * d)) := by
  filter_upwards [eventually_ge_atTop (max 1 (8 * d * 5 ^ (2 * d) : ℝ))] with D hD b hb
  have hD1 : 1 ≤ D := le_of_max_le_left hD
  have hDK : 8 * d * 5 ^ (2 * d) ≤ D := le_of_max_le_right hD
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [one_div_le_one_div (by positivity) (by positivity)]
  have h₁ : 2 * (b : ℝ) + 1 ≤ 5 * D := by linarith
  have h₃ : D ≤ D ^ d := le_self_pow₀ hD1 (by omega)
  calc 8 * d * (2 * b + 1) ^ (2 * d) ≤ 8 * d * (5 * D) ^ (2 * d) := by gcongr
    _ = 8 * d * 5 ^ (2 * d) * D ^ (2 * d) := by rw [mul_pow]; ring
    _ ≤ D * D ^ (2 * d) := by gcongr
    _ ≤ D ^ d * D ^ (2 * d) := by gcongr
    _ = D ^ (3 * d) := by rw [← pow_add]; ring_nf

/-- **The lift drop.** For `d ≥ 1`, `γ > 0` and `γ (d - 1) < β₀`, for `D` large,
`D^{-β₀} ≤ t / (2 (2t + 3)^d)` with `t = ⌈D^γ⌉`. -/
theorem eventually_rpow_neg_le_fluxLift (hd : 1 ≤ d) {γ β₀ : ℝ} (hγ : 0 < γ)
    (hβ : γ * (d - 1) < β₀) :
    ∀ᶠ D : ℝ in atTop,
      D ^ (-β₀) ≤ (⌈D ^ γ⌉₊ : ℝ) / (2 * (2 * (⌈D ^ γ⌉₊ : ℝ) + 3) ^ d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : γ * k < β₀ := by
    push_cast at hβ
    linarith
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (sub_pos.2 hk)).eventually_ge_atTop (10 ^ (k + 1))] with D hD hDp
  have hD0 : 0 < D := by linarith
  have hv : 1 ≤ D ^ γ := Real.one_le_rpow hD.le hγ.le
  have ht1 : D ^ γ ≤ ⌈D ^ γ⌉₊ := Nat.le_ceil _
  have ht2 : (⌈D ^ γ⌉₊ : ℝ) ≤ 2 * D ^ γ := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ D ^ γ)]
  have hK : 10 ^ (k + 1) * (D ^ γ) ^ k ≤ D ^ β₀ := by
    have e₁ : (D ^ γ) ^ k = D ^ (γ * k) := by rw [Real.rpow_mul hD0.le, Real.rpow_natCast]
    have e₂ : D ^ β₀ = D ^ (γ * k) * D ^ (β₀ - γ * k) := by
      rw [← Real.rpow_add hD0]
      ring_nf
    rw [e₁, e₂]
    calc 10 ^ (k + 1) * D ^ (γ * k) = D ^ (γ * k) * 10 ^ (k + 1) := mul_comm _ _
      _ ≤ D ^ (γ * k) * D ^ (β₀ - γ * k) :=
          mul_le_mul_of_nonneg_left hDp (Real.rpow_nonneg hD0.le _)
  rw [Real.rpow_neg hD0.le, ← one_div]
  exact one_div_le_div_of_pow_le (by linarith) ht2 hK (Real.rpow_pos_of_pos hD0 β₀)

/-! ### Choices in the source's parameters -/

/-- **Choices along the heavy path at scale `D`.** Let `d ≥ 2`, `0 < γ < 1/10`,
`γ (d - 1) < β₀` and `c₁ > 0`. For `D` large, in the setting of `exists_fluxChoices` with
`t = ⌈D^γ⌉` (bypasses for the open bonds with lift drop at least `t / (2 (2t + 3)^d)`), for a
failing layer `(n, b]` with `b - n ≥ c₁ D / log D` and `b ≤ 2 D`, there are at
least `D^{9/10}` distinct open bonds `j = (v, i)` whose endpoints `v, v + eᵢ` lie in the infinite
cluster and in `Q_{r - m}(z) ∖ Q_{n + m}(z)`, `r = ⌊(n + b) / 2⌋`, `m = ⌊(b - n) / 32⌋`, with
* `|w v - w (v + eᵢ)| ≥ D^{-3d} A`,
* `‖Φ v - Φ (v + eᵢ)‖ ≥ D^{-β₀}`,
* after closing `j`, a bypass of length at most `ℓ_B` inside `Q_{ρ_B}(v)`. -/
theorem eventually_exists_fluxChoices (hd : 2 ≤ d) {γ β₀ c₁ : ℝ} (hγ : 0 < γ)
    (hγ₁ : γ < 1 / 10) (hβ : γ * (d - 1) < β₀) (hc₁ : 0 < c₁) :
    ∀ᶠ D : ℝ in atTop, ∀ {ω : Config d} {a C : ℝ} {g : Site d → Site d → ℝ}
      {T : Site d → ℝ} {S : Finset (Site d)} {f u : Site d → ℝ} {z : Site d} {n b P : ℕ}
      {y₀ : Site d} {δ : ℝ} {Φ : Site d → Space d} {ε E : ℝ} {ρB ℓB : ℕ},
      0 < a → IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a C ω g T →
      (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) →
      ∑ x ∈ S, f x = 0 → (∀ x ∈ infiniteCluster ω, laplacian ω u x = f x) →
      Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0) →
      (∀ x ∈ S, x ∈ latticeCube z n) → y₀ ∈ infiniteCluster ω → y₀ ∈ latticeCube z n →
      16 * (P + 1) ≤ b - n → c₁ * D / Real.log D ≤ ((b - n : ℕ) : ℝ) → (b : ℝ) ≤ 2 * D →
      0 ≤ δ → δ ≤ 1 / 12 → exteriorSup ω z b u < δ * exteriorSup ω z ((n + b) / 2) u →
      (∀ c ∈ latticeShell z (n + (b - n) / 4),
        (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P) →
      ε ≤ 1 / 4 → E ≤ (⌈D ^ γ⌉₊ : ℝ) / 8 →
      (∀ x ∈ infiniteCluster ω ∩ (latticeCube z ((n + b) / 2) \ latticeCube z n),
        ∀ y ∈ infiniteCluster ω ∩ (latticeCube z ((n + b) / 2) \ latticeCube z n),
          ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤
            ε * ‖toEuclidean y - toEuclidean x‖ + E) →
      (∀ j : Bond d, ω j = true →
        j.1 ∈ infiniteCluster ω ∩ (latticeCube z ((n + b) / 2) \ latticeCube z n) →
        (⌈D ^ γ⌉₊ : ℝ) / (2 * (2 * (⌈D ^ γ⌉₊ : ℝ) + 3) ^ d) ≤ ‖Φ j.1 - Φ (j.1 + unitVec j.2)‖ →
        ∃ c : (openGraphIn (closeBond j ω) (latticeCube j.1 ρB)).Walk j.1 (j.1 + unitVec j.2),
          c.length ≤ ℓB) →
      ∃ B : List (Bond d), B.Nodup ∧ D ^ (9 / 10 : ℝ) ≤ B.length ∧
        ∀ j ∈ B, ω j = true ∧
          (j.1 ∈ infiniteCluster ω ∧ j.1 ∈ latticeCube z ((n + b) / 2 - (b - n) / 32) ∧
            j.1 ∉ latticeCube z (n + (b - n) / 32)) ∧
          (j.1 + unitVec j.2 ∈ infiniteCluster ω ∧
            j.1 + unitVec j.2 ∈ latticeCube z ((n + b) / 2 - (b - n) / 32) ∧
            j.1 + unitVec j.2 ∉ latticeCube z (n + (b - n) / 32)) ∧
          annulusMax ω z ((n + b) / 2) b (killedPotential ω (cubeSites ω z b) f) /
              D ^ (3 * d) ≤
            |bondDiff (killedPotential ω (cubeSites ω z b) f) j| ∧
          D ^ (-β₀) ≤ ‖Φ j.1 - Φ (j.1 + unitVec j.2)‖ ∧
          ∃ c : (openGraphIn (closeBond j ω) (latticeCube j.1 ρB)).Walk j.1 (j.1 + unitVec j.2),
            c.length ≤ ℓB := by
  filter_upwards [eventually_gt_atTop 0, eventually_rpow_le_floor_fluxCount hγ hγ₁ hc₁,
    eventually_one_div_pow_le_fluxCurrent (by omega : 1 ≤ d),
    eventually_rpow_neg_le_fluxLift (by omega : 1 ≤ d) hγ hβ]
    with D hD0 hcount hcurrent hlift
  intro ω a C g T S f u z n b P y₀ δ Φ ε E ρB ℓB ha hg hasym hS hf hneutral hu hu0 hSn hy₀ hy₀n
    hwidth hW hb hδ₀ hδ hfail hT hε hE hΦ hbypass
  have ht : (0 : ℝ) < ⌈D ^ γ⌉₊ := by
    exact_mod_cast Nat.ceil_pos.2 (Real.rpow_pos_of_pos hD0 γ)
  obtain ⟨q, B, -, -, hsite, -, -, hBnodup, hBlen, -, hB⟩ :=
    exists_fluxChoices hd ha hg hasym hS hf hneutral hu hu0 hSn hy₀ hy₀n hwidth hδ₀ hδ hfail hT
      ht hε hE hΦ hbypass
  refine ⟨B, hBnodup, (hcount (b - n) hW).trans (by exact_mod_cast hBlen), fun j hj => ?_⟩
  obtain ⟨hωj, ⟨hj1, hj2⟩, hcurj, hΦj, hbyp⟩ := hB j hj
  have hA : 0 ≤ annulusMax ω z ((n + b) / 2) b (killedPotential ω (cubeSites ω z b) f) :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  refine ⟨hωj, hsite _ hj1, hsite _ hj2, le_trans ?_ hcurj, (hlift).trans hΦj, hbyp⟩
  have h₁ := mul_le_mul_of_nonneg_left (hcurrent b hb) hA
  rw [mul_one_div, mul_one_div] at h₁
  exact h₁

end SandpileBall
