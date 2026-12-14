import SandpilePercolationBall.Percolation.RegularTileGreen
import SandpilePercolationBall.Lifts.ApproximationScale

/-!
# Regular tiles: good scales for the actual configuration

The density estimate at a center `z` and scale `s`, for tests supported in the scaled ball of
radius `K`, only involves the sites of the infinite cluster at distance less than `K s` from `z`
(`HasDensityAt.congr_infiniteCluster`). On a regular tile of side `l` and center `c`, the good
completion at scale `l` has the infinite cluster of `ω` on the cube `Q_{2 l^B}(c)` and satisfies
the density estimate at the sites of this cube at all scales `t ≥ l^μ`. Hence `ω` satisfies the
density estimate at the centers `z ∈ Q_N(c)` and the scales `s ≥ l^μ` with `N + 10 s ≤ l^B`.
With the thresholds `T'` of `IsRegularTile.hasGreenAsymptotics` (equal to `l^μ` on the cube
`Q_{l^B}(c)`), the Green scale condition holds at these centers for `s ≥ 10 l^μ`, since the ball
`B_{10 s}(z)` lies in `Q_{l^B}(c)`. So these scales are good scales for `ω` in the sense of
Section 2.1 (`IsGoodScale`).

## Main statements

* `HasDensityAt.congr_infiniteCluster`: the density estimate only sees the infinite cluster in
  the ball.
* `IsRegularTile.isGoodScale`: good scales on a regular tile.
-/

namespace SandpileBall

variable {d : ℕ}

/-- **Locality of the density estimate.** The density estimate at the center `z` and scale
`s > 0`, for tests supported in the scaled ball of radius `K`, passes from `ω` to `ω'` when their
infinite clusters agree at distance less than `K s` from `z`. -/
theorem HasDensityAt.congr_infiniteCluster {ω ω' : Config d} {θ K C : ℝ} {z : Site d} {s : ℝ}
    (hs : 0 < s)
    (hV : ∀ x : Site d, dist (toEuclidean x) (toEuclidean z) < K * s →
      (x ∈ infiniteCluster ω' ↔ x ∈ infiniteCluster ω))
    (h : HasDensityAt ω θ K C z s) : HasDensityAt ω' θ K C z s := by
  intro φ L B c ρ hφ hB hφK hc
  have hset : {x | x ∈ infiniteCluster ω' ∧
        s⁻¹ • (toEuclidean x - toEuclidean z) ∈ Metric.ball c ρ} =
      {x | x ∈ infiniteCluster ω ∧ s⁻¹ • (toEuclidean x - toEuclidean z) ∈ Metric.ball c ρ} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine and_congr_left fun hx => hV x ?_
    have h₁ : ‖s⁻¹ • (toEuclidean x - toEuclidean z)‖ < K := by
      have h₂ := norm_sub_norm_le (s⁻¹ • (toEuclidean x - toEuclidean z)) c
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), ← dist_eq_norm,
      inv_mul_lt_iff₀ hs] at h₁
    linarith
  rw [hset]
  exact h φ L B c ρ hφ hB hφK hc

/-- **Good scales on a regular tile.** Let `ω` be regular at the center `c` from the scale `l`,
with `l, B > 0`, and let `T'` be the thresholds equal to `l^μ` on the cube `Q_{l^B}(c)` and to
`T` elsewhere. For every center `z` in a cube `Q_N(c)` and every scale `s` with `10 l^μ ≤ s` and
`N + 10 s ≤ l^B`, the scale `s` is good at `z`: the density estimate holds at `z` at scale `s`,
and `T' ≤ s / 10` at the sites of the infinite cluster within distance `10 s` of `z`. -/
theorem IsRegularTile.isGoodScale {P : TileParams d} {l : ℕ} {c : Site d} {ω : Config d}
    (hreg : IsRegularTile P l c ω) (hl : 0 < l) (hB : 0 < P.B) (T : Site d → ℝ) {N : ℕ}
    {z : Site d} (hz : z ∈ latticeCube c N) {s : ℝ} (hs₁ : 10 * (l : ℝ) ^ P.μ ≤ s)
    (hs₂ : (N : ℝ) + 10 * s ≤ (l : ℝ) ^ P.B) :
    IsGoodScale ω P.θ P.C₀ (regularTileThreshold P l c T) z s := by
  have hlμ : 0 < (l : ℝ) ^ P.μ := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  have hs : 0 < s := by linarith
  have hball : ∀ x : Site d, dist (toEuclidean x) (toEuclidean z) ≤ 10 * s →
      x ∈ latticeCube c (l ^ P.B) := by
    intro x hx i
    have h₁ := abs_sub_apply_le_dist x z i
    have h₂ : |((z i - c i : ℤ) : ℝ)| ≤ N := by exact_mod_cast hz i
    have h₃ := abs_sub_le (x i : ℝ) (z i) (c i)
    push_cast at h₂
    have h₄ : |(x i : ℝ) - c i| ≤ ((l ^ P.B : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h₄
  refine ⟨?_, fun y _ hy => ?_⟩
  · obtain ⟨ω', hω'G, -, hω'V⟩ := hreg.exists_goodCompletion hl hB 0
    have hNl : N ≤ l ^ P.B := by
      have : (N : ℝ) ≤ ((l ^ P.B : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hz' : z ∈ latticeCube c (2 * (2 ^ 0 * l) ^ P.B) :=
      latticeCube_mono (by simp only [pow_zero, one_mul]; omega) hz
    have hl₀ : ((2 ^ 0 * l : ℕ) : ℝ) ^ P.μ ≤ s := by
      simp only [pow_zero, one_mul]
      linarith
    refine (((hω'G.2.2.2 z hz').2.2 s hl₀).congr_infiniteCluster hs fun x hx => ?_)
    refine (hω'V x (latticeCube_mono ?_ (hball x (by linarith)))).symm
    simp only [pow_zero, one_mul]
    omega
  · rw [regularTileThreshold_of_mem (hball y hy)]
    linarith

end SandpileBall
