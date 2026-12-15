import SandpilePercolationBall.Percolation.CancelGeom
import SandpilePercolationBall.Green.LocalGradientScale
import SandpilePercolationBall.Green.MultiFlip

/-!
# The local gradient at a bond with a large drop

A form of Lemma 8.3(c) at the point `x_*` of a bond with a large drop at level `W`, for a regular
reference and a threshold `T₀ ≤ P_D` beyond which the sites of `Q_{D² + 3 D}(o') ∩ V` have good
scales: the potential `u = ∑_y g(·, y) f(y)` of the charge has a local gradient `g₁` with
`W / (C P_D²) ≤ |g₁| ≤ C P_D^d W`, which approximates the drops of `u` at the bonds of
`B_{D^{37/50}/2}(x_*)` up to `C P_D^{d+1} D^{-3/40} W`.
-/

open Finset Filter
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **The local gradient.** There are `C > 0` and `T₁ ≥ 2` such that, for `RevealData` with a
regular reference `ω₀` (Green function `g` normalized at infinity, with the asymptotics of
Lemma 2.3 beyond the minimal scales `T_g`, good scales from `T₀` on at the sites of
`Q_{D² + 3 D}(o') ∩ V`, `T₁ ≤ T₀ ≤ P_D`, `C P_D^{d+2} ≤ D^{3/40}`) and a bond with a large drop at
`x_*` with level `W`, there is `g₁` with `W / (C P_D²) ≤ |g₁| ≤ C P_D^d W` and, for all harmonic
coordinates `Φ` of `ω₀` and every bond `q` of `V` with `|q - x_*| < D^{37/50} / 2`,
`|∇_q u - ⟪g₁, ∇_q Φ⟫| ≤ C P_D^{d+1} D^{-3/40} W`. -/
theorem RevealData.exists_gradient (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 < C ∧ 2 ≤ T₁ ∧ ∀ (rd : RevealData d) (sd : SupplyData d)
      (g : Site d → Site d → ℝ) (Tg : Site d → ℝ) (CP T₀ : ℝ) (S : Finset (Site d))
      (f : Site d → ℝ) (W : ℝ) (xs : Site d),
      rd.Regular sd g a θ C₀ Cg CP → HasGreenAsymptotics d a Cg rd.ω₀ g Tg →
      (∀ z ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D), z ∈ infiniteCluster rd.ω₀ →
        ∀ s ≥ T₀, IsGoodScale rd.ω₀ θ C₀ Tg z s) →
      T₁ ≤ T₀ → T₀ ≤ polylogThreshold CP rd.D → 1 ≤ (rd.D : ℝ) →
      C * polylogThreshold CP rd.D ^ (d + 2) ≤ (rd.D : ℝ) ^ (3 / 40 : ℝ) →
      rd.SignalWitness CP g S f W xs →
      ∃ g₁ : Space d, ‖g₁‖ ≤ C * polylogThreshold CP rd.D ^ d * W ∧
        W / (C * polylogThreshold CP rd.D ^ 2) ≤ ‖g₁‖ ∧
        ∀ Φ : Site d → Space d, IsCoordinateLift rd.ω₀ 0 Φ → ∀ q : Bond d,
          dist (toEuclidean q.1) (toEuclidean xs) < (rd.D : ℝ) ^ (37 / 50 : ℝ) / 2 →
          q.1 ∈ infiniteCluster rd.ω₀ → q.1 + unitVec q.2 ∈ infiniteCluster rd.ω₀ →
          |bondDiff (fun z => ∑ y ∈ S, g z y * f y) q - ⟪g₁, bondIncr Φ q⟫| ≤
            C * polylogThreshold CP rd.D ^ (d + 1) * (rd.D : ℝ) ^ (-(3 / 40 : ℝ)) * W := by
  obtain ⟨C, T₁, hC, hT₁, hF5⟩ := exists_abs_bondDiff_sub_inner_le_rpow hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, fun rd sd g Tg CP T₀ S f W xs hreg hG hgood hT₀ hT₀P hD hCP hsig => ?_⟩
  obtain ⟨h84, h37, h41, -⟩ := rpow_bounds_of_one_le hD
  have hxsA : xs ∈ rd.A' :=
    hsig.cube_subset xs (mem_latticeCube_ceil_of_dist_le (by rw [dist_self]; positivity))
  have hQ : ∀ z : Site d, dist (toEuclidean z) (toEuclidean xs) ≤ (rd.D : ℝ) ^ (0.84 : ℝ) →
      z ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D) := fun z hz =>
    rd.mem_cube_of_dist_le hxsA hD hz
  have hcube := fun z (hz : dist (toEuclidean z) (toEuclidean xs) ≤ (rd.D : ℝ) ^ (0.84 : ℝ)) =>
    mem_latticeCube_ceil_of_dist_le hz
  obtain ⟨-, g₁, hg₁n, hg₁lo, hgrad⟩ := hF5 rd.ω₀ g Tg hreg.normalized hG xs T₀
    (polylogThreshold CP rd.D) W rd.D (fun z => ∑ y ∈ S, g z y * f y) hT₀ hT₀P hsig.pos.le hD
    hCP hsig.mem
    (fun z hz s hs => hgood z (hQ z ((mem_clusterBall.1 hz).2.le.trans h37))
      (mem_clusterBall.1 hz).1 s hs)
    (fun z hz => hsig.harmonic z (hcube z ((mem_clusterBall.1 hz).2.le.trans h41))
      (mem_clusterBall.1 hz).1)
    (fun e he h₁ h₂ => hsig.drop_le_open e he (hcube _ (h₁.le.trans h41))
      (hcube _ (h₂.le.trans h41)))
    (fun z hz => hreg.preGood z (hQ z (hz.le.trans h41)))
    (fun z hz => hreg.connThreshold_le z (hQ z (hz.le.trans h41)))
  obtain ⟨iw, -, hiwV, hiwW⟩ := hsig.witness
  refine ⟨g₁, hg₁n, hg₁lo (xs, iw) (mem_clusterBall.2 ⟨hsig.mem, by rw [dist_self]; positivity⟩)
    hiwV hiwW,
    fun Φ hΦ q hq hq₁ hq₂ => (hgrad 0 Φ hΦ q (mem_clusterBall.2 ⟨hq₁, hq⟩) hq₂).2⟩

end SandpileBall
