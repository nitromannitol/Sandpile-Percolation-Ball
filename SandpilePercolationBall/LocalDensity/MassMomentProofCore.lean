import SandpilePercolationBall.LocalDensity.MassMomentProofReveal
import SandpilePercolationBall.LocalDensity.MassMomentProofLayer
import SandpilePercolationBall.LocalDensity.MassMomentProofNumeric
import SandpilePercolationBall.LocalDensity.ProtectMoment
import SandpilePercolationBall.LocalDensity.PassLayerNumeric

/-!
# The conditional bound for the pairing

Fix `D` large and a configuration `ω` regular at scale `D` about the origin. Let `f` be a neutral
integer charge carried by `S ⊆ V ∩ Q_{D/4}(0)` whose potential `u` is not finitely supported, and
suppose that `u` does not decay across some annulus. Then there are a large drop of `u` across a
bond near some `x_* ∈ Q_{2D}(0)` and, by changing bonds near `x_*`, a small conditional
probability that the pairing of `f` with a harmonic coordinate is at most `e^{-C D^d}`
(`eventually_exists_revealAverage_le`).

The regularity needed for changing bonds is an assumption, `RevealRegularityInput`.
-/

open Filter Real

namespace SandpileBall

variable {d : ℕ}

/-- **Regularity for changing bonds at scale `D` about the origin.** For the conductivity `a`, the
supply data `sd`, the path length `B` and the constants `θ, C₀, C_g, C_P`, a family of events
`Reg D` such that, for `D` large, `ℙ((Reg D)ᶜ) ≤ e^{-(log D)^8}`, and every `ω ∈ Reg D` is regular
(`RevealData.Regular`) for every normalized Green function and all data `RevealData` of scale `D`
about the origin with reference `ω`, candidates in the first coordinate direction and path length
`B`. -/
structure RevealRegularityInput (p : unitInterval) (a : ℝ) (sd : SupplyData d) (B : ℕ)
    (θ C₀ Cg CP : ℝ) (Reg : ℕ → Set (Config d)) : Prop where
  measureReal_compl_le : ∀ᶠ D : ℕ in atTop,
    (percolation d p).real (Reg D)ᶜ ≤ Real.exp (-Real.log D ^ 8)
  regular : ∀ᶠ D : ℕ in atTop, ∀ ω ∈ Reg D, ∀ rd : RevealData d, rd.D = D → rd.o' = 0 →
    (rd.dir : ℕ) = 0 → rd.B = B → rd.ω₀ = ω → ∀ g : Site d → Site d → ℝ,
      IsNormalizedGreenFunction d a ω g → rd.Regular sd g a θ C₀ Cg CP

/-- **The conditional bound for the pairing.** Let `d ≥ 2`, `0 < p < 1`, and fix the constants of
the regularity, the supply data and the path length `B`. For all large `D` the following holds.
Let `ω` be regular as in `RevealRegularityInput`, let `g` be a normalized Green function of `ω`
vanishing off the infinite cluster `V`, and let `f` be a neutral integer charge carried by a
nonempty set `S ⊆ V ∩ Q_{D/4}(0)` whose potential `u = ∑_{y ∈ S} g(·, y) f(y)` is not finitely
supported on `V`. Suppose that some annulus `k < ⌈log D⌉` has no decay, and that harmonic
coordinates exist after all changes of the bonds near the sites of `Q_{2D}(0)`. Let `T` be a set
of configurations on which `∑_{y ∈ S} f(y) Φ(y)_i`, for the chosen harmonic coordinates `Φ`, has
absolute value at most `e^{-(6 d 5^d + 1) D^d}`. Then for some site `x_* ∈ Q_{2D}(0)` the
conditional probability of `T` given the bonds which are kept fixed near `x_*` is at most
`(π² / 2) (D^{100 d} e^{-(log D)^{1.8}} + e^{-D^{0.1}})`. -/
theorem eventually_exists_revealAverage_le (hd : 2 ≤ d) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {a θ C₀ Cg CP : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hCP : 0 < CP) (sd : SupplyData d) (B : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ ω : Config d,
      (∀ rd : RevealData d, rd.D = D → rd.o' = 0 → (rd.dir : ℕ) = 0 → rd.B = B → rd.ω₀ = ω →
        ∀ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d a ω g →
          rd.Regular sd g a θ C₀ Cg CP) →
      ∀ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d a ω g →
      (∀ x y, x ∉ infiniteCluster ω → g x y = 0) →
      ∀ (S : Finset (Site d)) (f : Site d → ℤ), (S : Set (Site d)) ⊆ infiniteCluster ω →
      S.Nonempty → ∑ y ∈ S, f y = 0 → (∀ y ∈ S, y ∈ latticeCube 0 (D / 4)) →
      (Function.support (fun x => ∑ y ∈ S, g x y * (f y : ℝ)) ∩ infiniteCluster ω).Infinite →
      (∃ k < numLayers D, ¬ LayerFails ω 0 D k (fun x => ∑ y ∈ S, g x y * (f y : ℝ))) →
      (∀ (xs : Site d) (x : (momentReveal (zero_lt_two.trans_le hd) D B xs ω).unrevealed → Bool),
        ∃ Φ : Site d → Space d,
          IsCoordinateLift ((momentReveal (zero_lt_two.trans_le hd) D B xs ω).completion x) 0 Φ) →
      ∀ (i : Fin d) (T : Set (Config d)), (∀ ω' ∈ T, |∑ y ∈ S, (f y : ℝ) * chosenLift ω' y i| ≤
        Real.exp (-((6 * d * 5 ^ d + 1) * (D : ℝ) ^ d))) →
      ∃ xs ∈ siteCubeAt (0 : Site d) (2 * D),
        revealAverage p (momentReveal (zero_lt_two.trans_le hd) D B xs ω).unrevealed
            (T.indicator 1) ω ≤
          π ^ 2 / 2 * ((D : ℝ) ^ (100 * d) * Real.exp (-(Real.log D ^ (1.8 : ℝ))) +
            Real.exp (-(D : ℝ) ^ (0.1 : ℝ))) := by
  have hd0 : 0 < d := zero_lt_two.trans_le hd
  obtain ⟨D₀, hsinc⟩ := sinc_bound hd hp₀ hp₁ ha hθ hCP sd B
  filter_upwards [eventually_ge_atTop D₀, eventually_massMoment_numeric d B hd0 hCP,
    eventually_layerWidth,
    eventually_layer_width d (passExponent d) (c₀ := 1 / 4) (by norm_num) CP]
    with D hD₀ hnum hwidth hroom
  intro ω hreg g hg hg0 S f hS hSne hneutral hSD hnc ⟨k, hk, hpass⟩ hlift i T hT
  obtain ⟨hD2, hPD4, hPB, hD84, hceil, hb19, hexp, -⟩ := hnum
  -- the regularity about the origin
  have hreg₀ := hreg (momentReveal hd0 D B 0 ω) rfl rfl rfl rfl rfl g hg
  obtain ⟨Tg, hG, -⟩ := hreg₀.green
  have hPD0 : 0 ≤ polylogThreshold CP D := Real.rpow_nonneg (Real.log_natCast_nonneg D) CP
  have hbox : ∀ c ∈ latticeCube (0 : Site d) (2 * D), c ∈ latticeCube 0 (D ^ 2 + 3 * D) :=
    fun c hc => latticeCube_mono (by nlinarith) hc
  have hT' : ∀ c ∈ latticeCube (0 : Site d) (2 * D), (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧
      connThreshold ω c ≤ ⌊polylogThreshold CP D⌋₊ :=
    fun c hc => ⟨hreg₀.preGood c (hbox c hc),
      Nat.le_floor (hreg₀.connThreshold_le c (hbox c hc))⟩
  have hroomk := hroom (layerLo D k) (layerHi D k) ⌊polylogThreshold CP D⌋₊
    (by rw [layerHi_sub_layerLo]; exact hwidth.2) (Nat.floor_le hPD0)
  -- the bond with a large drop
  obtain ⟨xs, ys, W, hxy, hxs, hloc, hharm, hW, hWP, hWlt, hnear, hpath, hWlow⟩ :=
    exists_witness_of_not_layerFails hd ha hg hG hS hSne hneutral rfl (by omega) hSD hnc
      (by omega) hk hpass hT' hroomk (PD := polylogThreshold CP D) hPD4
  -- the hypothesis of a large drop, about `x_*`
  have hneutralR : ∑ y ∈ S, (f y : ℝ) = 0 := by rw [← Int.cast_sum, hneutral, Int.cast_zero]
  obtain ⟨xs', hsig⟩ := exists_signalWitness_momentReveal hd0 hg0 (f := fun y => (f y : ℝ))
    (fun y hy => hS hy) hneutralR rfl hxy hxs hD84 hceil
    (fun y hy => latticeCube_mono (by nlinarith) (hloc y hy)) hharm hW hWP hWlt hnear
    (hpath B) hPB
  have hregxs := hreg (momentReveal hd0 D B xs ω) rfl rfl rfl rfl rfl g hg
  have hb := hsinc (momentReveal hd0 D B xs ω) hD₀ rfl g hregxs S (fun y => (f y : ℝ)) W xs'
    hsig (Real.log D ^ (1.8 : ℝ)) hb19 chosenLift
    (fun x => isCoordinateLift_chosenLift (hlift xs x)) i
  refine ⟨xs, mem_siteCubeAt_iff_mem_latticeCube.2 (hloc xs (center_mem_latticeCube xs _)),
    le_trans (revealAverage_indicator_mono hp₀.le hp₁.le _ (fun ω' hω' => ?_) ω) hb⟩
  -- the interval `|β| ≤ e^{-(C₂ + 1) D^d}` lies in `|β| ≤ W / (2 e^b)`
  refine (hT ω' hω').trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp (-((6 * d * 5 ^ d + 1) * (D : ℝ) ^ d)) * (2 * Real.exp (Real.log D ^ (1.8 : ℝ)))
      = 2 * Real.exp (Real.log D ^ (1.8 : ℝ)) *
          Real.exp (-((6 * d * 5 ^ d + 1) * (D : ℝ) ^ d)) := by ring
    _ ≤ _ := hexp
    _ ≤ W := hWlow

end SandpileBall
