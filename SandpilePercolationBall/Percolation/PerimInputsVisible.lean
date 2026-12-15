import SandpilePercolationBall.Percolation.PerimInputs
import SandpilePercolationBall.Green.VisibleAssemblyPerim

/-!
# The outer boundary event for setups satisfying `VisibleSetup`

`PerimSetup.exists_visibleSingle` and `PerimSetup.exists_visiblePair` show that `VisibleSingle`
and `VisiblePair`, forms of Lemma 6.6(a), hold for a setup satisfying `PerimSetup.VisibleSetup`
when the initial scale, the spacing and the tile side are large, the candidate bonds of one class
are separated (`PerimSetup.LettersSeparated`), and the closed ones are seen by the infinite
cluster (`PerimSetup.ClosedLetterInCluster`). Together with
`perim_bound_of_visible` this gives `exists_perim_bound_of_visibleSetup`, a form of Lemma 6.17.
-/

namespace SandpileBall

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- **The outer boundary event for a setup satisfying `VisibleSetup`.** For `C₁, C₂`
large and every `C_* ≥ 0`, the event `perimEvent` at the root `ρ` has probability tending to one
as `n → ∞`. The setup is adapted to a sparse failure family, has at least `M₀` good candidate
bonds at far regular boundary bonds, and `p / (1 - p)` is small compared with `M₀ / L`. -/
theorem exists_perim_bound_of_visibleSetup {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg R : ℝ) :
    ∃ Ks : ℝ, ∀ κ₁ K₁ μ η α : ℝ, 0 < κ₁ → κ₁ ≤ 1 → 0 < η → η ≤ 1 / 17 → 0 ≤ μ → μ ≤ α / 4 →
      0 < α → μ + η + α / 4 < 1 / 32 → ∃ T₁ l₀ : ℝ,
      ∀ (S : PerimSetup d) (V : S.VisibleSetup θ C₀ Cg R κ₁ K₁ μ α), S.a = a → T₁ ≤ V.T₀ →
        Ks ≤ V.K → l₀ ≤ S.l → S.LettersSeparated α → S.ClosedLetterInCluster α →
      ∀ {p : unitInterval} (ρ : Site d), 0 < (p : ℝ) → (p : ℝ) < 1 → 2 ≤ S.bsz →
      ∀ {fail : ℕ → ℕ → Site d → Set (Config d)} {Cf cf : ℝ}
        (hfail : IsSparseFailureFamily p fail Cf cf), perimSparseLength hfail ≤ S.l →
        (∀ᵐ ω ∂(percolation d p), ω ∈ S.greenSet) →
      ∀ {Z K M₀ : ℕ}, S.IsAdapted fail Z → Z + 1 ≤ K → S.EdgeLetters K M₀ →
        ((4 * plaquetteConst d * perimΛT d : ℕ) : ℝ) ^ perimD d S.K₀ *
          (S.L * (p / (1 - p)) * Real.exp 1) < ((M₀ / S.L : ℕ) : ℝ) →
      ∃ C : ℝ, ∀ C₁ C₂ : ℝ, C ≤ C₁ → C ≤ C₂ → ∀ Cstar : ℝ, 0 ≤ Cstar →
        Tendsto (fun n => percolation d p {ω | PerimAt ω S.l ρ n C₁ C₂ Cstar}) atTop (𝓝 1) := by
  obtain ⟨T₁, Ks₁, hsingle⟩ := PerimSetup.exists_visibleSingle hd ha hθ C₀ Cg R
  obtain ⟨Ks₂, hpair⟩ := PerimSetup.exists_visiblePair hd ha hθ C₀ Cg R
  refine ⟨max Ks₁ Ks₂, fun κ₁ K₁ μ η α hκ₁ hκ₁1 hη hη' hμ hμα hα hexp => ?_⟩
  obtain ⟨l₁, hl₁⟩ := hsingle κ₁ K₁ μ α hκ₁ hα.le (by linarith)
  obtain ⟨T₂, l₂, hl₂⟩ := hpair κ₁ K₁ μ η α hκ₁ hκ₁1 hη hη' hμ hμα hα hexp
  refine ⟨max T₁ T₂, max l₁ l₂, ?_⟩
  intro S V hSa hT hK hl hsep hcl p ρ hp₀ hp₁ hb fail Cf cf hfail hls hgreenSet Z K M₀ hS hZK hE
    hm
  exact perim_bound_of_visible S ρ hd hp₀ hp₁ hb hfail hls hgreenSet hS hZK hE hm
    (hl₁ S V hSa ((le_max_left _ _).trans hT) ((le_max_left _ _).trans hK)
      ((le_max_left _ _).trans hl))
    (hl₂ S V hSa ((le_max_right _ _).trans hT) ((le_max_right _ _).trans hK)
      ((le_max_right _ _).trans hl) hsep hcl)

end SandpileBall
