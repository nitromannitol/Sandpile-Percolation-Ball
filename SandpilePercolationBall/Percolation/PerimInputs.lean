import SandpilePercolationBall.Percolation.PerimInputsSelect

/-!
# The inputs of the perimeter bound, given visibility

We assemble the inputs `PerimInputs` of the perimeter bound (`perimInputs_of_visible`) for a
setup `S` and the good events `perimGood fail S.l ρ` of a sparse failure family `fail`, under:

* the sparse failure family `fail` (`IsSparseFailureFamily`) with tile side `S.l` at least
  `perimSparseLength`, so that the good events are measurable and typical
  (`measurableSet_perimGood`, `tendsto_perimGood`);
* almost every configuration in `S.greenSet`; under the Green function estimate of Dario and Gu
  this holds when `S.greenSet` contains `normalizedGreenSet`
  (`ae_mem_of_normalizedGreenSet_subset`);
* `S` adapted to `fail` with zone range `Z` (`PerimSetup.IsAdapted`) and good letters at far
  regular boundary bonds with proximity `K ≥ Z + 1` and count `M₀` (`PerimSetup.EdgeLetters`),
  which give the selection (`PerimSetup.exists_isPerimCert`);
* visibility of one and two letters (`PerimSetup.VisibleSingle`, `PerimSetup.VisiblePair`).

The constants are `D = 4d (2(K₀ + 2) + 1)^d`, `m = M₀ / L`, the pole family `perimPoles` with
`K_T = 3` and `Λ_T = 16 · 2^(11^d)`, `λ_T = 2d 3^d l^d` and the selection threshold
`perimNearConst d K + 1`. The perimeter bound then follows (`perim_bound_of_visible`) when
`(4 Λ Λ_T)^D L (p/(1-p)) e < M₀ / L`.
-/

namespace SandpileBall

open Finset MeasureTheory Filter Topology

variable {d : ℕ}

/-- **The inputs of the perimeter bound, given visibility.** -/
noncomputable def perimInputs_of_visible (S : PerimSetup d) {p : unitInterval} (ρ : Site d)
    (hd : 2 ≤ d) {fail : ℕ → ℕ → Site d → Set (Config d)} {Cf cf : ℝ}
    (hfail : IsSparseFailureFamily p fail Cf cf) (hl : perimSparseLength hfail ≤ S.l)
    (hgreenSet : ∀ᵐ ω ∂(percolation d p), ω ∈ S.greenSet)
    {Z K M₀ : ℕ} (hS : S.IsAdapted fail Z) (hZK : Z + 1 ≤ K) (hE : S.EdgeLetters K M₀)
    (hvis₁ : S.VisibleSingle (perimEps d) (2 * d + 3 / 2))
    (hvis₂ : S.VisiblePair (perimEps d) (2 * d + 3 / 2)) :
    PerimInputs S p ρ (perimGood fail S.l ρ) where
  D := perimD d S.K₀
  D_pos := perimD_pos hd S.K₀
  m := M₀ / S.L
  poles := perimPoles S.l
  KT := 3
  ΛT := perimΛT d
  one_le_ΛT := one_le_perimΛT d
  card_poles_le := card_perimPoles_le S.l
  lamT := perimLamT d S.l
  Csel := perimCsel d K
  select := fun _ _ _ _ _ hC₁ hC₂ _ hG hg _ _ _ hw =>
    S.exists_isPerimCert hd hS ((one_le_perimSparseLength hfail).trans hl) hZK hE hC₁ hC₂ hG hg hw
  measure_greenSet_compl := ae_iff.1 hgreenSet
  measurableSet_good := measurableSet_perimGood hfail ((one_le_perimSparseLength hfail).trans hl) ρ
  tendsto_good := fun Cstar _ => tendsto_perimGood hd hfail hl ρ Cstar
  visibleSingle := hvis₁
  visiblePair := hvis₂

/-- **The perimeter bound (perim), given visibility.** Under the hypotheses of
`perimInputs_of_visible`, if `(4 Λ Λ_T)^D L (p/(1-p)) e < M₀ / L` with `Λ = plaquetteConst d`,
`Λ_T = perimΛT d` and `D = perimD d K₀`, then for `C₁, C₂` large and every `C_* ≥ 0`, both lines
of (perim) hold at the root `ρ` with probability tending to one as `n → ∞`. -/
theorem perim_bound_of_visible (S : PerimSetup d) {p : unitInterval} (ρ : Site d) (hd : 2 ≤ d)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (hb : 2 ≤ S.bsz)
    {fail : ℕ → ℕ → Site d → Set (Config d)} {Cf cf : ℝ}
    (hfail : IsSparseFailureFamily p fail Cf cf) (hl : perimSparseLength hfail ≤ S.l)
    (hgreenSet : ∀ᵐ ω ∂(percolation d p), ω ∈ S.greenSet)
    {Z K M₀ : ℕ} (hS : S.IsAdapted fail Z) (hZK : Z + 1 ≤ K) (hE : S.EdgeLetters K M₀)
    (hm : ((4 * plaquetteConst d * perimΛT d : ℕ) : ℝ) ^ perimD d S.K₀ *
      (S.L * (p / (1 - p)) * Real.exp 1) < ((M₀ / S.L : ℕ) : ℝ))
    (hvis₁ : S.VisibleSingle (perimEps d) (2 * d + 3 / 2))
    (hvis₂ : S.VisiblePair (perimEps d) (2 * d + 3 / 2)) :
    ∃ C₀ : ℝ, ∀ C₁ C₂ : ℝ, C₀ ≤ C₁ → C₀ ≤ C₂ → ∀ Cstar : ℝ, 0 ≤ Cstar →
      Tendsto (fun n => percolation d p {ω | PerimAt ω S.l ρ n C₁ C₂ Cstar}) atTop (𝓝 1) :=
  perim_bound (perimInputs_of_visible S ρ hd hfail hl hgreenSet hS hZK hE hvis₁ hvis₂) hd
    hp₀ hp₁ hb hS.L_pos hm

end SandpileBall
