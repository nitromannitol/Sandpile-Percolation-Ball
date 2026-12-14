import SandpilePercolationBall.LocalDensity.CompactLatticeMeas
import SandpilePercolationBall.LocalDensity.InterfacePairing
import SandpilePercolationBall.LocalDensity.MajorantMeasurable
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The annealed law of a configuration and a phase

For a finite set `S` of sites, the Haar law of phases on `S` given the bond configuration `ω` is
the Haar probability measure of the annihilator `𝒯(S) = LL(S)^⊥ ⊆ 𝕋^S`, where
`LL(S) = compactLattice ω S`. Extending phases by `0` off `S` turns it into a probability measure
`phaseLaw ω S` on the fixed space `𝕋^{ℤ^d}` of all phases. For `S_m = V ∩ Q_{m+1}(0)` the map
`ω ↦ phaseLaw ω S_m` is measurable, since `S_m` and `LL(S_m)` take countably many values on
measurable events. It is therefore a Markov kernel `phaseKernel 0 (m + 1)`, and the annealed law
of the pair `(ω, r)` at radius `m` is the probability measure
```
  annealedMeasure p m = ∫ P(dω) δ_ω ⊗ phaseLaw ω S_m
```
on `Config d × 𝕋^{ℤ^d}`.

The annealed probabilities `annealedProb` of Section 3.2 are the measures of events under these
laws: for an event `B ω` on the phases of `S_m` whose union over `ω` is a measurable set of
pairs, `annealedMeasure p m {(ω, r) | r|_{S_m} ∈ B ω} = annealedProb p S_· B`
(`annealedMeasure_restrict_eq_annealedProb`).

Under `phaseLaw ω S_m`, almost every phase is the extension by zero of a phase in `𝒯(S_m)`, so
that `L r = 0` in `𝕋` on `D_m = V ∩ B_m(0)` (`ae_phaseLaw_laplacian_eq_zero`); the phase
potentials `v_{D_m}(r)` are then given by their characterization.

Finally, an event whose sections are almost surely eventually null has annealed probability
tending to zero (`tendsto_annealedMeasure_of_ae`), by dominated convergence. This turns almost
sure statements about the graph, uniform over the phases, into convergence in annealed
probability.

## Main definitions

* `phaseLaw ω S`, `phaseKernel z n`, `annealedMeasure p m`.

## Main statements

* `measurable_phaseLaw_cubeSites`, `annealedMeasure_apply`,
  `annealedMeasure_eq_annealedProb`, `annealedMeasure_restrict_eq_annealedProb`.
* `ae_phaseLaw_laplacian_eq_zero`, `tendsto_annealedMeasure_of_ae`,
  `tendsto_annealedMeasure_of_ae_forall`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### The Haar law of phases, extended by zero -/

section PhaseLaw

/-- The extension by zero of phases on `S` is measurable. -/
theorem measurable_extendPhase (S : Finset (Site d)) :
    Measurable (extendPhase : (S → UnitAddCircle) → Site d → UnitAddCircle) :=
  Measurable.of_eval fun y => measurable_extendPhase_apply y

/-- The Haar law of phases on a finite set `S`, extended by `0` off `S`: the image under
`extendPhase` of the Haar probability measure of the annihilator of `LL(S)`. -/
noncomputable def phaseLaw (ω : Config d) (S : Finset (Site d)) :
    Measure (Site d → UnitAddCircle) :=
  (haarAnnihilator (compactLattice ω S)).map extendPhase

instance (ω : Config d) (S : Finset (Site d)) : IsProbabilityMeasure (phaseLaw ω S) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

theorem phaseLaw_apply (ω : Config d) (S : Finset (Site d)) {B : Set (Site d → UnitAddCircle)}
    (hB : MeasurableSet B) :
    phaseLaw ω S B = haarAnnihilator (compactLattice ω S) (extendPhase ⁻¹' B) :=
  Measure.map_apply (measurable_extendPhase S) hB

/-- **Measurability of the phase law.** For `S = V ∩ Q_n(z)`, the phase law is a measurable
function of the configuration: `S` and `LL(S)` take countably many values, on measurable
events. -/
theorem measurable_phaseLaw_cubeSites (z : Site d) (n : ℕ) :
    Measurable fun ω : Config d => phaseLaw ω (cubeSites ω z n) :=
  measurable_apply_of_measurableSet_fiber (F := fun T ω => phaseLaw ω T)
    (measurableSet_cubeSites_eq z n) fun T =>
      measurable_comp_representableLattice T Set.univ
        (F := fun Λ _ => (haarAnnihilator Λ).map extendPhase) fun _ => measurable_const

/-- The phase law on `S = V ∩ Q_n(z)` as a Markov kernel from configurations to phases. -/
noncomputable def phaseKernel (z : Site d) (n : ℕ) : Kernel (Config d) (Site d → UnitAddCircle) :=
  ⟨fun ω => phaseLaw ω (cubeSites ω z n), measurable_phaseLaw_cubeSites z n⟩

theorem phaseKernel_apply (z : Site d) (n : ℕ) (ω : Config d) :
    phaseKernel z n ω = phaseLaw ω (cubeSites ω z n) :=
  rfl

instance (z : Site d) (n : ℕ) : IsMarkovKernel (phaseKernel z n) :=
  ⟨fun ω => by rw [phaseKernel_apply]; infer_instance⟩

/-- **Phases are harmonic modulo one.** Almost every phase under the phase law on
`S_m = V ∩ Q_{m+1}(0)` has `L r = 0` in `𝕋` at every site of `D_m = V ∩ B_m(0)`. -/
theorem ae_phaseLaw_laplacian_eq_zero (ω : Config d) (m : ℕ) :
    ∀ᵐ r ∂phaseLaw ω (cubeSites ω 0 (m + 1)),
      ∀ x ∈ clusterBall ω 0 m, laplacian ω r x = 0 := by
  have hmeas : MeasurableSet
      {r : Site d → UnitAddCircle | ∀ x ∈ clusterBall ω 0 m, laplacian ω r x = 0} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      measurable_laplacian (F := fun r : Site d → UnitAddCircle => r)
        (fun y => measurable_pi_apply y) x (measurableSet_singleton 0)
  rw [phaseLaw, ae_map_iff (measurable_extendPhase _).aemeasurable hmeas]
  filter_upwards [ae_mem_torusAnnihilator (compactLattice ω (cubeSites ω 0 (m + 1)))] with r hr
  exact laplacian_extendPhase_eq_zero_of_compactLattice hr

end PhaseLaw

/-! ### The annealed law -/

section Annealed

/-- The annealed law of the configuration and the phase at radius `m`: the configuration `ω` has
the percolation law, and given `ω`, the phase is Haar distributed on the annihilator of
`LL(S_m)`, `S_m = V ∩ Q_{m+1}(0)`, extended by zero. -/
noncomputable def annealedMeasure (p : unitInterval) (m : ℕ) :
    Measure (Config d × (Site d → UnitAddCircle)) :=
  percolation d p ⊗ₘ phaseKernel 0 (m + 1)

instance (p : unitInterval) (m : ℕ) : IsProbabilityMeasure (annealedMeasure (d := d) p m) := by
  rw [annealedMeasure]
  infer_instance

variable {p : unitInterval} {m : ℕ}

theorem annealedMeasure_apply {E : Set (Config d × (Site d → UnitAddCircle))}
    (hE : MeasurableSet E) :
    annealedMeasure p m E =
      ∫⁻ ω, phaseLaw ω (cubeSites ω 0 (m + 1)) (Prod.mk ω ⁻¹' E) ∂percolation d p :=
  Measure.compProd_apply hE

/-- **Annealed measures and annealed probabilities.** The annealed measure of a measurable event
`E` of pairs is the annealed probability of its sections, read on the extensions by zero of the
phases on `S_m`. -/
theorem annealedMeasure_eq_annealedProb {E : Set (Config d × (Site d → UnitAddCircle))}
    (hE : MeasurableSet E) :
    annealedMeasure p m E = annealedProb p (fun ω => cubeSites ω 0 (m + 1))
      (fun ω => {r | (ω, extendPhase r) ∈ E}) := by
  rw [annealedMeasure_apply hE, annealedProb]
  refine lintegral_congr fun ω => ?_
  rw [phaseLaw_apply _ _ (measurable_prodMk_left hE)]
  rfl

/-- **Annealed probabilities as measures.** Let `B ω` be an event on the phases of
`S_m = V ∩ Q_{m+1}(0)` such that the set of pairs `(ω, r)` with `r|_{S_m} ∈ B ω` is measurable.
Then its annealed measure is the annealed probability of `B`. -/
theorem annealedMeasure_restrict_eq_annealedProb
    {B : (ω : Config d) → Set (cubeSites ω 0 (m + 1) → UnitAddCircle)}
    (hB : MeasurableSet {q : Config d × (Site d → UnitAddCircle) |
      (fun x : cubeSites q.1 0 (m + 1) => q.2 x) ∈ B q.1}) :
    annealedMeasure p m {q | (fun x : cubeSites q.1 0 (m + 1) => q.2 x) ∈ B q.1} =
      annealedProb p (fun ω => cubeSites ω 0 (m + 1)) B := by
  rw [annealedMeasure_eq_annealedProb hB]
  congr 1
  funext ω
  ext r
  simp only [Set.mem_ofPred_eq, extendPhase_coe]

/-- **Convergence in annealed probability.** If, for almost every configuration `ω`, the section
of `E m` at `ω` is eventually null for the phase law, then the annealed probability of `E m`
tends to zero. -/
theorem tendsto_annealedMeasure_of_ae {E : ℕ → Set (Config d × (Site d → UnitAddCircle))}
    (hE : ∀ m, MeasurableSet (E m))
    (h : ∀ᵐ ω ∂percolation d p, ∀ᶠ m in atTop,
      ∀ᵐ r ∂phaseLaw ω (cubeSites ω 0 (m + 1)), (ω, r) ∉ E m) :
    Tendsto (fun m => annealedMeasure p m (E m)) atTop (𝓝 0) := by
  simp_rw [annealedMeasure_apply (hE _)]
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := percolation d p)
    (F := fun m ω => phaseLaw ω (cubeSites ω 0 (m + 1)) (Prod.mk ω ⁻¹' E m)) (f := 0) 1
    (fun m => (phaseKernel 0 (m + 1)).measurable_kernel_prodMk_left (hE m))
    (fun m => ae_of_all _ fun ω => prob_le_one) (by simp) (by
      filter_upwards [h] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with m hm
      exact (measure_eq_zero_iff_ae_notMem.2 hm).symm)
  simpa using hlim

/-- **Convergence in annealed probability, uniform version.** If, for almost every
configuration `ω`, eventually in `m` no pair `(ω, r)` with `L r = 0` on `D_m = V ∩ B_m(0)` lies
in `E m`, then the annealed probability of `E m` tends to zero. -/
theorem tendsto_annealedMeasure_of_ae_forall {E : ℕ → Set (Config d × (Site d → UnitAddCircle))}
    (hE : ∀ m, MeasurableSet (E m))
    (h : ∀ᵐ ω ∂percolation d p, ∀ᶠ m : ℕ in atTop, ∀ r : Site d → UnitAddCircle,
      (∀ x ∈ clusterBall ω 0 m, laplacian ω r x = 0) → (ω, r) ∉ E m) :
    Tendsto (fun m => annealedMeasure p m (E m)) atTop (𝓝 0) := by
  refine tendsto_annealedMeasure_of_ae hE ?_
  filter_upwards [h] with ω hω
  filter_upwards [hω] with m hm
  filter_upwards [ae_phaseLaw_laplacian_eq_zero ω m] with r hr
  exact hm r hr

end Annealed

end SandpileBall
