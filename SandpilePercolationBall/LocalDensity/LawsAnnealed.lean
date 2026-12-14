import SandpilePercolationBall.LocalDensity.CompactLatticeMeas
import SandpilePercolationBall.LocalDensity.InterfacePairing
import SandpilePercolationBall.LocalDensity.MajorantMeasurable
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The joint law of the configuration and a function on the circle

For a finite set `S` of vertices, `phaseLaw ω S` is the Haar probability measure of the annihilator
of `L(S)`, extended by `0` off `S` to a measure on `𝕋^{ℤ^d}`. For `S_m = V ∩ Q_{m+1}(0)` it is a
Markov kernel, since `S_m` and `L(S_m)` take countably many values on measurable events. The joint
law of `(ω, r)` at radius `m` is
`annealedMeasure p m = ∫ P(dω) δ_ω ⊗ phaseLaw ω S_m`,
the measure `P` of Section 7.1 restricted to `S_m`.

Its value on a measurable set of pairs is the corresponding `annealedProb`. Almost every `r` has
`Δ r = 0` in `𝕋` on `D_m = V ∩ B_m(0)`, so `v_{D_m}(r)` satisfies its defining properties. Finally,
an event whose sections are almost surely eventually null has probability tending to zero, by
dominated convergence.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### The Haar law, extended by zero -/

section PhaseLaw

/-- The extension by zero of functions on `S` is measurable. -/
theorem measurable_extendPhase (S : Finset (Site d)) :
    Measurable (extendPhase : (S → UnitAddCircle) → Site d → UnitAddCircle) :=
  Measurable.of_eval fun y => measurable_extendPhase_apply y

/-- The Haar law on a finite set `S`, extended by `0` off `S`: the image under `extendPhase` of the
Haar probability measure of the annihilator of `L(S)`. -/
noncomputable def phaseLaw (ω : Config d) (S : Finset (Site d)) :
    Measure (Site d → UnitAddCircle) :=
  (haarAnnihilator (compactLattice ω S)).map extendPhase

instance (ω : Config d) (S : Finset (Site d)) : IsProbabilityMeasure (phaseLaw ω S) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

theorem phaseLaw_apply (ω : Config d) (S : Finset (Site d)) {B : Set (Site d → UnitAddCircle)}
    (hB : MeasurableSet B) :
    phaseLaw ω S B = haarAnnihilator (compactLattice ω S) (extendPhase ⁻¹' B) :=
  Measure.map_apply (measurable_extendPhase S) hB

/-- **Measurability of the law.** For `S = V ∩ Q_n(z)`, `phaseLaw ω S` is a measurable function of
the configuration. -/
theorem measurable_phaseLaw_cubeSites (z : Site d) (n : ℕ) :
    Measurable fun ω : Config d => phaseLaw ω (cubeSites ω z n) :=
  measurable_apply_of_measurableSet_fiber (F := fun T ω => phaseLaw ω T)
    (measurableSet_cubeSites_eq z n) fun T =>
      measurable_comp_representableLattice T Set.univ
        (F := fun Λ _ => (haarAnnihilator Λ).map extendPhase) fun _ => measurable_const

/-- The law `phaseLaw` on `S = V ∩ Q_n(z)` as a Markov kernel from configurations. -/
noncomputable def phaseKernel (z : Site d) (n : ℕ) : Kernel (Config d) (Site d → UnitAddCircle) :=
  ⟨fun ω => phaseLaw ω (cubeSites ω z n), measurable_phaseLaw_cubeSites z n⟩

theorem phaseKernel_apply (z : Site d) (n : ℕ) (ω : Config d) :
    phaseKernel z n ω = phaseLaw ω (cubeSites ω z n) :=
  rfl

instance (z : Site d) (n : ℕ) : IsMarkovKernel (phaseKernel z n) :=
  ⟨fun ω => by rw [phaseKernel_apply]; infer_instance⟩

/-- **Harmonicity modulo one.** Almost every `r` under `phaseLaw ω S_m`, with
`S_m = V ∩ Q_{m+1}(0)`, has `Δ r = 0` in `𝕋` on `D_m = V ∩ B_m(0)`. -/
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

/-- The joint law at radius `m`: `ω` has the percolation law, and given `ω`, `r` is Haar
distributed on the annihilator of `L(S_m)`, `S_m = V ∩ Q_{m+1}(0)`, extended by zero. -/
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

/-- **Annealed measures and annealed probabilities.** The measure of a measurable set `E` of pairs
is the `annealedProb` of its sections. -/
theorem annealedMeasure_eq_annealedProb {E : Set (Config d × (Site d → UnitAddCircle))}
    (hE : MeasurableSet E) :
    annealedMeasure p m E = annealedProb p (fun ω => cubeSites ω 0 (m + 1))
      (fun ω => {r | (ω, extendPhase r) ∈ E}) := by
  rw [annealedMeasure_apply hE, annealedProb]
  refine lintegral_congr fun ω => ?_
  rw [phaseLaw_apply _ _ (measurable_prodMk_left hE)]
  rfl

/-- **Annealed probabilities as measures.** If the set of pairs `(ω, r)` with `r|_{S_m} ∈ B ω` is
measurable, its measure is the `annealedProb` of `B`. -/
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

/-- **Convergence in probability.** If, for almost every `ω`, the section of `E m` at `ω` is
eventually null, then the probability of `E m` tends to zero. -/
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

/-- **Convergence in probability, uniform version.** If, for almost every `ω`, eventually in `m` no
pair `(ω, r)` with `Δ r = 0` on `D_m = V ∩ B_m(0)` lies in `E m`, then the probability of `E m`
tends to zero. -/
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
