import SandpilePercolationBall.Green.HeatKernelBody
import SandpilePercolationBall.Percolation.GoodCubeBridge
import Rigidity.Proofs.Green.HeatKernelHoldsD
import Rigidity.Proofs.Green.GeneralTwoScaleFlow
import Rigidity.Proofs.Green.GeneralFluxHolds
import Rigidity.Proofs.Green.GeneralFluxFlipMoments
import Rigidity.Proofs.Green.GeneralFluxFlipWeight
import Rigidity.Proofs.Corrector.CorrectorQuantitative
import Rigidity.Proofs.Corrector.GeneralLemmaThreeTwoProof
import Rigidity.Proofs.Corrector.GeneralResamplePartitionProved
import Rigidity.Proofs.Poincare.GeneralStepTwoWeightThreeHolds
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCorrectorInput

/-!
# Theorem 1 of Dario and Gu

The vendored formalizations prove the quantitative local limit theorem of Dario and Gu (Theorem 1)
in every dimension `d ≥ 2` from three proved inputs: the quantitative corrector estimate
(Proposition 2.12, `correctorQuantitativeInput_holds`), the weak norm estimate of the flux at
every supercritical `p < 1`, and the whole-cluster estimate (4.40) that combines them. This file
assembles them (`darioGuHeatKernelD_holds`) and extracts a variance `σ > 0` for which the estimate
holds at a given `p` (`exists_heatKernelBodyD`).
-/

namespace SandpileBall

/-- **Dario–Gu, Proposition 2.12** (quantitative corrector estimate), in every dimension `d ≥ 2`
and at every supercritical `p < 1`. -/
theorem correctorQuantitativeInput_holds : Rigidity.External.CorrectorQuantitativeInput :=
  Rigidity.Corrector.GeneralDim.correctorQuantitativeInput_of_dario
    (Rigidity.Corrector.GeneralDim.darioOptimalCorrectorThree_of_varianceBound
      (Rigidity.Corrector.GeneralDim.darioVarianceBoundThree_of_stepTwoWeight
        Rigidity.Corrector.GeneralDim.darioStepTwoWeightThree_holds))
    Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds

/-- **Dario–Gu, Theorem 1**, in every dimension `d ≥ 2`: at every supercritical `p < 1` some
variance `σ > 0` satisfies the quantitative local limit theorem for the heat kernel of the walk on
the infinite cluster. -/
theorem darioGuHeatKernelD_holds {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    Rigidity.Green.DarioGuHeatKernelD d := by
  refine Rigidity.Green.darioGuHeatKernelD_of_gaussianFlow hd
    (Rigidity.Green.GeneralDim.exists_darioGuGaussianFlowD_of_inputs
      correctorQuantitativeInput_holds hd ?_)
  intro p hpc hp1
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · exact Rigidity.Green.GeneralFlux.darioGuFluxWeakNormD_two_holds p hpc hp1
  · exact Rigidity.Green.GeneralFlux.darioGuFluxWeakNormD_of_variance hd p hpc hp1
      (Rigidity.Green.GeneralFlux.fluxVarianceBoundThree_of_weightBound
        Rigidity.Corrector.GeneralDim.darioStepTwoWeightThree_holds
        (fun _ _ h3' _ hpc' hp1' =>
          Rigidity.Green.GeneralFlux.fluxFlipWeightBoundD_holds (by omega) hpc' hp1')
        d h3 p hpc hp1)

/-- At every supercritical `p < 1` there is a variance `σ > 0` for which the estimate of
Theorem 1 of Dario and Gu holds. -/
theorem exists_heatKernelBodyD {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ σ : ℝ, 0 < σ ∧ HeatKernelBodyD d p σ := by
  have : NeZero d := ⟨by omega⟩
  exact darioGuHeatKernelD_iff.1 (darioGuHeatKernelD_holds hd) p (lpCriticalProbability_lt hpc) hp

end SandpileBall
