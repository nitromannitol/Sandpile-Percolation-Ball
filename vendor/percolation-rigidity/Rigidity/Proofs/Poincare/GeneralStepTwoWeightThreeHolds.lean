/- Vendored from https://github.com/nitromannitol/Percolation-Rigidity at commit bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b,
   file `Rigidity/Proofs/Poincare/GeneralStepTwoWeightThreeHolds.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
import Rigidity.Proofs.Corrector.GeneralResamplePartitionProved
import Rigidity.Proofs.Poincare.GeneralStepTwoHolds

/-!
# The probabilistic part of Step 2 of Lemma 3.3 of Dario on `ℤᵈ`, `d ≥ 3`

For `d ≥ 3` the good cubes of the summation of estimate (2) partition `ℤᵈ` almost surely, and the
weight of the Step 2 sum plus the path weight of the partition has a majorant with moments of
polynomial growth uniformly in the point (`exists_stepTwo_weight_data`): this is the named
hypothesis `DarioStepTwoWeightThree` of `GeneralStepTwoReduce` (`darioStepTwoWeightThree_holds`).
With Lemma 3.5 for the partition into good cubes, in its corrected form and proved
(`darioResamplePartitionThree_holds`), it gives the bound of the Step 2 sum with no hypothesis
(`darioStepTwoSumBoundThree_holds`).
-/

namespace Rigidity.Corrector.GeneralDim

/-- **The probabilistic part of Step 2 of Lemma 3.3 of Dario holds** on `ℤᵈ`, `d ≥ 3`. -/
theorem darioStepTwoWeightThree_holds : DarioStepTwoWeightThree := by
  intro _ _ hd _ hpc hp1 _ hG hGv hGae _ hκ
  exact exists_stepTwo_weight_data hG hGv hd hpc hp1 hGae hκ

/-- **The bound of the Step 2 sum of the proof of Lemma 3.3 of Dario in dimension `d ≥ 3`**, with
no hypothesis. -/
theorem darioStepTwoSumBoundThree_holds : DarioStepTwoSumBoundThree :=
  darioStepTwoSumBoundThree_of_weight darioResamplePartitionThree_holds
    darioStepTwoWeightThree_holds

end Rigidity.Corrector.GeneralDim
