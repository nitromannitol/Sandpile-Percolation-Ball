/- Vendored from https://github.com/nitromannitol/Percolation-Cluster-Homogenization at commit 51e38b875e2fdebe3a4ec08b84595ff060be59ea,
   file `PercolationClusterHomogenization/Vendor/CriticalPercolation/ProductMeasure/MeasurableSetRestrict.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
/- Adapted from OpenAI's math repository (https://github.com/openai/math), commit 4eaee875,
   file lean/OAI/Probability/CriticalPercolation/ProductMeasure/MeasurableSetRestrict.lean, Apache License 2.0;
   changes: the module path is PercolationClusterHomogenization.Vendor.CriticalPercolation.ProductMeasure.MeasurableSetRestrict in place of OAI.Probability.CriticalPercolation.ProductMeasure.MeasurableSetRestrict, and the module paths of local imports are changed in the same way; a module docstring is added; in proofs, `Set.mem_ofPred_eq` and `Measurable.of_eval` are replaced by `Set.mem_setOf_eq` and `measurable_pi_iff.mpr` respectively; statements are unchanged. -/
import Mathlib
import PercolationClusterHomogenization.Vendor.CriticalPercolation.ProductMeasure.FiniteOpenWitness

/-!
# Measurable Set Restrict

Results on measurable set restrict for Bernoulli percolation on bond graphs.
-/

namespace OAI

section
section
open scoped BigOperators
open scoped Classical ENNReal
open Set
open Set MeasureTheory ProbabilityTheory
open scoped Classical
open Filter Topology
open scoped Topology Classical
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology

namespace CriticalPercolation.BernoulliProduct
variable {E : Type*}

lemma measurableSet_restrict (s : Set E) (hs : s.Finite) (A : Set (Set E)) :
    MeasurableSet {ω | s ∩ ω ∈ A} := by
  let := hs.fintype
  have hf : Measurable (fun ω : Set E => (Subtype.val ⁻¹' ω : Set s)) :=
    measurable_pi_iff.mpr (fun edge => measurable_set_mem edge.val)
  have he : {ω : Set E | s ∩ ω ∈ A} =
      (fun ω : Set E => (Subtype.val ⁻¹' ω : Set s)) ⁻¹'
        {u : Set s | Subtype.val '' u ∈ A} := by
    ext ω
    have hi : Subtype.val '' (Subtype.val ⁻¹' ω : Set s) = s ∩ ω := by
      ext e
      simp
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hi]
  rw [he]
  exact hf (.of_discrete)

lemma measurableSet_finiteWitness [Countable E] (A : Set (Set E))
    (hmono : IsUpperSet A) (hw : HasFiniteOpenWitness A) : MeasurableSet A := by
  let K := (Set.to_countable (Set.univ : Set E)).finiteExhaustion
  rw [← finiteWitness_exhaustion A hmono hw K]
  exact MeasurableSet.iUnion fun n => measurableSet_restrict (K n) (K.finite n) A

end CriticalPercolation.BernoulliProduct

end
end

end OAI
