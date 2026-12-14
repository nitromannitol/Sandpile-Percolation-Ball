/- Vendored from https://github.com/nitromannitol/Percolation-Cluster-Homogenization at commit 51e38b875e2fdebe3a4ec08b84595ff060be59ea,
   file `PercolationClusterHomogenization/Vendor/CriticalPercolation/GraphGeometry/OpenGraphInsert.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
/- Adapted from OpenAI's math repository (https://github.com/openai/math), commit 4eaee875,
   file lean/OAI/Probability/CriticalPercolation/GraphGeometry/OpenGraphInsert.lean, Apache License 2.0;
   changes: the module path is PercolationClusterHomogenization.Vendor.CriticalPercolation.GraphGeometry.OpenGraphInsert in place of OAI.Probability.CriticalPercolation.GraphGeometry.OpenGraphInsert, and the module paths of local imports are changed in the same way; a module docstring is added; statements and proofs are unchanged. -/
import Mathlib
import PercolationClusterHomogenization.Vendor.CriticalPercolation.Model

/-!
# Open Graph Insert

Results on open graph insert for Bernoulli percolation on bond graphs.
-/

namespace OAI

section
section
open Set MeasureTheory ProbabilityTheory
open Set
open scoped BigOperators
open scoped Classical

namespace CriticalPercolation.BondGraph
variable {V E : Type*}

lemma openGraph_insert (G : BondGraph V E) (s : Set E) (e : E) (a b : V)
    (he : G.ends e = s(a,b)) :
    G.openGraph (insert e s) = G.openGraph s ⊔ SimpleGraph.edge a b := by
  rw [openGraph,Set.image_insert_eq,he,← Set.singleton_union,SimpleGraph.fromEdgeSet_union]
  exact sup_comm _ _

lemma openGraph_delete_eq_update (G : BondGraph V E) [DecidableEq E]
    (ω : E → Bool) (f : E) :
    G.openGraph {e | e ≠ f ∧ ω e = true} =
      G.openGraph {e | Function.update ω f false e = true} := by
  congr 1
  ext e
  by_cases he : e = f
  · subst e; simp
  · simp [he]

lemma openGraph_delete_sup (G : BondGraph V E) (ω : E → Bool)
    (f : E) (a z : V) (hf : ω f = true) (he : G.ends f = s(a,z)) :
    G.openGraph {e | ω e = true} =
      G.openGraph {e | e ≠ f ∧ ω e = true} ⊔ SimpleGraph.edge a z := by
  have hh : {e | ω e = true} = insert f {e | e ≠ f ∧ ω e = true} := by
    ext e
    by_cases h : e = f
    · subst e; simp [hf]
    · simp [h]
  rw [hh,openGraph_insert G _ _ _ _ he]
end CriticalPercolation.BondGraph

end
end

end OAI
