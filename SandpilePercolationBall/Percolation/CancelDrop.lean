import SandpilePercolationBall.Green.CancelWalk
import SandpilePercolationBall.Green.MultiFlipSecondRef
import SandpilePercolationBall.Percolation.CancelMesh

/-!
# The drop system on the unrevealed bonds

Section 5 of the proof, steps F6 and F7. Let `g` be the normalized Green function of the
reference `ω₀` of a reveal, and `K = D D g` its mixed kernel on the unrevealed bonds. The
unrevealed bonds are `d₀`-separated, with `d₀ = ⌈D^{0.04}⌉`, and their lower endpoints lie at
mutual distance at most `Diam = 2 √d D²`. Every unrevealed bond has a bypass of length at most `B`
in `ω₀`, so `1 / (1 + B) ≤ 1 + K j j σ j` for every change `σ` (the bypass bound). If
`|K p q| ≤ P (d₀ ∨ |x_p - x_q|)^{-d}` off the diagonal and `2 P ρ ≤ 1 / (1 + B)` for
`ρ = meshBound d d₀ Diam`, then the drop system of every configuration `ω'` relative to `ω₀` on the
unrevealed bonds satisfies the bounds `IsDropSystemBound` (`RevealData.isDropSystemBound`).

At an open unrevealed bond `j`, closing `j` gives `σ j = -1`, so `0 ≤ K j j ≤ 1 - 1 / (1 + B)`
(`RevealData.mixedKernel_self_bounds`).
-/

open Finset Function

namespace SandpileBall

variable {d : ℕ}

namespace RevealData

variable (rd : RevealData d) {a : ℝ} {g : Site d → Site d → ℝ}

/-- The Euclidean positions of the lower endpoints of the unrevealed bonds. -/
noncomputable def unrevealedPos (q : rd.unrevealed) : Space d := toEuclidean (q : Bond d).1

/-- **The bypass bound on the unrevealed bonds.** -/
theorem one_div_le_one_add_mixedKernel (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a rd.ω₀ g)
    (ω' : Config d) (q : rd.unrevealed) :
    1 / (1 + (rd.B : ℝ)) ≤ 1 + mixedKernel g q q * flipSign rd.ω₀ ω' q := by
  obtain ⟨h₁, h₂⟩ := rd.mem_infiniteCluster_of_mem_unrevealed q
  exact hg.one_div_le_one_add_mixedKernel_mul_flipSign hd h₁ h₂ (Nat.cast_nonneg _)
    fun _ _ => rd.exists_bypass_of_mem_unrevealed q.2

/-- **The diagonal of the kernel at an open unrevealed bond**: `0 ≤ K j j ≤ 1 - 1 / (1 + B)`. -/
theorem mixedKernel_self_bounds (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a rd.ω₀ g)
    (q : rd.unrevealed) (hq : rd.ω₀ q = true) :
    0 ≤ mixedKernel g q q ∧ mixedKernel g q q ≤ 1 - 1 / (1 + (rd.B : ℝ)) := by
  obtain ⟨h₁, h₂⟩ := rd.mem_infiniteCluster_of_mem_unrevealed q
  refine ⟨hg.mixedKernel_self_nonneg hd h₁ h₂, ?_⟩
  have h := rd.one_div_le_one_add_mixedKernel hd hg (Function.update rd.ω₀ q false) q
  have hσ : flipSign rd.ω₀ (Function.update rd.ω₀ q false) q = -1 := by
    simp only [flipSign, Function.update_self, hq, Bool.false_eq_true, ↓reduceIte]
    norm_num
  rw [hσ] at h
  linarith

/-- **The drop system on the unrevealed bonds.** If the mixed kernel of the reference satisfies
`|K p q| ≤ P (d₀ ∨ |x_p - x_q|)^{-d}` for distinct unrevealed bonds, `d₀ = ⌈D^{0.04}⌉ > 0`,
`d₀ ≤ Diam = 2 √d D²` and `2 P ρ ≤ 1 / (1 + B)` with `ρ = meshBound d d₀ Diam`, then for every
configuration `ω'` the drop system of the changes from `ω₀` to `ω'` satisfies `IsDropSystemBound`
with the mesh kernel. -/
theorem isDropSystemBound (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {P : ℝ}
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ≤
      1 / (1 + (rd.B : ℝ))) (ω' : Config d) :
    IsDropSystemBound (fun p q : rd.unrevealed => mixedKernel g p q)
      (fun q : rd.unrevealed => flipSign rd.ω₀ ω' q)
      (meshKernel rd.unrevealedPos (meshSpacing rd.D) d) (1 / (1 + (rd.B : ℝ))) P
      (meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2)) :=
  isDropSystemBound_of_mesh (e := Subtype.val) hd₀
    (fun p q hpq => rd.meshSpacing_le_dist p.2 q.2 fun h => hpq (Subtype.ext h))
    (fun p q => rd.dist_le_of_mem_unrevealed p.2 q.2) hd₀D hP (Nat.cast_nonneg _) hoff
    (rd.one_div_le_one_add_mixedKernel hd hg ω') hsmall

end RevealData

end SandpileBall
