import SandpilePercolationBall.Percolation.CancelDrop
import SandpilePercolationBall.Green.CancelKernel
import SandpilePercolationBall.Green.MixedKernelGradient

/-!
# Kernel bounds at the unrevealed bonds

At the unrevealed bonds of a reveal, which are `d₀`-separated, the mixed kernel of the normalized
Green function decays like the mesh kernel, has the mixed asymptotics `(mixed)` (step F2), and
the lift increments are bounded, as soon as the sites of the unrevealed bonds have good scales
from `T₀` on and `T₀² ≤ d₀`.
-/

open Finset
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **Kernel bounds at the unrevealed bonds.** There are `C ≥ 0` and `T₁ ≥ 2` such that, for a
reveal whose reference `ω₀` has a symmetric normalized Green function `g` with the asymptotics
`(dg)`, for `T₀ ≥ T₁` with `T₀² ≤ d₀`, good scales from `T₀` on at the sites of the unrevealed
bonds, and a coordinate lift `Φ` of `ω₀`: for distinct unrevealed bonds `p, q`,
`|K_pq| ≤ C T₀² (d₀ ∨ |y_p - y_q|)^{-d}`, the mixed asymptotics
`|K_pq - (⟪ξ_p, ξ_q⟫ - d ⟪ξ_p, e⟫ ⟪ξ_q, e⟫) / (d |B_1| a |y_p - y_q|^d)| ≤
C T₀² |y_p - y_q|^{-d - 1/128}` hold with `ξ = Φ`-increments and `e = (y_p - y_q) / |y_p - y_q|`,
and the increments satisfy `|ξ_q| ≤ C T₀`. -/
theorem RevealData.exists_unrevealed_bounds (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (rd : RevealData d) (g : Site d → Site d → ℝ)
      (Tg : Site d → ℝ) (T₀ : ℝ) (Φ : Site d → Space d),
      IsNormalizedGreenFunction d a rd.ω₀ g → HasGreenAsymptotics d a Cg rd.ω₀ g Tg →
      (∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x) →
      T₁ ≤ T₀ → 0 < (meshSpacing rd.D : ℝ) → T₀ ^ 2 ≤ (meshSpacing rd.D : ℝ) →
      (∀ q : rd.unrevealed, ∀ s ≥ T₀, IsGoodScale rd.ω₀ θ C₀ Tg (q : Bond d).1 s) →
      IsCoordinateLift rd.ω₀ 0 Φ →
      (∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
        C * T₀ ^ 2 * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q) ∧
      (∀ p q : rd.unrevealed, p ≠ q →
        |mixedKernel g p q - (⟪bondIncr Φ p, bondIncr Φ q⟫ -
            d * ⟪bondIncr Φ p, (dist (rd.unrevealedPos p) (rd.unrevealedPos q))⁻¹ •
                (rd.unrevealedPos p - rd.unrevealedPos q)⟫ *
              ⟪bondIncr Φ q, (dist (rd.unrevealedPos p) (rd.unrevealedPos q))⁻¹ •
                (rd.unrevealedPos p - rd.unrevealedPos q)⟫) /
            (d * unitBallVolume d * a * dist (rd.unrevealedPos p) (rd.unrevealedPos q) ^ d)| ≤
          C * T₀ ^ 2 * dist (rd.unrevealedPos p) (rd.unrevealedPos q) ^ (-(d : ℝ) - 1 / 128)) ∧
      ∀ q : rd.unrevealed, ‖bondIncr Φ q‖ ≤ C * T₀ := by
  obtain ⟨Cm, Tm, hCm, hTm, hmix⟩ := exists_abs_bondDiff_bondDiff_green_sub_le hd ha hθ C₀ Cg
  obtain ⟨Ck, Tk, hCk, hTk, hkd⟩ := exists_abs_mixedKernel_le hd ha hθ C₀ Cg
  obtain ⟨Cl, Tl, hCl, hTl, hlift⟩ := exists_lift_bounds hd ha hθ C₀ Cg
  refine ⟨max (max Cm Ck) Cl, max (max Tm Tk) Tl, le_max_of_le_right hCl,
    le_max_of_le_right hTl, fun rd g Tg T₀ Φ hg hG hsymm hT₀ hd₀ hT₀d hgood hΦ => ?_⟩
  have hT₀0 : 0 ≤ T₀ := by linarith [le_max_right (max Tm Tk) Tl]
  have hTmT₀ : Tm ≤ T₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hT₀)
  have hTkT₀ : Tk ≤ T₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hT₀)
  have hTlT₀ : Tl ≤ T₀ := (le_max_right _ _).trans hT₀
  have hCmC : Cm ≤ max (max Cm Ck) Cl := (le_max_left _ _).trans (le_max_left _ _)
  have hCkC : Ck ≤ max (max Cm Ck) Cl := (le_max_right _ _).trans (le_max_left _ _)
  have hClC : Cl ≤ max (max Cm Ck) Cl := le_max_right _ _
  have hsep : ∀ p q : rd.unrevealed, p ≠ q → (meshSpacing rd.D : ℝ) ≤
      dist (rd.unrevealedPos p) (rd.unrevealedPos q) := fun p q hpq =>
    rd.meshSpacing_le_dist p.2 q.2 fun h => hpq (Subtype.ext h)
  have hV := fun q : rd.unrevealed => rd.mem_infiniteCluster_of_mem_unrevealed q
  have hT₀2 : 0 ≤ T₀ ^ 2 := sq_nonneg _
  refine ⟨fun p q hpq => ?_, fun p q hpq => ?_, fun q => ?_⟩
  · have h := hkd rd.ω₀ g Tg hg hG hsymm p q T₀ hTkT₀ (hgood p) (hgood q) (hV p).1 (hV p).2
      (hV q).1 (hV q).2 0 Φ hΦ (hT₀d.trans (hsep p q hpq))
    have h' := abs_mixedKernel_le_meshKernel (e := Subtype.val) h (hsep p q hpq) hd₀
    refine h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCkC hT₀2) ?_)
    simp only [meshKernel]
    positivity
  · have h := hmix rd.ω₀ g Tg hg hG hsymm p q T₀ hTmT₀ (hgood p) (hgood q) (hV p).1 (hV p).2
      (hV q).1 (hV q).2 0 Φ hΦ (hT₀d.trans (hsep p q hpq))
    rw [← mixedKernel_eq_bondDiff_bondDiff] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmC hT₀2) ?_)
    exact Real.rpow_nonneg dist_nonneg _
  · have h := (hlift rd.ω₀ g Tg hg hG _ T₀ hTlT₀ (hgood q) (hV q).1 0 Φ hΦ).1 _ (hV q).2
      (dist_toEuclidean_add_unitVec _ _).le
    exact h.trans (mul_le_mul_of_nonneg_right hClC hT₀0)

end SandpileBall
