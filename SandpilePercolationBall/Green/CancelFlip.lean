import SandpilePercolationBall.Green.MultiFlip
import SandpilePercolationBall.Percolation.CancelReveal

/-!
# The change of the phase under changes of conductances

Section 5 of the proof, displays `(flip)` and `(walk)`. Let `ω'` agree with the reference `ω` off
an injective family `e` of positions with endpoints in the infinite cluster `V`, which is
unchanged. Let `g` be a symmetric normalized Green function of `ω` with the asymptotics `(dg)`
and a centre with good scales, `Φ`, `Φ'` coordinate lifts of `ω`, `ω'`, and `f` a neutral pole
carried by `S ⊆ V` with potential `u = ∑_y g(·, y) f y`. Write `σ q = [ω' (e q)] - [ω (e q)]`,
`ξ' = D Φ'` and `U = D u`. By the flip formula for lifts, `Φ' = Φ - ∑_q σ q (D_{e q} Φ') G b_{e q}`
up to a constant, and pairing with `f` (neutral, so the constant drops out) and using the
symmetry of `G`,

  `T ⟨f, v · Φ'⟩ - T ⟨f, v · Φ⟩ = -T ∑_q σ q ⟪v, ξ' q⟫ U q`   (`linearPhase_sub_eq_of_flip`).

Projecting the drop system for lifts on `v` gives the drop system for `z q = ⟪v, ξ' q⟫`
(`inner_dropSystem_lift`): `z q' + ∑_q K q' q σ q z q = ⟪v, ξ q'⟫`, `K = mixedKernel g`, which is
symmetric on `V` (`mixedKernel_comm`).

For a reveal, both identities hold for every completion (`RevealData.linearPhase_completion_sub`,
`RevealData.inner_dropSystem_completion`), with the positions the unrevealed bonds.

## Main statements

* `SandpileBall.mixedKernel_comm`: the symmetry of the mixed kernel.
* `SandpileBall.linearPhase_sub_eq_of_flip`: the change of the phase.
* `SandpileBall.inner_dropSystem_lift`: the projected drop system.
* `SandpileBall.RevealData.linearPhase_completion_sub`,
  `SandpileBall.RevealData.inner_dropSystem_completion`: the same for the completions of a reveal.
-/

open Finset Function
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **Symmetry of the mixed kernel.** If `g` is symmetric on `V` and the endpoints of `i` and `j`
lie in `V`, then `K i j = K j i` for `K = mixedKernel g`. -/
theorem mixedKernel_comm {ω : Config d} {g : Site d → Site d → ℝ}
    (hsymm : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) {i j : Bond d}
    (hi : i.1 ∈ infiniteCluster ω ∧ i.1 + unitVec i.2 ∈ infiniteCluster ω)
    (hj : j.1 ∈ infiniteCluster ω ∧ j.1 + unitVec j.2 ∈ infiniteCluster ω) :
    mixedKernel g i j = mixedKernel g j i := by
  simp only [mixedKernel, bondDiff]
  rw [hsymm _ hi.1 _ hj.1, hsymm _ hi.1 _ hj.2, hsymm _ hi.2 _ hj.1, hsymm _ hi.2 _ hj.2]
  ring

section Flip

variable {ι : Type*} [Fintype ι] {e : ι → Bond d} {ω ω' : Config d} {a θ C₀ Cg T₀ : ℝ}
  {g : Site d → Site d → ℝ} {Tg : Site d → ℝ} {z z₁ z₂ : Site d} {Φ Φ' : Site d → Space d}

/-- **The change of the phase.** Under the hypotheses of the flip formula for lifts, for a
neutral pole `f` carried by `S ⊆ V`,
`T ⟨f, v · Φ'⟩ - T ⟨f, v · Φ⟩ = -T ∑_q σ q ⟪v, D_{e q} Φ'⟫ D_{e q} u`, `u = ∑_y g(·, y) f y`. -/
theorem linearPhase_sub_eq_of_flip (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g Tg)
    (hsymm : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x)
    (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ Tg z s) (he : Injective e)
    (hJ : ∀ j ∉ Set.range e, ω' j = ω j)
    (hJV : ∀ q, (e q).1 ∈ infiniteCluster ω ∧ (e q).1 + unitVec (e q).2 ∈ infiniteCluster ω)
    (hV : infiniteCluster ω' = infiniteCluster ω) (hΦ : IsCoordinateLift ω z₁ Φ)
    (hΦ' : IsCoordinateLift ω' z₂ Φ') {S : Finset (Site d)}
    (hS : ∀ y ∈ S, y ∈ infiniteCluster ω) {f : Site d → ℝ} (hf : ∑ y ∈ S, f y = 0) (T : ℝ)
    (v : Space d) :
    linearPhase T v S f Φ' - linearPhase T v S f Φ =
      -T * ∑ q, flipSign ω ω' (e q) * ⟪v, bondIncr Φ' (e q)⟫ *
        bondDiff (fun x => ∑ y ∈ S, g x y * f y) (e q) := by
  classical
  have hJV' : ∀ j ∈ univ.image e, j.1 ∈ infiniteCluster ω ∧
      j.1 + unitVec j.2 ∈ infiniteCluster ω := fun j hj => by
    obtain ⟨q, -, rfl⟩ := mem_image.1 hj
    exact hJV q
  obtain ⟨c, hc⟩ := flip_formula_lift_greenFunction hd ha hθ C₀ Cg hg hG hgood
    (forall_notMem_image_univ hJ) hJV' hV hΦ hΦ'
  set A : ι → ℝ := fun q => flipSign ω ω' (e q) * ⟪v, bondIncr Φ' (e q)⟫ with hA
  have hy : ∀ y ∈ S, ⟪v, Φ' y⟫ - ⟪v, Φ y⟫ =
      -∑ q, A q * (g y (e q).1 - g y ((e q).1 + unitVec (e q).2)) + ⟪v, c⟫ := by
    intro y hyS
    rw [hc y (hS y hyS), inner_add_right, inner_sub_right, inner_sum,
      sum_image fun p _ q _ h => he h]
    have : ∑ q, ⟪v, (flipSign ω ω' (e q) * (g y (e q).1 - g y ((e q).1 + unitVec (e q).2))) •
        (Φ' (e q).1 - Φ' ((e q).1 + unitVec (e q).2))⟫ =
        ∑ q, A q * (g y (e q).1 - g y ((e q).1 + unitVec (e q).2)) :=
      sum_congr rfl fun q _ => by rw [inner_smul_right, hA]; simp only [bondIncr]; ring
    rw [this]
    ring
  have hsum : ∑ y ∈ S, f y * (⟪v, Φ' y⟫ - ⟪v, Φ y⟫) =
      -∑ q, A q * bondDiff (fun x => ∑ y ∈ S, g x y * f y) (e q) := by
    rw [sum_congr rfl fun y hyS => by rw [hy y hyS]]
    have e₁ : ∑ y ∈ S, f y * (-∑ q, A q * (g y (e q).1 - g y ((e q).1 + unitVec (e q).2)) +
        ⟪v, c⟫) = -∑ q, A q * ∑ y ∈ S, f y * (g y (e q).1 -
          g y ((e q).1 + unitVec (e q).2)) + ⟪v, c⟫ * ∑ y ∈ S, f y := by
      simp only [mul_add, sum_add_distrib, mul_neg, sum_neg_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      · congr 1
        exact sum_congr rfl fun q _ => sum_congr rfl fun y _ => by ring
      · exact sum_congr rfl fun y _ => by ring
    rw [e₁, hf, mul_zero, add_zero]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    congr 1
    simp only [bondDiff, ← sum_sub_distrib]
    refine sum_congr rfl fun y hyS => ?_
    rw [hsymm _ (hS y hyS) _ (hJV q).1, hsymm _ (hS y hyS) _ (hJV q).2]
    ring
  simp only [linearPhase]
  rw [← mul_sub, ← sum_sub_distrib]
  have : ∑ y ∈ S, (f y * ⟪v, Φ' y⟫ - f y * ⟪v, Φ y⟫) =
      ∑ y ∈ S, f y * (⟪v, Φ' y⟫ - ⟪v, Φ y⟫) := sum_congr rfl fun y _ => by ring
  rw [this, hsum]
  simp only [hA]
  ring

/-- **The projected drop system.** Under the hypotheses of `dropSystem_lift`, the drops
`z q = ⟪v, D_{e q} Φ'⟫` satisfy `z q' + ∑_q K (e q') (e q) σ q z q = ⟪v, D_{e q'} Φ⟫`,
`K = mixedKernel g`. -/
theorem inner_dropSystem_lift (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g Tg)
    (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ Tg z s) (he : Injective e)
    (hJ : ∀ j ∉ Set.range e, ω' j = ω j)
    (hJV : ∀ q, (e q).1 ∈ infiniteCluster ω ∧ (e q).1 + unitVec (e q).2 ∈ infiniteCluster ω)
    (hV : infiniteCluster ω' = infiniteCluster ω) (hΦ : IsCoordinateLift ω z₁ Φ)
    (hΦ' : IsCoordinateLift ω' z₂ Φ') (v : Space d) (q' : ι) :
    ⟪v, bondIncr Φ' (e q')⟫ + ∑ q, mixedKernel g (e q') (e q) * flipSign ω ω' (e q) *
      ⟪v, bondIncr Φ' (e q)⟫ = ⟪v, bondIncr Φ (e q')⟫ := by
  have h := dropSystem_lift hd ha hθ C₀ Cg hg hG hgood he hJ hJV hV hΦ hΦ' (hJV q').1
    (hJV q').2
  rw [← h, inner_add_right, inner_sum]
  simp only [inner_smul_right]

end Flip

namespace RevealData

variable (rd : RevealData d)

lemma completion_apply_of_notMem (x : rd.unrevealed → Bool) {j : Bond d}
    (hj : j ∉ Set.range (Subtype.val : rd.unrevealed → Bond d)) : rd.completion x j = rd.ω₀ j :=
  overwrite_apply_of_notMem x fun h => hj ⟨⟨j, h⟩, rfl⟩

lemma infiniteCluster_completion (x : rd.unrevealed → Bool) :
    infiniteCluster (rd.completion x) = infiniteCluster rd.ω₀ :=
  infiniteCluster_overwrite_retainedBondsInCluster x

lemma mem_infiniteCluster_of_mem_unrevealed (q : rd.unrevealed) :
    (q : Bond d).1 ∈ infiniteCluster rd.ω₀ ∧
      (q : Bond d).1 + unitVec (q : Bond d).2 ∈ infiniteCluster rd.ω₀ :=
  mem_infiniteCluster_of_mem_retainedBondsInCluster q.2

variable {a θ C₀ Cg T₀ : ℝ} {g : Site d → Site d → ℝ} {Tg : Site d → ℝ} {z z₁ z₂ : Site d}
  {Φ Φ' : Site d → Space d}

/-- **The change of the phase on a completion.** -/
theorem linearPhase_completion_sub (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (hg : IsNormalizedGreenFunction d a rd.ω₀ g) (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg)
    (hsymm : ∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x)
    (hgood : ∀ s ≥ T₀, IsGoodScale rd.ω₀ θ C₀ Tg z s) (x : rd.unrevealed → Bool)
    (hΦ : IsCoordinateLift rd.ω₀ z₁ Φ) (hΦ' : IsCoordinateLift (rd.completion x) z₂ Φ')
    {S : Finset (Site d)} (hS : ∀ y ∈ S, y ∈ infiniteCluster rd.ω₀) {f : Site d → ℝ}
    (hf : ∑ y ∈ S, f y = 0) (T : ℝ) (v : Space d) :
    linearPhase T v S f Φ' - linearPhase T v S f Φ =
      -T * ∑ q : rd.unrevealed, flipSign rd.ω₀ (rd.completion x) q * ⟪v, bondIncr Φ' q⟫ *
        bondDiff (fun x => ∑ y ∈ S, g x y * f y) q :=
  linearPhase_sub_eq_of_flip hd ha hθ hg hG hsymm hgood Subtype.val_injective
    (fun _ hj => rd.completion_apply_of_notMem x hj) rd.mem_infiniteCluster_of_mem_unrevealed
    (rd.infiniteCluster_completion x) hΦ hΦ' hS hf T v

/-- **The projected drop system on a completion.** -/
theorem inner_dropSystem_completion (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (hg : IsNormalizedGreenFunction d a rd.ω₀ g) (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg)
    (hgood : ∀ s ≥ T₀, IsGoodScale rd.ω₀ θ C₀ Tg z s) (x : rd.unrevealed → Bool)
    (hΦ : IsCoordinateLift rd.ω₀ z₁ Φ) (hΦ' : IsCoordinateLift (rd.completion x) z₂ Φ')
    (v : Space d) (q' : rd.unrevealed) :
    ⟪v, bondIncr Φ' q'⟫ + ∑ q : rd.unrevealed, mixedKernel g q' q *
      flipSign rd.ω₀ (rd.completion x) q * ⟪v, bondIncr Φ' q⟫ = ⟪v, bondIncr Φ q'⟫ :=
  inner_dropSystem_lift hd ha hθ hg hG hgood Subtype.val_injective
    (fun _ hj => rd.completion_apply_of_notMem x hj) rd.mem_infiniteCluster_of_mem_unrevealed
    (rd.infiniteCluster_completion x) hΦ hΦ' v q'

end RevealData

end SandpileBall
