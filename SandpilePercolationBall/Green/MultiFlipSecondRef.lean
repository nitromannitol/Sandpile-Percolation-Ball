import SandpilePercolationBall.Green.MultiFlip
import SandpilePercolationBall.Green.MultiFlipPacking

/-!
# How much drops change when separated bonds change

Let `ω'` be obtained from `ω` by changing the states of some of the bonds `e q`, `q ∈ ι`, without
changing the infinite cluster, and let `σ q = [ω' (e q)] - [ω (e q)]`. Let the first endpoints of
the bonds be at mutual distance at least `d₀` and at most `Diam`, let
`C q q' = (d₀ ∨ |x q - x q'|)^{-d}`, and let `ρ = meshBound d d₀ Diam`, which is
`O(d₀^{-d} log (Diam / d₀))`. Suppose that `1 + K q q σ q ≥ 1 / (1 + B)`, that
`|K q q'| ≤ P C q q'` for `q ≠ q'`, and that `2 P ρ ≤ 1 / (1 + B)`, where `K` is the kernel of
`ω`. Then at the bonds `e p`, `e p'` which did not change:

* the drop of a potential changes by at most `2 (1 + B)² P ρ M`, where `M` bounds its drops at
  the changed bonds;
* the drop of the harmonic coordinates changes by at most `2 (1 + B)² P ρ M_ξ`;
* the kernel changes by at most `2 (1 + B)² P² ρ C p p'`;

and the same holds on a finite set `D`.
-/

open Finset Function

namespace SandpileBall

variable {d : ℕ} {ι : Type*} {e : ι → Bond d} {ω ω' : Config d}

/-- **The hypotheses of the perturbation bounds for separated bonds.** Let the first endpoints of
the bonds `e q` be at mutual distance at least `d₀` and at most `Diam`, let `|K p q| ≤ P C p q`
for `p ≠ q`, let `1 / (1 + B) ≤ 1 + K p p σ p`, and let `2 P ρ ≤ 1 / (1 + B)`, where
`ρ = meshBound d d₀ Diam`. Then `IsDropSystemBound` holds. -/
theorem isDropSystemBound_of_mesh [Fintype ι] {K : ι → ι → ℝ} {d₀ Diam P B : ℝ} (hd₀ : 0 < d₀)
    (hsep : ∀ p q, p ≠ q → d₀ ≤ dist (toEuclidean (e p).1) (toEuclidean (e q).1))
    (hdiam : ∀ p q, dist (toEuclidean (e p).1) (toEuclidean (e q).1) ≤ Diam) (hd₀D : d₀ ≤ Diam)
    (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hoff : ∀ p q, p ≠ q → |K p q| ≤ P * meshKernel (fun q => toEuclidean (e q).1) d₀ d p q)
    (hdiag : ∀ p, 1 / (1 + B) ≤ 1 + K p p * flipSign ω ω' (e p))
    (hsmall : 2 * P * meshBound d d₀ Diam ≤ 1 / (1 + B)) :
    IsDropSystemBound K (fun q => flipSign ω ω' (e q))
      (meshKernel (fun q => toEuclidean (e q).1) d₀ d) (1 / (1 + B)) P (meshBound d d₀ Diam) := by
  have hn : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have h := isDropSystemBound_meshKernel (E := Space d) (x := fun q => toEuclidean (e q).1)
    (K := K) (σ := fun q => flipSign ω ω' (e q)) hd₀ hsep hdiam hd₀D (by positivity) hP
    (fun q => abs_flipSign_le_one ω ω' (e q)) hdiag (by rw [hn]; exact hoff)
    (by rw [hn]; exact hsmall)
  rwa [hn] at h

/-- `X / (1 / (1 + B))² = (1 + B)² X`. -/
private lemma div_one_div_sq (X B : ℝ) : X / (1 / (1 + B)) ^ 2 = (1 + B) ^ 2 * X := by
  rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

/-- **Change of the drops of potentials and of the kernel.** Assume the hypotheses of
`isDropSystemBound_of_mesh` for `K = mixedKernel g`, and let `u`, `u'` be the potentials of a
neutral charge for `ω`, `ω'`, with `|D_{e q} u| ≤ M` at the changed bonds. Then at the unchanged
bonds, `|D_{e p} u' - D_{e p} u| ≤ 2 (1 + B)² P ρ M` and
`|K' (e p) (e p') - K (e p) (e p')| ≤ 2 (1 + B)² P² ρ C p p'`, where `K' = mixedKernel g'`. -/
theorem second_reference_greenFunction [Finite ι] (hd : 2 ≤ d) {a : ℝ} {g g' : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hg' : IsNormalizedGreenFunction d a ω' g')
    (hV : infiniteCluster ω' = infiniteCluster ω) (he : Injective e)
    (hJ : ∀ j ∉ Set.range e, ω' j = ω j)
    (hJV : ∀ q, (e q).1 ∈ infiniteCluster ω ∧ (e q).1 + unitVec (e q).2 ∈ infiniteCluster ω)
    {d₀ Diam P B : ℝ} (hd₀ : 0 < d₀)
    (hsep : ∀ p q, p ≠ q → d₀ ≤ dist (toEuclidean (e p).1) (toEuclidean (e q).1))
    (hdiam : ∀ p q, dist (toEuclidean (e p).1) (toEuclidean (e q).1) ≤ Diam) (hd₀D : d₀ ≤ Diam)
    (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hoff : ∀ p q, p ≠ q → |mixedKernel g (e p) (e q)| ≤
      P * meshKernel (fun q => toEuclidean (e q).1) d₀ d p q)
    (hdiag : ∀ p, 1 / (1 + B) ≤ 1 + mixedKernel g (e p) (e p) * flipSign ω ω' (e p))
    (hsmall : 2 * P * meshBound d d₀ Diam ≤ 1 / (1 + B)) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ} (hf : ∑ y ∈ S, f y = 0)
    {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ q, flipSign ω ω' (e q) ≠ 0 →
      |bondDiff (fun z => ∑ y ∈ S, g z y * f y) (e q)| ≤ M) :
    (∀ p, flipSign ω ω' (e p) = 0 →
      |bondDiff (fun z => ∑ y ∈ S, g' z y * f y) (e p) -
        bondDiff (fun z => ∑ y ∈ S, g z y * f y) (e p)| ≤
        2 * (1 + B) ^ 2 * P * meshBound d d₀ Diam * M) ∧
    ∀ p p', flipSign ω ω' (e p) = 0 → flipSign ω ω' (e p') = 0 →
      |mixedKernel g' (e p) (e p') - mixedKernel g (e p) (e p')| ≤
        2 * (1 + B) ^ 2 * P ^ 2 * meshBound d d₀ Diam *
          meshKernel (fun q => toEuclidean (e q).1) d₀ d p p' := by
  have := Fintype.ofFinite ι
  have hsys := isDropSystemBound_of_mesh hd₀ hsep hdiam hd₀D hP hB hoff hdiag hsmall
  refine ⟨fun p hp => ?_, fun p p' hp hp' => ?_⟩
  · have key := hsys.abs_drop_sub_le
      (z := fun q => bondDiff (fun z => ∑ y ∈ S, g' z y * f y) (e q))
      (w := fun q => bondDiff (fun z => ∑ y ∈ S, g z y * f y) (e q))
      (fun q => dropSystem_greenFunction hd hg hg' hV he hJ hJV hS hf (hJV q).1 (hJV q).2) hM₀
      hM hp
    rw [div_one_div_sq] at key
    linarith
  · have key := hsys.abs_kernel_sub_le (K' := fun q q' => mixedKernel g' (e q) (e q'))
      (fun q q' => dropSystem_mixedKernel hd hg hg' hV he hJ hJV (hJV q).1 (hJV q).2
        (hJV q').1 (hJV q').2) hp hp'
    rw [div_one_div_sq] at key
    linarith

/-- **Change of the drops of the harmonic coordinates.** Assume the hypotheses of
`isDropSystemBound_of_mesh` for `K = mixedKernel g`, with `‖ξ q‖ ≤ M` at the changed bonds,
where `ξ = D Φ`. Then at the unchanged bonds `‖ξ' p - ξ p‖ ≤ 2 (1 + B)² P ρ M`, where
`ξ' = D Φ'`. -/
theorem second_reference_lift [Finite ι] {a θ : ℝ} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    {z : Site d} {T₀ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) (he : Injective e)
    (hJ : ∀ j ∉ Set.range e, ω' j = ω j)
    (hJV : ∀ q, (e q).1 ∈ infiniteCluster ω ∧ (e q).1 + unitVec (e q).2 ∈ infiniteCluster ω)
    (hV : infiniteCluster ω' = infiniteCluster ω) {z₁ z₂ : Site d} {Φ Φ' : Site d → Space d}
    (hΦ : IsCoordinateLift ω z₁ Φ) (hΦ' : IsCoordinateLift ω' z₂ Φ') {d₀ Diam P B : ℝ}
    (hd₀ : 0 < d₀) (hsep : ∀ p q, p ≠ q → d₀ ≤ dist (toEuclidean (e p).1) (toEuclidean (e q).1))
    (hdiam : ∀ p q, dist (toEuclidean (e p).1) (toEuclidean (e q).1) ≤ Diam) (hd₀D : d₀ ≤ Diam)
    (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hoff : ∀ p q, p ≠ q → |mixedKernel g (e p) (e q)| ≤
      P * meshKernel (fun q => toEuclidean (e q).1) d₀ d p q)
    (hdiag : ∀ p, 1 / (1 + B) ≤ 1 + mixedKernel g (e p) (e p) * flipSign ω ω' (e p))
    (hsmall : 2 * P * meshBound d d₀ Diam ≤ 1 / (1 + B)) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ q, flipSign ω ω' (e q) ≠ 0 → ‖bondIncr Φ (e q)‖ ≤ M) (p : ι)
    (hp : flipSign ω ω' (e p) = 0) :
    ‖bondIncr Φ' (e p) - bondIncr Φ (e p)‖ ≤ 2 * (1 + B) ^ 2 * P * meshBound d d₀ Diam * M := by
  have := Fintype.ofFinite ι
  have hsys := isDropSystemBound_of_mesh hd₀ hsep hdiam hd₀D hP hB hoff hdiag hsmall
  have key := hsys.norm_drop_sub_le (z := fun q => bondIncr Φ' (e q))
    (w := fun q => bondIncr Φ (e q))
    (fun q => dropSystem_lift hd ha hθ C₀ Cg hg hG hgood he hJ hJV hV hΦ hΦ' (hJV q).1 (hJV q).2)
    hM₀ hM hp
  rw [div_one_div_sq] at key
  linarith

/-- **Changes on a finite set.** Assume the hypotheses of `isDropSystemBound_of_mesh` for
`K^D = killedKernel ω D`, and let `|D_{e q} G_D f| ≤ M` at the changed bonds. Then at the
unchanged bonds, `|D_{e p} G'_D f - D_{e p} G_D f| ≤ 2 (1 + B)² P ρ M` and
`|K'^D (e p) (e p') - K^D (e p) (e p')| ≤ 2 (1 + B)² P² ρ C p p'`, where
`K'^D = killedKernel ω' D`. -/
theorem second_reference_killed [Finite ι] {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (hD' : (D : Set (Site d)) ⊆ infiniteCluster ω')
    (he : Injective e) (hJ : ∀ j ∉ Set.range e, ω' j = ω j) {d₀ Diam P B : ℝ} (hd₀ : 0 < d₀)
    (hsep : ∀ p q, p ≠ q → d₀ ≤ dist (toEuclidean (e p).1) (toEuclidean (e q).1))
    (hdiam : ∀ p q, dist (toEuclidean (e p).1) (toEuclidean (e q).1) ≤ Diam) (hd₀D : d₀ ≤ Diam)
    (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hoff : ∀ p q, p ≠ q → |killedKernel ω D (e p) (e q)| ≤
      P * meshKernel (fun q => toEuclidean (e q).1) d₀ d p q)
    (hdiag : ∀ p, 1 / (1 + B) ≤ 1 + killedKernel ω D (e p) (e p) * flipSign ω ω' (e p))
    (hsmall : 2 * P * meshBound d d₀ Diam ≤ 1 / (1 + B)) (f : Site d → ℝ) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ q, flipSign ω ω' (e q) ≠ 0 → |bondDiff (killedPotential ω D f) (e q)| ≤ M) :
    (∀ p, flipSign ω ω' (e p) = 0 →
      |bondDiff (killedPotential ω' D f) (e p) - bondDiff (killedPotential ω D f) (e p)| ≤
        2 * (1 + B) ^ 2 * P * meshBound d d₀ Diam * M) ∧
    ∀ p p', flipSign ω ω' (e p) = 0 → flipSign ω ω' (e p') = 0 →
      |killedKernel ω' D (e p) (e p') - killedKernel ω D (e p) (e p')| ≤
        2 * (1 + B) ^ 2 * P ^ 2 * meshBound d d₀ Diam *
          meshKernel (fun q => toEuclidean (e q).1) d₀ d p p' := by
  have := Fintype.ofFinite ι
  have hsys := isDropSystemBound_of_mesh hd₀ hsep hdiam hd₀D hP hB hoff hdiag hsmall
  refine ⟨fun p hp => ?_, fun p p' hp hp' => ?_⟩
  · have key := hsys.abs_drop_sub_le (z := fun q => bondDiff (killedPotential ω' D f) (e q))
      (w := fun q => bondDiff (killedPotential ω D f) (e q))
      (fun q => dropSystem_killedPotential hD hD' he hJ f (e q)) hM₀ hM hp
    rw [div_one_div_sq] at key
    linarith
  · have key := hsys.abs_kernel_sub_le (K' := fun q q' => killedKernel ω' D (e q) (e q'))
      (fun q q' => dropSystem_killedKernel hD hD' he hJ (e q) (e q')) hp hp'
    rw [div_one_div_sq] at key
    linarith

/-- **Signs and two-sided bounds persist.** Let `U (b, ·)` have a constant sign for each `b`, with
`m ≤ |U i| ≤ M`. If `|U' i - U i| ≤ δ ≤ m`, then `U'` has the same signs and
`m - δ ≤ |U' i| ≤ M + δ`. -/
theorem sign_bounds_of_abs_sub_le {β γ : Type*} {U U' : β × γ → ℝ} {m M δ : ℝ}
    (hU : ∀ b, (∀ c, 0 ≤ U (b, c)) ∨ ∀ c, U (b, c) ≤ 0) (hlo : ∀ i, m ≤ |U i|)
    (hhi : ∀ i, |U i| ≤ M) (hδ : δ ≤ m) (hU' : ∀ i, |U' i - U i| ≤ δ) :
    (∀ b, (∀ c, 0 ≤ U' (b, c)) ∨ ∀ c, U' (b, c) ≤ 0) ∧ (∀ i, m - δ ≤ |U' i|) ∧
      ∀ i, |U' i| ≤ M + δ := by
  refine ⟨fun b => ?_, fun i => ?_, fun i => ?_⟩
  · rcases hU b with h | h
    · refine Or.inl fun c => ?_
      have h1 := hlo (b, c)
      have h2 := (abs_le.1 (hU' (b, c))).1
      rw [abs_of_nonneg (h c)] at h1
      linarith
    · refine Or.inr fun c => ?_
      have h1 := hlo (b, c)
      have h2 := (abs_le.1 (hU' (b, c))).2
      rw [abs_of_nonpos (h c)] at h1
      linarith
  · have := abs_sub_abs_le_abs_sub (U i) (U' i)
    rw [abs_sub_comm (U i)] at this
    linarith [hlo i, hU' i]
  · have := abs_sub_abs_le_abs_sub (U' i) (U i)
    linarith [hhi i, hU' i]

end SandpileBall
