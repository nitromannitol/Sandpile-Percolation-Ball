import SandpilePercolationBall.LocalDensity.ChildComparisonCell
import SandpilePercolationBall.LocalDensity.CellChoiceExists
import SandpilePercolationBall.Continuum.CellLemmaCompact

/-!
# Covering the designated profiles by choices whose children exceed the median

Fix a cube `J = cube b L`, a sign `σ = ±1`, a margin `ν > 0`, a scale `k` and `K ≥ 4`, and a
finite net `𝒩` such that every profile `W` of a set `𝒞` has a cell approximation by a member of
`𝒩` at scale `k`. Let `l` be a parent radius, `m = ⌊l / (K k)⌋`, `r` a phase with `L r = 0` on
`D_l`, and `V` a continuous function on `B̄₁` within `e₁` of `v_l / l²` on `D_l` and within
`ζ / (K k)²` of some `W ∈ 𝒞`. Let `J_H` be functions, harmonic near the children and within `e₄`
of `l² H(· / l)`, for the harmonic polynomials `H` of the cells, and assume that every child
centre has a site of the infinite cluster within `ρ < m`.

**Theorem** (`exists_choice_forall_child_exceed`). If the child error is small and the threshold
`d_m` is within `2 ν` of `d_*`, there is a choice `χ` among the counted choices with at least
`α k / (4 L^{d-1})` good positions such that at every good position `t`, with child centre `z_t`
and harmonic polynomial `H_t`, `σ (v_{D_m(z_t)}(r - J_{H_t})(anchor) / m² - d_m) > 0`.

## Proof

The cell approximation of `W` gives a valid choice (`exists_isValidChoice_of_isCellApprox`), and
the child comparison (`child_comparison`) gives `|value - d_t| ≤ ν` at its good positions, where
`σ (d_t - d_*) > 4 ν`. Hence `σ (value - d_m) > 4 ν - ν - 2 ν > 0`.
-/

open Metric Laplacian Finset

namespace SandpileBall

variable {d : ℕ}

/-- The child error is monotone in the coefficient `D`. -/
theorem childError_mono_left {c D D' A e₁ e₄ ρ : ℝ} {l m : ℕ} (hA : 0 ≤ A) (hD : D ≤ D') :
    childError c D A e₁ e₄ ρ l m ≤ childError c D' A e₁ e₄ ρ l m := by
  unfold childError
  have hX : 0 ≤ (ρ + A) ^ 2 + (1 + A) * (2 * (m : ℝ) + 1 + A) := by positivity
  gcongr

/-- **Covering by choices whose children exceed the median.** See the module docstring. -/
theorem exists_choice_forall_child_exceed {b : Fin d → ℝ} {L dstar ν α σ ε : ℝ} (hL : 0 ≤ L)
    (hν : 0 < ν) (hα : 0 < α) (hσ : σ = 1 ∨ σ = -1) {K k : ℕ} (hk : 0 < k) (hK : 4 ≤ K)
    {𝒩 : Finset (Space d → ℝ)} {𝒞 : Set C(closedBall (0 : Space d) 1, ℝ)}
    (hcell : ∀ W ∈ 𝒞, ∃ G ∈ 𝒩, ∃ s : (Fin d → Fin (cellCount L k)) → Fin d → ℝ,
      IsCellApprox b L K k dstar ν α σ ε (extendBall W) G s)
    (j : Fin d) {ζ θ₁ θ₂ : ℝ} (hζ : 0 < ζ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hε : 12 * ε ≤ α)
    (hε₁ : 12 * ε ≤ α * θ₁) (hε₂ : 12 * ε * K ≤ α * ζ * θ₂) {B : ℕ}
    (hB : ε * K * k / ζ + 1 ≤ B) {l m : ℕ} (hm : m = l / (K * k)) (hm0 : 0 < m) {R₀ : ℝ}
    (hR : ∀ X ∈ cube b L, ‖X‖ ≤ R₀)
    (hl₁ : (1 + d + cellCount L k) * (K * k) ≤ (l : ℝ))
    (hl₂ : R₀ * l + (d + cellCount L k) + m + 1 ≤ (l : ℝ))
    {ω : Config d} {r : Site d → UnitAddCircle}
    (hr : ∀ x ∈ clusterBall ω 0 l, laplacian ω r x = 0)
    {V W : C(closedBall (0 : Space d) 1, ℝ)} (hW : W ∈ 𝒞)
    (hVW : dist V W < ζ / (K * k) ^ 2) {e₁ : ℝ}
    (h₁ : ∀ x ∈ clusterBall ω 0 l, |extendBall V ((l : ℝ)⁻¹ • toEuclidean x) -
      phasePotential ω (clusterBall ω 0 l) r x / (l : ℝ) ^ 2| ≤ e₁)
    (Jf : (Space d → ℝ) → Site d → ℝ) {e₄ ρ₁ : ℝ}
    (hJ : ∀ G ∈ 𝒩, ∀ (i : Fin d → Fin (cellCount L k)) (lab : Fin d → ℤ),
      (∀ t, |lab t| ≤ B) → ∀ x ∈ infiniteCluster ω, ‖toEuclidean x‖ < ρ₁ →
        laplacian ω (Jf (cellHarmonic G (cellCenter b k i) (ζ / (K * k)) lab)) x = 0)
    (hJ₄ : ∀ G ∈ 𝒩, ∀ (i : Fin d → Fin (cellCount L k)) (lab : Fin d → ℤ),
      (∀ t, |lab t| ≤ B) → ∀ x : Site d,
        |Jf (cellHarmonic G (cellCenter b k i) (ζ / (K * k)) lab) x -
          (l : ℝ) ^ 2 * cellHarmonic G (cellCenter b k i) (ζ / (K * k)) lab
            ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₄)
    (hρ₁ : R₀ * l + (d + cellCount L k) + m ≤ ρ₁) {ρ : ℝ} (hρm : ρ < m)
    (hanc : ∀ (row : {i : Fin d // i ≠ j} → Fin (cellCount L k)) (t : Fin (cellCount L k)),
      ∃ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean (childCentre b k j row l t)) ≤ ρ)
    {Dmax : ℝ} (hDmax : ∀ G ∈ 𝒩, ∀ i : Fin d → Fin (cellCount L k),
      |cellCoeff G (cellCenter b k i)| ≤ Dmax)
    {dm : ℝ} (hdm : |dstar - dm| ≤ 2 * ν)
    (hmargin : 2 * (ζ + (2 * d * ζ + 2 * ε)) + childError (ζ + (2 * d * ζ + 2 * ε)) Dmax
      (d + cellCount L k) e₁ e₄ ρ l m ≤ ν) :
    ∃ χ ∈ (cellChoices (cellCount L k) 𝒩 j ⌊θ₁ * cellCount L k⌋₊ B
        ⌊θ₂ * cellCount L k⌋₊).filter
          (fun χ => α / (4 * L ^ (d - 1)) * k ≤ #(χ.goodPositions b k dstar ν σ)),
      ∀ t ∈ χ.goodPositions b k dstar ν σ,
        0 < σ * (anchorValue ω (childCentre b k j χ.row l t) m
          (phasePotential ω (clusterBall ω (childCentre b k j χ.row l t) m)
            (fun x => r x - (Jf (cellHarmonic χ.net (cellCenter b k (rowCell j χ.row t))
              (ζ / (K * k)) (χ.label t)) x : UnitAddCircle))) / (m : ℝ) ^ 2 - dm) := by
  set n := cellCount L k with hn
  have hK0 : (0 : ℝ) < K := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  obtain ⟨G, hG, s, hcellW⟩ := hcell W hW
  obtain ⟨χ, hχmem, hnet, hval⟩ := exists_isValidChoice_of_isCellApprox hcellW hk hK0 hα j hζ
    hθ₁ hθ₂ hε hε₁ hε₂ hB hG
  refine ⟨χ, mem_filter.2 ⟨hχmem, hval.le_card_goodPositions⟩, fun t ht => ?_⟩
  obtain ⟨hχnet, -, hχlab⟩ := mem_cellChoices.1 hχmem
  have hlab : ∀ t i, |χ.label t i| ≤ B := (mem_rowLabels.1 hχlab).1
  set H : Fin n → Space d → ℝ := fun t =>
    cellHarmonic χ.net (cellCenter b k (rowCell j χ.row t)) (ζ / (K * k)) (χ.label t) with hH
  have h₂ : ∀ X ∈ cube b L, |extendBall V X - extendBall W X| ≤ ζ / (K * k) ^ 2 :=
    fun X _ => (abs_extendBall_sub_le V W X).trans hVW.le
  -- harmonicity of the lifts near the children
  have hJt : ∀ t ∈ χ.goodPositions b k dstar ν σ,
      ∀ x ∈ clusterBall ω (childCentre b k j χ.row l t) m, laplacian ω (Jf (H t)) x = 0 := by
    intro t _ x hx
    obtain ⟨hxV, hxd⟩ := mem_clusterBall.1 hx
    refine hJ χ.net hχnet (rowCell j χ.row t) (χ.label t) (hlab t) x hxV ?_
    have hc := dist_childCentre_le (b := b) (j := j) (row := χ.row) (l := l) hk t
    have hX := hR _ (cellCenter_mem_cube b hL hk (rowCell j χ.row t))
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hlX : ‖(l : ℝ) • cellCenter b k (rowCell j χ.row t)‖ ≤ R₀ * l := by
      rw [norm_smul, Real.norm_of_nonneg hl0, mul_comm]
      exact mul_le_mul_of_nonneg_right hX hl0
    have h₃ := norm_le_norm_add_norm_sub' (toEuclidean x)
      (toEuclidean (childCentre b k j χ.row l t))
    have h₄ := norm_le_norm_add_norm_sub' (toEuclidean (childCentre b k j χ.row l t))
      ((l : ℝ) • cellCenter b k (rowCell j χ.row t))
    rw [← dist_eq_norm] at h₃ h₄
    linarith
  have hJ₄t : ∀ t ∈ χ.goodPositions b k dstar ν σ,
      ∀ x ∈ clusterBall ω (childCentre b k j χ.row l t) ((m : ℝ) + 1),
        |Jf (H t) x - (l : ℝ) ^ 2 * H t ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₄ :=
    fun t _ x _ => hJ₄ χ.net hχnet (rowCell j χ.row t) (χ.label t) (hlab t) x
  have hcmp := child_comparison hL hk hK hm hm0 hval hR hl₁ hl₂ hr h₁ h₂ hJt hJ₄t hρm
    (fun t _ => hanc χ.row t) t ht
  -- the sign argument
  set cc := cellCoeff χ.net (cellCenter b k (rowCell j χ.row t)) with hcc
  set val := anchorValue ω (childCentre b k j χ.row l t) m
    (phasePotential ω (clusterBall ω (childCentre b k j χ.row l t) m)
      (fun x => r x - (Jf (H t) x : UnitAddCircle))) / (m : ℝ) ^ 2 with hval'
  have hgood : 4 * ν < σ * (cc - dstar) := by
    have h := (mem_filter.1 ht).2.2
    rw [hcc, cellCoeff]
    exact h
  have hdiff : |val - cc| ≤ ν := by
    refine hcmp.trans (le_trans ?_ hmargin)
    have hA : (0 : ℝ) ≤ d + n := by positivity
    have hD : |cc| ≤ Dmax := by
      have h := hDmax χ.net hχnet (rowCell j χ.row t)
      rwa [← hcc] at h
    linarith [childError_mono_left (c := ζ + (2 * d * ζ + 2 * ε)) (e₁ := e₁) (e₄ := e₄)
      (ρ := ρ) (l := l) (m := m) hA hD]
  have habs : ∀ x : ℝ, -|x| ≤ σ * x := fun x => by
    rcases hσ with rfl | rfl
    · rw [one_mul]
      exact neg_abs_le x
    · rw [neg_one_mul, neg_le_neg_iff]
      exact le_abs_self x
  have e : σ * (val - dm) = σ * (cc - dstar) + σ * (val - cc) + σ * (dstar - dm) := by ring
  have h₅ := habs (val - cc)
  have h₆ := habs (dstar - dm)
  change 0 < σ * (val - dm)
  rw [e]
  linarith

end SandpileBall
