import SandpilePercolationBall.LocalDensity.MedianClaimLevel
import SandpilePercolationBall.LocalDensity.MedianClaimProduct
import SandpilePercolationBall.LocalDensity.CompactFamily
import SandpilePercolationBall.LocalDensity.AssemblyBad

/-!
# The limit of the union bound at a fixed scale `k`

Let `S` be the subsequences of `nonempty_medianSubseq`: parent radii `l_j` with
`Law(Ṽ_{l_j}) → Q`, medians `d_{⌊l_j / (K k)⌋} → d^{(k)}`. Fix `k` and the data of
`annealedMeasure_near_le`, with `|d^{(k)} - d_*| ≤ ν`, `K k (1 - R₀) ≥ 2` and the margin
`2 (ζ + 2 d ζ + 2 ε) ≤ ν / 2`.

**Theorem** (`MedianSubseq.measure_le_card_mul`). `Q(𝒞) ≤ #𝒳 2^{-M}`, where `𝒳` is the set of
counted choices and `M = ⌈α k / (4 L^{d-1})⌉`.

## Proof

By the portmanteau theorem, `Q(𝒞)` is at most the `liminf` of the annealed probabilities that
`Ṽ_{l_j}` is within `ζ / (K k)²` of `𝒞`. By `annealedMeasure_near_le`, with the interpolation
error and the lift error `ν / (64 (K k)²)` and the anchor distance `δ l`, `δ` small, these are at
most the sum of the probability of a large interpolation error (which tends to `0`), the
probability that the lifts or the anchors fail (which tends to `0`), and
`#𝒳 ((1/2 + ε_m)^M + n ε_m)` (which tends to `#𝒳 2^{-M}`, since `ε_m → 0`).
-/

open MeasureTheory Filter Topology Metric Finset
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- **The geometry at the parent radius.** If `N ≥ 1`, `N (1 - R₀) ≥ 2` and `2 N δ ≤ 1`, then
for all large `l`, with `m = ⌊l / N⌋`: `m ≥ 1`, `(1 + d + n) N ≤ l`,
`R₀ l + d + n + m + 1 ≤ l` and `δ l < m`. -/
private lemma eventually_parent_geometry {N : ℕ} (hN : 0 < N) {R₀ δ : ℝ} (n : ℕ)
    (hR₀ : 2 ≤ (N : ℝ) * (1 - R₀)) (hδ : δ * (2 * N) ≤ 1) :
    ∀ᶠ l : ℕ in atTop, 1 ≤ l / N ∧ (1 + d + n) * (N : ℝ) ≤ l ∧
      R₀ * l + (d + n) + ((l / N : ℕ) : ℝ) + 1 ≤ l ∧ δ * l < ((l / N : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (N * (2 + d + n))] with l hl
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlr : (N : ℝ) * (2 + d + n) ≤ l := by exact_mod_cast hl
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hm₁ : ((l / N : ℕ) : ℝ) * N ≤ l := by exact_mod_cast Nat.div_mul_le_self l N
  have hm₂ : (l : ℝ) < ((l / N : ℕ) : ℝ) * N + N := by exact_mod_cast Nat.lt_div_mul_add hN
  refine ⟨(Nat.le_div_iff_mul_le hN).2 (by nlinarith), by nlinarith, ?_, ?_⟩
  · have h₁ : (l : ℝ) * 2 ≤ l * (N * (1 - R₀)) := mul_le_mul_of_nonneg_left hR₀ hx0
    refine le_of_mul_le_mul_right ?_ hNr
    nlinarith
  · have h₁ : δ * l * (2 * N) ≤ l := by nlinarith
    refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℝ) ≤ 2 * N)
    nlinarith

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **The limit of the union bound at a fixed scale.** See the module docstring. -/
theorem MedianSubseq.measure_le_card_mul (hgood : GoodCubeEstimate d p) {A K : ℕ}
    {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K E) (S : MedianSubseq d p K)
    {k : ℕ} (hk : 0 < k) {b : Fin d → ℝ} {L ν α σ ε : ℝ} (hL : 0 ≤ L) (hν : 0 < ν)
    (hα : 0 < α) (hσ : σ = 1 ∨ σ = -1) {𝒩 : Finset (Space d → ℝ)}
    (h𝒩 : ∀ G ∈ 𝒩, ContDiff ℝ 2 G) {𝒞 : Set C(closedBall (0 : Space d) 1, ℝ)}
    (hcell : ∀ W ∈ 𝒞, ∃ G ∈ 𝒩, ∃ s : (Fin d → Fin (cellCount L k)) → Fin d → ℝ,
      IsCellApprox b L K k S.dstar ν α σ ε (extendBall W) G s)
    (j : Fin d) (hj : (j : ℕ) = 0) {ζ θ₁ θ₂ : ℝ} (hζ : 0 < ζ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hε : 12 * ε ≤ α) (hε₁ : 12 * ε ≤ α * θ₁) (hε₂ : 12 * ε * K ≤ α * ζ * θ₂) {B : ℕ}
    (hB : ε * K * k / ζ + 1 ≤ B) {R₀ : ℝ} (hR : ∀ X ∈ cube b L, ‖X‖ ≤ R₀)
    (hR₀ : 2 ≤ ((K * k : ℕ) : ℝ) * (1 - R₀)) (hdk : |S.dk k - S.dstar| ≤ ν)
    (hζν : 2 * (ζ + (2 * d * ζ + 2 * ε)) ≤ ν / 2) :
    (S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)) 𝒞 ≤
      #(countedChoices b L k S.dstar ν α σ 𝒩 j θ₁ θ₂ B) *
        2⁻¹ ^ ⌈α / (4 * L ^ (d - 1)) * k⌉₊ := by
  classical
  have hK4 : 4 ≤ K := by have := hrow.lt; omega
  have hAK : A ≤ K := by have := hrow.lt; omega
  have hKk : 0 < K * k := Nat.mul_pos (by omega) hk
  have hNr : (0 : ℝ) < ((K * k : ℕ) : ℝ) := by exact_mod_cast hKk
  set n := cellCount L k with hn
  set Ch := countedChoices b L k S.dstar ν α σ 𝒩 j θ₁ θ₂ B with hCh
  set M := ⌈α / (4 * L ^ (d - 1)) * k⌉₊ with hM
  obtain ⟨εa, hεa, hprodA⟩ := prob_all_children_exceed_le hgood hrow
  -- the constants
  set Dmax : ℝ := ∑ G ∈ 𝒩, ∑ i : Fin d → Fin n, |cellCoeff G (cellCenter b k i)| with hDmax
  have hD0 : 0 ≤ Dmax := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hDle : ∀ G ∈ 𝒩, ∀ i : Fin d → Fin n, |cellCoeff G (cellCenter b k i)| ≤ Dmax := by
    intro G hG i
    refine (single_le_sum (f := fun i => |cellCoeff G (cellCenter b k i)|)
      (fun _ _ => abs_nonneg _) (mem_univ i)).trans ?_
    exact single_le_sum (f := fun G => ∑ i : Fin d → Fin n, |cellCoeff G (cellCenter b k i)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hG
  set c₀ : ℝ := ν / (64 * ((K * k : ℕ) : ℝ) ^ 2) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hc₀e : 64 * ((K * k : ℕ) : ℝ) ^ 2 * c₀ = ν := by
    rw [hc₀]
    field_simp
  set δa : ℝ := min (1 / (2 * ((K * k : ℕ) : ℝ))) (c₀ / (Dmax + 1)) with hδa
  have hδa0 : 0 < δa := lt_min (by positivity) (by positivity)
  have hδa₁ : δa * (2 * ((K * k : ℕ) : ℝ)) ≤ 1 := by
    have h := min_le_left (1 / (2 * ((K * k : ℕ) : ℝ))) (c₀ / (Dmax + 1))
    rw [← hδa, le_div_iff₀ (by positivity)] at h
    exact h
  have hδa₂ : δa * (Dmax + 1) ≤ c₀ := by
    have h := min_le_right (1 / (2 * ((K * k : ℕ) : ℝ))) (c₀ / (Dmax + 1))
    rw [← hδa, le_div_iff₀ (by positivity)] at h
    exact h
  have hδa1 : δa ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((K * k : ℕ) : ℝ) := by exact_mod_cast hKk
    nlinarith
  have herr : 8 * ((K * k : ℕ) : ℝ) ^ 2 * (c₀ + c₀ + Dmax * δa ^ 2) + ν / 8 ≤ ν / 2 := by
    have h₁ : Dmax * δa ^ 2 ≤ c₀ := by
      have : Dmax * δa ^ 2 ≤ Dmax * δa := by
        have := mul_le_mul_of_nonneg_left hδa1 hδa0.le
        nlinarith
      nlinarith
    have h₂ : 0 ≤ ((K * k : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  -- the eventual conditions at the parent radius
  have hlj : Tendsto S.l atTop atTop := S.strictMono_l.tendsto_atTop
  have hmj : Tendsto (fun j => S.l j / (K * k)) atTop atTop :=
    (Nat.tendsto_div_const_atTop hKk.ne').comp hlj
  have hev₁ := hlj.eventually (eventually_parent_geometry (d := d) hKk n hR₀ hδa₁)
  have hev₂ := hlj.eventually (eventually_childError_le hKk (c := ζ + (2 * d * ζ + 2 * ε))
    (A := (d : ℝ) + n) hD0 hc₀0.le hc₀0.le (δ := δa) (τ := ν / 8) (by positivity))
  have hev₃ := (S.tendsto_anchoredMedian k).eventually (closedBall_mem_nhds (S.dk k) hν)
  have hev₄ := (hεa.comp hmj).eventually (eventually_le_nhds (by norm_num : (0 : ℝ≥0∞) < 2⁻¹))
  set aIB : ℕ → ℝ≥0∞ := fun l => annealedMeasure p l
    {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 l,
      c₀ < |extendBall (scaledInterp q.1 l (ballPhasePotential q.1 l q.2))
        ((l : ℝ)⁻¹ • toEuclidean x) - ballPhasePotential q.1 l q.2 x / (l : ℝ) ^ 2|} with haIB
  set Gd : ℕ → Set (Config d) := fun l =>
    liftGood 𝒩 b L k (ζ / (K * k)) B c₀ l ∩ anchorGood b L k j δa l with hGd
  set cj : ℕ → ℝ≥0∞ := fun i => #Ch * ((2⁻¹ + εa (S.l i / (K * k))) ^ M +
    n * εa (S.l i / (K * k))) with hcj
  have hbound : ∀ᶠ i in atTop, annealedMeasure p (S.l i) {q | ∃ W ∈ 𝒞,
      dist (scaledInterp q.1 (S.l i) (ballPhasePotential q.1 (S.l i) q.2)) W <
        ζ / (K * k) ^ 2} ≤ aIB (S.l i) + percolation d p (Gd (S.l i))ᶜ + cj i := by
    filter_upwards [hev₁, hev₂, hev₃, hev₄] with i h₁ h₂ h₃ h₄
    obtain ⟨hm1, hl₁, hl₂, hρm⟩ := h₁
    set l := S.l i with hl
    have hm1' : 1 ≤ l / (K * k) := hm1
    have hkl : 0 < l / k := by
      refine Nat.div_pos ?_ hk
      have h := Nat.div_mul_le_self l (K * k)
      have : k ≤ K * k := Nat.le_mul_of_pos_left k (by omega)
      nlinarith
    have hdm : |S.dstar - anchoredMedian d p (l / (K * k))| ≤ 2 * ν := by
      rw [Real.dist_eq] at h₃
      calc |S.dstar - anchoredMedian d p (l / (K * k))|
          ≤ |S.dstar - S.dk k| + |S.dk k - anchoredMedian d p (l / (K * k))| :=
            abs_sub_le _ _ _
        _ ≤ ν + ν := add_le_add (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        _ = 2 * ν := by ring
    have hmargin : 2 * (ζ + (2 * d * ζ + 2 * ε)) + childError (ζ + (2 * d * ζ + 2 * ε)) Dmax
        (d + n) c₀ (c₀ * (l : ℝ) ^ 2) (δa * l) l (l / (K * k)) ≤ ν := by
      linarith
    have hl₁' : (1 + d + n) * ((K : ℝ) * k) ≤ (l : ℝ) := by exact_mod_cast hl₁
    refine annealedMeasure_near_le hk hK4 hAK rfl hm1' hL hν hα hσ hcell j hζ hθ₁ hθ₂ hε hε₁
      hε₂ hB hR hl₁' hl₂ hDle hρm hmargin hdm h₄ fun χ _ => ?_
    exact hprodA _ hm1' σ hσ n _ _ ((childCentre_injective hkl).injOn)
      (isRow_image_childCentre hj _ K)
  -- the three limits
  have hlimA : Tendsto (fun i => aIB (S.l i)) atTop (𝓝 0) :=
    (tendsto_interp_error hd hθ hκ hgreen hdens hc₀0).comp hlj
  have hlimB : Tendsto (fun i => percolation d p (Gd (S.l i))ᶜ) atTop (𝓝 0) := by
    refine (tendsto_measure_compl_of_ae_eventually_mem (fun l => ?_) ?_).comp hlj
    · exact (measurableSet_liftGood _ _ _ _ _ _ _ _).inter (measurableSet_anchorGood _ _ _ _ _ _)
    · filter_upwards [ae_eventually_mem_liftGood hd hθ hκ hgreen hdens h𝒩 b L k (ζ / (K * k)) B
        hc₀0, ae_eventually_mem_anchorGood hθ hdens hL hk j hR hδa0] with ω h₁ h₂
      exact h₁.and h₂
  have hlimC : Tendsto cj atTop (𝓝 (#Ch * ((2⁻¹ + 0) ^ M + n * 0))) := by
    have he := hεa.comp hmj
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.natCast_ne_top _))
    exact (ENNReal.Tendsto.pow (tendsto_const_nhds.add he)).add
      (ENNReal.Tendsto.const_mul he (Or.inr (ENNReal.natCast_ne_top _)))
  have hlim := (hlimA.add hlimB).add hlimC
  simp only [add_zero, zero_add, mul_zero] at hlim
  calc (S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)) 𝒞
      ≤ liminf (fun i => annealedMeasure p (S.l i) {q | ∃ W ∈ 𝒞,
          dist (scaledInterp q.1 (S.l i) (ballPhasePotential q.1 (S.l i) q.2)) W <
            ζ / (K * k) ^ 2}) atTop :=
        le_liminf_annealedMeasure_near S.tendsto_interpLaw 𝒞 (by positivity)
    _ ≤ liminf (fun i => aIB (S.l i) + percolation d p (Gd (S.l i))ᶜ + cj i) atTop :=
        liminf_le_liminf hbound
    _ = #Ch * 2⁻¹ ^ M := hlim.liminf_eq

end SandpileBall
