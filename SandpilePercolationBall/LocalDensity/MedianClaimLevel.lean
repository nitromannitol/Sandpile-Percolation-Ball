import SandpilePercolationBall.LocalDensity.MedianClaimCover
import SandpilePercolationBall.LocalDensity.MedianClaimGood
import SandpilePercolationBall.LocalDensity.Medians

/-!
# The union bound at a fixed parent radius

Fix the data of `exists_choice_forall_child_exceed`: a cube `J = cube b L ⊆ B_{R₀}`, a sign
`σ = ±1`, a margin `ν`, a scale `k`, `K ≥ 4`, a net `𝒩` with cell approximations of every
profile of `𝒞`, and the counting parameters. At a parent radius `l`, with child radius
`m = ⌊l / (K k)⌋`, the annealed probability that `Ṽ_l` is within `ζ / (K k)²` of `𝒞` is at most

* the annealed probability that the interpolation error exceeds `e₁` on `D_l`,
* plus the probability that the lifts or the anchors fail (`liftGood`, `anchorGood`),
* plus `#𝒳 ((1/2 + ε_m)^M + n ε_m)`, where `𝒳` is the set of counted choices
  (`countedChoices`), `M = ⌈α k / (4 L^{d-1})⌉`, `n` is the number of cells per side, and
  `(1/2 + ε_m)^{#T} + #T ε_m` bounds the annealed probability that all children of a choice with
  good positions `T` exceed the median `d_m` (`prob_all_children_exceed_le`).

**Theorem** (`annealedMeasure_near_le`). The bound above.

## Proof

On the event that `Ṽ_l` is near `𝒞`, the interpolation error is at most `e₁`, and the lifts
and the anchors are good, for every phase `r` with `L r = 0` on `D_l` there is a counted choice
`χ` all of whose children exceed the median (`exists_choice_forall_child_exceed`), with the
shifts `J_t` given by the solutions with exterior values `l² H_t(· / l)`, harmonic near the
children. Given `ω`, the Haar probability of `L r ≠ 0` somewhere on `D_l` vanishes, and the
Haar probability that all children of `χ` exceed the median is at most `g_χ(ω)`, with
`∫ g_χ ≤ (1/2 + ε_m)^{#T} + #T ε_m`. Summing over `χ` gives the bound.
-/

open MeasureTheory Filter Topology Metric Finset
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- The counted choices whose rows have at least `α k / (4 L^{d-1})` good positions. -/
noncomputable def countedChoices (b : Fin d → ℝ) (L : ℝ) (k : ℕ) (dstar ν α σ : ℝ)
    (𝒩 : Finset (Space d → ℝ)) (j : Fin d) (θ₁ θ₂ : ℝ) (B : ℕ) :
    Finset (CellChoice d (cellCount L k) j) :=
  (cellChoices (cellCount L k) 𝒩 j ⌊θ₁ * cellCount L k⌋₊ B ⌊θ₂ * cellCount L k⌋₊).filter
    fun χ => α / (4 * L ^ (d - 1)) * k ≤ #(χ.goodPositions b k dstar ν σ)

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
private lemma norm_le_sum_abs (w : Space d) : ‖w‖ ≤ ∑ i, |w i| := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖w i‖ ^ 2) ≤ √((∑ i, ‖w i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, ‖w i‖ := Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, |w i| := by simp only [Real.norm_eq_abs]

/-- The sites of the cube `Q_N(z)` have norm at most `|z| + d N`. -/
private lemma norm_le_of_mem_latticeCube {x z : Site d} {N : ℕ} (hx : x ∈ latticeCube z N) :
    ‖toEuclidean x‖ ≤ ‖toEuclidean z‖ + d * N := by
  have h₁ := norm_le_norm_add_norm_sub' (toEuclidean x) (toEuclidean z)
  have h₂ : ‖toEuclidean x - toEuclidean z‖ ≤ d * N := by
    refine (norm_le_sum_abs _).trans ?_
    have h : ∀ i, |(toEuclidean x - toEuclidean z) i| ≤ N := fun i => by
      have hi : |((x i - z i : ℤ) : ℝ)| ≤ N := by exact_mod_cast hx i
      push_cast at hi
      simpa using hi
    calc ∑ i, |(toEuclidean x - toEuclidean z) i| ≤ ∑ _i : Fin d, (N : ℝ) :=
          Finset.sum_le_sum fun i _ => h i
      _ = d * N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- The cube sites about `z` lie in the cube sites about the origin of a large enough radius. -/
private lemma cubeSites_subset_zero {ω : Config d} {z : Site d} {N N' : ℕ}
    (h : ‖toEuclidean z‖ + N ≤ N') : cubeSites ω z N ⊆ cubeSites ω 0 N' := by
  intro x hx
  rw [mem_cubeSites] at hx ⊢
  refine ⟨fun i => ?_, hx.2⟩
  have h₁ : |(z i : ℝ)| ≤ ‖toEuclidean z‖ := by
    simpa using PiLp.norm_apply_le (toEuclidean z) i
  have h₂ : |((x i - z i : ℤ) : ℝ)| ≤ N := by exact_mod_cast hx.1 i
  push_cast at h₂
  have h₃ := abs_sub_abs_le_abs_sub (x i : ℝ) (z i)
  have h₄ : |(x i : ℝ)| ≤ N' := by linarith
  change |x i - (0 : Site d) i| ≤ (N' : ℤ)
  rw [Pi.zero_apply, sub_zero]
  exact_mod_cast h₄

/-- **The union bound at a fixed parent radius.** See the module docstring. -/
theorem annealedMeasure_near_le {p : unitInterval} {A K k l m : ℕ} (hk : 0 < k) (hK : 4 ≤ K)
    (hAK : A ≤ K) (hm : m = l / (K * k)) (hm1 : 1 ≤ m) {b : Fin d → ℝ}
    {L dstar ν α σ ε : ℝ} (hL : 0 ≤ L) (hν : 0 < ν) (hα : 0 < α) (hσ : σ = 1 ∨ σ = -1)
    {𝒩 : Finset (Space d → ℝ)} {𝒞 : Set C(closedBall (0 : Space d) 1, ℝ)}
    (hcell : ∀ W ∈ 𝒞, ∃ G ∈ 𝒩, ∃ s : (Fin d → Fin (cellCount L k)) → Fin d → ℝ,
      IsCellApprox b L K k dstar ν α σ ε (extendBall W) G s)
    (j : Fin d) {ζ θ₁ θ₂ : ℝ} (hζ : 0 < ζ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hε : 12 * ε ≤ α)
    (hε₁ : 12 * ε ≤ α * θ₁) (hε₂ : 12 * ε * K ≤ α * ζ * θ₂) {B : ℕ}
    (hB : ε * K * k / ζ + 1 ≤ B) {R₀ : ℝ} (hR : ∀ X ∈ cube b L, ‖X‖ ≤ R₀)
    (hl₁ : (1 + d + cellCount L k) * (K * k) ≤ (l : ℝ))
    (hl₂ : R₀ * l + (d + cellCount L k) + m + 1 ≤ (l : ℝ))
    {e₁ ε₄ δa Dmax : ℝ} (hDmax : ∀ G ∈ 𝒩, ∀ i : Fin d → Fin (cellCount L k),
      |cellCoeff G (cellCenter b k i)| ≤ Dmax) (hρm : δa * l < m)
    (hmargin : 2 * (ζ + (2 * d * ζ + 2 * ε)) + childError (ζ + (2 * d * ζ + 2 * ε)) Dmax
      (d + cellCount L k) e₁ (ε₄ * (l : ℝ) ^ 2) (δa * l) l m ≤ ν)
    (hdm : |dstar - anchoredMedian d p m| ≤ 2 * ν) {εm : ℝ≥0∞} (hεm : εm ≤ 2⁻¹)
    (hprod : ∀ χ ∈ countedChoices b L k dstar ν α σ 𝒩 j θ₁ θ₂ B, ∃ g : Config d → ℝ≥0∞,
      Measurable g ∧
      ∫⁻ ω, g ω ∂percolation d p ≤ (2⁻¹ + εm) ^ #(χ.goodPositions b k dstar ν σ) +
        #(χ.goodPositions b k dstar ν σ) * εm ∧
      ∀ᵐ ω ∂percolation d p, ∀ S : Finset (Site d),
        (∀ i ∈ χ.goodPositions b k dstar ν σ,
          cubeSites ω (childCentre b k j χ.row l i) (m + 1) ⊆ S) →
        ∀ u : Fin (cellCount L k) → Site d → ℝ, (∀ i ∈ χ.goodPositions b k dstar ν σ,
          ∀ x ∈ latticeCube (childCentre b k j χ.row l i) (A * m), x ∈ infiniteCluster ω →
            laplacian ω (u i) x = 0) →
        haarAnnihilator (compactLattice ω S) {r | ∀ i ∈ χ.goodPositions b k dstar ν σ,
          0 < σ * (anchorValue ω (childCentre b k j χ.row l i) m
            (phasePotential ω (clusterBall ω (childCentre b k j χ.row l i) m)
              fun x => extendPhase r x - (u i x : UnitAddCircle)) / (m : ℝ) ^ 2 -
            anchoredMedian d p m)} ≤ g ω) :
    annealedMeasure p l {q | ∃ W ∈ 𝒞,
        dist (scaledInterp q.1 l (ballPhasePotential q.1 l q.2)) W < ζ / (K * k) ^ 2} ≤
      annealedMeasure p l {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 l,
        e₁ < |extendBall (scaledInterp q.1 l (ballPhasePotential q.1 l q.2))
          ((l : ℝ)⁻¹ • toEuclidean x) - ballPhasePotential q.1 l q.2 x / (l : ℝ) ^ 2|} +
      percolation d p (liftGood 𝒩 b L k (ζ / (K * k)) B ε₄ l ∩ anchorGood b L k j δa l)ᶜ +
      #(countedChoices b L k dstar ν α σ 𝒩 j θ₁ θ₂ B) *
        ((2⁻¹ + εm) ^ ⌈α / (4 * L ^ (d - 1)) * k⌉₊ + cellCount L k * εm) := by
  classical
  set n := cellCount L k with hn
  set Ch := countedChoices b L k dstar ν α σ 𝒩 j θ₁ θ₂ B with hCh
  set M := ⌈α / (4 * L ^ (d - 1)) * k⌉₊ with hM
  set G := liftGood 𝒩 b L k (ζ / (K * k)) B ε₄ l ∩ anchorGood b L k j δa l with hG
  have hGm : MeasurableSet G :=
    (measurableSet_liftGood _ _ _ _ _ _ _ _).inter (measurableSet_anchorGood _ _ _ _ _ _)
  set Vt : Config d × (Site d → UnitAddCircle) → C(closedBall (0 : Space d) 1, ℝ) :=
    fun q => scaledInterp q.1 l (ballPhasePotential q.1 l q.2) with hVt
  set Near := {q : Config d × (Site d → UnitAddCircle) | ∃ W ∈ 𝒞,
    dist (Vt q) W < ζ / (K * k) ^ 2} with hNear
  set IB := {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 l,
    e₁ < |extendBall (scaledInterp q.1 l (ballPhasePotential q.1 l q.2))
      ((l : ℝ)⁻¹ • toEuclidean x) - ballPhasePotential q.1 l q.2 x / (l : ℝ) ^ 2|} with hIB
  have hIBm : MeasurableSet IB := measurableSet_interpError l e₁
  have hNearm : MeasurableSet Near := by
    have e : Near = Vt ⁻¹' thickening (ζ / (K * k) ^ 2) 𝒞 := by
      ext q
      simp only [hNear, Set.mem_ofPred_eq, Set.mem_preimage, mem_thickening_iff]
    rw [e]
    exact measurable_scaledInterp l isOpen_thickening.measurableSet
  set Mset := Near ∩ IBᶜ ∩ Prod.fst ⁻¹' G with hMset
  have hMm : MeasurableSet Mset := (hNearm.inter hIBm.compl).inter (measurable_fst hGm)
  have hsub : Near ⊆ IB ∪ Prod.fst ⁻¹' Gᶜ ∪ Mset := by
    intro q hq
    by_cases h1 : q ∈ IB
    · exact Or.inl (Or.inl h1)
    by_cases h2 : q.1 ∈ G
    · exact Or.inr ⟨⟨hq, h1⟩, h2⟩
    · exact Or.inl (Or.inr h2)
  have hfst : annealedMeasure p l (Prod.fst ⁻¹' Gᶜ) = percolation d p Gᶜ := by
    rw [← Measure.fst_apply hGm.compl, annealedMeasure, Measure.fst_compProd]
  -- geometry at the radius `l`
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hm0 : 0 < m := hm1
  have hmK : A * m ≤ l := by
    have h₁ : m * (K * k) ≤ l := hm ▸ Nat.div_mul_le_self l (K * k)
    have h₂ : A ≤ K * k := hAK.trans (Nat.le_mul_of_pos_right K hk)
    calc A * m ≤ (K * k) * m := Nat.mul_le_mul_right m h₂
      _ = m * (K * k) := Nat.mul_comm _ _
      _ ≤ l := h₁
  have hmK' : ((A * m : ℕ) : ℝ) ≤ l := by exact_mod_cast hmK
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hρ₁ : R₀ * l + (d + n) + m ≤ (l : ℝ) * (d + 3) := by nlinarith
  have hzn : ∀ (χ : CellChoice d n j) (i : Fin n),
      ‖toEuclidean (childCentre b k j χ.row l i)‖ ≤ R₀ * l + (d + n) :=
    fun χ i => norm_childCentre_le hL hk hR i
  have hcube : ∀ (ω : Config d) (χ : CellChoice d n j) (i : Fin n),
      cubeSites ω (childCentre b k j χ.row l i) (m + 1) ⊆ cubeSites ω 0 (l + 1) := by
    intro ω χ i
    refine cubeSites_subset_zero ?_
    have := hzn χ i
    push_cast
    linarith
  have hharm : ∀ (ω : Config d) (χ : CellChoice d n j) (i : Fin n) (H : Space d → ℝ),
      ∀ x ∈ latticeCube (childCentre b k j χ.row l i) (A * m), x ∈ infiniteCluster ω →
        laplacian ω (tangentSolution ω 0 (d + 3) H 0 l) x = 0 := by
    intro ω χ i H x hx hxV
    refine laplacian_tangentSolution_zero_of_norm_lt hxV ?_
    have h₁ := norm_le_of_mem_latticeCube hx
    have h₂ := hzn χ i
    have h₃ : (d : ℝ) * ((A * m : ℕ) : ℝ) ≤ d * l := mul_le_mul_of_nonneg_left hmK' hd0
    nlinarith
  -- the bound on the good event
  have hMb : annealedMeasure p l Mset ≤ #Ch * ((2⁻¹ + εm) ^ M + n * εm) := by
    rw [annealedMeasure_eq_annealedProb hMm, annealedProb]
    choose! g hgm hgint hgae using hprod
    have hae := (Filter.eventually_all_finset Ch).2 hgae
    have hpt : ∀ᵐ ω ∂percolation d p, haarAnnihilator (compactLattice ω (cubeSites ω 0 (l + 1)))
        {r | (ω, extendPhase r) ∈ Mset} ≤ ∑ χ ∈ Ch, g χ ω := by
      filter_upwards [hae] with ω hω
      by_cases hωG : ω ∈ G
      swap
      · have e : {r : cubeSites ω 0 (l + 1) → UnitAddCircle | (ω, extendPhase r) ∈ Mset} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hωG h.2
        rw [e, measure_empty]
        exact zero_le
      set Λ := compactLattice ω (cubeSites ω 0 (l + 1)) with hΛ
      set u : CellChoice d n j → Fin n → Site d → ℝ := fun χ i =>
        tangentSolution ω 0 (d + 3) (cellHarmonic χ.net (cellCenter b k (rowCell j χ.row i))
          (ζ / (K * k)) (χ.label i)) 0 l with hu
      set Ev : CellChoice d n j → Set (cubeSites ω 0 (l + 1) → UnitAddCircle) := fun χ =>
        {r | ∀ i ∈ χ.goodPositions b k dstar ν σ,
          0 < σ * (anchorValue ω (childCentre b k j χ.row l i) m
            (phasePotential ω (clusterBall ω (childCentre b k j χ.row l i) m)
              fun x => extendPhase r x - (u χ i x : UnitAddCircle)) / (m : ℝ) ^ 2 -
            anchoredMedian d p m)} with hEv
      set Lbad := {r : cubeSites ω 0 (l + 1) → UnitAddCircle |
        ¬ ∀ x ∈ clusterBall ω 0 l, laplacian ω (extendPhase r) x = 0} with hLbad
      have hL0 : haarAnnihilator Λ Lbad = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [ae_mem_torusAnnihilator Λ] with r hr hrL
        exact hrL (laplacian_extendPhase_eq_zero_of_compactLattice hr)
      have hcov : {r | (ω, extendPhase r) ∈ Mset} ⊆ Lbad ∪ ⋃ χ ∈ Ch, Ev χ := by
        intro r hr
        by_cases hrL : r ∈ Lbad
        · exact Or.inl hrL
        right
        simp only [hLbad, Set.mem_ofPred_eq, not_not] at hrL
        obtain ⟨⟨hrN, hrI⟩, -⟩ := hr
        obtain ⟨W, hW𝒞, hWd⟩ := hrN
        have h₁ : ∀ x ∈ clusterBall ω 0 l, |extendBall (Vt (ω, extendPhase r))
            ((l : ℝ)⁻¹ • toEuclidean x) - phasePotential ω (clusterBall ω 0 l) (extendPhase r) x /
              (l : ℝ) ^ 2| ≤ e₁ := by
          intro x hx
          by_contra hlt
          push Not at hlt
          exact hrI ⟨x, hx, hlt⟩
        obtain ⟨χ, hχ, hχv⟩ := exists_choice_forall_child_exceed hL hν hα hσ hk hK hcell j hζ
          hθ₁ hθ₂ hε hε₁ hε₂ hB hm hm0 hR hl₁ hl₂ hrL hW𝒞 hWd h₁
          (fun H => tangentSolution ω 0 (d + 3) H 0 l) (e₄ := ε₄ * (l : ℝ) ^ 2)
          (ρ₁ := (l : ℝ) * (d + 3))
          (fun G _ i lab _ x hxV hxn => laplacian_tangentSolution_zero_of_norm_lt hxV hxn)
          (fun G hG i lab hlab x => hωG.1 G hG i lab hlab x) hρ₁ hρm
          (fun row t => hωG.2 row t) hDmax hdm hmargin
        exact Set.mem_biUnion hχ hχv
      calc haarAnnihilator Λ {r | (ω, extendPhase r) ∈ Mset}
          ≤ haarAnnihilator Λ (Lbad ∪ ⋃ χ ∈ Ch, Ev χ) := measure_mono hcov
        _ ≤ haarAnnihilator Λ Lbad + haarAnnihilator Λ (⋃ χ ∈ Ch, Ev χ) := measure_union_le _ _
        _ ≤ 0 + ∑ χ ∈ Ch, haarAnnihilator Λ (Ev χ) :=
            add_le_add hL0.le (measure_biUnion_finset_le _ _)
        _ ≤ ∑ χ ∈ Ch, g χ ω := by
            rw [zero_add]
            exact Finset.sum_le_sum fun χ hχ => hω χ hχ _ (fun i _ => hcube ω χ i) (u χ)
              (fun i _ x hx hxV => hharm ω χ i _ x hx hxV)
    have hbound : ∀ χ ∈ Ch, (2⁻¹ + εm) ^ #(χ.goodPositions b k dstar ν σ) +
        #(χ.goodPositions b k dstar ν σ) * εm ≤ (2⁻¹ + εm) ^ M + n * εm := by
      intro χ hχ
      have hgood : M ≤ #(χ.goodPositions b k dstar ν σ) := Nat.ceil_le.2 (mem_filter.1 hχ).2
      have hcard : (#(χ.goodPositions b k dstar ν σ) : ℝ≥0∞) ≤ n := by
        have h := card_le_univ (χ.goodPositions b k dstar ν σ)
        rw [Fintype.card_fin] at h
        exact_mod_cast h
      have hbase : 2⁻¹ + εm ≤ 1 :=
        (add_le_add le_rfl hεm).trans ENNReal.inv_two_add_inv_two.le
      exact add_le_add (pow_le_pow_right_of_le_one' hbase hgood) (by gcongr)
    calc ∫⁻ ω, haarAnnihilator (compactLattice ω (cubeSites ω 0 (l + 1)))
          {r | (ω, extendPhase r) ∈ Mset} ∂percolation d p
        ≤ ∫⁻ ω, ∑ χ ∈ Ch, g χ ω ∂percolation d p := lintegral_mono_ae hpt
      _ = ∑ χ ∈ Ch, ∫⁻ ω, g χ ω ∂percolation d p :=
          lintegral_finsetSum _ fun χ hχ => hgm χ hχ
      _ ≤ ∑ _χ ∈ Ch, ((2⁻¹ + εm) ^ M + n * εm) :=
          Finset.sum_le_sum fun χ hχ => (hgint χ hχ).trans (hbound χ hχ)
      _ = #Ch * ((2⁻¹ + εm) ^ M + n * εm) := by rw [Finset.sum_const, nsmul_eq_mul]
  calc annealedMeasure p l Near ≤ annealedMeasure p l (IB ∪ Prod.fst ⁻¹' Gᶜ ∪ Mset) :=
        measure_mono hsub
    _ ≤ annealedMeasure p l IB + annealedMeasure p l (Prod.fst ⁻¹' Gᶜ) +
          annealedMeasure p l Mset :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := by
        rw [hfst]
        exact add_le_add le_rfl hMb

end SandpileBall
