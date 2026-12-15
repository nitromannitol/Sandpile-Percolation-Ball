import SandpilePercolationBall.LocalDensity.AnnealedProductProxy
import SandpilePercolationBall.LocalDensity.AnnealedProductLocal
import SandpilePercolationBall.LocalDensity.AnnealedProductIndep

/-!
# The Haar probabilities at separated centers are nearly independent

A form of Lemma 5.3. Let `φ_i(ω) = localHaar ω z_i m A (E_i ω)` be the probability, under the Haar
measure `μ_z` of Section 3.3 at `z = z_i`, of an event `E_i` on the functions `S_{z_i} → ℝ/ℤ`,
where `S_z = V ∩ Q_{m+1}(z)`. Suppose that `E_i` is determined by the labeled graph in the cube
`Q_{R'}(z_i)`, `R' = (A + 1) m + 2`, that `R ≥ R'`, and that the centers are at pairwise sup
distance more than `2R`.

The function `ψ_i(ω) = φ_i(openOutside (Q_R(z_i)) ω)` only depends on the bonds with base point in
`Q_R(z_i)`, and these sets of bonds are pairwise disjoint, so the `ψ_i` are independent. Moreover
`ψ_i = φ_i` unless some site of `Q_{R'}(z_i)` is in the infinite cluster of
`openOutside (Q_R(z_i)) ω` but not in that of `ω`. Hence `|∫ ∏ φ_i - ∏ ∫ φ_i| ≤ 2 n ε`, where `ε`
bounds the probability of that event. For `R = (A + 3) m` the finite cluster bound gives
`ε_m = (2R' + 1)^d A₀ exp(-(R - R') / A₀) → 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Where the modified configuration has the right infinite cluster -/

section Proxy

variable {c : Site d} {r R m A : ℕ}

/-- If no site of `Q_r(c)` is in the infinite cluster of `openOutside (Q_R(c)) ω` but not in
that of `ω`, and `r ≤ R`, the two configurations have the same labeled graph in `Q_r(c)`. -/
theorem sameLabeledGraph_openOutside (hr : r ≤ R)
    (h : ∀ x ∈ latticeCube c r,
      x ∈ infiniteCluster (openOutside (latticeCube c R) ω) → x ∈ infiniteCluster ω) :
    SameLabeledGraph (latticeCube c r) ω (openOutside (latticeCube c R) ω) :=
  ⟨fun _ h₁ h₂ => (openOutside_of_mem (latticeCube_mono hr h₁) (latticeCube_mono hr h₂)).symm,
    fun x hx => ⟨mem_infiniteCluster_openOutside_of_mem, h x hx⟩⟩

/-- If no site of `Q_{(A+1)m+2}(c)` is wrongly placed in the infinite cluster by
`openOutside (Q_R(c))`, the Haar probability of an event local in `Q_{(A+1)m+2}(c)` is the same
for `ω` and for `openOutside (Q_R(c)) ω`. -/
theorem localHaar_openOutside_eq
    {E : (T : Finset (Site d)) → Config d → Set (T → UnitAddCircle)}
    (hE : IsLocalPhaseEvent (latticeCube c ((A + 1) * m + 2)) E) (hR : (A + 1) * m + 2 ≤ R)
    (h : ∀ x ∈ latticeCube c ((A + 1) * m + 2),
      x ∈ infiniteCluster (openOutside (latticeCube c R) ω) → x ∈ infiniteCluster ω) :
    localHaar ω c m A (E (cubeSites ω c (m + 1)) ω) =
      localHaar (openOutside (latticeCube c R) ω) c m A
        (E (cubeSites (openOutside (latticeCube c R) ω) c (m + 1))
          (openOutside (latticeCube c R) ω)) := by
  have h₁ : A * m ≤ (A + 1) * m := Nat.mul_le_mul_right m A.le_succ
  have h₂ : m ≤ (A + 1) * m := Nat.le_mul_of_pos_left m A.succ_pos
  exact hE.localHaar_eq (sameLabeledGraph_openOutside hR h) (by omega) (by omega)

end Proxy

/-! ### The comparison -/

section Comparison

variable (p : unitInterval) {ι : Type*} (I : Finset ι) (z : ι → Site d) {m A R : ℕ}
  (E : ι → (T : Finset (Site d)) → Config d → Set (T → UnitAddCircle))

/-- The hypotheses of the comparison give those of the comparison of products of nearly local
functions. -/
private theorem comparison_hyps (hR : (A + 1) * m + 2 ≤ R)
    (hE : ∀ i ∈ I, IsLocalPhaseEvent (latticeCube (z i) ((A + 1) * m + 2)) (E i))
    (hz : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ k, 2 * (R : ℤ) < |z i k - z j k|) {ε : ℝ≥0∞}
    (hε : ∀ i ∈ I, percolation d p {ω | ∃ x ∈ latticeCube (z i) ((A + 1) * m + 2),
      x ∈ infiniteCluster (openOutside (latticeCube (z i) R) ω) ∧ x ∉ infiniteCluster ω} ≤ ε)
    (φ : ι → Config d → ℝ≥0∞)
    (hφ : φ = fun i ω => localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω)) :
    (I : Set ι).PairwiseDisjoint (fun i => bondsNear (z i) (R : ℝ)) ∧
      ∀ i ∈ I, percolation d p
        {ω | φ i ω ≠ φ i (openOutside (latticeCube (z i) R) ω)} ≤ ε := by
  refine ⟨fun i hi j hj hij => ?_, fun i hi => (measure_mono fun ω hne => ?_).trans (hε i hi)⟩
  · obtain ⟨k, hk⟩ := hz i hi j hj hij
    exact disjoint_bondsNear (i := k) (by exact_mod_cast hk)
  · by_contra hno
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hno
    subst hφ
    exact hne (localHaar_openOutside_eq (hE i hi) hR hno)

/-- **Comparison of products, upper bound.** Let `E_i` be local in `Q_{R'}(z_i)` with
`R' = (A + 1) m + 2 ≤ R`, let the centers `z_i` be at pairwise sup distance more than `2R`, and
let `ε` bound the probability that some site of `Q_{R'}(z_i)` is in the infinite cluster of
`openOutside (Q_R(z_i)) ω` but not in that of `ω`. Then the expected product of the Haar
probabilities is at most the product of their expectations plus `2 n ε`. -/
theorem lintegral_prod_localHaar_le (hR : (A + 1) * m + 2 ≤ R)
    (hE : ∀ i ∈ I, IsLocalPhaseEvent (latticeCube (z i) ((A + 1) * m + 2)) (E i))
    (hz : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ k, 2 * (R : ℤ) < |z i k - z j k|) {ε : ℝ≥0∞}
    (hε : ∀ i ∈ I, percolation d p {ω | ∃ x ∈ latticeCube (z i) ((A + 1) * m + 2),
      x ∈ infiniteCluster (openOutside (latticeCube (z i) R) ω) ∧ x ∉ infiniteCluster ω} ≤ ε) :
    ∫⁻ ω, ∏ i ∈ I, localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω) ∂percolation d p ≤
      ∏ i ∈ I, ∫⁻ ω, localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω)
        ∂percolation d p + 2 * I.card * ε := by
  set φ : ι → Config d → ℝ≥0∞ :=
    fun i ω => localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω) with hφ
  obtain ⟨hS, hφψ⟩ := comparison_hyps p I z E hR hE hz hε φ hφ
  exact lintegral_prod_le_prod_lintegral_add p I (φ := φ)
    (ψ := fun i ω => φ i (openOutside (latticeCube (z i) R) ω)) (fun _ _ _ => prob_le_one)
    (fun _ _ _ => prob_le_one) (fun i _ => measurable_comp_openOutside (φ i) (z i) R)
    (fun i _ => dependsOn_comp_openOutside (φ i) (z i) R) hS hφψ

/-- **Comparison of products, lower bound.** Under the hypotheses of
`lintegral_prod_localHaar_le`, the product of the expectations is at most the expected product
plus `2 n ε`. -/
theorem prod_lintegral_localHaar_le (hR : (A + 1) * m + 2 ≤ R)
    (hE : ∀ i ∈ I, IsLocalPhaseEvent (latticeCube (z i) ((A + 1) * m + 2)) (E i))
    (hz : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ k, 2 * (R : ℤ) < |z i k - z j k|) {ε : ℝ≥0∞}
    (hε : ∀ i ∈ I, percolation d p {ω | ∃ x ∈ latticeCube (z i) ((A + 1) * m + 2),
      x ∈ infiniteCluster (openOutside (latticeCube (z i) R) ω) ∧ x ∉ infiniteCluster ω} ≤ ε) :
    ∏ i ∈ I, ∫⁻ ω, localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω) ∂percolation d p ≤
      ∫⁻ ω, ∏ i ∈ I, localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω)
        ∂percolation d p + 2 * I.card * ε := by
  set φ : ι → Config d → ℝ≥0∞ :=
    fun i ω => localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω) with hφ
  obtain ⟨hS, hφψ⟩ := comparison_hyps p I z E hR hE hz hε φ hφ
  exact prod_lintegral_le_lintegral_prod_add p I (φ := φ)
    (ψ := fun i ω => φ i (openOutside (latticeCube (z i) R) ω)) (fun _ _ _ => prob_le_one)
    (fun _ _ _ => prob_le_one) (fun i _ => measurable_comp_openOutside (φ i) (z i) R)
    (fun i _ => dependsOn_comp_openOutside (φ i) (z i) R) hS hφψ

end Comparison

/-! ### The error for `R = (A + 3) m` -/

section Limit

/-- The bound `(2R' + 1)^d A₀ exp(-(R - R') / A₀)` for `R' = (A + 1) m + 2` and
`R = (A + 3) m` tends to zero as `m → ∞`. -/
theorem tendsto_labelErrorBound {A₀ : ℝ} (hA₀ : 0 < A₀) (A : ℕ) :
    Tendsto (fun m : ℕ => (2 * (((A + 1) * m + 2 : ℕ) : ℝ) + 1) ^ d *
      (A₀ * Real.exp (-((((A + 3) * m : ℕ) : ℝ) - (((A + 1) * m + 2 : ℕ) : ℝ)) / A₀)))
      atTop (𝓝 0) := by
  have hb : 0 < 2 / A₀ := by positivity
  set K : ℝ := (2 * A + 7 : ℝ) ^ d * (A₀ * Real.exp (2 / A₀)) with hK
  have hlim : Tendsto (fun m : ℕ => K * ((m : ℝ) ^ (d : ℝ) * Real.exp (-(2 / A₀) * m))) atTop
      (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d (2 / A₀) hb).comp
      tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp : Real.exp (-((((A + 3) * m : ℕ) : ℝ) - (((A + 1) * m + 2 : ℕ) : ℝ)) / A₀) =
      Real.exp (2 / A₀) * Real.exp (-(2 / A₀) * m) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hpoly : 2 * (((A + 1) * m + 2 : ℕ) : ℝ) + 1 ≤ (2 * A + 7) * m := by
    push_cast
    nlinarith
  rw [hexp, Real.rpow_natCast]
  calc (2 * (((A + 1) * m + 2 : ℕ) : ℝ) + 1) ^ d *
        (A₀ * (Real.exp (2 / A₀) * Real.exp (-(2 / A₀) * m)))
      ≤ ((2 * A + 7) * m) ^ d * (A₀ * (Real.exp (2 / A₀) * Real.exp (-(2 / A₀) * m))) := by
        gcongr
    _ = K * ((m : ℝ) ^ d * Real.exp (-(2 / A₀) * m)) := by
        rw [hK, mul_pow]
        ring

variable {p : unitInterval}

/-- **Near independence for finitely many centers.** Under the good-cube estimate, for every
`A` there are errors `ε_m → 0` such that, for `m ≥ 1`, events `E_i` local in
`Q_{(A+1)m+2}(z_i)` and centers `z_i` at pairwise sup distance more than `2 (A + 3) m`,
`|∫ ∏ φ_i - ∏ ∫ φ_i| ≤ 2 n ε_m`, where `φ_i(ω) = localHaar ω z_i m A (E_i ω)` and `n` is the
number of centers. -/
theorem exists_tendsto_lintegral_prod_localHaar (hp : GoodCubeEstimate d p) (A : ℕ) :
    ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
      ∀ m : ℕ, 0 < m → ∀ {ι : Type*} (I : Finset ι) (z : ι → Site d)
        (E : ι → (T : Finset (Site d)) → Config d → Set (T → UnitAddCircle)),
        (∀ i ∈ I, IsLocalPhaseEvent (latticeCube (z i) ((A + 1) * m + 2)) (E i)) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ k, 2 * (((A + 3) * m : ℕ) : ℤ) < |z i k - z j k|) →
        ∫⁻ ω, ∏ i ∈ I, localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω)
            ∂percolation d p ≤
          ∏ i ∈ I, ∫⁻ ω, localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω)
            ∂percolation d p + 2 * I.card * ε m ∧
        ∏ i ∈ I, ∫⁻ ω, localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω)
            ∂percolation d p ≤
          ∫⁻ ω, ∏ i ∈ I, localHaar ω (z i) m A (E i (cubeSites ω (z i) (m + 1)) ω)
            ∂percolation d p + 2 * I.card * ε m := by
  obtain ⟨A₀, hA₀, hlab⟩ := exists_measure_labelError_le hp
  refine ⟨fun m => ENNReal.ofReal ((2 * (((A + 1) * m + 2 : ℕ) : ℝ) + 1) ^ d *
      (A₀ * Real.exp (-((((A + 3) * m : ℕ) : ℝ) - (((A + 1) * m + 2 : ℕ) : ℝ)) / A₀))), ?_,
    fun m hm ι I z E hE hz => ?_⟩
  · have h := ENNReal.tendsto_ofReal (tendsto_labelErrorBound (d := d) hA₀ A)
    rwa [ENNReal.ofReal_zero] at h
  · have hR : (A + 1) * m + 2 ≤ (A + 3) * m := by nlinarith
    exact ⟨lintegral_prod_localHaar_le p I z E hR hE hz fun i _ => hlab _ _ _,
      prod_lintegral_localHaar_le p I z E hR hE hz fun i _ => hlab _ _ _⟩

end Limit

/-- Distinct centers of a row at spacing `K m` with `2R < K m` are at sup distance more than
`2R`. -/
theorem IsRow.exists_lt_abs_sub {Z : Finset (Site d)} {K m R : ℕ} (hZ : IsRow Z (K * m))
    (hK : 2 * R < K * m) {z y : Site d} (hz : z ∈ Z) (hy : y ∈ Z) (hzy : z ≠ y) :
    ∃ k, 2 * (R : ℤ) < |z k - y k| := by
  obtain ⟨k, hk⟩ := hZ.2 z hz y hy hzy
  refine ⟨k, lt_of_lt_of_le ?_ hk⟩
  exact_mod_cast hK

end SandpileBall
