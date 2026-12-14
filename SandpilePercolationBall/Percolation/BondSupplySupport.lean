import SandpilePercolationBall.Percolation.BondSupplyEnvironment
import SandpilePercolationBall.Percolation.BondSupplyMeasurable

/-!
# The supports of the drops and their span

Section 5 of the proof, "A supply of bonds". For an orientation `i`, let `𝔖_i` be the closed
support of the law of the drop `ξ_{(0,i)}` on the event that the bond `(0, i)` is open and the
origin lies in the infinite cluster `V`: the points `a` such that for every `ε > 0` this event,
intersected with `{|ξ_{(0,i)} - a| < ε}`, has positive probability (`dropSupport`). Probabilities
are outer measures, so no measurability is needed in the definition.

* By second countability, almost surely the drop of every open bond of orientation `i` in `V`
  lies in `𝔖_i` (`ae_liftDrop_mem_dropSupport`); for bonds away from the origin this is the
  translation invariance of bond percolation and the translation covariance of the drop.
* **Spanning** (`exists_mem_dropSupport_inner_ne_zero`): the supports span `ℝ^d`. If `v ≠ 0` were
  orthogonal to all of them, then almost surely `⟪v, Φ⟫` would be constant along every open bond
  of `V`, hence on `V` by the uniqueness of the infinite cluster; but `⟪v, Φ(y)⟫ = ⟪v, y⟫ + o(|y|)`
  and `V` meets every ball of radius `s/2` about `s v/|v|` for large `s`.

This is the statement "the supports of open-edge drops over all orientations span `ℝ^d`, by
countability, connectivity and the leading slopes" of the source.

## Main definitions

* `dropEvent i U`: the bond `(0, i)` is open, the origin lies in `V`, and its drop lies in `U`.
* `dropSupport p i`: the closed support `𝔖_i`.
-/

open MeasureTheory Filter Metric Asymptotics
open scoped InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The event that the bond `(0, i)` is open, the origin lies in the infinite cluster, and the
drop across `(0, i)` lies in `U`. -/
def dropEvent (i : Fin d) (U : Set (Space d)) : Set (Config d) :=
  {ω | ω (0, i) = true ∧ (0 : Site d) ∈ infiniteCluster ω ∧ liftDrop ω (0, i) ∈ U}

/-- The closed support `𝔖_i` of the law of the drop across `(0, i)` on the event that `(0, i)` is
open and the origin lies in the infinite cluster. -/
def dropSupport (p : unitInterval) (i : Fin d) : Set (Space d) :=
  {a | ∀ ε > 0, 0 < percolation d p (dropEvent i (ball a ε))}

/-- The drop event grows with the set `U`. -/
theorem dropEvent_mono {i : Fin d} {U U' : Set (Space d)} (h : U ⊆ U') :
    dropEvent i U ⊆ dropEvent i U' :=
  fun _ hω => ⟨hω.1, hω.2.1, h hω.2.2⟩

/-- Away from the support, a small ball carries no mass. -/
theorem exists_measure_dropEvent_eq_zero {p : unitInterval} {i : Fin d} {a : Space d}
    (ha : a ∉ dropSupport p i) : ∃ ε > 0, percolation d p (dropEvent i (ball a ε)) = 0 := by
  simp only [dropSupport, Set.mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at ha
  obtain ⟨ε, hε, h⟩ := ha
  exact ⟨ε, hε, h⟩

/-- The support is closed. -/
theorem isClosed_dropSupport (p : unitInterval) (i : Fin d) :
    IsClosed (dropSupport (d := d) p i) := by
  refine isOpen_compl_iff.1 (isOpen_iff.2 fun a ha => ?_)
  obtain ⟨ε, hε, h⟩ := exists_measure_dropEvent_eq_zero ha
  refine ⟨ε / 2, half_pos hε, fun b hb hbS => ?_⟩
  have h₁ := hbS (ε / 2) (half_pos hε)
  refine h₁.ne' (measure_mono_null (dropEvent_mono fun x hx => ?_) h)
  rw [mem_ball] at hb hx ⊢
  linarith [dist_triangle x b a]

/-- The drop across `(0, i)` lies in the support, almost surely on the event that `(0, i)` is
open and the origin lies in the infinite cluster. -/
theorem measure_dropEvent_compl_dropSupport (p : unitInterval) (i : Fin d) :
    percolation d p (dropEvent i (dropSupport p i)ᶜ) = 0 := by
  choose! ε hε hε0 using fun a (ha : a ∉ dropSupport (d := d) p i) =>
    exists_measure_dropEvent_eq_zero ha
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : {a : Space d // a ∉ dropSupport p i} => ball (a : Space d) (ε a))
    fun _ => isOpen_ball
  have hsub : dropEvent i (dropSupport p i)ᶜ ⊆
      ⋃ a ∈ T, dropEvent i (ball (a : Space d) (ε a)) := by
    intro ω hω
    have hmem : liftDrop ω (0, i) ∈
        ⋃ a : {a : Space d // a ∉ dropSupport p i}, ball (a : Space d) (ε a) :=
      Set.mem_iUnion.2 ⟨⟨_, hω.2.2⟩, mem_ball_self (hε _ hω.2.2)⟩
    rw [← hT] at hmem
    simp only [Set.mem_iUnion] at hmem ⊢
    obtain ⟨a, haT, ha⟩ := hmem
    exact ⟨a, haT, hω.1, hω.2.1, ha⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hTc).2 fun a _ => hε0 a a.2)

/-- **The drops lie in the supports.** Almost surely, for every open bond `(x, i)` with `x` in
the infinite cluster, the drop across `(x, i)` lies in `𝔖_i`. -/
theorem ae_liftDrop_mem_dropSupport (p : unitInterval) :
    ∀ᵐ ω ∂percolation d p, ∀ (x : Site d) (i : Fin d), ω (x, i) = true →
      x ∈ infiniteCluster ω → liftDrop ω (x, i) ∈ dropSupport p i := by
  refine ae_all_iff.2 fun x => ae_all_iff.2 fun i => ?_
  have hpre : {ω : Config d | ¬ (ω (x, i) = true → x ∈ infiniteCluster ω →
      liftDrop ω (x, i) ∈ dropSupport p i)} =
      shiftConfigEquiv x ⁻¹' dropEvent i (dropSupport p i)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_imp, Set.mem_preimage, coe_shiftConfigEquiv, dropEvent,
      Set.mem_compl_iff, mem_infiniteCluster_shiftConfig, liftDrop_shiftConfig, zero_add,
      shiftConfig]
  have hmp : MeasurePreserving (shiftConfigEquiv x) (percolation d p) (percolation d p) := by
    simpa using measurePreserving_shiftConfig p x
  rw [ae_iff, hpre, hmp.measure_preimage_equiv]
  exact measure_dropEvent_compl_dropSupport p i

/-! ### Spanning -/

/-- Almost surely coordinate lifts exist and are unique up to constants. -/
theorem ae_coordinateLiftsUnique (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} (hκ : 0 < κ)
    (hgood : GoodCubeEstimate d p) (hdens : ClusterDensityEstimate d p)
    (hgreen : GreenFunctionEstimate d p κ) :
    ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ := by
  have hθ := percolationProbability_pos (by omega) hgood
  obtain ⟨Cg, C₁, -, -, hae⟩ := ae_isLiftEnvironment hd hgood hdens hgreen
  filter_upwards [hae] with ω hω
  exact ⟨hω.coordinateLiftsUnique hd (mul_pos hθ hκ) hθ,
    hω.exists_isCoordinateLift_zero hd (mul_pos hθ hκ) hθ⟩

/-- The pairing of a vector with a difference of two vectors, coordinatewise. -/
private lemma abs_inner_sub_le (v X Y : Space d) :
    |⟪v, X⟫_ℝ - ⟪v, Y⟫_ℝ| ≤ ∑ i, |v i| * |X i - Y i| := by
  rw [← inner_sub_right]
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [abs_mul, mul_comm]

/-- Along open paths in the infinite cluster, a lift with drops orthogonal to `v` keeps
`⟪v, Φ⟫` constant. -/
private lemma inner_eq_of_reachable {ω : Config d} {Φ : Site d → Space d} {v : Space d}
    (hdrop : ∀ (u : Site d) (k : Fin d), ω (u, k) = true → u ∈ infiniteCluster ω →
      ⟪v, Φ u - Φ (u + unitVec k)⟫_ℝ = 0)
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (hxy : (openGraph ω).Reachable x y) :
    ⟪v, Φ x⟫_ℝ = ⟪v, Φ y⟫_ℝ := by
  obtain ⟨q⟩ := hxy
  induction q with
  | nil => rfl
  | @cons u w y hadj q ih =>
    have hw : w ∈ infiniteCluster ω := mem_infiniteCluster_of_openAdj hx hadj
    rw [← ih hw]
    obtain ⟨k, hk⟩ := hadj
    rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · have := hdrop u k hk hx
      rw [inner_sub_right, sub_eq_zero] at this
      exact this
    · have := hdrop w k hk hw
      rw [inner_sub_right, sub_eq_zero] at this
      exact this.symm

/-- **The supports span `ℝ^d`.** Every nonzero vector pairs nontrivially with some point of the
support of the drops of some orientation. -/
theorem exists_mem_dropSupport_inner_ne_zero (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : ClusterDensityEstimate d p)
    (hgreen : GreenFunctionEstimate d p κ) {v : Space d} (hv : v ≠ 0) :
    ∃ i, ∃ a ∈ dropSupport p i, ⟪v, a⟫_ℝ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hθ := percolationProbability_pos (by omega) hgood
  obtain ⟨ω, ⟨hU, Φ, hΦ⟩, hsupp, ⟨x₀, hx₀⟩, hball, hreach⟩ :=
    ((ae_coordinateLiftsUnique hd hκ hgood hdens hgreen).and
      ((ae_liftDrop_mem_dropSupport p).and ((ae_infiniteCluster_nonempty (by omega) hgood).and
        ((ae_exists_mem_infiniteCluster_ball (by omega) hdens hθ).and
          (ae_reachable_of_mem_infiniteCluster hgood))))).exists
  -- `⟪v, Φ⟫` is constant on the infinite cluster
  have hdrop : ∀ (u : Site d) (k : Fin d), ω (u, k) = true → u ∈ infiniteCluster ω →
      ⟪v, Φ u - Φ (u + unitVec k)⟫_ℝ = 0 := by
    intro u k hk hu
    have hu' : u + unitVec k ∈ infiniteCluster ω :=
      mem_infiniteCluster_of_openAdj hu ⟨k, Or.inl ⟨rfl, hk⟩⟩
    rw [← liftDrop_eq hU hΦ (e := (u, k)) hu hu']
    exact hcon k _ (hsupp u k hk hu)
  have hconst : ∀ y ∈ infiniteCluster ω, ⟪v, Φ y⟫_ℝ = ⟪v, Φ x₀⟫_ℝ := fun y hy =>
    (inner_eq_of_reachable hdrop hx₀ (hreach x₀ hx₀ y hy)).symm
  -- the sites of the infinite cluster near `s v / |v|`
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set M : ℝ := ∑ i, |v i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  set ε : ℝ := ‖v‖ / (8 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hsub : ∀ i, ∀ᶠ s in atTop,
      ballSup ω 0 s (fun x => Φ x i - (toEuclidean x - toEuclidean (0 : Site d)) i) ≤ ε * s := by
    intro i
    filter_upwards [isLittleO_iff.1 (hΦ.isLittleO i) hε0, eventually_ge_atTop 0] with s hs hs0
    rwa [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg hs0] at hs
  have hsub' := (Filter.eventually_all.2 hsub)
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((hball (1 / 2) (by norm_num) 1).and
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually hsub'))
  set s : ℝ := max (max S 1) (8 * |⟪v, Φ x₀⟫_ℝ| / ‖v‖ + 1)
  have hs₁ : 1 ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hs0 : 0 < s := by linarith
  obtain ⟨hs₂, hs₃⟩ := hS s ((le_max_left _ _).trans (le_max_left _ _))
  set c : Space d := s • (‖v‖⁻¹ • v)
  have hcn : ‖c‖ = s := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne', mul_one,
      Real.norm_of_nonneg hs0.le]
  have hc : ‖c‖ ≤ 1 * s := by rw [hcn, one_mul]
  obtain ⟨y, hyV, hyc⟩ := hs₂ c hc
  rw [mem_ball, dist_eq_norm] at hyc
  -- `⟪v, y⟫ ≥ s |v| / 2` and `|y| < 2 s`
  have hcv : ⟪v, c⟫_ℝ = s * ‖v‖ := by
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hinner : s * ‖v‖ / 2 ≤ ⟪v, toEuclidean y⟫_ℝ := by
    have h₁ : |⟪v, toEuclidean y - c⟫_ℝ| ≤ ‖v‖ * (1 / 2 * s) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hyc.le hvn.le)
    rw [inner_sub_right, hcv] at h₁
    linarith [(abs_le.1 h₁).1]
  have hy2s : y ∈ clusterBall ω 0 (2 * s) := by
    refine mem_clusterBall.2 ⟨hyV, ?_⟩
    rw [toEuclidean_zero, dist_zero_right]
    linarith [norm_le_norm_add_norm_sub' (toEuclidean y) c, norm_sub_rev (toEuclidean y) c]
  -- the lift is close to the identity at `y`
  have hclose : ∀ i, |Φ y i - toEuclidean y i| ≤ ε * (2 * s) := by
    intro i
    have h₁ := abs_le_ballSup
      (h := fun x => Φ x i - (toEuclidean x - toEuclidean (0 : Site d)) i) hy2s
    simp only [toEuclidean_zero, sub_zero] at h₁
    exact h₁.trans (by simpa only [id, toEuclidean_zero, sub_zero] using hs₃ i)
  have hdiff : |⟪v, Φ y⟫_ℝ - ⟪v, toEuclidean y⟫_ℝ| ≤ M * (ε * (2 * s)) := by
    refine (abs_inner_sub_le v _ _).trans ?_
    rw [hM, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hclose i) (abs_nonneg _)
  have hMε : M * (ε * (2 * s)) ≤ s * ‖v‖ / 4 := by
    have : M * ε ≤ ‖v‖ / 8 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  rw [hconst y hyV] at hdiff
  have hbig : 8 * |⟪v, Φ x₀⟫_ℝ| / ‖v‖ + 1 ≤ s := le_max_right _ _
  have h₂ : 8 * |⟪v, Φ x₀⟫_ℝ| < s * ‖v‖ := by
    rw [div_add_one hvn.ne', div_le_iff₀ hvn] at hbig
    linarith
  linarith [(abs_le.1 hdiff).1, le_abs_self ⟪v, Φ x₀⟫_ℝ, neg_abs_le ⟪v, Φ x₀⟫_ℝ]

end SandpileBall
