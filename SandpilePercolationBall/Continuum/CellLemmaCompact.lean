import SandpilePercolationBall.Continuum.CellLemma

/-!
# The cell lemma for a compact family in `C(B̄₁) × L¹(B₁)`

Let `𝒦` be a compact set of pairs `(W, f) ∈ C(B̄₁) × L¹(B₁)` (sup norm times `L¹` norm) with
`-a Δ W = f` weakly in `B₁`, `|f| ≤ M` a.e., and
`|{X ∈ J : σ (f(X)/(2da) - d_*) > 6ν}| ≥ α` for a cube `J ⊆ B₁`. Then `cell_lemma` gives, for every
`ε > 0`, a finite set `𝒩` of smooth functions and `k₀` such that for `k ≥ k₀`, `log |𝒩| ≤ ε k`
and every `(W, f) ∈ 𝒦` has `F ∈ 𝒩` and slopes satisfying the conclusions `IsCellApprox` of the
cell lemma.

The function `W` is extended to `ℝᵈ` by `extendBall W = W ∘ ballRetraction`, where
`ballRetraction X = X / max 1 |X|` is the radial retraction onto `B̄₁`; the extension agrees with
`W` on `B̄₁`, which contains the balls `B̄_{2h}(X_C)` of the cell lemma once `k` is large.

The proof applies `cell_lemma_of_totallyBounded` with `O = B₁` to the image of `𝒦` under
`(W, f) ↦ (extendBall W, 1_{B₁} f)`; total boundedness follows from compactness, since the sup
distance of the extensions on `B₁` and the `L¹(B₁)` distance are bounded by the distance in
`C(B̄₁) × L¹(B₁)`.
-/

open MeasureTheory Set Filter Topology Metric Laplacian

namespace SandpileBall

variable {d : ℕ} {a M : ℝ}

/-! ### Extension from the closed unit ball -/

/-- The radial retraction `X ↦ X / max 1 |X|` of `ℝᵈ` onto the closed unit ball. -/
noncomputable def ballRetraction (X : Space d) : closedBall (0 : Space d) 1 :=
  ⟨(max 1 ‖X‖)⁻¹ • X, by
    have hpos : 0 < max 1 ‖X‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, inv_mul_le_one₀ hpos]
    exact le_max_right _ _⟩

theorem continuous_ballRetraction : Continuous (ballRetraction (d := d)) :=
  (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id).subtype_mk _

theorem coe_ballRetraction_of_mem {X : Space d} (hX : X ∈ closedBall (0 : Space d) 1) :
    (ballRetraction X : Space d) = X := by
  rw [mem_closedBall, dist_zero_right] at hX
  simp [ballRetraction, max_eq_left hX]

/-- The extension of `W ∈ C(B̄₁)` to `ℝᵈ` which is constant along rays outside the ball. -/
noncomputable def extendBall (W : C(closedBall (0 : Space d) 1, ℝ)) (X : Space d) : ℝ :=
  W (ballRetraction X)

theorem continuous_extendBall (W : C(closedBall (0 : Space d) 1, ℝ)) :
    Continuous (extendBall W) :=
  W.continuous.comp continuous_ballRetraction

theorem extendBall_of_mem (W : C(closedBall (0 : Space d) 1, ℝ)) {X : Space d}
    (hX : X ∈ closedBall (0 : Space d) 1) : extendBall W X = W ⟨X, hX⟩ := by
  rw [extendBall]
  congr 1
  exact Subtype.ext (coe_ballRetraction_of_mem hX)

theorem abs_extendBall_sub_le (W W' : C(closedBall (0 : Space d) 1, ℝ)) (X : Space d) :
    |extendBall W X - extendBall W' X| ≤ dist W W' := by
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

/-! ### The cell lemma -/

/-- **Cell lemma** for a compact family `𝒦 ⊆ C(B̄₁) × L¹(B₁)` of weak solutions of
`-a Δ W = f` in `B₁` with `|f| ≤ M` and `|{X ∈ J : σ (f/(2da) - d_*) > 6ν}| ≥ α`, where
`J = cube b L ⊆ B₁`: for every `ε > 0` there are a finite set `𝒩` of smooth functions and `k₀`
such that for `k ≥ k₀`, `log |𝒩| ≤ ε k`, and every `(W, f) ∈ 𝒦` has `F ∈ 𝒩` and slopes `s`
with `IsCellApprox b L K k d_* ν α σ ε (extendBall W) F s`. -/
theorem cell_lemma (hd : 2 ≤ d) (ha : 0 < a) (hM : 0 < M) (b : Fin d → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hJ : cube b L ⊆ ball (0 : Space d) 1) {K : ℝ} (hK : 1 ≤ K)
    {dstar ν α σ : ℝ} (hν : 0 < ν) (hα : 0 < α) (hσ : |σ| ≤ 1)
    {𝒦 : Set (C(closedBall (0 : Space d) 1, ℝ) × Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)))}
    (h𝒦 : IsCompact 𝒦)
    (heq : ∀ p ∈ 𝒦, IsWeakLaplacianEqOn a (extendBall p.1) (fun X => -p.2 X) (ball 0 1))
    (hfM : ∀ p ∈ 𝒦, ∀ᵐ X ∂(volume.restrict (ball (0 : Space d) 1)), |p.2 X| ≤ M)
    (hdes : ∀ p ∈ 𝒦,
      α ≤ volume.real {X | X ∈ cube b L ∧ 6 * ν < σ * (p.2 X / (2 * d * a) - dstar)})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒩 : Finset (Space d → ℝ), (∀ F ∈ 𝒩, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) ∧
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Real.log 𝒩.card ≤ ε * k ∧
        ∀ p ∈ 𝒦, ∃ F ∈ 𝒩, ∃ s : (Fin d → Fin (cellCount L k)) → Fin d → ℝ,
          IsCellApprox b L K k dstar ν α σ ε (extendBall p.1) F s := by
  classical
  have hB : MeasurableSet (ball (0 : Space d) 1) := measurableSet_ball
  set Φ : (C(closedBall (0 : Space d) 1, ℝ) × Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1))) →
      (Space d → ℝ) × (Space d → ℝ) := fun p =>
    (extendBall p.1, (ball (0 : Space d) 1).indicator p.2)
  have hind : ∀ (f : Space d → ℝ), ∀ X ∈ ball (0 : Space d) 1,
      (ball (0 : Space d) 1).indicator f X = f X := fun f X hX =>
    indicator_of_mem hX f
  -- the hypotheses for the image of `𝒦`
  have hW : ∀ p' ∈ Φ '' 𝒦, Continuous p'.1 := by
    rintro _ ⟨p, -, rfl⟩
    exact continuous_extendBall p.1
  have hf : ∀ p' ∈ Φ '' 𝒦, AEStronglyMeasurable p'.2 volume := by
    rintro _ ⟨p, -, rfl⟩
    exact ((Lp.stronglyMeasurable p.2).indicator hB).aestronglyMeasurable
  have hfM' : ∀ p' ∈ Φ '' 𝒦, ∀ᵐ X, |p'.2 X| ≤ M := by
    rintro _ ⟨p, hp, rfl⟩
    filter_upwards [(ae_restrict_iff' hB).1 (hfM p hp)] with X hX
    by_cases hXB : X ∈ ball (0 : Space d) 1
    · simp only [Φ, hind _ X hXB]
      exact hX hXB
    · simp only [Φ, indicator_of_notMem hXB, abs_zero]
      exact hM.le
  have heq' : ∀ p' ∈ Φ '' 𝒦, IsWeakLaplacianEqOn a p'.1 (fun X => -p'.2 X) (ball 0 1) := by
    rintro _ ⟨p, hp, rfl⟩ φ hφ hφc hφB
    rw [heq p hp φ hφ hφc hφB]
    congr 1
    funext X
    by_cases hXB : X ∈ ball (0 : Space d) 1
    · simp only [Φ, hind _ X hXB]
    · have : φ X = 0 := image_eq_zero_of_notMem_tsupport fun h => hXB (hφB h)
      simp [this]
  have hdes' : ∀ p' ∈ Φ '' 𝒦,
      α ≤ volume.real {X | X ∈ cube b L ∧ 6 * ν < σ * (p'.2 X / (2 * d * a) - dstar)} := by
    rintro _ ⟨p, hp, rfl⟩
    have hset : {X | X ∈ cube b L ∧ 6 * ν < σ * ((Φ p).2 X / (2 * d * a) - dstar)} =
        {X | X ∈ cube b L ∧ 6 * ν < σ * (p.2 X / (2 * d * a) - dstar)} := by
      ext X
      constructor <;> rintro ⟨hX, h⟩ <;> refine ⟨hX, ?_⟩ <;>
        simpa only [Φ, hind _ X (hJ hX)] using h
    rw [hset]
    exact hdes p hp
  have htb : ∀ η > 0, ∃ T : Finset ((Space d → ℝ) × (Space d → ℝ)), ↑T ⊆ Φ '' 𝒦 ∧
      ∀ p' ∈ Φ '' 𝒦, ∃ q' ∈ T,
        (∀ X ∈ ball (0 : Space d) 1, |p'.1 X - q'.1 X| ≤ η) ∧
          ∫ X in ball (0 : Space d) 1, |p'.2 X - q'.2 X| ≤ η := by
    intro η hη
    obtain ⟨t, ht𝒦, htfin, hcover⟩ := finite_approx_of_totallyBounded h𝒦.totallyBounded η hη
    refine ⟨htfin.toFinset.image Φ, ?_, ?_⟩
    · intro p' hp'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp'
      exact ⟨q, ht𝒦 ((Set.Finite.mem_toFinset htfin).1 hq), rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.1 (hcover hp)
      refine ⟨Φ q, Finset.mem_image_of_mem Φ ((Set.Finite.mem_toFinset htfin).2 hqt), ?_, ?_⟩
      · have hdist : dist p.1 q.1 < η :=
          lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) (mem_ball.1 hpq)
        exact fun X _ => (abs_extendBall_sub_le p.1 q.1 X).trans hdist.le
      · have hdist : dist p.2 q.2 < η :=
          lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) (mem_ball.1 hpq)
        calc ∫ X in ball (0 : Space d) 1, |(Φ p).2 X - (Φ q).2 X|
            = ∫ X in ball (0 : Space d) 1, ‖(p.2 - q.2 : Lp ℝ 1 _) X‖ := by
              rw [setIntegral_congr_fun hB (g := fun X => |p.2 X - q.2 X|) fun X hX => by
                simp only [Φ, hind _ X hX]]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub p.2 q.2] with X hX
              rw [hX, Pi.sub_apply, Real.norm_eq_abs]
          _ = dist p.2 q.2 := by rw [dist_eq_norm, L1.norm_eq_integral_norm]
          _ ≤ η := hdist.le
  obtain ⟨𝒩, h𝒩, k₀, hk₀⟩ := cell_lemma_of_totallyBounded hd ha hM isOpen_ball
    measure_ball_lt_top.ne b hL hJ hK hν hα hσ hW hf hfM' heq' hdes' htb hε
  refine ⟨𝒩, h𝒩, k₀, fun k hk => ⟨(hk₀ k hk).1, fun p hp => ?_⟩⟩
  exact (hk₀ k hk).2 (Φ p) (mem_image_of_mem Φ hp)

end SandpileBall
