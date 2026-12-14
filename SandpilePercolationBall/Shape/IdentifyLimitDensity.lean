import SandpilePercolationBall.Shape.IdentifyLimitSites
import SandpilePercolationBall.Shape.IdentifyLimitTranslate
import SandpilePercolationBall.Shape.LimitLemmasDensity

/-!
# The limiting density on the positive set of the profile

Identification step of Section 1: where the candidate profile `U = Γ - Γ ⋆ σ` is positive away
from the origin, every relatively compact ball eventually fires throughout its cluster sites, so
the local density theorem applies to `-u` and gives `-κ Δ(-U) = lam` there. Comparing with
`a ΔU = σ`, `a = θ κ`, yields `σ = θ lam` almost everywhere on `{U > 0} \ {0}`.

The local density theorem is stated in absolute coordinates `x / R`, while `U` is the limit in
the coordinates `X_x = (x - o) / R` centered at the source. Since `|o| ≤ C R`, along a further
subsequence `o / R` converges to some `X₀`, and the two coordinate systems differ by the
translation by `X₀` in the limit.

* `IsHeightLimit.eventually_abs_sub_lt_of_tendsto`: if `o / R → X₀`, then
  `R^{-2} u(x) - U(x / R - X₀) → 0` uniformly on cluster sites with `x / R` in a compact set
  avoiding `X₀`.
* `IsGoodEnvironment.isWeakPoissonSolution_of_tendsto`: the local density theorem applied to
  `-u`, in absolute coordinates.
* `IsGoodEnvironment.ae_eq_of_candidateProfile_pos`: `σ = θ lam` almost everywhere on
  `{U > 0} \ {0}`.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ} {a : ℝ} {σ : Space d → ℝ} {ω : Config d} {o : ℕ → Site d}
  {u : ℕ → Site d → ℕ} {N : ℕ → ℕ}

/-- **Convergence in absolute coordinates.** Suppose that `o / R → X₀` along the subsequence.
Then `R^{-2} u(x) - U(x / R - X₀) → 0` uniformly on the cluster sites with `x / R` in a compact
set `K` not containing `X₀`. -/
theorem IsHeightLimit.eventually_abs_sub_lt_of_tendsto (hlim : IsHeightLimit d a ω o u N σ)
    (hU : ContinuousOn (candidateProfile d a σ) {0}ᶜ) {X₀ : Space d}
    (hX₀ : Tendsto (fun k => (scale d (N k))⁻¹ • toEuclidean (o (N k))) atTop (𝓝 X₀))
    {K : Set (Space d)} (hK : IsCompact K) (hKX₀ : X₀ ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
      |(u (N k) x : ℝ) / scale d (N k) ^ 2 -
        candidateProfile d a σ ((scale d (N k))⁻¹ • toEuclidean x - X₀)| < ε := by
  set K₁ := (fun Y => Y - X₀) '' K
  have hK₁ : IsCompact K₁ := hK.image (continuous_sub_right X₀)
  have hK₁0 : K₁ ⊆ {0}ᶜ := by
    rintro _ ⟨Y, hY, rfl⟩ h
    exact hKX₀ (sub_eq_zero.1 h ▸ hY)
  obtain ⟨δ, hδ, hδK⟩ := hK₁.exists_cthickening_subset_open isOpen_compl_singleton hK₁0
  have hK₂ : IsCompact (cthickening δ K₁) := hK₁.cthickening
  obtain ⟨η, hη, hUη⟩ := Metric.uniformContinuousOn_iff.1
    (hK₂.uniformContinuousOn_of_continuous (hU.mono hδK)) (ε / 2) (half_pos hε)
  have hK₂0 : (0 : Space d) ∉ cthickening δ K₁ := fun h => hδK h rfl
  filter_upwards [hlim.2.2 _ hK₂ hK₂0 (ε / 2) (half_pos hε),
    hX₀.eventually (ball_mem_nhds X₀ (lt_min hη hδ))] with k hk hdk x hx hxK
  set Z := (scale d (N k))⁻¹ • toEuclidean x
  have hZ : Z - X₀ ∈ K₁ := ⟨Z, hxK, rfl⟩
  have hXZ : scaledPosition d (o (N k)) (N k) x =
      Z - (scale d (N k))⁻¹ • toEuclidean (o (N k)) := smul_sub _ _ _
  have hdist : dist (scaledPosition d (o (N k)) (N k) x) (Z - X₀) < min η δ := by
    rw [hXZ, dist_sub_left]
    exact mem_ball.1 hdk
  have hmem : scaledPosition d (o (N k)) (N k) x ∈ cthickening δ K₁ :=
    mem_cthickening_of_dist_le _ _ _ _ hZ (hdist.le.trans (min_le_right _ _))
  have h₁ := hk x hx hmem
  have h₂ := hUη _ hmem _ (self_subset_cthickening K₁ hZ) (hdist.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at h₂
  calc _ ≤ |(u (N k) x : ℝ) / scale d (N k) ^ 2 -
          candidateProfile d a σ (scaledPosition d (o (N k)) (N k) x)| +
        |candidateProfile d a σ (scaledPosition d (o (N k)) (N k) x) -
          candidateProfile d a σ (Z - X₀)| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
    _ = ε := add_halves ε

/-- **The local density theorem along the subsequence.** Suppose that `o / R → X₀` along the
subsequence. On the open set of points `Y` with `Y ≠ X₀` and `U(Y - X₀) > 0`, every closed ball
eventually consists of fired sites other than the source, so the local density theorem applies
to `-u` and gives `-κ ΔW = lam` weakly for `W(Y) = -U(Y - X₀)`. -/
theorem IsGoodEnvironment.isWeakPoissonSolution_of_tendsto {p : unitInterval} {κ lam : ℝ}
    (hω : IsGoodEnvironment d p κ lam ω) (hlim : IsHeightLimit d a ω o u N σ)
    (hN : Tendsto N atTop atTop) (hodo : ∀ᶠ n in atTop, IsOdometer ω (o n) n (u n))
    (hU : ContinuousOn (candidateProfile d a σ) {0}ᶜ) {X₀ : Space d}
    (hX₀ : Tendsto (fun k => (scale d (N k))⁻¹ • toEuclidean (o (N k))) atTop (𝓝 X₀)) :
    IsWeakPoissonSolution κ lam (fun Y => -candidateProfile d a σ (Y - X₀))
      {Y | Y - X₀ ≠ 0 ∧ 0 < candidateProfile d a σ (Y - X₀)} := by
  have hO : IsOpen {Y | Y - X₀ ≠ 0 ∧ 0 < candidateProfile d a σ (Y - X₀)} :=
    (hU.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi).preimage
      (continuous_sub_right X₀)
  have hW : ContinuousOn (fun Y => -candidateProfile d a σ (Y - X₀))
      {Y | Y - X₀ ≠ 0 ∧ 0 < candidateProfile d a σ (Y - X₀)} :=
    (hU.comp (continuous_sub_right X₀).continuousOn fun _ hY => hY.1).neg
  refine hω.localDensity N hN _ hO (fun k x => -(u (N k) x : ℤ)) _ hW
    (fun c r hr hcr => ?_) fun K hK hKO ε hε => ?_
  · have hX₀c : X₀ ∉ closedBall c r := fun h => (hcr h).1 (sub_self X₀)
    have hf : ContinuousOn (fun Y => candidateProfile d a σ (Y - X₀)) (closedBall c r) :=
      hU.comp (continuous_sub_right X₀).continuousOn fun _ hY => (hcr hY).1
    obtain ⟨Y₀, hY₀, hmin⟩ :=
      (isCompact_closedBall c r).exists_isMinOn (nonempty_closedBall.2 hr.le) hf
    have hm : 0 < candidateProfile d a σ (Y₀ - X₀) := (hcr hY₀).2
    filter_upwards [hlim.eventually_abs_sub_lt_of_tendsto hU hX₀ (isCompact_closedBall c r)
        hX₀c hm, hN.eventually hodo,
      hX₀.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hX₀c)] with k hk hok hko
    refine hok.isStableOn_and_isBurnable_laplacian_neg (fun x hx => ?_)
      fun ho => hko (ball_subset_closedBall ho.2)
    have hxK : (scale d (N k))⁻¹ • toEuclidean x ∈ closedBall c r := ball_subset_closedBall hx.2
    have h := hk x hx.1 hxK
    have hle := isMinOn_iff.1 hmin _ hxK
    refine Nat.pos_of_ne_zero fun hux => ?_
    rw [hux, Nat.cast_zero, zero_div, zero_sub, abs_neg] at h
    exact (le_abs_self _).not_gt (h.trans_le hle)
  · have hX₀K : X₀ ∉ K := fun h => (hKO h).1 (sub_self X₀)
    filter_upwards [hlim.eventually_abs_sub_lt_of_tendsto hU hX₀ hK hX₀K hε] with k hk x hx hxK
    convert hk x hx hxK using 1
    rw [← abs_neg]
    congr 1
    push_cast
    ring

/-- **The density on the positive set.** In a good environment, along a subsequence with height
limit `σ`, `σ = θ lam` almost everywhere on the set where the candidate profile
`U = Γ - Γ ⋆ σ` is positive, away from the origin. Here `a = θ κ` and the sources satisfy
`|o| ≤ C R`. -/
theorem IsGoodEnvironment.ae_eq_of_candidateProfile_pos (hd : 2 ≤ d) {p : unitInterval}
    {κ lam : ℝ} (hκ : 0 < κ) (hθ : 0 < percolationProbability d p)
    (hω : IsGoodEnvironment d p κ lam ω) {C : ℝ}
    (hseq : ∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n))
    (hN : StrictMono N) (hσ : Measurable σ) (hσb : ∃ M, ∀ Y, |σ Y| ≤ M)
    (hσc : HasCompactSupport σ)
    (hlim : IsHeightLimit d (homogenizedConductivity d p κ) ω o u N σ) :
    ∀ᵐ X, X ≠ 0 → 0 < candidateProfile d (homogenizedConductivity d p κ) σ X →
      σ X = percolationProbability d p * lam := by
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  have hU := continuousOn_candidateProfile hd ha hσ hσb hσc
  have hfreq : ∃ᶠ k in atTop,
      (scale d (N k))⁻¹ • toEuclidean (o (N k)) ∈ closedBall (0 : Space d) C := by
    refine Eventually.frequently ?_
    filter_upwards [hN.tendsto_atTop.eventually hseq,
      hN.tendsto_atTop.eventually_gt_atTop 0] with k hk hk0
    have hR := scale_pos d hk0
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
      inv_mul_le_iff₀ hR]
    linarith [hk.1]
  obtain ⟨X₀, -, ψ, hψ, hX₀⟩ := (isCompact_closedBall (0 : Space d) C).tendsto_subseq' hfreq
  have hW := hω.isWeakPoissonSolution_of_tendsto (hlim.comp hψ) (hN.comp hψ).tendsto_atTop
    (hseq.mono fun _ h => h.2) hU hX₀
  have hW' : IsWeakPoissonSolution κ lam
      (fun X => -candidateProfile d (homogenizedConductivity d p κ) σ X)
      {X | X ≠ 0 ∧ 0 < candidateProfile d (homogenizedConductivity d p κ) σ X} := by
    convert hW.comp_add_right X₀ using 1
    · funext X
      simp
    · ext X
      simp
  have hO : IsOpen {X : Space d | X ≠ 0 ∧
      0 < candidateProfile d (homogenizedConductivity d p κ) σ X} :=
    hU.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
  filter_upwards [hW'.ae_eq_mul_of_candidateProfile hO hd ha (θ := percolationProbability d p)
    rfl hσ hσb hσc] with X hX hX0 hUX
  exact hX ⟨hX0, hUX⟩

end SandpileBall
