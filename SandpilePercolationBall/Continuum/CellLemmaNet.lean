import SandpilePercolationBall.Continuum.CellLemmaSingle
import SandpilePercolationBall.Continuum.CellLemmaApprox
import SandpilePercolationBall.Continuum.HessianL2Mollify
import SandpilePercolationBall.Continuum.HarmonicEstimatesTaylor

/-!
# Ingredients of the cell lemma for a family of solutions

Let `J` be compact, `R > 0` with `cthickening R J ⊆ O`, and let `(W, f)` solve `-a Δ W = f`
weakly in `O`, with `W` continuous and `|f| ≤ M`.

* `exists_netMember`: a mollification `F = W_δ` is smooth, satisfies `-a Δ F = g := f_δ` on
  `thickening (R / 2) J`, `|g| ≤ M`, and `F`, `g` are as close as needed to `W`, `f` (uniformly,
  respectively in `L¹`) on `cthickening R J`.
* `exists_smooth_approx`: if `F` is a smooth function with `-a Δ F = g`, `|g| ≤ M`, close to `W`
  and with `g` close to `f` in `L¹`, then `W - F` is uniformly approximated by smooth functions
  `v = W_δ - F` with `|a Δ v| ≤ 2M`, `v` and `∫ |a Δ v|` small.
* `exists_abs_sub_taylorPoly_le`: second order Taylor polynomials of a `C³` function are
  `o(ρ²)`-accurate on balls of radius `ρ` centred on a compact set.
* `exists_volume_le_card_div`: for a continuous `φ` and `t < s`, the measure of `{φ > s}` in the
  cube is at most `β` plus the proportion of cells whose centre satisfies `φ > t`, for `k` large.
* `volume_real_le_setIntegral_div`: Chebyshev's inequality on a set.
-/

open MeasureTheory Set Filter Topology Metric Laplacian

namespace SandpileBall

variable {d : ℕ} {a M : ℝ}

/-! ### Near-affine functions -/

/-- Perturbing a near-affine function by a small function keeps it near affine. -/
theorem IsNearAffine.of_abs_sub_le {v w : Space d → ℝ} {X : Space d} {r t t' t'' : ℝ}
    {s : Fin d → ℝ} (h : IsNearAffine v X r t s) (hwv : ∀ Y ∈ closedBall X r, |w Y - v Y| ≤ t')
    (ht : t + t' ≤ t'') : IsNearAffine w X r t'' s := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun Y hY => ?_⟩
  calc |w Y - c - ∑ l, s l * (Y l - X l)|
      = |(v Y - c - ∑ l, s l * (Y l - X l)) + (w Y - v Y)| := by ring_nf
    _ ≤ |v Y - c - ∑ l, s l * (Y l - X l)| + |w Y - v Y| := abs_add_le _ _
    _ ≤ t + t' := add_le_add (hc Y hY) (hwv Y hY)
    _ ≤ t'' := ht

/-! ### Measure theoretic preliminaries -/

/-- A closed ball of radius `δ` around a point of `thickening r J` lies in
`cthickening (δ + r) J`. -/
theorem closedBall_subset_cthickening_add {J : Set (Space d)} {r δ : ℝ} (hr : 0 ≤ r)
    (hδ : 0 ≤ δ) {X : Space d} (hX : X ∈ thickening r J) :
    closedBall X δ ⊆ cthickening (δ + r) J :=
  (closedBall_subset_cthickening (thickening_subset_cthickening r J hX) δ).trans
    (cthickening_cthickening_subset hδ hr J)

/-- A function with `|f| ≤ M` a.e. is locally integrable. -/
theorem locallyIntegrable_of_ae_abs_le {f : Space d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfM : ∀ᵐ X, |f X| ≤ M) : LocallyIntegrable f volume := fun X =>
  ⟨closedBall X 1, closedBall_mem_nhds X one_pos,
    Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne hf (M := M)
      (ae_restrict_of_ae (hfM.mono fun _ h => by rwa [Real.norm_eq_abs]))⟩

/-- A function with `|f| ≤ M` a.e. is integrable on sets of finite measure. -/
theorem integrableOn_of_ae_abs_le {f : Space d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfM : ∀ᵐ X, |f X| ≤ M) {S : Set (Space d)} (hS : volume S ≠ ⊤) : IntegrableOn f S :=
  Measure.integrableOn_of_bounded hS hf (M := M)
    (ae_restrict_of_ae (hfM.mono fun _ h => by rwa [Real.norm_eq_abs]))

/-- **Chebyshev's inequality** on a measurable set. -/
theorem volume_real_le_setIntegral_div {u : Space d → ℝ} {J : Set (Space d)}
    (hJ : MeasurableSet J) (hu : IntegrableOn u J) {c : ℝ} (hc : 0 < c) :
    volume.real {X | X ∈ J ∧ c ≤ |u X|} ≤ (∫ X in J, |u X|) / c := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict J)
    (ae_of_all _ fun X => abs_nonneg (u X)) hu.abs c
  have e : (volume.restrict J).real {X | c ≤ |u X|} = volume.real {X | X ∈ J ∧ c ≤ |u X|} := by
    rw [measureReal_def, measureReal_def, Measure.restrict_apply' hJ]
    congr 2
    ext X
    simp only [mem_inter_iff, Set.mem_ofPred_eq]
    exact and_comm
  rw [e] at h
  rw [le_div_iff₀ hc, mul_comm]
  exact h

/-! ### Net members -/

/-- **Net members.** A mollification `F = W_δ` of a weak solution of `-a Δ W = f` in `O` is
smooth, solves `-a Δ F = g` with `g = f_δ` near `J`, and approximates `(W, f)` on
`cthickening R J`. -/
theorem exists_netMember {O J : Set (Space d)} (hJ : IsCompact J) {R : ℝ}
    (hR : 0 < R) (hRO : cthickening R J ⊆ O) {W f : Space d → ℝ} (hW : Continuous W)
    (hf : AEStronglyMeasurable f volume) (hfM : ∀ᵐ X, |f X| ≤ M)
    (heq : IsWeakLaplacianEqOn a W (fun X => -f X) O) {η : ℝ} (hη : 0 < η) :
    ∃ F g : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ Continuous g ∧
      (∀ X, |g X| ≤ M) ∧ (∀ X ∈ thickening (R / 2) J, a * Δ F X = -g X) ∧
      (∀ X ∈ cthickening R J, |W X - F X| ≤ η) ∧ ∫ X in cthickening R J, |f X - g X| ≤ η := by
  have hWl : LocallyIntegrable W volume := hW.locallyIntegrable
  have hfl : LocallyIntegrable f volume := locallyIntegrable_of_ae_abs_le hf hfM
  have hK : IsCompact (cthickening R J) := hJ.cthickening
  have h1 := eventually_abs_mollify_sub_le hK isOpen_univ (subset_univ _) hW.continuousOn hWl hη
  have h2 := (tendsto_setIntegral_abs_mollify_sub hf hfM hK).eventually (ge_mem_nhds hη)
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (R / 2) := Ioc_mem_nhdsGT (by positivity)
  obtain ⟨δ, ⟨hδ, hδR⟩, hWδ, hfδ⟩ := (h3.and (h1.and h2)).exists
  refine ⟨mollify volume δ W, mollify volume δ f, contDiff_mollify hδ hWl,
    (contDiff_mollify (n := 0) hδ hfl).continuous,
    fun X => abs_mollify_le_of_ae_abs_le' hδ hfM X, fun X hX => ?_, fun X hX => ?_, ?_⟩
  · refine heq.laplacian_mollify_eq hWl hδ ((closedBall_subset_cthickening_add
      (by positivity) hδ.le hX).trans ((cthickening_mono ?_ J).trans hRO))
    linarith
  · rw [abs_sub_comm]
    exact hWδ X hX
  · simp_rw [abs_sub_comm (f _)]
    exact hfδ

/-- **Smooth approximation of `W - F`.** Let `-a Δ W = f` weakly in `O` and let `F` be a `C³`
function with `-a Δ F = g` on `thickening (R / 2) J`, `|g| ≤ M`, `|W - F| ≤ η` there and
`∫ |f - g| ≤ η` there. Then for every `t > 0` there is a `C³` function `v` with
`|a Δ v| ≤ 2M`, `|v| ≤ 2η` and `∫ |a Δ v| ≤ 2η` on `thickening (R / 2) J`, and
`|W - F - v| ≤ t` on `cthickening R J`. -/
theorem exists_smooth_approx {O J : Set (Space d)} (hJ : IsCompact J) {R : ℝ}
    (hR : 0 < R) (hRO : cthickening R J ⊆ O) {W f F g : Space d → ℝ} (hW : Continuous W)
    (hf : AEStronglyMeasurable f volume) (hfM : ∀ᵐ X, |f X| ≤ M)
    (heq : IsWeakLaplacianEqOn a W (fun X => -f X) O) (hF : ContDiff ℝ 3 F) (hg : Continuous g)
    (hgM : ∀ X, |g X| ≤ M) (hFg : ∀ X ∈ thickening (R / 2) J, a * Δ F X = -g X) {η : ℝ}
    (hη : 0 < η) (hWF : ∀ X ∈ thickening (R / 2) J, |W X - F X| ≤ η)
    (hfg : ∫ X in thickening (R / 2) J, |f X - g X| ≤ η) {t : ℝ} (ht : 0 < t) :
    ∃ v : Space d → ℝ, ContDiff ℝ 3 v ∧
      (∀ X ∈ thickening (R / 2) J, |a * Δ v X| ≤ 2 * M) ∧
      (∫ X in thickening (R / 2) J, |a * Δ v X| ≤ 2 * η) ∧
      (∀ X ∈ thickening (R / 2) J, |v X| ≤ 2 * η) ∧
      ∀ X ∈ cthickening R J, |W X - F X - v X| ≤ t := by
  set T := thickening (R / 2) J
  have hWl : LocallyIntegrable W volume := hW.locallyIntegrable
  have hfl : LocallyIntegrable f volume := locallyIntegrable_of_ae_abs_le hf hfM
  have hK : IsCompact (cthickening R J) := hJ.cthickening
  have hTK : T ⊆ cthickening R J := (thickening_subset_cthickening _ _).trans
    (cthickening_mono (by linarith) J)
  have hTfin : volume T ≠ ⊤ :=
    ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hTK)
  have h1 := eventually_abs_mollify_sub_le hK isOpen_univ (subset_univ _) hW.continuousOn hWl
    (lt_min hη ht)
  have h2 := (tendsto_setIntegral_abs_mollify_sub hf hfM hK).eventually (ge_mem_nhds hη)
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (R / 2) := Ioc_mem_nhdsGT (by positivity)
  obtain ⟨δ, ⟨hδ, hδR⟩, hWδ, hfδ⟩ := (h3.and (h1.and h2)).exists
  set Wδ := mollify volume δ W
  set fδ := mollify volume δ f
  have hWδs : ContDiff ℝ 3 Wδ := contDiff_mollify hδ hWl
  have hfδc : Continuous fδ := (contDiff_mollify (n := 0) hδ hfl).continuous
  have hfδM : ∀ X, |fδ X| ≤ M := fun X => abs_mollify_le_of_ae_abs_le' hδ hfM X
  refine ⟨fun X => Wδ X - F X, hWδs.sub hF, ?_⟩
  have hΔv : ∀ X ∈ T, a * Δ (fun X => Wδ X - F X) X = g X - fδ X := fun X hX => by
    have hsub : Δ (fun X => Wδ X - F X) X = Δ Wδ X - Δ F X :=
      (hWδs.of_le (by norm_num)).contDiffAt.laplacian_sub (hF.of_le (by norm_num)).contDiffAt
    have hball : closedBall X δ ⊆ O := (closedBall_subset_cthickening_add (by positivity)
      hδ.le hX).trans ((cthickening_mono (by linarith) J).trans hRO)
    rw [hsub, mul_sub, heq.laplacian_mollify_eq hWl hδ hball, hFg X hX]
    ring
  refine ⟨fun X hX => ?_, ?_, fun X hX => ?_, fun X hX => ?_⟩
  · rw [hΔv X hX]
    calc |g X - fδ X| ≤ |g X| + |fδ X| := abs_sub _ _
      _ ≤ M + M := add_le_add (hgM X) (hfδM X)
      _ = 2 * M := by ring
  · have hi1 : IntegrableOn (fun X => |f X - g X|) T :=
      (integrableOn_of_ae_abs_le (M := M + M) (hf.sub hg.aestronglyMeasurable)
        (hfM.mono fun X hX => (abs_sub _ _).trans (add_le_add hX (hgM X))) hTfin).abs
    have hi2 : IntegrableOn (fun X => |fδ X - f X|) (cthickening R J) :=
      (integrableOn_of_ae_abs_le (M := M + M) (hfδc.aestronglyMeasurable.sub hf)
        (hfM.mono fun X hX => (abs_sub _ _).trans (add_le_add (hfδM X) hX))
        hK.measure_lt_top.ne).abs
    have hi3 : IntegrableOn (fun X => |a * Δ (fun X => Wδ X - F X) X|) T :=
      ((continuous_const.mul (continuous_laplacian ((hWδs.sub hF).of_le
        (by norm_num)))).abs.continuousOn.integrableOn_compact hK).mono_set hTK
    calc ∫ X in T, |a * Δ (fun X => Wδ X - F X) X|
        ≤ ∫ X in T, (|f X - g X| + |fδ X - f X|) := by
          refine setIntegral_mono_on hi3 (hi1.add (hi2.mono_set hTK))
            isOpen_thickening.measurableSet fun X hX => ?_
          rw [hΔv X hX]
          calc |g X - fδ X| = |(g X - f X) + (f X - fδ X)| := by ring_nf
            _ ≤ |g X - f X| + |f X - fδ X| := abs_add_le _ _
            _ = |f X - g X| + |fδ X - f X| := by
              rw [abs_sub_comm (g X) (f X), abs_sub_comm (f X) (fδ X)]
      _ = (∫ X in T, |f X - g X|) + ∫ X in T, |fδ X - f X| := integral_add hi1 (hi2.mono_set hTK)
      _ ≤ η + η := by
          refine add_le_add hfg ((setIntegral_mono_set hi2
            (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hTK)).trans hfδ)
      _ = 2 * η := by ring
  · calc |Wδ X - F X| = |(Wδ X - W X) + (W X - F X)| := by ring_nf
      _ ≤ |Wδ X - W X| + |W X - F X| := abs_add_le _ _
      _ ≤ η + η := add_le_add ((hWδ X (hTK hX)).trans (min_le_left _ _)) (hWF X hX)
      _ = 2 * η := by ring
  · calc |W X - F X - (Wδ X - F X)| = |Wδ X - W X| := by rw [abs_sub_comm]; ring_nf
      _ ≤ t := (hWδ X hX).trans (min_le_right _ _)

/-! ### Taylor polynomials of a fixed smooth function -/

/-- On balls of radius `ρ ≤ ρ₀` centred on a compact set, a `C³` function is within `ε ρ²` of its
second order Taylor polynomial at the centre. -/
theorem exists_abs_sub_taylorPoly_le {F : Space d → ℝ} (hF : ContDiff ℝ 3 F)
    {J : Set (Space d)} (hJ : IsCompact J) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ : ℝ, ρ ≤ ρ₀ → ∀ X₀ ∈ J, ∀ Y ∈ closedBall X₀ ρ,
      |F Y - taylorPoly F X₀ 2 Y| ≤ ε * ρ ^ 2 := by
  obtain ⟨C, hC⟩ := hJ.cthickening (r := 1) |>.exists_bound_of_continuousOn
    (hF.continuous_iteratedFDeriv (m := 3) le_rfl).continuousOn
  set C' := |C|
  have hC' : ∀ y ∈ cthickening 1 J, ‖iteratedFDeriv ℝ 3 F y‖ ≤ C' :=
    fun y hy => (hC y hy).trans (le_abs_self C)
  refine ⟨min 1 (2 * ε / (C' + 1)), lt_min one_pos (by positivity), fun ρ hρ X₀ hX₀ Y hY => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ.trans (min_le_left _ _)
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hY)
  have hC'0 : 0 ≤ C' := abs_nonneg C
  have hρC : C' * ρ ≤ 2 * ε := by
    have h1 : ρ ≤ 2 * ε / (C' + 1) := hρ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hseg : segment ℝ X₀ Y ⊆ cthickening 1 J :=
    ((convex_closedBall X₀ ρ).segment_subset (mem_closedBall_self hρ0) hY).trans
      ((closedBall_subset_cthickening hX₀ ρ).trans (cthickening_mono hρ1 J))
  have h := abs_sub_taylorPoly_le (j := 2) isOpen_univ hF.contDiffOn (subset_univ _)
    (C := C') fun y hy => hC' y (hseg hy)
  have hdist : ‖Y - X₀‖ ≤ ρ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hY
  have e : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [e, show (2 + 1 : ℕ) = 3 from rfl] at h
  refine h.trans ?_
  have h3 : ‖Y - X₀‖ ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hdist 3
  calc C' * ‖Y - X₀‖ ^ 3 / 2 ≤ C' * ρ ^ 3 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC'0) zero_le_two
    _ = C' * ρ * ρ ^ 2 / 2 := by ring
    _ ≤ 2 * ε * ρ ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hρC (sq_nonneg ρ)) zero_le_two
    _ = ε * ρ ^ 2 := by ring

/-! ### Designated cells -/

/-- For a continuous `φ`, `t < s` and `β > 0`, the measure of `{X ∈ cube b L : φ X > s}` is at
most `β` plus `k⁻ᵈ` times the number of cells whose centre satisfies `φ > t`, for all large
`k`. -/
theorem exists_volume_le_card_div (b : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) {φ : Space d → ℝ}
    (hφ : Continuous φ) {s t β : ℝ} (hst : t < s) (hβ : 0 < β) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → volume.real {X | X ∈ cube b L ∧ s < φ X} ≤
      β + ((Finset.univ.filter fun i : Fin d → Fin (cellCount L k) =>
        t < φ (cellCenter b k i)).card : ℝ) / k ^ d := by
  classical
  obtain ⟨δ, hδ, hφδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_cube b L).uniformContinuousOn_of_continuous hφ.continuousOn) (s - t)
    (by linarith)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1
    ((tendsto_volume_real_cube_diff_cells b hL).eventually (ge_mem_nhds hβ))
  refine ⟨max k₂ (⌈d / δ⌉₊ + 1), fun k hk => ?_⟩
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) (le_of_max_le_right hk)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hdk : (d : ℝ) / k < δ := by
    have h1 : ((⌈d / δ⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
    push_cast at h1
    have h2 := Nat.le_ceil ((d : ℝ) / δ)
    rw [div_lt_iff₀ hkR]
    rw [div_le_iff₀ hδ] at h2
    nlinarith
  set S := Finset.univ.filter fun i : Fin d → Fin (cellCount L k) => t < φ (cellCenter b k i)
  set strip := cube b L \ ⋃ i : Fin d → Fin (cellCount L k), cell b k i
  have hsub : {X | X ∈ cube b L ∧ s < φ X} ⊆ strip ∪ ⋃ i ∈ S, cell b k i := by
    rintro X ⟨hXJ, hXs⟩
    by_cases hX : X ∈ ⋃ i : Fin d → Fin (cellCount L k), cell b k i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hX
      have hc := hφδ X hXJ (cellCenter b k i) (cellCenter_mem_cube b hL hk0 i)
        ((dist_cellCenter_le b hk0 hi).trans_lt hdk)
      rw [Real.dist_eq, abs_lt] at hc
      refine Or.inr (mem_iUnion₂.2 ⟨i, ?_, hi⟩)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by linarith [hc.2]⟩
    · exact Or.inl ⟨hXJ, hX⟩
  have hfin : volume (strip ∪ ⋃ i ∈ S, cell b k i) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (isCompact_cube b L).measure_lt_top.ne (measure_mono ?_)
    refine union_subset sdiff_subset (iUnion₂_subset fun i _ => cell_subset_cube b hL hk0 i)
  calc volume.real {X | X ∈ cube b L ∧ s < φ X}
      ≤ volume.real (strip ∪ ⋃ i ∈ S, cell b k i) := measureReal_mono hsub hfin
    _ ≤ volume.real strip + volume.real (⋃ i ∈ S, cell b k i) := measureReal_union_le _ _
    _ ≤ β + (S.card : ℝ) / k ^ d :=
        add_le_add (hk₂ k (le_of_max_le_left hk)) (volume_real_le_card_div b hk0 subset_rfl)

end SandpileBall
