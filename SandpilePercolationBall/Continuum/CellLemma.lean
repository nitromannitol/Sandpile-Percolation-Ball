import SandpilePercolationBall.Continuum.CellLemmaNet

/-!
# Approximation on cells

This serves the purpose of Steps 3 to 5 in the proof of Proposition 5.4, by a different route.
Let `J = cube b L` be a closed cube contained in an open set `O` of finite measure, tiled up to a
boundary strip by the `⌊L k⌋ᵈ` closed cells `C` of side `1/k` with centers `X_C`, and let
`h = 1/(K k)`, `K ≥ 1`. Let `𝒦` be a family of pairs `(W, f)` with `W` continuous, `|f| ≤ M`,
`-a Δ W = f` weakly in `O`, which is totally bounded for the uniform distance of `W` on `O` and
the `L¹(O)` distance of `f`, and such that for every member
`|{X ∈ J : σ (f(X)/(2da) - d_*) > 6ν}| ≥ α`.

`cell_lemma_of_totallyBounded`: for every `ε > 0` there are a finite set `𝒩` of smooth functions
and `k₀` such that for `k ≥ k₀`, `log |𝒩| ≤ ε k` and every `(W, f) ∈ 𝒦` has `F ∈ 𝒩` and slopes
`s_C ∈ ℝᵈ` with the following properties, collected in `IsCellApprox`.

1. on all but at most `ε kᵈ` cells, `W - F` is within `ε h²` of an affine function with slope
   `s_C` on `B̄_{2h}(X_C)`;
2. in every direction, the `ℓ¹` variations of the slopes along successive cells sum to at most
   `ε k^{d-1}`;
3. on every `B̄_{2h}(X_C)`, `F` is within `ε h²` of its second order Taylor polynomial at `X_C`;
4. at least `(α/2) kᵈ` cells satisfy `σ (-Δ F(X_C)/(2d) - d_*) > 4ν`;
5. `|s_C| ≤ ε` coordinatewise.

## Proof

Take a finite `η`-net `T ⊆ 𝒦`, and mollify each member `(W_q, f_q)` of `T` to a smooth `F_q`
with `-a Δ F_q = g_q` (`exists_netMember`); `𝒩 = {F_q}`. For `(W, f) ∈ 𝒦` and the nearest `q`,
`W - F_q` is uniformly approximated by smooth `v` with small `v`, `∫ |a Δ v|` and bounded
`a Δ v` (`exists_smooth_approx`), to which the single-function estimates
`cell_estimates_single` apply; they give (1), (2), (5). Item (3) holds for `k` large since `𝒩`
is finite (`exists_abs_sub_taylorPoly_le`). For (4), on `J` we have `-Δ F_q/(2d) = g_q/(2da)`,
and by Chebyshev's inequality `|f - g_q| < 2daν` off a set of measure `≤ α/8`. The remaining part
of the set where `σ (f/(2da) - d_*) > 6ν` is covered by the boundary strip and the cells at whose
centers `σ (-Δ F_q/(2d) - d_*) > 4ν`.
-/

open MeasureTheory Set Filter Topology Metric Laplacian

namespace SandpileBall

variable {d : ℕ} {a M : ℝ}

open Classical in
/-- The properties at scale `k` of the function `W`, the smooth function `F` and the slopes `s`,
with `h = 1/(K k)` and cell centers `X_C = cellCenter b k C`. -/
structure IsCellApprox (b : Fin d → ℝ) (L K : ℝ) (k : ℕ) (dstar ν α σ ε : ℝ)
    (W F : Space d → ℝ) (s : (Fin d → Fin (cellCount L k)) → Fin d → ℝ) : Prop where
  /-- (1) Few cells where `W - F` is not near an affine function with slope `s_C`. -/
  card_not_isNearAffine_le : ((Finset.univ.filter fun i => ¬ IsNearAffine (fun X => W X - F X)
    (cellCenter b k i) (2 / (K * k)) (ε / (K * k) ^ 2) (s i)).card : ℝ) ≤ ε * k ^ d
  /-- (2) Small total variation of the slopes along successive cells. -/
  sum_succPairs_le : ∀ j : Fin d,
    ∑ p ∈ succPairs (cellCount L k) j, ∑ l, |s p.1 l - s p.2 l| ≤ ε * k ^ (d - 1)
  /-- (3) Accuracy of the second order Taylor polynomials of `F` at the centers. -/
  abs_sub_taylorPoly_le : ∀ i : Fin d → Fin (cellCount L k),
    ∀ Y ∈ closedBall (cellCenter b k i) (2 / (K * k)),
      |F Y - taylorPoly F (cellCenter b k i) 2 Y| ≤ ε / (K * k) ^ 2
  /-- (4) Many cells on which `σ (-Δ F(X_C)/(2d) - d_*) > 4ν`. -/
  card_designated_ge : α / 2 * k ^ d ≤ ((Finset.univ.filter fun i : Fin d → Fin (cellCount L k) =>
    4 * ν < σ * (-Δ F (cellCenter b k i) / (2 * d) - dstar)).card : ℝ)
  /-- (5) Small slopes. -/
  abs_slope_le : ∀ (i : Fin d → Fin (cellCount L k)) (l : Fin d), |s i l| ≤ ε

/-! ### Scalar inequalities -/

private lemma scalar_designated {a d f g D σ ν dstar : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hσ : |σ| ≤ 1) (hD : a * D = -g) (h6 : 6 * ν < σ * (f / (2 * d * a) - dstar))
    (hfg : |f - g| < 2 * d * a * ν) : 5 * ν < σ * (-D / (2 * d) - dstar) := by
  have e1 : -D / (2 * d) = g / (2 * d * a) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * d) * hD
  have e2 : σ * (-D / (2 * d) - dstar) =
      σ * (f / (2 * d * a) - dstar) + σ * ((g - f) / (2 * d * a)) := by
    rw [e1]
    ring
  have h3 : |σ * ((g - f) / (2 * d * a))| < ν := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * d * a), abs_sub_comm]
    calc |σ| * (|f - g| / (2 * d * a)) ≤ 1 * (|f - g| / (2 * d * a)) :=
          mul_le_mul_of_nonneg_right hσ (by positivity)
      _ < ν := by
          rw [one_mul, div_lt_iff₀ (by positivity)]
          linarith
  rw [e2]
  linarith [neg_abs_le (σ * ((g - f) / (2 * d * a)))]

private lemma scalar_count {α V B c k : ℝ} (hk : 0 < k) (hS : α ≤ V + B) (hV : V ≤ α / 8 + c / k)
    (hB : B ≤ α / 8) (hα : 0 < α) : α / 2 * k ≤ c := by
  have h1 : 3 * α / 4 ≤ c / k := by linarith
  rw [le_div_iff₀ hk] at h1
  nlinarith

private lemma two_div_le_of_ceil_lt {K ρ : ℝ} {k : ℕ} (hK : 0 < K) (hρ : 0 < ρ)
    (hk : ⌈2 / (K * ρ)⌉₊ + 1 ≤ k) : 2 / (K * k) ≤ ρ := by
  have hk' : ((⌈2 / (K * ρ)⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at hk'
  have h1 := Nat.le_ceil (2 / (K * ρ))
  have hkpos : (0 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) ⌈2 / (K * ρ)⌉₊]
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  have h3 : (⌈2 / (K * ρ)⌉₊ : ℝ) * (K * ρ) ≤ k * (K * ρ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-! ### The approximation -/

/-- **Approximation on cells** for a totally bounded family of weak solutions of `-a Δ W = f`,
`|f| ≤ M`, on an open set `O ⊇ cube b L` of finite measure. -/
theorem cell_lemma_of_totallyBounded (hd : 2 ≤ d) (ha : 0 < a) (hM : 0 < M)
    {O : Set (Space d)} (hO : IsOpen O) (hOfin : volume O ≠ ⊤) (b : Fin d → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hJO : cube b L ⊆ O) {K : ℝ} (hK : 1 ≤ K) {dstar ν α σ : ℝ} (hν : 0 < ν)
    (hα : 0 < α) (hσ : |σ| ≤ 1) {𝒦 : Set ((Space d → ℝ) × (Space d → ℝ))}
    (hW : ∀ p ∈ 𝒦, Continuous p.1) (hf : ∀ p ∈ 𝒦, AEStronglyMeasurable p.2 volume)
    (hfM : ∀ p ∈ 𝒦, ∀ᵐ X, |p.2 X| ≤ M)
    (heq : ∀ p ∈ 𝒦, IsWeakLaplacianEqOn a p.1 (fun X => -p.2 X) O)
    (hdes : ∀ p ∈ 𝒦,
      α ≤ volume.real {X | X ∈ cube b L ∧ 6 * ν < σ * (p.2 X / (2 * d * a) - dstar)})
    (htb : ∀ η > 0, ∃ T : Finset ((Space d → ℝ) × (Space d → ℝ)), ↑T ⊆ 𝒦 ∧
      ∀ p ∈ 𝒦, ∃ q ∈ T, (∀ X ∈ O, |p.1 X - q.1 X| ≤ η) ∧ ∫ X in O, |p.2 X - q.2 X| ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒩 : Finset (Space d → ℝ), (∀ F ∈ 𝒩, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) ∧
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Real.log 𝒩.card ≤ ε * k ∧
        ∀ p ∈ 𝒦, ∃ F ∈ 𝒩, ∃ s : (Fin d → Fin (cellCount L k)) → Fin d → ℝ,
          IsCellApprox b L K k dstar ν α σ ε p.1 F s := by
  classical
  set J := cube b L
  have hJ : IsCompact J := isCompact_cube b L
  have hJm : MeasurableSet J := measurableSet_cube b L
  obtain ⟨R, hR, hRO⟩ := hJ.exists_cthickening_subset_open hO hJO
  have hK0 : 0 < K := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- the single-function estimates
  obtain ⟨ηs, hηs, ks, hsingle⟩ := cell_estimates_single hd ha (M := 2 * M) (by positivity) b hL
    hK (r₀ := R / 2) (by positivity) (ε := ε / 2) (by positivity)
  set ηn := min (ηs / 4) (d * a * ν * α / 8)
  have hηn : 0 < ηn := lt_min (by positivity) (by positivity)
  obtain ⟨T, hT𝒦, hTapprox⟩ := htb ηn hηn
  -- the net members
  have hnet : ∀ q ∈ 𝒦, ∃ F g : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
      Continuous g ∧ (∀ X, |g X| ≤ M) ∧ (∀ X ∈ thickening (R / 2) J, a * Δ F X = -g X) ∧
      (∀ X ∈ cthickening R J, |q.1 X - F X| ≤ ηn) ∧
      ∫ X in cthickening R J, |q.2 X - g X| ≤ ηn := fun q hq =>
    exists_netMember hJ hR hRO (hW q hq) (hf q hq) (hfM q hq) (heq q hq) hηn
  choose! F g hFs hgc hgM hFg hWF hfg using hnet
  have hF3 : ∀ q ∈ 𝒦, ContDiff ℝ 3 (F q) := fun q hq => contDiff_infty.1 (hFs q hq) 3
  -- thresholds for (3) and (4), for each net member
  have hk34 : ∀ q ∈ 𝒦, ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
      (∀ i : Fin d → Fin (cellCount L k), ∀ Y ∈ closedBall (cellCenter b k i) (2 / (K * k)),
        |F q Y - taylorPoly (F q) (cellCenter b k i) 2 Y| ≤ ε / (K * k) ^ 2) ∧
      volume.real {X | X ∈ J ∧ 5 * ν < σ * (-Δ (F q) X / (2 * d) - dstar)} ≤
        α / 8 + ((Finset.univ.filter fun i : Fin d → Fin (cellCount L k) =>
          4 * ν < σ * (-Δ (F q) (cellCenter b k i) / (2 * d) - dstar)).card : ℝ) / k ^ d := by
    intro q hq
    obtain ⟨ρ₀, hρ₀, htay⟩ := exists_abs_sub_taylorPoly_le (hF3 q hq) hJ (ε := ε / 4)
      (by positivity)
    have hφ : Continuous fun X => σ * (-Δ (F q) X / (2 * d) - dstar) :=
      continuous_const.mul (((continuous_laplacian ((hF3 q hq).of_le (by norm_num))).neg.div_const
        _).sub continuous_const)
    obtain ⟨k₂, hk₂⟩ := exists_volume_le_card_div b hL hφ (s := 5 * ν) (t := 4 * ν)
      (by linarith) (by positivity : 0 < α / 8)
    refine ⟨max k₂ (⌈2 / (K * ρ₀)⌉₊ + 1), fun k hk => ⟨fun i Y hY => ?_, hk₂ k
      (le_of_max_le_left hk)⟩⟩
    have hk0 : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) (le_of_max_le_right hk)
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    calc |F q Y - taylorPoly (F q) (cellCenter b k i) 2 Y| ≤ ε / 4 * (2 / (K * k)) ^ 2 :=
          htay _ (two_div_le_of_ceil_lt hK0 hρ₀ (le_of_max_le_right hk)) _
            (cellCenter_mem_cube b hL hk0 i) Y hY
      _ = ε / (K * k) ^ 2 := by field_simp; ring
  choose! k₁ hk₁ using hk34
  refine ⟨T.image F, ?_, max (max ks (T.sup k₁))
    (max (⌈(T.card : ℝ) / ε⌉₊) (⌈2 / (K * R)⌉₊ + 1)), fun k hk => ?_⟩
  · intro F' hF'
    obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.1 hF'
    exact hFs q (hT𝒦 hqT)
  have hks : ks ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk1 : T.sup k₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hkT : ⌈(T.card : ℝ) / ε⌉₊ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkR' : ⌈2 / (K * R)⌉₊ + 1 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) hkR'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  refine ⟨?_, fun p hp => ?_⟩
  · -- the size of the net
    calc Real.log ((T.image F).card : ℝ) ≤ (T.image F).card := Real.log_le_self (by positivity)
      _ ≤ T.card := by exact_mod_cast Finset.card_image_le
      _ ≤ ε * k := by
          have := (Nat.ceil_le).1 hkT
          rw [div_le_iff₀ hε] at this
          linarith
  -- the approximation of a member of the family
  obtain ⟨q, hqT, hpq1, hpq2⟩ := hTapprox p hp
  have hq : q ∈ 𝒦 := hT𝒦 hqT
  refine ⟨F q, Finset.mem_image_of_mem F hqT, ?_⟩
  set T₀ := thickening (R / 2) J
  have hT₀K : T₀ ⊆ cthickening R J := (thickening_subset_cthickening _ _).trans
    (cthickening_mono (by linarith) J)
  have hT₀O : T₀ ⊆ O := hT₀K.trans hRO
  have hT₀fin : volume T₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hJ.cthickening.measure_lt_top.ne (measure_mono hT₀K)
  have hWF' : ∀ X ∈ T₀, |p.1 X - F q X| ≤ 2 * ηn := fun X hX => by
    calc |p.1 X - F q X| = |(p.1 X - q.1 X) + (q.1 X - F q X)| := by ring_nf
      _ ≤ |p.1 X - q.1 X| + |q.1 X - F q X| := abs_add_le _ _
      _ ≤ ηn + ηn := add_le_add (hpq1 X (hT₀O hX)) (hWF q hq X (hT₀K hX))
      _ = 2 * ηn := by ring
  have hi1 : ∀ S : Set (Space d), volume S ≠ ⊤ → IntegrableOn (fun X => |p.2 X - q.2 X|) S :=
    fun S hS => (integrableOn_of_ae_abs_le (M := M + M) ((hf p hp).sub (hf q hq))
      (((hfM p hp).and (hfM q hq)).mono fun X hX => (abs_sub _ _).trans (add_le_add hX.1 hX.2))
      hS).abs
  have hi2 : ∀ S : Set (Space d), volume S ≠ ⊤ → IntegrableOn (fun X => |q.2 X - g q X|) S :=
    fun S hS => (integrableOn_of_ae_abs_le (M := M + M) ((hf q hq).sub
      (hgc q hq).aestronglyMeasurable)
      ((hfM q hq).mono fun X hX => (abs_sub _ _).trans (add_le_add hX (hgM q hq X))) hS).abs
  have hi3u : ∀ S : Set (Space d), volume S ≠ ⊤ → IntegrableOn (fun X => p.2 X - g q X) S :=
    fun S hS => integrableOn_of_ae_abs_le (M := M + M) ((hf p hp).sub
      (hgc q hq).aestronglyMeasurable)
      ((hfM p hp).mono fun X hX => (abs_sub _ _).trans (add_le_add hX (hgM q hq X))) hS
  have hi3 : ∀ S : Set (Space d), volume S ≠ ⊤ → IntegrableOn (fun X => |p.2 X - g q X|) S :=
    fun S hS => (hi3u S hS).abs
  have hfg' : ∫ X in T₀, |p.2 X - g q X| ≤ 2 * ηn := by
    calc ∫ X in T₀, |p.2 X - g q X|
        ≤ ∫ X in T₀, (|p.2 X - q.2 X| + |q.2 X - g q X|) := by
          refine setIntegral_mono_on (hi3 T₀ hT₀fin) ((hi1 T₀ hT₀fin).add (hi2 T₀ hT₀fin))
            isOpen_thickening.measurableSet fun X _ => ?_
          calc |p.2 X - g q X| = |(p.2 X - q.2 X) + (q.2 X - g q X)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
      _ = (∫ X in T₀, |p.2 X - q.2 X|) + ∫ X in T₀, |q.2 X - g q X| :=
          integral_add (hi1 T₀ hT₀fin) (hi2 T₀ hT₀fin)
      _ ≤ ηn + ηn := by
          refine add_le_add ((setIntegral_mono_set (hi1 O hOfin)
            (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hT₀O)).trans hpq2)
            ((setIntegral_mono_set (hi2 _ hJ.cthickening.measure_lt_top.ne)
            (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hT₀K)).trans
            (hfg q hq))
      _ = 2 * ηn := by ring
  -- the smooth approximation and the single-function estimates
  obtain ⟨v, hv, hvΔ, hvI, hvη, hvW⟩ := exists_smooth_approx hJ hR hRO (hW p hp) (hf p hp)
    (hfM p hp) (heq p hp) (hF3 q hq) (hgc q hq) (hgM q hq) (hFg q hq) (by positivity) hWF' hfg'
    (t := ε / 2 / (K * k) ^ 2) (by positivity)
  have hηs' : 2 * (2 * ηn) ≤ ηs := by
    have : ηn ≤ ηs / 4 := min_le_left _ _
    linarith
  obtain ⟨h1, h2, h5⟩ := hsingle v hv hvΔ (hvI.trans (by linarith))
    (fun X hX => (hvη X hX).trans (by linarith)) k hks
  have hball : ∀ i : Fin d → Fin (cellCount L k),
      closedBall (cellCenter b k i) (2 / (K * k)) ⊆ cthickening R J := fun i =>
    (closedBall_subset_cthickening (cellCenter_mem_cube b hL hk0 i) _).trans
      (cthickening_mono (two_div_le_of_ceil_lt hK0 hR hkR') J)
  obtain ⟨h3, h4⟩ := hk₁ q hq k ((Finset.le_sup hqT).trans hk1)
  refine ⟨cellSlope v b K k, ⟨?_, fun j => (h2 j).trans ?_, h3, ?_, fun i l =>
    (h5 i l).trans (by linarith)⟩⟩
  · -- (1)
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hnear
    exact hi (hnear.of_abs_sub_le (fun Y hY => hvW Y (hball i hY)) (le_of_eq (by ring)))
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · -- (4)
    set Bset := {X | X ∈ J ∧ 2 * d * a * ν ≤ |p.2 X - g q X|}
    have hB : volume.real Bset ≤ α / 8 := by
      refine (volume_real_le_setIntegral_div hJm (hi3u J hJ.measure_lt_top.ne)
        (by positivity)).trans ?_
      have hJT : ∫ X in J, |p.2 X - g q X| ≤ 2 * ηn :=
        (setIntegral_mono_set (hi3 T₀ hT₀fin) (ae_of_all _ fun _ => abs_nonneg _)
          (Eventually.of_forall (self_subset_thickening (by positivity) J))).trans hfg'
      have hη2 : ηn ≤ d * a * ν * α / 8 := min_le_right _ _
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hsub : {X | X ∈ J ∧ 6 * ν < σ * (p.2 X / (2 * d * a) - dstar)} ⊆
        {X | X ∈ J ∧ 5 * ν < σ * (-Δ (F q) X / (2 * d) - dstar)} ∪ Bset := by
      rintro X ⟨hXJ, hX6⟩
      by_cases hXB : X ∈ Bset
      · exact Or.inr hXB
      · refine Or.inl ⟨hXJ, scalar_designated ha hdR hσ
          (hFg q hq X (self_subset_thickening (by positivity) J hXJ)) hX6 ?_⟩
        by_contra hc
        exact hXB ⟨hXJ, not_lt.1 hc⟩
    have hfin : volume ({X | X ∈ J ∧ 5 * ν < σ * (-Δ (F q) X / (2 * d) - dstar)} ∪ Bset) ≠ ⊤ :=
      ne_top_of_le_ne_top hJ.measure_lt_top.ne (measure_mono (union_subset
        (fun X hX => hX.1) fun X hX => hX.1))
    have hS := (hdes p hp).trans ((measureReal_mono hsub hfin).trans (measureReal_union_le _ _))
    exact scalar_count (pow_pos hkR d) hS h4 hB hα

end SandpileBall
