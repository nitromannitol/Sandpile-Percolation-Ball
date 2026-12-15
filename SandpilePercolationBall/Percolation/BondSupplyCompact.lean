import SandpilePercolationBall.Percolation.BondSupplyNondegenerate

/-!
# Finitely many neighborhoods suffice

A form of Lemma 8.2. By compactness of the pairs of unit vectors, finitely many balls `U_a` around
nonzero points `ζ_a` of the support `𝔖_i` of the drops suffice for all pairs of unit vectors
`v, w`, with a common bound `B` on the length of the open path around the bond and a common
constant `c > 0` (`exists_supply_neighbourhoods`):

* the event `supplyEvent i U_a B` that `(0, i)` is open, `0 ∈ V`, its endpoints are joined by an
  open path of at most `B` bonds avoiding it, and its drop lies in `U_a`, has positive
  probability;
* for `ξ, ξ' ∈ U_a` and `n` within `c` of a unit normal `n_a` of `ζ_a` or of `-n_a`,
  `ξᵀ (I - d n nᵀ) ξ' > c`;
* for all unit `v, w` there is `a` such that `⟪v, ·⟫` and `⟪w, ·⟫` have fixed signs on `U_a` and
  absolute values at least `c`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- In dimension `d ≥ 2`, every vector has a unit normal. -/
theorem exists_norm_eq_one_inner_eq_zero (hd : 2 ≤ d) (ζ : Space d) :
    ∃ n : Space d, ‖n‖ = 1 ∧ ⟪ζ, n⟫_ℝ = 0 := by
  classical
  suffices h : ∃ u : Space d, u ≠ 0 ∧ ⟪ζ, u⟫_ℝ = 0 by
    obtain ⟨u, hu, hζu⟩ := h
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne'], ?_⟩
    rw [inner_smul_right, hζu, mul_zero]
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases h₀ : ζ i₀ = 0
  · refine ⟨EuclideanSpace.single i₀ 1, fun h => ?_, ?_⟩
    · have := congrArg (fun X : Space d => X i₀) h
      simp at this
    · simp [EuclideanSpace.inner_single_right, h₀]
  · refine ⟨ζ i₁ • EuclideanSpace.single i₀ 1 - ζ i₀ • EuclideanSpace.single i₁ 1,
      fun h => h₀ ?_, ?_⟩
    · have := congrArg (fun X : Space d => X i₁) h
      simpa [hi] using this
    · simp only [inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [one_mul, conj_trivial]
      ring

/-- A pairing `⟪v, ·⟫` with fixed sign and absolute value at least `c` on `U`. -/
private def FixedSign (U : Set (Space d)) (c : ℝ) (v : Space d) : Prop :=
  (∀ ξ ∈ U, c ≤ ⟪v, ξ⟫_ℝ) ∨ (∀ ξ ∈ U, ⟪v, ξ⟫_ℝ ≤ -c)

private theorem FixedSign.mono {U : Set (Space d)} {c c' : ℝ} {v : Space d}
    (h : FixedSign U c v) (hc : c' ≤ c) : FixedSign U c' v := by
  rcases h with h | h
  · exact Or.inl fun ξ hξ => hc.trans (h ξ hξ)
  · exact Or.inr fun ξ hξ => (h ξ hξ).trans (by linarith)

private theorem fixedSign_of_near {U : Set (Space d)} {s c : ℝ} (hs : s ≠ 0) (hc : c ≤ |s| / 2)
    {v : Space d} (h : ∀ ξ ∈ U, |⟪v, ξ⟫_ℝ - s| < |s| / 2) : FixedSign U c v := by
  rcases lt_or_gt_of_ne hs with hs | hs
  · refine Or.inr fun ξ hξ => ?_
    have := (abs_lt.1 (h ξ hξ)).2
    rw [abs_of_neg hs] at this hc
    linarith
  · refine Or.inl fun ξ hξ => ?_
    have := (abs_lt.1 (h ξ hξ)).1
    rw [abs_of_pos hs] at this hc
    linarith

/-- The form `ξᵀ (I - d n nᵀ) ξ'` exceeds `c` on `U` for `n` within `c` of `±n₀`. -/
private def PairFormBound (U : Set (Space d)) (n₀ : Space d) (c : ℝ) : Prop :=
  ∀ ξ ∈ U, ∀ ξ' ∈ U, ∀ n : Space d, (dist n n₀ < c ∨ dist n (-n₀) < c) → c < pairForm ξ ξ' n

private theorem PairFormBound.mono {U : Set (Space d)} {n₀ : Space d} {c c' : ℝ}
    (h : PairFormBound U n₀ c) (hc : c' ≤ c) : PairFormBound U n₀ c' :=
  fun ξ hξ ξ' hξ' n hn =>
    hc.trans_lt (h ξ hξ ξ' hξ' n (hn.imp (fun h => h.trans_le hc) fun h => h.trans_le hc))

/-- The data near a pair of unit vectors. -/
private theorem exists_local_datum (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) (i : Fin d)
    {v w : Space d} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ (ζ n₀ : Space d) (r c η : ℝ) (B : ℕ), 0 < r ∧ 0 < c ∧ 0 < η ∧ ζ ∈ dropSupport p i ∧
      ζ ≠ 0 ∧ ‖n₀‖ = 1 ∧ ⟪ζ, n₀⟫_ℝ = 0 ∧
      0 < percolation d p (supplyEvent i (ball ζ r) B) ∧ PairFormBound (ball ζ r) n₀ c ∧
      ∀ v' w' : Space d, dist v' v < η → dist w' w < η →
        FixedSign (ball ζ r) c v' ∧ FixedSign (ball ζ r) c w' := by
  obtain ⟨ζ, hζ, hvζ, hwζ⟩ :=
    exists_mem_dropSupport_inner_ne_zero_and hd hp₁ hκ hgood hdens hgreen i hv hw
  have hζ0 : ζ ≠ 0 := fun h => hvζ (by rw [h, inner_zero_right])
  obtain ⟨n₀, hn₀, hζn₀⟩ := exists_norm_eq_one_inner_eq_zero hd ζ
  have hcont : Continuous fun q : Space d × Space d => ⟪q.1, q.2⟫_ℝ := by fun_prop
  obtain ⟨ηv, hηv, hηv'⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := (v, ζ)))
    (|⟪v, ζ⟫_ℝ| / 2) (half_pos (abs_pos.2 hvζ))
  obtain ⟨ηw, hηw, hηw'⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := (w, ζ)))
    (|⟪w, ζ⟫_ℝ| / 2) (half_pos (abs_pos.2 hwζ))
  have hq : pairForm ζ ζ n₀ = ‖ζ‖ ^ 2 := by
    rw [pairForm, hζn₀, real_inner_self_eq_norm_sq]
    ring
  have hq0 : 0 < ‖ζ‖ ^ 2 := by have := norm_pos_iff.2 hζ0; positivity
  obtain ⟨ηn, hηn, hηn'⟩ := Metric.continuousAt_iff.1
    ((continuous_pairForm (d := d)).continuousAt (x := (ζ, ζ, n₀))) (‖ζ‖ ^ 2 / 2) (half_pos hq0)
  set r := min (min ηv ηw) (min ηn ‖ζ‖)
  set c := min (min (|⟪v, ζ⟫_ℝ| / 2) (|⟪w, ζ⟫_ℝ| / 2)) (min (‖ζ‖ ^ 2 / 2) ηn)
  have hr : 0 < r := lt_min (lt_min hηv hηw) (lt_min hηn (norm_pos_iff.2 hζ0))
  obtain ⟨B, hB⟩ := exists_measure_supplyEvent_pos hd hp₁ hκ hgood hdens hgreen hζ hr
    ((min_le_right _ _).trans (min_le_right _ _))
  have hc : 0 < c := by
    have := abs_pos.2 hvζ
    have := abs_pos.2 hwζ
    positivity
  refine ⟨ζ, n₀, r, c, min ηv ηw, B, hr, hc, lt_min hηv hηw, hζ, hζ0, hn₀, hζn₀, hB, ?_, ?_⟩
  · -- the form near `(ζ, ζ, ±n₀)`
    have key : ∀ ξ ∈ ball ζ r, ∀ ξ' ∈ ball ζ r, ∀ n : Space d, dist n n₀ < c →
        c < pairForm ξ ξ' n := by
      intro ξ hξ ξ' hξ' n hn
      have hrn : r ≤ ηn := (min_le_right _ _).trans (min_le_left _ _)
      have h := hηn' (x := (ξ, ξ', n)) (by
        simp only [Prod.dist_eq]
        exact max_lt ((mem_ball.1 hξ).trans_le hrn)
          (max_lt ((mem_ball.1 hξ').trans_le hrn) (hn.trans_le
            ((min_le_right _ _).trans (min_le_right _ _)))))
      rw [hq, Real.dist_eq] at h
      have hc' : c ≤ ‖ζ‖ ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [(abs_lt.1 h).1]
    intro ξ hξ ξ' hξ' n hn
    rcases hn with hn | hn
    · exact key ξ hξ ξ' hξ' n hn
    · rw [← pairForm_neg_right]
      refine key ξ hξ ξ' hξ' (-n) ?_
      calc dist (-n) n₀ = dist (-n) (-(-n₀)) := by rw [neg_neg]
        _ = dist n (-n₀) := dist_neg_neg n (-n₀)
        _ < c := hn
  · -- fixed signs near `(v, w)`
    intro v' w' hv' hw'
    have hrv : r ≤ ηv := (min_le_left _ _).trans (min_le_left _ _)
    have hrw : r ≤ ηw := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨fixedSign_of_near hvζ ((min_le_left _ _).trans (min_le_left _ _)) fun ξ hξ => ?_,
      fixedSign_of_near hwζ ((min_le_left _ _).trans (min_le_right _ _)) fun ξ hξ => ?_⟩
    · have h := hηv' (x := (v', ξ)) (by
        simp only [Prod.dist_eq]
        exact max_lt (hv'.trans_le (min_le_left _ _)) ((mem_ball.1 hξ).trans_le hrv))
      rwa [Real.dist_eq] at h
    · have h := hηw' (x := (w', ξ)) (by
        simp only [Prod.dist_eq]
        exact max_lt (hw'.trans_le (min_le_right _ _)) ((mem_ball.1 hξ).trans_le hrw))
      rwa [Real.dist_eq] at h

/-- **A form of Lemma 8.2.** There are finitely many balls `U_a = B(ζ_a, r_a)` around nonzero
points of the support `𝔖_i`, unit normals `n_a ⊥ ζ_a`, a bound `B` and a constant `c > 0` such
that: `supplyEvent i U_a B` has positive probability; `ξᵀ (I - d n nᵀ) ξ' > c` for
`ξ, ξ' ∈ U_a` and `n` within `c` of `n_a` or `-n_a`; and for all unit vectors `v, w` there is
`a` such that `⟪v, ·⟫` and `⟪w, ·⟫` have fixed signs on `U_a` and absolute values at least `c`
there. -/
theorem exists_supply_neighbourhoods (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) (i : Fin d) :
    ∃ (N : ℕ) (ζ n₀ : Fin N → Space d) (r : Fin N → ℝ) (B : ℕ) (c : ℝ), 0 < c ∧
      (∀ a, ζ a ∈ dropSupport p i ∧ ζ a ≠ 0 ∧ 0 < r a ∧ ‖n₀ a‖ = 1 ∧ ⟪ζ a, n₀ a⟫_ℝ = 0 ∧
        0 < percolation d p (supplyEvent i (ball (ζ a) (r a)) B)) ∧
      (∀ a, ∀ ξ ∈ ball (ζ a) (r a), ∀ ξ' ∈ ball (ζ a) (r a), ∀ n : Space d,
        (dist n (n₀ a) < c ∨ dist n (-n₀ a) < c) → c < pairForm ξ ξ' n) ∧
      ∀ v w : Space d, ‖v‖ = 1 → ‖w‖ = 1 → ∃ a,
        ((∀ ξ ∈ ball (ζ a) (r a), c ≤ ⟪v, ξ⟫_ℝ) ∨ (∀ ξ ∈ ball (ζ a) (r a), ⟪v, ξ⟫_ℝ ≤ -c)) ∧
        ((∀ ξ ∈ ball (ζ a) (r a), c ≤ ⟪w, ξ⟫_ℝ) ∨ (∀ ξ ∈ ball (ζ a) (r a), ⟪w, ξ⟫_ℝ ≤ -c)) := by
  classical
  set K := sphere (0 : Space d) 1 ×ˢ sphere (0 : Space d) 1
  have hloc : ∀ x ∈ K, ∃ (ζ n₀ : Space d) (r c η : ℝ) (B : ℕ), 0 < r ∧ 0 < c ∧ 0 < η ∧
      ζ ∈ dropSupport p i ∧ ζ ≠ 0 ∧ ‖n₀‖ = 1 ∧ ⟪ζ, n₀⟫_ℝ = 0 ∧
      0 < percolation d p (supplyEvent i (ball ζ r) B) ∧ PairFormBound (ball ζ r) n₀ c ∧
      ∀ v' w' : Space d, dist v' x.1 < η → dist w' x.2 < η →
        FixedSign (ball ζ r) c v' ∧ FixedSign (ball ζ r) c w' := fun x hx => by
    have h₁ : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 hx.1
    have h₂ : ‖x.2‖ = 1 := mem_sphere_zero_iff_norm.1 hx.2
    exact exists_local_datum hd hp₁ hκ hgood hdens hgreen i (norm_ne_zero_iff.1 (by rw [h₁]; simp))
      (norm_ne_zero_iff.1 (by rw [h₂]; simp))
  choose ζ n₀ r c η B hr hc hη hζ hζ0 hn₀ hζn₀ hμ hpf hsign using hloc
  obtain ⟨t, ht⟩ := ((isCompact_sphere (0 : Space d) 1).prod
    (isCompact_sphere 0 1)).elim_nhds_subcover' (fun x hx => ball x (η x hx))
    (fun x hx => ball_mem_nhds x (hη x hx))
  -- a pair of unit vectors, so that the cover is nonempty
  set i₀ : Fin d := ⟨0, by omega⟩
  have hu : EuclideanSpace.single i₀ (1 : ℝ) ∈ sphere (0 : Space d) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp
  have hK : (EuclideanSpace.single i₀ (1 : ℝ), EuclideanSpace.single i₀ (1 : ℝ)) ∈ K :=
    Set.mk_mem_prod hu hu
  have hne : t.Nonempty := by
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 (ht hK)
    exact ⟨x, hx⟩
  obtain ⟨x₀, -, hx₀⟩ := t.exists_min_image (fun x => c x.1 x.2) hne
  set e := t.equivFin
  set f : Fin t.card → K := fun a => (e.symm a).1
  refine ⟨t.card, fun a => ζ (f a).1 (f a).2, fun a => n₀ (f a).1 (f a).2,
    fun a => r (f a).1 (f a).2, t.sup fun x => B x.1 x.2, c x₀.1 x₀.2, hc _ _, fun a => ?_,
    fun a => ?_, fun v w hv hw => ?_⟩
  · have hmem : f a ∈ t := (e.symm a).2
    refine ⟨hζ _ _, hζ0 _ _, hr _ _, hn₀ _ _, hζn₀ _ _,
      (hμ (f a).1 (f a).2).trans_le (measure_mono ?_)⟩
    exact supplyEvent_mono le_rfl (Finset.le_sup (f := fun x : K => B x.1 x.2) hmem)
  · exact (hpf _ _).mono (hx₀ _ (e.symm a).2)
  · have hvw : (v, w) ∈ K := ⟨mem_sphere_zero_iff_norm.2 hv, mem_sphere_zero_iff_norm.2 hw⟩
    obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.1 (ht hvw)
    rw [mem_ball, Prod.dist_eq] at hx
    obtain ⟨h₁, h₂⟩ := hsign x.1 x.2 v w ((le_max_left _ _).trans_lt hx)
      ((le_max_right _ _).trans_lt hx)
    refine ⟨e ⟨x, hxt⟩, ?_⟩
    have hf : f (e ⟨x, hxt⟩) = x := by simp only [f, Equiv.symm_apply_apply]
    have key : ∀ y : K, y = x →
        FixedSign (ball (ζ y.1 y.2) (r y.1 y.2)) (c x₀.1 x₀.2) v ∧
          FixedSign (ball (ζ y.1 y.2) (r y.1 y.2)) (c x₀.1 x₀.2) w := by
      rintro y rfl
      exact ⟨h₁.mono (hx₀ y hxt), h₂.mono (hx₀ y hxt)⟩
    exact key _ hf

end SandpileBall
