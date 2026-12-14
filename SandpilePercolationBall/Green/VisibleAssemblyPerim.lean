import SandpilePercolationBall.Green.VisibleAssemblyPerimSetup

/-!
# Visibility of one and two letters in a switching setup

The hypotheses (a) of the counting lemma used by the perimeter bound, `VisibleSingle` and
`VisiblePair` with `ε₀ = perimEps d` and `a₀ = 2d + 3/2`, for a switching setup compatible with
the observations of Section 4.3 (`PerimSetup.VisibleSetup`), with tile side `l` large and
spacing `K` large.

* One letter (`PerimSetup.exists_visibleSingle`): the observed potential of a good letter is
  at least `c₁ l^{2-d} |ξ| / l > 0` at its own position
  (`exists_rpow_mul_testNorm_le_obsNorm_single`), and decays at the other positions
  (`VisibleSetup.obsNorm_le_perimEps`).
* Two letters (`PerimSetup.exists_visiblePair`): for letters `b₁ ≠ b₂` of one class at the
  position `o`, at separation `s ≥ l^α / 2` (`LettersSeparated`), the observed potential of
  `α b₁ + β b₂` in `ω₁` is at least `c₁ l^{2-d} N(α, β)` at `o`
  (`exists_rpow_mul_testNorm_le_obsNorm_pair`), which vanishes only for `α = β = 0`; this gives
  the independence, and the decay follows as for one letter. The letter `b₂` is good for `ω₂` but
  closed in `ω₁`; that its endpoints lie in the infinite cluster of `ω₁` and that its drop for the
  coordinate lifts of `ω₁` is at least `l^{-α/4}` is the hypothesis `ClosedLetterInCluster`.
-/

namespace SandpileBall

variable {d : ℕ}

namespace PerimSetup

/-- Distinct letters of one class at a position have base points at distance at least
`l^α / 2`. -/
def LettersSeparated (S : PerimSetup d) (α : ℝ) : Prop :=
  ∀ o κ k k', k ≠ k' → (S.l : ℝ) ^ α ≤
    2 * dist (toEuclidean (S.letter o κ k).1) (toEuclidean (S.letter o κ k').1)

/-- In the setting of `VisiblePair`, the letter `b₂`, good for `ω₂` and closed in `ω₁`, has both
endpoints in the infinite cluster of `ω₁`, and drop at least `l^{-α/4}` for every coordinate lift
of `ω₁`. -/
def ClosedLetterInCluster (S : PerimSetup d) (α : ℝ) : Prop :=
  ∀ (ω₁ ω₂ : Config d) (P : Finset (Site d × Fin S.L)) (u₂ : Site d → ℝ)
    (π : Site d × Fin S.L) (k₁ k₂ : Fin S.q), ω₁ ∈ S.greenSet → ω₂ ∈ S.greenSet →
    (∀ π ∈ P, ∀ π' ∈ P, π ≠ π' → SupSeparated S.K₀ π.1 π'.1) →
    (∀ π ∈ P, S.reg π.1 ω₁) → (∀ π ∈ P, S.reg π.1 ω₂) → π ∈ P → k₁ ≠ k₂ →
    (∀ c, (∀ π' ∈ P, ∀ k, c ≠ S.letter π'.1 π'.2 k) → ω₁ c = ω₂ c) →
    S.IsGoodLetter ω₂ u₂ π.1 (S.letter π.1 π.2 k₂) → ω₁ (S.letter π.1 π.2 k₂) = false →
    (S.letter π.1 π.2 k₂).1 ∈ infiniteCluster ω₁ ∧
      (S.letter π.1 π.2 k₂).1 + unitVec (S.letter π.1 π.2 k₂).2 ∈ infiniteCluster ω₁ ∧
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω₁ z Φ →
        (S.l : ℝ) ^ (-(α / 4)) ≤ ‖liftDiff Φ (S.letter π.1 π.2 k₂)‖

/-- `x = 0` if `c x ≤ 0` with `c > 0` and `x ≥ 0`. -/
private lemma eq_zero_of_mul_le_zero {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (h : c * x ≤ 0) :
    x = 0 :=
  le_antisymm (le_of_not_gt fun hx' => absurd h (not_le.2 (mul_pos hc hx'))) hx

/-- `T₀ ≤ l / 10` when `T₀² ≤ κ₁ l` and `l ≥ 100 κ₁ + 10`. -/
private lemma le_div_ten_of_sq_le {T₀ κ₁ l : ℝ} (hl : 100 * κ₁ + 10 ≤ l) (hl0 : 0 < l)
    (hT : T₀ ^ 2 ≤ κ₁ * l) : T₀ ≤ l / 10 := by
  by_contra h
  push Not at h
  have h₁ : l / 10 * (l / 10) < T₀ * T₀ := mul_lt_mul'' h h (by positivity) (by positivity)
  have h₂ : (100 * κ₁ + 10) * l ≤ l * l := mul_le_mul_of_nonneg_right hl hl0.le
  have h₃ : T₀ * T₀ ≤ κ₁ * l := by rw [← sq]; exact hT
  linarith

/-- **(a) of the counting lemma for one letter.** Let `d ≥ 2`, `a, θ > 0`, `C₀`, `Cg` and `R` be
given. There are `T₁` and `K₀` such that for all `κ₁ > 0`, `K₁`, `μ` and `α ≥ 0` with
`μ + α/4 < 1/32` there is `l₀` with the following property: every switching setup with
normalization `a`, compatible with the observations of Section 4.3 with initial scale
`T₀ ≥ T₁`, spacing `K ≥ K₀` and tile side `l ≥ l₀`, satisfies `VisibleSingle` with
`ε₀ = perimEps d` and `a₀ = 2d + 3/2`. -/
theorem exists_visibleSingle {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg R : ℝ) :
    ∃ T₁ K₀ : ℝ, ∀ κ₁ K₁ μ α : ℝ, 0 < κ₁ → 0 ≤ α → μ + α / 4 < 1 / 32 → ∃ l₀ : ℝ,
      ∀ (S : PerimSetup d) (V : S.VisibleSetup θ C₀ Cg R κ₁ K₁ μ α), S.a = a → T₁ ≤ V.T₀ →
        K₀ ≤ V.K → l₀ ≤ S.l → S.VisibleSingle (perimEps d) (2 * d + 3 / 2) := by
  obtain ⟨CL, TL, -, -, hLift⟩ := exists_isLift hd ha hθ C₀ Cg (d + 3)
  obtain ⟨c₁, T₂, hc₁, hSingle⟩ := exists_rpow_mul_testNorm_le_obsNorm_single hd ha hθ C₀ Cg R
  refine ⟨max 1 (max TL T₂), max (2 * decaySpacing d a Cg CL c₁ (perimEps d)) (9 * R + 4),
    fun κ₁ K₁ μ α hκ₁ hα hexp => ?_⟩
  obtain ⟨l₁, hl₁⟩ := hSingle κ₁ K₁ μ α hκ₁ hα hexp
  refine ⟨max l₁ (100 * κ₁ + 10), fun S V hSa hT₁ hK hl => ?_⟩
  subst hSa
  intro ω P u π k hω hsep hreg hπ hgood
  set l : ℝ := (S.l : ℝ) with hldef
  set b := S.letter π.1 π.2 k with hbdef
  set g := S.green ω with hgdef
  have hl₁' : l₁ ≤ l := (le_max_left _ _).trans hl
  have hlκ : 100 * κ₁ + 10 ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := by linarith
  have hl10 : 10 ≤ l := by linarith
  have hT₀1 : 1 ≤ V.T₀ := (le_max_left _ _).trans hT₁
  have hTL : TL ≤ V.T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₁
  have hT₂ : T₂ ≤ V.T₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT₁
  have hT₀ : 0 < V.T₀ := by linarith
  have hT₀l : V.T₀ ≤ l / 10 := le_div_ten_of_sq_le hlκ hl0 V.sq_le
  obtain ⟨hopen, -, hxV, -, -⟩ := id hgood
  have hadj : (openGraph ω).Adj b.1 (b.1 + unitVec b.2) := openAdj_add_unitVec hopen
  have hyV : b.1 + unitVec b.2 ∈ infiniteCluster ω :=
    mem_infiniteCluster_of_reachable hadj.reachable.symm hxV
  obtain ⟨hd₁, hd₂⟩ := V.letter_dist π.1 π.2 k
  have hR : 0 ≤ R := by
    have h₁ : (1 / 10 + κ₁ / 2) * l ≤ R * l := hd₁.trans hd₂
    have h₂ := le_of_mul_le_mul_right h₁ hl0
    linarith
  obtain ⟨T, hG, hgT⟩ := V.reg_good ω hω π.1 (hreg π hπ)
  have hgo : ∀ s ≥ V.T₀, IsGoodScale ω θ C₀ T (V.ctr π.1) s :=
    hgT _ (by rw [dist_self]; positivity)
  obtain ⟨L, hL⟩ := hLift ω g T (S.isGreen ω hω) hG (V.ctr π.1) V.T₀ hTL hgo
  have hΦ := hL.isCoordinateLift_one (by omega) hT₀
  have hξ := V.drop ω hω u π.1 b hgood (V.ctr π.1) _ hΦ
  have hvis := hl₁ ω g T (S.isGreen ω hω) hG (V.green_symm ω hω) ![b] ![1] V.T₀ (V.ctr π.1)
    hT₂ (hgT b.1 hd₂) hgo hxV hyV (V.ctr π.1) _ hΦ l hl₁' V.sq_le V.le_rpow hξ hd₁ hd₂
  set Sf : Finset (Site d) := {b.1, b.1 + unitVec b.2} with hSf
  have hxS : ∀ i, ((![b] : Fin 1 → Bond d) i).1 ∈ Sf := fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact Finset.mem_insert_self _ _
  have hyS : ∀ i, ((![b] : Fin 1 → Bond d) i).1 + unitVec ((![b] : Fin 1 → Bond d) i).2 ∈ Sf :=
    fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hpot : dipolePotential g ![b] ![1] =
      fun x => ∑ y ∈ Sf, g x y * dipoleCharge ![b] ![1] y :=
    funext fun x => (sum_green_mul_dipoleCharge g ![1] hxS hyS x).symm
  have hcolfun : (fun x => g x b.1 - g x (b.1 + unitVec b.2)) = dipolePotential g ![b] ![1] :=
    funext fun x => by simp [dipolePotential]
  have hcolN : ∀ o', vecNorm (S.col ω o' b) = V.ν * obsNorm l (clusterBall ω (V.ctr o') (l / 10))
      (harmonicGrowth ω (V.ctr o') (d + 3))
      (fun x => ∑ y ∈ Sf, g x y * dipoleCharge ![b] ![1] y) := by
    intro o'
    rw [← hpot, ← hcolfun]
    exact V.vecNorm_obs ω hω o' _
  refine ⟨fun h0 => ?_, fun π' hπ' hne => ?_⟩
  · -- the own observation is nonzero
    have h1 := hcolN π.1
    have hv0 : vecNorm (0 : Fin S.bsz → ℝ) = 0 := by simp [vecNorm]
    rw [h0, hv0] at h1
    have hobs := (mul_eq_zero.1 h1.symm).resolve_left V.ν_pos.ne'
    have h2 := hvis.1
    rw [hpot, hobs] at h2
    have hm : 0 < l ^ (-(α / 4)) := Real.rpow_pos_of_pos hl0 _
    have hn : ‖(![1] : Fin 1 → ℝ) 0 • liftDiff (coordinateLift (L 1)) ((![b] : Fin 1 → Bond d) 0)‖ =
        ‖liftDiff (coordinateLift (L 1)) b‖ := by simp
    rw [hn] at h2
    have hξ0 : 0 < ‖liftDiff (coordinateLift (L 1)) b‖ := hm.trans_le hξ
    have hlp : 0 < l ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hl0 _
    have : 0 < c₁ * l ^ (2 - (d : ℝ)) * (‖liftDiff (coordinateLift (L 1)) b‖ / l) := by
      positivity
    linarith
  · -- the decay at the other positions
    rw [hcolN π'.1, hcolN π.1]
    have hS : Sf ⊆ clusterBall ω b.1 l := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact mem_clusterBall.2 ⟨hxV, by rw [dist_self]; exact hl0⟩
      · rw [Finset.mem_singleton] at hy
        subst hy
        exact mem_clusterBall.2 ⟨hyV, by rw [dist_toEuclidean_add_unitVec]; linarith⟩
    have hRt : l ≤ (2 * R + 1) * l := by
      have := mul_nonneg hR hl0.le
      linarith
    have hdec := V.obsNorm_le_perimEps hd ha hLift hc₁ ((le_max_left _ _).trans hK)
      ((le_max_right _ _).trans hK) hTL hT₀ hT₀l hl10 hR hω (hsep π hπ π' hπ' (Ne.symm hne))
      (hreg π' hπ') hd₂ hRt hS (fun y hy => dipoleCharge_eq_zero_of_notMem ![1] hxS hyS hy)
      (sum_dipoleCharge_eq_zero ![1] hxS hyS) (hvis.2 b.1 l Sf (by simp) (hxS 0) (hyS 0))
    exact (mul_le_mul_of_nonneg_left hdec V.ν_pos.le).trans_eq (by ring)

/-- **(a) of the counting lemma for two letters.** Let `d ≥ 2`, `a, θ > 0`, `C₀`, `Cg` and `R`
be given. There is `K₀` such that for all `0 < κ₁ ≤ 1`, `K₁`, and exponents with
`0 < η ≤ 1/17`, `0 ≤ μ ≤ α/4`, `α > 0` and `μ + η + α/4 < 1/32` there are `T₁` and `l₀` with the
following property: every switching setup with normalization `a`, compatible with the
observations of Section 4.3 with initial scale `T₀ ≥ T₁`, spacing `K ≥ K₀` and tile side
`l ≥ l₀`, whose letters of one class at a position are at distance at least `l^α / 2`, and in
which a letter closed in `ω₁` but good for `ω₂` is seen by `ω₁` (`ClosedLetterInCluster`),
satisfies `VisiblePair` with `ε₀ = perimEps d` and `a₀ = 2d + 3/2`. -/
theorem exists_visiblePair {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg R : ℝ) :
    ∃ K₀ : ℝ, ∀ κ₁ K₁ μ η α : ℝ, 0 < κ₁ → κ₁ ≤ 1 → 0 < η → η ≤ 1 / 17 → 0 ≤ μ → μ ≤ α / 4 →
      0 < α → μ + η + α / 4 < 1 / 32 → ∃ T₁ l₀ : ℝ,
      ∀ (S : PerimSetup d) (V : S.VisibleSetup θ C₀ Cg R κ₁ K₁ μ α), S.a = a → T₁ ≤ V.T₀ →
        K₀ ≤ V.K → l₀ ≤ S.l → S.LettersSeparated α → S.ClosedLetterInCluster α →
        S.VisiblePair (perimEps d) (2 * d + 3 / 2) := by
  obtain ⟨CL, TL, -, -, hLift⟩ := exists_isLift hd ha hθ C₀ Cg (d + 3)
  obtain ⟨c₁, hc₁, hPair⟩ := exists_rpow_mul_testNorm_le_obsNorm_pair hd ha hθ C₀ Cg (2 * R)
  refine ⟨max (2 * decaySpacing d a Cg CL c₁ (perimEps d)) (9 * R + 4),
    fun κ₁ K₁ μ η α hκ₁ hκ₁1 hη hη' hμ hμα hα hexp => ?_⟩
  obtain ⟨T₂, l₁, hl₁⟩ := hPair κ₁ K₁ μ η α hκ₁ hκ₁1 hη hη' hμ hμα hα hexp
  refine ⟨max 1 (max TL T₂), max l₁ (100 * κ₁ + 10), fun S V hSa hT₁ hK hl hsepL hcl => ?_⟩
  subst hSa
  intro ω₁ ω₂ P u₁ u₂ π k₁ k₂ hω₁ hω₂ hsep hreg₁ hreg₂ hπ hk hagree hgood₁ hgood₂ hcl₂ _
  set l : ℝ := (S.l : ℝ) with hldef
  set b₁ := S.letter π.1 π.2 k₁ with hb₁def
  set b₂ := S.letter π.1 π.2 k₂ with hb₂def
  set g := S.green ω₁ with hgdef
  have hl₁' : l₁ ≤ l := (le_max_left _ _).trans hl
  have hlκ : 100 * κ₁ + 10 ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := by linarith
  have hl10 : 10 ≤ l := by linarith
  have hT₀1 : 1 ≤ V.T₀ := (le_max_left _ _).trans hT₁
  have hTL : TL ≤ V.T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₁
  have hT₂ : T₂ ≤ V.T₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT₁
  have hT₀ : 0 < V.T₀ := by linarith
  have hT₀l : V.T₀ ≤ l / 10 := le_div_ten_of_sq_le hlκ hl0 V.sq_le
  obtain ⟨hopen₁, -, hx₁V, -, -⟩ := id hgood₁
  have hadj : (openGraph ω₁).Adj b₁.1 (b₁.1 + unitVec b₁.2) := openAdj_add_unitVec hopen₁
  have hy₁V : b₁.1 + unitVec b₁.2 ∈ infiniteCluster ω₁ :=
    mem_infiniteCluster_of_reachable hadj.reachable.symm hx₁V
  obtain ⟨hx₂V, hy₂V, hdrop₂⟩ :=
    hcl ω₁ ω₂ P u₂ π k₁ k₂ hω₁ hω₂ hsep hreg₁ hreg₂ hπ hk hagree hgood₂ hcl₂
  obtain ⟨hd₁₁, hd₁₂⟩ := V.letter_dist π.1 π.2 k₁
  obtain ⟨hd₂₁, hd₂₂⟩ := V.letter_dist π.1 π.2 k₂
  have hR : 0 ≤ R := by
    have h₁ : (1 / 10 + κ₁ / 2) * l ≤ R * l := hd₁₁.trans hd₁₂
    have h₂ := le_of_mul_le_mul_right h₁ hl0
    linarith
  have hRl : 0 ≤ R * l := mul_nonneg hR hl0.le
  obtain ⟨T, hG, hgT⟩ := V.reg_good ω₁ hω₁ π.1 (hreg₁ π hπ)
  have hgo : ∀ s ≥ V.T₀, IsGoodScale ω₁ θ C₀ T (V.ctr π.1) s :=
    hgT _ (by rw [dist_self]; positivity)
  obtain ⟨L, hL⟩ := hLift ω₁ g T (S.isGreen ω₁ hω₁) hG (V.ctr π.1) V.T₀ hTL hgo
  have hΦ := hL.isCoordinateLift_one (by omega) hT₀
  set Φ := coordinateLift (L 1) with hΦdef
  have hξ₁ := V.drop ω₁ hω₁ u₁ π.1 b₁ hgood₁ (V.ctr π.1) Φ hΦ
  have hξ₂ := hdrop₂ (V.ctr π.1) Φ hΦ
  set bb : Fin 2 → Bond d := ![b₁, b₂] with hbb
  set s := dist (toEuclidean b₂.1) (toEuclidean b₁.1) with hsdef
  have hsα : l ^ α ≤ 2 * s := hsepL π.1 π.2 k₂ k₁ (Ne.symm hk)
  have hs0 : 0 < s := by linarith [Real.rpow_pos_of_pos hl0 α]
  have hsR : s ≤ 2 * R * l := by
    have := dist_triangle (toEuclidean b₂.1) (toEuclidean (V.ctr π.1)) (toEuclidean b₁.1)
    rw [dist_comm (toEuclidean (V.ctr π.1)) (toEuclidean b₁.1)] at this
    linarith
  have hvis := fun cf : Fin 2 → ℝ => hl₁ ω₁ g T (S.isGreen ω₁ hω₁) hG (V.green_symm ω₁ hω₁) bb
    cf V.T₀ (V.ctr π.1) hT₂ (Fin.forall_fin_two.2 ⟨hgT b₁.1 hd₁₂, hgT b₂.1 hd₂₂⟩) hgo
    (Fin.forall_fin_two.2 ⟨hx₁V, hx₂V⟩) (Fin.forall_fin_two.2 ⟨hy₁V, hy₂V⟩) (V.ctr π.1) Φ hΦ l
    hl₁' V.sq_le V.le_rpow (Fin.forall_fin_two.2 ⟨hξ₁, hξ₂⟩) hsα hsR
    (Fin.forall_fin_two.2 ⟨hd₁₁, hd₂₁⟩)
    (show dist (toEuclidean b₁.1) (toEuclidean (V.ctr π.1)) ≤ 2 * R * l by linarith)
  set Sf : Finset (Site d) := {b₁.1, b₁.1 + unitVec b₁.2, b₂.1, b₂.1 + unitVec b₂.2} with hSf
  have hxS : ∀ i, (bb i).1 ∈ Sf := Fin.forall_fin_two.2 ⟨Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  have hyS : ∀ i, (bb i).1 + unitVec (bb i).2 ∈ Sf := Fin.forall_fin_two.2
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  have hpot : ∀ cf : Fin 2 → ℝ, dipolePotential g bb cf =
      fun x => ∑ y ∈ Sf, g x y * dipoleCharge bb cf y := fun cf =>
    funext fun x => (sum_green_mul_dipoleCharge g cf hxS hyS x).symm
  have hcomb : ∀ o' (s' t' : ℝ), s' • S.col ω₁ o' b₁ + t' • S.col ω₁ o' b₂ =
      S.obs ω₁ o' (dipolePotential g bb ![s', t']) := by
    intro o' s' t'
    have hfun : dipolePotential g bb ![s', t'] =
        s' • (fun x => g x b₁.1 - g x (b₁.1 + unitVec b₁.2)) +
          t' • (fun x => g x b₂.1 - g x (b₂.1 + unitVec b₂.2)) := by
      funext x
      simp [dipolePotential, Fin.sum_univ_two, bb]
    rw [hfun, map_add, map_smul, map_smul]
    rfl
  have hcombN : ∀ o' (s' t' : ℝ), vecNorm (s' • S.col ω₁ o' b₁ + t' • S.col ω₁ o' b₂) =
      V.ν * obsNorm l (clusterBall ω₁ (V.ctr o') (l / 10)) (harmonicGrowth ω₁ (V.ctr o') (d + 3))
        (fun x => ∑ y ∈ Sf, g x y * dipoleCharge bb ![s', t'] y) := by
    intro o' s' t'
    rw [hcomb, ← hpot]
    exact V.vecNorm_obs ω₁ hω₁ o' _
  have hξne : ∀ i, liftDiff Φ (bb i) ≠ 0 := by
    intro i h
    have h' := (Fin.forall_fin_two.2 ⟨hξ₁, hξ₂⟩ : ∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (bb i)‖) i
    rw [h, norm_zero] at h'
    linarith [Real.rpow_pos_of_pos hl0 (-(α / 4))]
  refine ⟨LinearIndependent.pair_iff.2 fun s' t' hst => ?_, fun s' t' π' hπ' hne => ?_⟩
  · -- independence: the observation of `s' b₁ + t' b₂` vanishes only if `N(s', t') = 0`
    have h1 := hcombN π.1 s' t'
    have hv0 : vecNorm (0 : Fin S.bsz → ℝ) = 0 := by simp [vecNorm]
    rw [hst, hv0] at h1
    have hobs := (mul_eq_zero.1 h1.symm).resolve_left V.ν_pos.ne'
    have h2 := (hvis ![s', t']).1
    rw [hpot, hobs] at h2
    have hlp : 0 < l ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hl0 _
    have hN := eq_zero_of_mul_le_zero (mul_pos hc₁ hlp)
      (jetsNorm_nonneg hl0.le dist_nonneg _ _) h2
    obtain ⟨h₁, h₂⟩ := eq_zero_of_jetsNorm_eq_zero hl0 hs0 hN
    rw [smul_eq_zero] at h₁ h₂
    exact ⟨h₁.resolve_right (hξne 0), h₂.resolve_right (hξne 1)⟩
  · -- the decay at the other positions
    rw [hcombN π'.1, hcombN π.1]
    have hS : Sf ⊆ clusterBall ω₁ b₁.1 (s + l) := by
      intro y hy
      simp only [Sf, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact mem_clusterBall.2 ⟨hx₁V, by rw [dist_self]; linarith⟩
      · exact mem_clusterBall.2 ⟨hy₁V, by rw [dist_toEuclidean_add_unitVec]; linarith⟩
      · exact mem_clusterBall.2 ⟨hx₂V, by linarith⟩
      · refine mem_clusterBall.2 ⟨hy₂V, ?_⟩
        have := dist_triangle (toEuclidean (b₂.1 + unitVec b₂.2)) (toEuclidean b₂.1)
          (toEuclidean b₁.1)
        rw [dist_toEuclidean_add_unitVec] at this
        linarith
    have hRt : s + l ≤ (2 * R + 1) * l := by linarith
    have hdist : ∀ i, dist (toEuclidean (bb i).1) (toEuclidean b₁.1) + l ≤ s + l :=
      Fin.forall_fin_two.2 ⟨by
        change dist (toEuclidean b₁.1) (toEuclidean b₁.1) + l ≤ s + l
        rw [dist_self]
        linarith, le_rfl⟩
    have hdec := V.obsNorm_le_perimEps hd ha hLift hc₁ ((le_max_left _ _).trans hK)
      ((le_max_right _ _).trans hK) hTL hT₀ hT₀l hl10 hR hω₁ (hsep π hπ π' hπ' (Ne.symm hne))
      (hreg₁ π' hπ') hd₁₂ hRt hS (fun y hy => dipoleCharge_eq_zero_of_notMem _ hxS hyS hy)
      (sum_dipoleCharge_eq_zero _ hxS hyS) ((hvis ![s', t']).2 b₁.1 (s + l) Sf hdist hxS hyS)
    exact (mul_le_mul_of_nonneg_left hdec V.ν_pos.le).trans_eq (by ring)

end PerimSetup

end SandpileBall
