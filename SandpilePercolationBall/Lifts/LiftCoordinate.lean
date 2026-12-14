import SandpilePercolationBall.Lifts.LiftLiouville

/-!
# The coordinate lift

Section 2.1 of the proof, paragraph "Lifts", consequence (c): the *coordinate lift*
`Φ : ℤ^d → ℝ^d`, the lift of the identity map. We say that `Φ` is a coordinate lift at the center
`z` (`IsCoordinateLift`) if it is harmonic on the infinite cluster `V` and, for every coordinate
`i`, `N_s(Φ_i - (x - z)_i) = o(s)` as `s → ∞`. Since `ℝ^d` is finite-dimensional, the
componentwise condition is the same as `N_s(Φ - (x - z)) = o(s)` for the Euclidean norm.

* `IsCoordinateLift.of_center`: being a coordinate lift does not depend on the center.
* `IsLift.isCoordinateLift`: the lifts of the coordinates `X ↦ X i` (`coordPoly`) form a coordinate
  lift (`coordinateLift`), since their errors are `O(s^{1 - 1/8})`.
* `IsLift.exists_eq_add`: two coordinate lifts differ by a constant vector on `V`, by Liouville
  applied to each coordinate of their difference. In particular coordinate lifts at two centers
  differ by a constant vector on `V`.
* `exists_isCoordinateLift`, `exists_eq_add_of_isCoordinateLift`: the same statements at a center
  all of whose large scales are good.
-/

open InnerProductSpace Asymptotics Filter Topology Laplacian

namespace SandpileBall

variable {d : ℕ}

/-! ### Linear functions and the coordinates -/

/-- Continuous linear functions are harmonic. -/
theorem harmonicOnNhd_continuousLinearMap (l : Space d →L[ℝ] ℝ) :
    HarmonicOnNhd (l : Space d → ℝ) Set.univ := by
  have h₁ : ∀ x, iteratedFDeriv ℝ 1 l x = iteratedFDeriv ℝ 1 l 0 := fun x => by
    ext m
    simp [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]
  have h₂ : ∀ x, iteratedFDeriv ℝ 2 l x = 0 := fun x => by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      show iteratedFDeriv ℝ 1 l = fun _ => iteratedFDeriv ℝ 1 l 0 from funext h₁,
      fderiv_const_apply]
    exact LinearIsometryEquiv.map_zero _
  have h₃ : Δ (l : Space d → ℝ) = 0 := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    funext x
    simp [h₂]
  exact fun x _ => ⟨l.contDiff.contDiffAt, Eventually.of_forall fun y => congrFun h₃ y⟩

/-- The coordinate `X ↦ X i`, a homogeneous harmonic polynomial of degree one. -/
noncomputable def coordPoly (i : Fin d) : homHarmonicPolys d 1 :=
  ⟨fun X => X i, harmonicOnNhd_continuousLinearMap (EuclideanSpace.proj i), fun t X => by simp⟩

@[simp]
theorem coordPoly_apply (i : Fin d) (X : Space d) : (coordPoly i : Space d → ℝ) X = X i :=
  rfl

/-- The graph Laplacian commutes with additive maps. -/
theorem map_laplacian {G H F : Type*} [AddCommGroup G] [AddCommGroup H] [FunLike F G H]
    [AddMonoidHomClass F G H] (φ : F) (ω : Config d) (h : Site d → G) (x : Site d) :
    φ (laplacian ω h x) = laplacian ω (fun y => φ (h y)) x := by
  unfold laplacian
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add]
  congr 1 <;> split_ifs <;> simp

/-- The coordinates of the graph Laplacian of a vector-valued function are the graph Laplacians
of its coordinates. -/
theorem laplacian_apply_coord (ω : Config d) (Φ : Site d → Space d) (x : Site d) (i : Fin d) :
    laplacian ω Φ x i = laplacian ω (fun y => Φ y i) x :=
  map_laplacian (EuclideanSpace.proj (𝕜 := ℝ) i) ω Φ x

/-! ### Coordinate lifts -/

/-- `Φ` is a *coordinate lift* at the center `z`: it is harmonic on the infinite cluster, and for
every coordinate `i`, `N_s(Φ_i - (x - z)_i) = o(s)` as `s → ∞`. -/
structure IsCoordinateLift (ω : Config d) (z : Site d) (Φ : Site d → Space d) : Prop where
  laplacian_eq_zero : ∀ x ∈ infiniteCluster ω, laplacian ω Φ x = 0
  isLittleO : ∀ i : Fin d,
    (fun s => ballSup ω z s fun x => Φ x i - (toEuclidean x - toEuclidean z) i) =o[atTop]
      fun s => s

/-- A nonnegative function bounded by `A s^{1 - δ}` for large `s`, with `δ > 0`, is `o(s)`. -/
theorem isLittleO_of_le_rpow {F : ℝ → ℝ} {T₀ A δ : ℝ} (hδ : 0 < δ) (hF : ∀ s, 0 ≤ F s)
    (h : ∀ s, T₀ ≤ s → F s ≤ A * s ^ (1 - δ)) : F =o[atTop] fun s => s := by
  refine isLittleO_iff.2 fun ε hε => ?_
  have hlim : Tendsto (fun s : ℝ => A * s ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul A
  filter_upwards [(tendsto_order.1 hlim).2 ε hε, eventually_ge_atTop T₀, eventually_gt_atTop 0]
    with s h₁ h₂ h₃
  rw [Real.norm_of_nonneg (hF s), Real.norm_of_nonneg h₃.le]
  calc F s ≤ A * s ^ (1 - δ) := h s h₂
    _ = A * s ^ (-δ) * s := by
        rw [sub_eq_add_neg, Real.rpow_add h₃, Real.rpow_one]
        ring
    _ ≤ ε * s := mul_le_mul_of_nonneg_right h₁.le h₃.le

/-- `N_s` at the center `z` is bounded by `N_{s + |z - z'|}` at the center `z'`. -/
theorem ballSup_le_ballSup_add_dist {ω : Config d} {z z' : Site d} {s : ℝ} (h : Site d → ℝ) :
    ballSup ω z s h ≤ ballSup ω z' (s + dist (toEuclidean z) (toEuclidean z')) h := by
  refine ballSup_le ballSup_nonneg fun x hx => abs_le_ballSup ?_
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  refine mem_clusterBall.2 ⟨hxV, ?_⟩
  linarith [dist_triangle (toEuclidean x) (toEuclidean z) (toEuclidean z')]

/-- **Coordinate lifts do not depend on the center.** -/
theorem IsCoordinateLift.of_center {ω : Config d} {z z' : Site d} {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω z' Φ) : IsCoordinateLift ω z Φ := by
  refine ⟨hΦ.laplacian_eq_zero, fun i => ?_⟩
  set R : ℝ := dist (toEuclidean z) (toEuclidean z') with hR
  set c₀ : ℝ := |(toEuclidean z' - toEuclidean z) i| with hc₀
  set G : ℝ → ℝ := fun t => ballSup ω z' t fun x => Φ x i - (toEuclidean x - toEuclidean z') i
    with hG
  have hc₀0 : 0 ≤ c₀ := abs_nonneg _
  -- the error at the center `z` is controlled by the error at the center `z'`
  have hle : ∀ s, (ballSup ω z s fun x => Φ x i - (toEuclidean x - toEuclidean z) i) ≤
      G (s + R) + c₀ := by
    intro s
    refine ballSup_le (add_nonneg ballSup_nonneg hc₀0) fun x hx => ?_
    have h₁ : Φ x i - (toEuclidean x - toEuclidean z) i =
        (Φ x i - (toEuclidean x - toEuclidean z') i) - (toEuclidean z' - toEuclidean z) i := by
      simp only [PiLp.sub_apply]
      ring
    rw [h₁]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    exact (abs_le_ballSup (h := fun x => Φ x i - (toEuclidean x - toEuclidean z') i) hx).trans
      (ballSup_le_ballSup_add_dist (z' := z') _)
  have hR0 : 0 ≤ R := dist_nonneg
  refine isLittleO_iff.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have h₁ : ∀ᶠ s in atTop, G (s + R) ≤ ε / 2 * (s + R) := by
    filter_upwards [(tendsto_atTop_add_const_right atTop R tendsto_id).eventually
      (isLittleO_iff.1 (hΦ.isLittleO i) hε2), eventually_ge_atTop 0] with s hs hs0
    simp only [id] at hs
    rwa [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg (by linarith)] at hs
  filter_upwards [h₁, eventually_ge_atTop (R + 2 * c₀ / ε), eventually_ge_atTop 0]
    with s hs₁ hs₂ hs₃
  rw [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg hs₃]
  have h₂ : ε / 2 * (R + 2 * c₀ / ε) ≤ ε / 2 * s := mul_le_mul_of_nonneg_left hs₂ hε2.le
  have h₃ : ε / 2 * (R + 2 * c₀ / ε) = ε / 2 * R + c₀ := by
    field_simp
  have h₄ := hle s
  have h₅ : ε / 2 * (s + R) = ε / 2 * s + ε / 2 * R := by ring
  have h₆ : ε * s = ε / 2 * s + ε / 2 * s := by ring
  linarith

/-- The coordinate lift built from lifts `L₁` of the homogeneous harmonic polynomials of degree
one: its `i`-th coordinate is the lift of `X ↦ X i`. -/
noncomputable def coordinateLift (L₁ : homHarmonicPolys d 1 →ₗ[ℝ] (Site d → ℝ)) :
    Site d → Space d :=
  fun x => WithLp.toLp 2 fun i => L₁ (coordPoly i) x

@[simp]
theorem coordinateLift_apply (L₁ : homHarmonicPolys d 1 →ₗ[ℝ] (Site d → ℝ)) (x : Site d)
    (i : Fin d) : coordinateLift L₁ x i = L₁ (coordPoly i) x :=
  rfl

namespace IsLift

variable {ω : Config d} {z : Site d} {T₀ C : ℝ} {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}

/-- **Existence of the coordinate lift.** The lifts of the coordinates form a coordinate lift. -/
theorem isCoordinateLift (hL : IsLift ω z T₀ C 1 L) (hT₀ : 0 < T₀) :
    IsCoordinateLift ω z (coordinateLift (L 1)) := by
  have hL₁ := hL.isHomLift 1 le_rfl
  refine ⟨fun x hx => PiLp.ext fun i => ?_, fun i => ?_⟩
  · rw [laplacian_apply_coord, PiLp.zero_apply]
    exact hL₁.laplacian_eq_zero (coordPoly i) x hx
  · refine isLittleO_of_le_rpow (T₀ := T₀) (A := C * polyNorm (coordPoly i : Space d → ℝ))
      (δ := 1 / 8) (by norm_num) (fun s => ballSup_nonneg) fun s hs => ?_
    refine ballSup_le (mul_nonneg (mul_nonneg hL.nonneg (polyNorm_nonneg _))
      (Real.rpow_nonneg (by linarith) _)) fun x hx => ?_
    have h := hL₁.abs_sub_le (coordPoly i) s hs x hx
    rw [Nat.cast_one] at h
    exact h

/-- **Uniqueness of the coordinate lift.** Two coordinate lifts at the center `z` differ by a
constant vector on the infinite cluster. -/
theorem exists_eq_add (hL : IsLift ω z T₀ C 1 L) (hT₀ : 0 < T₀) {Φ Ψ : Site d → Space d}
    (hΦ : IsCoordinateLift ω z Φ) (hΨ : IsCoordinateLift ω z Ψ) :
    ∃ c : Space d, ∀ x ∈ infiniteCluster ω, Ψ x = Φ x + c := by
  have hc : ∀ i : Fin d, ∃ c : ℝ, ∀ x ∈ infiniteCluster ω, Ψ x i - Φ x i = c := by
    intro i
    refine hL.exists_eq_const hT₀ (f := fun x => Ψ x i - Φ x i) (fun x hx => ?_) ?_
    · have h₁ := laplacian_apply_coord ω Ψ x i
      have h₂ := laplacian_apply_coord ω Φ x i
      rw [hΨ.laplacian_eq_zero x hx, PiLp.zero_apply] at h₁
      rw [hΦ.laplacian_eq_zero x hx, PiLp.zero_apply] at h₂
      rw [laplacian_sub_apply ω (fun y => Ψ y i) (fun y => Φ y i) x, ← h₁, ← h₂, sub_zero]
    · refine IsBigO.trans_isLittleO ?_ ((hΨ.isLittleO i).add (hΦ.isLittleO i))
      refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg ballSup_nonneg,
        Real.norm_of_nonneg (add_nonneg ballSup_nonneg ballSup_nonneg), one_mul]
      have h₁ : (fun x => Ψ x i - Φ x i) =
          (fun x => Ψ x i - (toEuclidean x - toEuclidean z) i) -
            fun x => Φ x i - (toEuclidean x - toEuclidean z) i := by
        funext x
        simp only [Pi.sub_apply]
        ring
      rw [h₁]
      exact ballSup_sub_le
  choose c hc using hc
  refine ⟨WithLp.toLp 2 c, fun x hx => PiLp.ext fun i => ?_⟩
  rw [PiLp.add_apply, PiLp.toLp_apply]
  linarith [hc i x hx]

end IsLift

/-- **The coordinate lift.** At a center `z` all of whose scales `s ≥ T₀` are good, there is a
coordinate lift `Φ`, and every coordinate lift `Ψ` at `z` differs from `Φ` by a constant vector on
the infinite cluster. -/
theorem exists_isCoordinateLift {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ)
    {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {z : Site d} {T₀ : ℝ} (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) :
    ∃ Φ : Site d → Space d, IsCoordinateLift ω z Φ ∧
      ∀ Ψ : Site d → Space d, IsCoordinateLift ω z Ψ →
        ∃ c : Space d, ∀ x ∈ infiniteCluster ω, Ψ x = Φ x + c := by
  obtain ⟨C, T₁, -, hT₁, hC⟩ := exists_isLift hd ha hθ C₀ Cg 1
  obtain ⟨L, hL⟩ := hC ω g T hg hG z (max T₀ T₁) (le_max_right _ _)
    fun s hs => hgood s ((le_max_left _ _).trans hs)
  have hT₀ : 0 < max T₀ T₁ := by linarith [le_max_right T₀ T₁]
  exact ⟨coordinateLift (L 1), hL.isCoordinateLift hT₀, fun Ψ hΨ =>
    hL.exists_eq_add hT₀ (hL.isCoordinateLift hT₀) hΨ⟩

/-- **Coordinate lifts at two centers.** If `Φ` is a coordinate lift at `z` and `Ψ` one at `z'`,
where all scales `s ≥ T₀` are good at `z`, then `Φ` and `Ψ` differ by a constant vector on the
infinite cluster. -/
theorem exists_eq_add_of_isCoordinateLift {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {z z' : Site d} {T₀ : ℝ} (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s)
    {Φ Ψ : Site d → Space d} (hΦ : IsCoordinateLift ω z Φ) (hΨ : IsCoordinateLift ω z' Ψ) :
    ∃ c : Space d, ∀ x ∈ infiniteCluster ω, Ψ x = Φ x + c := by
  obtain ⟨Φ₀, -, hΦ₀⟩ := exists_isCoordinateLift hd ha hθ C₀ Cg hg hG hgood
  obtain ⟨c₁, hc₁⟩ := hΦ₀ Φ hΦ
  obtain ⟨c₂, hc₂⟩ := hΦ₀ Ψ hΨ.of_center
  refine ⟨c₂ - c₁, fun x hx => ?_⟩
  rw [hc₂ x hx, hc₁ x hx]
  abel

end SandpileBall
