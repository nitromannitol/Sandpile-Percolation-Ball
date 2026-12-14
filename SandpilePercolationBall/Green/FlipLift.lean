import SandpilePercolationBall.Green.Flip
import SandpilePercolationBall.Lifts.LiftCoordinate

/-!
# The flip formula for coordinate lifts

Let `ω'` be a bond configuration that agrees with `ω` off a finite set `J` of bonds and has the
same infinite cluster `V`. For a bond `j = (x, i)` write `b_j = δ_x - δ_{x + eᵢ}` for its dipole,
`D_j h = h x - h (x + eᵢ)` for the increment of `h` across it and `σ_j = [ω' j] - [ω j]` for the
change of its conductance, and let `U j = G b_j` be potentials with `L_ω (U j) = b_j` on `V` that
tend to zero at infinity along `V`. If `Φ` and `Φ'` are coordinate lifts for `ω` and `ω'`, then
there is a constant vector `c` with

  `Φ' = Φ - ∑_{j ∈ J} σ_j (D_j Φ') G b_j + c`   on `V`.

This is the flip formula for linear coordinates, which holds up to constants. Indeed, in each
coordinate the remainder `Φ' - Φ + ∑_j σ_j (D_j Φ') U j` is `ω`-harmonic on `V`
(`laplacian_flip_remainder_eq_zero`). It is also sublinear: `Φ' - Φ` is sublinear since both are
the coordinates up to `o(s)`, and the potentials `U j` are bounded on `V` since they tend to zero
at infinity. By the Liouville theorem for sublinear harmonic functions on the infinite cluster
(`exists_eq_const_of_isLittleO`), the remainder is constant on `V`.

## Main results

* `isLittleO_ballSup_of_abs_le`, `isLittleO_ballSup_of_tendsto`: functions bounded on the infinite
  cluster, in particular those with a limit at infinity along it, are sublinear:
  `N_s(u) = o(s)`.
* `flip_formula_sublinear`: the flip formula up to a constant for solutions `F` and `F'` of the
  same equation for `ω` and `ω'` whose difference is sublinear, given sublinear potentials `U j`.
* `flip_formula_lift`: the flip formula up to a constant vector for coordinate lifts.
* `flip_formula_lift_greenFunction`: the same, with the potentials `G b_j` given by the normalized
  Green function of `ω`.

The Liouville theorem is applied at a center `z` all of whose large scales are good for `ω`; the
coordinate lifts may have arbitrary centers.
-/

open Asymptotics Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Bounded functions are sublinear -/

section Sublinear

variable {ω : Config d} {z : Site d} {u : Site d → ℝ}

/-- A function bounded on the infinite cluster has `N_s(u) = O(1)`, hence `N_s(u) = o(s)`, as
`s → ∞`. -/
theorem isLittleO_ballSup_of_abs_le {M : ℝ} (hu : ∀ x ∈ infiniteCluster ω, |u x| ≤ M) :
    (fun s => ballSup ω z s u) =o[atTop] fun s => s := by
  have hb : (fun s => ballSup ω z s u) =O[atTop] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound (max M 0) (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg ballSup_nonneg, norm_one, mul_one]
    exact ballSup_le (le_max_right _ _) fun x hx =>
      (hu x (mem_clusterBall.1 hx).1).trans (le_max_left _ _)
  exact hb.trans_isLittleO (isLittleO_const_id_atTop 1)

/-- A function with a limit at infinity along the infinite cluster is bounded there. -/
theorem exists_abs_le_of_tendsto {l : ℝ}
    (hu : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 l)) :
    ∃ M, ∀ x ∈ infiniteCluster ω, |u x| ≤ M := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto_cofinite hu).exists_norm_le
  exact ⟨M, fun x hx => hM _ ⟨⟨x, hx⟩, rfl⟩⟩

/-- A function with a limit at infinity along the infinite cluster, such as a potential `G b`
tending to zero at infinity, has `N_s(u) = o(s)` as `s → ∞`. -/
theorem isLittleO_ballSup_of_tendsto {l : ℝ}
    (hu : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 l)) :
    (fun s => ballSup ω z s u) =o[atTop] fun s => s := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_tendsto hu
  exact isLittleO_ballSup_of_abs_le hM

end Sublinear

/-! ### The flip formula up to constants -/

section Lift

variable {a θ : ℝ} {ω ω' : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ} {z : Site d}
  {T₀ : ℝ} {J : Finset (Bond d)} {U : Bond d → Site d → ℝ}

/-- `N_s` only depends on the infinite cluster. -/
theorem ballSup_eq_of_infiniteCluster_eq (hV : infiniteCluster ω' = infiniteCluster ω)
    (s : ℝ) (h : Site d → ℝ) : ballSup ω' z s h = ballSup ω z s h := by
  have hB : clusterBall ω' z s = clusterBall ω z s :=
    Finset.ext fun x => by rw [mem_clusterBall, mem_clusterBall, hV]
  simp only [ballSup, hB]

/-- **Flip formula for sublinear solutions, up to a constant.** Let `ω'` agree with `ω` off a
finite set `J` of bonds, and let `z` be a center all of whose scales `s ≥ T₀` are good for `ω`.
Let `F` and `F'` satisfy `L_{ω'} F' = L_ω F` on the infinite cluster `V` of `ω`, with
`N_s(F' - F) = o(s)`, and for `j ∈ J` let `U j` satisfy `L_ω (U j) = b_j` on `V` with
`N_s(U j) = o(s)`, all suprema being taken at the center `z`. Then for some constant `c`, on `V`,
`F' = F - ∑_{j ∈ J} σ_j (D_j F') U j + c`.

The remainder `F' - F + ∑_j σ_j (D_j F') U j` is `ω`-harmonic on `V` and sublinear, hence
constant on `V` by the Liouville theorem. -/
theorem flip_formula_sublinear (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) (hJ : ∀ j ∉ J, ω' j = ω j)
    {F F' : Site d → ℝ} (hFF' : ∀ x ∈ infiniteCluster ω, laplacian ω' F' x = laplacian ω F x)
    (hU : ∀ j ∈ J, ∀ x ∈ infiniteCluster ω, laplacian ω (U j) x = bondDipole j x)
    (hFo : (fun s => ballSup ω z s (F' - F)) =o[atTop] fun s => s)
    (hUo : ∀ j ∈ J, (fun s => ballSup ω z s (U j)) =o[atTop] fun s => s) :
    ∃ c : ℝ, ∀ x ∈ infiniteCluster ω,
      F' x = F x - ∑ j ∈ J, flipSign ω ω' j * bondDiff F' j * U j x + c := by
  set k : Bond d → ℝ := fun j => flipSign ω ω' j * bondDiff F' j with hk
  set R : Site d → ℝ := fun w => F' w - F w + ∑ j ∈ J, k j * U j w with hR
  have hharm : ∀ x ∈ infiniteCluster ω, laplacian ω R x = 0 := fun x hx =>
    laplacian_flip_remainder_eq_zero hJ (hFF' x hx) fun j hj => hU j hj x hx
  have hReq : R = (F' - F) + ∑ j ∈ J, k j • U j := by
    funext w
    simp only [hR, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hRo : (fun s => ballSup ω z s R) =o[atTop] fun s => s := by
    have hsum : (fun s => ∑ j ∈ J, |k j| * ballSup ω z s (U j)) =o[atTop] fun s => s := by
      have := IsLittleO.sum fun j hj => (hUo j hj).const_mul_left |k j|
      exact this.congr_left fun s => by rw [Finset.sum_apply]
    refine IsBigO.trans_isLittleO ?_ (hFo.add hsum)
    refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    have h₀ : 0 ≤ ∑ j ∈ J, |k j| * ballSup ω z s (U j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) ballSup_nonneg
    rw [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg
      (add_nonneg ballSup_nonneg h₀), one_mul, hReq]
    refine ballSup_add_le.trans (add_le_add le_rfl ((ballSup_sum_le J _).trans (le_of_eq ?_)))
    exact Finset.sum_congr rfl fun j _ => ballSup_smul (k j)
  obtain ⟨c, hc⟩ := exists_eq_const_of_isLittleO hd ha hθ C₀ Cg hg hG hgood hharm hRo
  refine ⟨c, fun x hx => ?_⟩
  have := hc x hx
  simp only [hR, hk] at this
  linarith

/-- **Flip formula for coordinate lifts.** Let `ω'` agree with `ω` off a finite set `J` of bonds
and have the same infinite cluster `V`, and let `z` be a center all of whose scales `s ≥ T₀` are
good for `ω`. Let `Φ` be a coordinate lift for `ω` and `Φ'` one for `ω'`, at arbitrary centers,
and for `j ∈ J` let `U j = G b_j` satisfy `L_ω (U j) = b_j` on `V` and tend to zero at infinity
along `V`. Then for some constant vector `c`, on `V`,
`Φ' = Φ - ∑_{j ∈ J} σ_j (D_j Φ') G b_j + c`, where `D_j Φ' = Φ' x - Φ' (x + eᵢ)` for
`j = (x, i)`. -/
theorem flip_formula_lift (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) (hJ : ∀ j ∉ J, ω' j = ω j)
    (hV : infiniteCluster ω' = infiniteCluster ω) {z₁ z₂ : Site d} {Φ Φ' : Site d → Space d}
    (hΦ : IsCoordinateLift ω z₁ Φ) (hΦ' : IsCoordinateLift ω' z₂ Φ')
    (hU : ∀ j ∈ J, ∀ x ∈ infiniteCluster ω, laplacian ω (U j) x = bondDipole j x)
    (hU0 : ∀ j ∈ J, Tendsto (fun x : infiniteCluster ω => U j x) cofinite (𝓝 0)) :
    ∃ c : Space d, ∀ x ∈ infiniteCluster ω,
      Φ' x = Φ x - ∑ j ∈ J, (flipSign ω ω' j * U j x) • (Φ' j.1 - Φ' (j.1 + unitVec j.2)) +
        c := by
  have hΦz : IsCoordinateLift ω z Φ := hΦ.of_center
  have hΦ'z : IsCoordinateLift ω' z Φ' := hΦ'.of_center
  have hcoord : ∀ i : Fin d, ∃ c : ℝ, ∀ x ∈ infiniteCluster ω,
      Φ' x i = Φ x i - ∑ j ∈ J, flipSign ω ω' j * bondDiff (fun y => Φ' y i) j * U j x + c := by
    intro i
    refine flip_formula_sublinear hd ha hθ C₀ Cg hg hG hgood hJ (fun x hx => ?_) hU ?_
      fun j hj => isLittleO_ballSup_of_tendsto (hU0 j hj)
    · rw [← laplacian_apply_coord, ← laplacian_apply_coord, hΦ'z.laplacian_eq_zero x (hV ▸ hx),
        hΦz.laplacian_eq_zero x hx]
    · refine IsBigO.trans_isLittleO ?_ ((hΦ'z.isLittleO i).add (hΦz.isLittleO i))
      refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg ballSup_nonneg,
        Real.norm_of_nonneg (add_nonneg ballSup_nonneg ballSup_nonneg), one_mul,
        ballSup_eq_of_infiniteCluster_eq hV]
      have h₁ : ((fun x => Φ' x i) - fun x => Φ x i) =
          (fun x => Φ' x i - (toEuclidean x - toEuclidean z) i) -
            fun x => Φ x i - (toEuclidean x - toEuclidean z) i := by
        funext x
        simp only [Pi.sub_apply]
        ring
      rw [h₁]
      exact ballSup_sub_le
  choose c hc using hcoord
  refine ⟨WithLp.toLp 2 c, fun x hx => PiLp.ext fun i => ?_⟩
  have h₁ := hc i x hx
  simp only [bondDiff] at h₁
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  rw [h₁]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Flip formula for coordinate lifts, with the Green function.** Under the hypotheses of
`flip_formula_lift`, if moreover the changed bonds have their endpoints in the infinite cluster
`V`, then for some constant vector `c`, on `V`,
`Φ' = Φ - ∑_{j ∈ J} σ_j (D_j Φ') G b_j + c`, where `G b_j = g(·, x) - g(·, x + eᵢ)` for
`j = (x, i)` and `g` is the normalized Green function of `ω`. -/
theorem flip_formula_lift_greenFunction (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) (hJ : ∀ j ∉ J, ω' j = ω j)
    (hJV : ∀ j ∈ J, j.1 ∈ infiniteCluster ω ∧ j.1 + unitVec j.2 ∈ infiniteCluster ω)
    (hV : infiniteCluster ω' = infiniteCluster ω) {z₁ z₂ : Site d} {Φ Φ' : Site d → Space d}
    (hΦ : IsCoordinateLift ω z₁ Φ) (hΦ' : IsCoordinateLift ω' z₂ Φ') :
    ∃ c : Space d, ∀ x ∈ infiniteCluster ω,
      Φ' x = Φ x - ∑ j ∈ J, (flipSign ω ω' j * (g x j.1 - g x (j.1 + unitVec j.2))) •
        (Φ' j.1 - Φ' (j.1 + unitVec j.2)) + c :=
  flip_formula_lift (U := fun j x => g x j.1 - g x (j.1 + unitVec j.2)) hd ha hθ C₀ Cg hg hG
    hgood hJ hV hΦ hΦ'
    (fun j hj x hx => by
      rw [laplacian_sub_apply, (hg _ (hJV j hj).1).1 x hx, (hg _ (hJV j hj).2).1 x hx]
      rfl)
    fun j hj => hg.tendsto_sub hd (hJV j hj).1 (hJV j hj).2

end Lift

end SandpileBall
