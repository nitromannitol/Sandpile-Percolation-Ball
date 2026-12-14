import SandpilePercolationBall.LocalDensity.ListMajConstruct
import SandpilePercolationBall.LocalDensity.ListMajGeom
import SandpilePercolationBall.LocalDensity.ListMajScale
import SandpilePercolationBall.Lifts.TangentRateCalculus

/-!
# The hypotheses of (finiteF) for the majorants of a list

Section 7 of the source (S3 of the blueprint). For a label `ℓ` and a configuration `ω₀` of its
list event, and a choice `σ` of one frequency of the majorant per centre, the setup of (finiteF)
has the poles `f_z = -σ_z`, the slopes `b_z`, the reference slope `b₀ = b_{z₀}`, the tangent
slope `h = R ∇P_t(o / R)` and the reveal set `A_i ∩ Q_{D²}(o)`. Here we check the hypotheses of
(finiteF) other than the signal:

* the poles are neutral, supported on the sets `S_z ⊆ V ∩ Q_{D²}(o)`, with total size at most
  `N (2m + 3)^d N(m, d)`;
* `|b_z - b₀| ≤ C (|z - z₀| + m)` with `|z - z₀| ≤ 2 d D²`;
* the tangent estimate at the bits holds with `h` in place of `R ∇P_t(e / R)`: the gradient of the
  paraboloid is `G`-Lipschitz, `|e - o| ≤ d D²`, and the drop `|ξ_e|` of the lift across a bit is
  at most `B C_reg (log D)^k`, along the bypass of length at most `B` of the bit, inside a band
  about a left endpoint;
* `|h| ≤ G R` and `c_* R / 2 ≤ |b₀ + h| ≤ (C + G) R`.

## Main definitions

* `listSetup`: the setup of (finiteF) of a label, a choice of frequencies and a level `W`.
-/

open MeasureTheory Finset Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The setup of (finiteF) of the label `ℓ` at scale `n`, for the choice `σ` of frequencies and
the level `W`. -/
noncomputable def listSetup (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) (ℓ : ListLabel d)
    (σ : ∀ z ∈ ℓ.Z, Site d → ℤ) (W : ℝ) : FiniteFSetup d where
  D := listD Θ n
  o' := ℓ.o
  A' := listRevealSet Θ n ℓ
  R := scale d n
  Z := ℓ.Z
  f := fun z s => -piExtend ℓ.Z σ z s
  b := listSlope Θ ℓ
  b₀ := listSlope Θ ℓ ℓ.z₀
  h := listTangentSlope Γ Θ n ℓ.o
  W := W

variable {Γ : ListEnv d} {Θ : ListData d} {cstar c₁ : ℝ} {n : ℕ} {ℓ : ListLabel d}
  {ω₀ : Config d} {σ : ∀ z ∈ ℓ.Z, Site d → ℤ}

/-- The paraboloid `P_t` of the data. -/
local notation "Pt" => paraboloid Γ.κ Θ.X₀ Θ.ρ Θ.P Θ.t

/-! ### The poles -/

/-- The pole at a centre of `Z` is minus the chosen frequency. -/
private theorem listSetup_f_of_mem (W : ℝ) {z : Site d} (hz : z ∈ ℓ.Z) (x : Site d) :
    (listSetup Γ Θ n ℓ σ W).f z x = -σ z hz x := by
  simp only [listSetup, piExtend_of_mem σ hz]

/-- The pole at a centre is supported on `S_z`. -/
theorem listSetup_mem_cubeSites (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) {W : ℝ}
    {z : Site d} (hz : z ∈ ℓ.Z) {x : Site d} (hx : (listSetup Γ Θ n ℓ σ W).f z x ≠ 0) :
    x ∈ cubeSites ω₀ z (Θ.m + 1) := by
  rw [listSetup_f_of_mem W hz] at hx
  exact listMajorant_freq_support (Finset.mem_pi.1 hσ z hz) fun h0 => hx (by rw [h0, neg_zero])

theorem listSetup_subset_cube (W : ℝ) :
    ∀ x ∈ (listSetup Γ Θ n ℓ σ W).A', x ∈ latticeCube (listSetup Γ Θ n ℓ σ W).o'
      ((listSetup Γ Θ n ℓ σ W).D ^ 2) := by
  classical
  exact fun x hx => mem_siteCubeAt.1
    (Finset.mem_filter.1 (show x ∈ listRevealSet Θ n ℓ from hx)).1

private theorem succ_m_le_listD (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) : Θ.m + 1 ≤ listD Θ n := by
  have h1 := hH.loc_le
  have h2 := Nat.le_mul_of_pos_left Θ.m (by omega : 0 < torsionRadius d Γ.A + Γ.A + 2)
  unfold listLocRadius at h1
  omega

private theorem centre_mem_siteCubeAt (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {z : Site d}
    (hz : z ∈ ℓ.Z) : z ∈ siteCubeAt ℓ.o (listD Θ n ^ 2) := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (hH.label.subset_centres hz)
  exact listCentre_mem_siteCubeAt (by have := hH.five_le_K; omega) hH.valid hH.scale ℓ.o
    (Finset.mem_range.1 ht)

private theorem subset_cube_of_mem (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) (W : ℝ) {z : Site d}
    (hz : z ∈ ℓ.Z) : cubeSites ω₀ z (Θ.m + 1) ⊆ (listSetup Γ Θ n ℓ σ W).cube := fun _ hx =>
  mem_siteCubeAt_of_mem_cubeSites (by have := hH.five_le_K; omega) hH.valid hH.scale
    (succ_m_le_listD hH) (hH.label.subset_centres hz) hx

theorem listSetup_support (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (W : ℝ) :
    ∀ z ∈ ℓ.Z, ∀ x, (listSetup Γ Θ n ℓ σ W).f z x ≠ 0 → x ∈ latticeCube ℓ.o (listD Θ n ^ 2) :=
  fun _ hz _ hx =>
    mem_siteCubeAt.1 (subset_cube_of_mem (σ := σ) hH W hz (listSetup_mem_cubeSites hσ hz hx))

theorem listSetup_support_cluster (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (W : ℝ) :
    ∀ z ∈ ℓ.Z, ∀ x, (listSetup Γ Θ n ℓ σ W).f z x ≠ 0 → x ∈ infiniteCluster ω₀ :=
  fun _ hz _ hx => (mem_cubeSites.1 (listSetup_mem_cubeSites hσ hz hx)).2

/-- The poles vanish off `S_z`. -/
private theorem listSetup_f_eq_zero (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (W : ℝ)
    {z : Site d} (hz : z ∈ ℓ.Z) {x : Site d} (hx : x ∉ cubeSites ω₀ z (Θ.m + 1)) :
    (listSetup Γ Θ n ℓ σ W).f z x = 0 :=
  by_contra fun h => hx (listSetup_mem_cubeSites hσ hz h)

theorem listSetup_neutral (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (W : ℝ) :
    ∀ z ∈ ℓ.Z, ∑ x ∈ (listSetup Γ Θ n ℓ σ W).cube, (listSetup Γ Θ n ℓ σ W).f z x = 0 := by
  intro z hz
  rw [← Finset.sum_subset (subset_cube_of_mem hH W hz) fun x _ hx =>
    listSetup_f_eq_zero hσ W hz hx]
  simp only [listSetup_f_of_mem W hz, Finset.sum_neg_distrib]
  rw [listMajorant_freq_sum (Finset.mem_pi.1 hσ z hz), neg_zero]

/-- The `ℓ¹` norm of a pole is at most `(2 m + 3)^d N(m, d)`. -/
private theorem sum_abs_pole_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (W : ℝ) {z : Site d} (hz : z ∈ ℓ.Z) :
    ∑ x ∈ (listSetup Γ Θ n ℓ σ W).cube, |((listSetup Γ Θ n ℓ σ W).f z x : ℝ)| ≤
      (2 * Θ.m + 3) ^ d * majorantDegree d Θ.m := by
  rw [← Finset.sum_subset (subset_cube_of_mem hH W hz) fun x _ hx => by
    rw [listSetup_f_eq_zero hσ W hz hx, Int.cast_zero, abs_zero]]
  have h1 : ∀ x ∈ cubeSites ω₀ z (Θ.m + 1),
      |((listSetup Γ Θ n ℓ σ W).f z x : ℝ)| ≤ majorantDegree d Θ.m := fun x _ => by
    rw [listSetup_f_of_mem W hz, ← Int.cast_abs, abs_neg]
    exact_mod_cast listMajorant_freq_abs_le (Finset.mem_pi.1 hσ z hz) x
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ((cubeSites ω₀ z (Θ.m + 1)).card : ℝ) ≤ ((2 * (Θ.m + 1) + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast card_cubeSites_le ω₀ z (Θ.m + 1)
  push_cast at h2
  exact mul_le_mul_of_nonneg_right (h2.trans_eq (by ring_nf)) (Nat.cast_nonneg _)

theorem listSetup_norm_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (W : ℝ) {C : ℝ}
    (hC : (listN Θ n : ℝ) * (2 * Θ.m + 3) ^ d * majorantDegree d Θ.m ≤ (listD Θ n : ℝ) ^ C) :
    ∑ z ∈ ℓ.Z, ∑ x ∈ (listSetup Γ Θ n ℓ σ W).cube, |((listSetup Γ Θ n ℓ σ W).f z x : ℝ)| ≤
      (listD Θ n : ℝ) ^ C := by
  refine le_trans ((Finset.sum_le_sum fun z hz => sum_abs_pole_le hH hσ W hz).trans ?_) hC
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcard : ℓ.Z.card ≤ listN Θ n :=
    (Finset.card_le_card hH.label.subset_centres).trans
      ((Finset.card_image_le (s := Finset.range (listN Θ n))).trans (Finset.card_range _).le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-! ### The slopes -/

theorem listSetup_slope_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) (W : ℝ) {C : ℝ}
    (hC : Θ.C * (2 * d * (listD Θ n : ℝ) ^ 2 + Θ.m) ≤ (listD Θ n : ℝ) ^ C) :
    ∀ z ∈ ℓ.Z, ‖(listSetup Γ Θ n ℓ σ W).b z - (listSetup Γ Θ n ℓ σ W).b₀‖ ≤
      (listD Θ n : ℝ) ^ C := by
  intro z hz
  have h1 := hH.label.slope_sub_le z hz ℓ.z₀ hH.label.z₀_mem
  have h2 := norm_toEuclidean_sub_le_of_mem_siteCubeAt (centre_mem_siteCubeAt hH hz)
  have h3 := norm_toEuclidean_sub_le_of_mem_siteCubeAt (centre_mem_siteCubeAt hH hH.label.z₀_mem)
  have h4 : dist (toEuclidean z) (toEuclidean ℓ.z₀) ≤ 2 * d * (listD Θ n : ℝ) ^ 2 := by
    rw [dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (toEuclidean z) (toEuclidean ℓ.o)
      (toEuclidean ℓ.z₀)
    push_cast at h2 h3
    rw [norm_sub_rev (toEuclidean ℓ.o)] at this
    linarith
  have h5 := hH.valid.C_pos
  exact (h1.trans (mul_le_mul_of_nonneg_left (by linarith) h5.le)).trans hC

private theorem listScale_pos (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) : 0 < scale d n :=
  lt_of_lt_of_le one_pos hH.scale.one_le

/-- The start `o` lies in `Q_{D²}(o)`. -/
private theorem start_mem_siteCubeAt (ℓ : ListLabel d) (D : ℕ) : ℓ.o ∈ siteCubeAt ℓ.o D :=
  mem_siteCubeAt.2 fun i => by simp

/-- A Lipschitz bound `G` for the gradient on the ball `B̄_ρ(X₀)` is nonnegative. -/
private theorem zero_le_of_lipschitz (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {G : ℝ}
    (hG : ∀ X ∈ closedBall Θ.X₀ Θ.ρ, ∀ Y ∈ closedBall Θ.X₀ Θ.ρ,
      ‖gradient Pt X - gradient Pt Y‖ ≤ G * ‖X - Y‖) : 0 ≤ G := by
  have hd : 1 ≤ d := by have := hH.two_le_d; omega
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hρ := hH.valid.ρ_pos
  obtain ⟨w, hw⟩ := exists_norm_eq (Space d) hρ.le
  have h := hG Θ.X₀ (mem_closedBall_self hρ.le) (Θ.X₀ + w)
    (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw])
  rw [show Θ.X₀ - (Θ.X₀ + w) = -w by abel, norm_neg, hw] at h
  by_contra hneg
  push Not at hneg
  nlinarith [norm_nonneg (gradient Pt Θ.X₀ - gradient Pt (Θ.X₀ + w)), mul_neg_of_neg_of_pos hneg hρ]

/-- The rescaled sites of `Q_{D²}(o)` lie in `B̄_ρ(X₀)`. -/
private theorem inv_smul_mem_closedBall (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {y : Site d}
    (hy : y ∈ siteCubeAt ℓ.o (listD Θ n ^ 2)) :
    (scale d n)⁻¹ • toEuclidean y ∈ closedBall Θ.X₀ Θ.ρ := by
  have hR := listScale_pos hH
  have h1 := norm_sub_le_of_mem_siteCubeAt_sq hH.scale hy
  have h2 := hH.label.margin
  have hδ := hH.valid.δ_pos
  have hdist : dist (toEuclidean y) (scale d n • Θ.X₀) ≤ scale d n * Θ.ρ :=
    calc dist (toEuclidean y) (scale d n • Θ.X₀)
        ≤ dist (toEuclidean y) (toEuclidean ℓ.o) + dist (toEuclidean ℓ.o) (scale d n • Θ.X₀) :=
          dist_triangle _ _ _
      _ ≤ Θ.δ * scale d n / 4 + scale d n * (Θ.ρ - Θ.δ) := by
          gcongr
          rw [dist_eq_norm]
          exact h1
      _ ≤ scale d n * Θ.ρ := by nlinarith [mul_pos hδ hR]
  rw [mem_closedBall]
  calc dist ((scale d n)⁻¹ • toEuclidean y) Θ.X₀
      = dist ((scale d n)⁻¹ • toEuclidean y) ((scale d n)⁻¹ • (scale d n • Θ.X₀)) := by
        rw [inv_smul_smul₀ hR.ne']
    _ = (scale d n)⁻¹ * dist (toEuclidean y) (scale d n • Θ.X₀) := by
        rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    _ ≤ (scale d n)⁻¹ * (scale d n * Θ.ρ) := by gcongr
    _ = Θ.ρ := by field_simp

/-- `|R ∇P_t(x / R) - h| ≤ G d D²` for `x ∈ Q_{D²}(o)`, `h = R ∇P_t(o / R)`. -/
private theorem norm_tangent_sub_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {G : ℝ}
    (hG : ∀ X ∈ closedBall Θ.X₀ Θ.ρ, ∀ Y ∈ closedBall Θ.X₀ Θ.ρ,
      ‖gradient Pt X - gradient Pt Y‖ ≤ G * ‖X - Y‖) {x : Site d}
    (hx : x ∈ siteCubeAt ℓ.o (listD Θ n ^ 2)) :
    ‖scale d n • gradient Pt ((scale d n)⁻¹ • toEuclidean x) - listTangentSlope Γ Θ n ℓ.o‖ ≤
      G * (d * (listD Θ n : ℝ) ^ 2) := by
  have hR := listScale_pos hH
  have hG0 := zero_le_of_lipschitz hH hG
  have h1 := hG _ (inv_smul_mem_closedBall hH hx) _
    (inv_smul_mem_closedBall hH (start_mem_siteCubeAt ℓ _))
  have h2 := norm_toEuclidean_sub_le_of_mem_siteCubeAt hx
  have h3 : ‖(scale d n)⁻¹ • toEuclidean x - (scale d n)⁻¹ • toEuclidean ℓ.o‖ =
      (scale d n)⁻¹ * ‖toEuclidean x - toEuclidean ℓ.o‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  rw [h3] at h1
  unfold listTangentSlope
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
  push_cast at h2
  calc scale d n * ‖gradient Pt ((scale d n)⁻¹ • toEuclidean x) -
        gradient Pt ((scale d n)⁻¹ • toEuclidean ℓ.o)‖
      ≤ scale d n * (G * ((scale d n)⁻¹ * ‖toEuclidean x - toEuclidean ℓ.o‖)) := by gcongr
    _ = G * ‖toEuclidean x - toEuclidean ℓ.o‖ := by field_simp
    _ ≤ G * (d * (listD Θ n : ℝ) ^ 2) := by gcongr

/-- `|h| ≤ G R` when the gradient of `P_t` is at most `G` on `B̄_ρ(X₀)`. -/
theorem listSetup_norm_h_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {G : ℝ}
    (hG : ∀ X ∈ closedBall Θ.X₀ Θ.ρ, ‖gradient Pt X‖ ≤ G) :
    ‖listTangentSlope Γ Θ n ℓ.o‖ ≤ G * scale d n := by
  have hR := listScale_pos hH
  have h := hG _ (inv_smul_mem_closedBall hH (start_mem_siteCubeAt ℓ _))
  unfold listTangentSlope
  rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h hR.le

theorem listSetup_norm_add_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {G : ℝ}
    (hG : ∀ X ∈ closedBall Θ.X₀ Θ.ρ, ‖gradient Pt X‖ ≤ G) :
    ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖ ≤ (Θ.C + G) * scale d n :=
  calc ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖
      ≤ ‖listSlope Θ ℓ ℓ.z₀‖ + ‖listTangentSlope Γ Θ n ℓ.o‖ := norm_add_le _ _
    _ ≤ Θ.C * scale d n + G * scale d n :=
        add_le_add (hH.label.norm_slope_le _ hH.label.z₀_mem) (listSetup_norm_h_le hH hG)
    _ = (Θ.C + G) * scale d n := by ring

/-- `c_* R / 2 ≤ |b₀ + h|`, from `|a_{z₀}| ≥ c_* R` and the Lipschitz bound on the gradient. -/
theorem listSetup_le_norm_add (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {G : ℝ}
    (hG : ∀ X ∈ closedBall Θ.X₀ Θ.ρ, ∀ Y ∈ closedBall Θ.X₀ Θ.ρ,
      ‖gradient Pt X - gradient Pt Y‖ ≤ G * ‖X - Y‖)
    (hgap : G * (d * (listD Θ n : ℝ) ^ 2) ≤ cstar / 2 * scale d n) :
    cstar / 2 * scale d n ≤ ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖ := by
  have h1 := hH.label.le_testSlope ℓ.z₀ hH.label.z₀_mem
  have h2 := norm_tangent_sub_le hH hG (centre_mem_siteCubeAt hH hH.label.z₀_mem)
  unfold testSlope at h1
  have h3 : scale d n • gradient Pt ((scale d n)⁻¹ • toEuclidean ℓ.z₀) + listSlope Θ ℓ ℓ.z₀ =
      (scale d n • gradient Pt ((scale d n)⁻¹ • toEuclidean ℓ.z₀) - listTangentSlope Γ Θ n ℓ.o) +
        (listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o) := by abel
  rw [h3] at h1
  have h4 := norm_add_le (scale d n • gradient Pt ((scale d n)⁻¹ • toEuclidean ℓ.z₀) -
    listTangentSlope Γ Θ n ℓ.o) (listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o)
  linarith

/-! ### The tangent estimate -/

/-- A bound `M` on the drops of `Φ` across the open bonds `a ∼ b` with `a` in the infinite
cluster and in `Q_n(x₀)` telescopes along an open walk from a site of the cluster in `Q_m(x₀)`
with `m + length ≤ n + 1`. -/
private theorem norm_sub_le_length_mul_of_walk {ω : Config d} {Φ : Site d → Space d} {M : ℝ}
    {x₀ : Site d} {n : ℕ}
    (hu : ∀ a b, OpenAdj ω a b → a ∈ infiniteCluster ω → a ∈ latticeCube x₀ n →
      ‖Φ a - Φ b‖ ≤ M) {x y : Site d} (p : (openGraph ω).Walk x y) {m : ℕ}
    (hxV : x ∈ infiniteCluster ω) (hx : x ∈ latticeCube x₀ m) (hm : m + p.length ≤ n + 1) :
    ‖Φ x - Φ y‖ ≤ p.length * M := by
  induction p generalizing m with
  | nil => simp
  | @cons x w y h p ih =>
    rw [SimpleGraph.Walk.length_cons] at hm
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have h₁ := hu x w h hxV (latticeCube_mono (by omega) hx)
    have hw : w ∈ latticeCube x₀ (m + 1) := fun k => by
      have h₂ := (show OpenAdj ω x w from h).abs_sub_apply_le k
      have h₃ := hx k
      rw [abs_le] at h₂ h₃ ⊢
      push_cast
      constructor <;> linarith
    have h₂ := ih (mem_infiniteCluster_of_openAdj hxV h) hw (by omega)
    calc ‖Φ x - Φ y‖ ≤ ‖Φ x - Φ w‖ + ‖Φ w - Φ y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M + p.length * M := add_le_add h₁ h₂
      _ = (p.length + 1) * M := by ring

/-- **The drops of the lift across the bits.** Every unrevealed bit `e` has a bypass of length at
most `B` inside a band about a left endpoint, so `|Φ(e₁) - Φ(e₂)| ≤ B C_reg (log D)^k`. -/
theorem norm_chosenLift_sub_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {Creg : ℝ} {k : ℕ}
    (hreg : RegularAt (listD Θ n) ℓ.o ω₀ Creg k) {e : Bond d}
    (he : e ∈ listBits Γ Θ n ℓ ω₀) :
    ‖chosenLift ω₀ e.1 - chosenLift ω₀ (e.1 + unitVec e.2)‖ ≤
      Γ.B * (Creg * Real.log (listD Θ n) ^ k) := by
  classical
  have hV := mem_infiniteCluster_of_mem_retainedBondsInCluster he
  obtain ⟨-, w, hw⟩ := mem_retainedBonds.1 (mem_retainedBondsInCluster.1 he).1
  have hle := openGraph_mono (ω := overwrite ω₀ (revealCandidates (listRevealSet Θ n ℓ)
    (listD Θ n)) fun _ => false) (ω' := ω₀) fun b hb =>
      apply_eq_true_of_overwrite_false hb fun _ _ => rfl
  have hp : (w.mapLe hle).length ≤ Γ.B := by rwa [SimpleGraph.Walk.length_mapLe]
  obtain ⟨y, hy, r, hr1, hr2, hband⟩ := exists_cutBand_of_mem_annulusUnion (w := listD Θ n / 8)
    (mem_annulusUnion_of_mem_listRevealSet (fst_mem_listRevealSet_of_mem_listBits he))
  have hΦ : IsCoordinateLift ω₀ 0 (chosenLift ω₀) := by
    simpa only [overwrite_restrict] using (hH.good.lifts fun b => ω₀ b).2
  have hBD : Γ.B ≤ listD Θ n / 8 := by
    have := hH.loc_le
    omega
  have h := norm_sub_le_length_mul_of_walk (fun a b hab haV ha => hreg.lift_drop _ hΦ y
    (mem_latticeCube_of_mem_listStarts hH.valid hH.scale hy) r hr1 hr2 a b hab haV
    (hband (latticeCube_mono hBD ha))) (w.mapLe hle) hV.1 (center_mem_latticeCube _ 0)
    (by omega : 0 + (w.mapLe hle).length ≤ Γ.B + 1)
  have hne : (w.mapLe hle).length ≠ 0 := fun h0 =>
    add_unitVec_ne_self e.1 e.2 ((w.mapLe hle).eq_of_length_eq_zero h0).symm
  by_cases hM : 0 ≤ Creg * Real.log (listD Θ n) ^ k
  · exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hM)
  · have : ((w.mapLe hle).length : ℝ) * (Creg * Real.log (listD Θ n) ^ k) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (not_le.1 hM)
    linarith [norm_nonneg (chosenLift ω₀ e.1 - chosenLift ω₀ (e.1 + unitVec e.2))]

theorem listSetup_tangent (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {G Creg C : ℝ} {k : ℕ}
    (hreg : RegularAt (listD Θ n) ℓ.o ω₀ Creg k)
    (hG : ∀ X ∈ closedBall Θ.X₀ Θ.ρ, ∀ Y ∈ closedBall Θ.X₀ Θ.ρ,
      ‖gradient Pt X - gradient Pt Y‖ ≤ G * ‖X - Y‖)
    (hC : Θ.Ctan * scale d n ^ (1 - Θ.γ) +
      G * (d * (listD Θ n : ℝ) ^ 2) * (Γ.B * (Creg * Real.log (listD Θ n) ^ k)) ≤
        C * scale d n ^ (1 - Θ.γ)) :
    ∀ e ∈ listBits Γ Θ n ℓ ω₀,
      |bondDiff (tangentSolution ω₀ Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n)) e -
        ⟪listTangentSlope Γ Θ n ℓ.o, chosenLift ω₀ e.1 - chosenLift ω₀ (e.1 + unitVec e.2)⟫| ≤
          C * scale d n ^ (1 - Θ.γ) := by
  intro e he
  classical
  have h1 := hH.good.tangent e he
  have he1 : e.1 ∈ siteCubeAt ℓ.o (listD Θ n ^ 2) :=
    (Finset.mem_filter.1 (fst_mem_listRevealSet_of_mem_listBits he)).1
  have h2 := norm_tangent_sub_le hH hG he1
  have h3 := norm_chosenLift_sub_le hH hreg he
  have h4 := abs_real_inner_le_norm
    (scale d n • gradient Pt ((scale d n)⁻¹ • toEuclidean e.1) - listTangentSlope Γ Θ n ℓ.o)
    (chosenLift ω₀ e.1 - chosenLift ω₀ (e.1 + unitVec e.2))
  have h5 : 0 ≤ G * (d * (listD Θ n : ℝ) ^ 2) :=
    mul_nonneg (zero_le_of_lipschitz hH hG) (by positivity)
  have h6 := mul_le_mul h2 h3 (norm_nonneg _) h5
  calc _ = |(bondDiff (tangentSolution ω₀ Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n)) e -
        ⟪scale d n • gradient Pt ((scale d n)⁻¹ • toEuclidean e.1),
          chosenLift ω₀ e.1 - chosenLift ω₀ (e.1 + unitVec e.2)⟫) +
        ⟪scale d n • gradient Pt ((scale d n)⁻¹ • toEuclidean e.1) - listTangentSlope Γ Θ n ℓ.o,
          chosenLift ω₀ e.1 - chosenLift ω₀ (e.1 + unitVec e.2)⟫| := by
        rw [inner_sub_left]
        ring_nf
    _ ≤ _ + _ := abs_add_le _ _
    _ ≤ Θ.Ctan * scale d n ^ (1 - Θ.γ) +
        G * (d * (listD Θ n : ℝ) ^ 2) * (Γ.B * (Creg * Real.log (listD Θ n) ^ k)) :=
        add_le_add h1 (h4.trans h6)
    _ ≤ _ := hC

/-- The gradient of the paraboloid `P_t` is bounded and Lipschitz on `B̄_ρ(X₀)`. -/
theorem exists_gradient_paraboloid_le {P : Space d → ℝ} (hP : IsHarmonicQuadratic P) (κ : ℝ)
    (X₀ : Space d) (ρ t : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ (∀ X ∈ closedBall X₀ ρ, ‖gradient (paraboloid κ X₀ ρ P t) X‖ ≤ G) ∧
      ∀ X ∈ closedBall X₀ ρ, ∀ Y ∈ closedBall X₀ ρ,
        ‖gradient (paraboloid κ X₀ ρ P t) X - gradient (paraboloid κ X₀ ρ P t) Y‖ ≤
          G * ‖X - Y‖ := by
  obtain ⟨-, c, ℓ, b, -, hQ⟩ := hP
  have hPf : P = fun X => c + ℓ X + b X X / 2 := funext hQ
  have hP2 : ContDiff ℝ 2 P := by
    rw [hPf]
    fun_prop
  have hc : ContDiff ℝ 2 (paraboloid κ X₀ ρ P t) :=
    hP2.add ((contDiff_const.mul (contDiff_const.sub
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).div_const _)
  obtain ⟨B, hB0, hB1, hB2⟩ := exists_norm_fderiv_le_and_sub_le hc X₀ ρ
  refine ⟨B, hB0, fun X hX => ?_, fun X hX Y hY => ?_⟩
  · rw [gradient, LinearIsometryEquiv.norm_map]
    exact hB1 X hX
  · rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hB2 X hX Y hY

end SandpileBall
