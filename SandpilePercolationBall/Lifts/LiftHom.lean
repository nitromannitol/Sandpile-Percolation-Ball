import SandpilePercolationBall.Lifts.LiftPolynomial
import SandpilePercolationBall.Lifts.LiftBallSup

/-!
# Lifts of homogeneous harmonic polynomials

Fix a center `z` and a threshold `T₀`. A *lift* of the homogeneous harmonic polynomials of degree
`k` (Section 2.1 of the proof, paragraph "Lifts") is a linear map `L` from `homHarmonicPolys d k`
to functions on the sites such that every `L P` is harmonic on the infinite cluster `V` and, at
every scale `s ≥ T₀`, `|L P(x) - P(x - z)| ≤ C ‖P‖ s^{k - δ}` on `V ∩ B_s(z)` (`IsHomLift`).

Given lifts `L k` in every degree `k ≤ j`, a harmonic polynomial `P` of degree at most `j` is
lifted by lifting its homogeneous components, `liftOf L j P = ∑_{k ≤ j} L_k P_k`. Its error at
scale `s` is at most `C ∑_k ‖P_k‖ s^{k - δ}` (`abs_liftOf_sub_le`).

Lifts are first constructed polynomial by polynomial; `exists_isHomLift_of_forall_exists`
assembles them into a linear map by lifting a basis, with a constant depending only on `d` and
`k` (through the fixed basis and the equivalence of norms in finite dimension). In degree zero the
constants lift themselves (`isHomLift_constLift`).

## Main definitions

* `IsHomLift ω z T₀ C δ k L`: `L` lifts the homogeneous harmonic polynomials of degree `k`.
* `liftOf L j`: the induced lift of `harmonicPolys d j`.
* `constLift d`: the lift of the constants.
-/

open InnerProductSpace Set Metric Module

namespace SandpileBall

variable {d j k : ℕ} {ω : Config d} {z x : Site d} {T₀ C δ s : ℝ}

/-- `L` lifts the homogeneous harmonic polynomials of degree `k` at the center `z` beyond the
scale `T₀`, with constant `C` and exponent `δ`: every `L P` is harmonic on the infinite cluster,
and `|L P(x) - P(x - z)| ≤ C ‖P‖ s^{k - δ}` on `V ∩ B_s(z)` for every `s ≥ T₀`. -/
structure IsHomLift (ω : Config d) (z : Site d) (T₀ C δ : ℝ) (k : ℕ)
    (L : homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)) : Prop where
  laplacian_eq_zero : ∀ P, ∀ x ∈ infiniteCluster ω, laplacian ω (L P) x = 0
  abs_sub_le : ∀ P, ∀ s, T₀ ≤ s → ∀ x ∈ clusterBall ω z s,
    |L P x - (P : Space d → ℝ) (toEuclidean x - toEuclidean z)| ≤
      C * polyNorm (P : Space d → ℝ) * s ^ ((k : ℝ) - δ)

theorem IsHomLift.mono {L : homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}
    (hL : IsHomLift ω z T₀ C δ k L) {C' T₀' : ℝ} (hC : C ≤ C') (hT : T₀ ≤ T₀') :
    IsHomLift ω z T₀' C' δ k L where
  laplacian_eq_zero := hL.laplacian_eq_zero
  abs_sub_le P s hs x hx := by
    have hs0 : 0 ≤ s := dist_nonneg.trans (mem_clusterBall.1 hx).2.le
    refine (hL.abs_sub_le P s (hT.trans hs) x hx).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (polyNorm_nonneg _))
      (Real.rpow_nonneg hs0 _)

/-! ### Lifts of harmonic polynomials of bounded degree -/

/-- The lift of the harmonic polynomials of degree at most `j` induced by lifts `L k` of the
homogeneous ones: `liftOf L j P = ∑_{k ≤ j} L_k P_k`. -/
noncomputable def liftOf (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)) (j : ℕ) :
    harmonicPolys d j →ₗ[ℝ] (Site d → ℝ) :=
  ∑ k ∈ Finset.range (j + 1), (L k).comp (homComponentLinearMap d j k)

variable {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}

theorem liftOf_apply (P : harmonicPolys d j) (x : Site d) :
    liftOf L j P x = ∑ k ∈ Finset.range (j + 1), L k (homComponentLinearMap d j k P) x := by
  simp [liftOf, LinearMap.sum_apply, Finset.sum_apply]

/-- The lifts are harmonic on the infinite cluster. -/
theorem laplacian_liftOf (hL : ∀ k ≤ j, IsHomLift ω z T₀ C δ k (L k)) (P : harmonicPolys d j)
    (hx : x ∈ infiniteCluster ω) : laplacian ω (liftOf L j P) x = 0 := by
  have h : liftOf L j P = fun y => ∑ k ∈ Finset.range (j + 1),
      L k (homComponentLinearMap d j k P) y := funext fun y => liftOf_apply P y
  rw [h, laplacian_finset_sum_apply]
  exact Finset.sum_eq_zero fun k hk =>
    (hL k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).laplacian_eq_zero _ x hx

/-- **Error of the lift.** `|liftOf L j P(x) - P(x - z)| ≤ C ∑_k ‖P_k‖ s^{k - δ}` on
`V ∩ B_s(z)` for `s ≥ T₀`. -/
theorem abs_liftOf_sub_le (hL : ∀ k ≤ j, IsHomLift ω z T₀ C δ k (L k)) (P : harmonicPolys d j)
    (hs : T₀ ≤ s) (hx : x ∈ clusterBall ω z s) :
    |liftOf L j P x - (P : Space d → ℝ) (toEuclidean x - toEuclidean z)| ≤
      C * ∑ k ∈ Finset.range (j + 1),
        polyNorm (homComponent k (P : Space d → ℝ)) * s ^ ((k : ℝ) - δ) := by
  rw [liftOf_apply, eq_sum_homComponent P.2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [← mul_assoc]
  exact (hL k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).abs_sub_le _ s hs x hx

/-- **Size of the lift.** For `s ≥ max T₀ 1` and `0 ≤ δ`,
`|liftOf L j P(x)| ≤ (1 + C) ∑_k ‖P_k‖ s^k` on `V ∩ B_s(z)`. -/
theorem abs_liftOf_le (hL : ∀ k ≤ j, IsHomLift ω z T₀ C δ k (L k)) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (P : harmonicPolys d j) (hs : T₀ ≤ s) (hs1 : 1 ≤ s) (hx : x ∈ clusterBall ω z s) :
    |liftOf L j P x| ≤ (1 + C) *
      ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k (P : Space d → ℝ)) * s ^ k := by
  have hxz : ‖toEuclidean x - toEuclidean z‖ ≤ s := by
    rw [← dist_eq_norm]
    exact (mem_clusterBall.1 hx).2.le
  have h₁ := abs_liftOf_sub_le hL P hs hx
  have h₂ := abs_le_sum_polyNorm_mul_pow P.2 (toEuclidean x - toEuclidean z)
  have h₃ : ∀ k ∈ Finset.range (j + 1), polyNorm (homComponent k (P : Space d → ℝ)) *
      s ^ ((k : ℝ) - δ) ≤ polyNorm (homComponent k (P : Space d → ℝ)) * s ^ k := fun k _ => by
    refine mul_le_mul_of_nonneg_left ?_ (polyNorm_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have h₄ : ∀ k ∈ Finset.range (j + 1), polyNorm (homComponent k (P : Space d → ℝ)) *
      ‖toEuclidean x - toEuclidean z‖ ^ k ≤ polyNorm (homComponent k (P : Space d → ℝ)) * s ^ k :=
    fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxz k)
      (polyNorm_nonneg _)
  calc |liftOf L j P x|
      ≤ |liftOf L j P x - (P : Space d → ℝ) (toEuclidean x - toEuclidean z)| +
          |(P : Space d → ℝ) (toEuclidean x - toEuclidean z)| := by
        have := abs_add_le (liftOf L j P x - (P : Space d → ℝ) (toEuclidean x - toEuclidean z))
          ((P : Space d → ℝ) (toEuclidean x - toEuclidean z))
        rwa [sub_add_cancel] at this
    _ ≤ C * ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k (P : Space d → ℝ)) * s ^ k +
          ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k (P : Space d → ℝ)) * s ^ k :=
        add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h₃) hC))
          (h₂.trans (Finset.sum_le_sum h₄))
    _ = _ := by ring

/-- On a homogeneous polynomial of degree `k ≤ j`, `liftOf L j` is `L k`. -/
theorem liftOf_of_mem_homHarmonicPolys (P : harmonicPolys d j)
    (hP : (P : Space d → ℝ) ∈ homHarmonicPolys d k) (hkj : k ≤ j) :
    liftOf L j P = L k ⟨P, hP⟩ := by
  funext x
  have hk : homComponentLinearMap d j k P = ⟨P, hP⟩ :=
    Subtype.ext (by simpa using homComponent_self_of_mem_homHarmonicPolys hP)
  rw [liftOf_apply, Finset.sum_eq_single k]
  · rw [hk]
  · intro l _ hlk
    have h : homComponentLinearMap d j l P = 0 :=
      Subtype.ext (by simp [homComponent_of_mem_homHarmonicPolys hP, hlk])
    simp [h]
  · intro hk
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hkj)) hk

/-! ### Linear lifts from individual lifts -/

/-- **Linear lifts from individual lifts.** There is a constant `Cb`, depending only on `d` and
`k`, with the following property. If every homogeneous harmonic polynomial `P` of degree `k` has a
lift `F`, harmonic on the infinite cluster with `|F(x) - P(x - z)| ≤ A ‖P‖ s^{k - δ}` on
`V ∩ B_s(z)` for `s ≥ T₀`, then there is a linear lift with constant `Cb A`. It is obtained by
lifting a fixed basis; the coordinates in this basis are bounded by multiples of `‖P‖`. -/
theorem exists_isHomLift_of_forall_exists (d k : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (ω : Config d) (z : Site d) (T₀ A δ : ℝ), 0 ≤ A →
      (∀ P ∈ homHarmonicPolys d k, ∃ F : Site d → ℝ,
        (∀ x ∈ infiniteCluster ω, laplacian ω F x = 0) ∧
        ∀ s, T₀ ≤ s → ∀ x ∈ clusterBall ω z s,
          |F x - P (toEuclidean x - toEuclidean z)| ≤ A * polyNorm P * s ^ ((k : ℝ) - δ)) →
      ∃ L : homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ), IsHomLift ω z T₀ (Cb * A) δ k L := by
  set b := Module.finBasis ℝ (homHarmonicPolys d k)
  choose Cc hCc0 hCc using fun i => exists_abs_le_polyNorm (b.coord i)
  refine ⟨∑ i, Cc i * polyNorm (b i : Space d → ℝ),
    Finset.sum_nonneg fun i _ => mul_nonneg (hCc0 i) (polyNorm_nonneg _), ?_⟩
  intro ω z T₀ A δ hA hF
  choose F hFh hFe using fun i => hF (b i) (b i).2
  refine ⟨b.constr ℝ F, ?_, ?_⟩
  · intro P x hx
    have h : b.constr ℝ F P = fun y => ∑ i, b.equivFun P i * F i y := by
      funext y
      simp [Basis.constr_apply_fintype, Finset.sum_apply, smul_eq_mul]
    rw [h, laplacian_finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [laplacian_const_mul_apply, hFh i x hx, mul_zero]
  · intro P s hs x hx
    have hP : (P : Space d → ℝ) = ∑ i, b.equivFun P i • (b i : Space d → ℝ) := by
      have h₁ := congrArg Subtype.val (b.sum_equivFun P)
      rw [Submodule.coe_sum] at h₁
      simp only [Submodule.coe_smul] at h₁
      exact h₁.symm
    have h : b.constr ℝ F P x - (P : Space d → ℝ) (toEuclidean x - toEuclidean z) =
        ∑ i, b.equivFun P i *
          (F i x - (b i : Space d → ℝ) (toEuclidean x - toEuclidean z)) := by
      rw [hP]
      simp [Basis.constr_apply_fintype, Finset.sum_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib]
    have hcoord : ∀ i, |b.equivFun P i| ≤ Cc i * polyNorm (P : Space d → ℝ) := fun i => by
      simpa [Basis.coord_apply, Basis.equivFun_apply] using hCc i P
    have hs0 : 0 ≤ s ^ ((k : ℝ) - δ) := Real.rpow_nonneg (by
      exact (dist_nonneg.trans (mem_clusterBall.1 hx).2.le)) _
    rw [h]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |b.equivFun P i *
          (F i x - (b i : Space d → ℝ) (toEuclidean x - toEuclidean z))|
        ≤ ∑ i, Cc i * polyNorm (P : Space d → ℝ) *
            (A * polyNorm (b i : Space d → ℝ) * s ^ ((k : ℝ) - δ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hcoord i) (hFe i s hs x hx) (abs_nonneg _)
            (mul_nonneg (hCc0 i) (polyNorm_nonneg _))
      _ = (∑ i, Cc i * polyNorm (b i : Space d → ℝ)) * A * polyNorm (P : Space d → ℝ) *
            s ^ ((k : ℝ) - δ) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Degree zero -/

/-- The lift of the constants: a homogeneous polynomial of degree zero is a constant, lifted to
the same constant on the sites. -/
noncomputable def constLift (d : ℕ) : homHarmonicPolys d 0 →ₗ[ℝ] (Site d → ℝ) where
  toFun P := fun _ => (P : Space d → ℝ) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The constants lift exactly. -/
theorem isHomLift_constLift (ω : Config d) (z : Site d) (T₀ C δ : ℝ) (hC : 0 ≤ C) :
    IsHomLift ω z T₀ C δ 0 (constLift d) where
  laplacian_eq_zero P x _ := laplacian_const ω _ x
  abs_sub_le P s _ x hx := by
    have h : (P : Space d → ℝ) (toEuclidean x - toEuclidean z) = (P : Space d → ℝ) 0 := by
      have := P.2.2 0 (toEuclidean x - toEuclidean z)
      simpa using this.symm
    have hs : 0 ≤ s := dist_nonneg.trans (mem_clusterBall.1 hx).2.le
    simp only [constLift, LinearMap.coe_mk, AddHom.coe_mk, h, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hC (polyNorm_nonneg _)) (Real.rpow_nonneg hs _)

end SandpileBall
