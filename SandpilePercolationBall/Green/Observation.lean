import SandpilePercolationBall.Lifts.LiftBallSup
import SandpilePercolationBall.Percolation.DarioGu
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The observation operator

Section 4.3 of the proof ("Seeing one or two changes") observes functions on an observation ball
`B_{l/10}(o)` of the infinite cluster `V`. Write `S = V ∩ B_{l/10}(o)` for its occupied sites and
`A` for a space of functions on the sites (the space `A_{d+3}` of functions harmonic on `V` with
growth `O(s^{d+3})`). The observation `O h` of a function `h` restricts `h` to `S` and projects
it, in `ℓ²(S)`, off the restrictions to `S` of the functions of `A`:
`O h = h|_S - π (h|_S)`, with `π` the orthogonal projection onto `{a|_S : a ∈ A}`.

It is linear and vanishes on `A`. Since `O h = O (h - a)` for `a ∈ A` and orthogonal projections
do not increase norms, `‖O h‖ ≤ ‖(h - a)|_S‖` for every `a ∈ A`. The output norm is
`((l/10)^{-d} ∑_{x ∈ S} |O h(x)|²)^{1/2}`; as `S` has at most `(2 l/10 + 3)^d ≤ (5 l/10)^d`
sites for `l ≥ 10`, it is at most `5^d sup_S |h - a|` for every `a ∈ A`.

For the counting lemma of Section 4.2 the observation is also written as a vector with a fixed
number of coordinates: the cube `latticeCube o N ⊇ S`, `N = ⌈l/10⌉`, has `(2N+1)^d` sites, and the
vector carries the residual at the sites of `S` and zero at the other sites of the cube. Its
Euclidean norm is `‖O h‖`.

## Main definitions

* `obsRestrict S`: the restriction `h ↦ h|_S` to `ℓ²(S)`.
* `observe S A`: the observation residual `O`, a linear map to `ℓ²(S)`.
* `obsNorm l S A h`: the output norm `((l/10)^{-d} ∑_{x ∈ S} |O h(x)|²)^{1/2}`.
* `boxSite o N`, `boxSiteFin o N`: the sites of `latticeCube o N`, indexed by `{0, …, 2N}^d` and
  by `Fin ((2N+1)^d)`.
* `obsVec o N S A`: the observation as a vector indexed by `Fin ((2N+1)^d)`.

## Main statements

* `observe_eq_zero_of_mem`, `norm_observe_le`, `norm_observe_le_sub`: `O` vanishes on `A`, does
  not increase norms, and `‖O h‖ ≤ ‖(h - a)|_S‖` for `a ∈ A`.
* `obsNorm_clusterBall_le`: on an observation ball, `obsNorm ≤ 5^d N_{l/10}(h - a)` for `a ∈ A`.
* `sum_obsVec_sq`, `obsNorm_eq_sqrt_sum_obsVec`: the norm of the fixed-size vector.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### The observation residual -/

section Observe

variable (S : Finset (Site d)) (A : Submodule ℝ (Site d → ℝ))

/-- The restriction `h ↦ h|_S` of functions on the sites to `ℓ²(S)`. -/
noncomputable def obsRestrict : (Site d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun h := WithLp.toLp 2 fun x : S => h x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restrictions to `S` of the functions of `A`, a subspace of `ℓ²(S)`. -/
noncomputable def obsRange : Submodule ℝ (EuclideanSpace ℝ S) :=
  A.map (obsRestrict S)

/-- **The observation residual.** The orthogonal projection, in `ℓ²(S)`, of the restriction
`h|_S` off the restrictions to `S` of the functions of `A`. -/
noncomputable def observe : (Site d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S :=
  (obsRange S A)ᗮ.starProjection.toLinearMap ∘ₗ obsRestrict S

variable {S A}

@[simp]
theorem obsRestrict_apply (h : Site d → ℝ) (x : S) : obsRestrict S h x = h x :=
  rfl

theorem observe_apply (h : Site d → ℝ) :
    observe S A h = (obsRange S A)ᗮ.starProjection (obsRestrict S h) :=
  rfl

/-- The residual is the restriction minus its orthogonal projection onto the restrictions of the
functions of `A`. -/
theorem observe_eq_sub (h : Site d → ℝ) :
    observe S A h = obsRestrict S h - (obsRange S A).starProjection (obsRestrict S h) :=
  Submodule.starProjection_orthogonal_val _

/-- The observation vanishes on `A`. -/
theorem observe_eq_zero_of_mem {a : Site d → ℝ} (ha : a ∈ A) : observe S A a = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.mem_map_of_mem ha)

theorem observe_sub_of_mem {a : Site d → ℝ} (ha : a ∈ A) (h : Site d → ℝ) :
    observe S A (h - a) = observe S A h := by
  rw [map_sub, observe_eq_zero_of_mem ha, sub_zero]

/-- The observation does not increase the norm of `ℓ²(S)`. -/
theorem norm_observe_le (h : Site d → ℝ) : ‖observe S A h‖ ≤ ‖obsRestrict S h‖ :=
  Submodule.norm_starProjection_apply_le _ _

/-- **Best approximation.** `‖O h‖ ≤ ‖(h - a)|_S‖` for every `a ∈ A`. -/
theorem norm_observe_le_sub {a : Site d → ℝ} (ha : a ∈ A) (h : Site d → ℝ) :
    ‖observe S A h‖ ≤ ‖obsRestrict S (h - a)‖ := by
  rw [← observe_sub_of_mem ha h]
  exact norm_observe_le _

/-- The restriction of a function bounded by `M` on `S` has norm at most `√#S · M`. -/
theorem norm_obsRestrict_le {h : Site d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ x ∈ S, |h x| ≤ M) : ‖obsRestrict S h‖ ≤ √(S.card : ℝ) * M := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hM, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ x : S, ‖obsRestrict S h x‖ ^ 2 ≤ ∑ _x : S, M ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        rw [obsRestrict_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hh x x.2) 2
    _ = (S.card : ℝ) * M ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]

end Observe

/-! ### The output norm -/

section ObsNorm

/-- **The output norm** `((l/10)^{-d} ∑_{x ∈ S} |O h(x)|²)^{1/2}` of the observation on the
occupied sites `S` of an observation ball of radius `l/10`. -/
noncomputable def obsNorm (l : ℝ) (S : Finset (Site d)) (A : Submodule ℝ (Site d → ℝ))
    (h : Site d → ℝ) : ℝ :=
  √((l / 10) ^ (-(d : ℝ)) * ∑ x : S, observe S A h x ^ 2)

variable {l : ℝ} {S : Finset (Site d)} {A : Submodule ℝ (Site d → ℝ)}

theorem sqrt_sum_observe_sq (h : Site d → ℝ) :
    √(∑ x : S, observe S A h x ^ 2) = ‖observe S A h‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

theorem obsNorm_eq (h : Site d → ℝ) :
    obsNorm l S A h = √((l / 10) ^ (-(d : ℝ))) * ‖observe S A h‖ := by
  rw [obsNorm, Real.sqrt_mul' _ (sum_nonneg fun x _ => sq_nonneg _), sqrt_sum_observe_sq]

theorem obsNorm_nonneg (h : Site d → ℝ) : 0 ≤ obsNorm l S A h :=
  Real.sqrt_nonneg _

theorem obsNorm_sub_of_mem {a : Site d → ℝ} (ha : a ∈ A) (h : Site d → ℝ) :
    obsNorm l S A (h - a) = obsNorm l S A h := by
  rw [obsNorm_eq, obsNorm_eq, observe_sub_of_mem ha]

theorem obsNorm_add_le (h h' : Site d → ℝ) :
    obsNorm l S A (h + h') ≤ obsNorm l S A h + obsNorm l S A h' := by
  rw [obsNorm_eq, obsNorm_eq, obsNorm_eq, map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem obsNorm_smul (c : ℝ) (h : Site d → ℝ) :
    obsNorm l S A (c • h) = |c| * obsNorm l S A h := by
  rw [obsNorm_eq, obsNorm_eq, map_smul, norm_smul, Real.norm_eq_abs]
  ring

/-- **The output norm is at most the distance to `A`.** If `|h - a| ≤ M` on `S` for some
`a ∈ A`, then the output norm is at most `((l/10)^{-d} #S)^{1/2} M`. -/
theorem obsNorm_le_of_forall_abs_le {a h : Site d → ℝ} (ha : a ∈ A) {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ x ∈ S, |h x - a x| ≤ M) :
    obsNorm l S A h ≤ √((l / 10) ^ (-(d : ℝ)) * S.card) * M := by
  rw [obsNorm_eq, Real.sqrt_mul' _ (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_observe_le_sub ha h).trans (norm_obsRestrict_le hM hh))
    (Real.sqrt_nonneg _)

/-- **The output norm on an observation ball.** On the occupied sites `V ∩ B_{l/10}(o)`,
`l ≥ 10`, the output norm is at most `5^d N_{l/10}(h - a)` for every `a ∈ A`. -/
theorem obsNorm_clusterBall_le {ω : Config d} {o : Site d} (hl : 10 ≤ l) {a : Site d → ℝ}
    (ha : a ∈ A) (h : Site d → ℝ) :
    obsNorm l (clusterBall ω o (l / 10)) A h ≤ 5 ^ d * ballSup ω o (l / 10) (h - a) := by
  have hr : 1 ≤ l / 10 := by linarith
  have hr0 : 0 < l / 10 := by linarith
  refine (obsNorm_le_of_forall_abs_le ha ballSup_nonneg
    fun x hx => abs_le_ballSup (h := h - a) hx).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ ballSup_nonneg
  have h₁ : (l / 10) ^ (-(d : ℝ)) * (clusterBall ω o (l / 10)).card ≤ 5 ^ d := by
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hr0 d)]
    calc ((clusterBall ω o (l / 10)).card : ℝ) ≤ (2 * (l / 10) + 3) ^ d :=
          card_clusterBall_le o hr0.le
      _ ≤ (5 * (l / 10)) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
      _ = (l / 10) ^ d * 5 ^ d := by rw [mul_pow, mul_comm]
  have h₂ : (1 : ℝ) ≤ 5 ^ d := one_le_pow₀ (by norm_num)
  calc √((l / 10) ^ (-(d : ℝ)) * (clusterBall ω o (l / 10)).card) ≤ √(5 ^ d) :=
        Real.sqrt_le_sqrt h₁
    _ ≤ 5 ^ d := Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ h₂ two_ne_zero⟩

end ObsNorm

/-! ### The observation as a vector of fixed size -/

section Box

/-- The site `o + k - N` of the cube `latticeCube o N`, for an index `k ∈ {0, …, 2N}^d`. -/
def boxSite (o : Site d) (N : ℕ) (k : Fin d → Fin (2 * N + 1)) : Site d :=
  fun i => o i + (k i : ℤ) - N

theorem boxSite_injective (o : Site d) (N : ℕ) : Function.Injective (boxSite o N) := by
  intro k k' hk
  funext i
  have := congrFun hk i
  simp only [boxSite] at this
  exact Fin.ext (by omega)

theorem boxSite_mem_latticeCube (o : Site d) (N : ℕ) (k : Fin d → Fin (2 * N + 1)) :
    boxSite o N k ∈ latticeCube o N := by
  intro i
  have := (k i).isLt
  simp only [boxSite]
  rw [abs_le]
  constructor <;> omega

theorem exists_boxSite_eq {o x : Site d} {N : ℕ} (hx : x ∈ latticeCube o N) :
    ∃ k, boxSite o N k = x := by
  have hb : ∀ i, -(N : ℤ) ≤ x i - o i ∧ x i - o i ≤ N := fun i => abs_le.1 (hx i)
  refine ⟨fun i => ⟨(x i - o i + N).toNat, ?_⟩, ?_⟩
  · have := hb i
    omega
  · funext i
    have := hb i
    simp only [boxSite]
    omega

/-- The sites of the cube `latticeCube o N` in a fixed order, indexed by `Fin ((2N+1)^d)`. -/
def boxSiteFin (o : Site d) (N : ℕ) (k : Fin ((2 * N + 1) ^ d)) : Site d :=
  boxSite o N (finFunctionFinEquiv.symm k)

theorem boxSiteFin_injective (o : Site d) (N : ℕ) : Function.Injective (boxSiteFin o N) :=
  (boxSite_injective o N).comp finFunctionFinEquiv.symm.injective

theorem exists_boxSiteFin_eq {o x : Site d} {N : ℕ} (hx : x ∈ latticeCube o N) :
    ∃ k, boxSiteFin o N k = x := by
  obtain ⟨k, hk⟩ := exists_boxSite_eq hx
  exact ⟨finFunctionFinEquiv k, by rw [boxSiteFin, Equiv.symm_apply_apply, hk]⟩

/-- The sites at distance less than `r` from `o` lie in the cube `latticeCube o ⌈r⌉`. -/
theorem coe_clusterBall_subset_latticeCube (ω : Config d) (o : Site d) (r : ℝ) :
    (clusterBall ω o r : Set (Site d)) ⊆ latticeCube o ⌈r⌉₊ := by
  intro x hx i
  have hxo := (mem_clusterBall.1 (Finset.mem_coe.1 hx)).2
  have h₁ := PiLp.dist_apply_le (toEuclidean x) (toEuclidean o) i
  have h₂ : dist (toEuclidean x i) (toEuclidean o i) = |((x i - o i : ℤ) : ℝ)| := by
    simp [Real.dist_eq]
  have h₃ : |((x i - o i : ℤ) : ℝ)| ≤ ⌈r⌉₊ := by
    have := Nat.le_ceil r
    linarith
  exact_mod_cast h₃

variable {S : Finset (Site d)} {A : Submodule ℝ (Site d → ℝ)}

/-- **The observation as a vector of fixed size.** Indexed by the `(2N+1)^d` sites of
`latticeCube o N` in a fixed order: the residual `O h` at the sites of `S`, zero at the other
sites. -/
noncomputable def obsVec (o : Site d) (N : ℕ) (S : Finset (Site d))
    (A : Submodule ℝ (Site d → ℝ)) : (Site d → ℝ) →ₗ[ℝ] (Fin ((2 * N + 1) ^ d) → ℝ) where
  toFun h k := if hk : boxSiteFin o N k ∈ S then observe S A h ⟨_, hk⟩ else 0
  map_add' h h' := by
    funext k
    simp only [map_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c h := by
    funext k
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem obsVec_apply (o : Site d) (N : ℕ) (h : Site d → ℝ) (k : Fin ((2 * N + 1) ^ d)) :
    obsVec o N S A h k = if hk : boxSiteFin o N k ∈ S then observe S A h ⟨_, hk⟩ else 0 :=
  rfl

/-- If `S ⊆ latticeCube o N`, the vector has the Euclidean norm of the residual. -/
theorem sum_obsVec_sq {o : Site d} {N : ℕ} (hS : (S : Set (Site d)) ⊆ latticeCube o N)
    (h : Site d → ℝ) : ∑ k, obsVec o N S A h k ^ 2 = ‖observe S A h‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hmem : ∀ k, obsVec o N S A h k ^ 2 ≠ 0 → boxSiteFin o N k ∈ S := by
    intro k hk
    by_contra hkS
    simp only [obsVec_apply, hkS, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, not_true_eq_false] at hk
  refine sum_bij_ne_zero (fun k _ hk => ⟨boxSiteFin o N k, hmem k hk⟩)
    (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro k₁ _ _ k₂ _ _ hk
    exact boxSiteFin_injective o N (congrArg Subtype.val hk)
  · intro x _ hx
    obtain ⟨k, hk⟩ := exists_boxSiteFin_eq (hS x.2)
    have hkS : boxSiteFin o N k ∈ S := hk ▸ x.2
    have hkx : (⟨boxSiteFin o N k, hkS⟩ : S) = x := Subtype.ext hk
    refine ⟨k, mem_univ _, ?_, Subtype.ext hk⟩
    simp only [obsVec_apply, hkS, ↓reduceDIte, hkx]
    exact hx
  · intro k _ hk
    simp only [obsVec_apply, hmem k hk, ↓reduceDIte]

/-- The output norm in terms of the vector of fixed size, when `S ⊆ latticeCube o N`. -/
theorem obsNorm_eq_sqrt_sum_obsVec {l : ℝ} {o : Site d} {N : ℕ}
    (hS : (S : Set (Site d)) ⊆ latticeCube o N) (h : Site d → ℝ) :
    obsNorm l S A h = √((l / 10) ^ (-(d : ℝ))) * √(∑ k, obsVec o N S A h k ^ 2) := by
  rw [obsNorm_eq, sum_obsVec_sq hS, Real.sqrt_sq (norm_nonneg _)]

/-- A comparison of output norms at the same `l > 0` is a comparison of the Euclidean norms of
the vectors of fixed size. -/
theorem sqrt_sum_obsVec_sq_le {l K : ℝ} (hl : 0 < l) {o o' : Site d} {N : ℕ}
    {S' : Finset (Site d)} {A' : Submodule ℝ (Site d → ℝ)}
    (hS : (S : Set (Site d)) ⊆ latticeCube o N) (hS' : (S' : Set (Site d)) ⊆ latticeCube o' N)
    {h h' : Site d → ℝ} (hle : obsNorm l S' A' h' ≤ K * obsNorm l S A h) :
    √(∑ k, obsVec o' N S' A' h' k ^ 2) ≤ K * √(∑ k, obsVec o N S A h k ^ 2) := by
  rw [obsNorm_eq_sqrt_sum_obsVec hS', obsNorm_eq_sqrt_sum_obsVec hS, mul_left_comm] at hle
  exact le_of_mul_le_mul_left hle
    (Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by linarith) _))

end Box

end SandpileBall
