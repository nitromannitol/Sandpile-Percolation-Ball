import SandpilePercolationBall.Zd.Depth

/-!
# The sandpile on `ℤ^d`: Lemma 9.7 (minimum over one transverse coordinate)

Let `u_n` be the odometer function of `n δ_0` on `ℤ^d`, `d ≥ 2`, and let `U` be a subsequential
limit of the rescaled odometer functions along a strictly increasing sequence `N`, continuous off
the origin. In depth coordinates, `ũ_n (j, z) = u_n (m_n - j, z)` (`depthOdometer`) and
`Ũ (t, z) = U (r_K - t, z)` (`depthLimit`).

This file proves **Lemma 9.7** under the hypothesis **(9.5)** at `t₀ ∈ (0, r_K)`
(`HasTransverseQuadBound`): for every `t < t₀ / 3` and every `z ∈ ℝ^{d-1}`,
`Ũ(t, z) - (2d - 1) t_+² / 2 ≥ -|z|² / 2`.

The proof follows Steps 1–3 of the paper:
* **Step 1:** for each transverse coordinate `i ≠ 0`, the minimum `û_n` (`minQuadTransverse`) of
  `ũ_n(j, z', k) + C(k + 1, 2)` over `k ≥ |s|`, minus `C(|s| + 1, 2)`, satisfies `0 ≤ û_n ≤ ũ_n`
  and **(9.6)**: `Δ û_n ≤ 2d - 2` wherever `û_n < ũ_n`.
* **Step 2:** `û_n = ũ_n` for `0 ≤ j ≤ p_n = ⌊l_n / 3⌋`, `l_n = ⌊t₀ / h⌋`, for large `n`, by
  Lemma 9.1.
* **Step 3:** iterating the bound `ũ_n(j, z', 0) ≤ ũ_n(j, z', k) + C(|k| + 1, 2)` across the
  transverse coordinates and passing to the limit via (9.2) and Lemma 9.5 yields Lemma 9.7.
-/

open Filter Topology Metric Set

namespace SandpileBall

variable {d : ℕ}

/-! ### Equation (9.5) as a predicate on `Ũ` -/

/-- **Equation (9.5)** at depth `t₀`: for every transverse coordinate `i ≠ 0`, every point `X`
with depth coordinate `X 0 = t₀`, and `0 ≤ s₁ ≤ s₂`,
`Ũ(t₀, z', s₁) - Ũ(t₀, z', s₂) - (s₂² - s₁²) / 2 ≤ t₀² / 8`. -/
def HasTransverseQuadBound (hd : 1 ≤ d) (U : Space d → ℝ) (t₀ : ℝ) : Prop :=
  ∀ i : Fin d, i ≠ ⟨0, hd⟩ → ∀ X : Space d, X ⟨0, hd⟩ = t₀ →
    ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ →
      depthLimit hd U (WithLp.toLp 2 (Function.update X.ofLp i s₁)) -
        depthLimit hd U (WithLp.toLp 2 (Function.update X.ofLp i s₂)) -
        (s₂ ^ 2 - s₁ ^ 2) / 2 ≤ t₀ ^ 2 / 8

/-! ### Step 1: the minimum `û_n` over one transverse coordinate and (9.6) -/

/-- The discrete quadratic-penalized minimum over `k ≥ |x_i|` in coordinate `i`:
`û(j, z', s) = min {v(j, z', k) + C(k + 1, 2) : k ≥ |s|} - C(|s| + 1, 2)`. -/
noncomputable def minQuadTransverse (v : Site d → ℕ) (i : Fin d) (x : Site d) : ℕ :=
  sInf {m : ℕ | ∃ k : ℕ, (x i).natAbs ≤ k ∧
      m = v (Function.update x i (k : ℤ)) + (k + 1).choose 2} -
    ((x i).natAbs + 1).choose 2

private lemma choose_two_mono {a b : ℕ} (h : a ≤ b) : (a + 1).choose 2 ≤ (b + 1).choose 2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : (m.succ + 1).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 :=
      Nat.choose_succ_succ (m + 1) 1
    omega

private lemma choose_two_second_diff (m : ℕ) :
    ((m + 3).choose 2 : ℤ) + ((m + 1).choose 2 : ℤ) - 2 * ((m + 2).choose 2 : ℤ) = 1 := by
  have h1 : (m + 3).choose 2 = (m + 2) + (m + 2).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have h2 : (m + 2).choose 2 = (m + 1) + (m + 1).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

private lemma one_le_second_diff_natAbs_choose_two (s : ℤ) :
    1 ≤ (((s + 1).natAbs + 1).choose 2 : ℤ) + (((s - 1).natAbs + 1).choose 2 : ℤ) -
      2 * ((s.natAbs + 1).choose 2 : ℤ) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, s = -((m + 1 : ℕ) : ℤ) := ⟨(-s - 1).toNat, by omega⟩
    subst hm
    have ha : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hp : (-((m + 1 : ℕ) : ℤ) + 1).natAbs = m := by
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, Int.natAbs_neg,
        Int.natAbs_natCast]
    have hm' : (-((m + 1 : ℕ) : ℤ) - 1).natAbs = m + 2 := by
      rw [show -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg,
        Int.natAbs_natCast]
    rw [ha, hp, hm']
    linarith [choose_two_second_diff m]
  · decide
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, s = ((m + 1 : ℕ) : ℤ) := ⟨(s - 1).toNat, by omega⟩
    subst hm
    have ha : (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := Int.natAbs_natCast (m + 1)
    have hp : (((m + 1 : ℕ) : ℤ) + 1).natAbs = m + 2 := by
      rw [show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    have hm' : (((m + 1 : ℕ) : ℤ) - 1).natAbs = m := by
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [ha, hp, hm']
    linarith [choose_two_second_diff m]

private lemma choose_le_sInf_minQuadSet (v : Site d → ℕ) (i : Fin d) (x : Site d) :
    ((x i).natAbs + 1).choose 2 ≤
      sInf {m : ℕ | ∃ k : ℕ, (x i).natAbs ≤ k ∧
        m = v (Function.update x i (k : ℤ)) + (k + 1).choose 2} := by
  set S : Set ℕ := {m : ℕ | ∃ k : ℕ, (x i).natAbs ≤ k ∧
      m = v (Function.update x i (k : ℤ)) + (k + 1).choose 2}
  have hne : S.Nonempty := ⟨_, (x i).natAbs, le_rfl, rfl⟩
  obtain ⟨k, hk, hmem⟩ := Nat.sInf_mem hne
  rw [hmem]
  exact (choose_two_mono hk).trans (Nat.le_add_left _ _)

/-- Adding `C(|x_i| + 1, 2)` back to `minQuadTransverse` recovers the `sInf` without truncation. -/
lemma minQuadTransverse_add_choose_eq (v : Site d → ℕ) (i : Fin d) (x : Site d) :
    minQuadTransverse v i x + ((x i).natAbs + 1).choose 2 =
      sInf {m : ℕ | ∃ k : ℕ, (x i).natAbs ≤ k ∧
        m = v (Function.update x i (k : ℤ)) + (k + 1).choose 2} :=
  Nat.sub_add_cancel (choose_le_sInf_minQuadSet v i x)

/-- Every `k ≥ |x_i|` is a competitor for `minQuadTransverse`. -/
lemma minQuadTransverse_add_choose_le (v : Site d → ℕ) (i : Fin d) (x : Site d)
    {k : ℕ} (hk : (x i).natAbs ≤ k) :
    minQuadTransverse v i x + ((x i).natAbs + 1).choose 2 ≤
      v (Function.update x i (k : ℤ)) + (k + 1).choose 2 := by
  rw [minQuadTransverse_add_choose_eq]
  exact Nat.sInf_le ⟨k, hk, rfl⟩

/-- The minimum in `minQuadTransverse` is attained by a smallest `k ≥ |x_i|`. -/
lemma exists_smallest_minimizer_minQuadTransverse (v : Site d → ℕ) (i : Fin d) (x : Site d) :
    ∃ k : ℕ, (x i).natAbs ≤ k ∧
      minQuadTransverse v i x + ((x i).natAbs + 1).choose 2 =
        v (Function.update x i (k : ℤ)) + (k + 1).choose 2 ∧
      ∀ k' : ℕ, (x i).natAbs ≤ k' → k' < k →
        minQuadTransverse v i x + ((x i).natAbs + 1).choose 2 <
          v (Function.update x i (k' : ℤ)) + (k' + 1).choose 2 := by
  classical
  set S : Set ℕ := {m : ℕ | ∃ k : ℕ, (x i).natAbs ≤ k ∧
      m = v (Function.update x i (k : ℤ)) + (k + 1).choose 2}
  have hne : S.Nonempty := ⟨_, (x i).natAbs, le_rfl, rfl⟩
  have hex : ∃ k : ℕ, (x i).natAbs ≤ k ∧
      v (Function.update x i (k : ℤ)) + (k + 1).choose 2 = sInf S := by
    obtain ⟨k, hk, hEq⟩ := Nat.sInf_mem hne
    exact ⟨k, hk, hEq.symm⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀ := Nat.find_spec hex
  refine ⟨k₀, hk₀.1, ?_, fun k' hk' hlt => ?_⟩
  · rw [minQuadTransverse_add_choose_eq, hk₀.2]
  · have hle : minQuadTransverse v i x + ((x i).natAbs + 1).choose 2 ≤
        v (Function.update x i (k' : ℤ)) + (k' + 1).choose 2 :=
      minQuadTransverse_add_choose_le v i x hk'
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hspec : (x i).natAbs ≤ k' ∧
        v (Function.update x i (k' : ℤ)) + (k' + 1).choose 2 = sInf S := by
      refine ⟨hk', ?_⟩
      rw [← heq, minQuadTransverse_add_choose_eq]
    exact Nat.find_min hex hlt hspec

section Step1

variable {n : ℕ} {u : Site d → ℕ}

/-- In depth coordinates, `ũ_n` is symmetric in every transverse coordinate `i ≠ 0`. -/
lemma IsOdometer.depthOdometer_update_natAbs (hd : 1 ≤ d) (hu : IsOdometer (allOpen d) 0 n u)
    {i : Fin d} (hi : i ≠ ⟨0, hd⟩) (x : Site d) :
    depthOdometer hd u (Function.update x i ((x i).natAbs : ℤ)) = depthOdometer hd u x := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hi' : i ≠ i₀ := hi
  rcases le_or_gt 0 (x i) with hxi | hxi
  · have habs : ((x i).natAbs : ℤ) = x i := by omega
    rw [habs, Function.update_eq_self]
  · have habs : ((x i).natAbs : ℤ) = -x i := by omega
    have hcomm : reflect i₀ (depthShift hd u) (Function.update x i ((x i).natAbs : ℤ)) =
        reflect i 0 (reflect i₀ (depthShift hd u) x) := by
      funext j
      by_cases hj0 : j = i₀
      · subst hj0
        simp [reflect_apply, hi'.symm]
      · by_cases hji : j = i
        · subst hji
          simp [reflect_apply, hj0, habs]
        · simp [reflect_apply, hj0, hji]
    rw [depthOdometer, depthOdometer, hcomm, hu.apply_reflect_zero i]

/-- `ũ_n` satisfies `Δ ũ_n ≤ 2d - 1` everywhere (in Lean's sign convention,
`-laplacian ≤ 2d - 1`). -/
lemma IsOdometer.neg_laplacian_depthOdometer_le (hd : 1 ≤ d) (hu : IsOdometer (allOpen d) 0 n u)
    (x : Site d) :
    -laplacian (allOpen d) (fun z => (depthOdometer hd u z : ℤ)) x ≤ 2 * d - 1 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have h1 : laplacian (allOpen d) (fun z => (depthOdometer hd u z : ℤ)) x =
      laplacian (allOpen d) (fun z => (u z : ℤ)) (reflect i₀ (depthShift hd u) x) :=
    laplacian_allOpen_comp_reflect (fun z => (u z : ℤ)) x
  rw [h1]
  have h2 := hu.heights_le_allOpen hd (reflect i₀ (depthShift hd u) x)
  rw [heights, Pi.sub_apply] at h2
  have hpm : (0 : ℤ) ≤ pointMass 0 n (reflect i₀ (depthShift hd u) x) := by
    unfold pointMass
    split_ifs <;> omega
  linarith

/-- `û_n ≤ ũ_n` everywhere, by testing `k = |x_i|` and using symmetry in coordinate `i ≠ 0`. -/
theorem IsOdometer.minQuadTransverse_depthOdometer_le (hd : 1 ≤ d)
    (hu : IsOdometer (allOpen d) 0 n u) {i : Fin d} (hi : i ≠ ⟨0, hd⟩) (x : Site d) :
    minQuadTransverse (depthOdometer hd u) i x ≤ depthOdometer hd u x := by
  have h := minQuadTransverse_add_choose_le (depthOdometer hd u) i x (le_refl (x i).natAbs)
  rw [hu.depthOdometer_update_natAbs hd hi x] at h
  omega

/-- **Step 1 of Lemma 9.7, equation (9.6).** Wherever `û_n(x) < ũ_n(x)`, we have
`Δ û_n(x) ≤ 2d - 2` (in Lean's sign convention, `-laplacian û_n x ≤ 2d - 2`). -/
theorem IsOdometer.neg_laplacian_minQuadTransverse_le (hd : 1 ≤ d)
    (hu : IsOdometer (allOpen d) 0 n u) {i : Fin d} (hi : i ≠ ⟨0, hd⟩) {x : Site d}
    (hlt : minQuadTransverse (depthOdometer hd u) i x < depthOdometer hd u x) :
    -laplacian (allOpen d) (fun z => (minQuadTransverse (depthOdometer hd u) i z : ℤ)) x ≤
      2 * d - 2 := by
  set v : Site d → ℕ := depthOdometer hd u
  set uhat : Site d → ℕ := minQuadTransverse v i
  set a : ℕ := (x i).natAbs
  obtain ⟨k, hak, hk_eq, hk_min⟩ := exists_smallest_minimizer_minQuadTransverse v i x
  -- Since `û x < v x = v (update x i |x i|)`, we must have `k > |x i|`, hence `k ≥ 1`.
  have hlt_ak : a < k := by
    refine lt_of_le_of_ne hak ?_
    intro heq
    have hv_abs : v (Function.update x i (a : ℤ)) = v x :=
      hu.depthOdometer_update_natAbs hd hi x
    have h1 : uhat x + (a + 1).choose 2 = v x + (a + 1).choose 2 := by
      rw [hk_eq, ← heq, hv_abs]
    have : uhat x = v x := by omega
    omega
  set y : Site d := Function.update x i (k : ℤ)
  -- `k - 1` and `k + 1` are admissible, and `k` is the smallest minimizer.
  have hkm1_le : a ≤ k - 1 := by omega
  have hkm1_lt : k - 1 < k := by omega
  have hg_minus : uhat x + (a + 1).choose 2 + 1 ≤
      v (Function.update x i ((k - 1 : ℕ) : ℤ)) + ((k - 1) + 1).choose 2 :=
    hk_min (k - 1) hkm1_le hkm1_lt
  have hg_plus : uhat x + (a + 1).choose 2 ≤
      v (Function.update x i ((k + 1 : ℕ) : ℤ)) + ((k + 1) + 1).choose 2 :=
    minQuadTransverse_add_choose_le v i x (by omega)
  have hy_plus : y + unitVec i = Function.update x i ((k + 1 : ℕ) : ℤ) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [y, unitVec]
    · simp [y, unitVec, hj]
  have hy_minus : y - unitVec i = Function.update x i ((k - 1 : ℕ) : ℤ) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.sub_apply, y, Function.update_self, unitVec, Pi.single_eq_same]
      omega
    · simp [y, unitVec, hj]
  -- The second difference of `v` in coordinate `i` at `y` is nonnegative (so `-Δ_i v(y) ≤ 0`).
  have hv_i : 2 * (v y : ℤ) - (v (y + unitVec i) : ℤ) - (v (y - unitVec i) : ℤ) ≤ 0 := by
    have hch : (((k + 1) + 1).choose 2 : ℤ) + (((k - 1) + 1).choose 2 : ℤ) -
        2 * ((k + 1).choose 2 : ℤ) = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      simpa using choose_two_second_diff m
    rw [← hy_plus] at hg_plus
    rw [← hy_minus] at hg_minus
    have h0 : (uhat x : ℤ) + ((a + 1).choose 2 : ℤ) = (v y : ℤ) + ((k + 1).choose 2 : ℤ) := by
      exact_mod_cast hk_eq
    have h1 : (uhat x : ℤ) + ((a + 1).choose 2 : ℤ) + 1 ≤
        (v (y - unitVec i) : ℤ) + (((k - 1) + 1).choose 2 : ℤ) := by
      exact_mod_cast hg_minus
    have h2 : (uhat x : ℤ) + ((a + 1).choose 2 : ℤ) ≤
        (v (y + unitVec i) : ℤ) + (((k + 1) + 1).choose 2 : ℤ) := by
      exact_mod_cast hg_plus
    linarith
  -- Sum of `-Δ_j v(y)` over `j ≠ i` is at least `-(2d - 1)`.
  have hlap_v : -(2 * (d : ℤ) - 1) ≤ laplacian (allOpen d) (fun z => (v z : ℤ)) y := by
    linarith [hu.neg_laplacian_depthOdometer_le hd y]
  have hsum_v : -(2 * (d : ℤ) - 1) ≤
      ∑ j ∈ Finset.univ.erase i,
        (2 * (v y : ℤ) - (v (y + unitVec j) : ℤ) - (v (y - unitVec j) : ℤ)) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin d => 2 • (v y : ℤ) - (v (y + unitVec j) : ℤ) - (v (y - unitVec j) : ℤ))
      (Finset.mem_univ i)
    have hsplit' : (2 * (v y : ℤ) - (v (y + unitVec i) : ℤ) - (v (y - unitVec i) : ℤ)) +
        ∑ j ∈ Finset.univ.erase i,
          (2 * (v y : ℤ) - (v (y + unitVec j) : ℤ) - (v (y - unitVec j) : ℤ)) =
        laplacian (allOpen d) (fun z => (v z : ℤ)) y := by
      rw [laplacian_allOpen_eq_sum]
      simpa only [two_nsmul, two_mul] using hsplit
    linarith
  -- For `j ≠ i`, testing competitor `k` gives `-Δ_j v(y) ≤ -Δ_j û(x)`.
  have hcomp_ne : ∀ j ∈ Finset.univ.erase i,
      2 * (v y : ℤ) - (v (y + unitVec j) : ℤ) - (v (y - unitVec j) : ℤ) ≤
        2 * (uhat x : ℤ) - (uhat (x + unitVec j) : ℤ) - (uhat (x - unitVec j) : ℤ) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hxp_i : (x + unitVec j) i = x i := by simp [unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
    have hxm_i : (x - unitVec j) i = x i := by simp [unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
    have hup_p : Function.update (x + unitVec j) i (k : ℤ) = y + unitVec j := by
      funext l
      by_cases hli : l = i
      · subst hli; simp [y, unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
      · simp [y, hli]
    have hup_m : Function.update (x - unitVec j) i (k : ℤ) = y - unitVec j := by
      funext l
      by_cases hli : l = i
      · subst hli; simp [y, unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
      · simp [y, hli]
    have hp := minQuadTransverse_add_choose_le v i (x + unitVec j) (k := k)
      (by rw [hxp_i]; exact hak)
    have hm := minQuadTransverse_add_choose_le v i (x - unitVec j) (k := k)
      (by rw [hxm_i]; exact hak)
    rw [hxp_i, hup_p] at hp
    rw [hxm_i, hup_m] at hm
    have h0 : (uhat x : ℤ) + ((a + 1).choose 2 : ℤ) = (v y : ℤ) + ((k + 1).choose 2 : ℤ) := by
      exact_mod_cast hk_eq
    have hpZ : (uhat (x + unitVec j) : ℤ) + ((a + 1).choose 2 : ℤ) ≤
        (v (y + unitVec j) : ℤ) + ((k + 1).choose 2 : ℤ) := by exact_mod_cast hp
    have hmZ : (uhat (x - unitVec j) : ℤ) + ((a + 1).choose 2 : ℤ) ≤
        (v (y - unitVec j) : ℤ) + ((k + 1).choose 2 : ℤ) := by exact_mod_cast hm
    linarith
  -- For `j = i`, `k ≥ |x_i| + 1` is admissible at `x ± e_i`, giving `-Δ_i û(x) ≥ 1`.
  have hcomp_i : (1 : ℤ) ≤
      2 * (uhat x : ℤ) - (uhat (x + unitVec i) : ℤ) - (uhat (x - unitVec i) : ℤ) := by
    have hxp_i : (x + unitVec i) i = x i + 1 := by simp [unitVec]
    have hxm_i : (x - unitVec i) i = x i - 1 := by simp [unitVec]
    have hup_p : Function.update (x + unitVec i) i (k : ℤ) = y := by
      funext l
      by_cases hli : l = i
      · subst hli; simp [y]
      · simp [y, hli, unitVec]
    have hup_m : Function.update (x - unitVec i) i (k : ℤ) = y := by
      funext l
      by_cases hli : l = i
      · subst hli; simp [y]
      · simp [y, hli, unitVec]
    have hp := minQuadTransverse_add_choose_le v i (x + unitVec i) (k := k)
      (by rw [hxp_i]; omega)
    have hm := minQuadTransverse_add_choose_le v i (x - unitVec i) (k := k)
      (by rw [hxm_i]; omega)
    rw [hxp_i, hup_p] at hp
    rw [hxm_i, hup_m] at hm
    have h0 : (uhat x : ℤ) + ((a + 1).choose 2 : ℤ) = (v y : ℤ) + ((k + 1).choose 2 : ℤ) := by
      exact_mod_cast hk_eq
    have hpZ : (uhat (x + unitVec i) : ℤ) + (((x i + 1).natAbs + 1).choose 2 : ℤ) ≤
        (v y : ℤ) + ((k + 1).choose 2 : ℤ) := by exact_mod_cast hp
    have hmZ : (uhat (x - unitVec i) : ℤ) + (((x i - 1).natAbs + 1).choose 2 : ℤ) ≤
        (v y : ℤ) + ((k + 1).choose 2 : ℤ) := by exact_mod_cast hm
    have hdiff := one_le_second_diff_natAbs_choose_two (x i)
    linarith
  -- Combine the `j = i` term and the `j ≠ i` sum.
  have hsum_uhat : -(2 * (d : ℤ) - 2) ≤ laplacian (allOpen d) (fun z => (uhat z : ℤ)) x := by
    rw [laplacian_allOpen_eq_sum]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin d => 2 • (uhat x : ℤ) - (uhat (x + unitVec j) : ℤ) - (uhat (x - unitVec j) : ℤ))
      (Finset.mem_univ i)
    rw [← hsplit]
    have hsum_le : ∑ j ∈ Finset.univ.erase i,
        (2 * (v y : ℤ) - (v (y + unitVec j) : ℤ) - (v (y - unitVec j) : ℤ)) ≤
        ∑ j ∈ Finset.univ.erase i,
          (2 • (uhat x : ℤ) - (uhat (x + unitVec j) : ℤ) - (uhat (x - unitVec j) : ℤ)) :=
      Finset.sum_le_sum fun j hj => by
        simpa only [two_nsmul, two_mul] using hcomp_ne j hj
    have hi_le : (1 : ℤ) ≤
        2 • (uhat x : ℤ) - (uhat (x + unitVec i) : ℤ) - (uhat (x - unitVec i) : ℤ) := by
      simpa only [two_nsmul, two_mul] using hcomp_i
    linarith
  linarith

end Step1

/-! ### Step 2: `û_n = ũ_n` for `0 ≤ j ≤ p_n = ⌊l_n / 3⌋` -/

section Step2

private lemma cast_choose_two_succ (m : ℕ) :
    ((m + 1).choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

private lemma quad_diff_le_choose_two_sub {a k : ℕ} (h : a ≤ k) :
    ((k : ℝ) ^ 2 - (a : ℝ) ^ 2) / 2 ≤ ((k + 1).choose 2 : ℝ) - ((a + 1).choose 2 : ℝ) := by
  rw [cast_choose_two_succ k, cast_choose_two_succ a]
  have hR : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
  nlinarith

private lemma half_sq_le_posChooseTwo_ofNat (m : ℕ) :
    (m : ℝ) ^ 2 / 2 ≤ (posChooseTwo (m : ℤ) : ℝ) := by
  rw [posChooseTwo_ofNat, cast_choose_two_succ]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma laplacian_allOpen_add (f g : Site d → ℤ) (x : Site d) :
    laplacian (allOpen d) (fun z => f z + g z) x =
      laplacian (allOpen d) f x + laplacian (allOpen d) g x := by
  rw [laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [two_nsmul]
  ring

private lemma neg_laplacian_posChooseTwo_firstCoord_sub (hd : 1 ≤ d) (p : ℤ) (x : Site d) :
    -laplacian (allOpen d) (fun z => (posChooseTwo (z ⟨0, hd⟩ - p) : ℤ)) x ≤ 1 := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [laplacian_allOpen_eq_sum, Finset.sum_eq_single i₀]
  · have hp : (x + unitVec i₀) i₀ - p = (x i₀ - p) + 1 := by simp [unitVec]; ring
    have hm : (x - unitVec i₀) i₀ - p = (x i₀ - p) - 1 := by simp [unitVec]; ring
    rw [two_nsmul, show (x + unitVec i₀) ⟨0, hd⟩ = (x + unitVec i₀) i₀ from rfl,
      show (x - unitVec i₀) ⟨0, hd⟩ = (x - unitVec i₀) i₀ from rfl, hp, hm]
    rcases le_or_gt 0 (x i₀ - p) with hnn | hneg
    · linarith [second_diff_posChooseTwo_of_nonneg hnn]
    · linarith [second_diff_posChooseTwo_of_neg hneg]
  · intro j _ hji
    have hp : (x + unitVec j) i₀ = x i₀ := by simp [unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
    have hm : (x - unitVec j) i₀ = x i₀ := by simp [unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
    simp only [show (x + unitVec j) ⟨0, hd⟩ = x ⟨0, hd⟩ from hp,
      show (x - unitVec j) ⟨0, hd⟩ = x ⟨0, hd⟩ from hm, two_nsmul]
    ring
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private lemma norm_reflectSpace_zero (i : Fin d) (X : Space d) :
    ‖reflectSpace i 0 X‖ = ‖X‖ := by
  have hsq : ‖reflectSpace i 0 X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hj : j = i
    · subst hj
      simp [reflectSpace_apply_self]
    · simp [reflectSpace_apply_of_ne _ _ _ hj]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma dist_update_first (i : Fin d) (t : ℝ) (X : Space d) :
    dist X (WithLp.toLp 2 (Function.update X.ofLp i t)) = |X i - t| := by
  have hsq : dist X (WithLp.toLp 2 (Function.update X.ofLp i t)) ^ 2 = |X i - t| ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp [PiLp.sub_apply, Real.norm_eq_abs]
    · intro j _ hji
      simp [PiLp.sub_apply, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 hsq

/-- Uniform continuity of `Ũ` in the depth coordinate near `t₀ ∈ (0, r_K)`, uniform in all
transverse coordinates (since `Ũ` vanishes outside a ball). -/
private lemma exists_uniform_depthLimit_near (hd : 2 ≤ d) {u : ℕ → Site d → ℕ}
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ} (hN : StrictMono N)
    {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht0 : 0 < t₀) (htr : t₀ < poleRadius (by omega) U) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ X : Space d, 0 ≤ X ⟨0, by omega⟩ → |X ⟨0, by omega⟩ - t₀| < η →
      |depthLimit (by omega) U X -
        depthLimit (by omega) U
          (WithLp.toLp 2 (Function.update X.ofLp ⟨0, by omega⟩ t₀))| < ε := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set r : ℝ := poleRadius (by omega) U
  have hr : 0 < r := hU.poleRadius_pos hd hu hN hc
  set T : ℝ := (t₀ + r) / 2
  have hT : T < r := by dsimp [T]; linarith
  have htT : t₀ < T := by dsimp [T]; linarith
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_pos hd hu
  set R₁ : ℝ := M + r + 1
  set C : Set (Space d) :=
    Metric.closedBall (0 : Space d) (R₁ + 1) ∩ {Z : Space d | 0 ≤ Z i₀ ∧ Z i₀ ≤ T}
  have hCcomp : IsCompact C := by
    refine (isCompact_closedBall (0 : Space d) (R₁ + 1)).inter_right ?_
    exact (isClosed_le continuous_const (EuclideanSpace.proj i₀).continuous).inter
      (isClosed_le (EuclideanSpace.proj i₀).continuous continuous_const)
  have hCcont : ContinuousOn (depthLimit (by omega) U) C := fun Z hZ =>
    (continuousAt_depthLimit_of_lt hd hc (lt_of_le_of_lt hZ.2.2 hT)).continuousWithinAt
  obtain ⟨η₀, hη₀, hUnif⟩ := Metric.uniformContinuousOn_iff.1
    (hCcomp.uniformContinuousOn_of_continuous hCcont) ε hε
  refine ⟨min (min η₀ 1) (T - t₀), lt_min (lt_min hη₀ one_pos) (sub_pos.2 htT), ?_⟩
  intro X hX0 hXη
  have hXη₀ : |X i₀ - t₀| < η₀ := hXη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hX1 : |X i₀ - t₀| < 1 := hXη.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hXT : |X i₀ - t₀| < T - t₀ := hXη.trans_le (min_le_right _ _)
  set X' : Space d := WithLp.toLp 2 (Function.update X.ofLp i₀ t₀)
  have hdist : dist X X' = |X i₀ - t₀| := dist_update_first i₀ t₀ X
  by_cases hnorm : ‖X'‖ ≤ R₁
  · have hXC : X ∈ C := by
      refine ⟨?_, hX0, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖X‖ ≤ dist X X' + ‖X'‖ := by
          simpa [dist_zero_right] using dist_triangle X X' (0 : Space d)
        linarith
      · linarith [(abs_lt.1 hXT).2]
    have hX'C : X' ∈ C := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      · simp [X', ht0.le]
      · simp [X', htT.le]
    simpa [Real.dist_eq] using hUnif X hXC X' hX'C (hdist.trans_lt hXη₀)
  · push Not at hnorm
    have hzero : ∀ Z : Space d, M + r < ‖Z‖ → depthLimit (by omega) U Z = 0 := by
      intro Z hZ
      have htri : ‖reflectSpace i₀ 0 Z‖ ≤
          dist (reflectSpace i₀ 0 Z) (reflectSpace i₀ r Z) + ‖reflectSpace i₀ r Z‖ := by
        simpa [dist_zero_right] using
          dist_triangle (reflectSpace i₀ 0 Z) (reflectSpace i₀ r Z) (0 : Space d)
      rw [norm_reflectSpace_zero, dist_reflectSpace_const, zero_sub, abs_neg,
        abs_of_pos hr] at htri
      exact hU.eq_zero_of_lt_norm (by omega) hN.tendsto_atTop hc hM0 hM (by linarith)
    have hX'gt : M + r < ‖X'‖ := by dsimp [R₁] at hnorm; linarith
    have hXgt : M + r < ‖X‖ := by
      have htri : ‖X'‖ ≤ dist X' X + ‖X‖ := by
        simpa [dist_zero_right] using dist_triangle X' X (0 : Space d)
      rw [dist_comm, hdist] at htri
      dsimp [R₁] at hnorm
      linarith
    rw [hzero X hXgt, hzero X' hX'gt, sub_self, abs_zero]
    exact hε

/-- On `{j = l_k}` with `l_k = ⌊t₀ / h⌋`, `h² (ũ_n - û_n) ≤ t₀² / 8 + ε` uniformly in the
transverse coordinates for large `k`. -/
private lemma eventually_depthOdometer_sub_minQuadTransverse_le (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hc : ContinuousOn U {0}ᶜ) {t₀ : ℝ} (ht0 : 0 < t₀) (htr : t₀ < poleRadius (by omega) U)
    (hbound : HasTransverseQuadBound (by omega) U t₀) {i : Fin d} (hi : i ≠ ⟨0, by omega⟩)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Site d, x ⟨0, by omega⟩ = (⌊t₀ * scale d (N k)⌋₊ : ℤ) →
      ((depthOdometer (by omega) (u (N k)) x : ℝ) -
        (minQuadTransverse (depthOdometer (by omega) (u (N k))) i x : ℝ)) /
        scale d (N k) ^ 2 ≤ t₀ ^ 2 / 8 + ε := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hi' : i ≠ i₀ := hi
  set r : ℝ := poleRadius (by omega) U
  set T : ℝ := (t₀ + r) / 2
  have hT : T < r := by dsimp [T]; linarith
  have htT : t₀ < T := by dsimp [T]; linarith
  obtain ⟨η, hη, hUnif⟩ := exists_uniform_depthLimit_near hd hu hN hU hc ht0 htr
    (show 0 < ε / 4 by linarith)
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => 1 / scale d (N k)) atTop (𝓝 0) :=
    hR.inv_tendsto_atTop.congr fun k => (one_div _).symm
  filter_upwards [hR.eventually_gt_atTop 0,
    hRinv.eventually (gt_mem_nhds hη),
    hU.eventually_abs_depthOdometer_sub_depthLimit_lt hd hu hN hc hT
      (show 0 < ε / 4 by linarith)] with k hRpos hRη hstrip x hx
  set R : ℝ := scale d (N k)
  set l : ℕ := ⌊t₀ * R⌋₊
  have hl_nn : 0 ≤ (l : ℝ) / R := div_nonneg (Nat.cast_nonneg l) hRpos.le
  have hl_le : (l : ℝ) / R ≤ t₀ :=
    (div_le_iff₀ hRpos).2 (Nat.floor_le (mul_nonneg ht0.le hRpos.le))
  have hl_gt : t₀ - 1 / R < (l : ℝ) / R := by
    rw [lt_div_iff₀ hRpos, sub_mul, div_mul_cancel₀ _ hRpos.ne']
    linarith [Nat.lt_floor_add_one (t₀ * R)]
  have hl_abs : |(l : ℝ) / R - t₀| < η := by
    rw [abs_lt]
    constructor <;> linarith
  set v : Site d → ℕ := depthOdometer (by omega) (u (N k))
  set a : ℕ := (x i).natAbs
  obtain ⟨m, ham, hm_eq, -⟩ := exists_smallest_minimizer_minQuadTransverse v i x
  set x₁ : Site d := Function.update x i (a : ℤ)
  set x₂ : Site d := Function.update x i (m : ℤ)
  have hv_x₁ : v x₁ = v x := (hu (N k)).depthOdometer_update_natAbs (by omega) hi x
  set X₁ : Space d := scaledPosition d 0 (N k) x₁
  set X₂ : Space d := scaledPosition d 0 (N k) x₂
  have hx' : x i₀ = (l : ℤ) := hx
  have hX₁_0 : X₁ i₀ = (l : ℝ) / R := by
    simp [X₁, x₁, scaledPosition, hi'.symm, hx', div_eq_inv_mul, R]
  have hX₂_0 : X₂ i₀ = (l : ℝ) / R := by
    simp [X₂, x₂, scaledPosition, hi'.symm, hx', div_eq_inv_mul, R]
  have h1 : |(v x₁ : ℝ) / R ^ 2 - depthLimit (by omega) U X₁| < ε / 4 :=
    hstrip x₁ (by rw [show scaledPosition d 0 (N k) x₁ i₀ = X₁ i₀ from rfl, hX₁_0]; linarith)
  have h2 : |(v x₂ : ℝ) / R ^ 2 - depthLimit (by omega) U X₂| < ε / 4 :=
    hstrip x₂ (by rw [show scaledPosition d 0 (N k) x₂ i₀ = X₂ i₀ from rfl, hX₂_0]; linarith)
  set X₁' : Space d := WithLp.toLp 2 (Function.update X₁.ofLp i₀ t₀)
  set X₂' : Space d := WithLp.toLp 2 (Function.update X₂.ofLp i₀ t₀)
  have hu1 : |depthLimit (by omega) U X₁ - depthLimit (by omega) U X₁'| < ε / 4 :=
    hUnif X₁ (by rwa [hX₁_0]) (by rwa [hX₁_0])
  have hu2 : |depthLimit (by omega) U X₂ - depthLimit (by omega) U X₂'| < ε / 4 :=
    hUnif X₂ (by rwa [hX₂_0]) (by rwa [hX₂_0])
  set s₁ : ℝ := (a : ℝ) / R
  set s₂ : ℝ := (m : ℝ) / R
  have hs₁_nn : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg a) hRpos.le
  have hs_le : s₁ ≤ s₂ := div_le_div_of_nonneg_right (by exact_mod_cast ham) hRpos.le
  have hX₁'_eq : WithLp.toLp 2 (Function.update X₁'.ofLp i s₁) = X₁' := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [X₁', X₁, x₁, hi', scaledPosition, s₁, div_eq_inv_mul, R]
    · simp [hji]
  have hX₂'_eq : WithLp.toLp 2 (Function.update X₁'.ofLp i s₂) = X₂' := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [X₂', X₂, x₂, hi', scaledPosition, s₂, div_eq_inv_mul, R]
    · by_cases hj0 : j = i₀
      · subst hj0
        simp [X₁', X₂', hji]
      · simp [X₁', X₂', X₁, X₂, x₁, x₂, hji, hj0, scaledPosition]
  have h95 : depthLimit (by omega) U X₁' - depthLimit (by omega) U X₂' -
      (s₂ ^ 2 - s₁ ^ 2) / 2 ≤ t₀ ^ 2 / 8 := by
    have hX₁'_0 : X₁' ⟨0, by omega⟩ = t₀ := by simp [X₁', i₀]
    have h := hbound i hi X₁' hX₁'_0 s₁ s₂ hs₁_nn hs_le
    rwa [hX₁'_eq, hX₂'_eq] at h
  have hchoose : ((m : ℝ) ^ 2 - (a : ℝ) ^ 2) / 2 ≤
      ((m + 1).choose 2 : ℝ) - ((a + 1).choose 2 : ℝ) := quad_diff_le_choose_two_sub ham
  have hdiv_choose : (s₂ ^ 2 - s₁ ^ 2) / 2 ≤
      (((m + 1).choose 2 : ℝ) - ((a + 1).choose 2 : ℝ)) / R ^ 2 := by
    have heq : (s₂ ^ 2 - s₁ ^ 2) / 2 = (((m : ℝ) ^ 2 - (a : ℝ) ^ 2) / 2) / R ^ 2 := by
      dsimp [s₁, s₂]
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hchoose (sq_nonneg R)
  have hm_eqR : (minQuadTransverse v i x : ℝ) + ((a + 1).choose 2 : ℝ) =
      (v x₂ : ℝ) + ((m + 1).choose 2 : ℝ) := by exact_mod_cast hm_eq
  have hsplit : ((v x : ℝ) - (minQuadTransverse v i x : ℝ)) / R ^ 2 =
      (v x₁ : ℝ) / R ^ 2 - (v x₂ : ℝ) / R ^ 2 -
        (((m + 1).choose 2 : ℝ) - ((a + 1).choose 2 : ℝ)) / R ^ 2 := by
    rw [← hv_x₁]
    have hsub : (v x₁ : ℝ) - (minQuadTransverse v i x : ℝ) =
        (v x₁ : ℝ) - (v x₂ : ℝ) - (((m + 1).choose 2 : ℝ) - ((a + 1).choose 2 : ℝ)) := by
      linarith
    rw [hsub]
    ring
  rw [hsplit]
  have h1' := (abs_lt.1 h1).2
  have h2' := (abs_lt.1 h2).1
  have hu1' := (abs_lt.1 hu1).2
  have hu2' := (abs_lt.1 hu2).1
  linarith

/-- Deterministic Step 2 comparison: if on `{j = l}` the difference `ũ_n - û_n` is bounded by
`C(l - p + 1, 2)` (with `p < l < m_n`), then `û_n = ũ_n` for `0 ≤ j ≤ p`, by Lemma 9.1. -/
private lemma minQuadTransverse_eq_depthOdometer_of_top_bound (hd : 1 ≤ d) {n : ℕ}
    {u : Site d → ℕ} (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n)
    {i : Fin d} (hi : i ≠ ⟨0, hd⟩) {l p : ℕ} (hpl : p < l)
    (hlm : (l : ℤ) < depthShift hd u)
    (htop : ∀ x : Site d, x ⟨0, hd⟩ = (l : ℤ) →
      depthOdometer hd u x ≤
        minQuadTransverse (depthOdometer hd u) i x + posChooseTwo ((l : ℤ) - (p : ℤ))) :
    ∀ x : Site d, 0 ≤ x ⟨0, hd⟩ → x ⟨0, hd⟩ ≤ (p : ℤ) →
      minQuadTransverse (depthOdometer hd u) i x = depthOdometer hd u x := by
  let i₀ : Fin d := ⟨0, hd⟩
  set m : ℤ := depthShift hd u
  set v : Site d → ℕ := depthOdometer hd u
  set uhat : Site d → ℕ := minQuadTransverse v i
  let D : Set (Site d) := {y : Site d | m - (l : ℤ) < y i₀ ∧ y i₀ < m}
  let φ : Site d → ℕ := fun z => uhat z + posChooseTwo (z i₀ - (p : ℤ))
  let ψ : Site d → ℕ := fun y => φ (reflect i₀ m y)
  have h0D : (0 : Site d) ∉ D := by
    intro h0
    have : m - (l : ℤ) < 0 := by simpa [D] using h0.1
    omega
  have hcomp : ∀ y ∈ D, u y ≤ ψ y := by
    refine hu.le_on_of_laplacian_le h0D fun y hy hlt => ⟨?_, ?_⟩
    · set x : Site d := reflect i₀ m y
      have hvx : v x = u y := by simp [v, depthOdometer, x, i₀, m, reflect_reflect]
      have huv : uhat x < v x := by
        have : uhat x + posChooseTwo (x i₀ - (p : ℤ)) < v x := by simpa [ψ, φ, x, hvx] using hlt
        omega
      have hlap_eq : laplacian (allOpen d) (fun z => (ψ z : ℤ)) y =
          laplacian (allOpen d) (fun z => (φ z : ℤ)) x :=
        laplacian_allOpen_comp_reflect (i := i₀) (m := m) (fun w => (φ w : ℤ)) y
      have hφ_cast : (fun z => (φ z : ℤ)) =
          fun z => (uhat z : ℤ) + (posChooseTwo (z i₀ - (p : ℤ)) : ℤ) := by
        funext z
        simp [φ]
      rw [hlap_eq, hφ_cast, laplacian_allOpen_add]
      have h1 := hu.neg_laplacian_minQuadTransverse_le hd hi huv
      have h2 := neg_laplacian_posChooseTwo_firstCoord_sub hd (p : ℤ) x
      linarith
    · intro y' hyy' hy'D
      have hadj : y' i₀ = y i₀ ∨ y' i₀ = y i₀ + 1 ∨ y' i₀ = y i₀ - 1 := by
        obtain ⟨j, (⟨rfl, -⟩ | ⟨h, -⟩)⟩ := hyy'
        · by_cases hj : j = i₀
          · subst hj; right; left; simp [unitVec]
          · left; simp [unitVec, Pi.single_eq_of_ne (Ne.symm hj)]
        · by_cases hj : j = i₀
          · subst hj
            right; right
            have : y i₀ = y' i₀ + 1 := by simpa [unitVec] using congrFun h i₀
            omega
          · left
            have : y i₀ = y' i₀ := by
              simpa [unitVec, Pi.single_eq_of_ne (Ne.symm hj)] using congrFun h i₀
            exact this.symm
      have hcases : y' i₀ = m ∨ y' i₀ = m - (l : ℤ) := by
        have h1 : m - (l : ℤ) < y i₀ := hy.1
        have h2 : y i₀ < m := hy.2
        have h3 : ¬ (m - (l : ℤ) < y' i₀ ∧ y' i₀ < m) := hy'D
        omega
      rcases hcases with htop0 | hbot
      · have hu0 : u y' = 0 := by
          by_contra hne
          have hlt' : y' i₀ < m := hu.coord_lt_depthShift hd hn (Nat.pos_of_ne_zero hne)
          omega
        simp [hu0]
      · set x' : Site d := reflect i₀ m y'
        have hx'0 : x' i₀ = (l : ℤ) := by simp [x', reflect_apply_self, hbot]
        have hvy' : u y' = v x' := by simp [v, depthOdometer, x', i₀, m, reflect_reflect]
        have hψy' : ψ y' = uhat x' + posChooseTwo ((l : ℤ) - (p : ℤ)) := by
          simp [ψ, φ, x', hx'0]
        rw [hvy', hψy']
        exact htop x' hx'0
  intro x hx0 hxp
  have hx0' : 0 ≤ x i₀ := hx0
  have hxp' : x i₀ ≤ (p : ℤ) := hxp
  refine le_antisymm (hu.minQuadTransverse_depthOdometer_le hd hi x) ?_
  rcases eq_or_lt_of_le hx0' with hx_eq | hx_pos
  · have hv0 : v x = 0 := hu.depthOdometer_eq_zero_of_nonpos hd hn (by exact hx_eq.symm.le)
    omega
  · set y : Site d := reflect i₀ m x
    have hyD : y ∈ D := by
      have : y i₀ = m - x i₀ := reflect_apply_self x
      refine ⟨?_, ?_⟩ <;> omega
    have hle := hcomp y hyD
    have hvy : u y = v x := rfl
    have hψy : ψ y = uhat x := by
      have hsub : x i₀ - (p : ℤ) ≤ 0 := by omega
      simp [ψ, φ, y, reflect_reflect, posChooseTwo_of_nonpos hsub]
    rw [hvy, hψy] at hle
    exact hle

/-- **Step 2 of Lemma 9.7.** For `t₀ ∈ (0, r_K)` satisfying (9.5), eventually along `N` we have
`û_n = ũ_n` for all sites with `0 ≤ j ≤ p_n = ⌊⌊t₀ / h⌋ / 3⌋`. -/
theorem IsOdometerLimitZd.eventually_minQuadTransverse_eq_depthOdometer (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hc : ContinuousOn U {0}ᶜ) {t₀ : ℝ} (ht0 : 0 < t₀) (htr : t₀ < poleRadius (by omega) U)
    (hbound : HasTransverseQuadBound (by omega) U t₀) {i : Fin d} (hi : i ≠ ⟨0, by omega⟩) :
    ∀ᶠ k in atTop, ∀ x : Site d,
      0 ≤ x ⟨0, by omega⟩ → x ⟨0, by omega⟩ ≤ ((⌊t₀ * scale d (N k)⌋₊ / 3 : ℕ) : ℤ) →
      minQuadTransverse (depthOdometer (by omega) (u (N k))) i x =
        depthOdometer (by omega) (u (N k)) x := by
  let l : ℕ → ℕ := fun k => ⌊t₀ * scale d (N k)⌋₊
  let p : ℕ → ℕ := fun k => l k / 3
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => 1 / scale d (N k)) atTop (𝓝 0) :=
    hR.inv_tendsto_atTop.congr fun k => (one_div _).symm
  have htR : Tendsto (fun k => t₀ * scale d (N k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ht0 hR
  have hl_div : Tendsto (fun k => (l k : ℝ) / scale d (N k)) atTop (𝓝 t₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRinv
    filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
    have hle : (l k : ℝ) / scale d (N k) ≤ t₀ :=
      (div_le_iff₀ hRpos).2 (Nat.floor_le (mul_nonneg ht0.le hRpos.le))
    have hgt : t₀ - 1 / scale d (N k) < (l k : ℝ) / scale d (N k) := by
      rw [lt_div_iff₀ hRpos, sub_mul, div_mul_cancel₀ _ hRpos.ne']
      linarith [Nat.lt_floor_add_one (t₀ * scale d (N k))]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hbar_lim : Tendsto (fun k => (2 / 9 : ℝ) * ((l k : ℝ) / scale d (N k)) ^ 2) atTop
      (𝓝 (2 * t₀ ^ 2 / 9)) := by
    have h := (hl_div.pow 2).const_mul (2 / 9 : ℝ)
    simpa [mul_div_assoc, mul_comm, mul_left_comm] using h
  set ε : ℝ := t₀ ^ 2 / 36
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hgap : t₀ ^ 2 / 8 + ε < 2 * t₀ ^ 2 / 9 := by dsimp [ε]; nlinarith
  have hm := hU.tendsto_depthShift_div_scale hd hu hN hc
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop (2 * d),
    hR.eventually_gt_atTop 0,
    htR.eventually_ge_atTop 1,
    hm.eventually (lt_mem_nhds htr),
    hbar_lim.eventually (lt_mem_nhds hgap),
    eventually_depthOdometer_sub_minQuadTransverse_le hd hu hN hU hc ht0 htr hbound hi hε] with
    k hNk hRpos hl1R hmk hbar htop
  set R : ℝ := scale d (N k)
  have hl1 : 1 ≤ l k := Nat.le_floor (by simpa using hl1R)
  have hpl : p k < l k := by dsimp [p]; omega
  have hlm : (l k : ℤ) < depthShift (by omega) (u (N k)) := by
    have h1 : (l k : ℝ) ≤ t₀ * R := Nat.floor_le (mul_nonneg ht0.le hRpos.le)
    have h2 : t₀ * R < (depthShift (by omega) (u (N k)) : ℝ) := (lt_div_iff₀ hRpos).1 hmk
    exact_mod_cast (h1.trans_lt h2)
  refine minQuadTransverse_eq_depthOdometer_of_top_bound (by omega) (hu (N k)) hNk hi hpl hlm ?_
  intro x hx0
  have htop_x := htop x hx0
  have hdiff_nat : 2 * (l k : ℝ) ≤ 3 * ((l k - p k : ℕ) : ℝ) := by
    have : 2 * l k ≤ 3 * (l k - p k) := by dsimp [p]; omega
    exact_mod_cast this
  have hbar_le : (2 / 9 : ℝ) * ((l k : ℝ) / R) ^ 2 ≤
      (posChooseTwo ((l k : ℤ) - (p k : ℤ)) : ℝ) / R ^ 2 := by
    have hsub_eq : (l k : ℤ) - (p k : ℤ) = ((l k - p k : ℕ) : ℤ) := by
      dsimp [p]; omega
    rw [hsub_eq]
    have hsq : (2 / 9 : ℝ) * (l k : ℝ) ^ 2 ≤ ((l k - p k : ℕ) : ℝ) ^ 2 / 2 := by nlinarith
    have hpos := half_sq_le_posChooseTwo_ofNat (l k - p k)
    have hnum : (2 / 9 : ℝ) * (l k : ℝ) ^ 2 ≤
        (posChooseTwo (((l k - p k : ℕ) : ℤ)) : ℝ) := hsq.trans hpos
    have heq : (2 / 9 : ℝ) * ((l k : ℝ) / R) ^ 2 = ((2 / 9 : ℝ) * (l k : ℝ) ^ 2) / R ^ 2 := by
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg R)
  have hleR : ((depthOdometer (by omega) (u (N k)) x : ℝ) -
      (minQuadTransverse (depthOdometer (by omega) (u (N k))) i x : ℝ)) / R ^ 2 ≤
      (posChooseTwo ((l k : ℤ) - (p k : ℤ)) : ℝ) / R ^ 2 :=
    htop_x.trans (hbar.le.trans hbar_le)
  have hleR' : (depthOdometer (by omega) (u (N k)) x : ℝ) -
      (minQuadTransverse (depthOdometer (by omega) (u (N k))) i x : ℝ) ≤
      (posChooseTwo ((l k : ℤ) - (p k : ℤ)) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hleR (sq_nonneg R)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hRpos).ne',
      div_mul_cancel₀ _ (sq_pos_of_pos hRpos).ne'] at this
  have : (depthOdometer (by omega) (u (N k)) x : ℝ) ≤
      ((minQuadTransverse (depthOdometer (by omega) (u (N k))) i x +
        posChooseTwo ((l k : ℤ) - (p k : ℤ)) : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

end Step2

/-! ### Step 3 and Lemma 9.7 -/

section Step3

/-- One transverse coordinate step: if `û_n = ũ_n` at `(j, z', 0)`, then
`ũ_n(j, z', 0) ≤ ũ_n(j, z', s) + C(|s| + 1, 2)`. -/
private lemma depthOdometer_update_zero_le_add_choose (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) {i : Fin d} (hi : i ≠ ⟨0, hd⟩) (x : Site d)
    (heq : minQuadTransverse (depthOdometer hd u) i (Function.update x i 0) =
      depthOdometer hd u (Function.update x i 0)) :
    depthOdometer hd u (Function.update x i 0) ≤
      depthOdometer hd u x + ((x i).natAbs + 1).choose 2 := by
  set x₀ : Site d := Function.update x i 0
  have hx₀_abs : (x₀ i).natAbs = 0 := by simp [x₀]
  have hcomp := minQuadTransverse_add_choose_le (depthOdometer hd u) i x₀ (k := (x i).natAbs)
    (by rw [hx₀_abs]; exact Nat.zero_le _)
  have hup : Function.update x₀ i ((x i).natAbs : ℤ) =
      Function.update x i ((x i).natAbs : ℤ) := by
    simp [x₀]
  rw [hx₀_abs, hup, hu.depthOdometer_update_natAbs hd hi x, heq] at hcomp
  simpa using hcomp

/-- Iterating across all transverse coordinates: if `û_n = ũ_n` for every transverse coordinate
`i ≠ 0` on the slice `{y_0 = x_0}`, then
`ũ_n(j, 0) ≤ ũ_n(j, z) + ∑_{i ≠ 0} C(|z_i| + 1, 2)`. -/
private lemma depthOdometer_axis_le_add_sum_choose (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (x : Site d)
    (heq : ∀ i : Fin d, i ≠ ⟨0, hd⟩ → ∀ y : Site d, y ⟨0, hd⟩ = x ⟨0, hd⟩ →
      minQuadTransverse (depthOdometer hd u) i y = depthOdometer hd u y) :
    depthOdometer hd u (x ⟨0, hd⟩ • unitVec ⟨0, hd⟩) ≤
      depthOdometer hd u x +
        ∑ i ∈ Finset.univ.erase ⟨0, hd⟩, ((x i).natAbs + 1).choose 2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  let f : ℕ → Site d := fun m j => if j = i₀ ∨ m ≤ j.val then x j else 0
  have hf0 : f 0 = x := by
    funext j
    simp [f]
  have hfd : f d = x i₀ • unitVec i₀ := by
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp [f, unitVec]
    · have hlt : ¬ d ≤ j.val := not_le.2 j.isLt
      simp [f, hj, hlt, unitVec]
  have hstep : ∀ m, m ≤ d →
      depthOdometer hd u (f m) ≤
        depthOdometer hd u x +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => j ≠ i₀ ∧ j.val < m),
            ((x j).natAbs + 1).choose 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [hf0]
    | succ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0
        have hf1 : f 1 = f 0 := by
          funext j
          by_cases hj : j = i₀
          · simp [f, hj]
          · have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
            simp [f, hj, hjpos]
        have hfilt : Finset.univ.filter (fun j : Fin d => j ≠ i₀ ∧ j.val < 1) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ⟨hne, hlt⟩
          exact hne (Fin.ext (show j.val = 0 by omega))
        rw [hf1, hfilt]
        simp [hf0]
      · let idx : Fin d := ⟨m, hm⟩
        have hidx_ne : idx ≠ i₀ := fun h => hm0 (congrArg Fin.val h)
        have hf_upd : f (m + 1) = Function.update (f m) idx 0 := by
          funext j
          by_cases hji : j = idx
          · subst hji
            simp [f, hidx_ne, idx]
          · have hjm : j.val ≠ m := fun h => hji (Fin.ext h)
            by_cases hj0 : j = i₀
            · subst hj0
              simp [f, hidx_ne.symm]
            · have hiff : (m + 1 ≤ j.val) ↔ (m ≤ j.val) := by omega
              simp [f, hj0, hji, hiff]
        have hfm_idx : f m idx = x idx := by simp [f, idx]
        have hupd_0 : Function.update (f m) idx 0 ⟨0, hd⟩ = x ⟨0, hd⟩ := by
          have : i₀ ≠ idx := hidx_ne.symm
          simp [f, i₀, this]
        have h1 := depthOdometer_update_zero_le_add_choose hd hu hidx_ne (f m)
          (heq idx hidx_ne _ hupd_0)
        rw [← hf_upd, hfm_idx] at h1
        have hfilt_eq : Finset.univ.filter (fun j : Fin d => j ≠ i₀ ∧ j.val < m + 1) =
            insert idx (Finset.univ.filter (fun j : Fin d => j ≠ i₀ ∧ j.val < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hne, hlt⟩
            by_cases hjm : j.val = m
            · exact Or.inl (Fin.ext hjm)
            · exact Or.inr ⟨hne, by omega⟩
          · rintro (rfl | ⟨hne, hlt⟩)
            · exact ⟨hidx_ne, Nat.lt_succ_self m⟩
            · exact ⟨hne, by omega⟩
        have hidx_notMem : idx ∉ Finset.univ.filter (fun j : Fin d => j ≠ i₀ ∧ j.val < m) := by
          simp [idx]
        rw [hfilt_eq, Finset.sum_insert hidx_notMem]
        have hih := ih (by omega)
        omega
  have hfilt_d : Finset.univ.filter (fun j : Fin d => j ≠ i₀ ∧ j.val < d) =
      Finset.univ.erase i₀ := by
    ext j
    simp [Finset.mem_erase]
  have hd_step := hstep d le_rfl
  rw [hfd, hfilt_d] at hd_step
  exact hd_step

/-- **Step 3 of Lemma 9.7 (discrete form).** Eventually along `N`, for every site `x` with
`0 ≤ x_0 ≤ p_n = ⌊⌊t₀ / h⌋ / 3⌋`,
`ũ_n(j, 0) ≤ ũ_n(j, z) + ∑_{i ≠ 0} C(|z_i| + 1, 2)`. -/
theorem IsOdometerLimitZd.eventually_depthOdometer_axis_le_add_sum_choose (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hc : ContinuousOn U {0}ᶜ) {t₀ : ℝ} (ht0 : 0 < t₀) (htr : t₀ < poleRadius (by omega) U)
    (hbound : HasTransverseQuadBound (by omega) U t₀) :
    ∀ᶠ k in atTop, ∀ x : Site d,
      0 ≤ x ⟨0, by omega⟩ → x ⟨0, by omega⟩ ≤ ((⌊t₀ * scale d (N k)⌋₊ / 3 : ℕ) : ℤ) →
      depthOdometer (by omega) (u (N k)) (x ⟨0, by omega⟩ • unitVec ⟨0, by omega⟩) ≤
        depthOdometer (by omega) (u (N k)) x +
          ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, ((x i).natAbs + 1).choose 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hall : ∀ᶠ k in atTop, ∀ i ∈ Finset.univ.erase i₀, ∀ y : Site d,
      0 ≤ y i₀ → y i₀ ≤ ((⌊t₀ * scale d (N k)⌋₊ / 3 : ℕ) : ℤ) →
      minQuadTransverse (depthOdometer (by omega) (u (N k))) i y =
        depthOdometer (by omega) (u (N k)) y :=
    Filter.eventually_all_finset (Finset.univ.erase i₀) |>.2 fun i hi =>
      hU.eventually_minQuadTransverse_eq_depthOdometer hd hu hN hc ht0 htr hbound
        (Finset.mem_erase.1 hi).1
  filter_upwards [hall] with k hk x hx0 hxp
  refine depthOdometer_axis_le_add_sum_choose (by omega) (hu (N k)) x ?_
  intro i hi y hy
  exact hk i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩) y (by rw [hy]; exact hx0)
    (by rw [hy]; exact hxp)

/-- **Lemma 9.7.** Let `t₀ ∈ (0, r_K)` satisfy (9.5). For every `X ∈ ℝ^d` with depth
`t = X_1 < t₀ / 3`, the function `w(t, z) = Ũ(t, z) - (2d - 1) t_+² / 2` satisfies
`w(t, z) ≥ -|z|² / 2`, where `|z|² = ∑_{i ≠ 0} X_i²`. -/
theorem IsOdometerLimitZd.neg_transverse_sq_le_depthLimit_sub_quad (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hc : ContinuousOn U {0}ᶜ) {t₀ : ℝ} (ht0 : 0 < t₀) (htr : t₀ < poleRadius (by omega) U)
    (hbound : HasTransverseQuadBound (by omega) U t₀) {X : Space d}
    (hX : X ⟨0, by omega⟩ < t₀ / 3) :
    -(∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, X i ^ 2) / 2 ≤
      depthLimit (by omega) U X - (2 * d - 1 : ℝ) * max (X ⟨0, by omega⟩) 0 ^ 2 / 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set t : ℝ := X i₀
  rcases le_or_gt t 0 with ht | ht
  · have hU0 : depthLimit (by omega) U X = 0 :=
      hU.depthLimit_eq_zero_of_nonpos hd hu hN hc ht
    have hmax : max t 0 = 0 := max_eq_right ht
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, X i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hU0, show max (X ⟨0, by omega⟩) 0 = 0 from hmax]
    linarith
  · have htr_t : t < poleRadius (by omega) U := by linarith
    set T : ℝ := (t + poleRadius (by omega) U) / 2
    have hT : T < poleRadius (by omega) U := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    let x : ℕ → Site d := fun k => latticeApprox (scale d (N k)) X
    let l : ℕ → ℕ := fun k => ⌊t₀ * scale d (N k)⌋₊
    let p : ℕ → ℕ := fun k => l k / 3
    have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
      (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
    have hRinv : Tendsto (fun k => 1 / scale d (N k)) atTop (𝓝 0) :=
      hR.inv_tendsto_atTop.congr fun k => (one_div _).symm
    have hx_lim : Tendsto (fun k => scaledPosition d 0 (N k) (x k)) atTop (𝓝 X) :=
      tendsto_scaledPosition_latticeApprox (by omega) hN.tendsto_atTop X
    have hxi₀_div : Tendsto (fun k => (x k i₀ : ℝ) / scale d (N k)) atTop (𝓝 t) := by
      have h := ((EuclideanSpace.proj i₀).continuous.tendsto X).comp hx_lim
      refine h.congr fun k => ?_
      simp [scaledPosition, div_eq_inv_mul]
    have hl_div : Tendsto (fun k => (l k : ℝ) / scale d (N k)) atTop (𝓝 t₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRinv
      filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
      have hle : (l k : ℝ) / scale d (N k) ≤ t₀ :=
        (div_le_iff₀ hRpos).2 (Nat.floor_le (mul_nonneg ht0.le hRpos.le))
      have hgt : t₀ - 1 / scale d (N k) < (l k : ℝ) / scale d (N k) := by
        rw [lt_div_iff₀ hRpos, sub_mul, div_mul_cancel₀ _ hRpos.ne']
        linarith [Nat.lt_floor_add_one (t₀ * scale d (N k))]
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hx_floor : ∀ k, x k i₀ = ⌊scale d (N k) * t⌋ := fun k => by
      have hXi₀_nn : 0 ≤ X i₀ := ht.le
      simp [x, latticeApprox, hXi₀_nn, t]
    have hp_div : Tendsto (fun k => (p k : ℝ) / scale d (N k)) atTop (𝓝 (t₀ / 3)) := by
      have hlo : Tendsto (fun k => ((l k : ℝ) / scale d (N k)) / 3 - 1 / scale d (N k))
          atTop (𝓝 (t₀ / 3 - 0)) := (hl_div.div_const 3).sub hRinv
      rw [sub_zero] at hlo
      have hhi : Tendsto (fun k => ((l k : ℝ) / scale d (N k)) / 3) atTop (𝓝 (t₀ / 3)) :=
        hl_div.div_const 3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
        have hlt3 : (l k : ℝ) ≤ 3 * (p k : ℝ) + 3 := by
          have : l k ≤ 3 * p k + 3 := by dsimp [p]; omega
          exact_mod_cast this
        have hsub : ((l k : ℝ) / scale d (N k)) / 3 - 1 / scale d (N k) =
            ((l k : ℝ) - 3) / (3 * scale d (N k)) := by
          field_simp
        have hpr : (p k : ℝ) / scale d (N k) =
            (3 * (p k : ℝ)) / (3 * scale d (N k)) := by
          field_simp
        rw [hsub, hpr]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
        have hle3 : 3 * (p k : ℝ) ≤ (l k : ℝ) := by
          have : 3 * p k ≤ l k := by dsimp [p]; omega
          exact_mod_cast this
        rw [div_div, div_le_div_iff₀ hRpos (by positivity)]
        nlinarith
    -- Limit of the rescaled odometer at `x k`.
    have hU_x : Tendsto (fun k =>
        (depthOdometer (by omega) (u (N k)) (x k) : ℝ) / scale d (N k) ^ 2)
        atTop (𝓝 (depthLimit (by omega) U X)) := by
      have hcont := continuousAt_depthLimit_of_lt hd hc htr_t
      have h1 : Tendsto (fun k => depthLimit (by omega) U (scaledPosition d 0 (N k) (x k)))
          atTop (𝓝 (depthLimit (by omega) U X)) := hcont.tendsto.comp hx_lim
      have hdiff : Tendsto (fun k =>
          (depthOdometer (by omega) (u (N k)) (x k) : ℝ) / scale d (N k) ^ 2 -
            depthLimit (by omega) U (scaledPosition d 0 (N k) (x k))) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hR.eventually_gt_atTop 0,
          hU.eventually_abs_depthOdometer_sub_depthLimit_lt hd hu hN hc hT hε] with k hRpos hst
        have hle : scaledPosition d 0 (N k) (x k) i₀ ≤ T := by
          have hsc : scaledPosition d 0 (N k) (x k) i₀ = (x k i₀ : ℝ) / scale d (N k) := by
            simp [scaledPosition, div_eq_inv_mul]
          rw [hsc]
          have hfl : (x k i₀ : ℝ) ≤ scale d (N k) * t := by
            rw [hx_floor k]
            exact Int.floor_le (scale d (N k) * t)
          have : (x k i₀ : ℝ) / scale d (N k) ≤ t := by
            rw [div_le_iff₀ hRpos]
            linarith
          linarith
        simpa [Real.dist_eq] using hst (x k) hle
      simpa using hdiff.add h1
    -- Limit of the rescaled odometer on the axis at `(x k i₀, 0)`.
    have haxis_pos : Tendsto (fun k =>
        scaledPosition d 0 (N k) (x k i₀ • unitVec i₀))
        atTop (𝓝 (t • toEuclidean (unitVec i₀))) := by
      have hsmul : Tendsto (fun k => ((x k i₀ : ℝ) / scale d (N k)) • toEuclidean (unitVec i₀))
          atTop (𝓝 (t • toEuclidean (unitVec i₀))) := hxi₀_div.smul_const _
      refine hsmul.congr fun k => ?_
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp [scaledPosition, unitVec, div_eq_inv_mul]
      · simp [scaledPosition, unitVec, Pi.single_eq_of_ne hj]
    have hU_axis : Tendsto (fun k =>
        (depthOdometer (by omega) (u (N k)) (x k i₀ • unitVec i₀) : ℝ) / scale d (N k) ^ 2)
        atTop (𝓝 (depthLimit (by omega) U (t • toEuclidean (unitVec i₀)))) := by
      have hcont : ContinuousAt (depthLimit (by omega) U) (t • toEuclidean (unitVec i₀)) := by
        refine continuousAt_depthLimit_of_lt hd hc ?_
        simpa [i₀, unitVec] using htr_t
      have h1 := hcont.tendsto.comp haxis_pos
      have hdiff : Tendsto (fun k =>
          (depthOdometer (by omega) (u (N k)) (x k i₀ • unitVec i₀) : ℝ) / scale d (N k) ^ 2 -
            depthLimit (by omega) U (scaledPosition d 0 (N k) (x k i₀ • unitVec i₀)))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hR.eventually_gt_atTop 0,
          hU.eventually_abs_depthOdometer_sub_depthLimit_lt hd hu hN hc hT hε] with k hRpos hst
        have hle : scaledPosition d 0 (N k) (x k i₀ • unitVec i₀) i₀ ≤ T := by
          have hsc : scaledPosition d 0 (N k) (x k i₀ • unitVec i₀) i₀ =
              (x k i₀ : ℝ) / scale d (N k) := by
            simp [scaledPosition, unitVec, div_eq_inv_mul]
          rw [hsc]
          have hfl : (x k i₀ : ℝ) ≤ scale d (N k) * t := by
            rw [hx_floor k]
            exact Int.floor_le (scale d (N k) * t)
          have : (x k i₀ : ℝ) / scale d (N k) ≤ t := by
            rw [div_le_iff₀ hRpos]
            linarith
          linarith
        simpa [Real.dist_eq] using hst (x k i₀ • unitVec i₀) hle
      simpa using hdiff.add h1
    -- Limit of the rescaled transverse binomial sum.
    have hsum_lim : Tendsto (fun k =>
        (∑ i ∈ Finset.univ.erase i₀, (((x k i).natAbs + 1).choose 2 : ℝ)) / scale d (N k) ^ 2)
        atTop (𝓝 ((∑ i ∈ Finset.univ.erase i₀, X i ^ 2) / 2)) := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀, Tendsto (fun k =>
          (((x k i).natAbs + 1).choose 2 : ℝ) / scale d (N k) ^ 2)
          atTop (𝓝 (X i ^ 2 / 2)) := by
        intro i _
        have hcoord : Tendsto (fun k => (x k i : ℝ) / scale d (N k)) atTop (𝓝 (X i)) := by
          have h := ((EuclideanSpace.proj i).continuous.tendsto X).comp hx_lim
          refine h.congr fun k => ?_
          simp [scaledPosition, div_eq_inv_mul]
        have habs : Tendsto (fun k => ((x k i).natAbs : ℝ) / scale d (N k)) atTop (𝓝 |X i|) := by
          refine (continuous_abs.tendsto (X i) |>.comp hcoord).congr' ?_
          filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
          dsimp only [Function.comp_apply]
          rw [abs_div, abs_of_pos hRpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hsucc : Tendsto (fun k => (((x k i).natAbs : ℝ) + 1) / scale d (N k))
            atTop (𝓝 |X i|) := by
          have h := habs.add hRinv
          rw [add_zero] at h
          exact h.congr fun k => (add_div _ _ _).symm
        have hprod := (habs.mul hsucc).div_const 2
        have heq_lim : |X i| * |X i| / 2 = X i ^ 2 / 2 := by
          rw [← sq, sq_abs]
        rw [heq_lim] at hprod
        refine hprod.congr' ?_
        filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
        rw [cast_choose_two_succ]
        field_simp
      have hsum := tendsto_finsetSum (Finset.univ.erase i₀) hterm
      rw [← Finset.sum_div] at hsum
      exact hsum.congr fun k => (Finset.sum_div _ _ _).symm
    -- Combine via `le_of_tendsto_of_tendsto`.
    have hmid_lo : t < (t + t₀ / 3) / 2 := by linarith
    have hmid_hi : (t + t₀ / 3) / 2 < t₀ / 3 := by linarith
    have hlim_le : depthLimit (by omega) U (t • toEuclidean (unitVec i₀)) ≤
        depthLimit (by omega) U X + (∑ i ∈ Finset.univ.erase i₀, X i ^ 2) / 2 := by
      refine le_of_tendsto_of_tendsto hU_axis (hU_x.add hsum_lim) ?_
      filter_upwards [hR.eventually_gt_atTop 0,
        hxi₀_div.eventually (gt_mem_nhds hmid_lo),
        hp_div.eventually (lt_mem_nhds hmid_hi),
        hU.eventually_depthOdometer_axis_le_add_sum_choose hd hu hN hc ht0 htr hbound] with
        k hRpos hxk_lt hpk_gt hdisc
      have hx0 : 0 ≤ x k i₀ := by
        rw [hx_floor k]
        exact Int.floor_nonneg.2 (mul_nonneg hRpos.le ht.le)
      have hxp : x k i₀ ≤ (p k : ℤ) := by
        have hleR : (x k i₀ : ℝ) / scale d (N k) ≤ (p k : ℝ) / scale d (N k) := by linarith
        have hleR' : (x k i₀ : ℝ) ≤ (p k : ℝ) := (div_le_div_iff_of_pos_right hRpos).1 hleR
        exact_mod_cast hleR'
      have hnat := hdisc (x k) hx0 hxp
      have hreal : (depthOdometer (by omega) (u (N k)) (x k i₀ • unitVec i₀) : ℝ) ≤
          (depthOdometer (by omega) (u (N k)) (x k) : ℝ) +
            ∑ i ∈ Finset.univ.erase i₀, (((x k i).natAbs + 1).choose 2 : ℝ) := by
        exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hreal (sq_nonneg (scale d (N k)))
      simpa [add_div] using hdiv
    -- Conclude by Lemma 9.5 (`quad_le_depthLimit_axis`).
    have haxis := hU.quad_le_depthLimit_axis hd hu hN hc ht htr_t
    have hmax : max (X ⟨0, by omega⟩) 0 = t := max_eq_left ht.le
    rw [hmax]
    linarith

/-- Equivalent form of **Lemma 9.7**: for `t₀ ∈ (0, r_K)` satisfying (9.5) and `X_1 < t₀ / 3`,
`X_1² / 2 ≤ (Ũ(X) - (2d - 1) (X_1)_+² / 2) + ‖X‖² / 2`. -/
theorem IsOdometerLimitZd.half_first_sq_le_depthLimit_sub_quad_add_half_norm_sq (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hc : ContinuousOn U {0}ᶜ) {t₀ : ℝ} (ht0 : 0 < t₀) (htr : t₀ < poleRadius (by omega) U)
    (hbound : HasTransverseQuadBound (by omega) U t₀) {X : Space d}
    (hX : X ⟨0, by omega⟩ < t₀ / 3) :
    X ⟨0, by omega⟩ ^ 2 / 2 ≤
      depthLimit (by omega) U X - (2 * d - 1 : ℝ) * max (X ⟨0, by omega⟩) 0 ^ 2 / 2 +
        ‖X‖ ^ 2 / 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hnorm : ‖X‖ ^ 2 = X i₀ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, X i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin d => ‖X i‖ ^ 2)
      (Finset.mem_univ i₀)
    rw [← hsplit]
    simp [Real.norm_eq_abs]
  have h97 := hU.neg_transverse_sq_le_depthLimit_sub_quad hd hu hN hc ht0 htr hbound hX
  linarith

end Step3

end SandpileBall
