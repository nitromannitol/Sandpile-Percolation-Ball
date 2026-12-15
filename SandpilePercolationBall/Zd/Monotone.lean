import SandpilePercolationBall.Zd.Basic

/-!
# The sandpile on `ℤ^d`: monotonicity of the odometer function

Lemma 9.2 (second part): for every `i`, the odometer function `u_n` of `n δ_0` on `ℤ^d` is
nonincreasing in `|x_i|` when the other coordinates are fixed.

The proof compares `u_n` with its reflection in a hyperplane by the least action principle
(Aleksandrov–Swaminathan, Theorem 4.6). Let `ρ` be the reflection `(ρ x)_i = 2k + 1 - x_i` in the
hyperplane `{x_i = k + 1/2}`, `k ≥ 0`, and `ũ = u_n ∘ ρ`. Put `v = min (u_n, ũ)` on the far side
`{x_i ≥ k + 1}` and `v = u_n` on the near side. Then `n δ_0 + Δ v ≤ 2d - 1` everywhere, so
`u_n ≤ v` and hence `u_n (x) ≤ u_n (ρ x)` for `x_i ≥ k + 1`. The same argument for the reflection
`x_i ↦ -x_i`, which fixes the origin, shows that `u_n` is symmetric in `x_i`.

## Main results

* `IsOdometer.le_reflect`: `u_n x ≤ u_n (ρ x)` on the far side of the hyperplane `{x_i = k + 1/2}`.
* `IsOdometer.apply_reflect_zero`: `u_n` is invariant under `x_i ↦ -x_i`.
* `IsOdometer.apply_add_unitVec_le`: `u_n (x + eᵢ) ≤ u_n x` if `x_i ≥ 0`.
* `IsOdometer.apply_le_of_abs_le`: `u_n y ≤ u_n x` if `|x_i| ≤ |y_i|` and the other coordinates
  agree.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### The reflection -/

/-- The reflection `x_i ↦ m - x_i` of `ℤ^d` in the `i`-th coordinate, other coordinates fixed. -/
def reflect (i : Fin d) (m : ℤ) (x : Site d) : Site d := Function.update x i (m - x i)

section Reflect

variable {i : Fin d} {m : ℤ}

lemma reflect_apply (x : Site d) (j : Fin d) :
    reflect i m x j = if j = i then m - x i else x j := by
  simp [reflect, Function.update_apply]

lemma reflect_apply_self (x : Site d) : reflect i m x i = m - x i := by
  simp [reflect_apply]

lemma reflect_apply_of_ne (x : Site d) {j : Fin d} (hj : j ≠ i) : reflect i m x j = x j := by
  simp [reflect_apply, hj]

lemma reflect_reflect (x : Site d) : reflect i m (reflect i m x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [reflect_apply]
  · simp [reflect_apply, hj]

lemma reflect_injective : Function.Injective (reflect i m) :=
  Function.LeftInverse.injective fun x => reflect_reflect x

lemma reflect_zero_zero : reflect i 0 (0 : Site d) = 0 := by
  funext j
  by_cases hj : j = i <;> simp [reflect_apply, hj]

lemma reflect_add_unitVec_of_ne (x : Site d) {j : Fin d} (hj : j ≠ i) :
    reflect i m (x + unitVec j) = reflect i m x + unitVec j := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [reflect_apply, unitVec, Ne.symm hj]
  · simp [reflect_apply, hl]

lemma reflect_sub_unitVec_of_ne (x : Site d) {j : Fin d} (hj : j ≠ i) :
    reflect i m (x - unitVec j) = reflect i m x - unitVec j := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [reflect_apply, unitVec, Ne.symm hj]
  · simp [reflect_apply, hl]

lemma reflect_add_unitVec_self (x : Site d) :
    reflect i m (x + unitVec i) = reflect i m x - unitVec i := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [reflect_apply, unitVec]
    ring
  · simp [reflect_apply, hl, unitVec]

lemma reflect_sub_unitVec_self (x : Site d) :
    reflect i m (x - unitVec i) = reflect i m x + unitVec i := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [reflect_apply, unitVec]
    ring
  · simp [reflect_apply, hl, unitVec]

/-- The Laplacian on `ℤ^d` commutes with the reflections in the coordinate hyperplanes. -/
theorem laplacian_allOpen_comp_reflect (h : Site d → ℤ) (x : Site d) :
    laplacian (allOpen d) (fun y => h (reflect i m y)) x =
      laplacian (allOpen d) h (reflect i m x) := by
  rw [laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [reflect_add_unitVec_self, reflect_sub_unitVec_self]
    simp only [two_nsmul]
    abel
  · rw [reflect_add_unitVec_of_ne _ hj, reflect_sub_unitVec_of_ne _ hj]

end Reflect

/-! ### Reflection in a hyperplane and least action -/

section LeastAction

variable {n : ℕ} {u : Site d → ℕ}

/-- If `y` is a neighbour of `x`, with `x` on the far side `{x_i ≥ k + 1}` and `y` on the near side
`{y_i ≤ k}` of the hyperplane `{x_i = k + 1/2}`, then `y` is the reflection of `x`. -/
lemma eq_reflect_of_openAdj {i : Fin d} {k : ℤ} {x y : Site d}
    (hxy : OpenAdj (allOpen d) x y) (hx : k + 1 ≤ x i) (hy : y i ≤ k) :
    y = reflect i (2 * k + 1) x := by
  obtain ⟨j, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ := hxy
  · exfalso
    have h0 : (0 : ℤ) ≤ unitVec j i := by
      simp only [unitVec, Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply] at hy
    omega
  · have hji : j = i := by
      by_contra hji
      have h0 : unitVec j i = 0 := by simp [unitVec, Ne.symm hji]
      simp only [Pi.add_apply, h0] at hx
      omega
    have hx' : k + 1 ≤ y i + 1 := by simpa [hji, unitVec] using hx
    have hyi : y i = k := by omega
    funext l
    by_cases hl : l = i
    · rw [reflect_apply]
      simp [hji, unitVec, hl]
      omega
    · rw [reflect_apply]
      simp [unitVec, hji, hl]

/-- **Reflection step.** Let `u` be the odometer function of `n δ_0` on `ℤ^d` and `k ≥ 0`. On the
far side `{x_i ≥ k + 1}` of the hyperplane `{x_i = k + 1/2}`, `u x ≤ u (ρ x)`, where `ρ` is the
reflection `x_i ↦ 2k + 1 - x_i`. -/
theorem IsOdometer.le_reflect (hu : IsOdometer (allOpen d) 0 n u) (i : Fin d) {k : ℤ}
    (hk : 0 ≤ k) {x : Site d} (hx : k + 1 ≤ x i) : u x ≤ u (reflect i (2 * k + 1) x) := by
  have hd : 1 ≤ d := Fin.pos i
  set ρ : Site d → Site d := reflect i (2 * k + 1) with hρ
  have hη : ∀ y, pointMass 0 n y - laplacian (allOpen d) (fun z => (u z : ℤ)) y ≤ 2 * d - 1 :=
    fun y => by
      have := hu.heights_le_allOpen hd y
      rwa [heights, Pi.sub_apply] at this
  let v : Site d → ℕ := fun y => if k + 1 ≤ y i then min (u y) (u (ρ y)) else u y
  have hvu : ∀ y, v y ≤ u y := fun y => by
    simp only [v]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hvρ : ∀ y, k + 1 ≤ y i → v y ≤ u (ρ y) := fun y hy => by
    simp only [v, hy, ↓reduceIte]
    exact min_le_right _ _
  have hv : ∀ y, pointMass 0 n y - laplacian (allOpen d) (fun z => (v z : ℤ)) y ≤ 2 * d - 1 := by
    intro y
    by_cases hcase : k + 1 ≤ y i ∧ u (ρ y) < u y
    · obtain ⟨hy, hlt⟩ := hcase
      have hvy : v y = u (ρ y) := by
        simp only [v, hy, ↓reduceIte]
        exact min_eq_right hlt.le
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at hy
        omega
      have hmain : laplacian (allOpen d) (fun z => (u (ρ z) : ℤ)) y ≤
          laplacian (allOpen d) (fun z => (v z : ℤ)) y := by
        refine laplacian_le_laplacian_of_eq_of_le (by simp [hvy]) fun z hz => ?_
        by_cases hzi : k + 1 ≤ z i
        · exact_mod_cast hvρ z hzi
        · have hzy : z = ρ y := eq_reflect_of_openAdj hz hy (by omega)
          have hρz : ρ z = y := by rw [hzy, hρ, reflect_reflect]
          have hvz : v z = u z := by simp only [v, hzi, ↓reduceIte]
          have : u z ≤ u (ρ z) := by
            rw [hρz, hzy]
            exact hlt.le
          have hh : (v z : ℤ) ≤ u (ρ z) := by
            rw [hvz]
            exact_mod_cast this
          exact hh
      have h1 := hη (ρ y)
      rw [← laplacian_allOpen_comp_reflect (fun z => (u z : ℤ))] at h1
      have h2 : pointMass 0 n y ≤ pointMass 0 n (ρ y) := by
        rw [pointMass_apply_of_ne hy0]
        unfold pointMass
        split_ifs <;> simp
      simp only [hρ] at hmain h1 h2 ⊢
      linarith
    · have hvy : v y = u y := by
        simp only [v]
        split_ifs with h
        · refine min_eq_left ?_
          by_contra hlt
          exact hcase ⟨h, not_le.1 hlt⟩
        · rfl
      have hmain : laplacian (allOpen d) (fun z => (u z : ℤ)) y ≤
          laplacian (allOpen d) (fun z => (v z : ℤ)) y := by
        refine laplacian_le_laplacian_of_eq_of_le (by simp [hvy]) fun z _ => ?_
        exact_mod_cast hvu z
      have h1 := hη y
      linarith
  have := hu.le_of_laplacian_le hv x
  have h3 : u x ≤ v x := this
  simp only [v, hx, ↓reduceIte] at h3
  exact (le_min_iff.1 h3).2

/-- **Symmetry.** The odometer function of `n δ_0` on `ℤ^d` is invariant under the reflection
`x_i ↦ -x_i`. -/
theorem IsOdometer.apply_reflect_zero (hu : IsOdometer (allOpen d) 0 n u) (i : Fin d)
    (x : Site d) : u (reflect i 0 x) = u x := by
  have hd : 1 ≤ d := Fin.pos i
  have hv : ∀ y, pointMass 0 n y -
      laplacian (allOpen d) (fun z => ((fun w => u (reflect i 0 w)) z : ℤ)) y ≤ 2 * d - 1 := by
    intro y
    have h1 := hu.heights_le_allOpen hd (reflect i 0 y)
    rw [heights, Pi.sub_apply] at h1
    have h2 : pointMass 0 n (reflect i 0 y) = pointMass 0 n y := by
      unfold pointMass
      have : reflect i 0 y = 0 ↔ y = 0 := by
        refine ⟨fun h => reflect_injective (i := i) (m := 0) ?_, ?_⟩
        · rw [h, reflect_zero_zero]
        · rintro rfl
          exact reflect_zero_zero
      simp only [this]
    rw [← laplacian_allOpen_comp_reflect (fun z => (u z : ℤ))] at h1
    rw [h2] at h1
    exact h1
  have key : u ≤ fun w => u (reflect i 0 w) := hu.le_of_laplacian_le hv
  exact le_antisymm (by simpa [reflect_reflect] using key (reflect i 0 x)) (key x)

/-- One step of the monotonicity: `u (x + eᵢ) ≤ u x` if `x_i ≥ 0`. This is the reflection step
with `k = x_i`. -/
theorem IsOdometer.apply_add_unitVec_le (hu : IsOdometer (allOpen d) 0 n u) (i : Fin d)
    {x : Site d} (hx : 0 ≤ x i) : u (x + unitVec i) ≤ u x := by
  have h := hu.le_reflect i hx (x := x + unitVec i) (by simp [unitVec])
  have hρ : reflect i (2 * x i + 1) (x + unitVec i) = x := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp [reflect_apply, unitVec]
      ring
    · simp [reflect_apply, hl, unitVec]
  rwa [hρ] at h

/-- **Monotonicity of the odometer function** (Lemma 9.2). For every `i`, the odometer function of
`n δ_0` on `ℤ^d` is nonincreasing in `|x_i|` when the other coordinates are fixed. -/
theorem IsOdometer.apply_le_of_abs_le (hu : IsOdometer (allOpen d) 0 n u) (i : Fin d)
    {x y : Site d} (hxy : ∀ j, j ≠ i → y j = x j) (h : |x i| ≤ |y i|) : u y ≤ u x := by
  have habs : ∀ z : Site d, u (Function.update z i |z i|) = u z := by
    intro z
    rcases le_or_gt 0 (z i) with hz | hz
    · rw [abs_of_nonneg hz, Function.update_eq_self]
    · have : Function.update z i |z i| = reflect i 0 z := by
        simp [reflect, abs_of_neg hz]
      rw [this, hu.apply_reflect_zero]
  have hmono : ∀ (m : ℕ) (z : Site d), 0 ≤ z i → u (z + m • unitVec i) ≤ u z := by
    intro m
    induction m with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hz
      have hz' : 0 ≤ (z + m • unitVec i) i := by simp [unitVec]; omega
      calc u (z + (m + 1) • unitVec i) = u ((z + m • unitVec i) + unitVec i) := by
            rw [succ_nsmul, add_assoc]
        _ ≤ u (z + m • unitVec i) := hu.apply_add_unitVec_le i hz'
        _ ≤ u z := ih z hz
  have hy : Function.update y i |y i| =
      Function.update x i |x i| + (|y i| - |x i|).toNat • unitVec i := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp [unitVec]
      omega
    · simp [hl, hxy l hl, unitVec]
  rw [← habs x, ← habs y, hy]
  exact hmono _ _ (by simp [abs_nonneg])

end LeastAction

end SandpileBall
