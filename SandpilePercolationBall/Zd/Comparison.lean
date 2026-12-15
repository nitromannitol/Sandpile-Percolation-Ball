import SandpilePercolationBall.Zd.Basic

/-!
# The sandpile on `ℤ^d`: comparison with a test function

Let `u = u_n` be the odometer function of `n δ_0` on `ℤ^d`. In the sign convention of the
repository, `laplacian (allOpen d)` is `-Δ`; in comments `Δ` has the standard sign.

## Main results

* `IsOdometer.le_on_of_laplacian_le` (Lemma 9.1): let `D ⊂ ℤ^d ∖ {0}`, possibly infinite, and
  let `φ : ℤ^d → {0, 1, 2, …}`. Suppose that at every `x ∈ D` with `φ x < u x` we have
  `Δ φ (x) ≤ 2d - 1`, and `u y ≤ φ y` for every neighbor `y ∉ D` of `x`. Then `u ≤ φ` on `D`.
* `IsOdometer.comp_signedPerm` (Lemma 9.2, first part): `u ∘ 𝒮 = u` for every signed
  permutation `𝒮` of the coordinates of `ℤ^d`, where `signedPerm σ ε` is
  `x ↦ (i ↦ ε i * x (σ i))`.
-/

namespace SandpileBall

variable {d : ℕ} {n : ℕ} {u : Site d → ℕ}

/-! ### Lemma 9.1 -/

/-- **Lemma 9.1.** Let `u` be the odometer function of `n δ_0` on `ℤ^d`, let `D` be a set of
sites not containing `0` (possibly infinite), and let `φ : ℤ^d → {0, 1, 2, …}`. Suppose that at
every `x ∈ D` with `φ x < u x` we have `Δ φ (x) ≤ 2d - 1`, and `u y ≤ φ y` for every neighbor
`y ∉ D` of `x`. Then `u ≤ φ` on `D`. In the sign convention of `laplacian`, the bound
`Δ φ (x) ≤ 2d - 1` is `-(laplacian (allOpen d) φ x) ≤ 2 * d - 1`. -/
theorem IsOdometer.le_on_of_laplacian_le (hu : IsOdometer (allOpen d) 0 n u) {D : Set (Site d)}
    (h0 : (0 : Site d) ∉ D) {φ : Site d → ℕ}
    (hφ : ∀ x ∈ D, φ x < u x →
      -laplacian (allOpen d) (fun y => (φ y : ℤ)) x ≤ 2 * d - 1 ∧
        ∀ y, OpenAdj (allOpen d) x y → y ∉ D → u y ≤ φ y) :
    ∀ x ∈ D, u x ≤ φ x := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro x hx
    exact absurd (Subsingleton.elim x 0 ▸ hx) h0
  -- `v = min u φ` on `D` and `v = u` off `D`
  let v : Site d → ℕ := fun y => if y ∈ D then min (u y) (φ y) else u y
  have hvu : ∀ y, v y ≤ u y := fun y => by
    by_cases hy : y ∈ D <;> simp [v, hy]
  have hv : ∀ x, pointMass 0 n x - laplacian (allOpen d) (fun y => (v y : ℤ)) x ≤ 2 * d - 1 := by
    intro x
    by_cases hx : x ∈ D ∧ φ x < u x
    · -- `v x = φ x < u x`: compare `v` with `φ`
      obtain ⟨hxD, hxφ⟩ := hx
      obtain ⟨hlap, hnb⟩ := hφ x hxD hxφ
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxD)
      have hvx : v x = φ x := by simp [v, hxD, hxφ.le]
      have hle : laplacian (allOpen d) (fun y => (φ y : ℤ)) x ≤
          laplacian (allOpen d) (fun y => (v y : ℤ)) x := by
        refine laplacian_le_laplacian_of_eq_of_le (by simp [hvx]) fun y hy => ?_
        by_cases hyD : y ∈ D
        · have : v y ≤ φ y := by simp [v, hyD]
          exact_mod_cast this
        · have : v y ≤ φ y := by
            simp only [v, hyD, ite_false]
            exact hnb y hy hyD
          exact_mod_cast this
      rw [pointMass_apply_of_ne hx0]
      linarith
    · -- `v x = u x` and `v ≤ u`: compare `u` with `v`
      have hvx : v x = u x := by
        by_cases hxD : x ∈ D
        · have : ¬ φ x < u x := fun h => hx ⟨hxD, h⟩
          simp [v, hxD, not_lt.1 this]
        · simp [v, hxD]
      have hle : laplacian (allOpen d) (fun y => (u y : ℤ)) x ≤
          laplacian (allOpen d) (fun y => (v y : ℤ)) x :=
        laplacian_le_laplacian_of_eq_of_le (by simp [hvx]) fun y _ => by exact_mod_cast hvu y
      have := hu.heights_le_allOpen hd x
      simp only [heights, Pi.sub_apply] at this
      linarith
  have huv : u ≤ v := hu.le_of_laplacian_le hv
  intro x hx
  have := huv x
  simp only [v, hx, ite_true] at this
  exact (le_min_iff.1 this).2

/-! ### Lemma 9.2: signed permutations -/

/-- The signed permutation `x ↦ (i ↦ ε i * x (σ i))` of the coordinates of `ℤ^d`, as an additive
map. Here `σ` permutes the coordinates and `ε i = ±1`. -/
def signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) : Site d →+ Site d where
  toFun x i := (ε i : ℤ) * x (σ i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

@[simp]
lemma signedPerm_apply (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x : Site d) (i : Fin d) :
    signedPerm σ ε x i = (ε i : ℤ) * x (σ i) := rfl

/-- The inverse of a signed permutation is the signed permutation `signedPerm σ.symm ε'`, where
`ε' j = (ε (σ⁻¹ j))⁻¹`. -/
lemma signedPerm_symm_signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x : Site d) :
    signedPerm σ.symm (fun j => (ε (σ.symm j))⁻¹) (signedPerm σ ε x) = x := by
  ext j
  simp only [signedPerm_apply, Equiv.apply_symm_apply]
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

lemma signedPerm_eq_zero_iff (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) {x : Site d} :
    signedPerm σ ε x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rw [← signedPerm_symm_signedPerm σ ε x, h, map_zero]

/-- A signed permutation sends the unit vector `eᵢ` to `±e_{σ⁻¹ i}`. -/
lemma signedPerm_unitVec (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (i : Fin d) :
    signedPerm σ ε (unitVec i) = Pi.single (σ.symm i) ((ε (σ.symm i) : ℤˣ) : ℤ) := by
  ext j
  simp only [signedPerm_apply, unitVec, Pi.single_apply]
  by_cases h : j = σ.symm i
  · subst h
    simp
  · have : σ j ≠ i := fun hj => h (by rw [← hj]; simp)
    simp [h, this]

/-- The Laplacian on `ℤ^d` commutes with signed permutations. -/
lemma laplacian_allOpen_comp_signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (h : Site d → ℤ) (x : Site d) :
    laplacian (allOpen d) (fun y => h (signedPerm σ ε y)) x =
      laplacian (allOpen d) h (signedPerm σ ε x) := by
  rw [laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum]
  simp only [map_add, map_sub]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signedPerm_unitVec, Equiv.symm_apply_apply]
  rcases Int.units_eq_one_or (ε i) with hc | hc
  · rw [hc]
    simp [unitVec]
  · rw [hc]
    have : Pi.single i (((-1 : ℤˣ) : ℤ)) = -unitVec i := by
      ext j
      simp only [unitVec, Pi.single_apply, Pi.neg_apply]
      split_ifs <;> simp
    rw [this, ← sub_eq_add_neg, sub_neg_eq_add]
    abel

/-- `u ≤ u ∘ 𝒮` for every signed permutation `𝒮`, by the least action principle. -/
lemma IsOdometer.le_comp_signedPerm (hu : IsOdometer (allOpen d) 0 n u)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) : u ≤ fun x => u (signedPerm σ ε x) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro x
    simp [Subsingleton.elim (signedPerm σ ε x) x]
  refine hu.le_of_laplacian_le fun x => ?_
  have h := hu.heights_le_allOpen hd (signedPerm σ ε x)
  simp only [heights, Pi.sub_apply] at h
  rw [laplacian_allOpen_comp_signedPerm σ ε (fun y => (u y : ℤ)) x]
  have : pointMass (0 : Site d) n (signedPerm σ ε x) = pointMass 0 n x := by
    simp [pointMass, signedPerm_eq_zero_iff]
  linarith

/-- **Lemma 9.2, first part.** The odometer function `u_n` of `n δ_0` on `ℤ^d` is invariant under
every signed permutation `𝒮` of the coordinates: `u_n ∘ 𝒮 = u_n`. -/
theorem IsOdometer.comp_signedPerm (hu : IsOdometer (allOpen d) 0 n u)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x : Site d) :
    u (signedPerm σ ε x) = u x := by
  refine le_antisymm ?_ (hu.le_comp_signedPerm σ ε x)
  have := hu.le_comp_signedPerm σ.symm (fun j => (ε (σ.symm j))⁻¹) (signedPerm σ ε x)
  simpa only [signedPerm_symm_signedPerm] using this

end SandpileBall
