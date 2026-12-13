import SandpilePercolationBall.Percolation.Basic

/-!
# Algebra of the graph Laplacian

The graph Laplacian of the open bonds, `laplacian ω h x = ∑_{y ∼ x} (h x - h y)`, is linear in
`h`, and its value at `x` only involves `h` at `x` and at the open neighbours of `x`.

Summing the Laplacian over a finite set `A`, the contribution of every open bond with both
endpoints in `A` cancels, since it enters once with each sign. What remains is the *flux*
through the boundary of `A`: the sum over the open bonds joining a site `w ∈ A` to a site
`w' ∉ A` of `h w - h w'`. In particular, a finitely supported function has a *neutral*
Laplacian: its Laplacian sums to zero over every finite set outside of which it vanishes.

## Main results

* `laplacian_congr`: the Laplacian at `x` only depends on the values at `x` and at its open
  neighbours.
* `laplacian_add_apply`, `laplacian_sub_apply`, `laplacian_neg_apply`, `laplacian_smul_apply`,
  `laplacian_mul_const_apply`, `laplacian_const_mul_apply`, `laplacian_finset_sum_apply`,
  `laplacian_const`: linearity.
* `sum_laplacian_eq_sum_boundary`: the flux identity.
* `sum_laplacian_eq_zero_of_subset`, `sum_laplacian_eq_zero`: neutrality of the Laplacian of a
  finitely supported function.
-/

namespace SandpileBall

variable {d : ℕ} {G : Type*} [AddCommGroup G]

/-- An open bond is either `(x, i)`, joining `x` to `x + eᵢ`, or `(x - eᵢ, i)`, joining `x` to
`x - eᵢ`. -/
lemma OpenAdj.exists_eq_add_or_eq_sub {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) :
    ∃ i : Fin d, y = x + unitVec i ∨ y = x - unitVec i := by
  obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · exact ⟨i, Or.inl rfl⟩
  · exact ⟨i, Or.inr (add_sub_cancel_right y (unitVec i)).symm⟩

lemma openAdj_add_unitVec {ω : Config d} {x : Site d} {i : Fin d} (h : ω (x, i) = true) :
    OpenAdj ω x (x + unitVec i) :=
  ⟨i, Or.inl ⟨rfl, h⟩⟩

lemma openAdj_sub_unitVec {ω : Config d} {x : Site d} {i : Fin d}
    (h : ω (x - unitVec i, i) = true) : OpenAdj ω x (x - unitVec i) :=
  ⟨i, Or.inr ⟨(sub_add_cancel x (unitVec i)).symm, h⟩⟩

/-- The Laplacian at `x` only depends on the values at `x` and at the open neighbours of `x`. -/
lemma laplacian_congr {ω : Config d} {f g : Site d → G} {x : Site d} (hx : f x = g x)
    (h : ∀ y, OpenAdj ω x y → f y = g y) : laplacian ω f x = laplacian ω g x := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · split_ifs with hb
    · rw [hx, h _ (openAdj_add_unitVec hb)]
    · rfl
  · split_ifs with hb
    · rw [hx, h _ (openAdj_sub_unitVec hb)]
    · rfl

/-! ### Linearity -/

/-- The Laplacian is additive. -/
lemma laplacian_add_apply (ω : Config d) (f g : Site d → G) (x : Site d) :
    laplacian ω (fun z => f z + g z) x = laplacian ω f x + laplacian ω g x := by
  unfold laplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs <;> abel

/-- The Laplacian is additive. -/
lemma laplacian_sub_apply (ω : Config d) (f g : Site d → G) (x : Site d) :
    laplacian ω (fun z => f z - g z) x = laplacian ω f x - laplacian ω g x := by
  unfold laplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs <;> abel

/-- The Laplacian commutes with negation. -/
lemma laplacian_neg_apply (ω : Config d) (f : Site d → G) (x : Site d) :
    laplacian ω (fun z => -f z) x = -laplacian ω f x := by
  unfold laplacian
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs <;> abel

/-- The Laplacian of a constant function vanishes. -/
lemma laplacian_const (ω : Config d) (c : G) (x : Site d) :
    laplacian ω (fun _ => c) x = 0 := by
  unfold laplacian
  exact Finset.sum_eq_zero fun i _ => by simp

/-- The Laplacian commutes with scalar multiplication. -/
lemma laplacian_smul_apply {M : Type*} [DistribSMul M G] (ω : Config d) (c : M)
    (f : Site d → G) (x : Site d) :
    laplacian ω (fun z => c • f z) x = c • laplacian ω f x := by
  unfold laplacian
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs <;> simp only [smul_add, smul_sub, smul_zero]

/-- The Laplacian commutes with multiplication by a constant on the right. -/
lemma laplacian_mul_const_apply {R : Type*} [NonUnitalNonAssocRing R] (ω : Config d)
    (f : Site d → R) (c : R) (x : Site d) :
    laplacian ω (fun z => f z * c) x = laplacian ω f x * c := by
  unfold laplacian
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs <;> simp only [add_mul, sub_mul, zero_mul]

/-- The Laplacian commutes with multiplication by a constant on the left. -/
lemma laplacian_const_mul_apply {R : Type*} [NonUnitalNonAssocRing R] (ω : Config d) (c : R)
    (f : Site d → R) (x : Site d) :
    laplacian ω (fun z => c * f z) x = c * laplacian ω f x :=
  laplacian_smul_apply ω c f x

/-- The Laplacian of a finite sum is the sum of the Laplacians. -/
lemma laplacian_finset_sum_apply {ι : Type*} (ω : Config d) (s : Finset ι)
    (f : ι → Site d → G) (x : Site d) :
    laplacian ω (fun z => ∑ j ∈ s, f j z) x = ∑ j ∈ s, laplacian ω (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using laplacian_const ω (0 : G) x
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [laplacian_add_apply, ih]

/-! ### The flux identity -/

/-- **Flux identity.** The sum of the Laplacian over a finite set `A` is the flux of `h` through
the boundary of `A`: the sum, over the open bonds joining a site `w ∈ A` to a site `w' ∉ A`, of
`h w - h w'`. Each such bond is either `(w, i)` with `w' = w + eᵢ` or `(w - eᵢ, i)` with
`w' = w - eᵢ`. -/
theorem sum_laplacian_eq_sum_boundary (ω : Config d) (A : Finset (Site d)) (h : Site d → G) :
    ∑ w ∈ A, laplacian ω h w =
      ∑ w ∈ A, ∑ i : Fin d,
        ((if ω (w, i) ∧ w + unitVec i ∉ A then h w - h (w + unitVec i) else 0) +
          (if ω (w - unitVec i, i) ∧ w - unitVec i ∉ A then h w - h (w - unitVec i)
            else 0)) := by
  -- `φ i w` is the flux of `h` along the bond `(w, i)`, from `w` to `w + eᵢ`.
  set φ : Fin d → Site d → G := fun i w => if ω (w, i) then h w - h (w + unitVec i) else 0
    with hφ
  have hlap : ∀ w, laplacian ω h w = ∑ i, (φ i w - φ i (w - unitVec i)) := by
    intro w
    unfold laplacian
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hφ, sub_add_cancel]
    split_ifs <;> abel
  have hbd : ∀ w i,
      ((if ω (w, i) ∧ w + unitVec i ∉ A then h w - h (w + unitVec i) else 0) +
        (if ω (w - unitVec i, i) ∧ w - unitVec i ∉ A then h w - h (w - unitVec i) else 0)) =
      (if w + unitVec i ∉ A then φ i w else 0) -
        (if w - unitVec i ∉ A then φ i (w - unitVec i) else 0) := by
    intro w i
    simp only [hφ, sub_add_cancel]
    by_cases h₁ : ω (w, i) <;> by_cases h₂ : w + unitVec i ∈ A <;>
      by_cases h₃ : ω (w - unitVec i, i) <;> by_cases h₄ : w - unitVec i ∈ A <;>
      simp [h₁, h₂, h₃, h₄, sub_sub_eq_add_sub, add_sub_assoc]
  clear_value φ
  simp only [hlap, hbd]
  rw [Finset.sum_comm, Finset.sum_comm (s := A)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not A (fun w => w + unitVec i ∉ A) (φ i),
    ← Finset.sum_filter_add_sum_filter_not A (fun w => w - unitVec i ∉ A)
      (fun w => φ i (w - unitVec i)),
    ← Finset.sum_filter (fun w => w + unitVec i ∉ A),
    ← Finset.sum_filter (fun w => w - unitVec i ∉ A)]
  -- The bonds with both endpoints in `A` contribute twice, with opposite signs.
  have hint : ∑ w ∈ A with ¬w + unitVec i ∉ A, φ i w =
      ∑ w ∈ A with ¬w - unitVec i ∉ A, φ i (w - unitVec i) := by
    refine Finset.sum_nbij' (· + unitVec i) (· - unitVec i) ?_ ?_ ?_ ?_ ?_ <;>
      intro w hw <;> simp_all
  rw [hint]
  abel

/-- **Neutrality.** If `u` vanishes outside a finite set `A`, its Laplacian sums to zero over
every finite set `B` containing `A` and all open neighbours of `A`. -/
theorem sum_laplacian_eq_zero_of_subset {ω : Config d} {A B : Finset (Site d)}
    {u : Site d → G} (hu : ∀ z ∉ A, u z = 0) (hAB : A ⊆ B)
    (hB : ∀ w ∈ A, ∀ z, OpenAdj ω w z → z ∈ B) : ∑ w ∈ B, laplacian ω u w = 0 := by
  rw [sum_laplacian_eq_sum_boundary]
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun i _ => ?_
  -- A bond leaving `B` has no endpoint in `A`, so `u` vanishes at both endpoints.
  have key : ∀ z, OpenAdj ω w z → z ∉ B → u w - u z = 0 := by
    intro z hwz hz
    have hwA : w ∉ A := fun hw => hz (hB w hw z hwz)
    have hzA : z ∉ A := fun hzA => hz (hAB hzA)
    rw [hu w hwA, hu z hzA, sub_zero]
  rw [add_eq_zero_iff_eq_neg]
  split_ifs with h₁ h₂ h₂
  · rw [key _ (openAdj_add_unitVec h₁.1) h₁.2, key _ (openAdj_sub_unitVec h₂.1) h₂.2, neg_zero]
  · rw [key _ (openAdj_add_unitVec h₁.1) h₁.2, neg_zero]
  · rw [key _ (openAdj_sub_unitVec h₂.1) h₂.2, neg_zero]
  · rw [neg_zero]

/-- **Neutrality.** If `u` vanishes outside a finite set and its Laplacian vanishes outside a
finite set `S`, then the Laplacian of `u` sums to zero over `S`. -/
theorem sum_laplacian_eq_zero {ω : Config d} {A S : Finset (Site d)} {u : Site d → G}
    (hu : ∀ z ∉ A, u z = 0) (hS : ∀ z ∉ S, laplacian ω u z = 0) :
    ∑ w ∈ S, laplacian ω u w = 0 := by
  -- `B` contains `S`, `A` and every lattice neighbour of `A`.
  set B : Finset (Site d) := S ∪ (A ∪ A.biUnion fun w =>
    Finset.univ.image (fun i => w + unitVec i) ∪ Finset.univ.image (fun i => w - unitVec i))
  have hAB : A ⊆ B := fun w hw => Finset.mem_union_right _ (Finset.mem_union_left _ hw)
  have hB : ∀ w ∈ A, ∀ z, OpenAdj ω w z → z ∈ B := by
    intro w hw z hwz
    obtain ⟨i, hi⟩ := hwz.exists_eq_add_or_eq_sub
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hw, ?_⟩))
    rcases hi with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := _)) fun z _ hz => hS z hz]
  exact sum_laplacian_eq_zero_of_subset hu hAB hB

end SandpileBall
