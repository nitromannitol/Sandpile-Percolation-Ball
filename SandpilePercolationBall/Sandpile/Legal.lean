import SandpilePercolationBall.Sandpile.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Legal firing sequences

This file develops the calculus of firings for the sandpile on the infinite cluster.

## The Laplacian

* `laplacian_add`, `laplacian_sub`: the Laplacian is additive.
* `laplacian_apply_nonpos`, `laplacian_apply_le_neg`: if `w ≥ 0` vanishes at `x`, then
  `laplacian ω w x ≤ 0`, and `laplacian ω w x ≤ -w y` for every open neighbour `y` of `x`.
* `laplacian_indicator_apply_self`: firing `x` removes `degree ω x` grains from `x`.
* `hasFiniteSupport_laplacian`, `finsum_laplacian`: for finitely supported `w`, the Laplacian is
  finitely supported and has total sum `0` (firings conserve grains).

## Legal sequences

* `finalConfig ω η xs = η - laplacian ω (firingCount xs)`: the configuration obtained from `η`
  by firing the sites of `xs` in order (`finalConfig_cons`, `finalConfig_append`,
  `finalConfig_eq_foldl`).
* `isLegalSequence_append`: a concatenation `xs ++ ys` is legal from `η` if and only if `xs` is
  legal from `η` and `ys` is legal from `finalConfig ω η xs`.
* `IsLegalSequence.invariant`: a property of a configuration together with a set of fired sites
  that is preserved by every legal firing holds at the end of every legal sequence.
* `IsLegalSequence.finalConfig_nonneg`, `finsum_finalConfig`: legal firings preserve
  nonnegativity, and all firings preserve the total number of grains.

## The infinite cluster

* `one_le_degree`: every site of the infinite cluster has an open bond.
* `exists_openAdj_mem_notMem`: a finite set containing a site of the infinite cluster is left by
  some open bond.
-/

namespace SandpileBall

open Function

variable {d : ℕ} {ω : Config d}

/-! ### The Laplacian -/

section Laplacian

variable {G : Type*} [AddCommGroup G]

/-- The Laplacian is additive. -/
theorem laplacian_add (f g : Site d → G) :
    laplacian ω (f + g) = laplacian ω f + laplacian ω g := by
  funext x
  simp only [laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> abel

/-- The Laplacian commutes with subtraction. -/
theorem laplacian_sub (f g : Site d → G) :
    laplacian ω (f - g) = laplacian ω f - laplacian ω g := by
  funext x
  simp only [laplacian, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> abel

/-- The Laplacian of the zero function vanishes. -/
@[simp]
theorem laplacian_zero : laplacian ω (0 : Site d → G) = 0 := by
  funext x
  simp [laplacian]

/-- The Laplacian vanishes at `x` when `w` vanishes at `x` and at all open neighbours of `x`. -/
theorem laplacian_apply_eq_zero {w : Site d → G} {x : Site d} (hx : w x = 0)
    (h : ∀ y, OpenAdj ω x y → w y = 0) : laplacian ω w x = 0 := by
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  have h₁ : ω (x, i) = true → w (x + unitVec i) = 0 := fun hω => h _ ⟨i, Or.inl ⟨rfl, hω⟩⟩
  have h₂ : ω (x - unitVec i, i) = true → w (x - unitVec i) = 0 :=
    fun hω => h _ ⟨i, Or.inr ⟨(sub_add_cancel x _).symm, hω⟩⟩
  split_ifs with hω₁ hω₂ hω₂
  · rw [hx, h₁ hω₁, h₂ hω₂, sub_zero, add_zero]
  · rw [hx, h₁ hω₁, sub_zero, add_zero]
  · rw [hx, h₂ hω₂, sub_zero, zero_add]
  · rw [add_zero]

/-- The difference of `w` along the bond `(x, i)` if this bond is open, and `0` otherwise. -/
private def bondDiff (ω : Config d) (w : Site d → G) (i : Fin d) (x : Site d) : G :=
  if ω (x, i) then w x - w (x + unitVec i) else 0

private theorem laplacian_eq_sum_bondDiff (w : Site d → G) (x : Site d) :
    laplacian ω w x = ∑ i, (bondDiff ω w i x - bondDiff ω w i (x - unitVec i)) := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bondDiff, sub_add_cancel]
  split_ifs <;> abel

private theorem hasFiniteSupport_bondDiff {w : Site d → G} (hw : w.HasFiniteSupport) (i : Fin d) :
    (bondDiff ω w i).HasFiniteSupport := by
  refine Set.Finite.subset (hw.sub (hw.comp_of_injective (add_left_injective (unitVec i)))) ?_
  intro x hx
  simp only [mem_support, bondDiff] at hx ⊢
  split_ifs at hx
  · exact hx
  · exact absurd rfl hx

private theorem hasFiniteSupport_bondDiff_comp {w : Site d → G} (hw : w.HasFiniteSupport)
    (i : Fin d) : (fun x => bondDiff ω w i (x - unitVec i)).HasFiniteSupport :=
  (hasFiniteSupport_bondDiff hw i).comp_of_injective (sub_left_injective (b := unitVec i))

/-- The Laplacian of a finitely supported function is finitely supported. -/
theorem hasFiniteSupport_laplacian {w : Site d → G} (hw : w.HasFiniteSupport) :
    (laplacian ω w).HasFiniteSupport := by
  rw [show laplacian ω w = fun x => ∑ i, (bondDiff ω w i x - bondDiff ω w i (x - unitVec i)) from
    funext (laplacian_eq_sum_bondDiff w)]
  exact Function.HasFiniteSupport.sum
    (f := fun i x => bondDiff ω w i x - bondDiff ω w i (x - unitVec i))
    (fun i => (hasFiniteSupport_bondDiff hw i).sub (hasFiniteSupport_bondDiff_comp hw i)) _

/-- Conservation of grains: the Laplacian of a finitely supported function sums to zero. -/
theorem finsum_laplacian {w : Site d → G} (hw : w.HasFiniteSupport) :
    ∑ᶠ x, laplacian ω w x = 0 := by
  simp_rw [laplacian_eq_sum_bondDiff w]
  rw [finsum_sum_comm Finset.univ
    (fun x i => bondDiff ω w i x - bondDiff ω w i (x - unitVec i)) fun i _ =>
    (hasFiniteSupport_bondDiff hw i).sub (hasFiniteSupport_bondDiff_comp hw i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hshift : ∑ᶠ x, bondDiff ω w i (x - unitVec i) = ∑ᶠ x, bondDiff ω w i x :=
    finsum_comp_equiv (Equiv.subRight (unitVec i))
  rw [finsum_sub_distrib (hasFiniteSupport_bondDiff hw i) (hasFiniteSupport_bondDiff_comp hw i),
    hshift, sub_self]

end Laplacian

section IntegerLaplacian

/-- If `w ≥ 0` vanishes at `x`, then `laplacian ω w x ≤ 0`. -/
theorem laplacian_apply_nonpos {w : Site d → ℤ} {x : Site d} (hw : ∀ y, 0 ≤ w y)
    (hx : w x = 0) : laplacian ω w x ≤ 0 := by
  unfold laplacian
  refine Finset.sum_nonpos fun i _ => ?_
  have h₁ := hw (x + unitVec i)
  have h₂ := hw (x - unitVec i)
  rw [hx]
  split_ifs <;> linarith

/-- If `w ≥ 0` vanishes at `x`, then `laplacian ω w x ≤ -w y` for every open neighbour `y`
of `x`. -/
theorem laplacian_apply_le_neg {w : Site d → ℤ} {x y : Site d} (hw : ∀ z, 0 ≤ w z)
    (hx : w x = 0) (hxy : OpenAdj ω x y) : laplacian ω w x ≤ -w y := by
  obtain ⟨i, hi⟩ := hxy
  have hterm : ∀ j, ((if ω (x, j) then w x - w (x + unitVec j) else 0) +
      (if ω (x - unitVec j, j) then w x - w (x - unitVec j) else 0)) ≤ 0 := by
    intro j
    have h₁ := hw (x + unitVec j)
    have h₂ := hw (x - unitVec j)
    rw [hx]
    split_ifs <;> linarith
  have hi' : ((if ω (x, i) then w x - w (x + unitVec i) else 0) +
      (if ω (x - unitVec i, i) then w x - w (x - unitVec i) else 0)) ≤ -w y := by
    have h₁ := hw (x + unitVec i)
    have h₂ := hw (x - unitVec i)
    rw [hx]
    rcases hi with ⟨rfl, hω⟩ | ⟨rfl, hω⟩
    · rw [ite_eq_left hω]
      split_ifs <;> linarith
    · rw [add_sub_cancel_right, ite_eq_left hω]
      split_ifs <;> linarith
  unfold laplacian
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have := Finset.sum_nonpos (s := Finset.univ.erase i) fun j _ => hterm j
  linarith

/-- Firing `x` removes `degree ω x` grains from `x`. -/
theorem laplacian_indicator_apply_self (x : Site d) :
    laplacian ω (fun y => if y = x then (1 : ℤ) else 0) x = degree ω x := by
  have h₁ : ∀ i, x + unitVec i ≠ x := add_unitVec_ne_self x
  have h₂ : ∀ i, x - unitVec i ≠ x := fun i => by simpa using unitVec_ne_zero i
  unfold laplacian degree bondIndicator
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h₁, h₂, ite_true, ite_false, sub_zero]

end IntegerLaplacian

/-! ### Firing a single site -/

section Fire

variable {η : Site d → ℤ} {x y : Site d}

/-- Firing `x` removes `degree ω x` grains from `x`. -/
theorem fire_apply_self (x : Site d) (η : Site d → ℤ) : fire ω x η x = η x - degree ω x := by
  rw [fire, Pi.sub_apply, laplacian_indicator_apply_self]

/-- Firing `x` does not decrease the number of grains at any other site. -/
theorem le_fire_apply (η : Site d → ℤ) (h : y ≠ x) : η y ≤ fire ω x η y := by
  have := laplacian_apply_nonpos (ω := ω) (w := fun z => if z = x then (1 : ℤ) else 0)
    (fun z => by split_ifs <;> norm_num) (ite_eq_right h)
  rw [fire, Pi.sub_apply]
  linarith

/-- Firing `x` adds at least one grain to every open neighbour of `x`. -/
theorem add_one_le_fire_apply (η : Site d → ℤ) (h : OpenAdj ω y x) : η y + 1 ≤ fire ω x η y := by
  have := laplacian_apply_le_neg (ω := ω) (w := fun z => if z = x then (1 : ℤ) else 0)
    (fun z => by split_ifs <;> norm_num) (ite_eq_right h.ne) h
  rw [ite_eq_left rfl] at this
  rw [fire, Pi.sub_apply]
  linarith

/-- Firing `x` only changes the configuration at `x` and at the open neighbours of `x`. -/
theorem fire_apply_of_ne_of_not_openAdj (η : Site d → ℤ) (h : y ≠ x) (h' : ¬ OpenAdj ω y x) :
    fire ω x η y = η y := by
  have : laplacian ω (fun z => if z = x then (1 : ℤ) else 0) y = 0 :=
    laplacian_apply_eq_zero (ite_eq_right h) fun z hz =>
      ite_eq_right fun hzx : z = x => h' (hzx ▸ hz)
  rw [fire, Pi.sub_apply, this, sub_zero]

/-- A legal firing preserves nonnegativity. -/
theorem fire_nonneg (hη : ∀ y, 0 ≤ η y) (hx : CanFire ω η x) (y : Site d) :
    0 ≤ fire ω x η y := by
  by_cases hyx : y = x
  · subst hyx
    rw [fire_apply_self]
    linarith [hx.2]
  · exact (hη y).trans (le_fire_apply η hyx)

end Fire

/-! ### Firing counts and final configurations -/

section FinalConfig

/-- The empty sequence fires no site. -/
@[simp]
theorem firingCount_nil : firingCount ([] : List (Site d)) = 0 := rfl

/-- Prepending `x` to a sequence adds one firing of `x`. -/
theorem firingCount_cons (x : Site d) (xs : List (Site d)) :
    firingCount (x :: xs) = firingCount xs + fun y => if y = x then 1 else 0 := by
  funext y
  by_cases hyx : y = x
  · subst hyx
    simp [firingCount]
  · simp [firingCount, hyx, Ne.symm hyx]

/-- The firing counts of a concatenation add up. -/
theorem firingCount_append (xs ys : List (Site d)) :
    firingCount (xs ++ ys) = firingCount xs + firingCount ys := by
  funext y
  simp [firingCount, List.count_append]

/-- A site is fired by `xs` if and only if it occurs in `xs`. -/
theorem firingCount_pos_iff {xs : List (Site d)} {x : Site d} :
    0 < firingCount xs x ↔ x ∈ xs :=
  List.count_pos_iff

/-- A site is not fired by `xs` if and only if it does not occur in `xs`. -/
theorem firingCount_eq_zero_iff {xs : List (Site d)} {x : Site d} :
    firingCount xs x = 0 ↔ x ∉ xs :=
  List.count_eq_zero

/-- The set of sites fired by `xs` is the finite set of sites of `xs`. -/
theorem setOf_firingCount_pos (xs : List (Site d)) :
    {x | 0 < firingCount xs x} = ↑xs.toFinset := by
  ext x
  simp [firingCount_pos_iff]

/-- The firing counts of a finite sequence are finitely supported. -/
theorem hasFiniteSupport_firingCount (xs : List (Site d)) :
    (fun x => (firingCount xs x : ℤ)).HasFiniteSupport := by
  refine Set.Finite.subset xs.toFinset.finite_toSet fun x hx => ?_
  rw [mem_support, Nat.cast_ne_zero, ne_eq, firingCount_eq_zero_iff, not_not] at hx
  exact List.mem_toFinset.2 hx

/-- The configuration obtained from `η` by firing the sites of `xs` in order:
`η - laplacian ω (firingCount xs)`. -/
def finalConfig (ω : Config d) (η : Site d → ℤ) (xs : List (Site d)) : Site d → ℤ :=
  η - laplacian ω fun x => (firingCount xs x : ℤ)

/-- Firing the empty sequence leaves the configuration unchanged. -/
@[simp]
theorem finalConfig_nil (η : Site d → ℤ) : finalConfig ω η [] = η := by
  rw [finalConfig, show (fun x => (firingCount ([] : List (Site d)) x : ℤ)) = 0 from rfl,
    laplacian_zero, sub_zero]

/-- Firing `xs ++ ys` amounts to firing `xs`, then `ys`. -/
theorem finalConfig_append (η : Site d → ℤ) (xs ys : List (Site d)) :
    finalConfig ω η (xs ++ ys) = finalConfig ω (finalConfig ω η xs) ys := by
  have h : (fun x => (firingCount (xs ++ ys) x : ℤ)) =
      (fun x => (firingCount xs x : ℤ)) + fun x => (firingCount ys x : ℤ) := by
    funext x
    simp [firingCount_append]
  rw [finalConfig, h, laplacian_add, finalConfig, finalConfig, sub_sub]

/-- Firing the one-element sequence `[x]` is firing `x`. -/
@[simp]
theorem finalConfig_singleton (η : Site d → ℤ) (x : Site d) : finalConfig ω η [x] = fire ω x η := by
  have h : (fun y => (firingCount [x] y : ℤ)) = fun y => if y = x then (1 : ℤ) else 0 := by
    funext y
    rw [firingCount_cons, firingCount_nil, zero_add]
    split_ifs <;> simp
  rw [finalConfig, h, fire]

/-- Firing `x :: xs` amounts to firing `x`, then `xs`. -/
theorem finalConfig_cons (η : Site d → ℤ) (x : Site d) (xs : List (Site d)) :
    finalConfig ω η (x :: xs) = finalConfig ω (fire ω x η) xs := by
  rw [← List.singleton_append, finalConfig_append, finalConfig_singleton]

/-- `finalConfig ω η xs` is the configuration obtained from `η` by firing the sites of `xs` one
after the other. -/
theorem finalConfig_eq_foldl (η : Site d → ℤ) (xs : List (Site d)) :
    finalConfig ω η xs = xs.foldl (fun η x => fire ω x η) η := by
  induction xs generalizing η with
  | nil => rw [finalConfig_nil, List.foldl_nil]
  | cons x xs ih => rw [finalConfig_cons, ih, List.foldl_cons]

/-- Firings preserve finite support. -/
theorem hasFiniteSupport_finalConfig {η : Site d → ℤ} (hη : η.HasFiniteSupport)
    (xs : List (Site d)) : (finalConfig ω η xs).HasFiniteSupport :=
  hη.sub (hasFiniteSupport_laplacian (hasFiniteSupport_firingCount xs))

/-- Firing conserves the total number of grains. -/
theorem finsum_finalConfig {η : Site d → ℤ} (hη : η.HasFiniteSupport) (xs : List (Site d)) :
    ∑ᶠ x, finalConfig ω η xs x = ∑ᶠ x, η x := by
  simp only [finalConfig, Pi.sub_apply]
  rw [finsum_sub_distrib hη (hasFiniteSupport_laplacian (hasFiniteSupport_firingCount xs)),
    finsum_laplacian (hasFiniteSupport_firingCount xs), sub_zero]

end FinalConfig

/-! ### Legal sequences -/

section Legal

variable {η : Site d → ℤ} {x : Site d} {xs ys : List (Site d)}

/-- The empty sequence is legal. -/
@[simp]
theorem isLegalSequence_nil (η : Site d → ℤ) : IsLegalSequence ω η [] := trivial

/-- The sequence `x :: xs` is legal from `η` if and only if `x` can fire in `η` and `xs` is
legal from the configuration obtained by firing `x`. -/
@[simp]
theorem isLegalSequence_cons :
    IsLegalSequence ω η (x :: xs) ↔ CanFire ω η x ∧ IsLegalSequence ω (fire ω x η) xs :=
  Iff.rfl

/-- The sequence `xs ++ ys` is legal from `η` if and only if `xs` is legal from `η` and `ys` is
legal from the configuration produced by `xs`. -/
theorem isLegalSequence_append :
    IsLegalSequence ω η (xs ++ ys) ↔
      IsLegalSequence ω η xs ∧ IsLegalSequence ω (finalConfig ω η xs) ys := by
  induction xs generalizing η with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, isLegalSequence_cons, ih, finalConfig_cons,
      and_assoc]

/-- Extending a legal sequence by one firing is legal if and only if that firing is legal in
the configuration produced by the sequence. -/
theorem isLegalSequence_append_singleton :
    IsLegalSequence ω η (xs ++ [x]) ↔
      IsLegalSequence ω η xs ∧ CanFire ω (finalConfig ω η xs) x := by
  simp [isLegalSequence_append]

/-- Every site fired by a legal sequence lies in the infinite cluster. -/
theorem IsLegalSequence.mem_infiniteCluster (h : IsLegalSequence ω η xs) (hx : x ∈ xs) :
    x ∈ infiniteCluster ω := by
  induction xs generalizing η with
  | nil => simp at hx
  | cons y xs ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.1
    · exact ih h.2 hx

/-- Invariance principle for legal sequences. Let `P η F` be a property of a configuration `η`
and a finite set `F` of fired sites which is preserved by every legal firing, `x` being added
to `F`. If `P η F` holds, then `P` holds after any legal sequence `xs` from `η`, the set `F`
being enlarged by the sites of `xs`. -/
theorem IsLegalSequence.invariant {P : (Site d → ℤ) → Finset (Site d) → Prop}
    (step : ∀ η F x, P η F → CanFire ω η x → P (fire ω x η) (insert x F)) :
    ∀ {xs : List (Site d)} {η : Site d → ℤ} {F : Finset (Site d)},
      IsLegalSequence ω η xs → P η F → P (finalConfig ω η xs) (F ∪ xs.toFinset)
  | [], η, F, _, h => by simpa using h
  | x :: xs, η, F, hxs, h => by
    rw [finalConfig_cons, List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]
    exact IsLegalSequence.invariant step hxs.2 (step η F x h hxs.1)

/-- Legal sequences preserve nonnegativity. -/
theorem IsLegalSequence.finalConfig_nonneg (h : IsLegalSequence ω η xs) (hη : ∀ y, 0 ≤ η y)
    (y : Site d) : 0 ≤ finalConfig ω η xs y :=
  h.invariant (P := fun η _ => ∀ y, 0 ≤ η y) (fun _ _ _ hη hx => fire_nonneg hη hx)
    (F := ∅) hη y

/-- Along a legal sequence from a nonnegative finitely supported configuration, each site
carries at most the total number of grains. -/
theorem IsLegalSequence.finalConfig_le_finsum (h : IsLegalSequence ω η xs) (hη : ∀ y, 0 ≤ η y)
    (hfin : η.HasFiniteSupport) (y : Site d) : finalConfig ω η xs y ≤ ∑ᶠ x, η x := by
  rw [← finsum_finalConfig hfin xs]
  exact single_le_finsum y (hasFiniteSupport_finalConfig hfin xs) (h.finalConfig_nonneg hη)

end Legal

/-! ### The point mass -/

section PointMass

variable {o : Site d} {n : ℕ}

/-- The point mass is nonnegative. -/
theorem pointMass_nonneg (o : Site d) (n : ℕ) (x : Site d) : 0 ≤ pointMass o n x := by
  unfold pointMass
  split_ifs <;> simp

/-- The point mass at `o` vanishes away from `o`. -/
theorem pointMass_apply_of_ne {x : Site d} (h : x ≠ o) : pointMass o n x = 0 := ite_eq_right h

/-- The point mass is finitely supported. -/
theorem hasFiniteSupport_pointMass (o : Site d) (n : ℕ) : (pointMass o n).HasFiniteSupport := by
  refine Set.Finite.subset (Set.finite_singleton o) fun x hx => ?_
  by_contra h
  exact hx (pointMass_apply_of_ne h)

/-- The point mass `n δ_o` carries `n` grains in total. -/
theorem finsum_pointMass (o : Site d) (n : ℕ) : ∑ᶠ x, pointMass o n x = n := by
  rw [finsum_eq_single _ o fun x hx => pointMass_apply_of_ne hx]
  exact ite_eq_left rfl

end PointMass

/-! ### The infinite cluster -/

section InfiniteCluster

variable {x : Site d}

/-- A site with an open neighbour has positive degree. -/
theorem one_le_degree_of_openAdj {y : Site d} (h : OpenAdj ω x y) : 1 ≤ degree ω x := by
  obtain ⟨i, hi⟩ := h
  unfold degree
  calc 1 ≤ bondIndicator ω (x, i) + bondIndicator ω (x - unitVec i, i) := by
        rcases hi with ⟨-, hω⟩ | ⟨rfl, hω⟩
        · simp [bondIndicator, hω]
        · simp [bondIndicator, hω]
    _ ≤ ∑ j, (bondIndicator ω (x, j) + bondIndicator ω (x - unitVec j, j)) :=
        Finset.single_le_sum
          (f := fun j => bondIndicator ω (x, j) + bondIndicator ω (x - unitVec j, j))
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Every site of the infinite cluster has an open neighbour. -/
theorem exists_openAdj_of_mem_infiniteCluster (hx : x ∈ infiniteCluster ω) :
    ∃ y, OpenAdj ω x y := by
  obtain ⟨y, hy, hyx⟩ := hx.nontrivial.exists_ne x
  obtain ⟨p⟩ : (openGraph ω).Reachable x y := hy
  cases p with
  | nil => exact absurd rfl hyx
  | cons h _ => exact ⟨_, h⟩

/-- Every site of the infinite cluster has positive degree. -/
theorem one_le_degree (hx : x ∈ infiniteCluster ω) : 1 ≤ degree ω x := by
  obtain ⟨y, hy⟩ := exists_openAdj_of_mem_infiniteCluster hx
  exact one_le_degree_of_openAdj hy

/-- A finite set containing a site of the infinite cluster is left by an open bond. -/
theorem exists_openAdj_mem_notMem {S : Finset (Site d)} (hxS : x ∈ S)
    (hx : x ∈ infiniteCluster ω) : ∃ a ∈ S, ∃ b ∉ S, OpenAdj ω a b := by
  obtain ⟨y, hy, hyS⟩ := Set.Infinite.exists_notMem_finset hx S
  obtain ⟨p⟩ : (openGraph ω).Reachable x y := hy
  obtain ⟨e, -, he₁, he₂⟩ := p.exists_boundary_dart (S : Set (Site d)) hxS hyS
  exact ⟨e.fst, he₁, e.snd, he₂, e.adj⟩

end InfiniteCluster

end SandpileBall
