import SandpilePercolationBall.Lattice.Animals
import Mathlib.Analysis.MeanInequalities

/-!
# Lattice isoperimetry

The edge boundary `edgeBoundary F` of a finite set `F` of sites of `ℤ^d` is the set of
nearest-neighbour bonds with exactly one endpoint in `F`. As in `SandpileBall.Bond`, the pair
`(x, i)` stands for the bond joining `x` and `x + eᵢ`, so that each bond has exactly one name.

## Main statements

* `SandpileBall.card_pow_le_edgeBoundary`: the isoperimetric inequality
  `2d |F|^(1 - 1/d) ≤ |∂F|` for a nonempty finite set `F ⊆ ℤ^d` and `d ≥ 1`. The constant `2d`
  is sharp: cubes give equality. The power form `(2d)^d |F|^(d-1) ≤ |∂F|^d` is
  `SandpileBall.card_pow_sub_one_le_edgeBoundary_pow`.
* `SandpileBall.diam_le_edgeBoundary`: for `d ≥ 2`, a nonempty finite set that is connected for
  sup-distance adjacency has sup-norm diameter `D` with `2(D + 1) ≤ |∂F|`.

## Proof

For a direction `j`, every line parallel to `eⱼ` that meets `F` carries at least two bonds of
`∂F` in direction `j`: the bond leaving the last point of `F` on the line and the bond entering
the first one. Hence `|∂ⱼF| ≥ 2 |πⱼF|`, where `πⱼ` is the projection along `eⱼ`
(`SandpileBall.two_mul_card_image_update_le`).

The isoperimetric inequality is proved by induction on a set `S` of `k` directions, for finite
sets whose points agree in all coordinates outside `S`. The statement is
`(2k)^k |F|^(k-1) ≤ |∂_S F|^k`, where `∂_S F` collects the bonds of `∂F` with direction in `S`.
To add a direction `j ∉ S`, slice `F` by the value of the `j`-th coordinate. Each slice has at
most `M = |πⱼF|` points, so the induction hypothesis gives `|∂_S F| ≥ 2k |F| / M^(1/k)`, while
`|∂ⱼF| ≥ 2M`. The weighted inequality between arithmetic and geometric means combines the two
bounds into `(2(k+1))^(k+1) |F|^k ≤ (|∂_S F| + |∂ⱼF|)^(k+1)`.

For the diameter, a set that is connected for sup-distance adjacency meets every hyperplane
`{xᵢ = t}` with `t` between the `i`-th coordinates of two of its points, and each hyperplane
meeting `F` carries two bonds of `∂F` in any direction `j ≠ i`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### The edge boundary -/

section EdgeBoundary

/-- The edge boundary of a finite set `F` of sites: the nearest-neighbour bonds with exactly one
endpoint in `F`. The pair `(x, i)` stands for the bond joining `x` and `x + eᵢ`. -/
def edgeBoundary (F : Finset (Site d)) : Finset (Bond d) :=
  {b ∈ F ×ˢ univ ∪ (F ×ˢ univ).image (fun b => (b.1 - unitVec b.2, b.2)) |
    ¬(b.1 ∈ F ↔ b.1 + unitVec b.2 ∈ F)}

variable {F : Finset (Site d)}

theorem mem_edgeBoundary {b : Bond d} :
    b ∈ edgeBoundary F ↔ ¬(b.1 ∈ F ↔ b.1 + unitVec b.2 ∈ F) := by
  refine mem_filter.trans (and_iff_right_of_imp fun h => ?_)
  by_cases hb : b.1 ∈ F
  · exact mem_union_left _ (mem_product.2 ⟨hb, mem_univ _⟩)
  · refine mem_union_right _ (mem_image.2 ⟨(b.1 + unitVec b.2, b.2), ?_, by simp⟩)
    exact mem_product.2 ⟨by tauto, mem_univ _⟩

@[simp]
theorem edgeBoundary_empty : edgeBoundary (∅ : Finset (Site d)) = ∅ := by
  ext b
  simp [mem_edgeBoundary]

/-- The bonds of the edge boundary of `F` whose direction lies in `S`. -/
def edgeBoundaryIn (F : Finset (Site d)) (S : Finset (Fin d)) : Finset (Bond d) :=
  {b ∈ edgeBoundary F | b.2 ∈ S}

theorem mem_edgeBoundaryIn {S : Finset (Fin d)} {b : Bond d} :
    b ∈ edgeBoundaryIn F S ↔ ¬(b.1 ∈ F ↔ b.1 + unitVec b.2 ∈ F) ∧ b.2 ∈ S := by
  rw [edgeBoundaryIn, mem_filter, mem_edgeBoundary]

@[simp]
theorem edgeBoundaryIn_univ : edgeBoundaryIn F univ = edgeBoundary F :=
  filter_true_of_mem fun _ _ => mem_univ _

theorem edgeBoundaryIn_subset (F : Finset (Site d)) (S : Finset (Fin d)) :
    edgeBoundaryIn F S ⊆ edgeBoundary F :=
  filter_subset _ _

/-- Adding a direction `j` to `S` adds the boundary bonds in direction `j`. -/
theorem card_edgeBoundaryIn_cons {j : Fin d} {S : Finset (Fin d)} (hj : j ∉ S) :
    #(edgeBoundaryIn F (cons j S hj)) = #(edgeBoundaryIn F S) + #(edgeBoundaryIn F {j}) := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext b
    simp only [mem_edgeBoundaryIn, mem_cons, mem_union, mem_singleton]
    tauto
  · rw [disjoint_left]
    intro b h₁ h₂
    rw [mem_edgeBoundaryIn, mem_singleton] at h₂
    exact hj (h₂.2 ▸ (mem_edgeBoundaryIn.1 h₁).2)

end EdgeBoundary

/-! ### Lines and slices -/

section Lines

variable {F : Finset (Site d)}

private theorem unitVec_apply_of_ne {i j : Fin d} (h : i ≠ j) : unitVec i j = 0 := by
  simp [unitVec, h.symm]

/-- Two sites differing only in the coordinate `j` have the same projection along `eⱼ`. -/
private theorem update_eq_update_of_forall_ne {x y : Site d} {j : Fin d}
    (h : ∀ k, k ≠ j → x k = y k) :
    Function.update x j 0 = Function.update y j 0 := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [Function.update_of_ne hk, h k hk]

/-- **Lines in direction `j`.** Each line parallel to `eⱼ` that meets `F` carries at least two
bonds of the edge boundary in direction `j`: the bond leaving the last point of `F` on the line
and the bond entering the first one. The lines meeting `F` are indexed by the projection of `F`
along `eⱼ`. -/
theorem two_mul_card_image_update_le (F : Finset (Site d)) (j : Fin d) :
    2 * #(F.image fun x => Function.update x j 0) ≤ #(edgeBoundaryIn F {j}) := by
  set π : Site d → Site d := fun x => Function.update x j 0
  have hπ_add : ∀ x, π (x + unitVec j) = π x := fun x =>
    update_eq_update_of_forall_ne fun k hk => by simp [unitVec_apply_of_ne hk.symm]
  have hπ_sub : ∀ x, π (x - unitVec j) = π x := fun x =>
    update_eq_update_of_forall_ne fun k hk => by simp [unitVec_apply_of_ne hk.symm]
  have hj : ∀ x : Site d, (x + unitVec j) j = x j + 1 := fun x => by simp [unitVec]
  have hj' : ∀ x : Site d, (x - unitVec j) j = x j - 1 := fun x => by simp [unitVec]
  set U := {b ∈ edgeBoundaryIn F {j} | b.1 ∈ F}
  set L := {b ∈ edgeBoundaryIn F {j} | ¬b.1 ∈ F}
  have hU : F.image π ⊆ U.image fun b => π b.1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨z, hz, hmax⟩ :=
      exists_max_image {w ∈ F | π w = π x} (fun w => w j) ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    rw [mem_filter] at hz
    have hout : z + unitVec j ∉ F := fun h => by
      have := hmax (z + unitVec j) (mem_filter.2 ⟨h, by rw [hπ_add, hz.2]⟩)
      rw [hj] at this
      omega
    refine mem_image.2 ⟨(z, j), ?_, hz.2⟩
    simp only [U, mem_filter, mem_edgeBoundaryIn, mem_singleton, and_true]
    exact ⟨by tauto, hz.1⟩
  have hL : F.image π ⊆ L.image fun b => π b.1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨z, hz, hmin⟩ :=
      exists_min_image {w ∈ F | π w = π x} (fun w => w j) ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    rw [mem_filter] at hz
    have hout : z - unitVec j ∉ F := fun h => by
      have := hmin (z - unitVec j) (mem_filter.2 ⟨h, by rw [hπ_sub, hz.2]⟩)
      rw [hj'] at this
      omega
    refine mem_image.2 ⟨(z - unitVec j, j), ?_, by rw [hπ_sub, hz.2]⟩
    simp only [L, mem_filter, mem_edgeBoundaryIn, mem_singleton, and_true, sub_add_cancel]
    exact ⟨by tauto, hout⟩
  have h₁ := (card_le_card hU).trans card_image_le
  have h₂ := (card_le_card hL).trans card_image_le
  have h₃ : #U + #L = #(edgeBoundaryIn F {j}) := card_filter_add_card_filter_not _
  omega

/-- A slice `{x ∈ F | x j = t}` has at most as many points as the projection of `F` along
`eⱼ`. -/
theorem card_filter_apply_eq_le_card_image_update (F : Finset (Site d)) (j : Fin d) (t : ℤ) :
    #{x ∈ F | x j = t} ≤ #(F.image fun x => Function.update x j 0) := by
  refine card_le_card_of_injOn _ (fun x hx => mem_image_of_mem _ (mem_filter.1 hx).1) ?_
  intro x hx y hy hxy
  have hx := (mem_filter.1 hx).2
  have hy := (mem_filter.1 hy).2
  funext k
  by_cases hk : k = j
  · rw [hk, hx, hy]
  · simpa [Function.update_of_ne hk] using congrFun hxy k

/-- For a direction `i ≠ j`, the bond `(x, i)` lies on the boundary of the slice
`{y ∈ F | y j = t}` exactly when it lies on the boundary of `F` and `x j = t`. -/
theorem mem_edgeBoundary_slice_iff {i j : Fin d} (hij : i ≠ j) {t : ℤ} {x : Site d} :
    (x, i) ∈ edgeBoundary {y ∈ F | y j = t} ↔ (x, i) ∈ edgeBoundary F ∧ x j = t := by
  have h : (x + unitVec i) j = x j := by simp [unitVec_apply_of_ne hij]
  simp only [mem_edgeBoundary, mem_filter, h]
  by_cases hx : x j = t <;> simp [hx]

/-- The boundary bonds of the slices of `F` in directions `S ∌ j` are boundary bonds of `F`. -/
theorem sum_card_edgeBoundaryIn_slice_le {j : Fin d} {S : Finset (Fin d)} (hj : j ∉ S)
    (F : Finset (Site d)) :
    ∑ t ∈ F.image (· j), #(edgeBoundaryIn {x ∈ F | x j = t} S) ≤ #(edgeBoundaryIn F S) := by
  have key : ∀ t, ∀ b ∈ edgeBoundaryIn {x ∈ F | x j = t} S,
      b ∈ edgeBoundaryIn F S ∧ b.1 j = t := by
    rintro t ⟨x, i⟩ hb
    have hij : i ≠ j := fun h => hj (h ▸ (mem_edgeBoundaryIn.1 hb).2)
    rw [edgeBoundaryIn, mem_filter, mem_edgeBoundary_slice_iff hij] at hb
    exact ⟨mem_filter.2 ⟨hb.1.1, hb.2⟩, hb.1.2⟩
  rw [← card_biUnion]
  · exact card_le_card fun b hb =>
      let ⟨t, _, hb⟩ := mem_biUnion.1 hb
      (key t b hb).1
  · intro s _ t _ hst
    rw [Function.onFun, disjoint_left]
    intro b hbs hbt
    exact hst ((key s b hbs).2.symm.trans (key t b hbt).2)

end Lines

/-! ### The isoperimetric inequality -/

section Isoperimetry

/-- The inequality between arithmetic and geometric means for `k` copies of `x / k` and one copy
of `y`, in the form `(k+1)^(k+1) xᵏ y ≤ kᵏ (x + y)^(k+1)`. -/
theorem succ_pow_succ_mul_pow_mul_le (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k : ℝ) + 1) ^ (k + 1) * (x ^ k * y) ≤ (k : ℝ) ^ k * (x + y) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hw : (k : ℝ) / (k + 1) + 1 / (k + 1) = 1 := by
    field_simp
  have h := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hk0.le hk1.le)
    (div_nonneg zero_le_one hk1.le) (div_nonneg hx hk0.le) hy hw
  have h₂ := pow_le_pow_left₀ (by positivity) h (k + 1)
  rw [mul_pow, ← Real.rpow_mul_natCast (div_nonneg hx hk0.le),
    ← Real.rpow_mul_natCast hy] at h₂
  have e₁ : (k : ℝ) / (k + 1) * ((k + 1 : ℕ) : ℝ) = (k : ℕ) := by
    push_cast
    field_simp
  have e₂ : 1 / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  have e₃ : (k : ℝ) / (k + 1) * (x / k) + 1 / (k + 1) * y = (x + y) / (k + 1) := by
    field_simp
  rw [e₁, e₂, Real.rpow_natCast, Real.rpow_one, e₃, div_pow, div_pow,
    le_div_iff₀ (by positivity)] at h₂
  calc ((k : ℝ) + 1) ^ (k + 1) * (x ^ k * y)
      = (k : ℝ) ^ k * (x ^ k / (k : ℝ) ^ k * y * ((k : ℝ) + 1) ^ (k + 1)) := by
        field_simp
    _ ≤ (k : ℝ) ^ k * (x + y) ^ (k + 1) := by gcongr

/-- **Isoperimetry in a coordinate subspace.** Let `S` be a nonempty set of `k` directions and
let `F` be a nonempty finite set of sites whose points agree in every coordinate outside `S`.
Then `(2k)^k |F|^(k-1) ≤ |∂_S F|^k`, where `∂_S F` is the set of boundary bonds of `F` with
direction in `S`. -/
theorem pow_card_le_edgeBoundaryIn_pow {S : Finset (Fin d)} (hS : S.Nonempty)
    {F : Finset (Site d)} (hF : F.Nonempty) (hFS : ∀ x ∈ F, ∀ y ∈ F, ∀ i ∉ S, x i = y i) :
    ((2 * #S : ℕ) : ℝ) ^ #S * (#F : ℝ) ^ (#S - 1) ≤ (#(edgeBoundaryIn F S) : ℝ) ^ #S := by
  induction hS using Finset.Nonempty.cons_induction generalizing F with
  | singleton j =>
    have h := two_mul_card_image_update_le F j
    have h₁ : 1 ≤ #(F.image fun x => Function.update x j 0) := card_pos.2 (hF.image _)
    simp only [card_singleton, pow_one, Nat.sub_self, pow_zero, mul_one]
    exact_mod_cast (by omega : 2 * 1 ≤ #(edgeBoundaryIn F {j}))
  | cons j S hj hS ih =>
    rw [card_cons, Nat.add_sub_cancel]
    set k := #S
    have hk0 : k ≠ 0 := (card_pos.2 hS).ne'
    set M := #(F.image fun x => Function.update x j 0)
    set B := #(edgeBoundaryIn F S)
    set V := #(edgeBoundaryIn F {j})
    have hA : #(edgeBoundaryIn F (cons j S hj)) = B + V := card_edgeBoundaryIn_cons hj
    have hVM : 2 * M ≤ V := two_mul_card_image_update_le F j
    set μ : ℝ := (M : ℝ) ^ ((k : ℝ)⁻¹)
    have hμ0 : 0 ≤ μ := by positivity
    have hμ : μ ^ k = M := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hk0
    have hslice : ∀ t ∈ F.image (· j),
        2 * k * (#{x ∈ F | x j = t} : ℝ) ≤ #(edgeBoundaryIn {x ∈ F | x j = t} S) * μ := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      have hne : ({y ∈ F | y j = x j}).Nonempty := ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
      have hfib : ∀ y ∈ {y ∈ F | y j = x j}, ∀ z ∈ {y ∈ F | y j = x j}, ∀ i ∉ S,
          y i = z i := by
        intro y hy z hz i hi
        rw [mem_filter] at hy hz
        by_cases hij : i = j
        · rw [hij, hy.2, hz.2]
        · exact hFS y hy.1 z hz.1 i (by simp [hij, hi])
      have h := ih hne hfib
      have ha : (#{y ∈ F | y j = x j} : ℝ) ≤ M := by
        exact_mod_cast card_filter_apply_eq_le_card_image_update F j (x j)
      refine le_of_pow_le_pow_left₀ hk0 (by positivity) ?_
      calc (2 * k * (#{y ∈ F | y j = x j} : ℝ)) ^ k
          = ((2 * k : ℕ) : ℝ) ^ k * (#{y ∈ F | y j = x j} : ℝ) ^ (k - 1) *
              (#{y ∈ F | y j = x j} : ℝ) := by
            rw [mul_assoc (((2 * k : ℕ) : ℝ) ^ k), pow_sub_one_mul hk0, ← mul_pow]
            push_cast
            ring
        _ ≤ (#(edgeBoundaryIn {y ∈ F | y j = x j} S) : ℝ) ^ k * M :=
            mul_le_mul h ha (Nat.cast_nonneg _) (by positivity)
        _ = (#(edgeBoundaryIn {y ∈ F | y j = x j} S) * μ) ^ k := by rw [mul_pow, hμ]
    have hsum : 2 * k * (#F : ℝ) ≤ B * μ := by
      calc 2 * k * (#F : ℝ) = ∑ t ∈ F.image (· j), 2 * k * (#{x ∈ F | x j = t} : ℝ) := by
            rw [← mul_sum, card_eq_sum_card_image (· j) F]
            push_cast
            rfl
        _ ≤ ∑ t ∈ F.image (· j), (#(edgeBoundaryIn {x ∈ F | x j = t} S) : ℝ) * μ :=
            sum_le_sum hslice
        _ = (∑ t ∈ F.image (· j), (#(edgeBoundaryIn {x ∈ F | x j = t} S) : ℝ)) * μ := by
            rw [sum_mul]
        _ ≤ B * μ := by
            gcongr
            exact_mod_cast sum_card_edgeBoundaryIn_slice_le hj F
    have hkpos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
    refine le_of_mul_le_mul_left ?_ hkpos
    rw [hA]
    push_cast
    calc (k : ℝ) ^ k * ((2 * ((k : ℝ) + 1)) ^ (k + 1) * (#F : ℝ) ^ k)
        = ((k : ℝ) + 1) ^ (k + 1) * 2 * (2 * k * (#F : ℝ)) ^ k := by
          rw [mul_pow (2 : ℝ) ((k : ℝ) + 1), mul_pow (2 * (k : ℝ)), mul_pow (2 : ℝ) (k : ℝ)]
          ring
      _ ≤ ((k : ℝ) + 1) ^ (k + 1) * 2 * ((B : ℝ) * μ) ^ k := by gcongr
      _ = ((k : ℝ) + 1) ^ (k + 1) * ((B : ℝ) ^ k * (2 * (M : ℝ))) := by
        rw [mul_pow, hμ]
        ring
      _ ≤ ((k : ℝ) + 1) ^ (k + 1) * ((B : ℝ) ^ k * (V : ℝ)) := by
        gcongr
        exact_mod_cast hVM
      _ ≤ (k : ℝ) ^ k * ((B : ℝ) + V) ^ (k + 1) :=
        succ_pow_succ_mul_pow_mul_le k (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Lattice isoperimetric inequality**, power form: for `d ≥ 1` and a nonempty finite set
`F ⊆ ℤ^d`, `(2d)^d |F|^(d-1) ≤ |∂F|^d`. -/
theorem card_pow_sub_one_le_edgeBoundary_pow (hd : 0 < d) {F : Finset (Site d)}
    (hF : F.Nonempty) : (2 * d) ^ d * #F ^ (d - 1) ≤ #(edgeBoundary F) ^ d := by
  have h := pow_card_le_edgeBoundaryIn_pow (S := univ) (univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩) hF
    fun _ _ _ _ i hi => absurd (mem_univ i) hi
  rw [card_univ, Fintype.card_fin, edgeBoundaryIn_univ] at h
  exact_mod_cast h

/-- **Lattice isoperimetric inequality.** For `d ≥ 1` and a nonempty finite set `F ⊆ ℤ^d`, the
edge boundary of `F` has at least `2d |F|^(1 - 1/d)` bonds. The constant `2d` is sharp: cubes
give equality. -/
theorem card_pow_le_edgeBoundary (hd : 0 < d) {F : Finset (Site d)} (hF : F.Nonempty) :
    2 * d * (#F : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ #(edgeBoundary F) := by
  have hd' : d ≠ 0 := hd.ne'
  refine le_of_pow_le_pow_left₀ hd' (Nat.cast_nonneg _) ?_
  have h : (((2 * d) ^ d * #F ^ (d - 1) : ℕ) : ℝ) ≤ ((#(edgeBoundary F) ^ d : ℕ) : ℝ) := by
    exact_mod_cast card_pow_sub_one_le_edgeBoundary_pow hd hF
  have e : (1 - 1 / (d : ℝ)) * (d : ℝ) = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd')]
    field_simp
    ring
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), e, Real.rpow_natCast]
  exact_mod_cast h

/-- **Lattice isoperimetric inequality**, for `d ≥ 2`, where the empty set needs no exception. -/
theorem card_pow_le_edgeBoundary_of_two_le (hd : 2 ≤ d) (F : Finset (Site d)) :
    2 * d * (#F : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ #(edgeBoundary F) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · have h : (1 : ℝ) / d < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < d)
    rw [card_empty, Nat.cast_zero, Real.zero_rpow (by linarith)]
    simp
  · exact card_pow_le_edgeBoundary (by omega) hF

end Isoperimetry

/-! ### The diameter -/

section Diameter

variable {F : Finset (Site d)}

/-- For directions `i ≠ j`, each hyperplane `{xᵢ = t}` meeting `F` carries at least two bonds of
the edge boundary in direction `j`. -/
theorem two_mul_card_image_apply_le {i j : Fin d} (hij : i ≠ j) (F : Finset (Site d)) :
    2 * #(F.image fun x => x i) ≤ #(edgeBoundaryIn F {j}) := by
  refine le_trans ?_ (two_mul_card_image_update_le F j)
  have h : F.image (fun x => x i) =
      (F.image fun x => Function.update x j 0).image fun x => x i := by
    rw [image_image]
    congr 1
    funext x
    simp [Function.update_of_ne hij]
  rw [h]
  exact Nat.mul_le_mul_left 2 card_image_le

/-- A set that is connected for sup-distance adjacency meets every hyperplane `{xᵢ = t}` with
`t` between the `i`-th coordinates of two of its points. -/
theorem IsConnectedFor.exists_apply_eq (hF : IsConnectedFor (supAdj 1) F) {x y : Site d}
    (hx : x ∈ F) (hy : y ∈ F) (i : Fin d) {t : ℤ} (hxt : x i ≤ t) (hty : t ≤ y i) :
    ∃ z ∈ F, z i = t := by
  have key : ∀ w, Relation.ReflTransGen (fun a b => a ∈ F ∧ b ∈ F ∧ supAdj 1 a b) x w →
      ∀ t, (x i ≤ t ∧ t ≤ w i ∨ w i ≤ t ∧ t ≤ x i) → ∃ z ∈ F, z i = t := by
    intro w hw
    induction hw with
    | refl => exact fun t ht => ⟨x, hx, by omega⟩
    | @tail b c _ hbc ih =>
      intro t ht
      have h₁ := abs_le.1 (hbc.2.2.2 i)
      push_cast at h₁
      by_cases htc : t = c i
      · exact ⟨c, hbc.2.1, htc.symm⟩
      · exact ih t (by omega)
  exact key y (hF x hx y hy) t (Or.inl ⟨hxt, hty⟩)

/-- A set that is connected for sup-distance adjacency takes at least `|xᵢ - yᵢ| + 1` values in
the coordinate `i`, for any two of its points `x, y`. -/
theorem IsConnectedFor.abs_sub_add_one_le_card_image (hF : IsConnectedFor (supAdj 1) F)
    {x y : Site d} (hx : x ∈ F) (hy : y ∈ F) (i : Fin d) :
    |x i - y i| + 1 ≤ (#(F.image fun z => z i) : ℤ) := by
  wlog hxy : x i ≤ y i generalizing x y
  · rw [abs_sub_comm]
    exact this hy hx (by omega)
  have hsub : Icc (x i) (y i) ⊆ F.image fun z => z i := by
    intro t ht
    rw [mem_Icc] at ht
    obtain ⟨z, hz, rfl⟩ := hF.exists_apply_eq hx hy i ht.1 ht.2
    exact mem_image_of_mem _ hz
  have h : ((#(Icc (x i) (y i)) : ℕ) : ℤ) ≤ #(F.image fun z => z i) := by
    exact_mod_cast card_le_card hsub
  have h' : ((#(Icc (x i) (y i)) : ℕ) : ℤ) = y i + 1 - x i :=
    Int.card_Icc_of_le (x i) (y i) (by omega)
  rw [abs_of_nonpos (by omega)]
  linarith

/-- For `d ≥ 2`, the `i`-th coordinates of two points `x, y` of a set `F` that is connected for
sup-distance adjacency satisfy `2(|xᵢ - yᵢ| + 1) ≤ |∂F|`. -/
theorem IsConnectedFor.two_mul_abs_sub_add_one_le (hd : 2 ≤ d)
    (hF : IsConnectedFor (supAdj 1) F) {x y : Site d} (hx : x ∈ F) (hy : y ∈ F) (i : Fin d) :
    2 * (|x i - y i| + 1) ≤ (#(edgeBoundary F) : ℤ) := by
  have := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨j, hj⟩ := exists_ne i
  have h₁ := hF.abs_sub_add_one_le_card_image hx hy i
  have h₂ := two_mul_card_image_apply_le hj.symm F
  have h₃ := card_le_card (edgeBoundaryIn_subset F {j})
  have h₄ : (2 * #(F.image fun z => z i) : ℤ) ≤ #(edgeBoundary F) := by
    exact_mod_cast h₂.trans h₃
  linarith

/-- **Diameter and boundary.** For `d ≥ 2`, a nonempty finite set `F ⊆ ℤ^d` that is connected for
sup-distance adjacency has sup-norm diameter `D` with `2(D + 1) ≤ |∂F|`. -/
theorem diam_le_edgeBoundary (hd : 2 ≤ d) (hF : IsConnectedFor (supAdj 1) F)
    (hne : F.Nonempty) : 2 * (Metric.diam (F : Set (Site d)) + 1) ≤ #(edgeBoundary F) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h₀ : (2 : ℝ) ≤ #(edgeBoundary F) := by
    have h := hF.two_mul_abs_sub_add_one_le hd hx₀ hx₀ ⟨0, by omega⟩
    rw [sub_self, abs_zero, zero_add, mul_one] at h
    exact_mod_cast h
  have hdiam : Metric.diam (F : Set (Site d)) ≤ #(edgeBoundary F) / 2 - 1 := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
    refine (dist_pi_le_iff (by linarith)).2 fun i => ?_
    rw [Int.dist_eq]
    have h : ((2 * (|x i - y i| + 1) : ℤ) : ℝ) ≤ ((#(edgeBoundary F) : ℤ) : ℝ) := by
      exact_mod_cast hF.two_mul_abs_sub_add_one_le hd hx hy i
    push_cast at h
    linarith
  linarith

end Diameter

end SandpileBall
