import SandpilePercolationBall.Combinatorics.Components
import SandpilePercolationBall.Combinatorics.FilledThickening

/-!
# Elementary geometry of components, thickenings and tiles

This file collects elementary geometric facts about finite sets of sites of `ℤ^d`.

* Components (`componentFor`) grow with the ambient set, and for a symmetric relation the
  component of any of its points is the component itself.
* A chain of steps of sup length at most two starting at `a` and reaching sup distance at least
  `R` from `a` passes through the layer `R ≤ dist(·, a) ≤ R + 1`.
* The thickening of a set contained in a box of radius `R` lies in the concentric box of radius
  `R + 1`, and the filled thickening lies in every box containing the thickening: a site outside
  such a box escapes to infinity along a coordinate direction without meeting the thickening.
* Walking from a point of a finite set `F` in a coordinate direction until leaving `F` crosses a
  bond of the edge boundary of `F`.
* The thickening of `C` has at most `3^d |C|` sites, and a box contained in a set `M` lies in a
  single component of `M` for sup-distance adjacency of range two.
* Quotients by a positive integer `l`: integers at distance at most `k` have quotients at
  distance at most `⌈k / l⌉`, and integers whose quotients are at distance `q` are at distance at
  most `l q + l - 1`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Components -/

/-- Components grow with the ambient set. -/
theorem componentFor_mono {α : Type*} {r : α → α → Prop} {M M' : Finset α} (h : M ⊆ M')
    (a : α) : componentFor r M a ⊆ componentFor r M' a := by
  intro b hb
  obtain ⟨hbM, hab⟩ := mem_componentFor.1 hb
  exact mem_componentFor.2 ⟨h hbM,
    Relation.ReflTransGen.mono (fun u v huv => ⟨h huv.1, h huv.2.1, huv.2.2⟩) _ _ hab⟩

/-- For a symmetric relation, the component of any point of a component is that component. -/
theorem componentFor_eq_of_mem {α : Type*} {r : α → α → Prop} {M : Finset α} {a b : α}
    (hr : ∀ u v, r u v → r v u) (hb : b ∈ componentFor r M a) :
    componentFor r M b = componentFor r M a := by
  obtain ⟨-, hab⟩ := mem_componentFor.1 hb
  have hba : Relation.ReflTransGen (fun u v => u ∈ M ∧ v ∈ M ∧ r u v) b a :=
    Relation.ReflTransGen.mono (fun u v h => ⟨h.2.1, h.1, hr _ _ h.2.2⟩) _ _
      (Relation.ReflTransGen.swap _ _ hab)
  ext c
  rw [mem_componentFor, mem_componentFor]
  exact ⟨fun ⟨hc, hbc⟩ => ⟨hc, hab.trans hbc⟩, fun ⟨hc, hac⟩ => ⟨hc, hba.trans hac⟩⟩

/-! ### Crossing a layer -/

/-- **Crossing a layer.** In a set connected for steps of sup length at most two, a chain from
`a` to a point at sup distance at least `R ≥ 1` from `a` meets the layer of the sites at sup
distance between `R` and `R + 1` from `a`. -/
theorem IsConnectedFor.exists_mem_layer {C : Finset (Site d)}
    (hC : IsConnectedFor (supAdj 2) C) {a b : Site d} (ha : a ∈ C) (hb : b ∈ C) {R : ℕ}
    (hR1 : 1 ≤ R) (hR : ∃ i, (R : ℤ) ≤ |b i - a i|) :
    ∃ c ∈ C, (∃ i, (R : ℤ) ≤ |c i - a i|) ∧ ∀ i, |c i - a i| ≤ R + 1 := by
  have key : ∀ x, Relation.ReflTransGen (fun u v => u ∈ C ∧ v ∈ C ∧ supAdj 2 u v) a x →
      (∀ i, |x i - a i| < R) ∨
        ∃ c ∈ C, (∃ i, (R : ℤ) ≤ |c i - a i|) ∧ ∀ i, |c i - a i| ≤ R + 1 := by
    intro x hx
    induction hx with
    | refl =>
      refine .inl fun i => ?_
      rw [sub_self, abs_zero]
      exact_mod_cast hR1
    | @tail u v _ huv ih =>
      rcases ih with hu | hu
      · by_cases hv : ∀ i, |v i - a i| < R
        · exact .inl hv
        · push Not at hv
          refine .inr ⟨v, huv.2.1, hv, fun i => ?_⟩
          have h₁ := huv.2.2.2 i
          have h₂ := Int.lt_iff_add_one_le.1 (hu i)
          have h₃ := _root_.abs_sub_le (v i) (u i) (a i)
          rw [abs_sub_comm] at h₁
          push_cast at h₁
          linarith
      · exact .inr hu
  rcases key b (hC a ha b hb) with h | h
  · obtain ⟨i, hi⟩ := hR
    exact absurd (h i) (not_lt.2 hi)
  · exact h

/-! ### Thickenings in boxes -/

/-- The thickening of a set contained in a box of radius `R` lies in the concentric box of radius
`R + 1`. -/
theorem thicken_subset_boxFinsetAt {C : Finset (Site d)} {x : Site d} {R : ℕ}
    (h : C ⊆ boxFinsetAt x R) : thicken C ⊆ boxFinsetAt x (R + 1) := by
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_thicken.1 hy
  refine mem_boxFinsetAt.2 fun i => ?_
  have h₁ := mem_boxFinsetAt.1 (h hc) i
  have h₂ := abs_sub_le (y i) (c i) (x i)
  push_cast
  linarith [hyc i]

/-- A site joined to a site far from the origin by a straight walk in coordinate `i` avoiding the
thickening is exterior. -/
private theorem isExterior_of_forall_coord_between_thinExt {C : Finset (Site d)} {y : Site d}
    {i : Fin d} {t : ℤ} (ht : (fillRadius C : ℤ) < |t|)
    (hz : ∀ z : Site d, (y i ≤ z i ∧ z i ≤ t ∨ t ≤ z i ∧ z i ≤ y i) → z ∉ thicken C) :
    IsExterior C y := by
  refine ⟨Function.update y i t, fun hmem => ?_, reflTransGen_of_forall_between fun z hz' => ?_⟩
  · have h := mem_boxFinset.1 hmem i
    rw [Function.update_self] at h
    exact absurd h (not_le.2 ht)
  · have h := hz' i
    rw [Function.update_self] at h
    exact hz z h

/-- The filled thickening lies in every box containing the thickening. -/
theorem filledThickening_subset_boxFinsetAt {C : Finset (Site d)} {x : Site d} {R : ℕ}
    (h : thicken C ⊆ boxFinsetAt x R) : filledThickening C ⊆ boxFinsetAt x R := by
  intro y hy
  by_contra hyR
  rw [mem_boxFinsetAt] at hyR
  push Not at hyR
  obtain ⟨i, hi⟩ := hyR
  have hout : ∀ z : Site d, (R : ℤ) < |z i - x i| → z ∉ thicken C := fun z hz hzT =>
    absurd (mem_boxFinsetAt.1 (h hzT) i) (not_le.2 hz)
  have h₁ := le_abs_self (y i)
  have h₂ := neg_abs_le (y i)
  refine mem_filledThickening.1 hy ?_
  rcases lt_abs.1 hi with hi' | hi'
  · refine isExterior_of_forall_coord_between_thinExt (i := i)
      (t := y i + fillRadius C + |y i| + 1) (lt_abs.2 (.inl (by omega))) fun z hz => hout z ?_
    exact lt_abs.2 (.inl (by omega))
  · refine isExterior_of_forall_coord_between_thinExt (i := i)
      (t := y i - fillRadius C - |y i| - 1) (lt_abs.2 (.inr (by omega))) fun z hz => hout z ?_
    exact lt_abs.2 (.inr (by omega))

/-! ### Leaving a set along a coordinate direction -/

private theorem abs_add_smul_unitVec_sub_thinExt (a : Site d) (i j : Fin d) (k : ℕ) :
    |(a + (k : ℤ) • unitVec i) j - a j| ≤ k := by
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, unitVec, Pi.single_apply]
  split_ifs <;> simp

private theorem abs_sub_smul_unitVec_sub_thinExt (a : Site d) (i j : Fin d) (k : ℕ) :
    |(a - (k : ℤ) • unitVec i) j - a j| ≤ k := by
  rw [Pi.sub_apply, sub_sub_cancel_left, abs_neg, Pi.smul_apply, smul_eq_mul, unitVec,
    Pi.single_apply]
  split_ifs <;> simp

/-- Walking from a point `a` of `F` in the direction `eᵢ` until leaving `F` after at most `k`
steps crosses a boundary bond of `F` based within sup distance `k` of `a`. -/
theorem exists_mem_edgeBoundary_of_add_notMem {F : Finset (Site d)} {a : Site d} (ha : a ∈ F)
    (i : Fin d) (k : ℕ) (hk : a + (k : ℤ) • unitVec i ∉ F) :
    ∃ b ∈ edgeBoundary F, ∀ j, |b.1 j - a j| ≤ k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_smul, add_zero] at hk
    exact absurd ha hk
  | succ k ih =>
    by_cases hk' : a + (k : ℤ) • unitVec i ∈ F
    · have heq : a + ((k + 1 : ℕ) : ℤ) • unitVec i = a + (k : ℤ) • unitVec i + unitVec i := by
        rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
      refine ⟨(a + (k : ℤ) • unitVec i, i), mem_edgeBoundary.2 fun hiff => hk ?_, fun j =>
        (abs_add_smul_unitVec_sub_thinExt a i j k).trans (by push_cast; linarith)⟩
      have h₁ : a + (k : ℤ) • unitVec i + unitVec i ∈ F := hiff.1 hk'
      rwa [heq]
    · obtain ⟨b, hb, hbk⟩ := ih hk'
      exact ⟨b, hb, fun j => (hbk j).trans (by push_cast; linarith)⟩

/-- Walking from a point `a` of `F` in the direction `-eᵢ` until leaving `F` after at most `k`
steps crosses a boundary bond of `F` based within sup distance `k` of `a`. -/
theorem exists_mem_edgeBoundary_of_sub_notMem {F : Finset (Site d)} {a : Site d} (ha : a ∈ F)
    (i : Fin d) (k : ℕ) (hk : a - (k : ℤ) • unitVec i ∉ F) :
    ∃ b ∈ edgeBoundary F, ∀ j, |b.1 j - a j| ≤ k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_smul, sub_zero] at hk
    exact absurd ha hk
  | succ k ih =>
    by_cases hk' : a - (k : ℤ) • unitVec i ∈ F
    · have heq : a - ((k + 1 : ℕ) : ℤ) • unitVec i + unitVec i = a - (k : ℤ) • unitVec i := by
        rw [Nat.cast_succ, add_smul, one_smul]
        abel
      refine ⟨(a - ((k + 1 : ℕ) : ℤ) • unitVec i, i), mem_edgeBoundary.2 fun hiff => hk ?_,
        fun j => abs_sub_smul_unitVec_sub_thinExt a i j (k + 1)⟩
      have h₁ : a - ((k + 1 : ℕ) : ℤ) • unitVec i + unitVec i ∈ F := by
        rw [heq]
        exact hk'
      exact hiff.2 h₁
    · obtain ⟨b, hb, hbk⟩ := ih hk'
      exact ⟨b, hb, fun j => (hbk j).trans (by push_cast; linarith)⟩

/-! ### Volume of the thickening and boxes inside components -/

private theorem card_boxFinsetAt_thinExt (z : Site d) (r : ℕ) :
    #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- The thickening of `C` has at most `3^d |C|` sites. -/
theorem card_thicken_le (C : Finset (Site d)) : #(thicken C) ≤ 3 ^ d * #C := by
  calc #(thicken C) ≤ ∑ c ∈ C, #(boxFinsetAt c 1) := card_biUnion_le
    _ = 3 ^ d * #C := by
      simp only [card_boxFinsetAt_thinExt, sum_const, smul_eq_mul]
      ring

/-- A box contained in `M` lies in the component of its center in `M` for sup-distance
adjacency of range two. -/
theorem boxFinsetAt_subset_componentFor {M : Finset (Site d)} {y : Site d} {R : ℕ}
    (h : boxFinsetAt y R ⊆ M) : boxFinsetAt y R ⊆ componentFor (supAdj 2) M y := by
  intro z hz
  refine mem_componentFor.2 ⟨h hz, ?_⟩
  have hpath : Relation.ReflTransGen (fun a b => a ∈ (↑(boxFinsetAt y R) : Set (Site d)) ∧
      b ∈ (↑(boxFinsetAt y R) : Set (Site d)) ∧ LatticeAdj a b) y z :=
    reflTransGen_of_forall_between fun w hw => mem_coe.2 (mem_boxFinsetAt.2 fun i => by
      have h₁ := hw i
      have h₂ := abs_le.1 (mem_boxFinsetAt.1 hz i)
      rw [abs_le]
      constructor <;> omega)
  exact Relation.ReflTransGen.mono (fun u v huv => ⟨h (mem_coe.1 huv.1), h (mem_coe.1 huv.2.1),
    huv.2.2.supAdj.mono (by norm_num)⟩) _ _ hpath

/-! ### Quotients by a positive integer -/

/-- Integers at distance at most `k` have quotients by `l ≥ 1` at distance at most
`⌈k / l⌉ = ⌊(k + l - 1) / l⌋`. -/
theorem abs_ediv_sub_ediv_le_of_abs_sub_le {l : ℕ} (hl : 0 < l) {a b : ℤ} {k : ℕ}
    (h : |a - b| ≤ k) : |a / (l : ℤ) - b / l| ≤ ((k + l - 1) / l : ℕ) := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have hcast : (((k + l - 1) / l : ℕ) : ℤ) = ((k : ℤ) + l - 1) / l := by
    rw [Int.natCast_div, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have ha := Int.emod_add_mul_ediv a l
  have hb := Int.emod_add_mul_ediv b l
  have ha₀ := Int.emod_nonneg a hl'.ne'
  have hb₀ := Int.emod_nonneg b hl'.ne'
  have ha₁ := Int.lt_iff_add_one_le.1 (Int.emod_lt_of_pos a hl')
  have hb₁ := Int.lt_iff_add_one_le.1 (Int.emod_lt_of_pos b hl')
  have hab := abs_le.1 h
  rw [hcast, abs_le]
  constructor
  · have : b / (l : ℤ) - a / l ≤ ((k : ℤ) + l - 1) / l := by
      rw [Int.le_ediv_iff_mul_le hl']
      linarith
    linarith
  · rw [Int.le_ediv_iff_mul_le hl']
    linarith

/-- Integers whose quotients by `l ≥ 1` are at distance `q` are at distance at most
`l q + l - 1`. -/
theorem abs_sub_le_mul_abs_ediv_sub_ediv_add {l : ℕ} (hl : 0 < l) (a b : ℤ) :
    |a - b| ≤ l * |a / (l : ℤ) - b / l| + (l - 1) := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have ha := Int.emod_add_mul_ediv a l
  have hb := Int.emod_add_mul_ediv b l
  have ha₀ := Int.emod_nonneg a hl'.ne'
  have hb₀ := Int.emod_nonneg b hl'.ne'
  have ha₁ := Int.lt_iff_add_one_le.1 (Int.emod_lt_of_pos a hl')
  have hb₁ := Int.lt_iff_add_one_le.1 (Int.emod_lt_of_pos b hl')
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (a / (l : ℤ) - b / l)) hl'.le
  have h₂ := mul_le_mul_of_nonneg_left (neg_abs_le (a / (l : ℤ) - b / l)) hl'.le
  rw [abs_le]
  constructor <;> linarith

end SandpileBall
