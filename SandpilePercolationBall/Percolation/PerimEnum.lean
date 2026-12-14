import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Enumerating labelled subsets

For a finite set `cand` and `L, J : ℕ`, `labelledSubsets L cand J` is the family of sets of `J`
pairs `(a, ℓ)` with `a ∈ cand`, `ℓ ∈ Fin L`, and pairwise distinct first components. Such a set
is determined by its `J`-element set of first components and a labelling of that set, so there
are at most `2 ^ #cand * L ^ J` of them (`card_labelledSubsets_le`).

We also record the elementary estimate `x ^ ⌊N / D⌋ ≤ x⁻¹ (x ^ (1 / D)) ^ N` for
`0 < x ≤ 1` (`pow_div_le_inv_mul_rpow`).
-/

open Finset

namespace SandpileBall

/-- The sets of `J` labelled points: `J` points of `cand`, each with a label in `Fin L`. -/
noncomputable def labelledSubsets {α : Type*} [DecidableEq α] (L : ℕ) (cand : Finset α) (J : ℕ) :
    Finset (Finset (α × Fin L)) :=
  (cand.powersetCard J).biUnion fun Pos =>
    (Pos.pi fun _ => (univ : Finset (Fin L))).image fun f =>
      Pos.attach.image fun o => (o.1, f o.1 o.2)

/-- There are at most `2 ^ #cand * L ^ J` labelled subsets with `J` elements. -/
theorem card_labelledSubsets_le {α : Type*} [DecidableEq α] (L : ℕ) (cand : Finset α) (J : ℕ) :
    #(labelledSubsets L cand J) ≤ 2 ^ #cand * L ^ J := by
  unfold labelledSubsets
  refine card_biUnion_le.trans ?_
  have h : ∀ Pos ∈ cand.powersetCard J,
      #((Pos.pi fun _ => (univ : Finset (Fin L))).image fun f =>
        Pos.attach.image fun o => (o.1, f o.1 o.2)) ≤ L ^ J := by
    intro Pos hPos
    refine card_image_le.trans ?_
    rw [card_pi, prod_const, card_univ, Fintype.card_fin, (mem_powersetCard.1 hPos).2]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, smul_eq_mul, card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

/-- A set of labelled points of `cand` with distinct points and `J` elements is a labelled
subset. -/
theorem mem_labelledSubsets {α : Type*} [DecidableEq α] {L : ℕ} {cand : Finset α} {J : ℕ}
    {P : Finset (α × Fin L)} (hcand : ∀ π ∈ P, π.1 ∈ cand)
    (hinj : ∀ π ∈ P, ∀ π' ∈ P, π.1 = π'.1 → π = π') (hJ : #P = J) :
    P ∈ labelledSubsets L cand J := by
  have hPos : P.image Prod.fst ∈ cand.powersetCard J := by
    rw [mem_powersetCard]
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨π, hπ, rfl⟩ := mem_image.1 ha
      exact hcand π hπ
    · rw [card_image_of_injOn (fun π hπ π' hπ' h => hinj π hπ π' hπ' h), hJ]
  let f : ∀ a ∈ P.image Prod.fst, Fin L := fun _ ha => (Classical.choose (mem_image.1 ha)).2
  unfold labelledSubsets
  refine mem_biUnion.2 ⟨P.image Prod.fst, hPos, mem_image.2 ⟨f, mem_pi.2 fun _ _ => mem_univ _,
    ?_⟩⟩
  ext π
  rw [mem_image]
  constructor
  · rintro ⟨⟨a, ha⟩, -, rfl⟩
    have hc := Classical.choose_spec (mem_image.1 ha)
    have he : (a, f a ha) = Classical.choose (mem_image.1 ha) :=
      Prod.ext hc.2.symm rfl
    rw [he]
    exact hc.1
  · intro hπ
    have ha : π.1 ∈ P.image Prod.fst := mem_image_of_mem _ hπ
    refine ⟨⟨π.1, ha⟩, mem_attach _ _, ?_⟩
    have hc := Classical.choose_spec (mem_image.1 ha)
    have he : (Classical.choose (mem_image.1 ha)).2 = π.2 :=
      congrArg Prod.snd (hinj _ hc.1 π hπ hc.2)
    exact Prod.ext rfl he

/-- Every labelled subset has `J` elements. -/
theorem card_of_mem_labelledSubsets {α : Type*} [DecidableEq α] {L : ℕ} {cand : Finset α}
    {J : ℕ} {P : Finset (α × Fin L)} (hP : P ∈ labelledSubsets L cand J) : #P = J := by
  unfold labelledSubsets at hP
  obtain ⟨Pos, hPos, hP⟩ := mem_biUnion.1 hP
  obtain ⟨f, -, rfl⟩ := mem_image.1 hP
  rw [card_image_of_injective _ ?_, card_attach, (mem_powersetCard.1 hPos).2]
  intro o o' h
  exact Subtype.ext (congrArg Prod.fst h)

/-- The exponent bound `N / D - 1 ≤ ⌊N / D⌋` for `D > 0`. -/
private lemma div_sub_one_le_natDiv (N D : ℕ) (hD : 0 < D) :
    1 / (D : ℝ) * N - 1 ≤ ((N / D : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hlt : (N : ℝ) < ((N / D : ℕ) : ℝ) * D + D := by exact_mod_cast Nat.lt_div_mul_add hD
  rw [one_div_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ hDpos]
  linarith

/-- Integer division in the exponent, for a base in `(0, 1]`. -/
theorem pow_div_le_inv_mul_rpow {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) (N D : ℕ) (hD : 0 < D) :
    x ^ (N / D) ≤ x⁻¹ * (x ^ (1 / (D : ℝ))) ^ N := by
  rw [← Real.rpow_natCast (x ^ (1 / (D : ℝ))), ← Real.rpow_mul hx₀.le, ← Real.rpow_natCast,
    ← Real.rpow_neg_one, ← Real.rpow_add hx₀, neg_add_eq_sub]
  exact Real.rpow_le_rpow_of_exponent_ge hx₀ hx₁ (div_sub_one_le_natDiv N D hD)

end SandpileBall
