import SandpilePercolationBall.Combinatorics.PatternsList
import SandpilePercolationBall.Lattice.Basic

/-!
# Pigeonhole over translates of a list

Let `F` be a finite set of sites and `L` a finite set (a list). If every translate `x - ℓ`,
`x ∈ F`, `ℓ ∈ L`, belongs to a finite set `T` of translations, then summing over `o ∈ T` the
number of sites of `F` hit by `o + L` counts every site of `F` once per role `ℓ ∈ L`, so the sum
is `#F · #L`. Some translate therefore hits at least `#F · #L / #T` sites of `F`.

## Main statements

* `SandpileBall.sum_card_filter_sub_mem`: `∑_{o ∈ T} #{x ∈ F : x - o ∈ L} = #F · #L`.
* `SandpileBall.exists_translate_mul_card_le`: some `o ∈ T` has
  `#F · #L ≤ #T · #{x ∈ F : x - o ∈ L}`.
* `SandpileBall.exists_translate_listPositionsOf_hits`: the same for the list at radius `R`
  placed along the first axis, `L = {p e₁ : p ∈ listPositionsOf R s₀ b₀}`: if `F` has at least
  `a` sites and `T` at most `τ`, some translate hits at least `a N / τ` sites of `F`.
-/

namespace SandpileBall

open Finset

section Translates

variable {α : Type*} [AddCommGroup α] [DecidableEq α]

/-- Summing over the translations `o ∈ T` the number of sites `x ∈ F` with `x - o ∈ L` gives
`#F · #L`, provided every `x - ℓ` with `x ∈ F`, `ℓ ∈ L` lies in `T`. -/
theorem sum_card_filter_sub_mem (F L T : Finset α) (hT : ∀ x ∈ F, ∀ ℓ ∈ L, x - ℓ ∈ T) :
    ∑ o ∈ T, #(F.filter fun x => x - o ∈ L) = #F * #L := by
  have h1 : ∀ x ∈ F, #(T.filter fun o => x - o ∈ L) = #L := by
    intro x hx
    have : T.filter (fun o => x - o ∈ L) = L.image (fun ℓ => x - ℓ) := by
      ext o
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨-, ho⟩
        exact ⟨x - o, ho, by abel⟩
      · rintro ⟨ℓ, hℓ, rfl⟩
        exact ⟨hT x hx ℓ hℓ, by simpa using hℓ⟩
    rw [this, card_image_of_injective _ sub_right_injective]
  calc ∑ o ∈ T, #(F.filter fun x => x - o ∈ L)
      = ∑ o ∈ T, ∑ x ∈ F, if x - o ∈ L then 1 else 0 := by simp only [card_filter]
    _ = ∑ x ∈ F, ∑ o ∈ T, if x - o ∈ L then 1 else 0 := sum_comm
    _ = ∑ x ∈ F, #(T.filter fun o => x - o ∈ L) := by simp only [card_filter]
    _ = ∑ _x ∈ F, #L := sum_congr rfl h1
    _ = #F * #L := by rw [sum_const, smul_eq_mul]

/-- **Pigeonhole over translations.** If every `x - ℓ` with `x ∈ F`, `ℓ ∈ L` lies in the
nonempty set `T`, some `o ∈ T` satisfies `#F · #L ≤ #T · #{x ∈ F : x - o ∈ L}`. -/
theorem exists_translate_mul_card_le (F L T : Finset α) (hT : ∀ x ∈ F, ∀ ℓ ∈ L, x - ℓ ∈ T)
    (hTne : T.Nonempty) : ∃ o ∈ T, #F * #L ≤ #T * #(F.filter fun x => x - o ∈ L) := by
  refine exists_le_of_sum_le hTne ?_
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_card_filter_sub_mem F L T hT]

end Translates

variable {d : ℕ}

/-- The sites `p e₁`, `p ∈ P`, on the first coordinate axis of `ℤ^d`. -/
def axisSites (hd : 0 < d) (P : Finset ℤ) : Finset (Site d) :=
  P.image fun p => Pi.single (⟨0, hd⟩ : Fin d) p

theorem card_axisSites (hd : 0 < d) (P : Finset ℤ) : #(axisSites hd P) = #P :=
  card_image_of_injective _ fun p q h => by simpa using congrFun h ⟨0, hd⟩

theorem mem_axisSites {hd : 0 < d} {P : Finset ℤ} {x : Site d} :
    x ∈ axisSites hd P ↔ ∃ p ∈ P, Pi.single (⟨0, hd⟩ : Fin d) p = x := by
  simp [axisSites]

/-- **Pigeonhole for lists along the first axis.** Let `F` have at least `a` sites, and suppose
that for every `x ∈ F` and every position `p ∈ P` the translate `x - p e₁` lies in the
nonempty set `T` of at most `τ` translations. Then some `o ∈ T` satisfies
`a · #P ≤ τ · #{x ∈ F : x - o ∈ P e₁}`. -/
theorem exists_translate_axisSites_hits (hd : 0 < d) {F T : Finset (Site d)} {P : Finset ℤ}
    {a τ : ℕ} (ha : a ≤ #F) (hτ : #T ≤ τ)
    (hhit : ∀ x ∈ F, ∀ p ∈ P, x - Pi.single (⟨0, hd⟩ : Fin d) p ∈ T) (hTne : T.Nonempty) :
    ∃ o ∈ T, a * #P ≤ τ * #(F.filter fun x => x - o ∈ axisSites hd P) := by
  have hT : ∀ x ∈ F, ∀ ℓ ∈ axisSites hd P, x - ℓ ∈ T := by
    intro x hx ℓ hℓ
    obtain ⟨p, hp, rfl⟩ := mem_axisSites.1 hℓ
    exact hhit x hx p hp
  obtain ⟨o, ho, h⟩ := exists_translate_mul_card_le F (axisSites hd P) T hT hTne
  refine ⟨o, ho, ?_⟩
  rw [card_axisSites] at h
  calc a * #P ≤ #F * #P := Nat.mul_le_mul_right _ ha
    _ ≤ #T * _ := h
    _ ≤ τ * _ := Nat.mul_le_mul_right _ hτ

/-- **Pigeonhole for the list at radius `R`.** Let `F` have at least `a` sites, and suppose that
for every `x ∈ F` and every position `p` of the list `listPositionsOf R s₀ b₀` the translate
`x - p e₁` lies in the nonempty set `T` of at most `τ` translations. Then some translate `o ∈ T`
of the list hits at least `a N / τ` sites of `F`:
`a · N ≤ τ · #{x ∈ F : x - o ∈ P e₁}` with `N = listLength R s₀`. -/
theorem exists_translate_listPositionsOf_hits (hd : 0 < d) {s₀ b₀ : ℕ} (hb₀ : 1 ≤ b₀)
    (h : IsLargeBase s₀ b₀) (R : ℝ) {F T : Finset (Site d)} {a τ : ℕ} (ha : a ≤ #F)
    (hτ : #T ≤ τ)
    (hhit : ∀ x ∈ F, ∀ p ∈ listPositionsOf R s₀ b₀, x - Pi.single (⟨0, hd⟩ : Fin d) p ∈ T)
    (hTne : T.Nonempty) :
    ∃ o ∈ T, a * listLength R s₀ ≤
      τ * #(F.filter fun x => x - o ∈ axisSites hd (listPositionsOf R s₀ b₀)) := by
  rw [← card_listPositionsOf hb₀ h R]
  exact exists_translate_axisSites_hits hd ha hτ hhit hTne

end SandpileBall
