import SandpilePercolationBall.Percolation.SparseFailuresIndep

/-!
# Splitting a triadic cube into sparse classes

Let `2n + 1 = L M = 3^m`. Every integer of `[0, 3^m)` is uniquely `α + L β` with `α ∈ [0, L)` and
`β ∈ [0, M)`. Hence the sites `blockSite z n L a b = z - n + a + L b` (coordinatewise), for
`a ∈ [0, L)^d` and `b ∈ [0, M)^d`, enumerate the triadic cube `□_m(z)` without repetition. For a
fixed `a`, two distinct sites of the class `{blockSite z n L a b | b}` are at sup-distance at
least `L`, so when `2ℓ < L` the sets of bonds near them, at distance `ℓ`, are disjoint.

## Main definitions

* `blockSite z n L a b`: the site `z - n + a + L b`.

## Main statements

* `range_blockSite`, `blockSite_injective`: the enumeration of `□_m(z)`.
* `ncard_inter_triadicCube_eq_sum_blockSite`: `|V ∩ □_m(z)|` as a sum over the enumeration.
* `disjoint_bondsNear_blockSite`: the bond sets near the sites of one class are disjoint.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-- The site `z - n + a + L b`, coordinatewise, for `a ∈ [0, L)^d` and `b ∈ [0, M)^d`. -/
def blockSite (z : Site d) (n L : ℕ) {M : ℕ} (a : Fin d → Fin L) (b : Fin d → Fin M) :
    Site d :=
  fun i => z i - n + ((a i : ℕ) : ℤ) + L * ((b i : ℕ) : ℤ)

/-- Every integer of `[0, L M)` is `α + L β` with `α ∈ [0, L)` and `β ∈ [0, M)`. -/
lemma exists_fin_add_mul_eq {L M : ℕ} (hL : 0 < L) {u : ℤ} (hu₀ : 0 ≤ u)
    (hu : u < L * M) : ∃ (α : Fin L) (β : Fin M), ((α : ℕ) : ℤ) + L * ((β : ℕ) : ℤ) = u := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h₁ := Int.emod_nonneg u hL'.ne'
  have h₂ := Int.emod_lt_of_pos u hL'
  have h₃ : 0 ≤ u / L := Int.ediv_nonneg hu₀ hL'.le
  have h₄ : u / L < M := (Int.ediv_lt_iff_lt_mul hL').2 (by linarith)
  refine ⟨⟨(u % L).toNat, by omega⟩, ⟨(u / L).toNat, by omega⟩, ?_⟩
  simp only [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₃]
  exact Int.emod_add_mul_ediv u L

/-- The decomposition `α + L β` is unique. -/
lemma fin_eq_of_add_mul_eq {L M : ℕ} {α α' : Fin L} {β β' : Fin M}
    (h : (α : ℕ) + L * β = α' + L * β') : α = α' ∧ β = β' := by
  have hL : 0 < L := α.pos
  have hmod := congrArg (· % L) h
  have hdiv := congrArg (· / L) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt α.isLt, Nat.mod_eq_of_lt α'.isLt] at hmod
  simp only [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt α.isLt, Nat.div_eq_of_lt α'.isLt,
    zero_add] at hdiv
  exact ⟨Fin.ext hmod, Fin.ext hdiv⟩

/-- The sites `blockSite z n L a b` are distinct. -/
theorem blockSite_injective (z : Site d) (n L M : ℕ) :
    Function.Injective fun ab : (Fin d → Fin L) × (Fin d → Fin M) =>
      blockSite z n L ab.1 ab.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have hi : ∀ i, (a i : ℕ) + L * b i = a' i + L * b' i := fun i => by
    have := congrFun h i
    simp only [blockSite] at this
    have h' : ((a i : ℕ) : ℤ) + L * ((b i : ℕ) : ℤ) = ((a' i : ℕ) : ℤ) + L * ((b' i : ℕ) : ℤ) :=
      by linarith
    exact_mod_cast h'
  exact Prod.ext (funext fun i => (fin_eq_of_add_mul_eq (hi i)).1)
    (funext fun i => (fin_eq_of_add_mul_eq (hi i)).2)

/-- If `2n + 1 = L M = 3^m`, the sites `blockSite z n L a b` are the sites of `□_m(z)`. -/
theorem range_blockSite {m n L M : ℕ} (hn : 2 * n + 1 = 3 ^ m) (hLM : L * M = 3 ^ m)
    (z : Site d) :
    Set.range (fun ab : (Fin d → Fin L) × (Fin d → Fin M) => blockSite z n L ab.1 ab.2) =
      triadicCube m z := by
  have hn' : (2 * n + 1 : ℤ) = 3 ^ m := by exact_mod_cast hn
  have hLM' : (L * M : ℤ) = 3 ^ m := by exact_mod_cast hLM
  ext x
  simp only [Set.mem_range, Prod.exists, triadicCube, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, rfl⟩ i
    have ha : ((a i : ℕ) : ℤ) + 1 ≤ L := by exact_mod_cast (a i).isLt
    have hb : ((b i : ℕ) : ℤ) + 1 ≤ M := by exact_mod_cast (b i).isLt
    have hLb : (L : ℤ) * (((b i : ℕ) : ℤ) + 1) ≤ L * M :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h₀ : (0 : ℤ) ≤ L * ((b i : ℕ) : ℤ) := by positivity
    have h₁ : (0 : ℤ) ≤ ((a i : ℕ) : ℤ) := by positivity
    simp only [blockSite]
    rw [show z i - n + ((a i : ℕ) : ℤ) + L * ((b i : ℕ) : ℤ) - z i =
      -n + ((a i : ℕ) : ℤ) + L * ((b i : ℕ) : ℤ) by ring]
    have h₂ : |-(n : ℤ) + ((a i : ℕ) : ℤ) + L * ((b i : ℕ) : ℤ)| ≤ n := by
      rw [abs_le]
      constructor <;> nlinarith
    linarith
  · intro hx
    have hL : 0 < L := Nat.pos_of_ne_zero fun h => by
      have : 0 < 3 ^ m := by positivity
      simp only [h, zero_mul] at hLM
      omega
    have hu : ∀ i, ∃ (α : Fin L) (β : Fin M), ((α : ℕ) : ℤ) + L * ((β : ℕ) : ℤ) =
        x i - z i + n := fun i => by
      have h := abs_le.1 (show |x i - z i| ≤ n by linarith [hx i])
      exact exists_fin_add_mul_eq hL (by linarith) (by linarith)
    choose a b hab using hu
    refine ⟨a, b, funext fun i => ?_⟩
    simp only [blockSite]
    linarith [hab i]

/-- **Counting in a triadic cube.** If `2n + 1 = L M = 3^m`, the number of sites of `V` in
`□_m(z)` is the sum of the indicator of `V` over the sites `blockSite z n L a b`. -/
theorem ncard_inter_triadicCube_eq_sum_blockSite {m n L M : ℕ} (hn : 2 * n + 1 = 3 ^ m)
    (hLM : L * M = 3 ^ m) (V : Set (Site d)) (z : Site d) :
    ((V ∩ triadicCube m z).ncard : ℝ) =
      ∑ ab : (Fin d → Fin L) × (Fin d → Fin M), V.indicator 1 (blockSite z n L ab.1 ab.2) := by
  classical
  set φ := fun ab : (Fin d → Fin L) × (Fin d → Fin M) => blockSite z n L ab.1 ab.2
  have hset : V ∩ triadicCube m z = φ '' ((univ.filter fun ab => φ ab ∈ V : Finset _) :
      Set ((Fin d → Fin L) × (Fin d → Fin M))) := by
    rw [← range_blockSite hn hLM z, ← Set.image_preimage_eq_inter_range]
    congr 1
    ext ab
    simp only [Set.mem_preimage, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rfl
  rw [hset, Set.ncard_image_of_injective _ (blockSite_injective z n L M), Set.ncard_coe_finset,
    card_filter, Nat.cast_sum]
  refine sum_congr rfl fun ab _ => ?_
  by_cases h : φ ab ∈ V <;> simp [φ, h] at h ⊢

/-- For `2ℓ < L`, the sets of bonds at distance `ℓ` from two distinct sites of one class
`{blockSite z n L a b | b}` are disjoint. -/
theorem disjoint_bondsNear_blockSite {n L M ℓ : ℕ} (hL : 2 * ℓ < L) (z : Site d)
    (a : Fin d → Fin L) {b b' : Fin d → Fin M} (hbb : b ≠ b') :
    Disjoint (bondsNear (blockSite z n L a b) ℓ) (bondsNear (blockSite z n L a b') ℓ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hbb
  refine disjoint_bondsNear (i := i) ?_
  have hne : ((b i : ℕ) : ℤ) - ((b' i : ℕ) : ℤ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast Fin.val_injective.ne hi
  have h₁ := Int.one_le_abs hne
  have hdiff : blockSite z n L a b i - blockSite z n L a b' i =
      L * (((b i : ℕ) : ℤ) - ((b' i : ℕ) : ℤ)) := by
    simp only [blockSite]
    ring
  have h₂ : 2 * (ℓ : ℤ) < |blockSite z n L a b i - blockSite z n L a b' i| := by
    rw [hdiff, abs_mul, Nat.abs_cast]
    have hL' : 2 * (ℓ : ℤ) < L := by exact_mod_cast hL
    nlinarith
  have h₃ : (2 * (ℓ : ℤ) : ℝ) < ((|blockSite z n L a b i - blockSite z n L a b' i| : ℤ) : ℝ) := by
    exact_mod_cast h₂
  push_cast at h₃
  exact h₃

end SandpileBall
