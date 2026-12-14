import SandpilePercolationBall.LocalDensity.Recurrent

/-!
# Lower bounds for burnable heights

Let `η` be burnable on a set `F` of sites and let `E ⊆ F` be finite. By the burning bound
(`IsBurnable.sum_degreeIn_le`), twice the total height on `E` is at least the sum over `x ∈ E` of
the number of open neighbours of `x` inside `E`. When `E` lies in the infinite cluster, every site
of `E` has at least one open bond, and the open bonds that leave `E` start at sites of `E` having an
open neighbour outside `E`, each carrying at most `2 d` of them. Hence
```
  #E - 2 d · #B ≤ 2 ∑_{x ∈ E} η x
```
for every finite `B` containing the sites of `E` that have an open neighbour outside `E`. This is
the lower bound on the density of heights used to show that the forcing limit is at least half the
density of the infinite cluster.

## Main statements

* `one_le_degree_of_mem_infiniteCluster`: every site of the infinite cluster has an open bond.
* `degree_le_two_mul`: every site has at most `2 d` open bonds.
* `degreeIn_eq_degree_of_forall`: a site all of whose open neighbours lie in `E` has all its open
  bonds inside `E`.
* `sum_heights_ge_of_isBurnable`: the inequality above.
-/

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-- Every site of the infinite cluster has at least one open bond. -/
theorem one_le_degree_of_mem_infiniteCluster {x : Site d} (hx : x ∈ infiniteCluster ω) :
    1 ≤ degree ω x := by
  obtain ⟨a, ha, b, -, hab⟩ := exists_openAdj_mem_notMem (Finset.mem_singleton_self x) hx
  rw [Finset.mem_singleton] at ha
  subst ha
  exact (one_le_degreeIn (Finset.mem_singleton_self b) hab).trans (degreeIn_le_degree _ _)

/-- Every site has at most `2 d` open bonds. -/
theorem degree_le_two_mul (ω : Config d) (x : Site d) : degree ω x ≤ 2 * d := by
  unfold degree bondIndicator
  calc ∑ i : Fin d, ((if ω (x, i) then 1 else 0) + (if ω (x - unitVec i, i) then 1 else 0))
      ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = 2 * d := by simp [mul_comm]

/-- If every open neighbour of `x` lies in `E`, then every open bond at `x` leads into `E`. -/
theorem degreeIn_eq_degree_of_forall {E : Finset (Site d)} {x : Site d}
    (h : ∀ y, OpenAdj ω x y → y ∈ E) : degreeIn ω E x = degree ω x := by
  rw [← openDegreeIn_eq_degreeIn]
  unfold openDegreeIn degree bondIndicator
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : ω (x, i) = true → x + unitVec i ∈ E := fun hb => h _ ⟨i, Or.inl ⟨rfl, hb⟩⟩
  have h₂ : ω (x - unitVec i, i) = true → x - unitVec i ∈ E :=
    fun hb => h _ ⟨i, Or.inr ⟨(sub_add_cancel x _).symm, hb⟩⟩
  congr 1
  · by_cases hb : ω (x, i) = true
    · simp [hb, h₁ hb]
    · simp [hb]
  · by_cases hb : ω (x - unitVec i, i) = true
    · simp [hb, h₂ hb]
    · simp [hb]

/-- At a site `x` of the infinite cluster, the number of open neighbours of `x` inside `E` is at
least `1`, or at least `1 - 2 d` if `x` lies in `B`, provided `x` lies in `B` as soon as it has an
open neighbour outside `E`. -/
theorem one_sub_le_degreeIn {E B : Finset (Site d)} {x : Site d} (hxV : x ∈ infiniteCluster ω)
    (hB : ∀ y, OpenAdj ω x y → y ∉ E → x ∈ B) :
    1 - 2 * (d : ℤ) * (if x ∈ B then 1 else 0) ≤ degreeIn ω E x := by
  have h1 : (1 : ℤ) ≤ degree ω x := by exact_mod_cast one_le_degree_of_mem_infiniteCluster hxV
  have h2 : (degree ω x : ℤ) ≤ 2 * d := by exact_mod_cast degree_le_two_mul ω x
  by_cases hx : x ∈ B
  · simp only [hx, ↓reduceIte, mul_one]
    have : (0 : ℤ) ≤ degreeIn ω E x := Int.natCast_nonneg _
    omega
  · have hall : ∀ y, OpenAdj ω x y → y ∈ E := fun y hxy => by
      by_contra hy
      exact hx (hB y hxy hy)
    simp only [hx, ↓reduceIte, mul_zero, sub_zero]
    rw [degreeIn_eq_degree_of_forall hall]
    exact h1

/-- **Lower bound on burnable heights.** Let `η` be burnable on `F` and let `E ⊆ F` be a finite
set of sites of the infinite cluster. If `B` contains every site of `E` that has an open neighbour
outside `E`, then `#E - 2 d · #B ≤ 2 ∑_{x ∈ E} η x`. -/
theorem sum_heights_ge_of_isBurnable {η : Site d → ℤ} {F : Set (Site d)}
    (hb : IsBurnable ω η F) {E B : Finset (Site d)} (hEF : (E : Set (Site d)) ⊆ F)
    (hEV : (E : Set (Site d)) ⊆ infiniteCluster ω)
    (hB : ∀ x ∈ E, ∀ y, OpenAdj ω x y → y ∉ E → x ∈ B) :
    (E.card : ℤ) - 2 * d * B.card ≤ 2 * ∑ x ∈ E, η x := by
  classical
  have hcard : ((E.filter (· ∈ B)).card : ℤ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  have hsum : ∑ x ∈ E, (1 - 2 * (d : ℤ) * (if x ∈ B then 1 else 0)) =
      E.card - 2 * d * (E.filter (· ∈ B)).card := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  calc (E.card : ℤ) - 2 * d * B.card
      ≤ E.card - 2 * d * (E.filter (· ∈ B)).card := by
        have := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℤ) ≤ 2 * d)
        linarith
    _ = ∑ x ∈ E, (1 - 2 * (d : ℤ) * (if x ∈ B then 1 else 0)) := hsum.symm
    _ ≤ ∑ x ∈ E, (degreeIn ω E x : ℤ) :=
        Finset.sum_le_sum fun x hx => one_sub_le_degreeIn (hEV hx) (hB x hx)
    _ ≤ 2 * ∑ x ∈ E, η x := hb.sum_degreeIn_le hEF

end SandpileBall
