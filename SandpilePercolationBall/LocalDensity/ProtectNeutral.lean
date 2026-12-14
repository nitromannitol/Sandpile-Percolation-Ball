import SandpilePercolationBall.LocalDensity.ProtectDef

/-!
# Neutral poles on the infinite cluster

A pole `f : ℤ^d → ℤ` is neutral on the infinite cluster `V` (`IsNeutralPoleOn ω f`) if it vanishes
off a finite set `S ⊆ V` and `∑_{x ∈ S} f(x) = 0`. Moments of such poles against a coordinate
lift do not depend on the additive constant of the lift.

## Main statements

* `SandpileBall.IsNeutralPoleOn.sum_eq_zero`: the sum over any finite set off which the pole
  vanishes is zero.
* `SandpileBall.IsAdmissibleList.isNeutralPoleOn`: the sum of an admissible choice list is
  neutral on the infinite cluster, and so are the sums of its two children.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- A pole `f` is neutral on the infinite cluster: it vanishes off a finite set `S` of sites of the
infinite cluster, and its sum over `S` is zero. -/
def IsNeutralPoleOn (ω : Config d) (f : Site d → ℤ) : Prop :=
  ∃ S : Finset (Site d), (S : Set (Site d)) ⊆ infiniteCluster ω ∧ (∀ x, x ∉ S → f x = 0) ∧
    ∑ x ∈ S, f x = 0

/-- Two finite sets off which a function vanishes give the same sum. -/
theorem sum_eq_sum_of_eq_zero_of_notMem {M : Type*} [AddCommMonoid M] {f : Site d → M}
    {A B : Finset (Site d)} (hA : ∀ x, x ∉ A → f x = 0) (hB : ∀ x, x ∉ B → f x = 0) :
    ∑ x ∈ A, f x = ∑ x ∈ B, f x := by
  classical
  have h₁ : ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x :=
    sum_subset inter_subset_left fun x hxA hx => hB x fun hxB => hx (mem_inter.2 ⟨hxA, hxB⟩)
  have h₂ : ∑ x ∈ A ∩ B, f x = ∑ x ∈ B, f x :=
    sum_subset inter_subset_right fun x hxB hx => hA x fun hxA => hx (mem_inter.2 ⟨hxA, hxB⟩)
  rw [← h₁, h₂]

variable {ω : Config d} {f : Site d → ℤ}

/-- The sum of a neutral pole over any finite set off which it vanishes is zero. -/
theorem IsNeutralPoleOn.sum_eq_zero (hf : IsNeutralPoleOn ω f) {T : Finset (Site d)}
    (hT : ∀ x, x ∉ T → f x = 0) : ∑ x ∈ T, f x = 0 := by
  obtain ⟨S, -, hS, hsum⟩ := hf
  rw [sum_eq_sum_of_eq_zero_of_notMem hT hS, hsum]

/-- A neutral pole vanishes off the infinite cluster. -/
theorem IsNeutralPoleOn.eq_zero_of_notMem (hf : IsNeutralPoleOn ω f) {x : Site d}
    (hx : x ∉ infiniteCluster ω) : f x = 0 := by
  obtain ⟨S, hSV, hS, -⟩ := hf
  exact hS x fun hxS => hx (hSV hxS)

/-- **Translation covariance of neutrality.** A pole `f` is neutral on the infinite cluster of the
shifted configuration `shiftConfig v ω` if and only if its translate `x ↦ f (x - v)` is neutral
on the infinite cluster of `ω`. -/
theorem isNeutralPoleOn_shiftConfig_iff {v : Site d} :
    IsNeutralPoleOn (shiftConfig v ω) f ↔ IsNeutralPoleOn ω fun x => f (x - v) := by
  constructor
  · rintro ⟨S, hSV, hS, hsum⟩
    refine ⟨S.map (Equiv.addRight v).toEmbedding, fun y hy => ?_, fun y hy => hS _ fun h => hy ?_,
      ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact mem_infiniteCluster_shiftConfig.1 (hSV hx)
    · exact mem_map.2 ⟨y - v, h, by simp⟩
    · rw [sum_map]
      simpa using hsum
  · rintro ⟨S, hSV, hS, hsum⟩
    refine ⟨S.map (Equiv.subRight v).toEmbedding, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      refine mem_infiniteCluster_shiftConfig.2 ?_
      simpa using hSV hx
    · have h := hS (y + v) fun h => hy (mem_map.2 ⟨y + v, h, by simp⟩)
      simpa using h
    · rw [sum_map]
      simpa using hsum

variable {P : ProtectSetup d} {s₀ j : ℕ} {start : Site d} {c : ℤ → Site d → ℤ}

theorem mem_siteCubeAt_iff_mem_latticeCube {x z : Site d} {n : ℕ} :
    x ∈ siteCubeAt z n ↔ x ∈ latticeCube z n :=
  mem_siteCubeAt

/-- A good coefficient vanishes off `S_z = V ∩ Q_{m+1}(z)`. -/
theorem eq_zero_of_notMem_cubeSites {z : Site d} {g : Site d → ℤ} (hg : IsPatternCoeff P z g)
    (hgood : g ≠ 0 → IsGoodChoice P ω z g) {x : Site d} (hx : x ∉ cubeSites ω z (P.m + 1)) :
    g x = 0 := by
  by_contra hgx
  have hg0 : g ≠ 0 := fun h => hgx (by rw [h, Pi.zero_apply])
  refine hx (mem_cubeSites.2 ⟨?_, (hgood hg0).1 x hgx⟩)
  by_contra hxQ
  exact hgx (hg.1 x fun h => hxQ (mem_siteCubeAt_iff_mem_latticeCube.1 h))

/-- **The sum of an admissible list is neutral on the infinite cluster.** -/
theorem IsAdmissibleList.isNeutralPoleOn (hc : IsAdmissibleList P s₀ ω j start c) :
    IsNeutralPoleOn ω (listPole P s₀ j c) := by
  classical
  set S := (patternPositions s₀ P.b₀ j).biUnion
    fun p => cubeSites ω (patternCentre P start p) (P.m + 1) with hS
  have hvan : ∀ p ∈ patternPositions s₀ P.b₀ j, ∀ x, x ∉ S → c p x = 0 := by
    intro p hp x hx
    refine eq_zero_of_notMem_cubeSites (hc p hp).1 (hc p hp).2 fun hxc => hx ?_
    exact mem_biUnion.2 ⟨p, hp, hxc⟩
  refine ⟨S, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨p, -, hxp⟩ := mem_biUnion.1 hx
    exact coe_cubeSites_subset ω _ _ hxp
  · exact sum_eq_zero fun p hp => hvan p hp x hx
  · simp only [listPole]
    rw [sum_comm]
    refine sum_eq_zero fun p hp => ?_
    rw [sum_eq_sum_of_eq_zero_of_notMem (hvan p hp) (hc p hp).1.1]
    exact (hc p hp).1.2.2

/-- The sum of the right child of an admissible list is neutral on the infinite cluster. -/
theorem IsAdmissibleList.isNeutralPoleOn_right (hc : IsAdmissibleList P s₀ ω (j + 1) start c) :
    IsNeutralPoleOn ω (listPole P s₀ j fun p => c (p + patternShift s₀ P.b₀ j)) :=
  hc.right.isNeutralPoleOn

end SandpileBall
