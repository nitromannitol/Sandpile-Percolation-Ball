import SandpilePercolationBall.LocalDensity.ProtectBase

/-!
# Protecting sums: the geometry of the patterns and the finite families of charges

Fix the axis vector `e = e₁`, the first coordinate vector. For the pattern of size `2^j s₀` with
left endpoint `start`, let `U` be the union of the cubes `Q_{m+1}(z)` over its centres
`z = start + p e`. It has at most `2^j s₀ (2m + 3)^d` sites, and since every position satisfies
`0 ≤ p ≤ b₀ (2 ⌈exp ((2^j s₀)^{0.9})⌉ - 1)`, it lies in a cube of side comparable to
`b₀ ⌈exp ((2^j s₀)^{0.9})⌉` around `start`.

The sum of an admissible list vanishes off `U` and has entries at most `2^j s₀ J₀` in absolute
value. Hence it lies in the finite family of the integer charges vanishing off `U` with entries at
most `N = 2^j s₀ J₀`, which has at most `(2N + 1)^{#U}` members and does not depend on the
configuration.

The two halves of the pattern of size `2^{j+1} s₀` with left endpoint `0` have left endpoints `0`
and `patternShift s₀ b₀ j • e`. If `R + m + 1 + 2 ⌈exp ((2^j s₀)^{0.9})⌉` is less than
`⌈exp ((2^{j+1} s₀)^{0.9})⌉`, the set `U` of each half avoids the cube of radius `R` around the
left endpoint of the other half.

## Main statements

* `SandpileBall.card_patternSupport_le`: `U` has at most `2^j s₀ (2m + 3)^d` sites.
* `SandpileBall.card_boundedCharges_le`: the charges vanishing off `U` with entries at most `N`
  are at most `(2N + 1)^{#U}`.
* `SandpileBall.IsAdmissibleList.listPole_mem_boundedCharges`: the sum of an admissible list is
  such a charge, with `N = 2^j s₀ J₀`.
* `SandpileBall.patternSupport_subset_latticeCube`: `U` lies in the cube of radius
  `2 b₀ ⌈exp ((2^j s₀)^{0.9})⌉ + m + 1` around `start`.
* `SandpileBall.notMem_latticeCube_of_mem_patternSupport_right`,
  `SandpileBall.notMem_latticeCube_of_mem_patternSupport_left`: the separation of the halves.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- The union `U` of the cubes `Q_{m+1}(z)` over the centres `z` of the pattern of size `2^j s₀`
with left endpoint `start`. -/
noncomputable def patternSupport (P : ProtectSetup d) (s₀ j : ℕ) (start : Site d) :
    Finset (Site d) :=
  (patternPositions s₀ P.b₀ j).biUnion fun p => siteCubeAt (patternCentre P start p) (P.m + 1)

/-- The pattern of size `2^j s₀` has at most `2^j s₀` positions. -/
theorem card_patternPositions_le (s₀ b₀ j : ℕ) : #(patternPositions s₀ b₀ j) ≤ 2 ^ j * s₀ :=
  card_image_le.trans (card_range _).le

/-- `U` has at most `2^j s₀ (2m + 3)^d` sites. -/
theorem card_patternSupport_le (P : ProtectSetup d) (s₀ j : ℕ) (start : Site d) :
    #(patternSupport P s₀ j start) ≤ 2 ^ j * s₀ * (2 * P.m + 3) ^ d := by
  refine card_biUnion_le.trans ?_
  have hcard : ∀ p ∈ patternPositions s₀ P.b₀ j,
      #(siteCubeAt (patternCentre P start p) (P.m + 1)) = (2 * P.m + 3) ^ d := by
    intro p _
    rw [card_siteCubeAt]
    ring
  rw [sum_const_nat hcard]
  exact Nat.mul_le_mul_right _ (card_patternPositions_le _ _ _)

open Classical in
/-- The integer charges vanishing off `U` with entries at most `N` in absolute value. -/
noncomputable def boundedCharges (U : Finset (Site d)) (N : ℕ) : Finset (Site d → ℤ) :=
  (Fintype.piFinset fun _ : U => Icc (-(N : ℤ)) N).image (extendByZero U)

/-- The members of `boundedCharges U N` are the integer charges vanishing off `U` with entries at
most `N` in absolute value. -/
theorem mem_boundedCharges {U : Finset (Site d)} {N : ℕ} {f : Site d → ℤ} :
    f ∈ boundedCharges U N ↔ (∀ x, x ∉ U → f x = 0) ∧ ∀ x, |f x| ≤ N := by
  classical
  simp only [boundedCharges, mem_image, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun x hx => extendByZero_of_notMem g hx, fun x => ?_⟩
    by_cases hx : x ∈ U
    · rw [extendByZero_of_mem g hx]
      exact abs_le.2 (hg _)
    · rw [extendByZero_of_notMem g hx, abs_zero]
      positivity
  · rintro ⟨hvan, hle⟩
    refine ⟨fun x => f x, fun x => abs_le.1 (hle x), funext fun x => ?_⟩
    by_cases hx : x ∈ U
    · rw [extendByZero_of_mem _ hx]
    · rw [extendByZero_of_notMem _ hx, hvan x hx]

/-- The family `boundedCharges U N` has at most `(2N + 1)^{#U}` members. -/
theorem card_boundedCharges_le (U : Finset (Site d)) (N : ℕ) :
    #(boundedCharges U N) ≤ (2 * N + 1) ^ #U := by
  classical
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, Int.card_Icc]
  have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [h]

/-- A member `f` of `boundedCharges U N` has `∑_{x ∈ U} |f x| ≤ #U N`. -/
theorem sum_abs_le_of_mem_boundedCharges {U : Finset (Site d)} {N : ℕ} {f : Site d → ℤ}
    (hf : f ∈ boundedCharges U N) : ∑ x ∈ U, |(f x : ℝ)| ≤ #U * N := by
  have h := (mem_boundedCharges.1 hf).2
  calc ∑ x ∈ U, |(f x : ℝ)| ≤ ∑ _x ∈ U, (N : ℝ) := sum_le_sum fun x _ => by
        rw [← Int.cast_abs]
        exact_mod_cast h x
    _ = #U * N := by rw [sum_const, nsmul_eq_mul]

/-- The sum of an admissible list for the pattern of size `2^j s₀` with left endpoint `start` is
an integer charge vanishing off `U` with entries at most `2^j s₀ J₀` in absolute value. -/
theorem IsAdmissibleList.listPole_mem_boundedCharges {P : ProtectSetup d} {s₀ j : ℕ}
    {ω : Config d} {start : Site d} {c : ℤ → Site d → ℤ}
    (hc : IsAdmissibleList P s₀ ω j start c) :
    listPole P s₀ j c ∈ boundedCharges (patternSupport P s₀ j start) (2 ^ j * s₀ * P.J₀) := by
  have hvan : ∀ x, x ∉ patternSupport P s₀ j start → listPole P s₀ j c x = 0 := by
    intro x hx
    refine sum_eq_zero fun p hp => (hc p hp).1.1 x fun hxp => hx ?_
    exact mem_biUnion.2 ⟨p, hp, hxp⟩
  refine mem_boundedCharges.2 ⟨hvan, fun x => ?_⟩
  have hcard : ((#(patternPositions s₀ P.b₀ j) : ℕ) : ℤ) ≤ ((2 ^ j * s₀ : ℕ) : ℤ) := by
    exact_mod_cast card_patternPositions_le s₀ P.b₀ j
  calc |listPole P s₀ j c x| ≤ ∑ p ∈ patternPositions s₀ P.b₀ j, |c p x| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ patternPositions s₀ P.b₀ j, (P.J₀ : ℤ) :=
        sum_le_sum fun p hp => (hc p hp).1.2.1 x
    _ = #(patternPositions s₀ P.b₀ j) * (P.J₀ : ℤ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ j * s₀ : ℕ) : ℤ) * (P.J₀ : ℤ) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((2 ^ j * s₀ * P.J₀ : ℕ) : ℤ) := by push_cast; ring

/-! ### The geometry of the patterns -/

/-- Along the first axis, a site of `U` is within `m + 1` of `start₁ + p` for some
`0 ≤ p ≤ b₀ (2 ⌈exp ((2^j s₀)^{0.9})⌉ - 1)`. -/
theorem exists_abs_sub_le_of_mem_patternSupport (hd : 0 < d) {P : ProtectSetup d}
    (he : P.e = Pi.single ⟨0, hd⟩ 1) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {j : ℕ} {start x : Site d}
    (hx : x ∈ patternSupport P s₀ j start) :
    ∃ p : ℤ, 0 ≤ p ∧ p ≤ (P.b₀ : ℤ) * (2 * patternGap (2 ^ j * s₀) - 1) ∧
      |x ⟨0, hd⟩ - (start ⟨0, hd⟩ + p)| ≤ (P.m : ℤ) + 1 := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
  have hpI := mem_Icc_of_mem_patternPositions hs₀ hp
  refine ⟨p, hpI.1, hpI.2.trans (patternSpan_le_gap hs₀ j), ?_⟩
  have h := mem_siteCubeAt.1 hxp ⟨0, hd⟩
  rw [patternCentre_apply_zero hd he] at h
  push_cast at h
  exact h

/-- `U` lies in the cube of radius `R` around `start` when
`2 b₀ ⌈exp ((2^j s₀)^{0.9})⌉ + m + 1 ≤ R`. -/
theorem patternSupport_subset_latticeCube (hd : 0 < d) {P : ProtectSetup d}
    (he : P.e = Pi.single ⟨0, hd⟩ 1) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (j : ℕ) (start : Site d) {R : ℕ}
    (hR : 2 * P.b₀ * patternGap (2 ^ j * s₀) + P.m + 1 ≤ R) {x : Site d}
    (hx : x ∈ patternSupport P s₀ j start) : x ∈ latticeCube start R := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
  have hpI := mem_Icc_of_mem_patternPositions hs₀ hp
  have hspan := patternSpan_le_gap (b₀ := P.b₀) hs₀ j
  have hR' : (2 * P.b₀ * patternGap (2 ^ j * s₀) + P.m + 1 : ℤ) ≤ R := by exact_mod_cast hR
  have hb : (0 : ℤ) ≤ P.b₀ := by positivity
  have hci : ∀ i, |patternCentre P start p i - start i| ≤ p := by
    intro i
    by_cases hi : (i : ℕ) = 0
    · have : i = ⟨0, hd⟩ := Fin.ext hi
      subst this
      rw [patternCentre_apply_zero hd he, add_sub_cancel_left, abs_of_nonneg hpI.1]
    · rw [patternCentre_apply_of_ne hd he _ _ hi, sub_self, abs_zero]
      exact hpI.1
  intro i
  have hxi := mem_siteCubeAt.1 hxp i
  have htri := abs_sub_le (x i) (patternCentre P start p i) (start i)
  have hc := hci i
  push_cast at hxi
  linarith [hpI.2]

/-- **Separation, right half.** If `R + m + 1 + 2 ⌈exp ((2^j s₀)^{0.9})⌉` is less than
`⌈exp ((2^{j+1} s₀)^{0.9})⌉`, the set `U` of the right half of the pattern of size `2^{j+1} s₀`
with left endpoint `0` avoids the cube of radius `R` around `0`. -/
theorem notMem_latticeCube_of_mem_patternSupport_right (hd : 0 < d) {P : ProtectSetup d}
    (he : P.e = Pi.single ⟨0, hd⟩ 1) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ P.b₀) (j : ℕ) {R : ℕ}
    (hR : R + P.m + 1 + 2 * patternGap (2 ^ j * s₀) < patternGap (2 ^ (j + 1) * s₀))
    {x : Site d} (hx : x ∈ patternSupport P s₀ j (patternShift s₀ P.b₀ j • P.e)) :
    x ∉ latticeCube 0 R := by
  obtain ⟨p, hp0, -, hxp⟩ := exists_abs_sub_le_of_mem_patternSupport hd he hs₀ hx
  intro h
  have h0 : |x ⟨0, hd⟩ - (0 : Site d) ⟨0, hd⟩| ≤ R := h ⟨0, hd⟩
  rw [Pi.zero_apply, sub_zero] at h0
  have hs : (patternShift s₀ P.b₀ j • P.e) ⟨0, hd⟩ = patternShift s₀ P.b₀ j := by simp [he]
  rw [hs] at hxp
  have hb : (1 : ℤ) ≤ P.b₀ := by exact_mod_cast hb₀
  have hsh : (patternGap (2 ^ (j + 1) * s₀) : ℤ) ≤ patternShift s₀ P.b₀ j :=
    le_mul_of_one_le_left (by positivity) hb
  have hR' : (R + P.m + 1 + 2 * patternGap (2 ^ j * s₀) : ℤ) <
      patternGap (2 ^ (j + 1) * s₀) := by exact_mod_cast hR
  have hg : (0 : ℤ) ≤ patternGap (2 ^ j * s₀) := by positivity
  rw [abs_le] at h0 hxp
  linarith [hxp.1, h0.2]

/-- **Separation, left half.** If `R + m + 1 + 2 ⌈exp ((2^j s₀)^{0.9})⌉` is less than
`⌈exp ((2^{j+1} s₀)^{0.9})⌉`, the set `U` of the left half of the pattern of size `2^{j+1} s₀`
with left endpoint `0` avoids the cube of radius `R` around the left endpoint
`patternShift s₀ b₀ j • e` of the right half. -/
theorem notMem_latticeCube_of_mem_patternSupport_left (hd : 0 < d) {P : ProtectSetup d}
    (he : P.e = Pi.single ⟨0, hd⟩ 1) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ P.b₀) (j : ℕ) {R : ℕ}
    (hR : R + P.m + 1 + 2 * patternGap (2 ^ j * s₀) < patternGap (2 ^ (j + 1) * s₀))
    {x : Site d} (hx : x ∈ patternSupport P s₀ j 0) :
    x ∉ latticeCube (patternShift s₀ P.b₀ j • P.e) R := by
  obtain ⟨p, -, hpu, hxp⟩ := exists_abs_sub_le_of_mem_patternSupport hd he hs₀ hx
  intro h
  have h0 : |x ⟨0, hd⟩ - (patternShift s₀ P.b₀ j • P.e) ⟨0, hd⟩| ≤ R := h ⟨0, hd⟩
  have hs : (patternShift s₀ P.b₀ j • P.e) ⟨0, hd⟩ = patternShift s₀ P.b₀ j := by simp [he]
  rw [hs] at h0
  rw [Pi.zero_apply, zero_add] at hxp
  have hb : (1 : ℤ) ≤ P.b₀ := by exact_mod_cast hb₀
  have hR' : (R + P.m + 1 + 2 * patternGap (2 ^ j * s₀) : ℤ) <
      patternGap (2 ^ (j + 1) * s₀) := by exact_mod_cast hR
  have hgap : (patternGap (2 ^ (j + 1) * s₀) - 2 * patternGap (2 ^ j * s₀) + 1 : ℤ) ≤
      P.b₀ * (patternGap (2 ^ (j + 1) * s₀) - 2 * patternGap (2 ^ j * s₀) + 1) :=
    le_mul_of_one_le_left (by linarith) hb
  unfold patternShift at h0
  rw [abs_le] at h0 hxp
  linarith [hxp.2, h0.1]

end SandpileBall
