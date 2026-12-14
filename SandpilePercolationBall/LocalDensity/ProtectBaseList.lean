import SandpilePercolationBall.LocalDensity.ProtectBase
import SandpilePercolationBall.LocalDensity.RowRepInput

/-!
# The base case of (protect): the sums of the initial patterns

Fix the axis vector `e = e₁`, the first coordinate vector, and the spacing `b₀ = K m` with
`K ≥ 5`. The initial pattern with left endpoint `start` has the centres `start + p e` for the
positions `p = b₀ k`, `k < s₀`, and `U` is the union of the cubes `Q_{m+1}(z)` over its centres.

If `m ≥ 1`, the cubes of distinct centres are disjoint since `2 (m + 1) < b₀`; if `m = 0`, all
positions are `0`. In both cases the sum `f = ∑_p c p` of an admissible list agrees on the cube of
each centre with the choice at that centre. Hence `f` is a neutral integer charge vanishing off
`U` with entries at most `J₀` in absolute value: it lies in a finite family of at most
`(2 J₀ + 1)^{s₀ (2m + 3)^d}` charges which does not depend on the configuration.

Under the splitting property of Proposition `row`, if some choice is nonzero, then `f` is not
compactly representable: otherwise the splitting at the centres of the nonzero choices puts the
restriction of the choice at such a centre to `S_z = V ∩ Q_{m+1}(z)` in the local lattice of `z`.

## Main statements

* `SandpileBall.IsAdmissibleList.not_isCompactCharge_listPole`: **(P13)**, deterministic part at
  the initial size, for every `m`: an allowed nonempty sum is not compactly representable.
* `SandpileBall.IsAdmissibleList.listPole_mem_protectBaseCharges`: the sum of an admissible list
  lies in the finite family `protectBaseCharges`.
* `SandpileBall.card_protectBaseCharges_le`: the family has at most
  `(2 J₀ + 1)^{s₀ (2m + 3)^d}` members.
* `SandpileBall.protectBaseSupport_subset_latticeCube`: for `start = 0`, the set `U` lies in the
  cube `Q_{b₀ s₀ + m + 1}(0)`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {P : ProtectSetup d} {s₀ j : ℕ} {ω : Config d} {start : Site d}
  {c : ℤ → Site d → ℤ}

/-! ### Sums of admissible lists -/

/-- The sum of an admissible list vanishes off the union of the sets `S_z = V ∩ Q_{m+1}(z)` over
the centres of the nonzero choices. -/
theorem IsAdmissibleList.listPole_eq_zero_of_notMem (hc : IsAdmissibleList P s₀ ω j start c)
    {x : Site d} (hx : x ∉ nonzeroSupport P s₀ ω j start c) : listPole P s₀ j c x = 0 := by
  refine sum_eq_zero fun p hp => ?_
  by_cases hcp : c p = 0
  · rw [hcp, Pi.zero_apply]
  · refine eq_zero_of_notMem_cubeSites (hc p hp).1 (hc p hp).2 fun hxc => hx ?_
    exact mem_biUnion.2 ⟨_, mem_nonzeroCentres.2 ⟨p, hp, hcp, rfl⟩, hxc⟩

/-- **(P13), deterministic part, with the sum given on the cubes.** Let `e` be the first
coordinate vector and `b₀ = K m`, and assume the splitting property of Proposition `row` for `ω`.
If the sum of an admissible list agrees on the cube `Q_{m+1}(z)` of every centre `z` with the
choice at `z`, and some choice is nonzero, then the sum restricted to the union `T` of the sets
`S_z = V ∩ Q_{m+1}(z)` over the centres of the nonzero choices is not compactly representable. -/
theorem IsAdmissibleList.notMem_compactLattice_of_eq (hd : 0 < d) {K : ℕ}
    (he : P.e = Pi.single ⟨0, hd⟩ 1) (hb₀ : P.b₀ = K * P.m) (hs₀ : 1 ≤ s₀)
    (hc : IsAdmissibleList P s₀ ω j start c)
    (hlist : ∀ p₀ ∈ patternPositions s₀ P.b₀ j,
      ∀ x ∈ siteCubeAt (patternCentre P start p₀) (P.m + 1), listPole P s₀ j c x = c p₀ x)
    (hsplit : ∀ Z : Finset (Site d), IsRow Z (K * P.m) → (∀ z ∈ Z, shiftConfig z ω ∈ P.E) →
      ∀ f : Z.biUnion (fun z => cubeSites ω z (P.m + 1)) → ℤ,
        f ∈ compactLattice ω (Z.biUnion fun z => cubeSites ω z (P.m + 1)) →
        ∀ z (hz : z ∈ Z), (fun x : cubeSites ω z (P.m + 1) =>
          f ⟨x, Finset.mem_biUnion.2 ⟨z, hz, x.2⟩⟩) ∈ localLattice ω z P.m P.A)
    (hne : ∃ p ∈ patternPositions s₀ P.b₀ j, c p ≠ 0) :
    (fun x : nonzeroSupport P s₀ ω j start c => listPole P s₀ j c x) ∉
      compactLattice ω (nonzeroSupport P s₀ ω j start c) := by
  intro hmem
  obtain ⟨p₀, hp₀, hne₀⟩ := hne
  have hz₀ : patternCentre P start p₀ ∈ nonzeroCentres P s₀ j start c :=
    mem_nonzeroCentres.2 ⟨p₀, hp₀, hne₀, rfl⟩
  have hrow : IsRow (nonzeroCentres P s₀ j start c) (K * P.m) :=
    hb₀ ▸ isRow_nonzeroCentres hd he hs₀ j start c
  have hE : ∀ z ∈ nonzeroCentres P s₀ j start c, shiftConfig z ω ∈ P.E := by
    intro z hz
    obtain ⟨p, hp, hcp, rfl⟩ := mem_nonzeroCentres.1 hz
    exact ((hc p hp).2 hcp).2.1
  have hloc := hsplit _ hrow hE _ hmem _ hz₀
  refine ((hc p₀ hp₀).2 hne₀).2.2 ?_
  have heq : (fun x : cubeSites ω (patternCentre P start p₀) (P.m + 1) => c p₀ x) =
      fun x : cubeSites ω (patternCentre P start p₀) (P.m + 1) => listPole P s₀ j c x := by
    funext x
    exact (hlist p₀ hp₀ x (mem_siteCubeAt_iff_mem_latticeCube.2 (mem_cubeSites.1 x.2).1)).symm
  rw [heq]
  exact hloc

/-- With spacing `b₀ = 0`, every position of the initial pattern is `0`. -/
theorem eq_zero_of_mem_patternPositions_zero {p : ℤ} (hp : p ∈ patternPositions s₀ 0 0) :
    p = 0 := by
  obtain ⟨k, -, rfl⟩ := mem_patternPositions.1 hp
  simp [patternPos]

/-- **The sum on the cubes, at the initial size.** Let `e` be the first coordinate vector and
`b₀ = K m` with `K ≥ 5`. On the cube `Q_{m+1}(z)` of the centre `z` of the position `p₀`, the sum
of an admissible list for the initial pattern is the choice `c p₀`: for `m ≥ 1` the cubes of
distinct centres are disjoint, and for `m = 0` all positions are `0`. -/
theorem IsAdmissibleList.listPole_zero_eq (hd : 0 < d) (he : P.e = Pi.single ⟨0, hd⟩ 1) {K : ℕ}
    (hK : 5 ≤ K) (hb₀ : P.b₀ = K * P.m) (hs₀ : 1 ≤ s₀) (hc : IsAdmissibleList P s₀ ω 0 start c)
    {p₀ : ℤ} (hp₀ : p₀ ∈ patternPositions s₀ P.b₀ 0) {x : Site d}
    (hx : x ∈ siteCubeAt (patternCentre P start p₀) (P.m + 1)) :
    listPole P s₀ 0 c x = c p₀ x := by
  rcases Nat.eq_zero_or_pos P.m with hm | hm
  · have hb : P.b₀ = 0 := by rw [hb₀, hm, mul_zero]
    rw [hb] at hp₀
    refine sum_eq_single p₀ (fun q hq hqp => ?_) fun h => absurd (hb ▸ hp₀) h
    rw [hb] at hq
    exact absurd ((eq_zero_of_mem_patternPositions_zero hq).trans
      (eq_zero_of_mem_patternPositions_zero hp₀).symm) hqp
  · refine hc.listPole_eq hd he ?_ hs₀ hp₀ hx
    rw [hb₀]
    calc 2 * (P.m + 1) < 5 * P.m := by omega
      _ ≤ K * P.m := Nat.mul_le_mul_right _ hK

/-- **(P13), deterministic part, at the initial size.** Let `e` be the first coordinate vector
and `b₀ = K m` with `K ≥ 5`, and assume the splitting property of Proposition `row` for `ω`. Then
the sum of an admissible list for the initial pattern with a nonzero choice is not compactly
representable. -/
theorem IsAdmissibleList.not_isCompactCharge_listPole (hd : 0 < d) {K : ℕ} (hK : 5 ≤ K)
    (he : P.e = Pi.single ⟨0, hd⟩ 1) (hb₀ : P.b₀ = K * P.m) (hs₀ : 1 ≤ s₀)
    (hc : IsAdmissibleList P s₀ ω 0 start c)
    (hsplit : ∀ Z : Finset (Site d), IsRow Z (K * P.m) → (∀ z ∈ Z, shiftConfig z ω ∈ P.E) →
      ∀ f : Z.biUnion (fun z => cubeSites ω z (P.m + 1)) → ℤ,
        f ∈ compactLattice ω (Z.biUnion fun z => cubeSites ω z (P.m + 1)) →
        ∀ z (hz : z ∈ Z), (fun x : cubeSites ω z (P.m + 1) =>
          f ⟨x, Finset.mem_biUnion.2 ⟨z, hz, x.2⟩⟩) ∈ localLattice ω z P.m P.A)
    (hne : ∃ p ∈ patternPositions s₀ P.b₀ 0, c p ≠ 0) :
    ¬ IsCompactCharge ω (listPole P s₀ 0 c) := by
  rw [isCompactCharge_iff_mem_compactLattice fun x hx => hc.listPole_eq_zero_of_notMem hx]
  exact hc.notMem_compactLattice_of_eq hd he hb₀ hs₀
    (fun p₀ hp₀ x hx => hc.listPole_zero_eq hd he hK hb₀ hs₀ hp₀ hx) hsplit hne

/-! ### The finite family of sums -/

variable (P) in
/-- The union `U` of the cubes `Q_{m+1}(z)` over the centres `z` of the initial pattern with left
endpoint `start`. -/
noncomputable def protectBaseSupport (s₀ : ℕ) (start : Site d) : Finset (Site d) :=
  (patternPositions s₀ P.b₀ 0).biUnion fun p => siteCubeAt (patternCentre P start p) (P.m + 1)

/-- `U` has at most `s₀ (2m + 3)^d` sites. -/
theorem card_protectBaseSupport_le : #(protectBaseSupport P s₀ start) ≤ s₀ * (2 * P.m + 3) ^ d := by
  refine card_biUnion_le.trans ?_
  have hcard : ∀ p ∈ patternPositions s₀ P.b₀ 0,
      #(siteCubeAt (patternCentre P start p) (P.m + 1)) = (2 * P.m + 3) ^ d := by
    intro p _
    rw [card_siteCubeAt]
    ring
  rw [sum_const_nat hcard]
  refine Nat.mul_le_mul_right _ (card_image_le.trans ?_)
  simp

/-- For `start = 0`, the set `U` lies in the cube `Q_{b₀ s₀ + m + 1}(0)`. -/
theorem protectBaseSupport_subset_latticeCube (hd : 0 < d) (he : P.e = Pi.single ⟨0, hd⟩ 1)
    {x : Site d} (hx : x ∈ protectBaseSupport P s₀ 0) :
    x ∈ latticeCube 0 (P.b₀ * s₀ + P.m + 1) := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
  obtain ⟨k, hk, rfl⟩ := mem_patternPositions.1 hp
  have hk' : k < s₀ := by simpa using hk
  have hpos : 0 ≤ patternPos s₀ P.b₀ 0 k ∧ patternPos s₀ P.b₀ 0 k ≤ P.b₀ * s₀ := by
    simp only [patternPos]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast hk'.le) (by positivity)⟩
  intro i
  have hxi := mem_siteCubeAt.1 hxp i
  have hci : |patternCentre P 0 (patternPos s₀ P.b₀ 0 k) i| ≤ P.b₀ * s₀ := by
    by_cases hi : (i : ℕ) = 0
    · have : i = ⟨0, hd⟩ := Fin.ext hi
      subst this
      rw [patternCentre_apply_zero hd he, Pi.zero_apply, zero_add, abs_of_nonneg hpos.1]
      exact_mod_cast hpos.2
    · rw [patternCentre_apply_of_ne hd he _ _ hi, Pi.zero_apply, abs_zero]
      positivity
  have htri := abs_sub_abs_le_abs_sub (x i) (patternCentre P 0 (patternPos s₀ P.b₀ 0 k) i)
  rw [Pi.zero_apply, sub_zero]
  push_cast at hxi ⊢
  linarith

open Classical in
variable (P) in
/-- The neutral integer charges vanishing off `U` with entries at most `J₀` in absolute value. -/
noncomputable def protectBaseCharges (s₀ : ℕ) (start : Site d) : Finset (Site d → ℤ) :=
  ((Fintype.piFinset fun _ : protectBaseSupport P s₀ start => Icc (-(P.J₀ : ℤ)) P.J₀).image
    (extendByZero (protectBaseSupport P s₀ start))).filter
    fun f => ∑ x ∈ protectBaseSupport P s₀ start, f x = 0

/-- The members of `protectBaseCharges` are the integer charges vanishing off `U`, with entries at
most `J₀` in absolute value and with sum zero. -/
theorem mem_protectBaseCharges {f : Site d → ℤ} :
    f ∈ protectBaseCharges P s₀ start ↔
      (∀ x, x ∉ protectBaseSupport P s₀ start → f x = 0) ∧ (∀ x, |f x| ≤ P.J₀) ∧
        ∑ x ∈ protectBaseSupport P s₀ start, f x = 0 := by
  classical
  set U := protectBaseSupport P s₀ start
  simp only [protectBaseCharges, mem_filter, mem_image, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hsum⟩
    refine ⟨fun x hx => extendByZero_of_notMem g hx, fun x => ?_, hsum⟩
    by_cases hx : x ∈ U
    · rw [extendByZero_of_mem g hx]
      exact abs_le.2 (hg _)
    · rw [extendByZero_of_notMem g hx, abs_zero]
      positivity
  · rintro ⟨hvan, hle, hsum⟩
    refine ⟨⟨fun x => f x, fun x => abs_le.1 (hle x), funext fun x => ?_⟩, hsum⟩
    by_cases hx : x ∈ U
    · rw [extendByZero_of_mem _ hx]
    · rw [extendByZero_of_notMem _ hx, hvan x hx]

/-- The family `protectBaseCharges` has at most `(2 J₀ + 1)^{s₀ (2m + 3)^d}` members. -/
theorem card_protectBaseCharges_le :
    #(protectBaseCharges P s₀ start) ≤ (2 * P.J₀ + 1) ^ (s₀ * (2 * P.m + 3) ^ d) := by
  classical
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, Int.card_Icc]
  have h : ((P.J₀ : ℤ) + 1 - -(P.J₀ : ℤ)).toNat = 2 * P.J₀ + 1 := by omega
  rw [h]
  exact Nat.pow_le_pow_right (by omega) card_protectBaseSupport_le

/-- The sum of an admissible list for the initial pattern lies in `protectBaseCharges`, when
`e` is the first coordinate vector and `b₀ = K m` with `K ≥ 5`. -/
theorem IsAdmissibleList.listPole_mem_protectBaseCharges (hd : 0 < d)
    (he : P.e = Pi.single ⟨0, hd⟩ 1) {K : ℕ} (hK : 5 ≤ K) (hb₀ : P.b₀ = K * P.m) (hs₀ : 1 ≤ s₀)
    (hc : IsAdmissibleList P s₀ ω 0 start c) :
    listPole P s₀ 0 c ∈ protectBaseCharges P s₀ start := by
  have hvan : ∀ x, x ∉ protectBaseSupport P s₀ start → listPole P s₀ 0 c x = 0 := by
    intro x hx
    refine sum_eq_zero fun p hp => (hc p hp).1.1 x fun hxp => hx ?_
    exact mem_biUnion.2 ⟨p, hp, hxp⟩
  refine mem_protectBaseCharges.2 ⟨hvan, fun x => ?_, hc.isNeutralPoleOn.sum_eq_zero hvan⟩
  by_cases hx : x ∈ protectBaseSupport P s₀ start
  · obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
    rw [hc.listPole_zero_eq hd he hK hb₀ hs₀ hp hxp]
    exact (hc p hp).1.2.1 x
  · rw [hvan x hx, abs_zero]
    positivity

end SandpileBall
