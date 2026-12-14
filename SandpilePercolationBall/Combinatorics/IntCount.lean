import SandpilePercolationBall.Lattice.Animals

/-!
# Integer vectors of small `ℓ¹` norm

The number of vectors `v ∈ ℤ^n` with `∑ i, |v i| ≤ b` is at most `2^b * binom(n + b, b)`. The
point of this form, compared with the bound `2^n * binom(n + b, n)` of
`SandpileBall.card_filter_sum_natAbs_le`, is that the exponential factor involves the norm `b`
and not the dimension `n`: it is used when `b` is much smaller than `n`.

The vector `v` is encoded by its absolute values `a i = |v i|`, counted by stars and bars, and by
the set of signs. Order the coordinates and give the coordinate `i` the position
`π i = ∑_{j < i} a j`. Distinct coordinates with `a i ≠ 0` have distinct positions, all smaller
than `b`, so the set of positions of the negative coordinates is a subset of `{0, …, b - 1}`, and
together with `a` it determines `v`.

## Main statements

* `SandpileBall.card_filter_sum_natAbs_le_two_pow`: the bound for vectors indexed by a finite
  type.
* `SandpileBall.card_int_vectors_l1_le`: the bound for vectors of `ℤ^n`.
-/

namespace SandpileBall

open Finset

section IntCount

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The position `∑_{j < i} a j` of the coordinate `i`. -/
private def prefixSum (a : ι → ℕ) (i : ι) : ℕ := ∑ j ∈ univ.filter (· < i), a j

private theorem prefixSum_add_le_prefixSum {a : ι → ℕ} {i j : ι} (hji : j < i) :
    prefixSum a j + a j ≤ prefixSum a i := by
  unfold prefixSum
  rw [add_comm, ← sum_insert (s := univ.filter (· < j)) (by simp)]
  refine sum_le_sum_of_subset fun k hk => ?_
  rw [mem_insert, mem_filter] at hk
  rw [mem_filter]
  rcases hk with rfl | hk
  · exact ⟨mem_univ _, hji⟩
  · exact ⟨mem_univ _, hk.2.trans hji⟩

private theorem prefixSum_add_le_sum (a : ι → ℕ) (i : ι) : prefixSum a i + a i ≤ ∑ j, a j := by
  unfold prefixSum
  rw [add_comm, ← sum_insert (s := univ.filter (· < i)) (by simp)]
  exact sum_le_sum_of_subset (subset_univ _)

private theorem prefixSum_injOn {a : ι → ℕ} {i j : ι} (hi : a i ≠ 0) (hj : a j ≠ 0)
    (h : prefixSum a i = prefixSum a j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := prefixSum_add_le_prefixSum (a := a) hij
    omega
  · have := prefixSum_add_le_prefixSum (a := a) hji
    omega

/-- If two integer vectors have the same absolute values and the same set of positions of
negative coordinates, a coordinate negative in the first one is negative in the second one. -/
private theorem neg_of_encode_eq {f g : ι → ℤ} (habs : ∀ i, (f i).natAbs = (g i).natAbs)
    (himg : (univ.filter fun i => f i < 0).image (prefixSum fun i => (f i).natAbs) =
      (univ.filter fun i => g i < 0).image (prefixSum fun i => (g i).natAbs))
    {i : ι} (hi : f i < 0) : g i < 0 := by
  have hfg : (fun i => (f i).natAbs) = fun i => (g i).natAbs := funext habs
  have hmem : prefixSum (fun i => (f i).natAbs) i ∈
      (univ.filter fun i => g i < 0).image (prefixSum fun i => (g i).natAbs) := by
    rw [← himg]
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hi⟩)
  obtain ⟨j, hj, hji⟩ := mem_image.1 hmem
  rw [mem_filter] at hj
  rw [hfg] at hji
  have hgi : (g i).natAbs ≠ 0 := by rw [← habs i]; omega
  have hgj : (g j).natAbs ≠ 0 := by omega
  rw [← prefixSum_injOn (a := fun i => (g i).natAbs) hgj hgi hji]
  exact hj.2

/-- **Integer vectors of small `ℓ¹` norm**, for a linearly ordered index type. -/
private theorem card_filter_sum_natAbs_le_two_pow_of_linearOrder [DecidableEq ι] (L : ℕ) :
    #((Fintype.piFinset fun _ : ι => Icc (-(L : ℤ)) L).filter fun f => ∑ i, (f i).natAbs ≤ L) ≤
      2 ^ L * (Fintype.card ι + L).choose L := by
  set T := (Fintype.piFinset fun _ : ι => range (L + 1)).filter fun a => ∑ i, a i ≤ L
  let enc : (ι → ℤ) → Finset ℕ × (ι → ℕ) := fun f =>
    ((univ.filter fun i => f i < 0).image (prefixSum fun i => (f i).natAbs),
      fun i => (f i).natAbs)
  calc _ ≤ #((range L).powerset ×ˢ T) := by
        refine card_le_card_of_injOn enc (fun f hf => ?_) fun f _ g _ hfg => ?_
        · rw [mem_coe, mem_filter] at hf
          rw [mem_coe, mem_product, mem_powerset, mem_filter, Fintype.mem_piFinset]
          refine ⟨fun k hk => ?_, fun i => mem_range.2 ?_, hf.2⟩
          · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
            rw [mem_filter] at hi
            have h₁ := prefixSum_add_le_sum (fun i => (f i).natAbs) i
            have h₂ : (f i).natAbs ≠ 0 := by omega
            exact mem_range.2 (by simp only at h₁; omega)
          · change (f i).natAbs < L + 1
            have := single_le_sum (f := fun i => (f i).natAbs) (fun _ _ => Nat.zero_le _)
              (mem_univ i)
            omega
        · simp only [enc, Prod.mk.injEq] at hfg
          have habs : ∀ i, (f i).natAbs = (g i).natAbs := fun i => congrFun hfg.2 i
          funext i
          rcases Int.natAbs_eq_natAbs_iff.1 (habs i) with h | h
          · exact h
          · rcases lt_trichotomy (f i) 0 with hf | hf | hf
            · have := neg_of_encode_eq habs hfg.1 hf
              omega
            · omega
            · have := neg_of_encode_eq (fun i => (habs i).symm) hfg.1.symm (i := i) (by omega)
              omega
    _ = 2 ^ L * #T := by rw [card_product, card_powerset, card_range]
    _ ≤ 2 ^ L * (L + Fintype.card ι).choose (Fintype.card ι) :=
        Nat.mul_le_mul_left _ (card_filter_sum_le_choose ι L)
    _ = 2 ^ L * (Fintype.card ι + L).choose L := by
        rw [add_comm L, Nat.choose_symm_add]

end IntCount

/-- **Integer vectors of small `ℓ¹` norm.** The number of maps `f : ι → ℤ` with
`∑ i, |f i| ≤ L` is at most `2 ^ L * binom(#ι + L, L)`. -/
theorem card_filter_sum_natAbs_le_two_pow (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) :
    #((Fintype.piFinset fun _ : ι => Icc (-(L : ℤ)) L).filter fun f => ∑ i, (f i).natAbs ≤ L) ≤
      2 ^ L * (Fintype.card ι + L).choose L := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  convert card_filter_sum_natAbs_le_two_pow_of_linearOrder (ι := ι) L

/-- **Integer vectors of small `ℓ¹` norm.** The number of vectors `v ∈ ℤ^n` with
`∑ i, |v i| ≤ b` is at most `2 ^ b * binom(n + b, b)`. -/
theorem card_int_vectors_l1_le (n b : ℕ) :
    #((Fintype.piFinset fun _ : Fin n => Icc (-(b : ℤ)) b).filter
      fun v => ∑ i, (v i).natAbs ≤ b) ≤ 2 ^ b * (n + b).choose b := by
  simpa using card_filter_sum_natAbs_le_two_pow (Fin n) b

end SandpileBall
