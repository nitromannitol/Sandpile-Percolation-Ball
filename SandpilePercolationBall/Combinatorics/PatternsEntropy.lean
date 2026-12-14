import SandpilePercolationBall.Lattice.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Counting labelled lists

A list has `N` positions `pos 0 ≤ pos 1 ≤ ⋯` along an axis. A labelled list is a translation
`o ∈ T`, a set `S` of selected indices, and integer slope labels `k i ∈ [-M, M]^d` on the
selected indices (zero elsewhere) satisfying the increment bound
`|k i l - k j l| ≤ Λ (|pos i - pos j| + u) / u` between selected indices.

Order the selected indices increasingly. A labelling is determined by its first label and the
increments between consecutive selected indices; the increment between selected `b < a` lies in
`[-W, W]^d` with `W = ⌊Λ (pos a - pos b + u) / u⌋`, and
`2 W + 1 ≤ (2Λ + 1) (1 + (pos a - pos b) / u)`. The products of the factors
`1 + (pos a - pos b) / u` over consecutive selected indices are bounded by the product
`gapProd pos u N` of the factors `1 + (pos (t+1) - pos t) / u` over all consecutive indices,
since `1 + (x + y) ≤ (1 + x) (1 + y)` for `x, y ≥ 0`.

The encoding is injective at every step: removing the largest selected index `a`, the map
`k ↦ (k with k a := 0, k a - k b)`, `b` the previous selected index, is injective into the
product of the labellings of the smaller set and the box `[-W, W]^d`.

## Main statements

* `SandpileBall.card_slopeLabels_le`: for a set `S` of selected indices,
  `#labellings ≤ (2M+1)^d ((2Λ+1)^{#S} gapProd pos u N)^d`.
* `SandpileBall.card_labelledLists_le`: the number of labelled lists is at most
  `#T 2^N (2M+1)^d ((2Λ+1)^N gapProd pos u N)^d`.
-/

namespace SandpileBall

open Finset

variable {d N M : ℕ} {pos : ℕ → ℤ} {Λ u : ℝ}

/-! ### Products of gap factors -/

/-- The gap factor `1 + (pos (t+1) - pos t) / u` of the consecutive positions `t, t + 1`. -/
noncomputable def gapFactor (pos : ℕ → ℤ) (u : ℝ) (t : ℕ) : ℝ :=
  1 + ((pos (t + 1) - pos t : ℤ) : ℝ) / u

/-- The product `∏_{t < n} (1 + (pos (t+1) - pos t) / u)` of the gap factors of the first `n`
consecutive pairs of positions. -/
noncomputable def gapProd (pos : ℕ → ℤ) (u : ℝ) (n : ℕ) : ℝ :=
  ∏ t ∈ range n, gapFactor pos u t

theorem gapProd_succ (pos : ℕ → ℤ) (u : ℝ) (n : ℕ) :
    gapProd pos u (n + 1) = gapProd pos u n * (1 + ((pos (n + 1) - pos n : ℤ) : ℝ) / u) :=
  prod_range_succ _ _

theorem gap_div_nonneg (hpos : Monotone pos) (hu : 0 < u) {b a : ℕ} (h : b ≤ a) :
    0 ≤ ((pos a - pos b : ℤ) : ℝ) / u := by
  have : (0 : ℤ) ≤ pos a - pos b := sub_nonneg.2 (hpos h)
  exact div_nonneg (by exact_mod_cast this) hu.le

theorem one_le_gapProd (hpos : Monotone pos) (hu : 0 < u) (n : ℕ) : 1 ≤ gapProd pos u n :=
  one_le_prod₀ fun t _ => by
    simp only [gapFactor]; linarith [gap_div_nonneg hpos hu (Nat.le_succ t)]

theorem gapProd_mono (hpos : Monotone pos) (hu : 0 < u) : Monotone (gapProd pos u) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [gapProd_succ]
  have h0 : 0 ≤ gapProd pos u n := (zero_le_one.trans (one_le_gapProd hpos hu n))
  exact le_mul_of_one_le_right h0 (by linarith [gap_div_nonneg hpos hu (Nat.le_succ n)])

/-- `gapProd pos u b · (1 + (pos a - pos b) / u) ≤ gapProd pos u a` for `b ≤ a`. -/
theorem gapProd_mul_le (hpos : Monotone pos) (hu : 0 < u) {b a : ℕ} (hba : b ≤ a) :
    gapProd pos u b * (1 + ((pos a - pos b : ℤ) : ℝ) / u) ≤ gapProd pos u a := by
  induction a, hba using Nat.le_induction with
  | base => simp
  | succ a hba ih =>
    set δ := ((pos a - pos b : ℤ) : ℝ) / u
    set γ := ((pos (a + 1) - pos a : ℤ) : ℝ) / u
    have hδ : 0 ≤ δ := gap_div_nonneg hpos hu hba
    have hγ : 0 ≤ γ := gap_div_nonneg hpos hu (Nat.le_succ a)
    have hsplit : ((pos (a + 1) - pos b : ℤ) : ℝ) / u = δ + γ := by
      simp only [δ, γ]; push_cast; ring
    have hG : 0 ≤ gapProd pos u b := zero_le_one.trans (one_le_gapProd hpos hu b)
    have hexp : (1 + δ) * (1 + γ) = 1 + (δ + γ) + δ * γ := by ring
    have hδγ := mul_nonneg hδ hγ
    rw [hsplit, gapProd_succ]
    calc gapProd pos u b * (1 + (δ + γ)) ≤ gapProd pos u b * ((1 + δ) * (1 + γ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hG
      _ = gapProd pos u b * (1 + δ) * (1 + γ) := by ring
      _ ≤ gapProd pos u a * (1 + γ) := mul_le_mul_of_nonneg_right ih (by linarith)

/-! ### Boxes of integer vectors -/

/-- The box `[-W, W]^d` of integer vectors. -/
def labelBox (d W : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Icc (-(W : ℤ)) W

theorem card_labelBox (d W : ℕ) : #(labelBox d W) = (2 * W + 1) ^ d := by
  rw [labelBox, Fintype.card_piFinset, Int.card_Icc]
  simp only [prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

theorem mem_labelBox {W : ℕ} {v : Fin d → ℤ} : v ∈ labelBox d W ↔ ∀ l, |v l| ≤ W := by
  simp only [labelBox, Fintype.mem_piFinset, mem_Icc, abs_le]

/-- An integer whose absolute value is at most a real number `X` is at most `⌊X⌋` in absolute
value. -/
theorem abs_le_floor_of_abs_le {v : ℤ} {X : ℝ} (h : |(v : ℝ)| ≤ X) : |v| ≤ (⌊X⌋₊ : ℤ) := by
  have h1 : ((v.natAbs : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h
  have h2 : v.natAbs ≤ ⌊X⌋₊ := Nat.le_floor h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

/-! ### Labellings of a set of selected indices -/

/-- The slope labels on a set `S` of selected indices among `N`: integer vectors
`k i ∈ [-M, M]^d`, zero off `S`, with `|k i l - k j l| ≤ Λ (|pos i - pos j| + u) / u` for all
selected `i, j` and all coordinates `l`. -/
noncomputable def slopeLabels (d N M : ℕ) (pos : ℕ → ℤ) (Λ u : ℝ) (S : Finset (Fin N)) :
    Finset (Fin N → Fin d → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin N => labelBox d M).filter fun k =>
    (∀ i, i ∉ S → k i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ l,
      |((k i l - k j l : ℤ) : ℝ)| ≤ Λ * (|((pos i - pos j : ℤ) : ℝ)| + u) / u

theorem mem_slopeLabels {S : Finset (Fin N)} {k : Fin N → Fin d → ℤ} :
    k ∈ slopeLabels d N M pos Λ u S ↔ (∀ i, k i ∈ labelBox d M) ∧ (∀ i, i ∉ S → k i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ l,
        |((k i l - k j l : ℤ) : ℝ)| ≤ Λ * (|((pos i - pos j : ℤ) : ℝ)| + u) / u := by
  classical
  simp only [slopeLabels, mem_filter, Fintype.mem_piFinset]

theorem zero_mem_labelBox (d M : ℕ) : (0 : Fin d → ℤ) ∈ labelBox d M :=
  mem_labelBox.2 fun _ => by simp

/-- The bound `2 W + 1 ≤ (2Λ + 1) (1 + g / u)` for `W = ⌊Λ (g + u) / u⌋` and `g ≥ 0`. -/
theorem two_mul_floor_add_one_le (hu : 0 < u) (hΛ : 0 ≤ Λ) {g : ℝ} (hg : 0 ≤ g) :
    (2 * ⌊Λ * (g + u) / u⌋₊ + 1 : ℝ) ≤ (2 * Λ + 1) * (1 + g / u) := by
  have h1 : (⌊Λ * (g + u) / u⌋₊ : ℝ) ≤ Λ * (g + u) / u := Nat.floor_le (by positivity)
  have h2 : Λ * (g + u) / u = Λ * (g / u) + Λ := by field_simp
  have h3 : 0 ≤ g / u := div_nonneg hg hu.le
  have h4 : (2 * Λ + 1) * (1 + g / u) = 2 * Λ * (g / u) + 2 * Λ + 1 + g / u := by ring
  have h5 : 2 * (Λ * (g / u)) = 2 * Λ * (g / u) := by ring
  linarith

/-- **Counting labellings.** For selected indices `S` all at most `a`,
`#labellings ≤ (2M+1)^d ((2Λ+1)^{#S} gapProd pos u a)^d`. -/
theorem card_slopeLabels_le_aux (hpos : Monotone pos) (hu : 0 < u) (hΛ : 0 ≤ Λ)
    (S : Finset (Fin N)) : ∀ a : ℕ, (∀ x ∈ S, (x : ℕ) ≤ a) →
      (#(slopeLabels d N M pos Λ u S) : ℝ) ≤
        (2 * M + 1) ^ d * ((2 * Λ + 1) ^ #S * gapProd pos u a) ^ d := by
  have hΛ1 : (1 : ℝ) ≤ 2 * Λ + 1 := by linarith
  have hM1 : (1 : ℝ) ≤ (2 * M + 1) ^ d :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  induction S using Finset.induction_on_max with
  | empty =>
    intro a _
    have h1 : #(slopeLabels d N M pos Λ u ∅) ≤ 1 := by
      refine card_le_one.2 fun k hk k' hk' => ?_
      have hk0 := (mem_slopeLabels.1 hk).2.1
      have hk0' := (mem_slopeLabels.1 hk').2.1
      funext i
      rw [hk0 i (notMem_empty i), hk0' i (notMem_empty i)]
    have h2 : (1 : ℝ) ≤ ((2 * Λ + 1) ^ #(∅ : Finset (Fin N)) * gapProd pos u a) ^ d := by
      rw [card_empty, pow_zero, one_mul]
      exact one_le_pow₀ (one_le_gapProd hpos hu a)
    calc (#(slopeLabels d N M pos Λ u ∅) : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := one_le_mul_of_one_le_of_one_le hM1 h2
  | insert c s hcs ih =>
    intro a ha
    have hcmem : c ∉ s := fun h => lt_irrefl _ (hcs c h)
    have hca : (c : ℕ) ≤ a := ha c (mem_insert_self c s)
    have hcard : #(insert c s) = #s + 1 := card_insert_of_notMem hcmem
    have hG1 := one_le_gapProd hpos hu a
    rcases s.eq_empty_or_nonempty with rfl | hs
    · -- a single selected index: the label at `c` determines the labelling
      have h1 : #(slopeLabels d N M pos Λ u (insert c ∅)) ≤ #(labelBox d M) := by
        refine card_le_card_of_injOn (fun k => k c) (fun k hk => ?_) fun k hk k' hk' hkk => ?_
        · exact (mem_slopeLabels.1 hk).1 c
        · have h0 := (mem_slopeLabels.1 hk).2.1
          have h0' := (mem_slopeLabels.1 hk').2.1
          funext i
          by_cases hi : i = c
          · subst hi; exact hkk
          · have hi' : i ∉ insert c (∅ : Finset (Fin N)) := by simpa using hi
            rw [h0 i hi', h0' i hi']
      have h2 : (1 : ℝ) ≤ ((2 * Λ + 1) ^ #(insert c (∅ : Finset (Fin N))) * gapProd pos u a) ^ d :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ1) hG1)
      rw [card_labelBox] at h1
      calc (#(slopeLabels d N M pos Λ u (insert c ∅)) : ℝ) ≤ (2 * M + 1) ^ d := by
            exact_mod_cast h1
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
    · -- the previous selected index `b`
      set b := s.max' hs
      have hb : b ∈ s := max'_mem s hs
      have hbc : b < c := hcs b hb
      have hbc' : (b : ℕ) ≤ c := hbc.le
      have hbc_ne : b ≠ c := hbc.ne
      set g : ℝ := ((pos c - pos b : ℤ) : ℝ)
      have hg : 0 ≤ g := Int.cast_nonneg (sub_nonneg.2 (hpos hbc'))
      set W := ⌊Λ * (g + u) / u⌋₊
      have hinj : #(slopeLabels d N M pos Λ u (insert c s)) ≤
          #(slopeLabels d N M pos Λ u s ×ˢ labelBox d W) := by
        refine card_le_card_of_injOn (fun k => (Function.update k c 0, k c - k b))
          (fun k hk => ?_) fun k hk k' hk' hkk => ?_
        · obtain ⟨hbox, h0, hlip⟩ := mem_slopeLabels.1 hk
          simp only [coe_product, Set.mem_prod, mem_coe]
          refine ⟨mem_slopeLabels.2 ⟨fun i => ?_, fun i hi => ?_, fun i hi j hj l => ?_⟩, ?_⟩
          · by_cases hic : i = c
            · subst hic; rw [Function.update_self]; exact zero_mem_labelBox d M
            · rw [Function.update_of_ne hic]; exact hbox i
          · by_cases hic : i = c
            · subst hic; rw [Function.update_self]
            · rw [Function.update_of_ne hic]
              exact h0 i (by simp [hic, hi])
          · have hic : i ≠ c := fun h => hcmem (h ▸ hi)
            have hjc : j ≠ c := fun h => hcmem (h ▸ hj)
            rw [Function.update_of_ne hic, Function.update_of_ne hjc]
            exact hlip i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) l
          · refine mem_labelBox.2 fun l => abs_le_floor_of_abs_le ?_
            have := hlip c (mem_insert_self c s) b (mem_insert_of_mem hb) l
            have habs : |((pos c - pos b : ℤ) : ℝ)| = g := abs_of_nonneg hg
            rw [habs] at this
            simpa using this
        · simp only [Prod.mk.injEq] at hkk
          obtain ⟨hupd, hdiff⟩ := hkk
          have hne : ∀ i, i ≠ c → k i = k' i := fun i hi => by
            have := congrFun hupd i
            rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
          funext i
          by_cases hic : i = c
          · subst hic
            have := hne b hbc_ne
            rw [this] at hdiff
            exact sub_left_injective hdiff
          · exact hne i hic
      rw [card_product, card_labelBox] at hinj
      have hsb : ∀ x ∈ s, (x : ℕ) ≤ b := fun x hx => le_max' s x hx
      have ih' := ih b hsb
      have hW : (2 * W + 1 : ℝ) ≤ (2 * Λ + 1) * (1 + g / u) := two_mul_floor_add_one_le hu hΛ hg
      have hGb := gapProd_mul_le hpos hu hbc'
      have hGa := gapProd_mono hpos hu hca
      have hGb0 : 0 ≤ gapProd pos u b := zero_le_one.trans (one_le_gapProd hpos hu b)
      have hgu : 0 ≤ g / u := div_nonneg hg hu.le
      have hfin : (2 * Λ + 1) ^ #s * gapProd pos u b * ((2 * Λ + 1) * (1 + g / u)) ≤
          (2 * Λ + 1) ^ #(insert c s) * gapProd pos u a := by
        rw [hcard, pow_succ]
        calc (2 * Λ + 1) ^ #s * gapProd pos u b * ((2 * Λ + 1) * (1 + g / u))
            = (2 * Λ + 1) ^ #s * (2 * Λ + 1) * (gapProd pos u b * (1 + g / u)) := by ring
          _ ≤ (2 * Λ + 1) ^ #s * (2 * Λ + 1) * gapProd pos u a :=
            mul_le_mul_of_nonneg_left (hGb.trans hGa) (by positivity)
      calc (#(slopeLabels d N M pos Λ u (insert c s)) : ℝ)
          ≤ #(slopeLabels d N M pos Λ u s) * (2 * W + 1) ^ d := by exact_mod_cast hinj
        _ ≤ (2 * M + 1) ^ d * ((2 * Λ + 1) ^ #s * gapProd pos u b) ^ d *
              ((2 * Λ + 1) * (1 + g / u)) ^ d :=
            mul_le_mul ih' (pow_le_pow_left₀ (by positivity) hW d) (by positivity) (by positivity)
        _ = (2 * M + 1) ^ d *
              ((2 * Λ + 1) ^ #s * gapProd pos u b * ((2 * Λ + 1) * (1 + g / u))) ^ d := by
            rw [mul_assoc, ← mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfin d)
            (by positivity)

/-- **Counting labellings.** For a set `S` of selected indices among `N`,
`#labellings ≤ (2M+1)^d ((2Λ+1)^{#S} gapProd pos u N)^d`. -/
theorem card_slopeLabels_le (hpos : Monotone pos) (hu : 0 < u) (hΛ : 0 ≤ Λ)
    (S : Finset (Fin N)) :
    (#(slopeLabels d N M pos Λ u S) : ℝ) ≤
      (2 * M + 1) ^ d * ((2 * Λ + 1) ^ #S * gapProd pos u N) ^ d :=
  card_slopeLabels_le_aux hpos hu hΛ S N fun x _ => x.2.le

/-! ### Labelled lists -/

/-- The labelled lists: a translation `o ∈ T`, a set `S` of selected indices among the `N`
positions, and slope labels on `S` in `slopeLabels d N M pos Λ u S`. -/
noncomputable def labelledLists (d : ℕ) (T : Finset (Site d)) (N M : ℕ) (pos : ℕ → ℤ)
    (Λ u : ℝ) : Finset (Site d × Finset (Fin N) × (Fin N → Fin d → ℤ)) :=
  T ×ˢ (univ : Finset (Finset (Fin N))).biUnion fun S => {S} ×ˢ slopeLabels d N M pos Λ u S

theorem mem_labelledLists {T : Finset (Site d)} {o : Site d} {S : Finset (Fin N)}
    {k : Fin N → Fin d → ℤ} :
    (o, S, k) ∈ labelledLists d T N M pos Λ u ↔ o ∈ T ∧ k ∈ slopeLabels d N M pos Λ u S := by
  simp [labelledLists]

/-- **Counting labelled lists.** The number of labelled lists is at most
`#T 2^N (2M+1)^d ((2Λ+1)^N gapProd pos u N)^d`. -/
theorem card_labelledLists_le (hpos : Monotone pos) (hu : 0 < u) (hΛ : 0 ≤ Λ)
    (T : Finset (Site d)) :
    (#(labelledLists d T N M pos Λ u) : ℝ) ≤
      #T * 2 ^ N * ((2 * M + 1) ^ d * ((2 * Λ + 1) ^ N * gapProd pos u N) ^ d) := by
  set B := (2 * M + 1 : ℝ) ^ d * ((2 * Λ + 1) ^ N * gapProd pos u N) ^ d
  have hΛ1 : (1 : ℝ) ≤ 2 * Λ + 1 := by linarith
  have hS : ∀ S : Finset (Fin N), (#(slopeLabels d N M pos Λ u S) : ℝ) ≤ B := by
    intro S
    refine (card_slopeLabels_le hpos hu hΛ S).trans ?_
    have hG := one_le_gapProd hpos hu N
    have hpow : (2 * Λ + 1) ^ #S ≤ (2 * Λ + 1) ^ N := by
      refine pow_le_pow_right₀ hΛ1 ?_
      simpa using card_le_univ S
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
    exact mul_le_mul_of_nonneg_right hpow (by linarith)
  have hU : (#((univ : Finset (Finset (Fin N))).biUnion
      fun S => {S} ×ˢ slopeLabels d N M pos Λ u S) : ℝ) ≤ 2 ^ N * B := by
    calc (#((univ : Finset (Finset (Fin N))).biUnion
          fun S => {S} ×ˢ slopeLabels d N M pos Λ u S) : ℝ)
        ≤ ∑ S : Finset (Fin N), (#({S} ×ˢ slopeLabels d N M pos Λ u S) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _S : Finset (Fin N), B := by
          refine sum_le_sum fun S _ => ?_
          rw [card_product, card_singleton, one_mul]
          exact hS S
      _ = 2 ^ N * B := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  rw [labelledLists, card_product, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hU (by positivity)

end SandpileBall
