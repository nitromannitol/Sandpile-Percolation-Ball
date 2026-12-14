import SandpilePercolationBall.Percolation.LayerSwitching
import SandpilePercolationBall.Percolation.PatternTestLocal
import Mathlib.Combinatorics.Pigeonhole

/-!
# Switching by deleting one chosen bond of a largest class

Fix a configuration `ω`, a finite set `S` of bonds and an event `F`. Suppose that every
configuration `overwrite ω S x ∈ F` has at least `N` open bonds of `S` with a property `R`
("chosen bonds"), and that the bonds are sorted into the classes `cls` by a map `κ`. By the
pigeonhole principle, some class contains at least `⌈N / #cls⌉` chosen bonds. Closing one of
them gives a choice of `x`. If two configurations of `F` whose chosen bonds of the same class
give the same configuration after closing were obtained by closing the same bond, then every
configuration is a choice of at most `#cls` configurations, and the switching inequality gives
the conditional probability of `F` given the states outside `S` at most
`p / (1 - p) · (#cls)² / N`.

## Main statements

* `closeBond_overwrite`: closing a bond of `S` in `overwrite ω S x` overwrites with `x` updated
  at that bond.
* `revealAverage_indicator_le_of_chosenBonds`: the bound `p / (1 - p) · (#cls)² / N`.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-- Closing a bond of `S` in `overwrite ω S x` overwrites with `x` updated at that bond. -/
theorem closeBond_overwrite (ω : Config d) (S : Finset (Bond d)) (x : S → Bool) (j : S) :
    closeBond (j : Bond d) (overwrite ω S x) = overwrite ω S (Function.update x j false) := by
  funext b
  by_cases hbj : b = j
  · subst hbj
    simp [closeBond]
  · rw [closeBond, Function.update_of_ne hbj]
    by_cases hb : b ∈ S
    · rw [overwrite_apply_of_mem _ hb, overwrite_apply_of_mem _ hb,
        Function.update_of_ne (fun h => hbj (by rw [← h]))]
    · rw [overwrite_apply_of_notMem _ hb, overwrite_apply_of_notMem _ hb]

/-- The map `j ↦ update x j false` is injective on a set of open bonds. -/
private theorem injOn_update_false {S : Finset (Bond d)} (x : S → Bool) (T : Finset S)
    (hT : ∀ j ∈ T, x j = true) : Set.InjOn (fun j => Function.update x j false) T := by
  intro j hj j' hj' h
  by_contra hne
  have h1 := congrFun h j
  simp only [Function.update_self, Function.update_of_ne hne] at h1
  rw [hT j hj] at h1
  exact absurd h1 (by decide)

private theorem real_aux {q m N N₁ : ℝ} (hq : 0 ≤ q) (hm : 0 < m) (hN : 0 < N) (hN₁ : 0 < N₁)
    (h : N ≤ m * N₁) : q ^ 1 * m / N₁ ≤ q * m ^ 2 / N := by
  rw [pow_one, div_le_div_iff₀ hN₁ hN]
  calc q * m * N ≤ q * m * (m * N₁) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = q * m ^ 2 * N₁ := by ring

/-- **Switching by deleting one chosen bond of a largest class.** Each configuration
`overwrite ω S x ∈ F` has a set `B ⊆ S` of at least `N` chosen open bonds, those satisfying `R`,
and the bonds are sorted into the classes `cls` by `κ`. A choice of `x` closes one chosen bond
of a class containing at least `⌈N / #cls⌉` of them. If two configurations of `F`, with chosen
bonds of the same class, which give the same configuration after closing these bonds, were
obtained by closing the same bond, then the conditional probability of `F` given the states
outside `S` is at most `p / (1 - p) · (#cls)² / N`. -/
theorem revealAverage_indicator_le_of_chosenBonds {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    {S : Finset (Bond d)} {F : Set (Config d)} {ω : Config d}
    {ι : Type*} (κ : Bond d → ι) (cls : Finset ι) (hκ : ∀ j ∈ S, κ j ∈ cls)
    (R : Config d → Bond d → Prop) {N : ℕ} (hN : 0 < N)
    (hfwd : ∀ x : S → Bool, overwrite ω S x ∈ F →
      ∃ B : Finset (Bond d), B ⊆ S ∧ N ≤ #B ∧
        ∀ j ∈ B, overwrite ω S x j = true ∧ R (overwrite ω S x) j)
    (huniq : ∀ (η η' : Config d) (j j' : Bond d), η ∈ F → η' ∈ F → j ∈ S → j' ∈ S →
      η j = true → η' j' = true → R η j → R η' j' → κ j = κ j' →
      closeBond j η = closeBond j' η' → j = j') :
    revealAverage p S (F.indicator 1) ω ≤ p / (1 - p) * (#cls : ℝ) ^ 2 / N := by
  classical
  have hq : 0 < 1 - p := by linarith
  by_cases hex : ∃ x : S → Bool, overwrite ω S x ∈ F
  swap
  · push Not at hex
    rw [revealAverage_indicator_eq_zero p hex]
    exact div_nonneg (mul_nonneg (div_nonneg hp₀ hq.le) (sq_nonneg _)) (Nat.cast_nonneg _)
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨B₀, hB₀S, hB₀N, -⟩ := hfwd x₀ hx₀
  obtain ⟨j₀, hj₀⟩ : B₀.Nonempty := card_pos.1 (hN.trans_le hB₀N)
  have hne : cls.Nonempty := ⟨κ j₀, hκ j₀ (hB₀S hj₀)⟩
  have hm : 0 < #cls := card_pos.2 hne
  -- the number of chosen bonds of a largest class
  obtain ⟨N₁, hN₁le, hN₁lt⟩ : ∃ N₁ : ℕ, N ≤ #cls * N₁ ∧ #cls * (N₁ - 1) < N := by
    refine ⟨(N + #cls - 1) / #cls, ?_, ?_⟩
    · have h1 := Nat.div_add_mod (N + #cls - 1) #cls
      have h2 := Nat.mod_lt (N + #cls - 1) hm
      generalize #cls * ((N + #cls - 1) / #cls) = a at h1
      omega
    · have h1 := Nat.div_add_mod (N + #cls - 1) #cls
      have h2 := Nat.mod_lt (N + #cls - 1) hm
      generalize (N + #cls - 1) / #cls = q at h1 ⊢
      rcases q with _ | c
      · simpa using hN
      · rw [Nat.mul_succ] at h1
        simp only [Nat.add_sub_cancel]
        generalize #cls * c = a at h1 ⊢
        omega
  have hN₁ : 0 < N₁ := by
    rcases Nat.eq_zero_or_pos N₁ with h | h
    · subst h
      omega
    · exact h
  have hcls : ∀ x : S → Bool, ∃ (c : ι) (T : Finset S), overwrite ω S x ∈ F →
      c ∈ cls ∧ N₁ ≤ #T ∧ ∀ j ∈ T, x j = true ∧ R (overwrite ω S x) j ∧ κ j = c := by
    intro x
    by_cases hx : overwrite ω S x ∈ F
    swap
    · exact ⟨κ j₀, ∅, fun h => absurd h hx⟩
    obtain ⟨B, hBS, hBN, hB⟩ := hfwd x hx
    obtain ⟨c, hc, hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := B.subtype (· ∈ S)) (t := cls) (f := fun j : S => κ j) (n := N₁ - 1)
      (fun j _ => hκ j j.2) (hN₁lt.trans_le (by
        rw [card_subtype, filter_true_of_mem fun a ha => hBS ha]
        exact hBN))
    refine ⟨c, {j ∈ B.subtype (· ∈ S) | κ j = c}, fun _ => ⟨hc, by omega, fun j hj => ?_⟩⟩
    obtain ⟨hjB, hjc⟩ := mem_filter.1 hj
    have hjB' := hB j (mem_subtype.1 hjB)
    exact ⟨by simpa using hjB'.1, hjB'.2, hjc⟩
  choose cl T hcl using hcls
  let choices : (S → Bool) → Finset (S → Bool) :=
    fun x => (T x).image fun j => Function.update x j false
  have hT : ∀ x ∈ overwriteSection ω S F, ∀ j ∈ T x, x j = true :=
    fun x hx j hj => (hcl x (mem_overwriteSection.1 hx)).2.2 j hj |>.1
  refine (revealAverage_indicator_le_of_switching_of_close (k := 1) (N₂ := #cls)
    (E := overwriteSection ω S F) choices hp₀ hp₁ (fun x hx => mem_overwriteSection.2 hx) hN₁
    ?_ ?_ ?_).trans ?_
  · intro x hx
    rw [card_image_of_injOn (injOn_update_false x (T x) (hT x hx))]
    exact (hcl x (mem_overwriteSection.1 hx)).2.1
  · intro y
    refine card_le_card_of_injOn cl (fun x hx => ?_) ?_
    · exact (hcl x (mem_overwriteSection.1 (mem_filter.1 hx).1)).1
    · intro x hx x' hx' hcc
      obtain ⟨hxE, hxy⟩ := mem_filter.1 hx
      obtain ⟨hxE', hxy'⟩ := mem_filter.1 hx'
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hxy
      obtain ⟨j', hj', hjy⟩ := mem_image.1 hxy'
      obtain ⟨-, -, hx1⟩ := hcl x (mem_overwriteSection.1 hxE)
      obtain ⟨-, -, hx2⟩ := hcl x' (mem_overwriteSection.1 hxE')
      have hj1 := hx1 j hj
      have hj2 := hx2 j' hj'
      have hjj : j = j' := Subtype.ext (huniq _ _ j j' (mem_overwriteSection.1 hxE)
          (mem_overwriteSection.1 hxE') j.2 j'.2 (by simpa using hT x hxE j hj)
          (by simpa using hT x' hxE' j' hj') hj1.2.1 hj2.2.1 (by rw [hj1.2.2, hj2.2.2, hcc])
          (by rw [closeBond_overwrite, closeBond_overwrite]; simp only [hjy]))
      subst hjj
      funext b
      by_cases hb : b = j
      · subst hb
        rw [hT x hxE b hj, hT x' hxE' b hj']
      · have := congrFun hjy b
        simp only [Function.update_of_ne hb] at this
        exact this.symm
  · intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    have hxj := hT x hx j hj
    refine ⟨fun b hb => ?_, ?_⟩
    · by_cases hbj : b = j
      · subst hbj
        simp at hb
      · simpa [Function.update_of_ne hbj] using hb
    · have : univ.filter (fun b => x b ≠ Function.update x j false b) = {j} := by
        ext b
        by_cases hbj : b = j
        · subst hbj
          simp [hxj]
        · simp [hbj]
      rw [this, card_singleton]
  · have hNr : (N : ℝ) ≤ #cls * N₁ := by exact_mod_cast hN₁le
    exact real_aux (div_nonneg hp₀ hq.le) (by exact_mod_cast hm) (by exact_mod_cast hN)
      (by exact_mod_cast hN₁) hNr

end SandpileBall
