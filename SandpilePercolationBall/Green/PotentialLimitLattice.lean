import SandpilePercolationBall.Green.NearSource

/-!
# Lattice sums of powers of the distance

Two elementary counting facts about the lattice `ℤ^d` used to estimate potentials of
power-law kernels.

* `card_le_of_forall_dist_le`: a finite set of sites within distance `R ≥ 0` of a site `x` has at
  most `(2R + 3)^d` elements.
* `exists_sum_dist_rpow_le`: for `0 < κ ≤ d` there is a constant `A` such that, for every site `x`
  and every finite set `s` of sites `y` with `1 ≤ |x - y| ≤ R`,
  `∑_{y ∈ s} |x - y|^{κ - d} ≤ A R^κ`.

The second bound is proved by a dyadic decomposition: the sites with `R / 2 < |x - y| ≤ R`
contribute at most `10^d (R / 2)^κ`, since each term is at most `(R / 2)^{κ - d}` and there are at
most `(2R + 3)^d ≤ 10^d (R / 2)^d` of them, and one inducts on the dyadic scale of `R`.
-/

open Filter Topology Real

namespace SandpileBall

variable {d : ℕ}

/-- A finset of sites within distance `R ≥ 0` of a site `x` has at most `(2R + 3)^d` elements. -/
lemma card_le_of_forall_dist_le (x : Site d) {R : ℝ} (hR : 0 ≤ R) {s : Finset (Site d)}
    (hs : ∀ y ∈ s, dist (toEuclidean x) (toEuclidean y) ≤ R) :
    (s.card : ℝ) ≤ (2 * R + 3) ^ d := by
  have hfin : {y : Site d | dist (toEuclidean y) (toEuclidean x) ≤ R}.Finite := by
    simpa [dist_eq_norm] using finite_setOf_norm_toEuclidean_sub_le (toEuclidean x) R
  have hsub : (s : Set (Site d)) ⊆ {y : Site d | dist (toEuclidean y) (toEuclidean x) ≤ R} :=
    fun y hy => by simpa [dist_comm] using hs y hy
  have h₁ : s.card ≤ {y : Site d | dist (toEuclidean y) (toEuclidean x) ≤ R}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  exact (Nat.cast_le.2 h₁).trans (ncard_setOf_dist_le_le x hR)

/-- Scalar inequality for the dyadic step: `(A + B) t ≤ A (c t)` when `A + B ≤ A c`. -/
private lemma add_mul_le_mul_mul {A B c t : ℝ} (ht : 0 ≤ t) (h : A + B ≤ A * c) :
    (A + B) * t ≤ A * (c * t) := by
  calc (A + B) * t ≤ (A * c) * t := mul_le_mul_of_nonneg_right h ht
    _ = A * (c * t) := mul_assoc _ _ _

/-- Scalar inequality for the shell count: `(2R + 3)^d ≤ 10^d (R / 2)^d` for `R ≥ 1`. -/
private lemma pow_two_mul_add_three_le {R : ℝ} (hR : 1 ≤ R) (d : ℕ) :
    (2 * R + 3) ^ d ≤ 10 ^ d * (R / 2) ^ d := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) d

/-- The contribution of a dyadic shell: the sites with `R / 2 < |x - y| ≤ R` contribute at most
`10^d (R / 2)^κ`. -/
private lemma sum_dist_rpow_shell_le (x : Site d) {κ : ℝ} (hκd : κ ≤ d) {R : ℝ} (hR : 1 ≤ R)
    {s : Finset (Site d)}
    (hs : ∀ y ∈ s, R / 2 < dist (toEuclidean x) (toEuclidean y) ∧
      dist (toEuclidean x) (toEuclidean y) ≤ R) :
    ∑ y ∈ s, dist (toEuclidean x) (toEuclidean y) ^ (κ - d) ≤ 10 ^ d * (R / 2) ^ κ := by
  have hR2 : 0 < R / 2 := by linarith
  have hexp : κ - d ≤ 0 := by linarith
  have hterm : ∀ y ∈ s, dist (toEuclidean x) (toEuclidean y) ^ (κ - d) ≤ (R / 2) ^ (κ - d) :=
    fun y hy => Real.rpow_le_rpow_of_nonpos hR2 (hs y hy).1.le hexp
  have hcard := card_le_of_forall_dist_le x (by linarith : 0 ≤ R) fun y hy => (hs y hy).2
  have hsum := Finset.sum_le_card_nsmul s _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hpow : (R / 2) ^ d * (R / 2) ^ (κ - d) = (R / 2) ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR2]
    congr 1
    ring
  calc ∑ y ∈ s, dist (toEuclidean x) (toEuclidean y) ^ (κ - d)
      ≤ s.card * (R / 2) ^ (κ - d) := hsum
    _ ≤ (10 ^ d * (R / 2) ^ d) * (R / 2) ^ (κ - d) :=
        mul_le_mul_of_nonneg_right (hcard.trans (pow_two_mul_add_three_le hR d))
          (Real.rpow_nonneg hR2.le _)
    _ = 10 ^ d * (R / 2) ^ κ := by rw [mul_assoc, hpow]

/-- Dyadic shell sum: for `0 < κ ≤ d`, the sum of `|x - y|^{κ - d}` over sites `y` with
`1 ≤ |x - y| ≤ R` is at most `A R^κ`. -/
theorem exists_sum_dist_rpow_le {κ : ℝ} (hκ : 0 < κ) (hκd : κ ≤ d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Site d) (R : ℝ), 1 ≤ R → ∀ s : Finset (Site d),
      (∀ y ∈ s, 1 ≤ dist (toEuclidean x) (toEuclidean y) ∧
        dist (toEuclidean x) (toEuclidean y) ≤ R) →
      ∑ y ∈ s, dist (toEuclidean x) (toEuclidean y) ^ (κ - d) ≤ A * R ^ κ := by
  set c : ℝ := (2 : ℝ) ^ κ with hc
  have hc1 : 1 < c := Real.one_lt_rpow (by norm_num) hκ
  have hc0 : 0 < c := by linarith
  set A : ℝ := 10 ^ d * c / (c - 1) with hA
  have hcm : 0 < c - 1 := by linarith
  have hAmul : A * (c - 1) = 10 ^ d * c := by
    rw [hA]
    field_simp
  have h10 : (1 : ℝ) ≤ 10 ^ d := one_le_pow₀ (by norm_num)
  have hA0 : 0 ≤ A := by positivity
  have hA10 : (10 : ℝ) ^ d ≤ A := by
    have : (10 : ℝ) ^ d * (c - 1) ≤ A * (c - 1) := by
      rw [hAmul]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact le_of_mul_le_mul_right this hcm
  have hAB : A + 10 ^ d ≤ A * c := by
    have h₁ : A * c = A * (c - 1) + A := by ring
    have h₂ : (10 : ℝ) ^ d ≤ 10 ^ d * c := le_mul_of_one_le_right (by positivity) hc1.le
    linarith
  have hbase : ∀ (x : Site d) (R : ℝ), 1 ≤ R → R ≤ 2 → ∀ s : Finset (Site d),
      (∀ y ∈ s, 1 ≤ dist (toEuclidean x) (toEuclidean y) ∧
        dist (toEuclidean x) (toEuclidean y) ≤ R) →
      ∑ y ∈ s, dist (toEuclidean x) (toEuclidean y) ^ (κ - d) ≤ A * R ^ κ := by
    intro x R hR1 hR2 s hs
    have hexp : κ - d ≤ 0 := by linarith
    have hterm : ∀ y ∈ s, dist (toEuclidean x) (toEuclidean y) ^ (κ - d) ≤ 1 :=
      fun y hy => Real.rpow_le_one_of_one_le_of_nonpos (hs y hy).1 hexp
    have hsum := Finset.sum_le_card_nsmul s _ _ hterm
    rw [nsmul_eq_mul, mul_one] at hsum
    have hcard := card_le_of_forall_dist_le x (by linarith : 0 ≤ R) fun y hy => (hs y hy).2
    have h7 : (2 * R + 3) ^ d ≤ (10 : ℝ) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    have hRκ : 1 ≤ R ^ κ := Real.one_le_rpow hR1 hκ.le
    calc ∑ y ∈ s, dist (toEuclidean x) (toEuclidean y) ^ (κ - d)
        ≤ 10 ^ d := hsum.trans (hcard.trans h7)
      _ ≤ A := hA10
      _ = A * 1 := (mul_one A).symm
      _ ≤ A * R ^ κ := mul_le_mul_of_nonneg_left hRκ hA0
  have hind : ∀ n : ℕ, ∀ (x : Site d) (R : ℝ), 1 ≤ R → R ≤ 2 ^ (n + 1) →
      ∀ s : Finset (Site d), (∀ y ∈ s, 1 ≤ dist (toEuclidean x) (toEuclidean y) ∧
        dist (toEuclidean x) (toEuclidean y) ≤ R) →
      ∑ y ∈ s, dist (toEuclidean x) (toEuclidean y) ^ (κ - d) ≤ A * R ^ κ := by
    intro n
    induction n with
    | zero =>
      intro x R hR1 hR2 s hs
      exact hbase x R hR1 (by simpa using hR2) s hs
    | succ n ih =>
      intro x R hR1 hR2 s hs
      by_cases hR : R ≤ 2 ^ (n + 1)
      · exact ih x R hR1 hR s hs
      · have hRlt : (2 : ℝ) ^ (n + 1) < R := not_le.1 hR
        have hhalf1 : 1 ≤ R / 2 := by
          have : (2 : ℝ) ≤ 2 ^ (n + 1) := by
            calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hhalf2 : R / 2 ≤ 2 ^ (n + 1) := by
          have : (2 : ℝ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
          linarith
        rw [← Finset.sum_filter_add_sum_filter_not s
          (fun y => dist (toEuclidean x) (toEuclidean y) ≤ R / 2)]
        have h₁ := ih x (R / 2) hhalf1 hhalf2 (s.filter fun y =>
          dist (toEuclidean x) (toEuclidean y) ≤ R / 2) fun y hy =>
            ⟨(hs y (Finset.mem_filter.1 hy).1).1, (Finset.mem_filter.1 hy).2⟩
        have h₂ := sum_dist_rpow_shell_le x hκd (by linarith : 1 ≤ R)
          (s := s.filter fun y => ¬ dist (toEuclidean x) (toEuclidean y) ≤ R / 2) fun y hy =>
            ⟨not_le.1 (Finset.mem_filter.1 hy).2, (hs y (Finset.mem_filter.1 hy).1).2⟩
        have hdiv : R ^ κ = c * (R / 2) ^ κ := by
          rw [Real.div_rpow (by linarith) (by norm_num), hc]
          field_simp
        have ht : 0 ≤ (R / 2) ^ κ := Real.rpow_nonneg (by linarith) _
        calc _ ≤ A * (R / 2) ^ κ + 10 ^ d * (R / 2) ^ κ := add_le_add h₁ h₂
          _ = (A + 10 ^ d) * (R / 2) ^ κ := (add_mul _ _ _).symm
          _ ≤ A * (c * (R / 2) ^ κ) := add_mul_le_mul_mul ht hAB
          _ = A * R ^ κ := by rw [hdiv]
  refine ⟨A, hA0, fun x R hR1 s hs => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  refine hind n x R hR1 ?_ s hs
  calc R ≤ 2 ^ n := hn.le
    _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

end SandpileBall
