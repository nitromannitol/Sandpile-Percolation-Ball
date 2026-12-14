import SandpilePercolationBall.Percolation.Local

/-!
# Good cubes from pre-good cubes

A cube is good (`IsGoodCube`, Dario–Gu Definition 2.2) when it is pre-good and so is every cube
of size `N' ∈ [N / 10, N]` that meets it. This file reduces the estimate `GoodCubeEstimate d p`
(Dario–Gu Proposition 2.4) to an exponential tail for pre-good cubes, uniform in the center.

* **Union bound.** A cube of size `N' ≤ N` meeting the cube of center `z` and size `N` has its
  center within `2N` of `z` in every coordinate. Hence there are at most `(4N + 1)^d (N + 1)`
  candidate cubes (`goodCubeCandidates`), and each of them fails to be pre-good with probability
  at most `C₀ exp(-N' / C₀) ≤ C₀ exp(-N / (10 C₀))`.
* **Numerics.** A bound `A (N + 1)^k exp(-κ N)` for `N ≥ N₀`, together with the trivial bound `1`
  for `N < N₀`, gives a bound `C exp(-N / C)` for all `N` (`exists_le_exp_of_le_pow_mul_exp`).

## Main statements

* `PreGoodTail d p`: every cube of size `N` fails to be pre-good with probability at most
  `C exp(-N / C)`, uniformly in the center.
* `preGoodTail_of_le_pow_mul_exp`: a bound `A (N + 1)^k exp(-κ N)` for large `N` gives
  `PreGoodTail d p`.
* `goodCubeEstimate_of_preGoodTail`: `PreGoodTail d p` implies `GoodCubeEstimate d p`.
* `goodCubeEstimate_of_le_pow_mul_exp`, `goodCubeEstimate_of_le_exp`: the two steps combined.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### Numerics -/

/-- A polynomial prefactor and a finite number of scales can be absorbed into the constant of an
exponential tail: for `A ≥ 0` and `κ > 0` there is `C > 0` with
`A (N + 1)^k exp(-κ N) ≤ C exp(-N / C)` for all `N`, and `1 ≤ C exp(-N / C)` for `N < N₀`. -/
lemma exists_pow_mul_exp_le_and_one_le {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ) (k N₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N)) ≤ C * Real.exp (-(N : ℝ) / C) ∧
        (N < N₀ → 1 ≤ C * Real.exp (-(N : ℝ) / C)) := by
  set κ' := κ / 2 with hκ'
  have hκ'0 : 0 < κ' := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  set B := A * k.factorial / κ' ^ k * Real.exp κ' with hB
  -- the polynomial prefactor costs half of the rate
  have hpoly : ∀ N : ℕ,
      A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N)) ≤ B * Real.exp (-(κ' * N)) := by
    intro N
    have h := Real.pow_div_factorial_le_exp (x := κ' * ((N : ℝ) + 1)) (by positivity) k
    rw [mul_pow, div_le_iff₀ hf] at h
    have hpow : ((N : ℝ) + 1) ^ k ≤ Real.exp (κ' * ((N : ℝ) + 1)) * k.factorial / κ' ^ k := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hexp : Real.exp (κ' * ((N : ℝ) + 1)) * Real.exp (-(κ * N)) =
        Real.exp κ' * Real.exp (-(κ' * N)) := by
      rw [← Real.exp_add, ← Real.exp_add, hκ']
      ring_nf
    calc A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N))
        ≤ A * (Real.exp (κ' * ((N : ℝ) + 1)) * k.factorial / κ' ^ k) * Real.exp (-(κ * N)) := by
          gcongr
      _ = A * k.factorial / κ' ^ k *
            (Real.exp (κ' * ((N : ℝ) + 1)) * Real.exp (-(κ * N))) := by ring
      _ = B * Real.exp (-(κ' * N)) := by rw [hexp, hB]; ring
  set C := max (max B (1 / κ')) (Real.exp (κ' * N₀)) with hC
  have hC1 : 1 / κ' ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC1
  have hrate : ∀ N : ℕ, Real.exp (-(κ' * N)) ≤ Real.exp (-(N : ℝ) / C) := by
    intro N
    refine Real.exp_le_exp.2 ?_
    have hinv : 1 / C ≤ κ' := (one_div_le hC0 hκ'0).2 hC1
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [neg_div, neg_le_neg_iff, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv hN
  refine ⟨C, hC0, fun N => ⟨?_, fun hN => ?_⟩⟩
  · calc A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N)) ≤ B * Real.exp (-(κ' * N)) := hpoly N
      _ ≤ C * Real.exp (-(N : ℝ) / C) :=
          mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (hrate N)
            (Real.exp_pos _).le hC0.le
  · have hNN : (N : ℝ) ≤ N₀ := by exact_mod_cast hN.le
    have hmul : κ' * N ≤ κ' * N₀ := mul_le_mul_of_nonneg_left hNN hκ'0.le
    calc (1 : ℝ) ≤ Real.exp (κ' * N₀ + -(κ' * N)) := Real.one_le_exp (by linarith)
      _ = Real.exp (κ' * N₀) * Real.exp (-(κ' * N)) := Real.exp_add _ _
      _ ≤ C * Real.exp (-(N : ℝ) / C) :=
          mul_le_mul (le_max_right _ _) (hrate N) (Real.exp_pos _).le hC0.le

/-- **Absorbing polynomial prefactors and small scales.** For `A ≥ 0`, `κ > 0` and `k, N₀ ∈ ℕ`
there is `C > 0` such that every `x ∈ [0, 1]` with `x ≤ A (N + 1)^k exp(-κ N)` whenever
`N ≥ N₀` satisfies `x ≤ C exp(-N / C)`. The constant `C` does not depend on `x`. -/
theorem exists_le_exp_of_le_pow_mul_exp {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ) (k N₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : ℝ≥0∞), x ≤ 1 →
      (N₀ ≤ N → x ≤ ENNReal.ofReal (A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N)))) →
      x ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / C)) := by
  obtain ⟨C, hC, hCN⟩ := exists_pow_mul_exp_le_and_one_le hA hκ k N₀
  refine ⟨C, hC, fun N x hx1 hx => ?_⟩
  rcases le_or_gt N₀ N with hN | hN
  · exact (hx hN).trans (ENNReal.ofReal_le_ofReal (hCN N).1)
  · exact hx1.trans (ENNReal.one_le_ofReal.2 ((hCN N).2 hN))

/-! ### Exponential tail for pre-good cubes -/

/-- Every cube fails to be pre-good with probability at most `C exp(-N / C)`, where `N` is its
size, uniformly in its center. -/
def PreGoodTail (d : ℕ) (p : unitInterval) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Site d) (N : ℕ),
    percolation d p {ω | ¬ IsPreGoodCube ω z N} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / C))

/-- A bound `A (N + 1)^k exp(-κ N)` on the probability that a cube of size `N ≥ N₀` fails to be
pre-good, uniform in the center, gives `PreGoodTail d p`. -/
theorem preGoodTail_of_le_pow_mul_exp {p : unitInterval} {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ)
    {k N₀ : ℕ}
    (h : ∀ (z : Site d) (N : ℕ), N₀ ≤ N →
      percolation d p {ω | ¬ IsPreGoodCube ω z N} ≤
        ENNReal.ofReal (A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N)))) :
    PreGoodTail d p := by
  obtain ⟨C, hC, hCN⟩ := exists_le_exp_of_le_pow_mul_exp hA hκ k N₀
  exact ⟨C, hC, fun z N => hCN N _ prob_le_one (h z N)⟩

/-! ### The union bound -/

/-- The candidate cubes for the definition of a good cube of center `z` and size `N`: centers
within `2N` of `z` in every coordinate and sizes `N' ≤ N` with `N ≤ 10 N'`. -/
def goodCubeCandidates (z : Site d) (N : ℕ) : Finset (Site d × ℕ) :=
  (Fintype.piFinset fun i => Finset.Icc (z i - 2 * N) (z i + 2 * N)) ×ˢ
    (Finset.range (N + 1)).filter (fun N' => N ≤ 10 * N')

/-- A cube of size `N' ∈ [N / 10, N]` meeting the cube of center `z` and size `N` is a
candidate. -/
lemma mem_goodCubeCandidates_of_inter_nonempty {z z' : Site d} {N N' : ℕ} (h10 : N ≤ 10 * N')
    (hN : N' ≤ N) (h : (latticeCube z' N' ∩ latticeCube z N).Nonempty) :
    (z', N') ∈ goodCubeCandidates z N := by
  obtain ⟨w, hw', hw⟩ := h
  simp only [goodCubeCandidates, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_range]
  refine ⟨fun i => ?_, by omega, h10⟩
  have h₁ := hw' i
  have h₂ := hw i
  rw [abs_le] at h₁ h₂
  constructor <;> omega

/-- There are at most `(4N + 1)^d (N + 1)` candidate cubes. -/
lemma card_goodCubeCandidates_le (z : Site d) (N : ℕ) :
    (goodCubeCandidates z N).card ≤ (4 * N + 1) ^ d * (N + 1) := by
  have hIcc : ∀ i, (Finset.Icc (z i - 2 * N) (z i + 2 * N)).card = 4 * N + 1 := fun i => by
    rw [Int.card_Icc]
    omega
  rw [goodCubeCandidates, Finset.card_product, Fintype.card_piFinset]
  simp only [hIcc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)

/-- If the cube of center `z` and size `N` is not good, one of the candidate cubes is not
pre-good. The cube itself is one of the candidates. -/
lemma setOf_not_isGoodCube_subset (z : Site d) (N : ℕ) :
    {ω : Config d | ¬ IsGoodCube ω z N} ⊆
      ⋃ q ∈ goodCubeCandidates z N, {ω | ¬ IsPreGoodCube ω q.1 q.2} := by
  intro ω hω
  by_contra hcon
  have key : ∀ q ∈ goodCubeCandidates z N, IsPreGoodCube ω q.1 q.2 := fun q hq => by
    by_contra h
    exact hcon (Set.mem_iUnion₂.2 ⟨q, hq, h⟩)
  have hself : (latticeCube z N ∩ latticeCube z N).Nonempty :=
    ⟨z, center_mem_latticeCube z N, center_mem_latticeCube z N⟩
  refine hω ⟨key (z, N) (mem_goodCubeCandidates_of_inter_nonempty (by omega) le_rfl hself),
    fun z' N' h₁ h₂ h₃ => key (z', N') (mem_goodCubeCandidates_of_inter_nonempty ?_ h₂ h₃)⟩
  have h10 : (N : ℝ) ≤ 10 * N' := by
    rw [div_le_iff₀ (by norm_num)] at h₁
    linarith
  exact_mod_cast h10

/-- Under `PreGoodTail d p` with constant `C₀`, the cube of center `z` and size `N` fails to be
good with probability at most `C₀ 4^d (N + 1)^(d + 1) exp(-N / (10 C₀))`. -/
lemma measure_not_isGoodCube_le_of_preGoodTail {p : unitInterval} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hpre : ∀ (z : Site d) (N : ℕ), percolation d p {ω | ¬ IsPreGoodCube ω z N} ≤
      ENNReal.ofReal (C₀ * Real.exp (-(N : ℝ) / C₀)))
    (z : Site d) (N : ℕ) :
    percolation d p {ω | ¬ IsGoodCube ω z N} ≤
      ENNReal.ofReal (C₀ * 4 ^ d * ((N : ℝ) + 1) ^ (d + 1) *
        Real.exp (-(1 / (10 * C₀) * N))) := by
  set t := C₀ * Real.exp (-(1 / (10 * C₀) * N)) with ht
  have ht0 : 0 ≤ t := by positivity
  have hterm : ∀ q ∈ goodCubeCandidates z N,
      percolation d p {ω | ¬ IsPreGoodCube ω q.1 q.2} ≤ ENNReal.ofReal t := by
    rintro ⟨z', N'⟩ hq
    have h10 : N ≤ 10 * N' := (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2
    have h10' : (N : ℝ) / 10 ≤ N' := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : N ≤ N' * 10)
    refine (hpre z' N').trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀.le
    have e : 1 / (10 * C₀) * (N : ℝ) = (N : ℝ) / 10 / C₀ := by ring
    rw [e, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right h10' hC₀.le
  have hcard : ((goodCubeCandidates z N).card : ℝ) ≤ 4 ^ d * ((N : ℝ) + 1) ^ (d + 1) := by
    have h1 : ((goodCubeCandidates z N).card : ℝ) ≤ (4 * (N : ℝ) + 1) ^ d * ((N : ℝ) + 1) := by
      exact_mod_cast card_goodCubeCandidates_le z N
    calc ((goodCubeCandidates z N).card : ℝ) ≤ (4 * (N : ℝ) + 1) ^ d * ((N : ℝ) + 1) := h1
      _ ≤ (4 * ((N : ℝ) + 1)) ^ d * ((N : ℝ) + 1) := by gcongr; linarith
      _ = 4 ^ d * ((N : ℝ) + 1) ^ (d + 1) := by rw [mul_pow, pow_succ]; ring
  calc percolation d p {ω | ¬ IsGoodCube ω z N}
      ≤ percolation d p (⋃ q ∈ goodCubeCandidates z N, {ω | ¬ IsPreGoodCube ω q.1 q.2}) :=
        measure_mono (setOf_not_isGoodCube_subset z N)
    _ ≤ ∑ q ∈ goodCubeCandidates z N, percolation d p {ω | ¬ IsPreGoodCube ω q.1 q.2} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ goodCubeCandidates z N, ENNReal.ofReal t := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((goodCubeCandidates z N).card * t) := by
        rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (C₀ * 4 ^ d * ((N : ℝ) + 1) ^ (d + 1) *
          Real.exp (-(1 / (10 * C₀) * N))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((goodCubeCandidates z N).card : ℝ) * t
            ≤ 4 ^ d * ((N : ℝ) + 1) ^ (d + 1) * t := mul_le_mul_of_nonneg_right hcard ht0
          _ = _ := by rw [ht]; ring

/-! ### The good-cube estimate -/

/-- **Good cubes from pre-good cubes.** An exponential tail for pre-good cubes, uniform in the
center, gives the estimate of Dario–Gu Proposition 2.4 for good cubes. -/
theorem goodCubeEstimate_of_preGoodTail {p : unitInterval} (h : PreGoodTail d p) :
    GoodCubeEstimate d p := by
  obtain ⟨C₀, hC₀, hpre⟩ := h
  obtain ⟨C, hC, hCN⟩ := exists_le_exp_of_le_pow_mul_exp (A := C₀ * 4 ^ d)
    (κ := 1 / (10 * C₀)) (by positivity) (by positivity) (d + 1) 0
  refine ⟨C, hC, fun z N => ?_⟩
  have hle := hCN N _ prob_le_one fun _ => measure_not_isGoodCube_le_of_preGoodTail hC₀ hpre z N
  have hreal : (percolation d p).real {ω | ¬ IsGoodCube ω z N} ≤ C * Real.exp (-(N : ℝ) / C) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hcompl := probReal_compl_eq_one_sub (μ := percolation d p) (measurableSet_isGoodCube z N)
  rw [Set.compl_ofPred] at hcompl
  linarith

/-- **The good-cube estimate from a tail for pre-good cubes.** If for some `A ≥ 0`, `κ > 0` and
`k, N₀ ∈ ℕ` every cube of size `N ≥ N₀` fails to be pre-good with probability at most
`A (N + 1)^k exp(-κ N)`, uniformly in its center, then `GoodCubeEstimate d p` holds. -/
theorem goodCubeEstimate_of_le_pow_mul_exp {p : unitInterval} {A κ : ℝ} (hA : 0 ≤ A)
    (hκ : 0 < κ) {k N₀ : ℕ}
    (h : ∀ (z : Site d) (N : ℕ), N₀ ≤ N →
      percolation d p {ω | ¬ IsPreGoodCube ω z N} ≤
        ENNReal.ofReal (A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N)))) :
    GoodCubeEstimate d p :=
  goodCubeEstimate_of_preGoodTail (preGoodTail_of_le_pow_mul_exp hA hκ h)

/-- **The good-cube estimate from an exponential tail for pre-good cubes.** If for some `A > 0`
and `N₀ ∈ ℕ` every cube of size `N ≥ N₀` fails to be pre-good with probability at most
`A exp(-N / A)`, uniformly in its center, then `GoodCubeEstimate d p` holds. -/
theorem goodCubeEstimate_of_le_exp {p : unitInterval} {A : ℝ} (hA : 0 < A) {N₀ : ℕ}
    (h : ∀ (z : Site d) (N : ℕ), N₀ ≤ N →
      percolation d p {ω | ¬ IsPreGoodCube ω z N} ≤
        ENNReal.ofReal (A * Real.exp (-(N : ℝ) / A))) :
    GoodCubeEstimate d p := by
  refine goodCubeEstimate_of_le_pow_mul_exp (k := 0) (N₀ := N₀) hA.le (one_div_pos.2 hA)
    fun z N hN => ?_
  have e : -(1 / A * (N : ℝ)) = -(N : ℝ) / A := by ring
  simpa only [pow_zero, mul_one, e] using h z N hN

end SandpileBall
