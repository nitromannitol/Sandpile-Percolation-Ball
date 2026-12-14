import SandpilePercolationBall.Lifts.LiftBallSup

/-!
# The test norm of a charge

For the detection of charges, a charge `f` is measured by its pairings with harmonic functions:
the test norm at radius `R` about `c` is
`M_R(f) = sup {|∑_{x ∈ V ∩ B_R(c)} f(x) h(x)| : h harmonic on V ∩ B_R(c), |h| ≤ 1 there}`.
Then `|⟨f, h⟩| ≤ M_R(f) sup |h|` for every `h` harmonic on `V ∩ B_R(c)`.

## Main definitions

* `testSet ω c R`: the test functions.
* `testNorm ω c R f`: the test norm `M_R(f)`.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### The test norm -/

section Test

/-- The functions harmonic on `V ∩ B_R(c)` with `|h| ≤ 1` there. Their values elsewhere are
arbitrary. -/
def testSet (ω : Config d) (c : Site d) (R : ℝ) : Set (Site d → ℝ) :=
  {h | (∀ x ∈ clusterBall ω c R, laplacian ω h x = 0) ∧ ballSup ω c R h ≤ 1}

/-- **The test norm** `M_R(f) = sup |∑_{x ∈ V ∩ B_R(c)} f(x) h(x)|` over `h ∈ testSet ω c R`. -/
noncomputable def testNorm (ω : Config d) (c : Site d) (R : ℝ) (f : Site d → ℝ) : ℝ :=
  ⨆ h : testSet ω c R, |∑ x ∈ clusterBall ω c R, f x * (h : Site d → ℝ) x|

variable {ω : Config d} {c : Site d} {R : ℝ} {f : Site d → ℝ}

theorem zero_mem_testSet : (0 : Site d → ℝ) ∈ testSet ω c R :=
  ⟨fun x _ => laplacian_const ω (0 : ℝ) x, by rw [ballSup_zero]; exact zero_le_one⟩

theorem abs_sum_mul_le_of_mem_testSet {h : Site d → ℝ} (hh : h ∈ testSet ω c R) :
    |∑ x ∈ clusterBall ω c R, f x * h x| ≤ ∑ x ∈ clusterBall ω c R, |f x| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  calc |f x| * |h x| ≤ |f x| * 1 :=
        mul_le_mul_of_nonneg_left ((abs_le_ballSup hx).trans hh.2) (abs_nonneg _)
    _ = |f x| := mul_one _

theorem bddAbove_range_abs_sum_mul :
    BddAbove (Set.range fun h : testSet ω c R =>
      |∑ x ∈ clusterBall ω c R, f x * (h : Site d → ℝ) x|) :=
  ⟨∑ x ∈ clusterBall ω c R, |f x|, by
    rintro _ ⟨h, rfl⟩
    exact abs_sum_mul_le_of_mem_testSet h.2⟩

theorem le_testNorm {h : Site d → ℝ} (hh : h ∈ testSet ω c R) :
    |∑ x ∈ clusterBall ω c R, f x * h x| ≤ testNorm ω c R f :=
  le_ciSup bddAbove_range_abs_sum_mul (⟨h, hh⟩ : testSet ω c R)

theorem testNorm_nonneg : 0 ≤ testNorm ω c R f :=
  (abs_nonneg _).trans (le_testNorm (f := f) zero_mem_testSet)

theorem testNorm_le_sum_abs : testNorm ω c R f ≤ ∑ x ∈ clusterBall ω c R, |f x| := by
  have : Nonempty (testSet ω c R) := ⟨⟨0, zero_mem_testSet⟩⟩
  exact ciSup_le fun h => abs_sum_mul_le_of_mem_testSet h.2

theorem testNorm_add_le (f f' : Site d → ℝ) :
    testNorm ω c R (f + f') ≤ testNorm ω c R f + testNorm ω c R f' := by
  have : Nonempty (testSet ω c R) := ⟨⟨0, zero_mem_testSet⟩⟩
  refine ciSup_le fun h => ?_
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (le_testNorm h.2) (le_testNorm h.2))

/-- For `h` harmonic on `V ∩ B_R(c)`,
`|∑_{x ∈ V ∩ B_R(c)} f(x) h(x)| ≤ M_R(f) sup |h|`. -/
theorem abs_sum_mul_le_testNorm_mul {h : Site d → ℝ}
    (hh : ∀ x ∈ clusterBall ω c R, laplacian ω h x = 0) :
    |∑ x ∈ clusterBall ω c R, f x * h x| ≤ testNorm ω c R f * ballSup ω c R h := by
  rcases (ballSup_nonneg : 0 ≤ ballSup ω c R h).eq_or_lt with hN | hN
  · have h0 : ∀ x ∈ clusterBall ω c R, h x = 0 := fun x hx =>
      abs_nonpos_iff.1 ((abs_le_ballSup hx).trans hN.symm.le)
    rw [← hN, mul_zero, sum_eq_zero fun x hx => by rw [h0 x hx, mul_zero], abs_zero]
  · set N := ballSup ω c R h
    have hmem : N⁻¹ • h ∈ testSet ω c R := by
      refine ⟨fun x hx => ?_, ?_⟩
      · change laplacian ω (fun y => N⁻¹ • h y) x = 0
        rw [laplacian_smul_apply, hh x hx, smul_zero]
      · rw [ballSup_smul, abs_inv, abs_of_pos hN, inv_mul_cancel₀ hN.ne']
    have h₁ := le_testNorm (f := f) hmem
    have h₂ : ∑ x ∈ clusterBall ω c R, f x * (N⁻¹ • h) x =
        N⁻¹ * ∑ x ∈ clusterBall ω c R, f x * h x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [h₂, abs_mul, abs_inv, abs_of_pos hN, inv_mul_le_iff₀ hN] at h₁
    linarith

/-- A charge vanishing outside `S ⊆ V ∩ B_R(c)` pairs with `h` over `S` as over `V ∩ B_R(c)`. -/
theorem sum_mul_eq_sum_clusterBall {S : Finset (Site d)} (hS : S ⊆ clusterBall ω c R)
    (hf : ∀ y, y ∉ S → f y = 0) (h : Site d → ℝ) :
    ∑ y ∈ S, f y * h y = ∑ y ∈ clusterBall ω c R, f y * h y :=
  sum_subset hS fun y _ hy => by rw [hf y hy, zero_mul]

/-- For a charge vanishing outside `S ⊆ V ∩ B_R(c)` and `h` harmonic on `V ∩ B_R(c)`,
`|∑_{y ∈ S} f(y) h(y)| ≤ M_R(f) sup |h|`. -/
theorem abs_sum_mul_le_testNorm_mul_of_subset {S : Finset (Site d)}
    (hS : S ⊆ clusterBall ω c R) (hf : ∀ y, y ∉ S → f y = 0) {h : Site d → ℝ}
    (hh : ∀ x ∈ clusterBall ω c R, laplacian ω h x = 0) :
    |∑ y ∈ S, f y * h y| ≤ testNorm ω c R f * ballSup ω c R h := by
  rw [sum_mul_eq_sum_clusterBall hS hf]
  exact abs_sum_mul_le_testNorm_mul hh

end Test

end SandpileBall
