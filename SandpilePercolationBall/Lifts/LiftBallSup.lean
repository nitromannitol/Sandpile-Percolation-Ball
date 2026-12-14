import SandpilePercolationBall.Lifts.Energy

/-!
# Suprema over balls of the infinite cluster

Section 2.1 of the proof (harmonic polynomials from the Green estimate) measures functions on the
infinite cluster `V` at a fixed center `z` by `N_s(h) = sup_{V ∩ B_s(z)} |h|`. This file defines
`N_s` (`ballSup`) and its elementary properties: it is a seminorm in `h`, nondecreasing in `s`,
and only depends on the values of `h` on `V ∩ B_s(z)`.

It also records that the Laplacian of the open bonds commutes with pointwise limits
(`tendsto_laplacian`), so that a pointwise limit of functions which are eventually harmonic at a
site is harmonic there (`laplacian_eq_zero_of_tendsto`).

## Main definitions

* `ballSup ω z s h`: the supremum `N_s(h)` of `|h|` over `V ∩ B_s(z)`, and `0` if this set is
  empty.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {z x : Site d} {r s M : ℝ} {h h' h'' : Site d → ℝ}

/-- `N_s(h) = sup_{V ∩ B_s(z)} |h|`: the largest value of `|h|` at the sites of the infinite
cluster within distance `s` of `z`, and `0` if there are no such sites. -/
noncomputable def ballSup (ω : Config d) (z : Site d) (s : ℝ) (h : Site d → ℝ) : ℝ :=
  ((clusterBall ω z s).sup fun x => ‖h x‖₊ : NNReal)

theorem ballSup_nonneg : 0 ≤ ballSup ω z s h :=
  NNReal.coe_nonneg _

theorem abs_le_ballSup (hx : x ∈ clusterBall ω z s) : |h x| ≤ ballSup ω z s h := by
  have h₁ : ‖h x‖₊ ≤ (clusterBall ω z s).sup fun x => ‖h x‖₊ :=
    Finset.le_sup (f := fun x => ‖h x‖₊) hx
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs] at h₁
  exact h₁

theorem ballSup_le (hM : 0 ≤ M) (hh : ∀ x ∈ clusterBall ω z s, |h x| ≤ M) :
    ballSup ω z s h ≤ M := by
  have h₁ : ((clusterBall ω z s).sup fun x => ‖h x‖₊) ≤ M.toNNReal :=
    Finset.sup_le fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ hM]
      exact hh x hx
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hM] at h₁
  exact h₁

theorem ballSup_le_iff (hM : 0 ≤ M) :
    ballSup ω z s h ≤ M ↔ ∀ x ∈ clusterBall ω z s, |h x| ≤ M :=
  ⟨fun hle _ hx => (abs_le_ballSup hx).trans hle, ballSup_le hM⟩

/-- `N_s` is nondecreasing in the radius. -/
theorem ballSup_mono (hrs : r ≤ s) : ballSup ω z r h ≤ ballSup ω z s h :=
  ballSup_le ballSup_nonneg fun _ hx => abs_le_ballSup (clusterBall_mono z hrs hx)

/-- `N_s(h)` only depends on the values of `h` on `V ∩ B_s(z)`. -/
theorem ballSup_congr (hh : ∀ x ∈ clusterBall ω z s, h x = h' x) :
    ballSup ω z s h = ballSup ω z s h' :=
  le_antisymm (ballSup_le ballSup_nonneg fun x hx => hh x hx ▸ abs_le_ballSup hx)
    (ballSup_le ballSup_nonneg fun x hx => (hh x hx).symm ▸ abs_le_ballSup hx)

@[simp]
theorem ballSup_zero : ballSup ω z s 0 = 0 :=
  le_antisymm (ballSup_le le_rfl fun _ _ => by simp) ballSup_nonneg

theorem ballSup_add_le : ballSup ω z s (h + h') ≤ ballSup ω z s h + ballSup ω z s h' :=
  ballSup_le (add_nonneg ballSup_nonneg ballSup_nonneg) fun _ hx =>
    (abs_add_le _ _).trans (add_le_add (abs_le_ballSup hx) (abs_le_ballSup hx))

theorem ballSup_sub_le : ballSup ω z s (h - h') ≤ ballSup ω z s h + ballSup ω z s h' :=
  ballSup_le (add_nonneg ballSup_nonneg ballSup_nonneg) fun _ hx =>
    (abs_sub _ _).trans (add_le_add (abs_le_ballSup hx) (abs_le_ballSup hx))

theorem ballSup_smul (c : ℝ) : ballSup ω z s (c • h) = |c| * ballSup ω z s h := by
  refine le_antisymm (ballSup_le (mul_nonneg (abs_nonneg c) ballSup_nonneg) fun x hx => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_ballSup hx) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [← le_div_iff₀' (abs_pos.2 hc)]
      refine ballSup_le (div_nonneg ballSup_nonneg (abs_nonneg c)) fun x hx => ?_
      rw [le_div_iff₀' (abs_pos.2 hc), ← abs_mul]
      exact abs_le_ballSup (h := c • h) hx

@[simp]
theorem ballSup_neg : ballSup ω z s (-h) = ballSup ω z s h := by
  simpa using ballSup_smul (ω := ω) (z := z) (s := s) (h := h) (-1)

theorem ballSup_sub_comm : ballSup ω z s (h - h') = ballSup ω z s (h' - h) := by
  rw [← neg_sub, ballSup_neg]

/-- The triangle inequality for `N_s`. -/
theorem ballSup_sub_le_add : ballSup ω z s (h - h'') ≤ ballSup ω z s (h - h') +
    ballSup ω z s (h' - h'') := by
  have : h - h'' = (h - h') + (h' - h'') := by abel
  rw [this]
  exact ballSup_add_le

theorem ballSup_le_add_sub : ballSup ω z s h ≤ ballSup ω z s h' + ballSup ω z s (h - h') := by
  have : h = h' + (h - h') := by abel
  conv_lhs => rw [this]
  exact ballSup_add_le

theorem ballSup_sum_le {ι : Type*} (t : Finset ι) (f : ι → Site d → ℝ) :
    ballSup ω z s (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ballSup ω z s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ballSup_add_le.trans (add_le_add le_rfl ih)

/-! ### Pointwise limits of harmonic functions -/

/-- The Laplacian of the open bonds commutes with pointwise limits. -/
theorem tendsto_laplacian {ι : Type*} {l : Filter ι} {u : ι → Site d → ℝ} {f : Site d → ℝ}
    (hu : ∀ y, Tendsto (fun n => u n y) l (𝓝 (f y))) (x : Site d) :
    Tendsto (fun n => laplacian ω (u n) x) l (𝓝 (laplacian ω f x)) := by
  unfold laplacian
  refine tendsto_finsetSum _ fun i _ => Tendsto.add ?_ ?_
  · by_cases hb : ω (x, i) = true
    · simpa only [hb, ↓reduceIte] using (hu x).sub (hu (x + unitVec i))
    · simpa only [hb, ↓reduceIte, Bool.false_eq_true] using tendsto_const_nhds
  · by_cases hb : ω (x - unitVec i, i) = true
    · simpa only [hb, ↓reduceIte] using (hu x).sub (hu (x - unitVec i))
    · simpa only [hb, ↓reduceIte, Bool.false_eq_true] using tendsto_const_nhds

/-- A pointwise limit of functions which are eventually harmonic at `x` is harmonic at `x`. -/
theorem laplacian_eq_zero_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Site d → ℝ}
    {f : Site d → ℝ} (hu : ∀ y, Tendsto (fun n => u n y) l (𝓝 (f y)))
    (hx : ∀ᶠ n in l, laplacian ω (u n) x = 0) : laplacian ω f x = 0 :=
  tendsto_nhds_unique (tendsto_laplacian hu x)
    (tendsto_const_nhds.congr' (hx.mono fun _ hn => hn.symm))

end SandpileBall
