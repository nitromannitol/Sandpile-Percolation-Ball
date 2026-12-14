import SandpilePercolationBall.Percolation.CancelFiniteWalk

/-!
# The cancellation for a finite family of poles: elementary estimates

Section 5 of the proof, the end of the proof of `(cancel)`, for the phase
`2π (⟨φ, H⟩_Q + ∑_z ⟨f_z, b_z · Φ⟩)` of Section 3.3. The walk systems of the selected bits have
the coefficients `t = -1 / (1 - k) / λ`, where `k` is a diagonal entry of a kernel of the second
reference, and the endpoint factors are products `-(2π u) (λ w)` of drops `u` of potentials and
drops `w` of the phase field. This file collects the elementary real estimates on these
quantities:

* `1 / (2λ) ≤ |t| ≤ 1` when `1 / λ ≤ 1 - k ≤ 2`, and the relative error of `t` under a
  perturbation of `k` (`abs_neg_one_div_one_sub_div_bounds`,
  `abs_neg_one_div_one_sub_div_sub_le`);
* the relative error, the size and the deviation from the reference endpoint `U V` of the
  endpoint factors (`abs_neg_mul_mul_sub_le`, `abs_neg_two_pi_mul_le_kap_mul`,
  `abs_endpoint_add_sum_sub_le`, `abs_neg_two_pi_mul_mul_le`, `abs_le_of_abs_add_sub_le`);
* the persistence of the slot bounds under the rescalings `U ↦ -2π T U` and `V ↦ λ V`
  (`neg_two_pi_mul_slot_bounds`, `mul_slot_bounds`).
-/

open Finset

namespace SandpileBall

/-- If `1 / λ ≤ 1 - k ≤ 2` with `λ > 0`, then `t = -1 / (1 - k) / λ` satisfies
`1 / (2 λ) ≤ |t| ≤ 1`. -/
lemma abs_neg_one_div_one_sub_div_bounds {k lam : ℝ} (hlam : 0 < lam)
    (hlo : 1 / lam ≤ 1 + -1 * k) (hhi : 1 + -1 * k ≤ 2) :
    1 / (2 * lam) ≤ |-1 / (1 + -1 * k) / lam| ∧ |-1 / (1 + -1 * k) / lam| ≤ 1 := by
  have hD : 0 < 1 + -1 * k := lt_of_lt_of_le (by positivity) hlo
  have habs : |-1 / (1 + -1 * k) / lam| = 1 / ((1 + -1 * k) * lam) := by
    rw [abs_div, abs_div, abs_neg, abs_one, abs_of_pos hD, abs_of_pos hlam, div_div]
  rw [habs]
  constructor
  · exact one_div_le_one_div_of_le (mul_pos hD hlam) (mul_le_mul_of_nonneg_right hhi hlam.le)
  · rw [div_le_one (mul_pos hD hlam)]
    exact (div_le_iff₀ hlam).1 hlo

/-- **Relative error of the walk coefficient.** If `1 / λ ≤ 1 - k_D`, `1 - k > 0`,
`|k_D - k| ≤ e` and `λ e ≤ εr`, then `t_D = -1 / (1 - k_D) / λ` and `t = -1 / (1 - k) / λ` satisfy
`|t_D - t| ≤ εr |t|`. -/
lemma abs_neg_one_div_one_sub_div_sub_le {k kD lam e εr : ℝ} (hlam : 0 < lam)
    (hD : 1 / lam ≤ 1 + -1 * kD) (hk : 0 < 1 + -1 * k) (he : |kD - k| ≤ e)
    (hεr : lam * e ≤ εr) :
    |-1 / (1 + -1 * kD) / lam - -1 / (1 + -1 * k) / lam| ≤ εr * |-1 / (1 + -1 * k) / lam| := by
  have hD0 : 0 < 1 + -1 * kD := lt_of_lt_of_le (by positivity) hD
  have heq : -1 / (1 + -1 * kD) / lam - -1 / (1 + -1 * k) / lam =
      -1 / (1 + -1 * k) / lam * ((kD - k) / (1 + -1 * kD)) := by
    rw [show kD - k = (1 + -1 * k) - (1 + -1 * kD) by ring]
    generalize 1 + -1 * kD = D at hD0 ⊢
    generalize 1 + -1 * k = D' at hk ⊢
    have := hD0.ne'
    have := hk.ne'
    have := hlam.ne'
    field_simp
    ring
  rw [heq, abs_mul, mul_comm εr]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have h1 : 1 ≤ lam * (1 + -1 * kD) := by
    have := (div_le_iff₀ hlam).1 hD
    linarith [mul_comm lam (1 + -1 * kD)]
  calc |kD - k| ≤ e := he
    _ ≤ e * (lam * (1 + -1 * kD)) := le_mul_of_one_le_right he0 h1
    _ = lam * e * (1 + -1 * kD) := by ring
    _ ≤ εr * (1 + -1 * kD) := mul_le_mul_of_nonneg_right hεr hD0.le

/-- **Relative error of an endpoint factor.** If `|u_D - u| ≤ εr |u|`, then
`|-(c u_D) w - (-(c u) w)| ≤ εr |-(c u) w|`. -/
lemma abs_neg_mul_mul_sub_le {c₁ u uD w εr : ℝ} (h : |uD - u| ≤ εr * |u|) :
    |-(c₁ * uD) * w - -(c₁ * u) * w| ≤ εr * |-(c₁ * u) * w| := by
  calc |-(c₁ * uD) * w - -(c₁ * u) * w| = |-(c₁ * w)| * |uD - u| := by
        rw [← abs_mul]
        ring_nf
    _ ≤ |-(c₁ * w)| * (εr * |u|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = εr * |-(c₁ * u) * w| := by
        rw [show -(c₁ * u) * w = -(c₁ * w) * u by ring, abs_mul]
        ring

/-- **The size of the endpoint factor of `H`.** If `|w| ≤ κ T c / 2` and `c / 2 ≤ |z|`, then
`|-(2π u) (λ w)| ≤ κ |-(2π T u) (λ z)|`. -/
lemma abs_neg_two_pi_mul_le_kap_mul {u w zz T c lam kap : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hkap : 0 ≤ kap) (hw : |w| ≤ kap * T * (c / 2)) (hz : c / 2 ≤ |zz|) :
    |-(2 * Real.pi * u) * (lam * w)| ≤ kap * |-(2 * Real.pi * T * u) * (lam * zz)| := by
  have hπ := Real.pi_pos
  have e₁ : |-(2 * Real.pi * u) * (lam * w)| = 2 * Real.pi * lam * (|u| * |w|) := by
    simp only [abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos hπ, abs_two]
    ring
  have e₂ : |-(2 * Real.pi * T * u) * (lam * zz)| = 2 * Real.pi * lam * T * (|u| * |zz|) := by
    simp only [abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos hπ, abs_two, abs_of_pos hT]
    ring
  rw [e₁, e₂]
  have h1 : kap * T * (c / 2) ≤ kap * T * |zz| := mul_le_mul_of_nonneg_left hz (by positivity)
  have h2 : |u| * |w| ≤ |u| * (kap * T * |zz|) :=
    mul_le_mul_of_nonneg_left (hw.trans h1) (abs_nonneg _)
  calc 2 * Real.pi * lam * (|u| * |w|) ≤ 2 * Real.pi * lam * (|u| * (kap * T * |zz|)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = kap * (2 * Real.pi * lam * T * (|u| * |zz|)) := by ring

/-- **The deviation from the reference endpoint.** Let `∑_z u_z = u`, `T z = b + h`,
`|w - h| ≤ η₁ T c / 2`, `∑_z |u_z| ≤ 2 M_Z`, `|b_z - b| ≤ 2 M_b` and `4 M_Z M_b ≤ η₂ T m c / 2`,
with `m ≤ |u|` and `0 ≤ c / 2 ≤ |z|`. Then the endpoint factors `F = -(2π u) (λ w)`,
`G = ∑_z -(2π u_z) (λ b_z)` and `E = -(2π T u) (λ z)` satisfy `|F + G - E| ≤ (η₁ + η₂) |E|`. -/
lemma abs_endpoint_add_sum_sub_le {β : Type*} (Zs : Finset β)
    {u w zz T hx bx lam c m η₁ η₂ MZ Mb : ℝ} {uz bz : β → ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hsum : ∑ z ∈ Zs, uz z = u) (hTz : T * zz = bx + hx)
    (hw : |w - hx| ≤ η₁ * T * (c / 2)) (huz : ∑ z ∈ Zs, |uz z| ≤ 2 * MZ)
    (hbz : ∀ z ∈ Zs, |bz z - bx| ≤ 2 * Mb) (hMZb : 4 * MZ * Mb ≤ η₂ * T * m * (c / 2))
    (hc : 0 ≤ c) (hu : m ≤ |u|) (hz : c / 2 ≤ |zz|) :
    |-(2 * Real.pi * u) * (lam * w) + ∑ z ∈ Zs, -(2 * Real.pi * uz z) * (lam * bz z) -
        -(2 * Real.pi * T * u) * (lam * zz)| ≤
      (η₁ + η₂) * |-(2 * Real.pi * T * u) * (lam * zz)| := by
  have hπ := Real.pi_pos
  have hid : -(2 * Real.pi * u) * (lam * w) + ∑ z ∈ Zs, -(2 * Real.pi * uz z) * (lam * bz z) -
      -(2 * Real.pi * T * u) * (lam * zz) =
      -(2 * Real.pi * lam) * (u * (w - hx) + ∑ z ∈ Zs, uz z * (bz z - bx)) := by
    have e1 : ∑ z ∈ Zs, -(2 * Real.pi * uz z) * (lam * bz z) =
        -(2 * Real.pi * lam) * ∑ z ∈ Zs, uz z * bz z := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    have e2 : ∑ z ∈ Zs, uz z * (bz z - bx) = ∑ z ∈ Zs, uz z * bz z - u * bx := by
      rw [← hsum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [e1, e2]
    linear_combination (2 * Real.pi * lam * u) * hTz
  have hE : |-(2 * Real.pi * T * u) * (lam * zz)| = 2 * Real.pi * lam * (T * (|u| * |zz|)) := by
    simp only [abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos hπ, abs_two, abs_of_pos hT]
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * lam), hE]
  have h1 : |u * (w - hx)| ≤ η₁ * (T * (|u| * |zz|)) := by
    rw [abs_mul]
    calc |u| * |w - hx| ≤ |u| * (η₁ * T * |zz|) :=
          mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
            (abs_nonneg _)
      _ = η₁ * (T * (|u| * |zz|)) := by ring
  have h2 : |∑ z ∈ Zs, uz z * (bz z - bx)| ≤ η₂ * (T * (|u| * |zz|)) := by
    rcases Zs.eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
    · rw [h, sum_empty, abs_zero]
      positivity
    have hMb : 0 ≤ Mb := by linarith [(abs_nonneg _).trans (hbz z₀ hz₀)]
    have hmc : m * (c / 2) ≤ |u| * |zz| := mul_le_mul hu hz (by positivity) (abs_nonneg _)
    calc |∑ z ∈ Zs, uz z * (bz z - bx)| ≤ ∑ z ∈ Zs, |uz z| * (2 * Mb) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbz z hz) (abs_nonneg _)
      _ = (∑ z ∈ Zs, |uz z|) * (2 * Mb) := by rw [sum_mul]
      _ ≤ 2 * MZ * (2 * Mb) := mul_le_mul_of_nonneg_right huz (by linarith)
      _ = 4 * MZ * Mb := by ring
      _ ≤ η₂ * T * m * (c / 2) := hMZb
      _ = η₂ * T * (m * (c / 2)) := by ring
      _ ≤ η₂ * T * (|u| * |zz|) := mul_le_mul_of_nonneg_left hmc (by positivity)
      _ = η₂ * (T * (|u| * |zz|)) := by ring
  calc 2 * Real.pi * lam * |u * (w - hx) + ∑ z ∈ Zs, uz z * (bz z - bx)| ≤
        2 * Real.pi * lam * (η₁ * (T * (|u| * |zz|)) + η₂ * (T * (|u| * |zz|))) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = (η₁ + η₂) * (2 * Real.pi * lam * (T * (|u| * |zz|))) := by ring

/-- If `|u| ≤ A` and `|w| ≤ W` with `λ ≥ 0`, then `|-(2π u) (λ w)| ≤ 2π λ A W`. -/
lemma abs_neg_two_pi_mul_mul_le {uD w lam A W : ℝ} (hlam : 0 ≤ lam) (hu : |uD| ≤ A)
    (hw : |w| ≤ W) : |-(2 * Real.pi * uD) * (lam * w)| ≤ 2 * Real.pi * lam * A * W := by
  have hπ := Real.pi_pos
  have e : |-(2 * Real.pi * uD) * (lam * w)| = 2 * Real.pi * lam * (|uD| * |w|) := by
    simp only [abs_mul, abs_neg, abs_of_nonneg hlam, abs_of_pos hπ, abs_two]
    ring
  rw [e, mul_assoc (2 * Real.pi * lam) A]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu hw (abs_nonneg _) ((abs_nonneg _).trans hu))
    (by positivity)

/-- If `|f| ≤ κ |e|`, `|f + g - e| ≤ η |e|` and `|e| ≤ M` with `κ, η ≥ 0`, then
`|g| ≤ (1 + κ + η) M`. -/
lemma abs_le_of_abs_add_sub_le {e f g kap η ME : ℝ} (hkap : 0 ≤ kap) (hη : 0 ≤ η)
    (hf : |f| ≤ kap * |e|) (hg : |f + g - e| ≤ η * |e|) (he : |e| ≤ ME) :
    |g| ≤ (1 + kap + η) * ME := by
  obtain ⟨h1, h2⟩ := abs_le.1 hf
  obtain ⟨h3, h4⟩ := abs_le.1 hg
  have h7 := neg_abs_le e
  have h8 := le_abs_self e
  have hE : (1 + kap + η) * |e| ≤ (1 + kap + η) * ME :=
    mul_le_mul_of_nonneg_left he (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- **The rescaled drops `-2π T U`.** If `U` has constant signs on the blocks and
`m ≤ |U| ≤ M`, then `-2π T U` (with `T > 0`) has constant signs on the blocks and
`2π T m ≤ |-2π T U| ≤ 2π T M`. -/
lemma neg_two_pi_mul_slot_bounds {β γ : Type*} {U₂ : β × γ → ℝ} {T m M : ℝ} (hT : 0 < T)
    (hsg : ∀ b, (∀ c, 0 ≤ U₂ (b, c)) ∨ ∀ c, U₂ (b, c) ≤ 0) (hlo : ∀ i, m ≤ |U₂ i|)
    (hhi : ∀ i, |U₂ i| ≤ M) :
    (∀ b, (∀ c, 0 ≤ -(2 * Real.pi * T * U₂ (b, c))) ∨ ∀ c, -(2 * Real.pi * T * U₂ (b, c)) ≤ 0) ∧
      (∀ i, 2 * Real.pi * T * m ≤ |-(2 * Real.pi * T * U₂ i)|) ∧
      ∀ i, |-(2 * Real.pi * T * U₂ i)| ≤ 2 * Real.pi * T * M := by
  have h2πT : 0 < 2 * Real.pi * T := by positivity
  have habs : ∀ i, |-(2 * Real.pi * T * U₂ i)| = 2 * Real.pi * T * |U₂ i| := fun i => by
    rw [abs_neg, abs_mul, abs_of_pos h2πT]
  refine ⟨fun b => ?_, fun i => ?_, fun i => ?_⟩
  · rcases hsg b with h | h
    · exact Or.inr fun c => neg_nonpos.2 (mul_nonneg h2πT.le (h c))
    · exact Or.inl fun c => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h2πT.le (h c))
  · rw [habs]
    exact mul_le_mul_of_nonneg_left (hlo i) h2πT.le
  · rw [habs]
    exact mul_le_mul_of_nonneg_left (hhi i) h2πT.le

/-- **The rescaled drops `λ V`.** If `V` has constant signs on the blocks and `m ≤ |V| ≤ M`,
then `λ V` (with `λ > 0`) has constant signs on the blocks and `λ m ≤ |λ V| ≤ λ M`. -/
lemma mul_slot_bounds {β γ : Type*} {V : β × γ → ℝ} {lam m M : ℝ} (hlam : 0 < lam)
    (hsg : ∀ b, (∀ c, 0 ≤ V (b, c)) ∨ ∀ c, V (b, c) ≤ 0) (hlo : ∀ i, m ≤ |V i|)
    (hhi : ∀ i, |V i| ≤ M) :
    (∀ b, (∀ c, 0 ≤ lam * V (b, c)) ∨ ∀ c, lam * V (b, c) ≤ 0) ∧
      (∀ i, lam * m ≤ |lam * V i|) ∧ ∀ i, |lam * V i| ≤ lam * M := by
  refine ⟨fun b => ?_, fun i => ?_, fun i => ?_⟩
  · rcases hsg b with h | h
    · exact Or.inl fun c => mul_nonneg hlam.le (h c)
    · exact Or.inr fun c => mul_nonpos_of_nonneg_of_nonpos hlam.le (h c)
  · rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hlo i) hlam.le
  · rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hhi i) hlam.le

end SandpileBall
