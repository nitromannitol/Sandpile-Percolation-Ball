import SandpilePercolationBall.Lifts.LiftBallSup

/-!
# Iteration of the approximation step

Section 2.1 of the proof (harmonic polynomials from the Green estimate) approximates functions
harmonic on the infinite cluster `V` by elements of a space `S` of harmonic functions, scale by
scale. With `N_s(h) = sup_{V ∩ B_s(z)} |h|` (`ballSup`), the *approximation step* at scale `s`
provides, for every `h` harmonic on `V ∩ B_s(z)`, some `Q ∈ S` with

* `N_{ζ s}(h - Q) ≤ ζ^κ N_s(h)` (gain of the factor `ζ^κ` on the smaller ball),
* `N_s(Q) ≤ C_q N_s(h)` (control of the approximant),

where `0 < ζ < 1` and `κ ≥ 0`. If moreover `S` has polynomial growth of degree `j` in the sense
of the doubling bound `N_r(Q) ≤ C_d (r / t)^j N_t(Q)` for `T₀ ≤ t ≤ r`, and the gain beats the
growth, `C_d ζ^{κ - j} ≤ 1 / 2`, then iterating the step down the scales `s, ζ s, ζ² s, …`
gives a single `Q ∈ S` approximating `h` at all scales between `T₀` and `s`:
`N_r(h - Q) ≤ ζ^{-κ} (1 + 3 C_q) (r / s)^κ N_s(h)` for `T₀ ≤ r ≤ s`, with
`N_s(Q) ≤ 2 C_q N_s(h)`.

The proof is an induction on the number of steps `n`, for the scales `T₀ ≤ s < T₀ ζ^{-n}`. At a
scale `s` with `ζ s < T₀` one takes `Q = 0`. Otherwise one applies the step at `s`, giving
`Q₀`, then the induction hypothesis at `ζ s` to the harmonic function `h - Q₀`, giving `Q'`, and
takes `Q = Q₀ + Q'`. The doubling bound transports the control of `Q'` from `B_{ζ s}(z)` to
`B_s(z)`, at the cost of `C_d ζ^{-j}`, which the gain `ζ^κ` compensates.

## Main results

* `exists_ballSup_sub_le_of_step`: the iteration of the approximation step.
-/

namespace SandpileBall

variable {j : ℕ} {ζ κ Cq Cd : ℝ}

/-! ### Scalar inequalities -/

/-- If `ζ ≤ x`, then `ζ^{-κ} x^κ ≥ 1`. -/
private lemma one_le_rpow_neg_mul_rpow {x : ℝ} (hζ0 : 0 < ζ) (hκ : 0 ≤ κ) (hx : ζ ≤ x) :
    1 ≤ ζ ^ (-κ) * x ^ κ := by
  have h₁ : ζ ^ (-κ) * ζ ^ κ = 1 := by
    rw [Real.rpow_neg hζ0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hζ0 κ).ne']
  rw [← h₁]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hζ0.le hx hκ)
    (Real.rpow_pos_of_pos hζ0 _).le

/-- A bound by `(1 + 3 C_q) N` implies the bound `ζ^{-κ} (1 + 3 C_q) x^κ N` when `ζ ≤ x`. -/
private lemma le_rpow_neg_mul_mul_rpow_mul {x M N : ℝ} (hζ0 : 0 < ζ) (hκ : 0 ≤ κ) (hCq : 0 ≤ Cq)
    (hN : 0 ≤ N) (hx : ζ ≤ x) (hM : M ≤ (1 + 3 * Cq) * N) :
    M ≤ ζ ^ (-κ) * (1 + 3 * Cq) * x ^ κ * N := by
  calc M ≤ 1 * ((1 + 3 * Cq) * N) := by rw [one_mul]; exact hM
    _ ≤ (ζ ^ (-κ) * x ^ κ) * ((1 + 3 * Cq) * N) :=
        mul_le_mul_of_nonneg_right (one_le_rpow_neg_mul_rpow hζ0 hκ hx) (by positivity)
    _ = ζ ^ (-κ) * (1 + 3 * Cq) * x ^ κ * N := by ring

/-- Change of the reference scale from `ζ s` to `s`: `(r / (ζ s))^κ ζ^κ = (r / s)^κ`. -/
private lemma div_mul_rpow_mul_rpow {r s : ℝ} (hζ0 : 0 < ζ) (hs : 0 < s) (hr : 0 ≤ r) :
    (r / (ζ * s)) ^ κ * ζ ^ κ = (r / s) ^ κ := by
  rw [← Real.mul_rpow (div_nonneg hr (mul_pos hζ0 hs).le) hζ0.le]
  congr 1
  field_simp

/-- The gain `ζ^κ` compensates the growth `C_d ζ^{-j}`:
`C_d ζ^{-j} (2 C_q ζ^κ N) ≤ C_q N` when `C_d ζ^{κ - j} ≤ 1 / 2`. -/
private lemma mul_inv_pow_mul_le {N : ℝ} (hζ0 : 0 < ζ) (hCq : 0 ≤ Cq) (hN : 0 ≤ N)
    (hsmall : Cd * ζ ^ (κ - j) ≤ 1 / 2) :
    Cd * ζ⁻¹ ^ j * (2 * Cq * (ζ ^ κ * N)) ≤ Cq * N := by
  have h₁ : ζ⁻¹ ^ j * ζ ^ κ = ζ ^ (κ - j) := by
    rw [← Real.rpow_natCast, Real.inv_rpow hζ0.le, ← Real.rpow_neg hζ0.le, ← Real.rpow_add hζ0,
      neg_add_eq_sub]
  calc Cd * ζ⁻¹ ^ j * (2 * Cq * (ζ ^ κ * N)) = Cd * (ζ⁻¹ ^ j * ζ ^ κ) * (2 * Cq * N) := by ring
    _ = Cd * ζ ^ (κ - j) * (2 * Cq * N) := by rw [h₁]
    _ ≤ 1 / 2 * (2 * Cq * N) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = Cq * N := by ring

/-- For `r ≤ s`, `(r / (ζ s))^j ≤ ζ^{-j}`. -/
private lemma div_mul_pow_le_inv_pow {r s : ℝ} (hζ0 : 0 < ζ) (hs : 0 < s) (hr : 0 ≤ r)
    (hrs : r ≤ s) : (r / (ζ * s)) ^ j ≤ ζ⁻¹ ^ j := by
  refine pow_le_pow_left₀ (div_nonneg hr (mul_pos hζ0 hs).le) ?_ j
  rw [div_le_iff₀ (mul_pos hζ0 hs), inv_mul_cancel_left₀ hζ0.ne']
  exact hrs

/-! ### The iteration -/

/-- **Iteration of the approximation step.** Let `S` be a space of functions harmonic on the
infinite cluster `V`, with polynomial growth of degree `j` between the scales `T₀ ≤ t ≤ r`:
`N_r(Q) ≤ C_d (r / t)^j N_t(Q)` for `Q ∈ S`. Assume the approximation step: at every scale
`s ≥ T₀`, every `h` harmonic on `V ∩ B_s(z)` is approximated on `V ∩ B_{ζ s}(z)` by some `Q ∈ S`
up to the factor `ζ^κ`, `N_{ζ s}(h - Q) ≤ ζ^κ N_s(h)`, with `N_s(Q) ≤ C_q N_s(h)`. If
`0 < ζ < 1`, `κ ≥ 0` and `C_d ζ^{κ - j} ≤ 1 / 2`, then for every `s ≥ T₀` and every `h` harmonic
on `V ∩ B_s(z)` there is a single `Q ∈ S` with
`N_r(h - Q) ≤ ζ^{-κ} (1 + 3 C_q) (r / s)^κ N_s(h)` for all `T₀ ≤ r ≤ s`, and
`N_s(Q) ≤ 2 C_q N_s(h)`. -/
theorem exists_ballSup_sub_le_of_step {d j : ℕ} {ω : Config d} {z : Site d} {T₀ ζ κ Cq Cd : ℝ}
    (S : Submodule ℝ (Site d → ℝ))
    (hS : ∀ Q ∈ S, ∀ x ∈ infiniteCluster ω, laplacian ω Q x = 0)
    (hT₀ : 0 < T₀) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hκ : 0 ≤ κ) (hCq : 0 ≤ Cq) (hCd : 0 ≤ Cd)
    (hsmall : Cd * ζ ^ (κ - j) ≤ 1 / 2)
    (hdbl : ∀ Q ∈ S, ∀ t r, T₀ ≤ t → t ≤ r →
      ballSup ω z r Q ≤ Cd * (r / t) ^ j * ballSup ω z t Q)
    (hstep : ∀ s, T₀ ≤ s → ∀ h : Site d → ℝ, (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
      ∃ Q ∈ S, ballSup ω z (ζ * s) (h - Q) ≤ ζ ^ κ * ballSup ω z s h ∧
        ballSup ω z s Q ≤ Cq * ballSup ω z s h) :
    ∀ s, T₀ ≤ s → ∀ h : Site d → ℝ, (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
      ∃ Q ∈ S, (∀ r, T₀ ≤ r → r ≤ s →
          ballSup ω z r (h - Q) ≤ ζ ^ (-κ) * (1 + 3 * Cq) * (r / s) ^ κ * ballSup ω z s h) ∧
        ballSup ω z s Q ≤ 2 * Cq * ballSup ω z s h := by
  have hK : 0 ≤ ζ ^ (-κ) * (1 + 3 * Cq) := by positivity
  -- Induction on the number `n` of steps, for the scales `T₀ ≤ s < T₀ ζ^{-n}`.
  have key : ∀ n : ℕ, ∀ s, T₀ ≤ s → s < T₀ * ζ⁻¹ ^ n → ∀ h : Site d → ℝ,
      (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
      ∃ Q ∈ S, (∀ r, T₀ ≤ r → r ≤ s →
          ballSup ω z r (h - Q) ≤ ζ ^ (-κ) * (1 + 3 * Cq) * (r / s) ^ κ * ballSup ω z s h) ∧
        ballSup ω z s Q ≤ 2 * Cq * ballSup ω z s h := by
    intro n
    induction n with
    | zero =>
      intro s hs hsn
      rw [pow_zero, mul_one] at hsn
      exact absurd hs (not_le.2 hsn)
    | succ n ih =>
      intro s hs hsn h hh
      have hs0 : 0 < s := hT₀.trans_le hs
      have hζs : ζ * s ≤ s := mul_le_of_le_one_left hs0.le hζ1.le
      by_cases hsmall_s : ζ * s < T₀
      · -- Small scales: `Q = 0`.
        refine ⟨0, S.zero_mem, fun r hr hrs => ?_, ?_⟩
        · rw [sub_zero]
          refine le_rpow_neg_mul_mul_rpow_mul hζ0 hκ hCq ballSup_nonneg ?_ ?_
          · rw [le_div_iff₀ hs0]
            exact hsmall_s.le.trans hr
          · calc ballSup ω z r h ≤ ballSup ω z s h := ballSup_mono hrs
              _ ≤ (1 + 3 * Cq) * ballSup ω z s h :=
                le_mul_of_one_le_left ballSup_nonneg (by linarith)
        · rw [ballSup_zero]
          exact mul_nonneg (mul_nonneg zero_le_two hCq) ballSup_nonneg
      · -- Large scales: one step at `s`, then the induction hypothesis at `ζ s`.
        rw [not_lt] at hsmall_s
        have hζsn : ζ * s < T₀ * ζ⁻¹ ^ n := by
          have h₁ : ζ * s < ζ * (T₀ * ζ⁻¹ ^ n * ζ⁻¹) := by
            rw [mul_assoc T₀, ← pow_succ]
            exact mul_lt_mul_of_pos_left hsn hζ0
          rwa [mul_comm (T₀ * ζ⁻¹ ^ n) ζ⁻¹, mul_inv_cancel_left₀ hζ0.ne'] at h₁
        obtain ⟨Q₀, hQ₀S, hQ₀1, hQ₀2⟩ := hstep s hs h hh
        have hharm : ∀ x ∈ clusterBall ω z (ζ * s), laplacian ω (h - Q₀) x = 0 := by
          intro x hx
          have hxV := (mem_clusterBall.1 hx).1
          rw [show h - Q₀ = fun y => h y - Q₀ y from rfl, laplacian_sub_apply,
            hh x (clusterBall_mono z hζs hx), hS Q₀ hQ₀S x hxV, sub_zero]
        obtain ⟨Q', hQ'S, hQ'1, hQ'2⟩ := ih (ζ * s) hsmall_s hζsn (h - Q₀) hharm
        -- Control of `Q'` on the balls of radius between `ζ s` and `s`.
        have hQ' : ∀ r, ζ * s ≤ r → r ≤ s → ballSup ω z r Q' ≤ Cq * ballSup ω z s h := by
          intro r hr hrs
          calc ballSup ω z r Q' ≤ Cd * (r / (ζ * s)) ^ j * ballSup ω z (ζ * s) Q' :=
                hdbl Q' hQ'S (ζ * s) r hsmall_s hr
            _ ≤ Cd * ζ⁻¹ ^ j * (2 * Cq * (ζ ^ κ * ballSup ω z s h)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left
                  (div_mul_pow_le_inv_pow hζ0 hs0 (hT₀.le.trans (hsmall_s.trans hr)) hrs) hCd)
                  (hQ'2.trans (mul_le_mul_of_nonneg_left hQ₀1 (by positivity)))
                  ballSup_nonneg (by positivity)
            _ ≤ Cq * ballSup ω z s h := mul_inv_pow_mul_le hζ0 hCq ballSup_nonneg hsmall
        refine ⟨Q₀ + Q', S.add_mem hQ₀S hQ'S, fun r hr hrs => ?_, ?_⟩
        · rw [← sub_sub]
          by_cases hrζ : r ≤ ζ * s
          · calc ballSup ω z r (h - Q₀ - Q')
                ≤ ζ ^ (-κ) * (1 + 3 * Cq) * (r / (ζ * s)) ^ κ * ballSup ω z (ζ * s) (h - Q₀) :=
                  hQ'1 r hr hrζ
              _ ≤ ζ ^ (-κ) * (1 + 3 * Cq) * (r / (ζ * s)) ^ κ * (ζ ^ κ * ballSup ω z s h) :=
                  mul_le_mul_of_nonneg_left hQ₀1 (mul_nonneg hK
                    (Real.rpow_nonneg (div_nonneg (hT₀.le.trans hr) (by positivity)) _))
              _ = ζ ^ (-κ) * (1 + 3 * Cq) * ((r / (ζ * s)) ^ κ * ζ ^ κ) * ballSup ω z s h := by
                  ring
              _ = ζ ^ (-κ) * (1 + 3 * Cq) * (r / s) ^ κ * ballSup ω z s h := by
                  rw [div_mul_rpow_mul_rpow hζ0 hs0 (hT₀.le.trans hr)]
          · rw [not_le] at hrζ
            refine le_rpow_neg_mul_mul_rpow_mul hζ0 hκ hCq ballSup_nonneg ?_ ?_
            · rw [le_div_iff₀ hs0]
              exact hrζ.le
            · calc ballSup ω z r (h - Q₀ - Q')
                  ≤ ballSup ω z r h + ballSup ω z r Q₀ + ballSup ω z r Q' :=
                    ballSup_sub_le.trans (add_le_add_left ballSup_sub_le _)
                _ ≤ ballSup ω z s h + Cq * ballSup ω z s h + Cq * ballSup ω z s h :=
                    add_le_add (add_le_add (ballSup_mono hrs) ((ballSup_mono hrs).trans hQ₀2))
                      (hQ' r hrζ.le hrs)
                _ ≤ (1 + 3 * Cq) * ballSup ω z s h := by
                    linarith [mul_nonneg hCq (ballSup_nonneg (ω := ω) (z := z) (s := s) (h := h))]
        · calc ballSup ω z s (Q₀ + Q') ≤ ballSup ω z s Q₀ + ballSup ω z s Q' := ballSup_add_le
            _ ≤ Cq * ballSup ω z s h + Cq * ballSup ω z s h := add_le_add hQ₀2 (hQ' s hζs le_rfl)
            _ = 2 * Cq * ballSup ω z s h := by ring
  intro s hs h hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / T₀) ((one_lt_inv₀ hζ0).2 hζ1)
  exact key n s hs ((div_lt_iff₀' hT₀).1 hn) h hh

end SandpileBall
