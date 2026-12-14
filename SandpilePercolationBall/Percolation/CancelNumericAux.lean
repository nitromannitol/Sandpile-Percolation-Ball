import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SandpilePercolationBall.Probability.MixedCancellation

/-!
# Algebraic estimates for the cancellation step

This file collects the purely algebraic inequalities behind the numerical conditions of the
cancellation step (`SandpileBall.cancel_numeric`). A block has `k = n + 1` slots spaced `l` apart,
the kernel between slots of a block lies between `c₀ = c_K / (k l)^d` and `C₀ = K₁ / l^d`, the
off-diagonal row sums are at most `q`, of which at most `ε` comes from other blocks, and `M` is the
frequency scale. All the large parameters are measured against one scale `T ≥ 1` (in the
application `T = D^{1/100}`), and all the factors which grow with `k` (such as `k^k`, `A^k`,
`τ₀^{-k}`) are bounded by one quantity `W ≥ 1` (in the application `W = (A k)^k`, and `W` is a
small power of `T`). The statements are:

* `factorial_mul_pow_le_pi`: `k! C_U M C_V C₀^n ≤ π` when `C_*^{dn} k^{10 dn} M ≤ l^{dn}` and
  `C_* ≥ 1 + K₁ (1 + C_U C_V)`;
* `cancel_q_bounds`: `ε ≤ C₀` and `k C₀ ≤ 1/4`, so that `q = n C₀ + ε ≤ k C₀ ≤ 1/4`;
* `cancel_tail_le`: the tail `k C_U M C_V q^k / (1 - q)` is at most half of the lower bound
  `k! c_U M c_V τ₀^k c₀^n` on the full mixed differences;
* `cancel_delta_ge`: that lower bound is at least `c_U c_V / T`;
* `cancel_interaction_le`: the interaction exponent `8 k (2q)^{n-1} ε C_V J k C_U M` is at most
  half of `J (2 u)^n m`, where `u = p (1 - p)` and `m ≥ c₂ / T²`;
* `cancel_exponent_ge`: `J (2u)^n m / (2 ⋅ 2^n) ≥ T^{10}` when `J ≥ T^{44} / 256`;
* `le_one_sub_bernoulliCharBound`: `1 - bernoulliCharBound p (δ / 2) ≥ c₂ / T²` when
  `δ T ≥ c_U c_V`;
* `rpow_pow_mul_exp_le`: `((1 - b m)^J e^E)^{1 / 2^n} ≤ e^{-X}` when the interaction exponent
  `E` is at most `J b m / 2` and `X ≤ J b m / (2 ⋅ 2^n)`.
-/

open Real

namespace SandpileBall

/-- **The size condition.** Let `d, n ≥ 1`, `k = n + 1`, `K₁, C_U, C_V, M ≥ 0`, `l > 0` and
`C_* ≥ 1 + K₁ (1 + C_U C_V)`. If `C_*^{dn} k^{10 dn} M ≤ l^{dn}`, then
`k! C_U M C_V (K₁ / l^d)^n ≤ π`. -/
lemma factorial_mul_pow_le_pi {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {K₁ CU CV M l Cs : ℝ}
    (hK₁ : 0 ≤ K₁) (hCU : 0 ≤ CU) (hCV : 0 ≤ CV) (hM : 0 ≤ M) (hl : 0 < l)
    (hCs : 1 + K₁ * (1 + CU * CV) ≤ Cs)
    (hlo : Cs ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M ≤ l ^ (d * n)) :
    ((n + 1).factorial : ℝ) * (CU * M * CV) * (K₁ / l ^ d) ^ n ≤ π := by
  have hKCC : 0 ≤ K₁ * (CU * CV) := by positivity
  have hCs1 : 1 ≤ Cs := by linarith
  have hCs0 : 0 < Cs := by linarith
  have hfac : ((n + 1).factorial : ℝ) ≤ ((n : ℝ) + 1) ^ (10 * d * n) := by
    have h₁ : n + 1 ≤ 10 * d * n := by
      calc n + 1 ≤ 10 * n := by omega
        _ ≤ 10 * d * n := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_left n hd)
    have h₂ : (n + 1).factorial ≤ (n + 1) ^ (10 * d * n) :=
      (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_right (by omega) h₁)
    exact_mod_cast h₂
  have hratio : CU * CV * (K₁ / Cs ^ d) ^ n ≤ 1 := by
    have h₀ : 0 ≤ K₁ / Cs ^ d := by positivity
    have h₁ : K₁ / Cs ^ d ≤ K₁ / Cs :=
      div_le_div_of_nonneg_left hK₁ hCs0 (le_self_pow₀ hCs1 (by omega))
    have h₂ : K₁ / Cs ≤ 1 := (div_le_one hCs0).2 (by linarith)
    have h₃ : (K₁ / Cs ^ d) ^ n ≤ K₁ / Cs :=
      (pow_le_of_le_one h₀ (h₁.trans h₂) (by omega)).trans h₁
    calc CU * CV * (K₁ / Cs ^ d) ^ n ≤ CU * CV * (K₁ / Cs) := by gcongr
      _ = CU * CV * K₁ / Cs := by ring
      _ ≤ 1 := (div_le_one hCs0).2 (by linarith)
  rw [div_pow, ← pow_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc ((n + 1).factorial : ℝ) * (CU * M * CV) * K₁ ^ n
      ≤ ((n : ℝ) + 1) ^ (10 * d * n) * (CU * M * CV) * K₁ ^ n := by gcongr
    _ = (CU * CV * (K₁ / Cs ^ d) ^ n) * (Cs ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M) := by
        rw [div_pow, ← pow_mul]
        field_simp
    _ ≤ 1 * l ^ (d * n) := mul_le_mul hratio hlo (by positivity) zero_le_one
    _ ≤ π * l ^ (d * n) := by
        gcongr
        linarith [two_le_pi]

/-- **The row sums.** Let `d ≥ 2`, `T ≥ 1`, `k = n + 1 ≤ W ≤ T`, `T^{20} < l < T^{24}`,
`K₁ > 0`, `G ≥ 0`, `4 K₁ ≤ T` and `12^d G ≤ K₁ T`. If `ε ≤ 12^d k G / T^{52 d}`, then
`T^{40} ≤ l^d`, `ε ≤ K₁ / l^d` and `k K₁ / l^d ≤ 1/4`. -/
lemma cancel_q_bounds {d n : ℕ} (hd : 2 ≤ d) {T W K₁ G l ε : ℝ} (hT : 1 ≤ T)
    (hkW : (n : ℝ) + 1 ≤ W) (hWT : W ≤ T) (hl₁ : T ^ 20 < l) (hl₂ : l < T ^ 24)
    (hK₁ : 0 < K₁) (hG : 0 ≤ G) (hK₁T : 4 * K₁ ≤ T) (hGT : 12 ^ d * G ≤ K₁ * T)
    (hε : ε ≤ 12 ^ d * ((n : ℝ) + 1) * G / (T ^ 52) ^ d) :
    T ^ 40 ≤ l ^ d ∧ ε ≤ K₁ / l ^ d ∧ ((n : ℝ) + 1) * (K₁ / l ^ d) ≤ 1 / 4 := by
  have hT0 : 0 < T := by linarith
  have hl0 : 0 < l := (pow_pos hT0 20).trans hl₁
  have hld : l ^ d ≤ (T ^ 24) ^ d := pow_le_pow_left₀ hl0.le hl₂.le d
  have hld' : T ^ 40 ≤ l ^ d := by
    calc T ^ 40 = (T ^ 20) ^ 2 := by rw [← pow_mul]
      _ ≤ (T ^ 20) ^ d := pow_le_pow_right₀ (one_le_pow₀ hT) hd
      _ ≤ l ^ d := pow_le_pow_left₀ (by positivity) hl₁.le d
  have h28 : T ^ 2 ≤ (T ^ 28) ^ d := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hT (by omega)
  refine ⟨hld', ?_, ?_⟩
  · refine hε.trans ?_
    have h₁ : 12 ^ d * ((n : ℝ) + 1) * G ≤ K₁ * (T ^ 28) ^ d := by
      calc 12 ^ d * ((n : ℝ) + 1) * G ≤ 12 ^ d * T * G := by gcongr; linarith
        _ = T * (12 ^ d * G) := by ring
        _ ≤ T * (K₁ * T) := by gcongr
        _ = K₁ * T ^ 2 := by ring
        _ ≤ K₁ * (T ^ 28) ^ d := by gcongr
    calc 12 ^ d * ((n : ℝ) + 1) * G / (T ^ 52) ^ d ≤ K₁ * (T ^ 28) ^ d / (T ^ 52) ^ d := by
          gcongr
      _ = K₁ / (T ^ 24) ^ d := by
          rw [show (T ^ 52) ^ d = (T ^ 24) ^ d * (T ^ 28) ^ d by rw [← mul_pow, ← pow_add]]
          field_simp
      _ ≤ K₁ / l ^ d := by gcongr
  · calc ((n : ℝ) + 1) * (K₁ / l ^ d) ≤ T * (K₁ / T ^ 40) := by gcongr; linarith
      _ ≤ 1 / 4 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have h₁ : T * T ≤ T ^ 40 := by
            rw [← pow_two]
            exact pow_le_pow_right₀ hT (by norm_num)
          have h₂ := mul_le_mul_of_nonneg_left hK₁T hT0.le
          linarith

/-- If `y ≥ 0`, `z ≥ 1`, `y z ≥ 1` and `i ≤ j`, then `y^i z^j ≥ 1`. -/
lemma one_le_pow_mul_pow_of_one_le_mul {y z : ℝ} {i j : ℕ} (hy : 0 ≤ y) (hyz : 1 ≤ y * z)
    (hz : 1 ≤ z) (hij : i ≤ j) : 1 ≤ y ^ i * z ^ j := by
  calc (1 : ℝ) ≤ (y * z) ^ i := one_le_pow₀ hyz
    _ = y ^ i * z ^ i := mul_pow y z i
    _ ≤ y ^ i * z ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hij) (pow_nonneg hy i)

/-- **The tail of the walk expansion.** Let `k = n + 1`, all constants be nonnegative, `M, l > 0`
and `0 ≤ q ≤ min (1/4) (k K₁ / l^d)`. If
`(8/3) C_U C_V (k^k)^{d+1} K₁^k ≤ c_U c_V τ₀^k c_K^n l^d`, then
`k C_U M C_V q^k / (1 - q) ≤ k! c_U M c_V τ₀^k (c_K / (k l)^d)^n / 2`. -/
lemma cancel_tail_le {d n : ℕ} {K₁ cK CU CV cU cV τ₀ M l q : ℝ} (hK₁ : 0 ≤ K₁)
    (hcK : 0 ≤ cK) (hCU : 0 ≤ CU) (hCV : 0 ≤ CV) (hcU : 0 ≤ cU) (hcV : 0 ≤ cV)
    (hτ₀ : 0 ≤ τ₀) (hM : 0 < M) (hl : 0 < l) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4)
    (hqk : q ≤ ((n : ℝ) + 1) * (K₁ / l ^ d))
    (hkey : 8 / 3 * (CU * CV) * ((((n : ℝ) + 1) ^ (n + 1)) ^ (d + 1) * K₁ ^ (n + 1)) ≤
      cU * cV * τ₀ ^ (n + 1) * cK ^ n * l ^ d) :
    ((n : ℝ) + 1) * (CU * M * CV) * q ^ (n + 1) / (1 - q) ≤
      ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) *
        (cK / (((n : ℝ) + 1) * l) ^ d) ^ n / 2 := by
  set k : ℝ := (n : ℝ) + 1 with hk
  have hk1 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hk0 : 0 < k := by linarith
  have hld : 0 < l ^ d := pow_pos hl d
  have hfac : k ≤ ((n + 1).factorial : ℝ) := by
    rw [hk]
    exact_mod_cast Nat.self_le_factorial (n + 1)
  have hqpow : q ^ (n + 1) ≤ k ^ (n + 1) * K₁ ^ (n + 1) / ((l ^ d) ^ n * l ^ d) := by
    calc q ^ (n + 1) ≤ (k * (K₁ / l ^ d)) ^ (n + 1) := pow_le_pow_left₀ hq0 hqk _
      _ = _ := by rw [mul_pow, div_pow, pow_succ (l ^ d)]; ring
  have hc₀ : (cK / (k * l) ^ d) ^ n = cK ^ n / ((k ^ d) ^ n * (l ^ d) ^ n) := by
    rw [div_pow, mul_pow, mul_pow]
  have hkd : (k ^ d) ^ n ≤ (k ^ (n + 1)) ^ d := by
    rw [← pow_mul, ← pow_mul, mul_comm d n]
    exact pow_le_pow_right₀ hk1 (Nat.mul_le_mul_right d (Nat.le_succ n))
  have hmid : 4 / 3 * (CU * CV) * (k ^ (n + 1) * K₁ ^ (n + 1)) / l ^ d ≤
      cU * cV * τ₀ ^ (n + 1) * cK ^ n / ((k ^ d) ^ n * 2) := by
    rw [div_le_div_iff₀ hld (by positivity)]
    calc 4 / 3 * (CU * CV) * (k ^ (n + 1) * K₁ ^ (n + 1)) * ((k ^ d) ^ n * 2)
        ≤ 4 / 3 * (CU * CV) * (k ^ (n + 1) * K₁ ^ (n + 1)) * ((k ^ (n + 1)) ^ d * 2) := by
          gcongr
      _ = 8 / 3 * (CU * CV) * ((k ^ (n + 1)) ^ (d + 1) * K₁ ^ (n + 1)) := by ring
      _ ≤ cU * cV * τ₀ ^ (n + 1) * cK ^ n * l ^ d := hkey
  have h1q : 3 / 4 ≤ 1 - q := by linarith
  calc k * (CU * M * CV) * q ^ (n + 1) / (1 - q)
      ≤ k * (CU * M * CV) * (k ^ (n + 1) * K₁ ^ (n + 1) / ((l ^ d) ^ n * l ^ d)) / (3 / 4) := by
        gcongr
    _ = k * M / (l ^ d) ^ n * (4 / 3 * (CU * CV) * (k ^ (n + 1) * K₁ ^ (n + 1)) / l ^ d) := by
        field_simp
    _ ≤ k * M / (l ^ d) ^ n * (cU * cV * τ₀ ^ (n + 1) * cK ^ n / ((k ^ d) ^ n * 2)) := by
        gcongr
    _ = k * (cU * M * cV) * τ₀ ^ (n + 1) * (cK / (k * l) ^ d) ^ n / 2 := by
        rw [hc₀]
        field_simp
    _ ≤ ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * (cK / (k * l) ^ d) ^ n / 2 := by
        gcongr

/-- **The full mixed differences are not small.** Let `k = n + 1`, `c_K, c_U, c_V, τ₀ ≥ 0`,
`M, l > 0` and `l^{dn} ≤ (2 C_*)^{dn} k^{10 dn} M`. If `W ≥ 1` dominates `k^k`, `(2 C_*)^{dn}`,
`τ₀^{-k}` and `c_K^{-n}`, and `W^{11 d + 3} ≤ T`, then
`c_U c_V ≤ k! c_U M c_V τ₀^k (c_K / (k l)^d)^n T`. -/
lemma cancel_delta_ge {d n : ℕ} {Cs cK cU cV τ₀ M l W T : ℝ} (hcK : 0 ≤ cK) (hcU : 0 ≤ cU)
    (hcV : 0 ≤ cV) (hτ₀ : 0 ≤ τ₀) (hM : 0 < M) (hl : 0 < l) (hW : 1 ≤ W)
    (hhi : l ^ (d * n) ≤ (2 * Cs) ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M)
    (hkW : ((n : ℝ) + 1) ^ (n + 1) ≤ W) (hCsW : (2 * Cs) ^ (d * n) ≤ W)
    (hτW : 1 ≤ τ₀ ^ (n + 1) * W) (hcKW : 1 ≤ cK ^ n * W) (hWT : W ^ (11 * d + 3) ≤ T) :
    cU * cV ≤ ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) *
      (cK / (((n : ℝ) + 1) * l) ^ d) ^ n * T := by
  set k : ℝ := (n : ℝ) + 1 with hk
  have hk1 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hW0 : 0 < W := by linarith
  have hkn : k ^ n ≤ W := (pow_le_pow_right₀ hk1 (Nat.le_succ n)).trans hkW
  have hk10 : k ^ (10 * d * n) ≤ W ^ (10 * d) := by
    rw [show 10 * d * n = n * (10 * d) by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hkn _
  have hkd : (k ^ d) ^ n ≤ W ^ d := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hkn _
  have hden : (k ^ d) ^ n * (l ^ d) ^ n ≤ W ^ (11 * d + 1) * M := by
    rw [← pow_mul l]
    calc (k ^ d) ^ n * l ^ (d * n) ≤ W ^ d * ((2 * Cs) ^ (d * n) * k ^ (10 * d * n) * M) := by
          gcongr
      _ ≤ W ^ d * (W * W ^ (10 * d) * M) := by gcongr
      _ = W ^ (11 * d + 1) * M := by ring
  have hden0 : 0 < (k ^ d) ^ n * (l ^ d) ^ n := by positivity
  have hfac : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hratio : 1 ≤ M * W ^ (11 * d + 1) / ((k ^ d) ^ n * (l ^ d) ^ n) := by
    rw [one_le_div hden0]
    linarith
  calc cU * cV = 1 * (cU * cV) * 1 * 1 * 1 := by ring
    _ ≤ ((n + 1).factorial : ℝ) * (cU * cV) * (τ₀ ^ (n + 1) * W) * (cK ^ n * W) *
        (M * W ^ (11 * d + 1) / ((k ^ d) ^ n * (l ^ d) ^ n)) := by gcongr
    _ = ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * (cK / (k * l) ^ d) ^ n *
        W ^ (11 * d + 3) := by
        rw [div_pow, mul_pow, mul_pow]
        field_simp
        ring
    _ ≤ ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * (cK / (k * l) ^ d) ^ n * T := by
        gcongr

/-- **The interactions.** Let `d ≥ 2`, `n ≥ 1`, `k = n + 1`, all constants be nonnegative,
`l > 0`, `0 ≤ q ≤ k K₁ / l^d`, `ε l^d ≤ 12^d k G / T^{28 d}`, `M ≤ l^{dn}`, `T, W ≥ 1`,
`k ≤ W`, `(2 k K₁)^{n-1} ≤ W`, `W^5 ≤ T`, `u^n W ≥ 1`, `m ≥ c₂ / T²` and
`8 ⋅ 12^d C_U C_V G ≤ c₂ T`. Then `8 k (2q)^{n-1} ε C_V J k C_U M ≤ J (2u)^n m / 2`. -/
lemma cancel_interaction_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {J u K₁ CU CV M l q ε G T W c₂ m : ℝ} (hJ : 0 ≤ J) (hu : 0 ≤ u) (hK₁ : 0 ≤ K₁)
    (hCU : 0 ≤ CU) (hCV : 0 ≤ CV) (hM : 0 ≤ M) (hl : 0 < l) (hq0 : 0 ≤ q)
    (hqk : q ≤ ((n : ℝ) + 1) * (K₁ / l ^ d)) (hε0 : 0 ≤ ε) (hG : 0 ≤ G)
    (hεl : ε * l ^ d ≤ 12 ^ d * ((n : ℝ) + 1) * G / (T ^ 28) ^ d) (hMl : M ≤ (l ^ d) ^ n)
    (hT : 1 ≤ T) (hW : 1 ≤ W) (hkW : (n : ℝ) + 1 ≤ W)
    (hK₁W : (2 * ((n : ℝ) + 1) * K₁) ^ (n - 1) ≤ W) (hW5 : W ^ 5 ≤ T) (huW : 1 ≤ u ^ n * W)
    (hm : c₂ / T ^ 2 ≤ m) (hc₂ : 0 ≤ c₂) (hGT : 8 * 12 ^ d * (CU * CV) * G ≤ c₂ * T) :
    8 * ((n : ℝ) + 1) * (2 * q) ^ (n - 1) * ε * CV * (J * ((n : ℝ) + 1) * (CU * M)) ≤
      J * (2 * u) ^ n * m / 2 := by
  set k : ℝ := (n : ℝ) + 1 with hk
  have hk0 : 0 ≤ k := by positivity
  have hT0 : 0 < T := by linarith
  have hld : 0 < l ^ d := pow_pos hl d
  have h₁ : (2 * q) ^ (n - 1) * M ≤ W * l ^ d := by
    have hMl' : M ≤ (l ^ d) ^ (n - 1) * l ^ d := by
      rwa [← pow_succ, Nat.sub_add_cancel hn]
    have h2q : (2 * q) ^ (n - 1) ≤ (2 * k * K₁) ^ (n - 1) / (l ^ d) ^ (n - 1) := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [mul_div_assoc]
      linarith
    calc (2 * q) ^ (n - 1) * M
        ≤ (2 * k * K₁) ^ (n - 1) / (l ^ d) ^ (n - 1) * ((l ^ d) ^ (n - 1) * l ^ d) := by
          gcongr
      _ = (2 * k * K₁) ^ (n - 1) * l ^ d := by field_simp
      _ ≤ W * l ^ d := by gcongr
  have h₂ : 8 * k * (2 * q) ^ (n - 1) * ε * CV * (J * k * (CU * M)) ≤
      J * (W ^ 4 * c₂ * T / (T ^ 28) ^ d) := by
    calc 8 * k * (2 * q) ^ (n - 1) * ε * CV * (J * k * (CU * M))
        = 8 * (CU * CV) * J * k ^ 2 * ((2 * q) ^ (n - 1) * M) * ε := by ring
      _ ≤ 8 * (CU * CV) * J * k ^ 2 * (W * l ^ d) * ε := by gcongr
      _ = 8 * (CU * CV) * J * k ^ 2 * W * (ε * l ^ d) := by ring
      _ ≤ 8 * (CU * CV) * J * k ^ 2 * W * (12 ^ d * k * G / (T ^ 28) ^ d) := by gcongr
      _ = J * (k ^ 3 * W) * (8 * 12 ^ d * (CU * CV) * G) / (T ^ 28) ^ d := by ring
      _ ≤ J * (W ^ 3 * W) * (c₂ * T) / (T ^ 28) ^ d := by gcongr
      _ = J * (W ^ 4 * c₂ * T / (T ^ 28) ^ d) := by ring
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ c₂ / T ^ 2).trans hm
  have h28 : T ^ 4 ≤ (T ^ 28) ^ d := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hT (by omega)
  have h₃ : W ^ 4 * c₂ * T / (T ^ 28) ^ d ≤ u ^ n * (c₂ / T ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc W ^ 4 * c₂ * T * T ^ 2 = c₂ * (W ^ 4 * T ^ 3) * 1 := by ring
      _ ≤ c₂ * (W ^ 4 * T ^ 3) * (u ^ n * W) := by gcongr
      _ = u ^ n * c₂ * (W ^ 5 * T ^ 3) := by ring
      _ ≤ u ^ n * c₂ * (T * T ^ 3) := by gcongr
      _ = u ^ n * c₂ * T ^ 4 := by ring
      _ ≤ u ^ n * c₂ * (T ^ 28) ^ d := by gcongr
  have h₄ : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  calc 8 * k * (2 * q) ^ (n - 1) * ε * CV * (J * k * (CU * M))
      ≤ J * (W ^ 4 * c₂ * T / (T ^ 28) ^ d) := h₂
    _ ≤ J * (u ^ n * (c₂ / T ^ 2)) := by gcongr
    _ ≤ J * (u ^ n * m) := by gcongr
    _ = J * (2 * u ^ n * m) / 2 := by ring
    _ ≤ J * (2 ^ n * u ^ n * m) / 2 := by gcongr
    _ = J * (2 * u) ^ n * m / 2 := by rw [mul_pow]; ring

/-- **The cancellation exponent.** Let `T ≥ 1`, `J ≥ T^{44} / 256`, `u ≥ 0`, `u^n W ≥ 1` with
`W ≤ T`, `m ≥ c₂ / T²` and `c₂ T ≥ 512`. Then `J (2u)^n m / (2 ⋅ 2^n) ≥ T^{10}`. -/
lemma cancel_exponent_ge {n : ℕ} {J u m T W c₂ : ℝ} (hT : 1 ≤ T) (hJ : T ^ 44 / 256 ≤ J)
    (hu : 0 ≤ u) (huW : 1 ≤ u ^ n * W) (hWT : W ≤ T) (hm : c₂ / T ^ 2 ≤ m) (hc₂0 : 0 < c₂)
    (hc₂ : 512 ≤ c₂ * T) :
    T ^ 10 ≤ J * (2 * u) ^ n * m / 2 / 2 ^ n := by
  have hT0 : 0 < T := by linarith
  have hun : 1 / T ≤ u ^ n := by
    rw [div_le_iff₀ hT0]
    calc 1 ≤ u ^ n * W := huW
      _ ≤ u ^ n * T := by gcongr
  have hkey : T ^ 10 ≤ T ^ 44 / 256 * (1 / T) * (c₂ / T ^ 2) / 2 := by
    rw [show T ^ 44 / 256 * (1 / T) * (c₂ / T ^ 2) / 2 = T ^ 43 * (c₂ * T) / (512 * T ^ 3) by
      field_simp
      ring]
    rw [le_div_iff₀ (by positivity)]
    calc T ^ 10 * (512 * T ^ 3) = 512 * T ^ 13 := by ring
      _ ≤ 512 * T ^ 43 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by norm_num)) (by norm_num)
      _ ≤ (c₂ * T) * T ^ 43 := mul_le_mul_of_nonneg_right hc₂ (by positivity)
      _ = T ^ 43 * (c₂ * T) := by ring
  have hJ0 : 0 ≤ J := (by positivity : (0 : ℝ) ≤ T ^ 44 / 256).trans hJ
  calc T ^ 10 ≤ T ^ 44 / 256 * (1 / T) * (c₂ / T ^ 2) / 2 := hkey
    _ ≤ J * u ^ n * m / 2 := by gcongr
    _ = J * (2 * u) ^ n * m / 2 / 2 ^ n := by
        rw [mul_pow]
        field_simp

/-- If `0 < p < 1`, `c_U c_V ≥ 0`, `T ≥ 1` and `c_U c_V ≤ δ T`, then
`1 - bernoulliCharBound p (δ / 2) ≥ min (1/2) (p (1 - p) (c_U c_V)² / (2 π²)) / T²`. -/
lemma le_one_sub_bernoulliCharBound {p cU cV δ T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hcUV : 0 ≤ cU * cV) (hT : 1 ≤ T) (hδ : cU * cV ≤ δ * T) :
    min (1 / 2) (p * (1 - p) * (cU * cV) ^ 2 / (2 * π ^ 2)) / T ^ 2 ≤
      1 - bernoulliCharBound p (δ / 2) := by
  have hu : 0 < p * (1 - p) := mul_pos hp₀ (by linarith)
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hT0 : 0 < T := by linarith
  have hmin : 0 ≤ min (1 / 2) (p * (1 - p) * (cU * cV) ^ 2 / (2 * π ^ 2)) :=
    le_min (by norm_num) (by positivity)
  rw [one_sub_bernoulliCharBound]
  refine le_min ((div_le_self hmin hT2).trans (min_le_left _ _)) ?_
  calc min (1 / 2) (p * (1 - p) * (cU * cV) ^ 2 / (2 * π ^ 2)) / T ^ 2
      ≤ p * (1 - p) * (cU * cV) ^ 2 / (2 * π ^ 2) / T ^ 2 := by
        gcongr
        exact min_le_right _ _
    _ ≤ p * (1 - p) * (δ * T) ^ 2 / (2 * π ^ 2) / T ^ 2 := by gcongr
    _ = 2 * p * (1 - p) * (δ / 2) ^ 2 / π ^ 2 := by field_simp

/-- If `b ≤ 1`, `0 ≤ m ≤ 1/2`, `E ≤ J b m / 2` and `X ≤ J b m / (2 ⋅ 2^n)`, then
`((1 - b m)^J e^E)^{1 / 2^n} ≤ e^{-X}`. -/
lemma rpow_pow_mul_exp_le {b m E X : ℝ} {J n : ℕ} (hb1 : b ≤ 1) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1 / 2) (hE : E ≤ J * b * m / 2) (hX : X ≤ J * b * m / 2 / 2 ^ n) :
    ((1 - b * m) ^ J * Real.exp E) ^ ((1 : ℝ) / 2 ^ n) ≤ Real.exp (-X) := by
  have hbm : b * m ≤ 1 / 2 := by
    have := mul_le_mul hb1 hm1 hm0 zero_le_one
    linarith
  have h₁ : (1 - b * m) ^ J ≤ Real.exp (-(b * m)) ^ J :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(b * m))]) J
  have h₂ : (1 - b * m) ^ J * Real.exp E ≤ Real.exp (-(J * b * m / 2)) := by
    calc (1 - b * m) ^ J * Real.exp E ≤ Real.exp (-(b * m)) ^ J * Real.exp E := by gcongr
      _ = Real.exp (E - J * b * m) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-(J * b * m / 2)) := exp_le_exp.2 (by linarith)
  have h₀ : 0 ≤ (1 - b * m) ^ J * Real.exp E :=
    mul_nonneg (pow_nonneg (by linarith) _) (exp_pos _).le
  calc ((1 - b * m) ^ J * Real.exp E) ^ ((1 : ℝ) / 2 ^ n)
      ≤ Real.exp (-(J * b * m / 2)) ^ ((1 : ℝ) / 2 ^ n) := rpow_le_rpow h₀ h₂ (by positivity)
    _ = Real.exp (-(J * b * m / 2 / 2 ^ n)) := by
        rw [← exp_mul]
        ring_nf
    _ ≤ Real.exp (-X) := exp_le_exp.2 (by linarith)

end SandpileBall
