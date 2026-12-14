import SandpilePercolationBall.Percolation.CancelNumericAux
import SandpilePercolationBall.Green.SlotsRegime

/-!
# The numerical conditions of the cancellation step

Let `d ≥ 2`, `0 < p < 1` and fix positive constants `c_U ≤ C_U`, `c_V ≤ C_V`, `τ₀ ≤ 1`, `c_K`,
`C_K` and `C_P ≥ 0`. A block consists of `k = n + 1 ≥ 2` slots spaced `l` apart with
`D^{0.2} < l < D^{0.24}`, and the frequency scale `M ≥ 1` is tied to `l` by
`C_*^{dn} k^{10 dn} M ≤ l^{dn} ≤ (2 C_*)^{dn} k^{10 dn} M`. With
`c₀ = c_K / (k l)^d`, `C₀ = C_K / (3 l / 4)^d`, the error
`ε = P' k 2^d 6^d (2 + 2 log D) / D^{0.52 d}` for `0 ≤ P' ≤ (log D)^{C_P}`, the row-sum bound
`q = (k - 1) C₀ + ε` and the lower bound `δ = k! c_U M c_V τ₀^k c₀^n` on the full mixed
differences, the main statement `cancel_numeric` provides `C_* ≥ 1`, `ε₀ > 0` and `D₀` such that
for `D ≥ D₀` and `k log k ≤ ε₀ log D`:

* `q ≤ 1/4`;
* `k! C_U M C_V C₀^n ≤ π`;
* `k C_U M C_V q^k / (1 - q) ≤ δ / 2`;
* for `J ≥ D^{0.44} / 256` blocks, with `q' = bernoulliCharBound p (δ / 2)` and the interaction
  exponent `ε_int = 8 k (2q)^{n-1} ε C_V J k C_U M`,
  `((1 - (2 p (1 - p))^n (1 - q'))^J e^{ε_int})^{1 / 2^n} ≤ exp (-D^{0.1})`.

The proof measures everything against `T = D^{1/100}`. Since `k ≥ 2` and `k log k ≤ ε₀ log D`,
`k ≤ 2 ε₀ log D`, so `W = (A k)^k` satisfies `W^{11 d + 5} ≤ T` once
`ε₀ (11 d + 5) (1 + 2 log A) ≤ 1/100` (`pow_pow_le_rpow_of_mul_log_le`); choosing the constant
`A` large, `W` dominates `k^k`, `τ₀^{-k}`, `c_K^{-n}`, `(p (1 - p))^{-n}` and `(2 C_*)^{dn}`. The
polylogarithmic factors are at most `T` for large `D`, and the remaining comparisons are the
algebraic estimates of `SandpilePercolationBall.Percolation.CancelNumericAux`:
`δ ≥ c_U c_V / T`, hence `1 - q' ≥ c₂ / T²`, the interaction exponent is at most half of
`J (2 p (1 - p))^n (1 - q')`, which is at least `2^{n+1} T^{10}`.

We also record `slotSpacing_pow_bounds`: the spacing `l = ⌈C_* k^{10} M^{1 / (d (k - 1))}⌉` of
`SandpileBall.slotSpacing` satisfies the two-sided bound above.

## Main statements

* `SandpileBall.cancel_numeric`: the numerical conditions of the cancellation step.
* `SandpileBall.slotSpacing_pow_bounds`:
  `C_*^{dn} k^{10 dn} M ≤ l^{dn} ≤ (2 C_*)^{dn} k^{10 dn} M`.
-/

open Real Filter

namespace SandpileBall

/-- `D^a = (D^{1/100})^j` when `a = j / 100`. -/
lemma rpow_eq_hundredth_pow {D : ℝ} (hD : 0 ≤ D) (j : ℕ) {a : ℝ} (ha : a = 0.01 * j) :
    D ^ a = (D ^ (0.01 : ℝ)) ^ j := by
  rw [← rpow_natCast, ← rpow_mul hD, ha]

/-- If `A ≥ 1`, `D ≥ 1`, `k ≥ 2` and `k log k ≤ ε₀ log D` with `ε₀ N (1 + 2 log A) ≤ 1/100`,
then `((A k)^k)^N ≤ D^{1/100}`. -/
lemma pow_pow_le_rpow_of_mul_log_le {A D ε₀ : ℝ} {k N : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hk : 2 ≤ k) (hε₀ : ε₀ * (N * (1 + 2 * log A)) ≤ 0.01)
    (hkk : (k : ℝ) * log k ≤ ε₀ * log D) :
    ((A * k) ^ k) ^ N ≤ D ^ (0.01 : ℝ) := by
  have hD0 : 0 < D := by linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogA : 0 ≤ log A := log_nonneg hA
  have hlog2 : 1 / 2 ≤ log (k : ℝ) := by
    have h₁ := Real.one_sub_inv_le_log_of_pos (x := 2) two_pos
    have h₂ : log 2 ≤ log (k : ℝ) := log_le_log (by norm_num) hk2
    norm_num at h₁
    linarith
  have hkle : (k : ℝ) ≤ 2 * (ε₀ * log D) := by
    have : (k : ℝ) * (1 / 2) ≤ k * log k := mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith
  have h₁ : (k : ℝ) * log A ≤ 2 * (ε₀ * log D) * log A :=
    mul_le_mul_of_nonneg_right hkle hlogA
  have h₂ : (N : ℝ) * ((k : ℝ) * (log A + log k)) ≤ N * (ε₀ * log D * (1 + 2 * log A)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
  have h₃ : log D * (ε₀ * (N * (1 + 2 * log A))) ≤ log D * 0.01 :=
    mul_le_mul_of_nonneg_left hε₀ (log_nonneg hD)
  rw [← pow_mul, ← Real.exp_log (by positivity : (0 : ℝ) < (A * k) ^ (k * N)),
    rpow_def_of_pos hD0, exp_le_exp, log_pow, log_mul (by positivity) (by positivity)]
  push_cast
  linarith

/-- **The numerical conditions of the cancellation step.** Let `d ≥ 2`, `0 < p < 1`,
`C_P ≥ 0`, `0 < c_U ≤ C_U`, `0 < c_V ≤ C_V`, `0 < τ₀ ≤ 1`, `c_K, C_K > 0`. There are
`C_* ≥ 1`, `ε₀ > 0` and `D₀` such that the following holds for `D ≥ D₀`, `n ≥ 1` with
`k = n + 1` and `k log k ≤ ε₀ log D`, `M ≥ 1`, `D^{0.2} < l < D^{0.24}` with
`C_*^{dn} k^{10 dn} M ≤ l^{dn} ≤ (2 C_*)^{dn} k^{10 dn} M`, `J ≥ D^{0.44} / 256` and
`0 ≤ P' ≤ (log D)^{C_P}`. Let `c₀ = c_K / (k l)^d`, `C₀ = C_K / (3 l / 4)^d`,
`ε = P' k 2^d 6^d (2 + 2 log D) / D^{0.52 d}`, `q = (k - 1) C₀ + ε` and
`δ = k! c_U M c_V τ₀^k c₀^n`. Then `q ≤ 1/4`, `k! C_U M C_V C₀^n ≤ π`,
`k C_U M C_V q^k / (1 - q) ≤ δ / 2` and, with `q' = bernoulliCharBound p (δ / 2)`,
`((1 - (2 p (1 - p))^n (1 - q'))^J exp (8 k (2q)^{n-1} ε C_V J k C_U M))^{1 / 2^n} ≤
exp (-D^{0.1})`. -/
theorem cancel_numeric {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {CP cU CU cV CV τ₀ cK CK : ℝ} (_hCP : 0 ≤ CP) (hcU : 0 < cU) (hcUCU : cU ≤ CU)
    (hcV : 0 < cV) (hcVCV : cV ≤ CV) (hτ₀ : 0 < τ₀) (_hτ₀1 : τ₀ ≤ 1) (hcK : 0 < cK)
    (hCK : 0 < CK) :
    ∃ Cstar : ℝ, 1 ≤ Cstar ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ D₀ : ℝ, ∀ D ≥ D₀, ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) + 1) * log ((n : ℝ) + 1) ≤ ε₀ * log D →
      ∀ M l : ℝ, 1 ≤ M → D ^ (0.2 : ℝ) < l → l < D ^ (0.24 : ℝ) →
      Cstar ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M ≤ l ^ (d * n) →
      l ^ (d * n) ≤ (2 * Cstar) ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M →
      ∀ J : ℕ, D ^ (0.44 : ℝ) / 256 ≤ J → ∀ P' : ℝ, 0 ≤ P' → P' ≤ log D ^ CP →
      let c₀ := cK / (((n : ℝ) + 1) * l) ^ d
      let C₀ := CK / (3 * l / 4) ^ d
      let ε := P' * ((n : ℝ) + 1) * 2 ^ d * (6 ^ d * (2 + 2 * log D) / (D ^ (0.52 : ℝ)) ^ d)
      let q := (((n : ℝ) + 1) - 1) * C₀ + ε
      let δ := ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * c₀ ^ n
      q ≤ 1 / 4 ∧
      ((n + 1).factorial : ℝ) * (CU * M * CV) * C₀ ^ n ≤ π ∧
      ((n : ℝ) + 1) * (CU * M * CV) * q ^ (n + 1) / (1 - q) ≤ δ / 2 ∧
      ((1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p (δ / 2))) ^ J *
          Real.exp (8 * ((n : ℝ) + 1) * (2 * q) ^ (n - 1) * ε * CV *
            (J * ((n : ℝ) + 1) * (CU * M)))) ^ ((1 : ℝ) / 2 ^ n) ≤
        Real.exp (-D ^ (0.1 : ℝ)) := by
  have hCU : 0 < CU := hcU.trans_le hcUCU
  have hCV : 0 < CV := hcV.trans_le hcVCV
  have hu : 0 < p * (1 - p) := mul_pos hp₀ (by linarith)
  -- the constants
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = CK * (4 / 3) ^ d := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = 1 + K₁ * (1 + CU * CV) := ⟨_, rfl⟩
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ K₁ * (1 + CU * CV) := by positivity
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = 1 + 2 * K₁ + 1 / τ₀ + 1 / cK + (2 * Cs) ^ d + 1 / (p * (1 - p)) := ⟨_, rfl⟩
  have hA₁ : 0 ≤ 1 / τ₀ := by positivity
  have hA₂ : 0 ≤ 1 / cK := by positivity
  have hA₃ : 0 ≤ (2 * Cs) ^ d := by positivity
  have hA₄ : 0 ≤ 1 / (p * (1 - p)) := by positivity
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hAK₁ : 2 * K₁ ≤ A := by rw [hA]; linarith
  have hAτ : 1 ≤ τ₀ * A := (div_le_iff₀' hτ₀).1 (by rw [hA]; linarith)
  have hAcK : 1 ≤ cK * A := (div_le_iff₀' hcK).1 (by rw [hA]; linarith)
  have hAu : 1 ≤ p * (1 - p) * A := (div_le_iff₀' hu).1 (by rw [hA]; linarith)
  have hACs : (2 * Cs) ^ d ≤ A := by rw [hA]; linarith
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ,
      c₂ = min (1 / 2) (p * (1 - p) * (cU * cV) ^ 2 / (2 * π ^ 2)) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; exact lt_min (by norm_num) (by positivity)
  have hNA : 0 < ((11 * d + 5 : ℕ) : ℝ) * (1 + 2 * log A) := by
    have := log_nonneg hA1
    positivity
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = 0.01 / (((11 * d + 5 : ℕ) : ℝ) * (1 + 2 * log A)) :=
    ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; exact div_pos (by norm_num) hNA
  have hε₀N : ε₀ * (((11 * d + 5 : ℕ) : ℝ) * (1 + 2 * log A)) ≤ 0.01 := by
    rw [hε₀, div_mul_cancel₀ _ hNA.ne']
  -- the asymptotics in `D`
  have hB₁ : 0 ≤ 4 * 12 ^ d / K₁ := by positivity
  have hB₂ : 0 ≤ 32 * 12 ^ d * (CU * CV) / c₂ := by positivity
  have hev := (eventually_ge_atTop (1 : ℝ)).and <|
    (tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and <|
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).eventually_ge_atTop
      (4 * K₁ + 8 / 3 * (CU * CV) / (cU * cV) + 512 / c₂)).and <|
    (eventually_mul_log_rpow_le hB₁ (CP + 1) (by norm_num : (0 : ℝ) < 0.01)).and
    (eventually_mul_log_rpow_le hB₂ (CP + 1) (by norm_num : (0 : ℝ) < 0.01))
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 hev
  refine ⟨Cs, hCs1, ε₀, hε₀0, D₀, ?_⟩
  intro D hD n hn hkk M l hM hl₁ hl₂ hlo hhi J hJ P' hP' hPC c₀ C₀ ε q δ
  have hc₀ : c₀ = cK / (((n : ℝ) + 1) * l) ^ d := rfl
  have hC₀ : C₀ = CK / (3 * l / 4) ^ d := rfl
  have hεdef : ε =
      P' * ((n : ℝ) + 1) * 2 ^ d * (6 ^ d * (2 + 2 * log D) / (D ^ (0.52 : ℝ)) ^ d) := rfl
  have hq : q = (((n : ℝ) + 1) - 1) * C₀ + ε := rfl
  have hδ : δ = ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * c₀ ^ n := rfl
  clear_value c₀ C₀ ε q δ
  obtain ⟨hD1, hL1, hTR, hLB₁, hLB₂⟩ := hD₀ D hD
  have hD0 : 0 < D := by linarith
  -- the scale `T = D^{1/100}`
  rw [rpow_eq_hundredth_pow (a := 0.2) hD0.le 20 (by norm_num)] at hl₁
  rw [rpow_eq_hundredth_pow (a := 0.24) hD0.le 24 (by norm_num)] at hl₂
  rw [rpow_eq_hundredth_pow (a := 0.44) hD0.le 44 (by norm_num)] at hJ
  rw [rpow_eq_hundredth_pow (a := 0.52) hD0.le 52 (by norm_num)] at hεdef
  rw [rpow_eq_hundredth_pow (a := 0.1) hD0.le 10 (by norm_num)]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = D ^ (0.01 : ℝ) := ⟨_, rfl⟩
  rw [← hT] at hl₁ hl₂ hJ hεdef hTR hLB₁ hLB₂ ⊢
  have hT1 : 1 ≤ T := by rw [hT]; exact one_le_rpow hD1 (by norm_num)
  have hT0 : 0 < T := by linarith
  have hl0 : 0 < l := (pow_pos hT0 20).trans hl₁
  have hM0 : 0 < M := by linarith
  have hk1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hTK₁ : 4 * K₁ ≤ T := by
    have : 0 ≤ 8 / 3 * (CU * CV) / (cU * cV) := by positivity
    have : 0 ≤ 512 / c₂ := by positivity
    linarith
  have hTc : 8 / 3 * (CU * CV) ≤ cU * cV * T := by
    refine (div_le_iff₀' (by positivity)).1 ?_
    have : 0 ≤ 512 / c₂ := by positivity
    linarith
  have hTc₂ : 512 ≤ c₂ * T := by
    refine (div_le_iff₀' hc₂0).1 ?_
    have : 0 ≤ 8 / 3 * (CU * CV) / (cU * cV) := by positivity
    linarith
  -- the factor `W = (A k)^k`, which dominates everything that grows with `k`
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (A * ((n : ℝ) + 1)) ^ (n + 1) := ⟨_, rfl⟩
  have hAk : 1 ≤ A * ((n : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hA1 hk1
  have hAk' : A ≤ A * ((n : ℝ) + 1) := le_mul_of_one_le_right (by linarith) hk1
  have hWN : W ^ (11 * d + 5) ≤ T := by
    have h := pow_pow_le_rpow_of_mul_log_le (k := n + 1) hA1 hD1 (by omega) hε₀N
      (by push_cast; exact hkk)
    push_cast at h
    rw [hW, hT]
    exact h
  have hW1 : 1 ≤ W := by rw [hW]; exact one_le_pow₀ hAk
  have hWle : ∀ j ≤ 11 * d + 5, W ^ j ≤ T := fun j hj => (pow_le_pow_right₀ hW1 hj).trans hWN
  have hWT : W ≤ T := by simpa using hWle 1 (by omega)
  have hkk' : ((n : ℝ) + 1) ^ (n + 1) ≤ W := by
    rw [hW, mul_pow]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hA1)
  have hkW : (n : ℝ) + 1 ≤ W := (le_self_pow₀ hk1 (by omega)).trans hkk'
  have hK₁W : K₁ ^ (n + 1) ≤ W := by
    rw [hW]
    exact pow_le_pow_left₀ hK₁0.le (by linarith) _
  have h2K₁W : (2 * ((n : ℝ) + 1) * K₁) ^ (n - 1) ≤ W := by
    rw [hW]
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ hAk (by omega))
    calc 2 * ((n : ℝ) + 1) * K₁ = 2 * K₁ * ((n : ℝ) + 1) := by ring
      _ ≤ A * ((n : ℝ) + 1) := by gcongr
  have hCsW : (2 * Cs) ^ (d * n) ≤ W := by
    rw [pow_mul, hW]
    exact (pow_le_pow_left₀ (by positivity) (hACs.trans hAk') n).trans
      (pow_le_pow_right₀ hAk (Nat.le_succ n))
  have hτW : 1 ≤ τ₀ ^ (n + 1) * W := by
    rw [hW]
    refine one_le_pow_mul_pow_of_one_le_mul hτ₀.le ?_ hAk le_rfl
    rw [← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hAτ hk1
  have hcKW : 1 ≤ cK ^ n * W := by
    rw [hW]
    refine one_le_pow_mul_pow_of_one_le_mul hcK.le ?_ hAk (Nat.le_succ n)
    rw [← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hAcK hk1
  have huW : 1 ≤ (p * (1 - p)) ^ n * W := by
    rw [hW]
    refine one_le_pow_mul_pow_of_one_le_mul hu.le ?_ hAk (Nat.le_succ n)
    rw [← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hAu hk1
  -- the polylogarithmic factor
  have hL0 : 0 ≤ log D := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = log D ^ CP * (2 + 2 * log D) := ⟨_, rfl⟩
  have hLCP : 0 ≤ log D ^ CP := rpow_nonneg hL0 CP
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hG4 : G ≤ 4 * log D ^ (CP + 1) := by
    rw [hG, rpow_add_one (by linarith : log D ≠ 0)]
    calc log D ^ CP * (2 + 2 * log D) ≤ log D ^ CP * (4 * log D) :=
          mul_le_mul_of_nonneg_left (by linarith) hLCP
      _ = 4 * (log D ^ CP * log D) := by ring
  have hGT₁ : 12 ^ d * G ≤ K₁ * T := by
    calc 12 ^ d * G ≤ 12 ^ d * (4 * log D ^ (CP + 1)) := by gcongr
      _ = K₁ * (4 * 12 ^ d / K₁ * log D ^ (CP + 1)) := by field_simp
      _ ≤ K₁ * T := by gcongr
  have hGT₂ : 8 * 12 ^ d * (CU * CV) * G ≤ c₂ * T := by
    calc 8 * 12 ^ d * (CU * CV) * G ≤ 8 * 12 ^ d * (CU * CV) * (4 * log D ^ (CP + 1)) := by
          gcongr
      _ = c₂ * (32 * 12 ^ d * (CU * CV) / c₂ * log D ^ (CP + 1)) := by field_simp; ring
      _ ≤ c₂ * T := by gcongr
  -- the kernel bounds and the row sums
  have hC₀K : C₀ = K₁ / l ^ d := by
    rw [hC₀, hK₁, div_pow, div_pow, mul_pow]
    field_simp
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hεG : ε ≤ 12 ^ d * ((n : ℝ) + 1) * G / (T ^ 52) ^ d := by
    rw [hεdef, hG, show (12 : ℝ) ^ d = 2 ^ d * 6 ^ d by rw [← mul_pow]; norm_num]
    calc P' * ((n : ℝ) + 1) * 2 ^ d * (6 ^ d * (2 + 2 * log D) / (T ^ 52) ^ d)
        = 2 ^ d * 6 ^ d * ((n : ℝ) + 1) * (P' * (2 + 2 * log D)) / (T ^ 52) ^ d := by ring
      _ ≤ 2 ^ d * 6 ^ d * ((n : ℝ) + 1) * (log D ^ CP * (2 + 2 * log D)) / (T ^ 52) ^ d := by
          gcongr
  obtain ⟨hT40, hεC₀, hkC₀⟩ :=
    cancel_q_bounds hd hT1 hkW hWT hl₁ hl₂ hK₁0 hG0 hTK₁ hGT₁ hεG
  have hq' : q = n * C₀ + ε := by rw [hq]; ring
  have hq0 : 0 ≤ q := by rw [hq', hC₀K]; positivity
  have hqk : q ≤ ((n : ℝ) + 1) * (K₁ / l ^ d) := by rw [hq', ← hC₀K]; linarith
  have hq14 : q ≤ 1 / 4 := hqk.trans hkC₀
  refine ⟨hq14, ?_, ?_, ?_⟩
  -- the size condition
  · rw [hC₀K]
    exact factorial_mul_pow_le_pi (by omega) hn hK₁0.le hCU.le hCV.le hM0.le hl0 hCs.ge hlo
  -- the tail
  · have hkey : 8 / 3 * (CU * CV) * ((((n : ℝ) + 1) ^ (n + 1)) ^ (d + 1) * K₁ ^ (n + 1)) ≤
        cU * cV * τ₀ ^ (n + 1) * cK ^ n * l ^ d := by
      calc 8 / 3 * (CU * CV) * ((((n : ℝ) + 1) ^ (n + 1)) ^ (d + 1) * K₁ ^ (n + 1))
          ≤ 8 / 3 * (CU * CV) * (W ^ (d + 1) * W) * 1 * 1 := by
            rw [mul_one, mul_one]
            gcongr
        _ ≤ 8 / 3 * (CU * CV) * (W ^ (d + 1) * W) * (τ₀ ^ (n + 1) * W) * (cK ^ n * W) := by
            gcongr
        _ = 8 / 3 * (CU * CV) * W ^ (d + 4) * (τ₀ ^ (n + 1) * cK ^ n) := by ring
        _ ≤ cU * cV * T * T * (τ₀ ^ (n + 1) * cK ^ n) := by
            gcongr
            exact hWle _ (by omega)
        _ = cU * cV * (τ₀ ^ (n + 1) * cK ^ n) * (T * T) := by ring
        _ ≤ cU * cV * (τ₀ ^ (n + 1) * cK ^ n) * l ^ d := by
            gcongr
            calc T * T = T ^ 2 := (pow_two T).symm
              _ ≤ T ^ 40 := pow_le_pow_right₀ hT1 (by norm_num)
              _ ≤ l ^ d := hT40
        _ = cU * cV * τ₀ ^ (n + 1) * cK ^ n * l ^ d := by ring
    rw [hδ, hc₀]
    exact cancel_tail_le hK₁0.le hcK.le hCU.le hCV.le hcU.le hcV.le hτ₀.le hM0 hl0 hq0 hq14 hqk
      hkey
  -- the cancellation bound
  · have hδT : cU * cV ≤ δ * T := by
      rw [hδ, hc₀]
      exact cancel_delta_ge hcK.le hcU.le hcV.le hτ₀.le hM0 hl0 hW1 hhi hkk' hCsW hτW hcKW
        (hWle _ (by omega))
    have hm : c₂ / T ^ 2 ≤ 1 - bernoulliCharBound p (δ / 2) := by
      rw [hc₂]
      exact le_one_sub_bernoulliCharBound hp₀ hp₁ (by positivity) hT1 hδT
    have hm1 : 1 - bernoulliCharBound p (δ / 2) ≤ 1 / 2 := by
      rw [one_sub_bernoulliCharBound]
      exact min_le_left _ _
    have hMl : M ≤ (l ^ d) ^ n := by
      rw [← pow_mul]
      refine le_trans ?_ hlo
      refine le_mul_of_one_le_left hM0.le (one_le_mul_of_one_le_of_one_le ?_ ?_)
      · exact one_le_pow₀ hCs1
      · exact one_le_pow₀ hk1
    have hεl : ε * l ^ d ≤ 12 ^ d * ((n : ℝ) + 1) * G / (T ^ 28) ^ d := by
      calc ε * l ^ d ≤ 12 ^ d * ((n : ℝ) + 1) * G / (T ^ 52) ^ d * (T ^ 24) ^ d := by
            gcongr
      _ = 12 ^ d * ((n : ℝ) + 1) * G / (T ^ 28) ^ d := by
            rw [show (T ^ 52) ^ d = (T ^ 28) ^ d * (T ^ 24) ^ d by rw [← mul_pow, ← pow_add]]
            field_simp
    have hu1 : 2 * (p * (1 - p)) ≤ 1 := by linarith only [sq_nonneg (2 * p - 1)]
    rw [show 2 * p * (1 - p) = 2 * (p * (1 - p)) by ring]
    refine rpow_pow_mul_exp_le (pow_le_one₀ (by positivity) hu1)
      ((by positivity : (0 : ℝ) ≤ c₂ / T ^ 2).trans hm) hm1 ?_ ?_
    · exact cancel_interaction_le hd hn (by positivity) hu.le hK₁0.le hCU.le hCV.le hM0.le hl0
        hq0 hqk hε0 hG0 hεl hMl hT1 hW1 hkW h2K₁W (hWle _ (by omega)) huW hm hc₂0.le hGT₂
    · exact cancel_exponent_ge hT1 hJ hu.le huW hWT hm hc₂0 hTc₂

/-- **The slot spacing.** Let `d ≥ 1`, `C_* ≥ 1`, `M ≥ 1` and `slotCount d D M = n + 1` with
`n ≥ 1`. Then the spacing `l = slotSpacing d C_* D M` satisfies
`C_*^{dn} (n + 1)^{10 dn} M ≤ l^{dn} ≤ (2 C_*)^{dn} (n + 1)^{10 dn} M`. -/
theorem slotSpacing_pow_bounds {d : ℕ} (hd : 1 ≤ d) {Cstar D M : ℝ} (hCstar : 1 ≤ Cstar)
    (hM : 1 ≤ M) {n : ℕ} (hn : slotCount d D M = n + 1) (hn1 : 1 ≤ n) :
    Cstar ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M ≤
        (slotSpacing d Cstar D M : ℝ) ^ (d * n) ∧
      (slotSpacing d Cstar D M : ℝ) ^ (d * n) ≤
        (2 * Cstar) ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M := by
  have hM0 : 0 < M := by linarith
  have hsub : slotCount d D M - 1 = n := by omega
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = Cstar * ((n : ℝ) + 1) ^ 10 * M ^ (1 / ((d : ℝ) * (n : ℝ))) :=
    ⟨_, rfl⟩
  have hl : slotSpacing d Cstar D M = ⌈Z⌉₊ := by
    rw [slotSpacing, hsub, hn, hZ]
    push_cast
    rfl
  have hdn : (0 : ℝ) < (d : ℝ) * (n : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  have hMpow : (M ^ (1 / ((d : ℝ) * (n : ℝ)))) ^ (d * n) = M := by
    rw [← rpow_natCast, ← rpow_mul hM0.le]
    push_cast
    rw [one_div_mul_cancel hdn.ne', rpow_one]
  have hZpow : Z ^ (d * n) = Cstar ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M := by
    rw [hZ, mul_pow, mul_pow, hMpow, ← pow_mul, show 10 * (d * n) = 10 * d * n by ring]
  have hZ1 : 1 ≤ Z := by
    rw [hZ]
    have h₁ : 1 ≤ M ^ (1 / ((d : ℝ) * (n : ℝ))) := one_le_rpow hM (by positivity)
    have h₂ : 1 ≤ ((n : ℝ) + 1) ^ 10 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCstar h₂) h₁
  have hZc : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil Z
  have hcZ : (⌈Z⌉₊ : ℝ) ≤ 2 * Z := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Z)
    linarith
  rw [hl]
  constructor
  · rw [← hZpow]
    exact pow_le_pow_left₀ (by linarith) hZc _
  · calc (⌈Z⌉₊ : ℝ) ^ (d * n) ≤ (2 * Z) ^ (d * n) := pow_le_pow_left₀ (by positivity) hcZ _
      _ = (2 * Cstar) ^ (d * n) * ((n : ℝ) + 1) ^ (10 * d * n) * M := by
          rw [mul_pow, hZpow, mul_pow]
          ring

end SandpileBall
