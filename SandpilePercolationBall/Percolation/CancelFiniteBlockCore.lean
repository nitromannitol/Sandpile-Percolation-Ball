import SandpilePercolationBall.Percolation.CancelFiniteBlockErr

/-!
# The cancellation for a finite family of poles: the endpoint replacement

Section 5 of the proof, the end of the proof of `(cancel)`, for the phase
`2π (⟨φ, H⟩_Q + ∑_z ⟨f_z, b_z · Φ⟩)` of Section 3.3. The phase on the completions `ω_X` is a walk
series with two families of walks (`RevealData.hasSum_finiteBlockPhase`): those of the killed
kernel `K''` with coefficients `t_D` and endpoint factor `F' = -(2π U^D₂) ⊗ (λ D H(ω₂))`, and those
of the mixed kernel `K'` with coefficients `t` and endpoint factor
`G = ∑_z -(2π U^z₂) ⊗ (λ ⟪b_z, D Φ(ω₂)⟫)`.

The reference endpoint is `E = U ⊗ V` with `U = -2π T U₂` and `V = λ z₂`, the endpoint of the
linear phase `2π T ⟨∑_z f_z, v · Φ⟩` with `T v = b₀ + h`. With `F = -(2π U₂) ⊗ (λ D H(ω₂))`:

* `F'` is a relative perturbation of `F` (the killed drops `U^D₂` are close to `U₂`);
* `|F| ≤ κ |E|`, since `|D H(ω₂)| ≤ κ T c / 2` and `|z₂| ≥ c / 2`;
* `F + G - E = -2πλ (U₂ ⊗ (D H(ω₂) - ⟪h, D Φ(ω₂)⟫) + ∑_z U^z₂ ⊗ ⟪b_z - b₀, D Φ(ω₂)⟫)` is small
  relative to `E`, by `∑_z U^z₂ = U₂` and `T z₂ = ⟪b₀, D Φ(ω₂)⟫ + ⟪h, D Φ(ω₂)⟫`.

These are the hypotheses of `norm_blockExpect_exp_endpoint_walk_phase_le`
(`norm_blockExpect_finite_endpoint_le`).
-/

open Finset

namespace SandpileBall

/-- **The cancellation bound after the replacement of endpoints.** Let `t`, `K'` be the reference
walk data with the slot bounds (`1 / (2 λ) ≤ |t| ≤ 1`, `c₀ ≤ K' ≤ C₁` inside the blocks, row sums
at most `q = n C₁ + ε ≤ 1/4`, inter-block parts at most `ε`), `U₂` and `z₂` drops with constant
signs on the blocks and `c G₁ / 2 ≤ |U₂| ≤ (Cξ + c / 2) G₁`, `c / 2 ≤ |z₂| ≤ Cξ + c / 2`. Let
`t_D`, `K''` and `U^D₂` be relative perturbations of `t`, `K'` and `U₂` of size `εr ≤ 1`, with the
same row sum bounds and `|t_D| ≤ 1`. Let `D H` satisfy `|D H - h| ≤ η₁ T c / 2` and
`|D H| ≤ κ T c / 2`, let `∑_z U^z₂ = U₂`, `T z₂ = b + h`, `∑_z |U^z₂| ≤ 2 M_Z`,
`|b_z - b| ≤ 2 M_b` with `4 M_Z M_b ≤ η₂ T (c G₁ / 2) (c / 2)` and
`κ ((1 + εr) ^ (2n + 2) - 1) + η₁ + η₂ ≤ 1/2`. If `Ψ X - Ψ₀` is the walk series of `t_D`, `K''`
with endpoint factor `-(2π U^D₂ i) (λ D H l)` plus that of `t`, `K'` with endpoint factor
`∑_z -(2π U^z₂ i) (λ b_z l)`, then under the numerical conditions `hH`, `htail`, the block
expectation of `e^{iΨ}` is at most
`((1 - (2p(1-p))^n (1 - b(δ/4)))^J exp(8 (n+1) (2q)^{n-1} ε J (n+1) (MF + MG)))^{1/2^n}`. -/
theorem norm_blockExpect_finite_endpoint_le {J n : ℕ} {β : Type*} (Zs : Finset β) (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (pr : Fin J → Fin (n + 1) → ℝ)
    (hpr : ∀ b c, pr b c = p ∨ pr b c = 1 - p)
    {t tD U₂ UD₂ z₂ DH₂ hx bx : Fin J × Fin (n + 1) → ℝ}
    {K' K'' : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ}
    {U₂z bz : β → Fin J × Fin (n + 1) → ℝ}
    {lam T c G₁ Cξ c₀ C₁ ε εr kap η₁ η₂ MZ Mbξ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hc : 0 < c)
    (hG₁ : 0 ≤ G₁)
    -- the reference walk system
    (hUsg : ∀ b, (∀ m, 0 ≤ U₂ (b, m)) ∨ ∀ m, U₂ (b, m) ≤ 0)
    (hUlo : ∀ i, c * G₁ / 2 ≤ |U₂ i|) (hUhi : ∀ i, |U₂ i| ≤ (Cξ + c / 2) * G₁)
    (hzsg : ∀ b, (∀ m, 0 ≤ z₂ (b, m)) ∨ ∀ m, z₂ (b, m) ≤ 0)
    (hzlo : ∀ i, c / 2 ≤ |z₂ i|) (hzhi : ∀ i, |z₂ i| ≤ Cξ + c / 2)
    (hc₀ : 0 ≤ c₀) (hKlo : ∀ b m m', m ≠ m' → c₀ ≤ K' (b, m) (b, m'))
    (hKhi : ∀ b m m', m ≠ m' → K' (b, m) (b, m') ≤ C₁)
    (htlo : ∀ i, 1 / (2 * lam) ≤ |t i|) (hthi : ∀ i, |t i| ≤ 1)
    (hq : ((n : ℝ) + 1 - 1) * C₁ + ε ≤ 1 / 4)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |t i * K' i j| ≤ ((n : ℝ) + 1 - 1) * C₁ + ε)
    (hinter : ∀ i, ∑ j with j.1 ≠ i.1, |t i * K' i j| ≤ ε)
    -- the perturbed walk system
    (hrow' : ∀ i, ∑ j ∈ univ.erase i, |tD i * K'' i j| ≤ ((n : ℝ) + 1 - 1) * C₁ + ε)
    (hinter' : ∀ i, ∑ j with j.1 ≠ i.1, |tD i * K'' i j| ≤ ε) (htDhi : ∀ i, |tD i| ≤ 1)
    (hεr : 0 ≤ εr) (hεr1 : εr ≤ 1) (ha : ∀ i, |tD i - t i| ≤ εr * |t i|)
    (hK' : ∀ b m m', m ≠ m' →
      |K'' (b, m) (b, m') - K' (b, m) (b, m')| ≤ εr * |K' (b, m) (b, m')|)
    (hUD : ∀ i, |UD₂ i - U₂ i| ≤ εr * |U₂ i|)
    -- the endpoints
    (hkap : 0 ≤ kap) (hη₁0 : 0 ≤ η₁) (hη₂0 : 0 ≤ η₂)
    (hDH : ∀ l, |DH₂ l - hx l| ≤ η₁ * T * (c / 2)) (hDHb : ∀ l, |DH₂ l| ≤ kap * T * (c / 2))
    (hsum : ∀ i, ∑ z ∈ Zs, U₂z z i = U₂ i) (hTz : ∀ l, T * z₂ l = bx l + hx l)
    (hUz : ∀ i, ∑ z ∈ Zs, |U₂z z i| ≤ 2 * MZ)
    (hbz : ∀ z ∈ Zs, ∀ l, |bz z l - bx l| ≤ 2 * Mbξ)
    (hη₂ : 4 * MZ * Mbξ ≤ η₂ * T * (c * G₁ / 2) * (c / 2))
    (hρη : kap * ((1 + εr) ^ (2 * n + 2) - 1) + (η₁ + η₂) ≤ 1 / 2)
    -- numerics
    {M MU MV MF MG mU mV τ₀ : ℝ} (hM : M = T * G₁)
    (hMU : MU = 2 * Real.pi * (Cξ + c / 2) * M) (hMV : MV = lam * (Cξ + c / 2))
    (hmU : mU = Real.pi * c * M) (hmV : mV = lam * c / 2) (hτ₀ : τ₀ = 1 / (2 * lam))
    (hMF : MF = 2 * Real.pi * lam * (2 * (Cξ + c / 2)) * (kap * (c / 2)) * M)
    (hMG : MG = (1 + kap + (η₁ + η₂)) * (MU * MV))
    (hH : ((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n ≤ 1 / 4)
    (htail : ((n : ℝ) + 1) * (MF + MG) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
        (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) ≤
      ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4)
    {Ψ : (Fin J → Fin (n + 1) → Bool) → ℝ} {Ψ₀ : ℝ}
    (hΨ : ∀ X, HasSum (fun w : SiteWalk (Fin J × Fin (n + 1)) =>
      (endpointWalkTerm tD K'' (fun i l => -(2 * Real.pi * UD₂ i) * (lam * DH₂ l)) w.2.1 +
        endpointWalkTerm t K' (fun i l => ∑ z ∈ Zs, -(2 * Real.pi * U₂z z i) * (lam * bz z l))
          w.2.1) * slotMonomial (walkVisited w) X) (Ψ X - Ψ₀)) :
    ‖blockExpect pr fun X => Complex.exp (Ψ X * Complex.I)‖ ≤
      ((1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p
          (((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4))) ^ J *
        Real.exp (8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε *
          (J * ((n : ℝ) + 1) * (MF + MG)))) ^ ((1 : ℝ) / 2 ^ n) := by
  have hπ := Real.pi_pos
  -- the reference endpoints `U = -2π T U₂` and `V = λ z₂`
  obtain ⟨hUsg', hUlo', hUhi'⟩ := neg_two_pi_mul_slot_bounds hT hUsg hUlo hUhi
  obtain ⟨hVsg', hVlo', hVhi'⟩ := mul_slot_bounds hlam hzsg hzlo hzhi
  have hUlo'' : ∀ i, mU ≤ |-(2 * Real.pi * T * U₂ i)| := fun i => by
    rw [hmU, hM]
    exact (le_of_eq (by ring)).trans (hUlo' i)
  have hUhi'' : ∀ i, |-(2 * Real.pi * T * U₂ i)| ≤ MU := fun i => by
    rw [hMU, hM]
    exact (hUhi' i).trans (le_of_eq (by ring))
  have hVlo'' : ∀ i, mV ≤ |lam * z₂ i| := fun i => by
    rw [hmV]
    exact (le_of_eq (by ring)).trans (hVlo' i)
  have hVhi'' : ∀ i, |lam * z₂ i| ≤ MV := fun i => by
    rw [hMV]
    exact hVhi' i
  -- the endpoint factors
  have hFE : ∀ i l, |-(2 * Real.pi * U₂ i) * (lam * DH₂ l)| ≤
      kap * |-(2 * Real.pi * T * U₂ i) * (lam * z₂ l)| := fun i l =>
    abs_neg_two_pi_mul_le_kap_mul hT hlam hkap (hDHb l) (hzlo l)
  have hG : ∀ i l, |-(2 * Real.pi * U₂ i) * (lam * DH₂ l) +
      ∑ z ∈ Zs, -(2 * Real.pi * U₂z z i) * (lam * bz z l) -
        -(2 * Real.pi * T * U₂ i) * (lam * z₂ l)| ≤
      (η₁ + η₂) * |-(2 * Real.pi * T * U₂ i) * (lam * z₂ l)| := fun i l =>
    abs_endpoint_add_sum_sub_le Zs hT hlam hη₁0 hη₂0 (hsum i) (hTz l) (hDH l) (hUz i)
      (fun z hz => hbz z hz l) hη₂ hc.le (hUlo i) (hzlo l)
  have hUDhi : ∀ i, |UD₂ i| ≤ 2 * ((Cξ + c / 2) * G₁) := fun i => by
    have h1 := abs_sub_abs_le_abs_sub (UD₂ i) (U₂ i)
    have h2 := hUD i
    have h3 : εr * |U₂ i| ≤ 1 * |U₂ i| := mul_le_mul_of_nonneg_right hεr1 (abs_nonneg _)
    linarith [hUhi i]
  have hFhi : ∀ i l, |-(2 * Real.pi * UD₂ i) * (lam * DH₂ l)| ≤ MF := fun i l => by
    rw [hMF, hM]
    exact (abs_neg_two_pi_mul_mul_le hlam.le (hUDhi i) (hDHb l)).trans (le_of_eq (by ring))
  have hE : ∀ i l, |-(2 * Real.pi * T * U₂ i) * (lam * z₂ l)| ≤ MU * MV := fun i l => by
    rw [abs_mul]
    exact mul_le_mul (hUhi'' i) (hVhi'' l) (abs_nonneg _) ((abs_nonneg _).trans (hUhi'' i))
  have hGhi : ∀ i l, |∑ z ∈ Zs, -(2 * Real.pi * U₂z z i) * (lam * bz z l)| ≤ MG := fun i l => by
    rw [hMG]
    exact abs_le_of_abs_add_sub_le hkap (by linarith) (hFE i l) (hG i l) (hE i l)
  -- the Bernoulli cancellation for the walk phase
  have hmU0 : 0 ≤ mU := by
    rw [hmU, hM]
    positivity
  have hmV0 : 0 ≤ mV := by
    rw [hmV]
    positivity
  have hτ₀0 : 0 ≤ τ₀ := by
    rw [hτ₀]
    positivity
  have htlo' : ∀ i, τ₀ ≤ |t i| := fun i => by
    rw [hτ₀]
    exact htlo i
  have htail' : ((n : ℝ) + 1) * MF * 1 * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
        (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) +
      ((n : ℝ) + 1) * MG * 1 * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
        (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) ≤
      ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4 :=
    (le_of_eq (by ring)).trans htail
  have key := norm_blockExpect_exp_endpoint_walk_phase_le (a := t) (a' := tD)
    (U := fun i => -(2 * Real.pi * T * U₂ i)) (V := fun l => lam * z₂ l) (K := K') (K' := K'')
    (F := fun i l => -(2 * Real.pi * U₂ i) * (lam * DH₂ l))
    (F' := fun i l => -(2 * Real.pi * UD₂ i) * (lam * DH₂ l))
    (G := fun i l => ∑ z ∈ Zs, -(2 * Real.pi * U₂z z i) * (lam * bz z l))
    (q := ((n : ℝ) + 1 - 1) * C₁ + ε) (q' := ((n : ℝ) + 1 - 1) * C₁ + ε) (ε' := ε) (β' := 1)
    (κ := kap) (η := η₁ + η₂)
    (δ := ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n)
    hn hp₀.le hp₁.le pr hpr hUsg' hVsg' hmU0 hUlo'' hUhi'' hmV0 hVlo'' hVhi'' hc₀ hKlo hKhi
    hτ₀0 htlo' hthi hq hrow hinter hq hrow' hinter' htDhi hεr ha hK'
    (fun _ _ _ => abs_neg_mul_mul_sub_le (hUD _)) (fun _ _ _ => hFE _ _) (fun _ _ _ => hG _ _)
    hρη hFhi hGhi (by positivity) le_rfl hH htail' hΨ
  convert key using 4
  ring

end SandpileBall
