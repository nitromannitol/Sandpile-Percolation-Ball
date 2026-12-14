import SandpilePercolationBall.Percolation.CancelBlock

/-!
# The cancellation for one value of the remaining bits: the bound

Section 5 of the proof, the end of the proof of `(cancel)`, l. 641: for every value `y` of the
non-selected unrevealed bits, the block expectation of `exp (2π i F)` over the flips of the
selected bits is bounded by the output of the Bernoulli cancellation for walk phases. See
`SandpilePercolationBall.Percolation.CancelBlock` for the overview.

## Main statements

* `RevealData.norm_blockExpect_flip_le`.
-/

open Finset Function Complex
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

namespace RevealData

variable (rd : RevealData d)

/-- **The cancellation for one value of the remaining bits.** Let `g` be the symmetric normalized
Green function of the reference with the asymptotics `(dg)`, `Φ ω` coordinate lifts of the
completions, `f` a neutral pole carried by `S ⊆ V` with potential `u`, `T > 0`, and let `τ`
select `J` blocks of `n + 1 ≥ 2` open unrevealed bonds, with lift drops `ξ` and positions `yE`.
Assume the mesh decay of the kernel of the reference with constant `P`, the smallness of
`P² ρ (1 + B)²` (`ρ = meshBound d d₀ Diam`), bounds `MU0`, `Mw` on the drops `D u` and `⟪v, D Φ⟫`
of the reference at the unrevealed bonds, the mixed asymptotics `hmix0` of the kernel and the
local gradient `hgrad0` of `u` at the selected bonds, the slot placement `hslots`, and the
numerical conditions `hq`, `hπ`, `htail`. Then for every value `y` of the remaining bits, the
block expectation of `exp (2π i T ⟨f, v · Φ⟩)` over the flips of the selected bits is at most
`((1 - (2p(1-p))^n (1 - b(δ/2)))^J exp(8 (n+1) (2q)^{n-1} ε CV J (n+1) CU M))^{1/2^n}`. -/
theorem norm_blockExpect_flip_le (hd : 2 ≤ d) {a θ C₀ Cg T₀g : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {Tg : Site d → ℝ}
    (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg)
    (hsymm : ∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x)
    {z : Site d} (hgood : ∀ s ≥ T₀g, IsGoodScale rd.ω₀ θ C₀ Tg z s)
    {Φ : Config d → Site d → Space d}
    (hΦ : ∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x)))
    {S : Finset (Site d)} (hS : ∀ y ∈ S, y ∈ infiniteCluster rd.ω₀) {f : Site d → ℝ}
    (hf : ∑ y ∈ S, f y = 0) {T : ℝ} (hT : 0 < T) (v : Space d)
    {J n : ℕ} (hn : 1 ≤ n) {κ : Type*} (τ : rd.unrevealed ≃ (Fin J × Fin (n + 1)) ⊕ κ)
    (hopen : ∀ i, rd.ω₀ (rd.selected τ i) = true)
    {ξ yE : Fin J × Fin (n + 1) → Space d}
    (hξ : ∀ i, ξ i = bondIncr (Φ rd.ω₀) (rd.selected τ i))
    (hyE : ∀ i, yE i = rd.unrevealedPos (rd.selected τ i))
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {P ρ lam : ℝ} (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hlam : lam = 2 * (1 + (rd.B : ℝ)))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * ρ ≤ 1 / (1 + (rd.B : ℝ)))
    (hdiag : 2 * P ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2 * ((meshSpacing rd.D : ℝ) ^ d)⁻¹ ≤
      1 / (2 * (1 + (rd.B : ℝ))))
    (hPs : 2 * P ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2 *
      (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ (1 / 128 : ℝ) ≤ 1)
    {MU0 Mw : ℝ} (hMU0 : 0 ≤ MU0) (hMw : 0 ≤ Mw)
    (hU0 : ∀ q : rd.unrevealed, |bondDiff (fun x => ∑ y ∈ S, g x y * f y) q| ≤ MU0)
    (hw0 : ∀ q : rd.unrevealed, |⟪v, bondIncr (Φ rd.ω₀) q⟫| ≤ Mw)
    {g₁ : Space d} {c Cξ A₀ Cmix C5 T₀ Q : ℝ} (hc : 0 < c) (hCξ : 0 ≤ Cξ) (hA₀ : 0 < A₀)
    (hT₀ : 1 ≤ T₀)
    (hUs : 2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * MU0 ≤ Q)
    (hVs : 2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * Mw ≤ c / 2)
    (hmix0 : ∀ b m m', m ≠ m' →
      |mixedKernel g (rd.selected τ (b, m)) (rd.selected τ (b, m')) -
        (⟪ξ (b, m), ξ (b, m')⟫ -
          d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
            ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) /
          (A₀ * dist (yE (b, m)) (yE (b, m')) ^ d)| ≤
        Cmix * T₀ ^ 2 * dist (yE (b, m)) (yE (b, m')) ^ (-(d : ℝ) - 1 / 128))
    (hgrad0 : ∀ i, |bondDiff (fun x => ∑ y ∈ S, g x y * f y) (rd.selected τ i) - ⟪g₁, ξ i⟫| ≤
      C5 * Q)
    {c₀ C₁ ε : ℝ} (hc₀ : 0 ≤ c₀) (hC₁ : 0 ≤ C₁) (hε : 0 ≤ ε)
    (hslots : ∀ (K : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ)
      (U V t : Fin J × Fin (n + 1) → ℝ),
      (∀ b m m', m ≠ m' →
        |K (b, m) (b, m') - (⟪ξ (b, m), ξ (b, m')⟫ -
            d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
              ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) /
            (A₀ / lam * dist (yE (b, m)) (yE (b, m')) ^ d)| ≤
          lam * (Cmix + 1) * T₀ ^ 2 * dist (yE (b, m)) (yE (b, m')) ^ (-(d : ℝ) - 1 / 128)) →
      (∀ i, |U i - ⟪g₁, ξ i⟫| ≤ (C5 + 1) * Q) → (∀ i, V i = ⟪v, ξ i⟫) → (∀ i, |t i| ≤ 1) →
      (∀ i j, i.1 ≠ j.1 → |K i j| ≤ lam * (P + 1) * meshKernel yE (meshSpacing rd.D) d i j) →
      (∀ b, (∀ m, 0 ≤ U (b, m)) ∨ ∀ m, U (b, m) ≤ 0) ∧
      (∀ b, (∀ m, 0 ≤ V (b, m)) ∨ ∀ m, V (b, m) ≤ 0) ∧
      (∀ i, c * ‖g₁‖ / 2 ≤ |U i|) ∧ (∀ i, |U i| ≤ (Cξ + c / 2) * ‖g₁‖) ∧
      (∀ i, c ≤ |V i|) ∧ (∀ i, |V i| ≤ Cξ) ∧
      (∀ b m m', m ≠ m' → c₀ ≤ K (b, m) (b, m')) ∧
      (∀ b m m', m ≠ m' → K (b, m) (b, m') ≤ C₁) ∧
      (∀ i, ∑ j with j.1 ≠ i.1, |t i * K i j| ≤ ε) ∧
      ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤ ((n : ℝ) + 1 - 1) * C₁ + ε)
    {M cU CU cV CV τ₀ : ℝ} (hM : M = T * ‖g₁‖) (hcU : cU = Real.pi * c)
    (hCU : CU = 2 * Real.pi * (Cξ + c / 2)) (hcV : cV = lam * c / 2)
    (hCV : CV = lam * (Cξ + c / 2)) (hτ₀ : τ₀ = 1 / (2 * lam))
    (hq : ((n : ℝ) + 1 - 1) * C₁ + ε ≤ 1 / 4)
    (hπ : ((n + 1).factorial : ℝ) * (CU * M * CV) * C₁ ^ n ≤ Real.pi)
    (htail : ((n : ℝ) + 1) * (CU * M * CV) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
        (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) ≤
      ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * c₀ ^ n / 2)
    (y : κ → Bool) :
    ‖blockExpect (fun b c => if rd.ω₀ (τ.symm (.inl (b, c))) then 1 - p else p)
        (fun X => exp (((2 * Real.pi * linearPhase T v S f (Φ (rd.flipCompletion τ y X)) : ℝ) :
          ℂ) * I))‖ ≤
      ((1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p
          (((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * c₀ ^ n / 2))) ^ J *
        Real.exp (8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε * CV *
          (J * ((n : ℝ) + 1) * (CU * M)))) ^ ((1 : ℝ) / 2 ^ n) := by
  classical
  subst hρ hlam hM hcU hCU hcV hCV hτ₀
  have hB0 : (0 : ℝ) ≤ rd.B := Nat.cast_nonneg _
  set B : ℝ := (rd.B : ℝ) with hB
  have hlam0 : 0 < 2 * (1 + B) := by positivity
  set ρ := meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) with hρ
  set Diam := 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2 with hDiam
  have hsel : Injective (rd.selected τ) := rd.selected_injective τ
  -- the quantities of the second reference at the selected positions
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ, ∀ i j, K₂ i j =
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ j)) (rd.selected τ i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Fin J × Fin (n + 1) → ℝ, ∀ i, U₂ i =
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => bondDiff (fun x => ∑ y ∈ S, g x y * f y) q) (rd.selected τ i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : Fin J × Fin (n + 1) → ℝ, ∀ i, z₂ i =
      ⟪v, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)⟫ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : (Fin J → Fin (n + 1) → Bool) → Fin J × Fin (n + 1) → ℝ, ∀ X i,
      Z X i = -1 * bitIndicator X i *
        ⟪v, bondIncr (Φ (rd.flipCompletion τ y X)) (rd.selected τ i)⟫ := ⟨_, fun _ _ => rfl⟩
  -- the walk system
  have hA := rd.isUnit_det_second τ y hd hg hd₀ hd₀D hP hoff hsmall
  have hdg := fun i => rd.one_sub_kernel_second_bounds τ y hd hg hd₀ hd₀D hP hoff hsmall i
    (hopen i)
  have h2B : 1 / (1 + B) = 2 * (1 / (2 * (1 + B))) := by field_simp
  have hhalf : 1 / (2 * (1 + B)) ≤ 1 := by
    rw [div_le_one hlam0]
    linarith
  have hden : ∀ i, 1 / (2 * (1 + B)) ≤ 1 - K₂ i i ∧ 1 - K₂ i i ≤ 2 := fun i => by
    rw [hK₂]
    obtain ⟨h₁, h₂⟩ := hdg i
    constructor <;> linarith
  have ht : ∀ i, 1 + (if rd.ω₀ (rd.selected τ i) then -1 else 1) *
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ i)) (rd.selected τ i) ≠ 0 := fun i => by
    rw [← hK₂]
    simp only [hopen i, ↓reduceIte]
    have := (hden i).1
    have : 0 < 1 / (2 * (1 + B)) := by positivity
    linarith
  have hw := rd.walk_phase τ y hd ha hθ hg hG hsymm hgood hΦ hS hf T v hA ht
  simp only [hopen, ↓reduceIte] at hw
  obtain ⟨hZ, hΨ⟩ := hw
  simp only [← hK₂, ← hU₂, ← hz₂, ← hZdef] at hZ hΨ
  -- the second reference is close to the first
  have hKpert : ∀ i j, |K₂ i j - mixedKernel g (rd.selected τ i) (rd.selected τ j)| ≤
      2 * P ^ 2 * ρ * (1 + B) ^ 2 *
        meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i) (rd.selected τ j) :=
    fun i j => by
      rw [hK₂]
      exact rd.abs_kernel_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall i j
  have hUpert : ∀ i, |U₂ i - bondDiff (fun x => ∑ y ∈ S, g x y * f y) (rd.selected τ i)| ≤
      2 * P * ρ * (1 + B) ^ 2 * MU0 := fun i => by
    rw [hU₂]
    exact rd.abs_drop_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall
      (fun q' => dropSolve_spec hA _ q') hMU0 hU0 i
  have hΦ₀ : IsCoordinateLift rd.ω₀ 0 (Φ rd.ω₀) := by
    have := hΦ fun q => rd.ω₀ q
    rwa [show rd.completion (fun q => rd.ω₀ q) = rd.ω₀ from overwrite_restrict _ _] at this
  have hzpert : ∀ i, |z₂ i - ⟪v, ξ i⟫| ≤ 2 * P * ρ * (1 + B) ^ 2 * Mw := fun i => by
    rw [hz₂, hξ]
    exact rd.abs_drop_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall
      (z := fun q => ⟪v, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) q⟫)
      (w := fun q => ⟪v, bondIncr (Φ rd.ω₀) q⟫)
      (fun q' => rd.inner_dropSystem_completion hd ha hθ hg hG hgood
        (flipConfig τ (fun q => rd.ω₀ q) (fun _ _ => false) y) hΦ₀ (hΦ _) v q') hMw hw0 i
  have hd₀1 : (1 : ℝ) ≤ meshSpacing rd.D := by
    have : 0 < meshSpacing rd.D := by exact_mod_cast hd₀
    exact_mod_cast this
  have hX0 : 0 ≤ 2 * P ^ 2 * ρ * (1 + B) ^ 2 := by
    have : 0 ≤ ρ := by
      have hl : 0 ≤ Real.log (Diam / meshSpacing rd.D) :=
        Real.log_nonneg ((one_le_div hd₀).2 hd₀D)
      have hl' : 0 ≤ 2 + 2 * Real.log (Diam / meshSpacing rd.D) := by linarith
      rw [hρ, meshBound]
      exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hl')
        (by positivity))
    positivity
  have hPs' : 2 * P ^ 2 * ρ * (1 + B) ^ 2 ≤ 1 := by
    have h1 : 1 ≤ Diam ^ (1 / 128 : ℝ) := Real.one_le_rpow (hd₀1.trans hd₀D) (by norm_num)
    calc 2 * P ^ 2 * ρ * (1 + B) ^ 2 = 2 * P ^ 2 * ρ * (1 + B) ^ 2 * 1 := (mul_one _).symm
      _ ≤ 2 * P ^ 2 * ρ * (1 + B) ^ 2 * Diam ^ (1 / 128 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hX0
      _ ≤ 1 := hPs
  -- the rescaled walk system
  obtain ⟨t', ht'⟩ : ∃ t' : Fin J × Fin (n + 1) → ℝ, ∀ i,
      t' i = -1 / (1 + -1 * K₂ i i) / (2 * (1 + B)) := ⟨_, fun _ => rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ, ∀ i j,
      K' i j = 2 * (1 + B) * K₂ i j := ⟨_, fun _ _ => rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V' : Fin J × Fin (n + 1) → ℝ, ∀ i, V' i = 2 * (1 + B) * z₂ i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U' : Fin J × Fin (n + 1) → ℝ, ∀ i, U' i = -(2 * Real.pi * T * U₂ i) :=
    ⟨_, fun _ => rfl⟩
  have hD' : ∀ i, 1 / (2 * (1 + B)) ≤ 1 + -1 * K₂ i i := fun i => by linarith [(hden i).1]
  have hD'pos : ∀ i, 0 < 1 + -1 * K₂ i i := fun i =>
    lt_of_lt_of_le (by positivity) (hD' i)
  have ht'abs : ∀ i, |t' i| = 1 / ((1 + -1 * K₂ i i) * (2 * (1 + B))) := fun i => by
    rw [ht', abs_div, abs_div, abs_neg, abs_one, abs_of_pos (hD'pos i), abs_of_pos hlam0,
      div_div]
  have ht'le : ∀ i, |t' i| ≤ 1 := fun i => by
    rw [ht'abs, div_le_one (mul_pos (hD'pos i) hlam0)]
    exact (div_le_iff₀ hlam0).1 (hD' i)
  have ht'lo : ∀ i, 1 / (2 * (2 * (1 + B))) ≤ |t' i| := fun i => by
    rw [ht'abs]
    exact one_div_le_one_div_of_le (mul_pos (hD'pos i) hlam0)
      (mul_le_mul_of_nonneg_right (by linarith [(hden i).2]) hlam0.le)
  have hZ' : ∀ X i, Z X i = t' i * bitIndicator X i *
      (V' i - ∑ j ∈ univ.erase i, K' i j * Z X j) := fun X i => by
    have e : ∑ j ∈ univ.erase i, K' i j * Z X j =
        2 * (1 + B) * ∑ j ∈ univ.erase i, K₂ i j * Z X j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hK']; ring
    conv_lhs => rw [hZ X i]
    rw [ht', hV', e]
    have := (hD'pos i).ne'
    field_simp
  have hΨ' : ∀ X, 2 * Real.pi * linearPhase T v S f (Φ (rd.flipCompletion τ y X)) =
      2 * Real.pi * linearPhase T v S f (Φ (rd.flipCompletion τ y fun _ _ => false)) +
        ∑ i, U' i * Z X i := fun X => by
    rw [hΨ X]
    simp only [hU']
  -- the hypotheses of the slot placement
  have hCnn : ∀ i j, 0 ≤ meshKernel yE (meshSpacing rd.D) d i j := fun i j =>
    inv_nonneg.2 (pow_nonneg (le_max_of_le_left hd₀.le) _)
  have hCeq : ∀ i j, meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i)
      (rd.selected τ j) = meshKernel yE (meshSpacing rd.D) d i j := fun i j => by
    simp only [meshKernel, hyE]
  have hmixK : ∀ b m m', m ≠ m' →
      |K' (b, m) (b, m') - (⟪ξ (b, m), ξ (b, m')⟫ -
          d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
            ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) /
          (A₀ / (2 * (1 + B)) * dist (yE (b, m)) (yE (b, m')) ^ d)| ≤
        2 * (1 + B) * (Cmix + 1) * T₀ ^ 2 *
          dist (yE (b, m)) (yE (b, m')) ^ (-(d : ℝ) - 1 / 128) := by
    intro b m m' hmm
    have hne : rd.selected τ (b, m) ≠ rd.selected τ (b, m') := fun h =>
      hmm (Prod.ext_iff.1 (hsel h)).2
    have hm := hmix0 b m m' hmm
    have hp := hKpert (b, m) (b, m')
    rw [hCeq] at hp
    simp only [meshKernel] at hp
    have hr0 : (meshSpacing rd.D : ℝ) ≤ dist (yE (b, m)) (yE (b, m')) := by
      rw [hyE, hyE]
      exact rd.meshSpacing_le_dist (rd.selected τ (b, m)).2 (rd.selected τ (b, m')).2
        fun h => hne (Subtype.ext h)
    have hrD : dist (yE (b, m)) (yE (b, m')) ≤ Diam := by
      rw [hyE, hyE]
      exact rd.dist_le_of_mem_unrevealed (rd.selected τ (b, m)).2 (rd.selected τ (b, m')).2
    generalize hmn : (⟪ξ (b, m), ξ (b, m')⟫ -
          d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
            ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) = mn
      at hm ⊢
    generalize hr : dist (yE (b, m)) (yE (b, m')) = r at hm hp hr0 hrD ⊢
    have hrpos : 0 < r := lt_of_lt_of_le hd₀ hr0
    have hX := mul_inv_max_pow_le_mul_rpow (d₀ := (meshSpacing rd.D : ℝ)) (n := d)
      (Y := T₀ ^ 2) hX0 hrpos hrD (hPs.trans (one_le_pow₀ hT₀))
    have hsplit : mn / (A₀ / (2 * (1 + B)) * r ^ d) = 2 * (1 + B) * (mn / (A₀ * r ^ d)) := by
      have : r ^ d ≠ 0 := pow_ne_zero _ hrpos.ne'
      field_simp
    rw [hK', hsplit, ← mul_sub, abs_mul, abs_of_pos hlam0]
    have h3 := abs_sub_le (K₂ (b, m) (b, m'))
      (mixedKernel g (rd.selected τ (b, m)) (rd.selected τ (b, m'))) (mn / (A₀ * r ^ d))
    have h4 : 0 ≤ r ^ (-(d : ℝ) - 1 / 128) := Real.rpow_nonneg hrpos.le _
    calc 2 * (1 + B) * |K₂ (b, m) (b, m') - mn / (A₀ * r ^ d)| ≤
          2 * (1 + B) * (T₀ ^ 2 * r ^ (-(d : ℝ) - 1 / 128) +
            Cmix * T₀ ^ 2 * r ^ (-(d : ℝ) - 1 / 128)) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam0.le
      _ = 2 * (1 + B) * (Cmix + 1) * T₀ ^ 2 * r ^ (-(d : ℝ) - 1 / 128) := by ring
  have hgradU : ∀ i, |U₂ i - ⟪g₁, ξ i⟫| ≤ (C5 + 1) * Q := fun i => by
    have h3 := abs_sub_le (U₂ i) (bondDiff (fun x => ∑ y ∈ S, g x y * f y) (rd.selected τ i))
      ⟪g₁, ξ i⟫
    linarith [hUpert i, hgrad0 i]
  have hinterK : ∀ i j, i.1 ≠ j.1 →
      |K' i j| ≤ 2 * (1 + B) * (P + 1) * meshKernel yE (meshSpacing rd.D) d i j := by
    intro i j hij
    have hne : rd.selected τ i ≠ rd.selected τ j := fun h => hij (congrArg Prod.fst (hsel h))
    have h0 := hoff _ _ hne
    have h1 := hKpert i j
    rw [hCeq] at h0 h1
    have h2 := abs_sub_abs_le_abs_sub (K₂ i j) (mixedKernel g (rd.selected τ i)
      (rd.selected τ j))
    have h5 : 2 * P ^ 2 * ρ * (1 + B) ^ 2 * meshKernel yE (meshSpacing rd.D) d i j ≤
        1 * meshKernel yE (meshSpacing rd.D) d i j :=
      mul_le_mul_of_nonneg_right hPs' (hCnn i j)
    rw [hK', abs_mul, abs_of_pos hlam0, mul_assoc (2 * (1 + B))]
    exact mul_le_mul_of_nonneg_left (by linarith) hlam0.le
  obtain ⟨hUsg, hVsg, hUlo, hUhi, hVlo, hVhi, hKlo, hKhi, hinter, hrow⟩ :=
    hslots K' U₂ (fun i => ⟪v, ξ i⟫) t' hmixK hgradU (fun _ => rfl) ht'le hinterK
  -- the drops `U'` and `V'` of the walk
  have h2πT : 0 < 2 * Real.pi * T := by positivity
  have hU'abs : ∀ i, |U' i| = 2 * Real.pi * T * |U₂ i| := fun i => by
    rw [hU', abs_neg, abs_mul, abs_of_pos h2πT]
  have hU'sg : ∀ b, (∀ m, 0 ≤ U' (b, m)) ∨ ∀ m, U' (b, m) ≤ 0 := fun b => by
    rcases hUsg b with h | h
    · exact Or.inr fun m => by rw [hU']; exact neg_nonpos.2 (mul_nonneg h2πT.le (h m))
    · exact Or.inl fun m => by
        rw [hU']; exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h2πT.le (h m))
  have hU'lo : ∀ i, Real.pi * c * (T * ‖g₁‖) ≤ |U' i| := fun i => by
    rw [hU'abs]
    calc Real.pi * c * (T * ‖g₁‖) = 2 * Real.pi * T * (c * ‖g₁‖ / 2) := by ring
      _ ≤ 2 * Real.pi * T * |U₂ i| := mul_le_mul_of_nonneg_left (hUlo i) h2πT.le
  have hU'hi : ∀ i, |U' i| ≤ 2 * Real.pi * (Cξ + c / 2) * (T * ‖g₁‖) := fun i => by
    rw [hU'abs]
    calc 2 * Real.pi * T * |U₂ i| ≤ 2 * Real.pi * T * ((Cξ + c / 2) * ‖g₁‖) :=
          mul_le_mul_of_nonneg_left (hUhi i) h2πT.le
      _ = 2 * Real.pi * (Cξ + c / 2) * (T * ‖g₁‖) := by ring
  obtain ⟨hz₂sg, hz₂lo, hz₂hi⟩ := sign_bounds_of_abs_sub_le (U' := z₂) (δ := c / 2) hVsg hVlo
    hVhi (by linarith) fun i => (hzpert i).trans hVs
  have hV'abs : ∀ i, |V' i| = 2 * (1 + B) * |z₂ i| := fun i => by
    rw [hV', abs_mul, abs_of_pos hlam0]
  have hV'sg : ∀ b, (∀ m, 0 ≤ V' (b, m)) ∨ ∀ m, V' (b, m) ≤ 0 := fun b => by
    rcases hz₂sg b with h | h
    · exact Or.inl fun m => by rw [hV']; exact mul_nonneg hlam0.le (h m)
    · exact Or.inr fun m => by rw [hV']; exact mul_nonpos_of_nonneg_of_nonpos hlam0.le (h m)
  have hV'lo : ∀ i, 2 * (1 + B) * c / 2 ≤ |V' i| := fun i => by
    rw [hV'abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hz₂lo i]) hlam0.le
  have hV'hi : ∀ i, |V' i| ≤ 2 * (1 + B) * (Cξ + c / 2) := fun i => by
    rw [hV'abs]
    exact mul_le_mul_of_nonneg_left (hz₂hi i) hlam0.le
  have hβ : ∀ l, |t' l * V' l| ≤ 2 * (1 + B) * (Cξ + c / 2) := fun l => by
    rw [abs_mul]
    calc |t' l| * |V' l| ≤ 1 * (2 * (1 + B) * (Cξ + c / 2)) :=
          mul_le_mul (ht'le l) (hV'hi l) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- the Bernoulli cancellation for the walk phase
  have hpr : ∀ b c, (if rd.ω₀ (τ.symm (.inl (b, c))) then 1 - p else p) = p ∨
      (if rd.ω₀ (τ.symm (.inl (b, c))) then 1 - p else p) = 1 - p := fun b c => by
    split <;> simp
  have hq0 : 0 ≤ ((n : ℝ) + 1 - 1) * C₁ + ε := by
    have : ((n : ℝ) + 1 - 1) = n := by ring
    rw [this]
    positivity
  have key := norm_blockExpect_exp_walk_phase_le (t := t') (U := U') (V := V') (K := K')
    (τ₀ := 1 / (2 * (2 * (1 + B)))) (c₀ := c₀) (C₀ := C₁)
    (mU := Real.pi * c * (T * ‖g₁‖)) (MU := 2 * Real.pi * (Cξ + c / 2) * (T * ‖g₁‖))
    (mV := 2 * (1 + B) * c / 2) (MV := 2 * (1 + B) * (Cξ + c / 2))
    (q := ((n : ℝ) + 1 - 1) * C₁ + ε) (ε := ε) (β := 2 * (1 + B) * (Cξ + c / 2))
    (δ := ((n + 1).factorial : ℝ) * (Real.pi * c * (T * ‖g₁‖) * (2 * (1 + B) * c / 2)) *
      (1 / (2 * (2 * (1 + B)))) ^ (n + 1) * c₀ ^ n) (p := p) hn hp₀.le hp₁.le _ hpr
    hU'sg hV'sg (by positivity) hU'lo hU'hi (by positivity) hV'lo hV'hi hc₀ hKlo hKhi
    (by positivity) ht'lo ht'le hq hrow hinter hβ (by positivity) le_rfl hπ htail Z hZ' hΨ'
  refine key.trans (Real.rpow_le_rpow ?_ ?_ (by positivity))
  · have := one_half_le_one_sub_pow_mul n (δ := ((n + 1).factorial : ℝ) *
      (Real.pi * c * (T * ‖g₁‖) * (2 * (1 + B) * c / 2)) * (1 / (2 * (2 * (1 + B)))) ^ (n + 1) *
        c₀ ^ n / 2) hp₀.le hp₁.le
    exact mul_nonneg (pow_nonneg (by linarith) J) (Real.exp_pos _).le
  · have hA' := one_half_le_one_sub_pow_mul n (δ := ((n + 1).factorial : ℝ) *
      (Real.pi * c * (T * ‖g₁‖) * (2 * (1 + B) * c / 2)) * (1 / (2 * (2 * (1 + B)))) ^ (n + 1) *
        c₀ ^ n / 2) hp₀.le hp₁.le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ?_))
      (pow_nonneg (by linarith) J)
    · have := sum_abs_le_of_abs_le hU'hi
      push_cast at this
      exact this
    · have h2q : 0 ≤ (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) := pow_nonneg (by linarith) _
      have hCV : 0 ≤ 2 * (1 + B) * (Cξ + c / 2) := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h2q) hε) hCV

end RevealData

end SandpileBall
