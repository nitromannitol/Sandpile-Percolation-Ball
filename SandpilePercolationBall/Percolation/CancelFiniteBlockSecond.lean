import SandpilePercolationBall.Percolation.CancelFiniteKilledPerturb

/-!
# The cancellation for a finite family of charges: the configuration `ω₂`

For the phase `2π (⟨φ, H⟩_Q + ∑_z ⟨f_z, b_z · Φ⟩)` of Section 3.4, fix data `RevealData`, a
splitting `τ` of the bonds that may be changed into selected bonds and remaining bonds, and a state
`y` of the remaining bonds, and let `ω₂` be the configuration with the selected bonds of `ω₀` and
the remaining bonds in the state `y`. Besides the mixed kernel `K` of the reference, the phase
involves the kernel `K^D` of the Green function of a finite set `D`. With `ρ = meshBound d d₀ Diam`
and the mesh kernel `C`, the quantities of `ω₂` at the selected bonds are close to those of the
reference:

* the kernels: `|K^D₂ i j - K₂ i j| ≤ (2 P_D² ρ (1 + B)² + e + 2 P² ρ (1 + B)²) C i j` when
  `|K^D - K| ≤ e C` (`RevealData.abs_killed_second_sub_second_le`);
* the drops of the potentials: the drops `U^D₂` and `U₂` differ by at most
  `2 P_D ρ (1 + B)² (M + e) + e + 2 P ρ (1 + B)² M` when `|U⁰| ≤ M` and `|U^D - U⁰| ≤ e`
  (`RevealData.abs_killed_drop_second_sub_le`);
* the projected drops `⟪u, D Φ(ω₂)⟫` of the harmonic coordinates and the drops `D H(ω₂)`
  (`RevealData.abs_inner_second_sub_le`, `RevealData.abs_inner_second_le`,
  `RevealData.abs_bondDiff_second_sub_le_killed`,
  `RevealData.abs_bondDiff_second_sub_inner_le`);
* the drops of a finite family of potentials: `∑_z |U^z₂| ≤ 2 ∑_z M_z`
  (`RevealData.sum_abs_drop_second_le`).
-/

open Finset Function
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The mesh bound `meshBound n d₀ Diam` is nonnegative when `0 < d₀ ≤ Diam`. -/
lemma meshBound_nonneg_of_le {n : ℕ} {d₀ Diam : ℝ} (hd₀ : 0 < d₀) (hdD : d₀ ≤ Diam) :
    0 ≤ meshBound n d₀ Diam := by
  have hl : 0 ≤ Real.log (Diam / d₀) := Real.log_nonneg ((one_le_div hd₀).2 hdD)
  have hl' : 0 ≤ 2 + 2 * Real.log (Diam / d₀) := by linarith
  rw [meshBound]
  exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hl')
    (by positivity))

namespace RevealData

variable (rd : RevealData d) {J k : ℕ} {κ : Type*} (τ : rd.unrevealed ≃ (Fin J × Fin k) ⊕ κ)
  (y : κ → Bool)

/-- **The kernels of `ω₂`.** If `|K^D p q - K p q| ≤ e C p q` on the bonds that may be changed,
then between selected bonds
`|K^D₂ i j - K₂ i j| ≤ (2 P_D² ρ (1 + B)² + e + 2 P² ρ (1 + B)²) C i j`. -/
theorem abs_killed_second_sub_second_le (hd : 2 ≤ d) {a : ℝ} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {ρ : ℝ}
    (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) {P PK eK₁ : ℝ} (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * ρ ≤ 1 / (1 + (rd.B : ℝ))) {Dc : Finset (Site d)} (hPK : 0 ≤ PK)
    (hoffK : ∀ p q : rd.unrevealed, p ≠ q → |killedKernel rd.ω₀ Dc p q| ≤
      PK * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hdiagK : ∀ (ω' : Config d) (q : rd.unrevealed),
      1 / (1 + (rd.B : ℝ)) ≤ 1 + killedKernel rd.ω₀ Dc q q * flipSign rd.ω₀ ω' q)
    (hsmallK : 2 * PK * ρ ≤ 1 / (1 + (rd.B : ℝ)))
    (hKK : ∀ p q : rd.unrevealed, |killedKernel rd.ω₀ Dc p q - mixedKernel g p q| ≤
      eK₁ * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q) (i j : Fin J × Fin k) :
    |dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => killedKernel rd.ω₀ Dc q (rd.selected τ j)) (rd.selected τ i) -
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ j)) (rd.selected τ i)| ≤
      (2 * PK ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2 + eK₁ + 2 * P ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2) *
        meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i) (rd.selected τ j) := by
  subst hρ
  obtain ⟨h1, h2⟩ :=
    abs_le.1 (rd.abs_killedKernel_second_sub_le τ y hd₀ hd₀D hPK hoffK hdiagK hsmallK i j)
  obtain ⟨h3, h4⟩ := abs_le.1 (rd.abs_kernel_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall i j)
  obtain ⟨h5, h6⟩ := abs_le.1 (hKK (rd.selected τ i) (rd.selected τ j))
  rw [abs_le]
  constructor <;> linarith

/-- **The drops of `ω₂` for the two kernels.** If `|U⁰| ≤ M` and `|U^D - U⁰| ≤ e` on the bonds
that may be changed, then the solutions `U^D₂` and `U₂` of the systems for the drops of `ω₂`
with the kernel `K^D` and the mixed kernel satisfy, at the selected bonds,
`|U^D₂ - U₂| ≤ 2 P_D ρ (1 + B)² (M + e) + e + 2 P ρ (1 + B)² M`. -/
theorem abs_killed_drop_second_sub_le (hd : 2 ≤ d) {a : ℝ} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {ρ : ℝ}
    (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) {P PK : ℝ} (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * ρ ≤ 1 / (1 + (rd.B : ℝ))) {Dc : Finset (Site d)} (hPK : 0 ≤ PK)
    (hoffK : ∀ p q : rd.unrevealed, p ≠ q → |killedKernel rd.ω₀ Dc p q| ≤
      PK * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hdiagK : ∀ (ω' : Config d) (q : rd.unrevealed),
      1 / (1 + (rd.B : ℝ)) ≤ 1 + killedKernel rd.ω₀ Dc q q * flipSign rd.ω₀ ω' q)
    (hsmallK : 2 * PK * ρ ≤ 1 / (1 + (rd.B : ℝ))) {U0 UD : rd.unrevealed → ℝ} {MU0 eU : ℝ}
    (hMU0 : 0 ≤ MU0) (heU : 0 ≤ eU) (hU0 : ∀ q, |U0 q| ≤ MU0) (hUD : ∀ q, |UD q - U0 q| ≤ eU)
    (i : Fin J × Fin k) :
    |dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q) UD
        (rd.selected τ i) -
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q) U0
        (rd.selected τ i)| ≤
      2 * PK * ρ * (1 + (rd.B : ℝ)) ^ 2 * (MU0 + eU) + eU +
        2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * MU0 := by
  subst hρ
  have hAD := rd.isUnit_det_second_killed τ y hd₀ hd₀D hPK hoffK hdiagK hsmallK
  have hA := rd.isUnit_det_second τ y hd hg hd₀ hd₀D hP hoff hsmall
  have hUDb : ∀ q, |UD q| ≤ MU0 + eU := fun q => by
    have := abs_sub_abs_le_abs_sub (UD q) (U0 q)
    linarith [hU0 q, hUD q]
  obtain ⟨h1, h2⟩ := abs_le.1 (rd.abs_drop_second_sub_le_killed τ y hd₀ hd₀D hPK hoffK hdiagK
    hsmallK (fun q' => dropSolve_spec hAD UD q') (by linarith) hUDb i)
  obtain ⟨h3, h4⟩ := abs_le.1 (rd.abs_drop_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall
    (fun q' => dropSolve_spec hA U0 q') hMU0 hU0 i)
  obtain ⟨h5, h6⟩ := abs_le.1 (hUD (rd.selected τ i))
  rw [abs_le]
  constructor <;> linarith

/-- **Projected drops of the harmonic coordinates of `ω₂`.** If `|⟪u, D_q Φ(ω₀)⟫| ≤ M` on the bonds
that may be changed, then at the selected bonds
`|⟪u, D Φ(ω₂)⟫ - ⟪u, D Φ(ω₀)⟫| ≤ 2 P ρ (1 + B)² M`. -/
theorem abs_inner_second_sub_le (hd : 2 ≤ d) {a θ C₀ Cg T₀g : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {Tg : Site d → ℝ}
    (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg) {zc : Site d}
    (hgood : ∀ s ≥ T₀g, IsGoodScale rd.ω₀ θ C₀ Tg zc s) {Φ : Config d → Site d → Space d}
    (hΦ : ∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x))) {ρ : ℝ}
    (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) {P : ℝ} (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * ρ ≤ 1 / (1 + (rd.B : ℝ))) (u : Space d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ q : rd.unrevealed, |⟪u, bondIncr (Φ rd.ω₀) q⟫| ≤ M) (i : Fin J × Fin k) :
    |⟪u, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)⟫ -
        ⟪u, bondIncr (Φ rd.ω₀) (rd.selected τ i)⟫| ≤
      2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * M := by
  subst hρ
  have hΦ₀ : IsCoordinateLift rd.ω₀ 0 (Φ rd.ω₀) := by
    have := hΦ fun q => rd.ω₀ q
    rwa [show rd.completion (fun q => rd.ω₀ q) = rd.ω₀ from overwrite_restrict _ _] at this
  exact rd.abs_drop_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall
    (z := fun q => ⟪u, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) q⟫)
    (w := fun q => ⟪u, bondIncr (Φ rd.ω₀) q⟫)
    (fun q' => rd.inner_dropSystem_completion hd ha hθ hg hG hgood
      (flipConfig τ (fun q => rd.ω₀ q) (fun _ _ => false) y) hΦ₀ (hΦ _) u q') hM0 hM i

/-- **Drops of `H` on `ω₂`.** Let `H ω` agree with `H ω₀` off a finite set `D` of sites of the
infinite cluster and satisfy `-Δ_ω H ω = -Δ_{ω₀} H ω₀` on `D` for every configuration `ω`
differing from `ω₀` on the bonds that may be changed. If `|D_q H ω₀| ≤ M` on these bonds, then at
the selected bonds `|D H(ω₂) - D H(ω₀)| ≤ 2 P_D ρ (1 + B)² M`. -/
theorem abs_bondDiff_second_sub_le_killed {ρ : ℝ}
    (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) {PK : ℝ}
    {Dc : Finset (Site d)} (hDc : (Dc : Set (Site d)) ⊆ infiniteCluster rd.ω₀) (hPK : 0 ≤ PK)
    (hoffK : ∀ p q : rd.unrevealed, p ≠ q → |killedKernel rd.ω₀ Dc p q| ≤
      PK * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hdiagK : ∀ (ω' : Config d) (q : rd.unrevealed),
      1 / (1 + (rd.B : ℝ)) ≤ 1 + killedKernel rd.ω₀ Dc q q * flipSign rd.ω₀ ω' q)
    (hsmallK : 2 * PK * ρ ≤ 1 / (1 + (rd.B : ℝ))) {H : Config d → Site d → ℝ}
    (hext : ∀ x : rd.unrevealed → Bool, ∀ z, z ∉ Dc → H (rd.completion x) z = H rd.ω₀ z)
    (hL : ∀ x : rd.unrevealed → Bool, ∀ z ∈ Dc,
      laplacian (rd.completion x) (H (rd.completion x)) z = laplacian rd.ω₀ (H rd.ω₀) z)
    {MH : ℝ} (hMH0 : 0 ≤ MH) (hMH : ∀ q : rd.unrevealed, |bondDiff (H rd.ω₀) q| ≤ MH)
    (i : Fin J × Fin k) :
    |bondDiff (H (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i) -
        bondDiff (H rd.ω₀) (rd.selected τ i)| ≤
      2 * PK * ρ * (1 + (rd.B : ℝ)) ^ 2 * MH := by
  subst hρ
  exact rd.abs_drop_second_sub_le_killed τ y hd₀ hd₀D hPK hoffK hdiagK hsmallK
    (z := fun q => bondDiff (H (rd.flipCompletion τ y fun _ _ => false)) q)
    (w := fun q => bondDiff (H rd.ω₀) q)
    (fun q' => dropSystem_dirichlet hDc Subtype.val_injective
      (fun _ hj => rd.completion_apply_of_notMem
        (flipConfig τ (fun q => rd.ω₀ q) (fun _ _ => false) y) hj) (hext _) (hL _) q')
    hMH0 hMH i

/-- **Size of the projected drops of `ω₂`.** If `|⟪u, D_q Φ(ω₀)⟫| ≤ M` on the bonds that may be
changed and `2 P ρ (1 + B)² ≤ 1`, then `|⟪u, D Φ(ω₂)⟫| ≤ 2 M` at the selected bonds. -/
theorem abs_inner_second_le (hd : 2 ≤ d) {a θ C₀ Cg T₀g : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {Tg : Site d → ℝ}
    (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg) {zc : Site d}
    (hgood : ∀ s ≥ T₀g, IsGoodScale rd.ω₀ θ C₀ Tg zc s) {Φ : Config d → Site d → Space d}
    (hΦ : ∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x))) {ρ : ℝ}
    (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) {P : ℝ} (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * ρ ≤ 1 / (1 + (rd.B : ℝ))) (hPρ : 2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 ≤ 1)
    (u : Space d) {M : ℝ} (hM : ∀ q : rd.unrevealed, |⟪u, bondIncr (Φ rd.ω₀) q⟫| ≤ M)
    (i : Fin J × Fin k) :
    |⟪u, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)⟫| ≤ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (rd.selected τ i))
  have h1 := rd.abs_inner_second_sub_le τ y hd ha hθ hg hG hgood hΦ hρ hd₀ hd₀D hP hoff hsmall
    u hM0 hM i
  have h2 := hM (rd.selected τ i)
  have h3 := mul_le_mul_of_nonneg_right hPρ hM0
  have h4 := abs_sub_abs_le_abs_sub
    ⟪u, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)⟫
    ⟪u, bondIncr (Φ rd.ω₀) (rd.selected τ i)⟫
  linarith

/-- **Drops of `H` on `ω₂`, compared with a slope.** Under the hypotheses of
`RevealData.abs_bondDiff_second_sub_le_killed` and `RevealData.abs_inner_second_sub_le`, if
`|D_q H(ω₀)| ≤ M_H`, `|D_q H(ω₀) - ⟪h, D_q Φ(ω₀)⟫| ≤ E` and `|⟪h, D_q Φ(ω₀)⟫| ≤ M_h` on the bonds
that may be changed, then at the selected bonds, with
`E_H = 2 P_D ρ (1 + B)² M_H + E + 2 P ρ (1 + B)² M_h`,
`|D H(ω₂) - ⟪h, D Φ(ω₂)⟫| ≤ E_H` and `|D H(ω₂)| ≤ 2 E_H + |⟪h, D Φ(ω₀)⟫|`. -/
theorem abs_bondDiff_second_sub_inner_le (hd : 2 ≤ d) {a θ C₀ Cg T₀g : ℝ} (ha : 0 < a)
    (hθ : 0 < θ) {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a rd.ω₀ g)
    {Tg : Site d → ℝ} (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg) {zc : Site d}
    (hgood : ∀ s ≥ T₀g, IsGoodScale rd.ω₀ θ C₀ Tg zc s) {Φ : Config d → Site d → Space d}
    (hΦ : ∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x))) {ρ : ℝ}
    (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) {P PK : ℝ} (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * ρ ≤ 1 / (1 + (rd.B : ℝ))) {Dc : Finset (Site d)}
    (hDc : (Dc : Set (Site d)) ⊆ infiniteCluster rd.ω₀) (hPK : 0 ≤ PK)
    (hoffK : ∀ p q : rd.unrevealed, p ≠ q → |killedKernel rd.ω₀ Dc p q| ≤
      PK * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hdiagK : ∀ (ω' : Config d) (q : rd.unrevealed),
      1 / (1 + (rd.B : ℝ)) ≤ 1 + killedKernel rd.ω₀ Dc q q * flipSign rd.ω₀ ω' q)
    (hsmallK : 2 * PK * ρ ≤ 1 / (1 + (rd.B : ℝ))) {H : Config d → Site d → ℝ}
    (hext : ∀ x : rd.unrevealed → Bool, ∀ z, z ∉ Dc → H (rd.completion x) z = H rd.ω₀ z)
    (hL : ∀ x : rd.unrevealed → Bool, ∀ z ∈ Dc,
      laplacian (rd.completion x) (H (rd.completion x)) z = laplacian rd.ω₀ (H rd.ω₀) z)
    {h : Space d} {MH Etan Mhξ : ℝ} (hMH : ∀ q : rd.unrevealed, |bondDiff (H rd.ω₀) q| ≤ MH)
    (htan : ∀ q : rd.unrevealed, |bondDiff (H rd.ω₀) q - ⟪h, bondIncr (Φ rd.ω₀) q⟫| ≤ Etan)
    (hMhξ : ∀ q : rd.unrevealed, |⟪h, bondIncr (Φ rd.ω₀) q⟫| ≤ Mhξ) (i : Fin J × Fin k) :
    |bondDiff (H (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i) -
        ⟪h, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)⟫| ≤
      2 * PK * ρ * (1 + (rd.B : ℝ)) ^ 2 * MH + Etan + 2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * Mhξ ∧
    |bondDiff (H (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)| ≤
      2 * (2 * PK * ρ * (1 + (rd.B : ℝ)) ^ 2 * MH + Etan +
        2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * Mhξ) + |⟪h, bondIncr (Φ rd.ω₀) (rd.selected τ i)⟫| := by
  have hMH0 : 0 ≤ MH := (abs_nonneg _).trans (hMH (rd.selected τ i))
  have hEt0 : 0 ≤ Etan := (abs_nonneg _).trans (htan (rd.selected τ i))
  have hMhξ0 : 0 ≤ Mhξ := (abs_nonneg _).trans (hMhξ (rd.selected τ i))
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact meshBound_nonneg_of_le hd₀ hd₀D
  obtain ⟨h1, h2⟩ := abs_le.1 (rd.abs_bondDiff_second_sub_le_killed τ y hρ hd₀ hd₀D hDc hPK
    hoffK hdiagK hsmallK hext hL hMH0 hMH i)
  obtain ⟨h3, h4⟩ := abs_le.1 (rd.abs_inner_second_sub_le τ y hd ha hθ hg hG hgood hΦ hρ hd₀
    hd₀D hP hoff hsmall h hMhξ0 hMhξ i)
  obtain ⟨h5, h6⟩ := abs_le.1 (htan (rd.selected τ i))
  obtain ⟨h8, h9⟩ := abs_le.1 (le_refl |⟪h, bondIncr (Φ rd.ω₀) (rd.selected τ i)⟫|)
  have h10 : 0 ≤ 2 * PK * ρ * (1 + (rd.B : ℝ)) ^ 2 * MH :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hρ0) (sq_nonneg _)) hMH0
  rw [abs_le, abs_le]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Drops of a finite family of potentials on `ω₂`.** If `|w_z q| ≤ M_z` on the bonds that may
be changed for `z ∈ Zs`, `∑_z M_z ≤ M_Z` and `2 P ρ (1 + B)² ≤ 1`, then the solutions of the
systems for the drops of `ω₂` with the right-hand sides `w_z` satisfy `∑_z |U^z₂| ≤ 2 M_Z` at
every selected bond. -/
theorem sum_abs_drop_second_le (hd : 2 ≤ d) {a : ℝ} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {ρ : ℝ}
    (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) {P : ℝ} (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * ρ ≤ 1 / (1 + (rd.B : ℝ)))
    (hPρ : 2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 ≤ 1) {β : Type*} (Zs : Finset β)
    {w : β → rd.unrevealed → ℝ} {Mz : β → ℝ} {MZ : ℝ} (hw : ∀ z ∈ Zs, ∀ q, |w z q| ≤ Mz z)
    (hMZ : ∑ z ∈ Zs, Mz z ≤ MZ) (i : Fin J × Fin k) :
    ∑ z ∈ Zs, |dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q) (w z)
        (rd.selected τ i)| ≤ 2 * MZ := by
  subst hρ
  have hA := rd.isUnit_det_second τ y hd hg hd₀ hd₀D hP hoff hsmall
  have hz : ∀ z ∈ Zs, |dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q) (w z)
      (rd.selected τ i)| ≤ 2 * Mz z := fun z hz => by
    have hM0 : 0 ≤ Mz z := (abs_nonneg _).trans (hw z hz (rd.selected τ i))
    have h1 := rd.abs_drop_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall
      (fun q' => dropSolve_spec hA (w z) q') hM0 (hw z hz) i
    have h2 := abs_sub_abs_le_abs_sub (dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q) (w z)
      (rd.selected τ i)) (w z (rd.selected τ i))
    have h3 := hw z hz (rd.selected τ i)
    have h4 := mul_le_mul_of_nonneg_right hPρ hM0
    linarith
  calc _ ≤ ∑ z ∈ Zs, 2 * Mz z := sum_le_sum hz
    _ = 2 * ∑ z ∈ Zs, Mz z := (mul_sum _ _ _).symm
    _ ≤ 2 * MZ := by linarith

end RevealData

end SandpileBall
