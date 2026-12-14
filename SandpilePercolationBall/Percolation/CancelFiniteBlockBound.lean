import SandpilePercolationBall.Percolation.CancelFiniteBlockCore
import SandpilePercolationBall.Percolation.CancelFiniteBlockKernel
import SandpilePercolationBall.Percolation.CancelFiniteBlockPhase
import SandpilePercolationBall.Percolation.CancelFiniteBlockSecond

/-!
# The cancellation for a finite family of poles: the bound

Section 5 of the proof, the end of the proof of `(cancel)`, l. 641, for the phase
`F = ⟨φ, H⟩_Q + ∑_{z ∈ Zs} ⟨f_z, b_z · Φ⟩` of Section 3.3: for every value `y` of the non-selected
unrevealed bits, the block expectation of `exp (2π i F)` over the flips of the selected bits is
bounded by the output of the Bernoulli cancellation for walk phases.

The phase is a walk series of two walk systems (`RevealData.hasSum_finiteBlockPhase`): the
systems of the poles, with the mixed kernel `K₂` of the second reference, and the system of the
Dirichlet part `H`, with the killed kernel `K^D₂`. The slot placement `hslots` is applied to both
(after the rescaling by `λ = 2 (1 + B)`), and the endpoint factors are compared with the endpoint
`U ⊗ V` of the linear phase `T ⟨∑_z f_z, v · Φ⟩`, `T v = b₀ + h`, as in
`norm_blockExpect_finite_endpoint_le`.

## Main statements

* `RevealData.norm_blockExpect_finite_le`.
-/

open Finset Function Complex
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

namespace RevealData

variable (rd : RevealData d)

/-- **The cancellation for one value of the remaining bits, finite family of poles.** Let `g` be
the symmetric normalized Green function of the reference with the asymptotics `(dg)`, `Φ ω`
coordinate lifts of the completions, `f_z` (`z ∈ Zs`) neutral poles carried by `S ⊆ V` with slopes
`b z`, and `T v = b₀ + h` with `T > 0`. Let `H ω` agree with `H ω₀` off a finite set `D` of sites
of `V` with `L_ω H ω = L_{ω₀} H ω₀` on `D`, paired with a weight `φ` on `Q`. Let `τ` select `J`
blocks of `n + 1 ≥ 2` open unrevealed bonds. Assume the mesh decay and smallness conditions for the
mixed kernel (constant `P`) and the killed kernel of `D` (constant `P_D`, bypass bounds), with
`|K^D - K| ≤ e₁ C`, bounds on the drops of the potentials, of `H` and of the coordinate lift, the
slot placement `hslots`, the error budget `εr`, `κ`, `η₁`, `η₂` and the numerical conditions
`hq`, `hH`, `htail`. Then the block expectation of
`exp (2π i (∑_{x ∈ Q} φ x H(ω_X) x + ∑_z ⟨f_z, b_z · Φ(ω_X)⟩))` over the flips `X` of the
selected bits is at most
`((1 - (2p(1-p))^n (1 - b(δ/4)))^J exp(8 (n+1) (2q)^{n-1} ε J (n+1) (MF + MG)))^{1/2^n}`. -/
theorem norm_blockExpect_finite_le (hd : 2 ≤ d) {a θ C₀ Cg T₀g : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {Tg : Site d → ℝ}
    (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg)
    (hsymm : ∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x)
    {z : Site d} (hgood : ∀ s ≥ T₀g, IsGoodScale rd.ω₀ θ C₀ Tg z s)
    {Φ : Config d → Site d → Space d}
    (hΦ : ∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x)))
    -- the poles `f_z = fz z`, `z ∈ Zs`, carried by `S ⊆ V`, and the slopes `b z`
    {S : Finset (Site d)} (hS : ∀ y ∈ S, y ∈ infiniteCluster rd.ω₀)
    {Zs : Finset (Site d)} {fz : Site d → Site d → ℝ} (hfz : ∀ z ∈ Zs, ∑ y ∈ S, fz z y = 0)
    (b : Site d → Space d) {b₀ h v : Space d} {T : ℝ} (hT : 0 < T) (hTv : T • v = b₀ + h)
    -- the Dirichlet part `H` on the domain `Dc`, paired with `φ` on `Q`
    {Dc : Finset (Site d)} (hDc : (Dc : Set (Site d)) ⊆ infiniteCluster rd.ω₀)
    {H : Config d → Site d → ℝ}
    (hext : ∀ x : rd.unrevealed → Bool, ∀ z, z ∉ Dc → H (rd.completion x) z = H rd.ω₀ z)
    (hL : ∀ x : rd.unrevealed → Bool, ∀ z ∈ Dc,
      laplacian (rd.completion x) (H (rd.completion x)) z = laplacian rd.ω₀ (H rd.ω₀) z)
    (Q : Finset (Site d)) (φ : Site d → ℝ)
    -- the selection
    {J n : ℕ} (hn : 1 ≤ n) {κ : Type*} (τ : rd.unrevealed ≃ (Fin J × Fin (n + 1)) ⊕ κ)
    (hopen : ∀ i, rd.ω₀ (rd.selected τ i) = true)
    {ξ yE : Fin J × Fin (n + 1) → Space d}
    (hξ : ∀ i, ξ i = bondIncr (Φ rd.ω₀) (rd.selected τ i))
    (hyE : ∀ i, yE i = rd.unrevealedPos (rd.selected τ i))
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    -- the mixed kernel
    {P ρ lam : ℝ} (hρ : ρ = meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2))
    (hlam : lam = 2 * (1 + (rd.B : ℝ)))
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |mixedKernel g p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hsmall : 2 * P * ρ ≤ 1 / (1 + (rd.B : ℝ)))
    (hdiag : 2 * P ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2 * ((meshSpacing rd.D : ℝ) ^ d)⁻¹ ≤
      1 / (2 * (1 + (rd.B : ℝ))))
    -- the killed kernel
    {PK eK₁ eK : ℝ} (hPK : 0 ≤ PK)
    (hoffK : ∀ p q : rd.unrevealed, p ≠ q → |killedKernel rd.ω₀ Dc p q| ≤
      PK * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hdiagK : ∀ (ω' : Config d) (q : rd.unrevealed),
      1 / (1 + (rd.B : ℝ)) ≤ 1 + killedKernel rd.ω₀ Dc q q * flipSign rd.ω₀ ω' q)
    (hnnK : ∀ q : rd.unrevealed, 0 ≤ killedKernel rd.ω₀ Dc q q)
    (hsmallK : 2 * PK * ρ ≤ 1 / (1 + (rd.B : ℝ)))
    (hdiagK' : 2 * PK ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2 * ((meshSpacing rd.D : ℝ) ^ d)⁻¹ ≤
      1 / (2 * (1 + (rd.B : ℝ))))
    (hKK : ∀ p q : rd.unrevealed, |killedKernel rd.ω₀ Dc p q - mixedKernel g p q| ≤
      eK₁ * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (heK : eK = 2 * PK ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2 + eK₁ +
      2 * P ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2)
    (hPs : (2 * P ^ 2 * ρ * (1 + (rd.B : ℝ)) ^ 2 + eK) *
      (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ (1 / 128 : ℝ) ≤ 1)
    (hPρ : 2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 ≤ 1)
    (hPKρ : 2 * PK * ρ * (1 + (rd.B : ℝ)) ^ 2 ≤ 1)
    -- drops on the reference
    {MU0 Mw eU : ℝ} (hMU0 : 0 ≤ MU0) (hMw : 0 ≤ Mw) (heU : 0 ≤ eU)
    (hU0 : ∀ q : rd.unrevealed,
      |bondDiff (fun x => ∑ y ∈ S, g x y * ∑ z ∈ Zs, fz z y) q| ≤ MU0)
    (hUD : ∀ q : rd.unrevealed,
      |bondDiff (killedPotential rd.ω₀ Dc fun x => if x ∈ Q then φ x else 0) q -
        bondDiff (fun x => ∑ y ∈ S, g x y * ∑ z ∈ Zs, fz z y) q| ≤ eU)
    (hw0 : ∀ q : rd.unrevealed, |⟪v, bondIncr (Φ rd.ω₀) q⟫| ≤ Mw)
    {Mz : Site d → ℝ} {MZ Mbξ : ℝ}
    (hUz : ∀ z ∈ Zs, ∀ q : rd.unrevealed,
      |bondDiff (fun x => ∑ y ∈ S, g x y * fz z y) q| ≤ Mz z)
    (hMZ : ∑ z ∈ Zs, Mz z ≤ MZ)
    (hbz : ∀ z ∈ Zs, ∀ q : rd.unrevealed, |⟪b z - b₀, bondIncr (Φ rd.ω₀) q⟫| ≤ Mbξ)
    {MH Etan Mhξ Mh : ℝ}
    (hMH : ∀ q : rd.unrevealed, |bondDiff (H rd.ω₀) q| ≤ MH)
    (htan : ∀ q : rd.unrevealed, |bondDiff (H rd.ω₀) q - ⟪h, bondIncr (Φ rd.ω₀) q⟫| ≤ Etan)
    (hMhξ : ∀ q : rd.unrevealed, |⟪h, bondIncr (Φ rd.ω₀) q⟫| ≤ Mhξ) (hMh : ‖h‖ ≤ Mh)
    -- the slots, as in `norm_blockExpect_flip_le`
    {g₁ : Space d} {c Cξ A₀ Cmix C5 T₀ Qg : ℝ} (hc : 0 < c) (hCξ : 0 ≤ Cξ) (hA₀ : 0 < A₀)
    (hT₀ : 1 ≤ T₀) (hξC : ∀ i, ‖ξ i‖ ≤ Cξ)
    (hUs : 2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * MU0 ≤ Qg)
    (hVs : 2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * Mw ≤ c / 2)
    (hmix0 : ∀ b m m', m ≠ m' →
      |mixedKernel g (rd.selected τ (b, m)) (rd.selected τ (b, m')) -
        (⟪ξ (b, m), ξ (b, m')⟫ -
          d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
            ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) /
          (A₀ * dist (yE (b, m)) (yE (b, m')) ^ d)| ≤
        Cmix * T₀ ^ 2 * dist (yE (b, m)) (yE (b, m')) ^ (-(d : ℝ) - 1 / 128))
    (hgrad0 : ∀ i, |bondDiff (fun x => ∑ y ∈ S, g x y * ∑ z ∈ Zs, fz z y) (rd.selected τ i) -
      ⟪g₁, ξ i⟫| ≤ C5 * Qg)
    {c₀ C₁ ε : ℝ} (hc₀ : 0 ≤ c₀) (hC₁ : 0 ≤ C₁) (hε : 0 ≤ ε)
    (hslots : ∀ (K : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ)
      (U V t : Fin J × Fin (n + 1) → ℝ),
      (∀ b m m', m ≠ m' →
        |K (b, m) (b, m') - (⟪ξ (b, m), ξ (b, m')⟫ -
            d * ⟪ξ (b, m), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫ *
              ⟪ξ (b, m'), (dist (yE (b, m)) (yE (b, m')))⁻¹ • (yE (b, m) - yE (b, m'))⟫) /
            (A₀ / lam * dist (yE (b, m)) (yE (b, m')) ^ d)| ≤
          lam * (Cmix + 1) * T₀ ^ 2 * dist (yE (b, m)) (yE (b, m')) ^ (-(d : ℝ) - 1 / 128)) →
      (∀ i, |U i - ⟪g₁, ξ i⟫| ≤ (C5 + 1) * Qg) → (∀ i, V i = ⟪v, ξ i⟫) → (∀ i, |t i| ≤ 1) →
      (∀ i j, i.1 ≠ j.1 → |K i j| ≤ lam * (P + 1) * meshKernel yE (meshSpacing rd.D) d i j) →
      (∀ b, (∀ m, 0 ≤ U (b, m)) ∨ ∀ m, U (b, m) ≤ 0) ∧
      (∀ b, (∀ m, 0 ≤ V (b, m)) ∨ ∀ m, V (b, m) ≤ 0) ∧
      (∀ i, c * ‖g₁‖ / 2 ≤ |U i|) ∧ (∀ i, |U i| ≤ (Cξ + c / 2) * ‖g₁‖) ∧
      (∀ i, c ≤ |V i|) ∧ (∀ i, |V i| ≤ Cξ) ∧
      (∀ b m m', m ≠ m' → c₀ ≤ K (b, m) (b, m')) ∧
      (∀ b m m', m ≠ m' → K (b, m) (b, m') ≤ C₁) ∧
      (∀ i, ∑ j with j.1 ≠ i.1, |t i * K i j| ≤ ε) ∧
      ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤ ((n : ℝ) + 1 - 1) * C₁ + ε)
    -- the error budget of the endpoint replacement
    {εr kap η₁ η₂ : ℝ} (hεr : 0 ≤ εr) (hεr1 : εr ≤ 1) (hη₁0 : 0 ≤ η₁) (hη₂0 : 0 ≤ η₂)
    (hkap : 0 ≤ kap)
    (hrelK : ∀ b m m', m ≠ m' →
      lam * eK * meshKernel yE (meshSpacing rd.D) d (b, m) (b, m') ≤ εr * c₀)
    (hrelt : 2 * (1 + (rd.B : ℝ)) * eK * ((meshSpacing rd.D : ℝ) ^ d)⁻¹ ≤ εr)
    (hrelU : 2 * PK * ρ * (1 + (rd.B : ℝ)) ^ 2 * (MU0 + eU) + eU +
      2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * MU0 ≤ εr * (c * ‖g₁‖ / 2))
    (hη₁ : 2 * PK * ρ * (1 + (rd.B : ℝ)) ^ 2 * MH + Etan +
      2 * P * ρ * (1 + (rd.B : ℝ)) ^ 2 * Mhξ ≤ η₁ * T * (c / 2))
    (hkapH : 2 * (η₁ * T * (c / 2)) + Mh * Cξ ≤ kap * T * (c / 2))
    (hη₂ : 4 * MZ * Mbξ ≤ η₂ * T * (c * ‖g₁‖ / 2) * (c / 2))
    (hρη : kap * ((1 + εr) ^ (2 * n + 2) - 1) + (η₁ + η₂) ≤ 1 / 2)
    -- numerics
    {M MU MV MF MG mU mV τ₀ : ℝ} (hM : M = T * ‖g₁‖)
    (hMU : MU = 2 * Real.pi * (Cξ + c / 2) * M) (hMV : MV = lam * (Cξ + c / 2))
    (hmU : mU = Real.pi * c * M) (hmV : mV = lam * c / 2) (hτ₀ : τ₀ = 1 / (2 * lam))
    (hMF : MF = 2 * Real.pi * lam * (2 * (Cξ + c / 2)) * (kap * (c / 2)) * M)
    (hMG : MG = (1 + kap + (η₁ + η₂)) * (MU * MV))
    (hq : ((n : ℝ) + 1 - 1) * C₁ + ε ≤ 1 / 4)
    (hH : ((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n ≤ 1 / 4)
    (htail : ((n : ℝ) + 1) * (MF + MG) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
        (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) ≤
      ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4)
    (y : κ → Bool) :
    ‖blockExpect (fun b c => if rd.ω₀ (τ.symm (.inl (b, c))) then 1 - p else p)
        (fun X => exp (((2 * Real.pi * (∑ x ∈ Q, φ x * H (rd.flipCompletion τ y X) x +
          ∑ z ∈ Zs, linearPhase 1 (b z) S (fz z) (Φ (rd.flipCompletion τ y X))) : ℝ) : ℂ) *
            I))‖ ≤
      ((1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p
          (((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4))) ^ J *
        Real.exp (8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε *
          (J * ((n : ℝ) + 1) * (MF + MG)))) ^ ((1 : ℝ) / 2 ^ n) := by
  classical
  -- the nonnegativity of `C₁` and `ε` is not needed for the bound
  have _ : 0 ≤ C₁ ∧ 0 ≤ ε := ⟨hC₁, hε⟩
  subst hρ
  have hB0 : (0 : ℝ) ≤ rd.B := Nat.cast_nonneg _
  have hρ0 := meshBound_nonneg_of_le (n := d) hd₀ hd₀D
  set B : ℝ := (rd.B : ℝ) with hB
  set ρ := meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) with hρ
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hCeq : ∀ i j, meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i)
      (rd.selected τ j) = meshKernel yE (meshSpacing rd.D) d i j := fun i j => by
    simp only [meshKernel, hyE]
  -- the quantities of the second reference at the selected positions
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ, ∀ i j, K₂ i j =
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ j)) (rd.selected τ i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨KD₂, hKD₂⟩ : ∃ KD₂ : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ, ∀ i j, KD₂ i j =
      dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => killedKernel rd.ω₀ Dc q (rd.selected τ j)) (rd.selected τ i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Fin J × Fin (n + 1) → ℝ, ∀ i, U₂ i =
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => bondDiff (fun x => ∑ y ∈ S, g x y * ∑ z ∈ Zs, fz z y) q) (rd.selected τ i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨U₂z, hU₂z⟩ : ∃ U₂z : Site d → Fin J × Fin (n + 1) → ℝ, ∀ z i, U₂z z i =
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => bondDiff (fun x => ∑ y ∈ S, g x y * fz z y) q) (rd.selected τ i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨UD₂, hUD₂⟩ : ∃ UD₂ : Fin J × Fin (n + 1) → ℝ, ∀ i, UD₂ i =
      dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => bondDiff (killedPotential rd.ω₀ Dc fun x => if x ∈ Q then φ x else 0) q)
        (rd.selected τ i) := ⟨_, fun _ => rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : Fin J × Fin (n + 1) → ℝ, ∀ i, z₂ i =
      ⟪v, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)⟫ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨DH₂, hDH₂⟩ : ∃ DH₂ : Fin J × Fin (n + 1) → ℝ, ∀ i, DH₂ i =
      bondDiff (H (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i) :=
    ⟨_, fun _ => rfl⟩
  -- the diagonals of the kernels of the second reference
  have hA := rd.isUnit_det_second τ y hd hg hd₀ hd₀D hP hoff hsmall
  have hAD := rd.isUnit_det_second_killed τ y hd₀ hd₀D hPK hoffK hdiagK hsmallK
  have h2B : 1 / (1 + B) = 2 * (1 / lam) := by rw [hlam]; field_simp
  have hlamB : 1 / (2 * (1 + B)) = 1 / lam := by rw [hlam]
  have hlam1 : 1 / lam ≤ 1 := by rw [div_le_one hlam0, hlam]; linarith
  have hden : ∀ i, 1 / lam ≤ 1 + -1 * K₂ i i ∧ 1 + -1 * K₂ i i ≤ 2 := fun i => by
    obtain ⟨h₁, h₂⟩ := rd.one_sub_kernel_second_bounds τ y hd hg hd₀ hd₀D hP hoff hsmall i
      (hopen i)
    rw [← hK₂] at h₁ h₂
    constructor <;> linarith
  have hdenD : ∀ i, 1 / lam ≤ 1 + -1 * KD₂ i i ∧ 1 + -1 * KD₂ i i ≤ 2 := fun i => by
    obtain ⟨h₁, h₂⟩ := rd.one_sub_killedKernel_second_bounds τ y hd₀ hd₀D hPK hoffK hdiagK
      hsmallK i (hopen i) (hnnK _)
    rw [← hKD₂] at h₁ h₂
    constructor <;> linarith
  -- the kernels of the second reference are close to the mixed kernel
  have hKpert : ∀ i j, |K₂ i j - mixedKernel g (rd.selected τ i) (rd.selected τ j)| ≤
      2 * P ^ 2 * ρ * (1 + B) ^ 2 * meshKernel yE (meshSpacing rd.D) d i j := fun i j => by
    rw [hK₂, ← hCeq]
    exact rd.abs_kernel_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall i j
  have hKD : ∀ i j, |KD₂ i j - K₂ i j| ≤ eK * meshKernel yE (meshSpacing rd.D) d i j :=
    fun i j => by
      rw [hKD₂, hK₂, heK, ← hCeq]
      exact rd.abs_killed_second_sub_second_le τ y hd hg hρ hd₀ hd₀D hP hoff hsmall hPK hoffK
        hdiagK hsmallK hKK i j
  have hKDmix : ∀ i j, |KD₂ i j - mixedKernel g (rd.selected τ i) (rd.selected τ j)| ≤
      (2 * P ^ 2 * ρ * (1 + B) ^ 2 + eK) * meshKernel yE (meshSpacing rd.D) d i j :=
    fun i j => by
      have := abs_sub_le (KD₂ i j) (K₂ i j) (mixedKernel g (rd.selected τ i) (rd.selected τ j))
      linarith [hKD i j, hKpert i j]
  have heK0 : ∀ i : Fin J × Fin (n + 1), 0 ≤ eK := fun i => by
    have hm : 0 < meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i)
        (rd.selected τ i) := by
      simp only [meshKernel, dist_self, max_eq_left hd₀.le]
      exact inv_pos.2 (pow_pos hd₀ _)
    have h1 : 0 ≤ eK₁ := le_of_mul_le_mul_right
      (by rw [zero_mul]; exact (abs_nonneg _).trans (hKK _ _)) hm
    have h2 : 0 ≤ 2 * P ^ 2 * ρ * (1 + B) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hρ0) (sq_nonneg _)
    have h3 : 0 ≤ 2 * PK ^ 2 * ρ * (1 + B) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hρ0) (sq_nonneg _)
    rw [heK]
    linarith
  have hX'' : Fin J × Fin (n + 1) → 0 ≤ 2 * P ^ 2 * ρ * (1 + B) ^ 2 + eK ∧
      (2 * P ^ 2 * ρ * (1 + B) ^ 2 + eK) * (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ (1 / 128 : ℝ) ≤ 1 :=
    fun i => ⟨add_nonneg (mul_nonneg (mul_nonneg (by positivity) hρ0) (sq_nonneg _)) (heK0 i),
      hPs⟩
  have hX' : Fin J × Fin (n + 1) → 0 ≤ 2 * P ^ 2 * ρ * (1 + B) ^ 2 ∧
      2 * P ^ 2 * ρ * (1 + B) ^ 2 * (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ (1 / 128 : ℝ) ≤ 1 :=
    fun i => ⟨mul_nonneg (mul_nonneg (by positivity) hρ0) (sq_nonneg _),
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (heK0 i))
        (Real.rpow_nonneg (by positivity) _)).trans hPs⟩
  -- the rescaled walk systems and the slot placement
  obtain ⟨t, ht⟩ : ∃ t : Fin J × Fin (n + 1) → ℝ, ∀ i, t i = -1 / (1 + -1 * K₂ i i) / lam :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨tD, htD⟩ : ∃ tD : Fin J × Fin (n + 1) → ℝ, ∀ i,
      tD i = -1 / (1 + -1 * KD₂ i i) / lam := ⟨_, fun _ => rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ, ∀ i j,
      K' i j = lam * K₂ i j := ⟨_, fun _ _ => rfl⟩
  obtain ⟨K'', hK''⟩ : ∃ K'' : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ, ∀ i j,
      K'' i j = lam * KD₂ i j := ⟨_, fun _ _ => rfl⟩
  have htb : ∀ i, 1 / (2 * lam) ≤ |t i| ∧ |t i| ≤ 1 := fun i => by
    rw [ht]
    exact abs_neg_one_div_one_sub_div_bounds hlam0 (hden i).1 (hden i).2
  have htDb : ∀ i, 1 / (2 * lam) ≤ |tD i| ∧ |tD i| ≤ 1 := fun i => by
    rw [htD]
    exact abs_neg_one_div_one_sub_div_bounds hlam0 (hdenD i).1 (hdenD i).2
  have hgradU : ∀ i, |U₂ i - ⟪g₁, ξ i⟫| ≤ (C5 + 1) * Qg := fun i => by
    have hUpert : |U₂ i - bondDiff (fun x => ∑ y ∈ S, g x y * ∑ z ∈ Zs, fz z y)
        (rd.selected τ i)| ≤ 2 * P * ρ * (1 + B) ^ 2 * MU0 := by
      rw [hU₂]
      exact rd.abs_drop_second_sub_le τ y hd hg hd₀ hd₀D hP hoff hsmall
        (fun q' => dropSolve_spec hA _ q') hMU0 hU0 i
    have h3 := abs_sub_le (U₂ i)
      (bondDiff (fun x => ∑ y ∈ S, g x y * ∑ z ∈ Zs, fz z y) (rd.selected τ i)) ⟪g₁, ξ i⟫
    linarith [hgrad0 i]
  obtain ⟨hUsg, hVsg, hUlo, hUhi, hVlo, hVhi, hKlo, hKhi, hinter, hrow⟩ :=
    hslots K' U₂ (fun i => ⟪v, ξ i⟫) t
      (rd.abs_slotKernel_sub_le τ hyE hd₀ hlam0 hA₀ hT₀ hX' hmix0 hK' hKpert) hgradU
      (fun _ => rfl) (fun i => (htb i).2)
      (rd.abs_slotKernel_le_inter τ hyE hd₀ hd₀D hlam0 hX' hoff hK' hKpert)
  obtain ⟨-, -, -, -, -, -, -, -, hinter', hrow'⟩ :=
    hslots K'' U₂ (fun i => ⟪v, ξ i⟫) tD
      (rd.abs_slotKernel_sub_le τ hyE hd₀ hlam0 hA₀ hT₀ hX'' hmix0 hK'' hKDmix) hgradU
      (fun _ => rfl) (fun i => (htDb i).2)
      (rd.abs_slotKernel_le_inter τ hyE hd₀ hd₀D hlam0 hX'' hoff hK'' hKDmix)
  -- the drops `z₂` of the coordinate lift of the second reference
  have hzpert : ∀ i, |z₂ i - ⟪v, ξ i⟫| ≤ 2 * P * ρ * (1 + B) ^ 2 * Mw := fun i => by
    rw [hz₂, hξ]
    exact rd.abs_inner_second_sub_le τ y hd ha hθ hg hG hgood hΦ hρ hd₀ hd₀D hP hoff hsmall v
      hMw hw0 i
  obtain ⟨hz₂sg, hz₂lo, hz₂hi⟩ := sign_bounds_of_abs_sub_le (U' := z₂) (δ := c / 2) hVsg hVlo
    hVhi (by linarith) fun i => (hzpert i).trans hVs
  -- the relative errors of the killed walk system
  have ha' : ∀ i, |tD i - t i| ≤ εr * |t i| := fun i => by
    have hKii := hKD i i
    simp only [meshKernel, dist_self, max_eq_left hd₀.le] at hKii
    rw [ht, htD]
    exact abs_neg_one_div_one_sub_div_sub_le hlam0 (hdenD i).1
      (lt_of_lt_of_le (by positivity) (hden i).1) hKii (by rw [hlam]; linarith [hrelt])
  have hKrel : ∀ b m m', m ≠ m' →
      |K'' (b, m) (b, m') - K' (b, m) (b, m')| ≤ εr * |K' (b, m) (b, m')| := fun b m m' hmm => by
    have e : K'' (b, m) (b, m') - K' (b, m) (b, m') =
        lam * (KD₂ (b, m) (b, m') - K₂ (b, m) (b, m')) := by
      rw [hK'', hK']
      ring
    rw [e, abs_mul, abs_of_pos hlam0]
    calc lam * |KD₂ (b, m) (b, m') - K₂ (b, m) (b, m')| ≤
          lam * (eK * meshKernel yE (meshSpacing rd.D) d (b, m) (b, m')) :=
          mul_le_mul_of_nonneg_left (hKD _ _) hlam0.le
      _ = lam * eK * meshKernel yE (meshSpacing rd.D) d (b, m) (b, m') := by ring
      _ ≤ εr * c₀ := hrelK b m m' hmm
      _ ≤ εr * |K' (b, m) (b, m')| :=
          mul_le_mul_of_nonneg_left ((hKlo b m m' hmm).trans (le_abs_self _)) hεr
  have hUDrel : ∀ i, |UD₂ i - U₂ i| ≤ εr * |U₂ i| := fun i => by
    refine le_trans ?_ (hrelU.trans (mul_le_mul_of_nonneg_left (hUlo i) hεr))
    rw [hUD₂, hU₂]
    exact rd.abs_killed_drop_second_sub_le τ y hd hg hρ hd₀ hd₀D hP hoff hsmall hPK hoffK hdiagK
      hsmallK hMU0 heU hU0 hUD i
  -- the drops of the Dirichlet part on the second reference
  have hDHh : ∀ l, |DH₂ l - ⟪h, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false))
      (rd.selected τ l)⟫| ≤ η₁ * T * (c / 2) ∧ |DH₂ l| ≤ kap * T * (c / 2) := fun l => by
    obtain ⟨h1, h2⟩ := rd.abs_bondDiff_second_sub_inner_le τ y hd ha hθ hg hG hgood hΦ hρ hd₀
      hd₀D hP hoff hsmall hDc hPK hoffK hdiagK hsmallK hext hL hMH htan hMhξ l
    have h7 : |⟪h, bondIncr (Φ rd.ω₀) (rd.selected τ l)⟫| ≤ Mh * Cξ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [← hξ]
      exact mul_le_mul_of_nonneg hMh (hξC l) (norm_nonneg _) hCξ
    rw [hDH₂]
    exact ⟨h1.trans hη₁, by linarith⟩
  -- the drops of the poles and the slopes
  have hsum : ∀ i, ∑ z ∈ Zs, U₂z z i = U₂ i := fun i => by
    simp only [hU₂z, hU₂]
    exact dropSolve_bondDiff_sum_mul _ _ Subtype.val S g Zs fz _
  have hTz : ∀ l, T * z₂ l =
      ⟪b₀, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ l)⟫ +
        ⟪h, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ l)⟫ :=
    fun l => by rw [hz₂, ← real_inner_smul_left, hTv, inner_add_left]
  have hUzs : ∀ i, ∑ z ∈ Zs, |U₂z z i| ≤ 2 * MZ := fun i => by
    simp only [hU₂z]
    exact rd.sum_abs_drop_second_le τ y hd hg hρ hd₀ hd₀D hP hoff hsmall hPρ Zs hUz hMZ i
  have hbz' : ∀ z ∈ Zs, ∀ l,
      |⟪b z, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ l)⟫ -
        ⟪b₀, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ l)⟫| ≤
        2 * Mbξ := fun z hz l => by
    rw [← inner_sub_left]
    exact rd.abs_inner_second_le τ y hd ha hθ hg hG hgood hΦ hρ hd₀ hd₀D hP hoff hsmall hPρ
      (b z - b₀) (hbz z hz) l
  -- the walk series of the phase and the cancellation
  have hq1 : ((n : ℝ) + 1 - 1) * C₁ + ε < 1 := by linarith
  have hΨ := fun X => rd.hasSum_finiteBlockPhase hd ha hθ hg hG hsymm hgood hΦ hS hfz b hDc
    hext hL Q φ τ y hopen hA hAD hK₂ hKD₂ (fun i => lt_of_lt_of_le (by positivity) (hden i).1)
    (fun i => lt_of_lt_of_le (by positivity) (hdenD i).1) hU₂z hUD₂ hDH₂ hlam0 ht htD hK' hK''
    hq1 hq1 hrow hrow' X
  have hpr : ∀ b c, (if rd.ω₀ (τ.symm (.inl (b, c))) then 1 - p else p) = p ∨
      (if rd.ω₀ (τ.symm (.inl (b, c))) then 1 - p else p) = 1 - p := fun b c => by
    split <;> simp
  exact norm_blockExpect_finite_endpoint_le Zs hn hp₀ hp₁ _ hpr hlam0 hT hc (norm_nonneg _)
    hUsg hUlo hUhi hz₂sg (fun i => by linarith [hz₂lo i]) hz₂hi hc₀ hKlo hKhi
    (fun i => (htb i).1) (fun i => (htb i).2) hq hrow hinter hrow' hinter'
    (fun i => (htDb i).2) hεr hεr1 ha' hKrel hUDrel hkap hη₁0 hη₂0 (fun l => (hDHh l).1)
    (fun l => (hDHh l).2) hsum hTz hUzs hbz' hη₂ hρη hM hMU hMV hmU hmV hτ₀ hMF hMG hH htail hΨ

end RevealData

end SandpileBall
