import SandpilePercolationBall.Percolation.CancelFiniteWalk
import SandpilePercolationBall.Percolation.CancelFiniteKilledWalk

/-!
# The cancellation for a finite family of poles: the walk series of the phase

Section 5 of the proof, paragraph "Mixed differences", display `(walk)`, for the phase
`F = ∑_{x ∈ Q} φ x H x + ∑_{z ∈ Zs} ⟨f_z, b_z · Φ⟩` of Section 3.3. Fix a reveal, a splitting `τ`
of its unrevealed bits into `J` blocks of selected bits and the remaining bits, a value `y` of the
remaining bits, and let `ω_X` be the completions with flips `X` of the selected bits, all open in
the reference, and `ω₂ = ω_0` the second reference.

By `RevealData.walk_phase` (once for each pole `f_z`, with `T = 1` and `v = b_z`) and
`RevealData.walk_phase_dirichlet` (for `H`, with the killed kernel `K^D` of its domain), the
changed drops solve walk systems in the bits `[X b]`: the systems of the poles share the kernel
`K₂` of the second reference and the coefficients `t b = -1 / (1 - K₂ b b)`, the system of `H` has
the killed kernel `K^D₂` and `t_D b = -1 / (1 - K^D₂ b b)`. After the rescaling by `λ > 0`,
`hasSum_endpointWalkTerm_add_sum` writes `2π F(ω_X) - 2π F(ω₂)` as a walk series whose terms are
the walk terms of `t_D / λ`, `λ K^D₂` with endpoint factor `-(2π U^D₂ i) (λ D_l H(ω₂))` plus those
of `t / λ`, `λ K₂` with endpoint factor `∑_z -(2π U^z₂ i) (λ ⟪b_z, D_l Φ(ω₂)⟫)`
(`RevealData.hasSum_finiteBlockPhase`).

## Main statements

* `SandpileBall.dropSolve_finset_sum`, `SandpileBall.dropSolve_bondDiff_sum_mul`: the solution
  of the drop system is linear.
* `SandpileBall.RevealData.hasSum_finiteBlockPhase`: the walk series of the phase.
-/

open Finset Function
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The solution `(I + K diag s)⁻¹ w` of the drop system commutes with finite sums of right-hand
sides. -/
theorem dropSolve_finset_sum {ι β : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ι → ℝ)
    (s : ι → ℝ) (Zs : Finset β) (w : β → ι → ℝ) (i : ι) :
    dropSolve K s (fun q => ∑ z ∈ Zs, w z q) i = ∑ z ∈ Zs, dropSolve K s (w z) i := by
  simp only [dropSolve, mul_sum]
  exact sum_comm

/-- The drops of the potentials `∑_{y ∈ S} g x y f_z y` of a finite family of poles add up in the
solutions of the drop system: `∑_z (I + K diag s)⁻¹ D u_z = (I + K diag s)⁻¹ D (∑_z u_z)`. -/
theorem dropSolve_bondDiff_sum_mul {ι β : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ι → ℝ)
    (s : ι → ℝ) (e : ι → Bond d) (S : Finset (Site d)) (g : Site d → Site d → ℝ)
    (Zs : Finset β) (f : β → Site d → ℝ) (i : ι) :
    ∑ z ∈ Zs, dropSolve K s (fun q => bondDiff (fun x => ∑ y ∈ S, g x y * f z y) (e q)) i =
      dropSolve K s (fun q => bondDiff (fun x => ∑ y ∈ S, g x y * ∑ z ∈ Zs, f z y) (e q)) i := by
  refine (dropSolve_finset_sum K s Zs
    (fun z q => bondDiff (fun x => ∑ y ∈ S, g x y * f z y) (e q)) i).symm.trans ?_
  congr 1
  funext q
  simp only [bondDiff, mul_sum, sum_sub_distrib]
  congr 1 <;> exact sum_comm

namespace RevealData

variable (rd : RevealData d)

/-- **The walk series of the phase of a finite family of poles and a Dirichlet part.** Under the
hypotheses of `RevealData.walk_phase` for the poles `f_z`, `z ∈ Zs`, and of
`RevealData.walk_phase_dirichlet` for `H`, with all selected bits open in the reference, let `K₂`
and `K^D₂` be the mixed and the killed kernels of the second reference at the selected positions,
with `1 - K₂ i i > 0` and `1 - K^D₂ i i > 0`, and rescale by `λ > 0`:
`t i = -1 / (1 - K₂ i i) / λ`, `K' = λ K₂`, `t_D i = -1 / (1 - K^D₂ i i) / λ`, `K'' = λ K^D₂`. If
the off-diagonal row sums of `diag t · K'` and `diag t_D · K''` are at most `q < 1` and `q' < 1`,
then `2π F(ω_X) - 2π F(ω₂)` is the sum over the walks of the walk terms of `t_D`, `K''` with
endpoint factor `-(2π U^D₂ i) (λ D_l H(ω₂))` plus those of `t`, `K'` with endpoint factor
`∑_z -(2π U^z₂ i) (λ ⟪b_z, D_l Φ(ω₂)⟫)`, times the monomial of the visited bits. -/
theorem hasSum_finiteBlockPhase (hd : 2 ≤ d) {a θ C₀ Cg T₀g : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {Tg : Site d → ℝ}
    (hG : HasGreenAsymptotics d a Cg rd.ω₀ g Tg)
    (hsymm : ∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x)
    {zc : Site d} (hgood : ∀ s ≥ T₀g, IsGoodScale rd.ω₀ θ C₀ Tg zc s)
    {Φ : Config d → Site d → Space d}
    (hΦ : ∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x)))
    {S : Finset (Site d)} (hS : ∀ y ∈ S, y ∈ infiniteCluster rd.ω₀)
    {Zs : Finset (Site d)} {fz : Site d → Site d → ℝ} (hfz : ∀ z ∈ Zs, ∑ y ∈ S, fz z y = 0)
    (b : Site d → Space d)
    {Dc : Finset (Site d)} (hDc : (Dc : Set (Site d)) ⊆ infiniteCluster rd.ω₀)
    {H : Config d → Site d → ℝ}
    (hext : ∀ x : rd.unrevealed → Bool, ∀ z, z ∉ Dc → H (rd.completion x) z = H rd.ω₀ z)
    (hL : ∀ x : rd.unrevealed → Bool, ∀ z ∈ Dc,
      laplacian (rd.completion x) (H (rd.completion x)) z = laplacian rd.ω₀ (H rd.ω₀) z)
    (Q : Finset (Site d)) (φ : Site d → ℝ)
    {J k : ℕ} {κ : Type*} (τ : rd.unrevealed ≃ (Fin J × Fin k) ⊕ κ) (y : κ → Bool)
    (hopen : ∀ i, rd.ω₀ (rd.selected τ i) = true)
    (hA : IsUnit (dropMatrix (fun q q' : rd.unrevealed => mixedKernel g q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)).det)
    (hAD : IsUnit (dropMatrix (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)).det)
    {K₂ KD₂ : Fin J × Fin k → Fin J × Fin k → ℝ}
    (hK₂ : ∀ i j, K₂ i j = dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
      (fun q => mixedKernel g q (rd.selected τ j)) (rd.selected τ i))
    (hKD₂ : ∀ i j, KD₂ i j = dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
      (fun q => killedKernel rd.ω₀ Dc q (rd.selected τ j)) (rd.selected τ i))
    (hden : ∀ i, 0 < 1 + -1 * K₂ i i) (hdenD : ∀ i, 0 < 1 + -1 * KD₂ i i)
    {U₂z : Site d → Fin J × Fin k → ℝ}
    (hU₂z : ∀ z i, U₂z z i = dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
      (fun q => bondDiff (fun x => ∑ y ∈ S, g x y * fz z y) q) (rd.selected τ i))
    {UD₂ DH₂ : Fin J × Fin k → ℝ}
    (hUD₂ : ∀ i, UD₂ i = dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
      (fun q => bondDiff (killedPotential rd.ω₀ Dc fun x => if x ∈ Q then φ x else 0) q)
      (rd.selected τ i))
    (hDH₂ : ∀ i, DH₂ i = bondDiff (H (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i))
    {lam : ℝ} (hlam : 0 < lam) {t tD : Fin J × Fin k → ℝ}
    {K' K'' : Fin J × Fin k → Fin J × Fin k → ℝ}
    (ht : ∀ i, t i = -1 / (1 + -1 * K₂ i i) / lam)
    (htD : ∀ i, tD i = -1 / (1 + -1 * KD₂ i i) / lam)
    (hK' : ∀ i j, K' i j = lam * K₂ i j) (hK'' : ∀ i j, K'' i j = lam * KD₂ i j)
    {q q' : ℝ} (hq : q < 1) (hq' : q' < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |t i * K' i j| ≤ q)
    (hrow' : ∀ i, ∑ j ∈ univ.erase i, |tD i * K'' i j| ≤ q') (X : Fin J → Fin k → Bool) :
    HasSum (fun w : SiteWalk (Fin J × Fin k) =>
      (endpointWalkTerm tD K'' (fun i l => -(2 * Real.pi * UD₂ i) * (lam * DH₂ l)) w.2.1 +
        endpointWalkTerm t K' (fun i l => ∑ z ∈ Zs, -(2 * Real.pi * U₂z z i) *
          (lam * ⟪b z, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false))
            (rd.selected τ l)⟫)) w.2.1) * slotMonomial (walkVisited w) X)
      (2 * Real.pi * (∑ x ∈ Q, φ x * H (rd.flipCompletion τ y X) x +
          ∑ z ∈ Zs, linearPhase 1 (b z) S (fz z) (Φ (rd.flipCompletion τ y X))) -
        2 * Real.pi * (∑ x ∈ Q, φ x * H (rd.flipCompletion τ y fun _ _ => false) x +
          ∑ z ∈ Zs, linearPhase 1 (b z) S (fz z)
            (Φ (rd.flipCompletion τ y fun _ _ => false)))) := by
  have hlam' := hlam.ne'
  -- the walk systems of the poles
  have htm : ∀ i, 1 + (if rd.ω₀ (rd.selected τ i) then -1 else 1) *
      dropSolve (fun q q' : rd.unrevealed => mixedKernel g q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => mixedKernel g q (rd.selected τ i)) (rd.selected τ i) ≠ 0 := fun i => by
    rw [← hK₂]
    simp only [hopen i, ↓reduceIte]
    exact (hden i).ne'
  have htk : ∀ i, 1 + (if rd.ω₀ (rd.selected τ i) then -1 else 1) *
      dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => killedKernel rd.ω₀ Dc q (rd.selected τ i)) (rd.selected τ i) ≠ 0 := fun i => by
    rw [← hKD₂]
    simp only [hopen i, ↓reduceIte]
    exact (hdenD i).ne'
  obtain ⟨Z, hZdef⟩ : ∃ Z : Site d → (Fin J → Fin k → Bool) → Fin J × Fin k → ℝ, ∀ z X i,
      Z z X i = -1 * bitIndicator X i *
        ⟪b z, bondIncr (Φ (rd.flipCompletion τ y X)) (rd.selected τ i)⟫ :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨ZD, hZDdef⟩ : ∃ ZD : (Fin J → Fin k → Bool) → Fin J × Fin k → ℝ, ∀ X i,
      ZD X i = -1 * bitIndicator X i *
        bondDiff (H (rd.flipCompletion τ y X)) (rd.selected τ i) := ⟨_, fun _ _ => rfl⟩
  have hwz : ∀ z ∈ Zs, (∀ X i, Z z X i = -1 / (1 + -1 * K₂ i i) * bitIndicator X i *
      (⟪b z, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)⟫ -
        ∑ j ∈ univ.erase i, K₂ i j * Z z X j)) ∧
      ∀ X, 2 * Real.pi * linearPhase 1 (b z) S (fz z) (Φ (rd.flipCompletion τ y X)) =
        2 * Real.pi * linearPhase 1 (b z) S (fz z)
          (Φ (rd.flipCompletion τ y fun _ _ => false)) +
          ∑ i, -(2 * Real.pi * U₂z z i) * Z z X i := fun z hz => by
    have hw := rd.walk_phase τ y hd ha hθ hg hG hsymm hgood hΦ hS (hfz z hz) 1 (b z) hA htm
    simp only [hopen, ↓reduceIte] at hw
    obtain ⟨hZ, hΨ⟩ := hw
    simp only [← hK₂, ← hZdef] at hZ hΨ
    refine ⟨hZ, fun X => ?_⟩
    rw [hΨ X]
    congr 1
    exact sum_congr rfl fun i _ => by rw [hU₂z]; ring
  -- the walk system of the Dirichlet part
  have hwD : (∀ X i, ZD X i = -1 / (1 + -1 * KD₂ i i) * bitIndicator X i *
      (bondDiff (H (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i) -
        ∑ j ∈ univ.erase i, KD₂ i j * ZD X j)) ∧
      ∀ X, 2 * Real.pi * ∑ x ∈ Q, φ x * H (rd.flipCompletion τ y X) x =
        2 * Real.pi * ∑ x ∈ Q, φ x * H (rd.flipCompletion τ y fun _ _ => false) x +
          ∑ i, -(2 * Real.pi * UD₂ i) * ZD X i := by
    have hw := rd.walk_phase_dirichlet τ y hDc hext hL Q φ hAD htk
    simp only [hopen, ↓reduceIte] at hw
    obtain ⟨hZ, hΨ⟩ := hw
    simp only [← hKD₂, ← hZDdef] at hZ hΨ
    refine ⟨hZ, fun X => ?_⟩
    rw [hΨ X, mul_add]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hUD₂]; ring
  -- the rescaled walk systems
  have hZ' : ∀ z ∈ Zs, ∀ i, Z z X i = t i * bitIndicator X i *
      (lam * ⟪b z, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false)) (rd.selected τ i)⟫ -
        ∑ j ∈ univ.erase i, K' i j * Z z X j) := fun z hz i => by
    have e : ∑ j ∈ univ.erase i, K' i j * Z z X j =
        lam * ∑ j ∈ univ.erase i, K₂ i j * Z z X j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hK']; ring
    conv_lhs => rw [(hwz z hz).1 X i]
    rw [ht, e]
    have := (hden i).ne'
    field_simp
  have hZD' : ∀ i, ZD X i = tD i * bitIndicator X i *
      (lam * DH₂ i - ∑ j ∈ univ.erase i, K'' i j * ZD X j) := fun i => by
    have e : ∑ j ∈ univ.erase i, K'' i j * ZD X j =
        lam * ∑ j ∈ univ.erase i, KD₂ i j * ZD X j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hK'']; ring
    conv_lhs => rw [hwD.1 X i]
    rw [htD, e, hDH₂]
    have := (hdenD i).ne'
    field_simp
  have key := hasSum_endpointWalkTerm_add_sum Zs (a := t) (a' := tD) (X := bitIndicator X)
    (U' := fun i => -(2 * Real.pi * UD₂ i)) (V' := fun l => lam * DH₂ l) (Z' := ZD X)
    (U := fun z i => -(2 * Real.pi * U₂z z i))
    (V := fun z l => lam * ⟪b z, bondIncr (Φ (rd.flipCompletion τ y fun _ _ => false))
      (rd.selected τ l)⟫) (Z := fun z => Z z X) hq hq' hrow hrow'
    (bitIndicator_eq_zero_or_one X) hZD' hZ'
  have hval : 2 * Real.pi * (∑ x ∈ Q, φ x * H (rd.flipCompletion τ y X) x +
        ∑ z ∈ Zs, linearPhase 1 (b z) S (fz z) (Φ (rd.flipCompletion τ y X))) -
      2 * Real.pi * (∑ x ∈ Q, φ x * H (rd.flipCompletion τ y fun _ _ => false) x +
        ∑ z ∈ Zs, linearPhase 1 (b z) S (fz z) (Φ (rd.flipCompletion τ y fun _ _ => false))) =
      ∑ i, -(2 * Real.pi * UD₂ i) * ZD X i +
        ∑ z ∈ Zs, ∑ i, -(2 * Real.pi * U₂z z i) * Z z X i := by
    have h2 : 2 * Real.pi * ∑ z ∈ Zs, linearPhase 1 (b z) S (fz z) (Φ (rd.flipCompletion τ y X)) =
        2 * Real.pi * ∑ z ∈ Zs, linearPhase 1 (b z) S (fz z)
          (Φ (rd.flipCompletion τ y fun _ _ => false)) +
        ∑ z ∈ Zs, ∑ i, -(2 * Real.pi * U₂z z i) * Z z X i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun z hz => (hwz z hz).2 X
    linear_combination hwD.2 X + h2
  rw [hval]
  exact key

end RevealData

end SandpileBall
