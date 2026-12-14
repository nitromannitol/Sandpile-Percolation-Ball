import SandpilePercolationBall.Green.ObservationTest
import SandpilePercolationBall.Green.Flip
import SandpilePercolationBall.Continuum.DipoleHessian

/-!
# Seeing one or two dipoles: charges, potentials and the size of the jets

Section 4.3 of the proof ("Seeing one or two changes"). Let `b_i = (x_i, k_i)`, `i < n`, be bonds
with dipoles `δ_{x_i} - δ_{y_i}`, `y_i = x_i + e_{k_i}`, and let `a_i ∈ ℝ`. Write
`f = ∑_i a_i (δ_{x_i} - δ_{y_i})` (`dipoleCharge`) and
`G f = ∑_i a_i (g(·, x_i) - g(·, y_i))` (`dipolePotential`) for its potential under a Green
function `g`. For a function `Φ : ℤ^d → ℝ^d` (a coordinate lift) the drop of `b_i` is
`ξ_i = Φ x_i - Φ y_i` (`liftDiff`). For a pair of dipoles with moments `A_i = a_i ξ_i` at
separation `s = |x₂ - x₁|`, the size of the jets at scale `l` is
`N = |A₁ + A₂| / l + s (|A₁| + |A₂|) / l²` (`jetsNorm`).

* Pairing: `∑_{y ∈ S} u(y) f(y) = ∑_i a_i D_i u` with `D_i u = u x_i - u y_i`, when `S` contains
  the endpoints (`sum_mul_dipoleCharge`); in particular `G f = ∑_{y ∈ S} g(·, y) f(y)`
  (`sum_green_mul_dipoleCharge`), and for a Green function symmetric on `V`,
  `G f(x) = ∑_i a_i D_i g(·, x)` (`dipolePotential_eq_sum_bondDiff`).
* Scaling: the dipole field with pole `z` and moment `A`,
  `A · ∇_z Γ(|X - z|) = κ ⟪A, X - z⟫ / |X - z|^d` (`dipoleHessianKernel d a z A 0`), satisfies
  `l^{d-2} κ ⟪A, x - y⟫ / |x - y|^d = κ ⟪A / l, X - Z⟫ / |X - Z|^d` with `X = (x - o) / l`,
  `Z = (y - o) / l` (`rpow_mul_dipoleHessianKernel_eq`).
* Normalization: with `σ = s / l`, `B₁ = (A₁ + A₂) / (l N)` and `w = σ A₂ / (l N)`,
  `|B₁| + |σ B₁ - w| + |w| = 1` (`norm_add_norm_add_norm_eq_one`), and the two-pole kernel
  `K(X) = B₁ · ∇Γ(X - z) + w · (∇Γ(X - z - σ n) - ∇Γ(X - z)) / σ` satisfies
  `N K(X) = (A₁ / l) · ∇Γ(X - z) + (A₂ / l) · ∇Γ(X - z - σ n)` (`mul_twoPole_eq`).
* `sum_abs_le_jetsNorm`: `|a₁| + |a₂| ≤ l² N / (s m)` when `|ξ_i| ≥ m > 0` and `s > 0`.
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Charges, potentials and drops -/

/-- The drop `ξ_e = Φ x - Φ (x + e_k)` of a vector function across the bond `e = (x, k)`. -/
def liftDiff (Φ : Site d → Space d) (e : Bond d) : Space d :=
  Φ e.1 - Φ (e.1 + unitVec e.2)

/-- The charge `f = ∑_i a_i (δ_{x_i} - δ_{x_i + e_{k_i}})` of finitely many dipoles. -/
noncomputable def dipoleCharge {n : ℕ} (b : Fin n → Bond d) (c : Fin n → ℝ) : Site d → ℝ :=
  fun y => ∑ i, c i * bondDipole (b i) y

/-- The potential `G f = ∑_i a_i (g(·, x_i) - g(·, x_i + e_{k_i}))` of the charge `f`. -/
noncomputable def dipolePotential (g : Site d → Site d → ℝ) {n : ℕ} (b : Fin n → Bond d)
    (c : Fin n → ℝ) (x : Site d) : ℝ :=
  ∑ i, c i * (g x (b i).1 - g x ((b i).1 + unitVec (b i).2))

/-- **Pairing with the charge.** If `S` contains the endpoints of the bonds,
`∑_{y ∈ S} u(y) f(y) = ∑_i a_i D_i u`. -/
theorem sum_mul_dipoleCharge {n : ℕ} {b : Fin n → Bond d} (c : Fin n → ℝ)
    {S : Finset (Site d)} (hx : ∀ i, (b i).1 ∈ S) (hy : ∀ i, (b i).1 + unitVec (b i).2 ∈ S)
    (u : Site d → ℝ) :
    ∑ y ∈ S, u y * dipoleCharge b c y = ∑ i, c i * bondDiff u (b i) := by
  simp only [dipoleCharge, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bondDiff, ← sum_mul_dipole (hx i) (hy i) u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [bondDipole]
  ring

/-- The potential of the charge is `∑_{y ∈ S} g(·, y) f(y)` when `S` contains the endpoints. -/
theorem sum_green_mul_dipoleCharge (g : Site d → Site d → ℝ) {n : ℕ} {b : Fin n → Bond d}
    (c : Fin n → ℝ) {S : Finset (Site d)} (hx : ∀ i, (b i).1 ∈ S)
    (hy : ∀ i, (b i).1 + unitVec (b i).2 ∈ S) (x : Site d) :
    ∑ y ∈ S, g x y * dipoleCharge b c y = dipolePotential g b c x := by
  rw [sum_mul_dipoleCharge c hx hy (g x)]
  rfl

/-- For a Green function symmetric on the infinite cluster, `G f(x) = ∑_i a_i D_i g(·, x)`. -/
theorem dipolePotential_eq_sum_bondDiff {ω : Config d} {g : Site d → Site d → ℝ}
    (hsymm : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) {n : ℕ}
    {b : Fin n → Bond d} (c : Fin n → ℝ) (hx : ∀ i, (b i).1 ∈ infiniteCluster ω)
    (hy : ∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) {x : Site d}
    (hxV : x ∈ infiniteCluster ω) :
    dipolePotential g b c x = ∑ i, c i * bondDiff (fun z => g z x) (b i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bondDiff, hsymm x hxV _ (hx i), hsymm x hxV _ (hy i)]

/-! ### The dipole field and its scaling -/

/-- The dipole field: `dipoleHessianKernel d a z A 0 X = κ ⟪A, X - z⟫ / |X - z|^d`. -/
theorem dipoleHessianKernel_zero_eq (a : ℝ) (z A X : Space d) :
    dipoleHessianKernel d a z A 0 X =
      (d * unitBallVolume d * a)⁻¹ * (⟪A, X - z⟫_ℝ / ‖X - z‖ ^ d) := by
  simp [dipoleHessianKernel]

/-- **Scaling of the dipole field.** With `X = (x - o) / l` and `Z = (y - o) / l`,
`l^{d-2} κ ⟪A, x - y⟫ / |x - y|^d = κ ⟪A / l, X - Z⟫ / |X - Z|^d`. -/
theorem rpow_mul_dipoleHessianKernel_eq (a : ℝ) {l : ℝ} (hl : 0 < l) (o y x A : Space d) :
    l ^ ((d : ℝ) - 2) * dipoleHessianKernel d a y A 0 x =
      dipoleHessianKernel d a (l⁻¹ • (y - o)) (l⁻¹ • A) 0 (l⁻¹ • (x - o)) := by
  rw [dipoleHessianKernel_zero_eq, dipoleHessianKernel_zero_eq,
    show l⁻¹ • (x - o) - l⁻¹ • (y - o) = l⁻¹ • (x - y) by rw [← smul_sub]; abel_nf,
    real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.rpow_sub hl, Real.rpow_natCast, Real.rpow_two, Real.norm_eq_abs, abs_inv,
    abs_of_pos hl]
  rcases eq_or_ne (x - y) 0 with h0 | h0
  · simp [h0]
  · have h₁ : 0 < ‖x - y‖ := norm_pos_iff.2 h0
    rw [inv_pow]
    field_simp

/-! ### The size of the jets -/

/-- **The size of the jets** `N = |A₁ + A₂| / l + s (|A₁| + |A₂|) / l²` of two dipole moments
`A_i` at separation `s`, at scale `l`. -/
noncomputable def jetsNorm (l s : ℝ) (A₁ A₂ : Space d) : ℝ :=
  ‖A₁ + A₂‖ / l + s * (‖A₁‖ + ‖A₂‖) / l ^ 2

theorem jetsNorm_nonneg {l s : ℝ} (hl : 0 ≤ l) (hs : 0 ≤ s) (A₁ A₂ : Space d) :
    0 ≤ jetsNorm l s A₁ A₂ := by
  unfold jetsNorm
  positivity

theorem mul_sum_norm_le_jetsNorm {l s : ℝ} (hl : 0 ≤ l) (A₁ A₂ : Space d) :
    s * (‖A₁‖ + ‖A₂‖) / l ^ 2 ≤ jetsNorm l s A₁ A₂ := by
  unfold jetsNorm
  have : 0 ≤ ‖A₁ + A₂‖ / l := by positivity
  linarith

theorem norm_div_le_jetsNorm {l s : ℝ} (hs : 0 ≤ s) (A₁ A₂ : Space d) :
    ‖A₁ + A₂‖ / l ≤ jetsNorm l s A₁ A₂ := by
  unfold jetsNorm
  have : 0 ≤ s * (‖A₁‖ + ‖A₂‖) / l ^ 2 := by positivity
  linarith

/-- If `|ξ_i| ≥ m > 0` and `s > 0`, then `|a₁| + |a₂| ≤ l² N / (s m)` for the jets of the
moments `A_i = a_i ξ_i`. -/
theorem sum_abs_le_jetsNorm {l s m a₁ a₂ : ℝ} (hl : 0 < l) (hs : 0 < s) (hm : 0 < m)
    {ξ₁ ξ₂ : Space d} (hξ₁ : m ≤ ‖ξ₁‖) (hξ₂ : m ≤ ‖ξ₂‖) :
    |a₁| + |a₂| ≤ l ^ 2 * jetsNorm l s (a₁ • ξ₁) (a₂ • ξ₂) / (s * m) := by
  have h := mul_sum_norm_le_jetsNorm (s := s) hl.le (a₁ • ξ₁) (a₂ • ξ₂)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  have h₁ : |a₁| * m ≤ |a₁| * ‖ξ₁‖ := mul_le_mul_of_nonneg_left hξ₁ (abs_nonneg _)
  have h₂ : |a₂| * m ≤ |a₂| * ‖ξ₂‖ := mul_le_mul_of_nonneg_left hξ₂ (abs_nonneg _)
  nlinarith

/-- For a single dipole, `|a₁| ≤ l N / m` when `|ξ₁| ≥ m > 0`, `N = |a₁ ξ₁| / l`. -/
theorem abs_le_jetsNorm_single {l m a₁ : ℝ} (hl : 0 < l) (hm : 0 < m) {ξ₁ : Space d}
    (hξ₁ : m ≤ ‖ξ₁‖) : |a₁| ≤ l * jetsNorm l 0 (a₁ • ξ₁) 0 / m := by
  simp only [jetsNorm, add_zero, norm_zero, zero_mul, zero_div, norm_smul, Real.norm_eq_abs]
  rw [le_div_iff₀ hm, mul_div_cancel₀ _ hl.ne']
  exact mul_le_mul_of_nonneg_left hξ₁ (abs_nonneg _)

/-! ### The normalized two-pole kernel -/

/-- **Normalization of the two-pole parameters.** With `N = jetsNorm l s A₁ A₂ > 0`, `σ = s / l`,
`B₁ = (A₁ + A₂) / (l N)` and `w = σ A₂ / (l N)`, `|B₁| + |σ B₁ - w| + |w| = 1`. -/
theorem norm_add_norm_add_norm_eq_one {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) {A₁ A₂ : Space d}
    (hN : 0 < jetsNorm l s A₁ A₂) :
    ‖(l * jetsNorm l s A₁ A₂)⁻¹ • (A₁ + A₂)‖ +
        ‖(s / l) • (l * jetsNorm l s A₁ A₂)⁻¹ • (A₁ + A₂) -
          (s / l) • (l * jetsNorm l s A₁ A₂)⁻¹ • A₂‖ +
        ‖(s / l) • (l * jetsNorm l s A₁ A₂)⁻¹ • A₂‖ = 1 := by
  set N := jetsNorm l s A₁ A₂ with hNdef
  have hlN : 0 < l * N := mul_pos hl hN
  rw [← smul_sub, ← smul_sub, add_sub_cancel_right, norm_smul, norm_smul, norm_smul, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hlN,
    abs_of_nonneg (div_nonneg hs hl.le)]
  have hN' : N = ‖A₁ + A₂‖ / l + s * (‖A₁‖ + ‖A₂‖) / l ^ 2 := hNdef
  field_simp
  rw [hN']
  field_simp
  ring

/-- **The two-pole kernel.** With the normalized parameters `B₁ = (A₁ + A₂) / (l N)`,
`w = σ A₂ / (l N)`, `σ = s / l > 0`, the kernel
`K(X) = B₁ · ∇Γ(X - z) + w · (∇Γ(X - z - σ n) - ∇Γ(X - z)) / σ` satisfies
`N K(X) = (A₁ / l) · ∇Γ(X - z) + (A₂ / l) · ∇Γ(X - z - σ n)`, where
`A · ∇Γ(X - z) = dipoleHessianKernel d a z A 0 X`. -/
theorem mul_twoPole_eq (a : ℝ) {l s : ℝ} (hl : 0 < l) (hs : 0 < s) {A₁ A₂ : Space d}
    (hN : 0 < jetsNorm l s A₁ A₂) (z n X : Space d) :
    jetsNorm l s A₁ A₂ *
        (dipoleHessianKernel d a z ((l * jetsNorm l s A₁ A₂)⁻¹ • (A₁ + A₂)) 0 X +
          (s / l)⁻¹ * (dipoleHessianKernel d a (z + (s / l) • n)
              ((s / l) • (l * jetsNorm l s A₁ A₂)⁻¹ • A₂) 0 X -
            dipoleHessianKernel d a z ((s / l) • (l * jetsNorm l s A₁ A₂)⁻¹ • A₂) 0 X)) =
      dipoleHessianKernel d a z (l⁻¹ • A₁) 0 X +
        dipoleHessianKernel d a (z + (s / l) • n) (l⁻¹ • A₂) 0 X := by
  set N := jetsNorm l s A₁ A₂
  simp only [dipoleHessianKernel_zero_eq, real_inner_smul_left, inner_add_left]
  field_simp
  ring

end SandpileBall
