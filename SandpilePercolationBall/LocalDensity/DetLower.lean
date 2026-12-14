import SandpilePercolationBall.LocalDensity.MassMoment
import SandpilePercolationBall.Green.Shells

/-!
# The determinant lower bound for the far field

Let `V = infiniteCluster ω`, `L = laplacian ω`, and `M(t) = sup_{V ∖ Q_t(z)} |u|`
(`exteriorSup`), where `u` solves `L u = f` on `V` for an integer charge `f` vanishing on `V`
outside the cube `Q_t(z)`, tends to zero at infinity along `V`, and does not vanish at all but
finitely many sites of `V`. Let `D = V ∩ Q_t(z)` (`cubeSites ω z t`), `L_D` the integer matrix of
the Laplacian with zero exterior values on `D` (`dirichletMatrix`), and `w = G_D f` the killed
potential of `f` on `D`.

* *Rationality.* `det L_D · w` is an integer at every site, by Cramer's rule, and
  `|det L_D| ≤ (2 d + 1) ^ #D ≤ (2 d + 1) ^ ((2 t + 1) ^ d)` by Hadamard's inequality, the rows
  of `L_D` having Euclidean norm at most `√((2 d)² + 2 d) ≤ 2 d + 1`.
* *A nonzero exterior flux.* If the Laplacian of `w` vanished at every site of the exit set of
  `D`, then `w` would be a finitely supported solution of `L w = f` on `V`; by uniqueness of
  decaying solutions `u = w` on `V`, so `u` would vanish at all but finitely many sites of `V`.
  Hence `L w (y) ≠ 0` at some exit site `y`, and since `L w (y)` is an integer combination of the
  values of `w`, `1 ≤ |det L_D| · |L w (y)|`.
* *Boundary comparison.* `w - u` is harmonic on `D` with exterior values those of `-u`, so
  `|w - u| ≤ M(t)` on `D` by the maximum principle, and `|w - u| = |u| ≤ M(t)` on `V ∖ D`. As
  `L u (y) = 0`, `|L w (y)| = |L (w - u) (y)| ≤ 2 d · 2 M(t) = 4 d M(t)`.

Hence `1 ≤ 4 d (2 d + 1) ^ ((2 t + 1) ^ d) M(t)`. For `t ≤ 2 D` this gives
`M(t) ≥ (4 d)⁻¹ (2 d + 1) ^ (-(4 D + 1) ^ d) ≥ exp (-C₂ D ^ d)` with `C₂ = 6 d 5 ^ d`.

For the potential `u = ∑_{y ∈ S} g(·, y) f(y)` of a neutral integer charge carried by a finite
set `S ⊆ V`, with `g` the Green function normalized at infinity, `u` tends to zero at infinity in
every dimension `d ≥ 2` (in dimension two by neutrality), and `L u = f 1_S` on `V`. This gives
the bound `M(t) ≥ exp (-C₂ D ^ d)` for `D ≤ t ≤ 2 D` and `S ⊆ Q_{D/4}(z)`.

## Main statements

* `abs_det_dirichletMatrix_cubeSites_le`: `|det L_D| ≤ (2 d + 1) ^ ((2 t + 1) ^ d)`.
* `exists_mem_exitSet_cubeSites_flux`: an exit site `y` of `D` with
  `1 ≤ |det L_D| · |L w (y)|` and `|L w (y)| ≤ 4 d M(t)`.
* `one_le_four_mul_pow_mul_exteriorSup`: `1 ≤ 4 d (2 d + 1) ^ ((2 t + 1) ^ d) M(t)`.
* `exp_neg_le_exteriorSup`: `M(t) ≥ exp (-6 d 5 ^ d R ^ d)` for `t ≤ 2 R`, `R ≥ 1`.
* `M_ge_inv_pow`, `M_ge_exp`: for the potential of a neutral integer charge carried by
  `V ∩ Q_{D/4}(z)` and not vanishing at all but finitely many sites of `V`, and `D ≤ t ≤ 2 D`,
  `M(t) ≥ (4 d (2 d + 1) ^ ((4 D + 1) ^ d))⁻¹` and `M(t) ≥ exp (-6 d 5 ^ d D ^ d)`.
-/

open Filter Topology

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

/-! ### Hadamard's bound on cubes -/

/-- **Hadamard's bound on cubes.** For `D = V ∩ Q_t(z)`, `|det L_D| ≤ (2 d + 1) ^ ((2 t + 1) ^ d)`.
-/
theorem abs_det_dirichletMatrix_cubeSites_le (ω : Config d) (z : Site d) (t : ℕ) :
    |(dirichletMatrix ω (cubeSites ω z t)).det| ≤ (2 * d + 1) ^ ((2 * t + 1) ^ d) :=
  (abs_det_dirichletMatrix_le ω _).trans
    (pow_le_pow_right₀ (by omega) (card_cubeSites_le_pow ω z t))

/-! ### Exterior fluxes on cubes -/

section Cube

variable {z : Site d} {t : ℕ} {f : Site d → ℤ} {u : Site d → ℝ}

/-- **A nonzero exterior flux, bounded by the far field.** Let `f` be an integer charge vanishing
on `V` outside `Q_t(z)`, and `L u = f` on `V` with `u → 0` at infinity along `V`, where `u` does
not vanish at all but finitely many sites of `V`. Let `D = V ∩ Q_t(z)` and `w = G_D f`. Then at
some site `y` of the exit set of `D`, `1 ≤ |det L_D| · |L w (y)|` and `|L w (y)| ≤ 4 d M(t)`. -/
theorem exists_mem_exitSet_cubeSites_flux
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hnc : (Function.support u ∩ infiniteCluster ω).Infinite) :
    ∃ y ∈ exitSet ω (cubeSites ω z t),
      1 ≤ |((dirichletMatrix ω (cubeSites ω z t)).det : ℝ)| *
          |laplacian ω (killedPotential ω (cubeSites ω z t) fun x => (f x : ℝ)) y| ∧
        |laplacian ω (killedPotential ω (cubeSites ω z t) fun x => (f x : ℝ)) y| ≤
          4 * d * exteriorSup ω z t u := by
  classical
  set D := cubeSites ω z t with hD_def
  have hD : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_cubeSites_subset ω z t
  -- Sites of `V` outside `D` lie outside `Q_t(z)`.
  have hout : ∀ x ∈ infiniteCluster ω, x ∉ D → x ∉ latticeCube z t :=
    fun x hx hxD hxt => hxD (mem_cubeSites.2 ⟨hxt, hx⟩)
  -- The charge `f 1_D` agrees with `f` on `V` and vanishes off `D`.
  set f' : Site d → ℤ := fun x => if x ∈ D then f x else 0 with hf'_def
  have hf' : ∀ x, x ∉ D → f' x = 0 := fun x hx => by simp only [hf'_def, hx, ↓reduceIte]
  have hu' : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f' x := by
    intro x hx
    by_cases hxD : x ∈ D
    · simp only [hf'_def, hxD, ↓reduceIte]
      exact hu x hx
    · simp only [hf'_def, hxD, ↓reduceIte, Int.cast_zero]
      rw [hu x hx, hf x hx (hout x hx hxD), Int.cast_zero]
  have hnc' : (fun x : D => f x) ∉ compactLattice ω D := by
    have h := notMem_compactLattice_of_tendsto_zero hf' hu' hu0 hnc
    have heq : (fun x : D => f' x) = fun x : D => f x :=
      funext fun x => by simp only [hf'_def, x.2, ↓reduceIte]
    rwa [heq] at h
  obtain ⟨y, hy, hne⟩ := exists_mem_exitSet_laplacian_killedPotential_ne_zero hD hnc'
  have hyV : y ∈ infiniteCluster ω := coe_exitSet_subset_infiniteCluster hD hy
  have hyt : y ∉ latticeCube z t := hout y hyV (notMem_of_mem_exitSet hy)
  refine ⟨y, hy, one_le_abs_det_mul_abs_laplacian_killedPotential hD f hne, ?_⟩
  exact abs_laplacian_killedPotential_le hD (f := fun x => (f x : ℝ))
    (fun x hx => hu x (hD hx))
    (fun x hx hxD => abs_le_exteriorSup hu0 hx (hout x hx hxD)) hy
    (by rw [hu y hyV, hf y hyV hyt, Int.cast_zero])

/-- **The determinant lower bound.** Under the hypotheses of `exists_mem_exitSet_cubeSites_flux`,
`1 ≤ 4 d (2 d + 1) ^ ((2 t + 1) ^ d) M(t)`. -/
theorem one_le_four_mul_pow_mul_exteriorSup
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hnc : (Function.support u ∩ infiniteCluster ω).Infinite) :
    1 ≤ 4 * d * (2 * d + 1) ^ ((2 * t + 1) ^ d) * exteriorSup ω z t u := by
  obtain ⟨y, -, h1, h2⟩ := exists_mem_exitSet_cubeSites_flux hf hu hu0 hnc
  have h3 : |((dirichletMatrix ω (cubeSites ω z t)).det : ℝ)| ≤
      (2 * d + 1) ^ ((2 * t + 1) ^ d) := by
    rw [← Int.cast_abs]
    exact_mod_cast abs_det_dirichletMatrix_cubeSites_le ω z t
  have hM := exteriorSup_nonneg ω z t u
  calc (1 : ℝ) ≤ _ := h1
    _ ≤ (2 * d + 1) ^ ((2 * t + 1) ^ d) * (4 * d * exteriorSup ω z t u) :=
        mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    _ = 4 * d * (2 * d + 1) ^ ((2 * t + 1) ^ d) * exteriorSup ω z t u := by ring

/-- **The far field is not too small** (`M(t) ≥ e^{-C₂ R^d}`). Under the hypotheses of
`exists_mem_exitSet_cubeSites_flux`, if `t ≤ 2 R` and `R ≥ 1`, then
`M(t) ≥ exp (-6 d 5 ^ d R ^ d)`. -/
theorem exp_neg_le_exteriorSup {R : ℕ} (hR : 1 ≤ R) (ht : t ≤ 2 * R)
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hnc : (Function.support u ∩ infiniteCluster ω).Infinite) :
    Real.exp (-(6 * d * 5 ^ d * (R : ℝ) ^ d)) ≤ exteriorSup ω z t u := by
  have h := one_le_four_mul_pow_mul_exteriorSup hf hu hu0 hnc
  have hN : (2 * t + 1) ^ d ≤ 5 ^ d * R ^ d := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) d
  have hE := four_mul_pow_le_exp (d := d) hR hN
  set E := Real.exp (6 * d * 5 ^ d * (R : ℝ) ^ d)
  have hM := exteriorSup_nonneg ω z t u
  have h1 : 1 ≤ E * exteriorSup ω z t u := h.trans (mul_le_mul_of_nonneg_right hE hM)
  calc Real.exp (-(6 * d * 5 ^ d * (R : ℝ) ^ d)) = E⁻¹ := Real.exp_neg _
    _ ≤ E⁻¹ * (E * exteriorSup ω z t u) :=
        le_mul_of_one_le_right (inv_nonneg.2 (Real.exp_pos _).le) h1
    _ = exteriorSup ω z t u := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

end Cube

/-! ### Potentials of neutral integer charges -/

section Green

variable {a : ℝ} {g : Site d → Site d → ℝ} {S : Finset (Site d)} {f : Site d → ℤ}

/-- The potential `u = ∑_{y ∈ S} g(·, y) f(y)` of a neutral integer charge carried by a finite
set `S ⊆ V` tends to zero at infinity along `V`, and `L u = f 1_S` on `V`. -/
theorem IsNormalizedGreenFunction.tendsto_and_laplacian_sum_mul_intCast (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) (hS : (S : Set (Site d)) ⊆ infiniteCluster ω)
    (hneutral : ∑ y ∈ S, f y = 0) :
    Tendsto (fun x : infiniteCluster ω => ∑ y ∈ S, g x y * (f y : ℝ)) cofinite (𝓝 0) ∧
      ∀ x ∈ infiniteCluster ω, laplacian ω (fun z => ∑ y ∈ S, g z y * (f y : ℝ)) x =
        ((if x ∈ S then f x else 0 : ℤ) : ℝ) := by
  refine ⟨hg.tendsto_sum_mul hd hS (by exact_mod_cast hneutral), fun x hx => ?_⟩
  rw [hg.laplacian_sum_mul hS _ hx]
  split_ifs <;> simp

/-- **The far field of the potential of a neutral integer charge.** Let `g` be the Green function
of `V` normalized at infinity, `d ≥ 2`, and `f` a neutral integer charge carried by a finite set
`S ⊆ V ∩ Q_t(z)`. If its potential `u = ∑_{y ∈ S} g(·, y) f(y)` does not vanish at all but
finitely many sites of `V`, then `1 ≤ 4 d (2 d + 1) ^ ((2 t + 1) ^ d) M(t)`. -/
theorem IsNormalizedGreenFunction.one_le_four_mul_pow_mul_exteriorSup (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) (hS : (S : Set (Site d)) ⊆ infiniteCluster ω)
    (hneutral : ∑ y ∈ S, f y = 0) {z : Site d} {t : ℕ} (hSt : ∀ y ∈ S, y ∈ latticeCube z t)
    (hnc : (Function.support (fun x => ∑ y ∈ S, g x y * (f y : ℝ)) ∩
      infiniteCluster ω).Infinite) :
    1 ≤ 4 * d * (2 * d + 1) ^ ((2 * t + 1) ^ d) *
      exteriorSup ω z t (fun x => ∑ y ∈ S, g x y * (f y : ℝ)) := by
  classical
  obtain ⟨hu0, hu⟩ := hg.tendsto_and_laplacian_sum_mul_intCast hd hS hneutral
  refine SandpileBall.one_le_four_mul_pow_mul_exteriorSup (fun x _ hxt => ?_) hu hu0 hnc
  have hxS : x ∉ S := fun hxS => hxt (hSt x hxS)
  simp only [hxS, ↓reduceIte]

/-- **The determinant lower bound, explicit form.** Let `g` be the Green function of `V`
normalized at infinity, `d ≥ 2`, and `f` a neutral integer charge carried by a finite set
`S ⊆ V ∩ Q_{D/4}(z)` whose potential `u = ∑_{y ∈ S} g(·, y) f(y)` does not vanish at all but
finitely many sites of `V`. For `D ≤ t ≤ 2 D`,
`M(t) = sup_{V ∖ Q_t(z)} |u| ≥ (4 d (2 d + 1) ^ ((4 D + 1) ^ d))⁻¹`. -/
theorem M_ge_inv_pow (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) (hneutral : ∑ y ∈ S, f y = 0) {z : Site d}
    {D t : ℕ} (hDt : D ≤ t) (htD : t ≤ 2 * D) (hSD : ∀ y ∈ S, y ∈ latticeCube z (D / 4))
    (hnc : (Function.support (fun x => ∑ y ∈ S, g x y * (f y : ℝ)) ∩
      infiniteCluster ω).Infinite) :
    (4 * d * (2 * d + 1) ^ ((4 * D + 1) ^ d) : ℝ)⁻¹ ≤
      exteriorSup ω z t (fun x => ∑ y ∈ S, g x y * (f y : ℝ)) := by
  have hSt : ∀ y ∈ S, y ∈ latticeCube z t :=
    fun y hy => latticeCube_mono ((Nat.div_le_self D 4).trans hDt) (hSD y hy)
  have h := hg.one_le_four_mul_pow_mul_exteriorSup hd hS hneutral hSt hnc
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpow : ((2 * d + 1 : ℝ)) ^ ((2 * t + 1) ^ d) ≤ (2 * d + 1) ^ ((4 * D + 1) ^ d) :=
    pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_left (by omega) d)
  set M := exteriorSup ω z t (fun x => ∑ y ∈ S, g x y * (f y : ℝ))
  have hM : 0 ≤ M := exteriorSup_nonneg ω z t _
  have hK : (0 : ℝ) < 4 * d * (2 * d + 1) ^ ((4 * D + 1) ^ d) := by positivity
  rw [inv_le_iff_one_le_mul₀ hK]
  calc (1 : ℝ) ≤ 4 * d * (2 * d + 1) ^ ((2 * t + 1) ^ d) * M := h
    _ ≤ 4 * d * (2 * d + 1) ^ ((4 * D + 1) ^ d) * M := by gcongr
    _ = M * (4 * d * (2 * d + 1) ^ ((4 * D + 1) ^ d)) := mul_comm _ _

/-- **The determinant lower bound** (`M(t) ≥ e^{-C₂ D^d}` with `C₂ = 6 d 5 ^ d`). Let `g`
be the Green function of `V` normalized at infinity, `d ≥ 2`, and `f` a neutral integer charge
carried by a finite set `S ⊆ V ∩ Q_{D/4}(z)` whose potential `u = ∑_{y ∈ S} g(·, y) f(y)` does
not vanish at all but finitely many sites of `V`. For `1 ≤ D ≤ t ≤ 2 D`,
`M(t) = sup_{V ∖ Q_t(z)} |u| ≥ exp (-6 d 5 ^ d D ^ d)`. -/
theorem M_ge_exp (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) (hneutral : ∑ y ∈ S, f y = 0) {z : Site d}
    {D t : ℕ} (hD : 1 ≤ D) (hDt : D ≤ t) (htD : t ≤ 2 * D)
    (hSD : ∀ y ∈ S, y ∈ latticeCube z (D / 4))
    (hnc : (Function.support (fun x => ∑ y ∈ S, g x y * (f y : ℝ)) ∩
      infiniteCluster ω).Infinite) :
    Real.exp (-(6 * d * 5 ^ d * (D : ℝ) ^ d)) ≤
      exteriorSup ω z t (fun x => ∑ y ∈ S, g x y * (f y : ℝ)) := by
  classical
  obtain ⟨hu0, hu⟩ := hg.tendsto_and_laplacian_sum_mul_intCast hd hS hneutral
  refine exp_neg_le_exteriorSup hD htD (fun x _ hxt => ?_) hu hu0 hnc
  have hxS : x ∉ S := fun hxS =>
    hxt (latticeCube_mono ((Nat.div_le_self D 4).trans hDt) (hSD x hxS))
  simp only [hxS, ↓reduceIte]

end Green

end SandpileBall
