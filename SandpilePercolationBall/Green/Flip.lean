import SandpilePercolationBall.Green.Symmetry

/-!
# Changing the conductances of finitely many bonds

Let `ω'` be a bond configuration that differs from `ω` only on a finite set `J` of bonds. For a
bond `j = (x, i)`, joining `x` to `y = x + eᵢ`, write `b_j = δ_x - δ_y` for its dipole,
`D_j h = h x - h y` for the increment of `h` across it, and `σ_j = [ω' j] - [ω j]` for the change
of its conductance: `σ_j = 1` if `j` is opened, `σ_j = -1` if it is closed and `σ_j = 0` if it is
unchanged. The bond `j` contributes `[ω j] (D_j h) b_j` to the Laplacian, so

  `L_{ω'} h = L_ω h + ∑_{j ∈ J} σ_j (D_j h) b_j`.

Consequently, if `h` and `h'` solve the same equation for `ω` and for `ω'`, then
`L_ω (h' - h) = -∑_j σ_j (D_j h') b_j`, and inverting `L_ω` gives the *flip formula*

  `h' = h - ∑_{j ∈ J} σ_j (D_j h') G b_j`,

where `G` is an inverse of `L_ω` chosen consistently with `h` and `h'`:

* for solutions on a finite set `D` of sites of the infinite cluster with the same exterior
  values and the same forcing, `G = G_D` is the killed inverse, by uniqueness for the Dirichlet
  problem;
* for potentials of the same charge tending to zero at infinity along the infinite cluster, `G`
  is the inverse whose potentials tend to zero at infinity, by uniqueness for harmonic functions
  tending to zero at infinity.

The coefficients `D_j h'` are unknowns; applying `D_k` to the formula gives a finite linear
system for them, with matrix `I + (σ_j D_k G b_j)_{k, j}`.

## Main definitions

* `dipole x y`: the dipole `δ_x - δ_y`.
* `bondDipole j`: the dipole `b_j` of the bond `j`.
* `bondDiff h j`: the increment `D_j h` of `h` across the bond `j`.
* `flipSign ω ω' j`: the change `σ_j = [ω' j] - [ω j]` of the conductance of `j`.

## Main results

* `laplacian_eq_add_sum_flipSign`: `L_{ω'} h = L_ω h + ∑_j σ_j (D_j h) b_j`.
* `laplacian_flip_remainder_eq_zero`: the remainder `h' - h + ∑_j σ_j (D_j h') G b_j` of the flip
  formula is `ω`-harmonic wherever `h` and `h'` solve the same equation.
* `flip_formula_dirichlet`, `flip_formula_killedPotential`: the flip formula with the killed
  inverse on a finite set.
* `flip_formula_decaying`: the flip formula for potentials tending to zero at infinity.
* `flip_formula_greenFunction`: the flip formula for the potentials `∑_y g(·, y) f y` of a neutral
  finitely supported charge, for normalized Green functions `g` and `g'` of `ω` and `ω'` with the
  same infinite cluster, in dimension `d ≥ 2`.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Dipoles, increments and conductance changes -/

/-- The dipole `δ_x - δ_y`. -/
noncomputable def dipole (x y : Site d) (z : Site d) : ℝ :=
  (if z = x then 1 else 0) - (if z = y then 1 else 0)

/-- The dipole `b_j = δ_x - δ_{x + eᵢ}` of the bond `j = (x, i)`. -/
noncomputable def bondDipole (j : Bond d) : Site d → ℝ :=
  dipole j.1 (j.1 + unitVec j.2)

/-- The increment `D_j h = h x - h (x + eᵢ)` of a function `h` across the bond `j = (x, i)`. -/
noncomputable def bondDiff (h : Site d → ℝ) (j : Bond d) : ℝ :=
  h j.1 - h (j.1 + unitVec j.2)

/-- The change `σ_j = [ω' j] - [ω j]` of the conductance of the bond `j` from `ω` to `ω'`: it is
`1` if `j` is opened, `-1` if `j` is closed, and `0` if `j` is unchanged. -/
noncomputable def flipSign (ω ω' : Config d) (j : Bond d) : ℝ :=
  (if ω' j then 1 else 0) - (if ω j then 1 else 0)

/-- Pairing with a dipole: if `x` and `y` lie in `S`, then `∑_{z ∈ S} u z (δ_x - δ_y) z`
equals `u x - u y`. -/
theorem sum_mul_dipole {S : Finset (Site d)} {x y : Site d} (hx : x ∈ S) (hy : y ∈ S)
    (u : Site d → ℝ) : ∑ z ∈ S, u z * dipole x y z = u x - u y := by
  simp only [dipole, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', hx, hy, ↓reduceIte]

/-- A dipole vanishes away from its two poles. -/
theorem dipole_eq_zero {x y z : Site d} (hx : z ≠ x) (hy : z ≠ y) : dipole x y z = 0 := by
  simp [dipole, hx, hy]

/-- The conductance change of a bond with the same state in `ω` and `ω'` vanishes. -/
theorem flipSign_eq_zero {ω ω' : Config d} {j : Bond d} (h : ω' j = ω j) :
    flipSign ω ω' j = 0 := by
  simp [flipSign, h]

/-! ### The change of the Laplacian -/

section Laplacian

variable {ω ω' : Config d} {J : Finset (Bond d)}

/-- The sum over the bonds `j ∈ J` with lower endpoint `z` of a function `F` vanishing off `J`
is the sum over the directions `i` of `F (z, i)`. -/
private theorem sum_ite_fst_eq {F : Bond d → ℝ} (hF : ∀ j ∉ J, F j = 0) (z : Site d) :
    ∑ j ∈ J, (if z = j.1 then F j else 0) = ∑ i : Fin d, F (z, i) := by
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ => (z, i)) (fun i _ hi => ?_)
    (fun i _ _ i' _ _ h => (Prod.ext_iff.1 h).2) (fun j hj hne => ?_) (fun i _ _ => by simp)
  · by_contra hJ
    exact hi (hF _ hJ)
  · have hz : z = j.1 := by
      by_contra hz
      simp [hz] at hne
    refine ⟨j.2, Finset.mem_univ _, ?_, ?_⟩
    · simpa [hz] using hne
    · rw [hz]

/-- The sum over the bonds `j ∈ J` with upper endpoint `z` of a function `F` vanishing off `J`
is the sum over the directions `i` of `F (z - eᵢ, i)`. -/
private theorem sum_ite_snd_eq {F : Bond d → ℝ} (hF : ∀ j ∉ J, F j = 0) (z : Site d) :
    ∑ j ∈ J, (if z = j.1 + unitVec j.2 then F j else 0) =
      ∑ i : Fin d, F (z - unitVec i, i) := by
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ => (z - unitVec i, i)) (fun i _ hi => ?_)
    (fun i _ _ i' _ _ h => (Prod.ext_iff.1 h).2) (fun j hj hne => ?_) (fun i _ _ => by simp)
  · by_contra hJ
    exact hi (hF _ hJ)
  · have hz : z = j.1 + unitVec j.2 := by
      by_contra hz
      simp [hz] at hne
    refine ⟨j.2, Finset.mem_univ _, ?_, ?_⟩
    · simpa [hz] using hne
    · rw [hz, add_sub_cancel_right]

/-- **Change of the Laplacian.** If `ω'` agrees with `ω` off a finite set `J` of bonds, then
`L_{ω'} h = L_ω h + ∑_{j ∈ J} σ_j (D_j h) b_j`. -/
theorem laplacian_eq_add_sum_flipSign (hJ : ∀ j ∉ J, ω' j = ω j) (h : Site d → ℝ)
    (z : Site d) :
    laplacian ω' h z =
      laplacian ω h z + ∑ j ∈ J, flipSign ω ω' j * bondDiff h j * bondDipole j z := by
  set F : Bond d → ℝ := fun j => flipSign ω ω' j * bondDiff h j with hFdef
  have hF : ∀ j ∉ J, F j = 0 := fun j hj => by
    simp only [hFdef, flipSign_eq_zero (hJ j hj), zero_mul]
  have hsum : ∑ j ∈ J, flipSign ω ω' j * bondDiff h j * bondDipole j z =
      ∑ i : Fin d, F (z, i) - ∑ i : Fin d, F (z - unitVec i, i) := by
    rw [← sum_ite_fst_eq hF z, ← sum_ite_snd_eq hF z, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [bondDipole, dipole, hFdef, eq_comm (a := z)]
    split_ifs <;> ring
  rw [hsum]
  unfold laplacian
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hFdef, flipSign, bondDiff, sub_add_cancel]
  split_ifs <;> ring

end Laplacian

/-! ### The flip formula with the killed inverse -/

section Dirichlet

variable {ω ω' : Config d} {J : Finset (Bond d)} {D : Finset (Site d)}

/-- **Flip formula, Dirichlet version.** Let `ω'` agree with `ω` off a finite set `J` of bonds,
and let `D` be a finite set of sites of the infinite cluster of `ω`. If `H` and `H'` agree off
`D` and `L_{ω'} H' = L_ω H` on `D`, then
`H' = H - ∑_{j ∈ J} σ_j (D_j H') G_D b_j`, where `G_D b = killedPotential ω D b` is the killed
inverse of `L_ω` on `D`.

The difference of the two sides vanishes off `D`, and its `ω`-Laplacian vanishes on `D`. -/
theorem flip_formula_dirichlet (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hJ : ∀ j ∉ J, ω' j = ω j) {H H' : Site d → ℝ} (hext : ∀ x, x ∉ D → H' x = H x)
    (hL : ∀ x ∈ D, laplacian ω' H' x = laplacian ω H x) (x : Site d) :
    H' x = H x -
      ∑ j ∈ J, flipSign ω ω' j * bondDiff H' j * killedPotential ω D (bondDipole j) x := by
  set c : Bond d → ℝ := fun j => flipSign ω ω' j * bondDiff H' j with hc
  have key := eq_of_laplacian_eq hD (f := fun z => H' z - H z)
    (f' := fun z => -∑ j ∈ J, c j * killedPotential ω D (bondDipole j) z)
    (fun z hz => by rw [hext z hz, sub_self])
    (fun z hz => by
      simp only [killedPotential_eq_zero_of_notMem _ hz, mul_zero, Finset.sum_const_zero,
        neg_zero])
    (fun z hz => by
      rw [laplacian_sub_apply, laplacian_neg_apply, laplacian_finset_sum_apply,
        ← hL z hz, laplacian_eq_add_sum_flipSign hJ H' z]
      simp only [laplacian_const_mul_apply, laplacian_killedPotential hD _ hz, hc]
      ring)
  have := congrFun key x
  simp only [hc] at this
  linarith

/-- **Flip formula for killed potentials.** Let `ω'` agree with `ω` off a finite set `J` of bonds,
and let `D` be a finite set of sites of the infinite clusters of both `ω` and `ω'`. Then the
killed potentials of a charge `f` on `D` for `ω` and `ω'` satisfy
`G'_D f = G_D f - ∑_{j ∈ J} σ_j (D_j G'_D f) G_D b_j`. -/
theorem flip_formula_killedPotential (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hD' : (D : Set (Site d)) ⊆ infiniteCluster ω') (hJ : ∀ j ∉ J, ω' j = ω j)
    (f : Site d → ℝ) (x : Site d) :
    killedPotential ω' D f x = killedPotential ω D f x -
      ∑ j ∈ J, flipSign ω ω' j * bondDiff (killedPotential ω' D f) j *
        killedPotential ω D (bondDipole j) x :=
  flip_formula_dirichlet hD hJ
    (fun z hz => by
      rw [killedPotential_eq_zero_of_notMem f hz, killedPotential_eq_zero_of_notMem f hz])
    (fun z hz => by rw [laplacian_killedPotential hD' f hz, laplacian_killedPotential hD f hz]) x

end Dirichlet

/-! ### The flip formula for potentials tending to zero at infinity -/

section Decaying

variable {ω ω' : Config d} {J : Finset (Bond d)}

/-- **The flip remainder is harmonic.** Let `ω'` agree with `ω` off a finite set `J` of bonds.
At a site `z` where `L_{ω'} F' z = L_ω F z` and `L_ω (U j) z = b_j z` for every `j ∈ J`, the
remainder `F' - F + ∑_{j ∈ J} σ_j (D_j F') U j` of the flip formula is `ω`-harmonic.

The flip formula follows from this and a uniqueness theorem for `ω`-harmonic functions in the
relevant class: uniqueness for the Dirichlet problem, uniqueness for harmonic functions tending
to zero at infinity, or the Liouville theorem for sublinear harmonic functions (for coordinate
lifts, where the remainder is then a constant). -/
theorem laplacian_flip_remainder_eq_zero (hJ : ∀ j ∉ J, ω' j = ω j) {F F' : Site d → ℝ}
    {U : Bond d → Site d → ℝ} {z : Site d} (hFz : laplacian ω' F' z = laplacian ω F z)
    (hUz : ∀ j ∈ J, laplacian ω (U j) z = bondDipole j z) :
    laplacian ω (fun w => F' w - F w + ∑ j ∈ J, flipSign ω ω' j * bondDiff F' j * U j w) z =
      0 := by
  have hsum : laplacian ω (fun w => ∑ j ∈ J, flipSign ω ω' j * bondDiff F' j * U j w) z =
      ∑ j ∈ J, flipSign ω ω' j * bondDiff F' j * bondDipole j z := by
    rw [laplacian_finset_sum_apply]
    exact Finset.sum_congr rfl fun j hj => by rw [laplacian_const_mul_apply, hUz j hj]
  have h' := laplacian_eq_add_sum_flipSign hJ F' z
  rw [laplacian_add_apply, laplacian_sub_apply, hsum]
  linarith

/-- **Flip formula for potentials tending to zero at infinity.** Let `ω'` agree with `ω` off a
finite set `J` of bonds. Let `F` and `F'` satisfy `L_ω F = f` and `L_{ω'} F' = f` on the
infinite cluster `V` of `ω`, and for `j ∈ J` let `U j = G b_j` satisfy `L_ω (U j) = b_j` on `V`,
all of them tending to zero at infinity along `V`. Then on `V`,
`F' = F - ∑_{j ∈ J} σ_j (D_j F') G b_j`.

The difference of the two sides is `ω`-harmonic on `V` and tends to zero at infinity, so it
vanishes by the maximum principle. When `ω` and `ω'` have the same infinite cluster, which holds
when the endpoints of every changed bond are joined by an open path avoiding the changed bonds,
the hypotheses on `F'` say that `F' = G_{ω'} f`. -/
theorem flip_formula_decaying (hJ : ∀ j ∉ J, ω' j = ω j) {f F F' : Site d → ℝ}
    {U : Bond d → Site d → ℝ}
    (hF : ∀ z ∈ infiniteCluster ω, laplacian ω F z = f z)
    (hF' : ∀ z ∈ infiniteCluster ω, laplacian ω' F' z = f z)
    (hU : ∀ j ∈ J, ∀ z ∈ infiniteCluster ω, laplacian ω (U j) z = bondDipole j z)
    (hF0 : Tendsto (fun z : infiniteCluster ω => F z) cofinite (𝓝 0))
    (hF'0 : Tendsto (fun z : infiniteCluster ω => F' z) cofinite (𝓝 0))
    (hU0 : ∀ j ∈ J, Tendsto (fun z : infiniteCluster ω => U j z) cofinite (𝓝 0))
    {x : Site d} (hx : x ∈ infiniteCluster ω) :
    F' x = F x - ∑ j ∈ J, flipSign ω ω' j * bondDiff F' j * U j x := by
  set c : Bond d → ℝ := fun j => flipSign ω ω' j * bondDiff F' j with hc
  have hharm : ∀ z ∈ infiniteCluster ω,
      laplacian ω (fun w => F' w - F w + ∑ j ∈ J, c j * U j w) z = 0 := fun z hz =>
    laplacian_flip_remainder_eq_zero hJ (by rw [hF' z hz, hF z hz]) fun j hj => hU j hj z hz
  have hlim : Tendsto (fun z : infiniteCluster ω => F' z - F z + ∑ j ∈ J, c j * U j z)
      cofinite (𝓝 0) := by
    have hs : Tendsto (fun z : infiniteCluster ω => ∑ j ∈ J, c j * U j z) cofinite (𝓝 0) := by
      have := tendsto_finsetSum J fun j hj => (hU0 j hj).const_mul (c j)
      simpa only [mul_zero, Finset.sum_const_zero] using this
    simpa only [sub_self, add_zero] using (hF'0.sub hF0).add hs
  have := eq_zero_of_harmonic_of_tendsto_zero hharm hlim x hx
  simp only [hc] at this
  linarith

/-- **Flip formula for the normalized Green function.** In dimension `d ≥ 2`, let `ω'` agree with
`ω` off a finite set `J` of bonds with endpoints in the infinite cluster `V` of `ω`, and let `ω'`
have the same infinite cluster. Let `g` and `g'` be normalized Green functions of `ω` and `ω'`,
and `f` a neutral charge carried by a finite set `S ⊆ V`. Then the potentials
`h = ∑_y g(·, y) f y` and `h' = ∑_y g'(·, y) f y` satisfy on `V`
`h' = h - ∑_{j ∈ J} σ_j (D_j h') G b_j`, where `G b_j = g(·, x) - g(·, x + eᵢ)` for
`j = (x, i)`. -/
theorem flip_formula_greenFunction (hd : 2 ≤ d) {a : ℝ} {g g' : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hg' : IsNormalizedGreenFunction d a ω' g')
    (hV : infiniteCluster ω' = infiniteCluster ω) (hJ : ∀ j ∉ J, ω' j = ω j)
    (hJV : ∀ j ∈ J, j.1 ∈ infiniteCluster ω ∧ j.1 + unitVec j.2 ∈ infiniteCluster ω)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ}
    (hf : ∑ y ∈ S, f y = 0) {x : Site d} (hx : x ∈ infiniteCluster ω) :
    ∑ y ∈ S, g' x y * f y = ∑ y ∈ S, g x y * f y -
      ∑ j ∈ J, flipSign ω ω' j * bondDiff (fun z => ∑ y ∈ S, g' z y * f y) j *
        (g x j.1 - g x (j.1 + unitVec j.2)) := by
  have hS' : (S : Set (Site d)) ⊆ infiniteCluster ω' := hV ▸ hS
  have hF'0 := hg'.tendsto_sum_mul hd hS' hf
  rw [hV] at hF'0
  exact flip_formula_decaying (U := fun j z => g z j.1 - g z (j.1 + unitVec j.2)) hJ
    (fun z hz => hg.laplacian_sum_mul hS f hz)
    (fun z hz => hg'.laplacian_sum_mul hS' f (hV ▸ hz))
    (fun j hj z hz => by
      rw [laplacian_sub_apply, (hg _ (hJV j hj).1).1 z hz, (hg _ (hJV j hj).2).1 z hz]
      rfl)
    (hg.tendsto_sum_mul hd hS hf) hF'0 (fun j hj => hg.tendsto_sub hd (hJV j hj).1 (hJV j hj).2)
    hx

end Decaying

end SandpileBall
