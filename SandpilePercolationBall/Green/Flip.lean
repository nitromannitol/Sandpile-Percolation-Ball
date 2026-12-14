import SandpilePercolationBall.Green.Symmetry

/-!
# Changing the states of finitely many bonds

Let `ω'` differ from `ω` only on a finite set `J` of bonds. For a bond `j` joining `x` to
`y = x + eᵢ` write `b_j = δ_x - δ_y`, `D_j h = h x - h y` for the drop of `h` across it, and
`σ_j = [ω' j] - [ω j]`. Then `Δ_{ω'} h = Δ_ω h - ∑_{j ∈ J} σ_j (D_j h) b_j`. Hence if `h` and
`h'` solve the same equation for `ω` and for `ω'`, then, as in Lemma 6.7(b),
  `h' = h - ∑_{j ∈ J} σ_j (D_j h') G b_j`,
where `G` is the Green function of a finite set with zero values outside it, or the Green function
on the infinite cluster. The coefficients `D_j h'` are unknowns: applying `D_k` to the identity
gives a linear system for them with matrix `I + (σ_j D_k G b_j)_{k, j}`.

The file proves the identity on a finite set (`flip_formula_dirichlet`), for functions vanishing
at infinity (`flip_formula_decaying`), and for the potentials of a neutral charge
(`flip_formula_greenFunction`).
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Charges of bonds, drops and changes of conductance -/

/-- The dipole `δ_x - δ_y`. -/
noncomputable def dipole (x y : Site d) (z : Site d) : ℝ :=
  (if z = x then 1 else 0) - (if z = y then 1 else 0)

/-- The charge `b_j = δ_x - δ_{x + eᵢ}` of the bond `j = (x, i)`. -/
noncomputable def bondDipole (j : Bond d) : Site d → ℝ :=
  dipole j.1 (j.1 + unitVec j.2)

/-- The drop `D_j h = h x - h (x + eᵢ)` of a function `h` across the bond `j = (x, i)`. -/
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

/-- A dipole vanishes away from its two points. -/
theorem dipole_eq_zero {x y z : Site d} (hx : z ≠ x) (hy : z ≠ y) : dipole x y z = 0 := by
  simp [dipole, hx, hy]

/-- The conductance change of a bond with the same state in `ω` and `ω'` vanishes. -/
theorem flipSign_eq_zero {ω ω' : Config d} {j : Bond d} (h : ω' j = ω j) :
    flipSign ω ω' j = 0 := by
  simp [flipSign, h]

/-! ### The change of the Laplacian -/

section Laplacian

variable {ω ω' : Config d} {J : Finset (Bond d)}

/-- The sum over the bonds `j ∈ J` with first endpoint `z` of a function `F` vanishing outside `J`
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

/-- The sum over the bonds `j ∈ J` with second endpoint `z` of a function `F` vanishing outside `J`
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

/-- **Change of the Laplacian.** If `ω'` agrees with `ω` outside a finite set `J` of bonds, then
`Δ_{ω'} h = Δ_ω h - ∑_{j ∈ J} σ_j (D_j h) b_j`. -/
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

/-! ### The identity on a finite set -/

section Dirichlet

variable {ω ω' : Config d} {J : Finset (Bond d)} {D : Finset (Site d)}

/-- **Changing bonds, on a finite set.** Let `ω'` agree with `ω` outside a finite set `J` of bonds.
If `H` and `H'` agree outside `D` and `Δ_{ω'} H' = Δ_ω H` on `D`, then
`H' = H - ∑_{j ∈ J} σ_j (D_j H') G_D b_j`, where `G_D b = killedPotential ω D b`. -/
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

/-- The potentials of a charge `f` in `D` for `ω` and `ω'`, with zero values outside `D`, satisfy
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

/-! ### The identity for functions vanishing at infinity -/

section Decaying

variable {ω ω' : Config d} {J : Finset (Bond d)}

/-- **The remainder is harmonic.** Let `ω'` agree with `ω` outside a finite set `J` of bonds. At a
vertex where `Δ_{ω'} F' = Δ_ω F` and `-Δ_ω (U j) = b_j` for every `j ∈ J`, the remainder
`F' - F + ∑_{j ∈ J} σ_j (D_j F') U j` is `ω`-harmonic. -/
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

/-- **Changing bonds, for functions vanishing at infinity.** Let `ω'` agree with `ω` outside a
finite set `J` of bonds. Let `-Δ_ω F = f`, `-Δ_{ω'} F' = f` and `-Δ_ω (U j) = b_j` on the
infinite cluster `V` of `ω`, all three tending to zero at infinity along `V`. Then on `V`,
`F' = F - ∑_{j ∈ J} σ_j (D_j F') U j`. -/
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

/-- **Changing bonds, for the normalized Green function.** Let `d ≥ 2`, let `ω'` agree with `ω`
outside a finite set `J` of bonds with endpoints in the infinite cluster `V`, with the same
infinite cluster, and let `f` be a neutral charge on a finite set `S ⊆ V`. The potentials
`h = ∑_y g(·, y) f y` and `h' = ∑_y g'(·, y) f y` satisfy
`h' = h - ∑_{j ∈ J} σ_j (D_j h') G b_j` on `V`, where `G b_j = g(·, x) - g(·, x + eᵢ)` for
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
