import SandpilePercolationBall.LocalDensity.MassMomentDeterminant
import SandpilePercolationBall.LocalDensity.Interface

/-!
# The far field of a noncompact potential is not too small

Let `f` be an integer charge supported in a finite set `D` of sites of the infinite cluster `V`,
and let `u` solve `L u = f` on `V`, with `|u| ≤ M` on `V ∖ D`. Let `w = G_D f` be the killed
potential of `f` on `D`, and call the values `L w (y)` at the sites `y` of the exit set of `D` the
*exterior fluxes* of `w`.

* *Zero fluxes give a compact representation.* If all exterior fluxes vanish, then `L w = f` at
  every site (`f` being extended by zero off `D`), so `f` is compactly representable on `D`: it
  lies in `compactLattice ω D`. If moreover `u → 0` at infinity along `V`, then `u = w` on `V` by
  the maximum principle on large balls, so `u` vanishes at all but finitely many sites of `V`.
* *Fluxes are controlled by the far field.* By comparison `|u - w| ≤ M` on `D`, while `w = 0` and
  `|u| ≤ M` on `V ∖ D`; since `L u = 0` at an exit site `y`, `|L w (y)| = |L (w - u) (y)| ≤ 4 d M`.
* *Fluxes are not too small.* A nonzero exterior flux is at least `1 / |det L_D|` in absolute
  value, and `|det L_D| ≤ (2 d + 1) ^ #D` by Hadamard's inequality.

Hence if `f` is not compactly representable on `D`, then `1 ≤ 4 d (2 d + 1) ^ #D M`. For
`D = V ∩ Q_t(z)` with `t ≤ 2 R` and `R ≥ 1`, this gives `M ≥ exp (-6 d 5 ^ d R ^ d)`: the
supremum `M(t)` of `|u|` on `V ∖ Q_t(z)` is at least `e^{-C₂ R^d}`.

## Main statements

* `laplacian_killedPotential_eq_ite`: if all exterior fluxes of `G_D f` vanish, then
  `L (G_D f) = f 1_D` at every site.
* `mem_compactLattice_of_forall_exitSet`, `exists_mem_exitSet_laplacian_killedPotential_ne_zero`:
  zero exterior fluxes give a compact representation.
* `notMem_compactLattice_of_tendsto_zero`: a decaying potential that does not vanish at all but
  finitely many sites of `V` has a charge that is not compactly representable.
* `abs_laplacian_killedPotential_le`: the exterior fluxes are at most `4 d M`.
* `one_le_four_mul_pow_mul_of_notMem_compactLattice`: `1 ≤ 4 d (2 d + 1) ^ #D M`.
* `exp_neg_le_of_notMem_compactLattice`, `exp_neg_le_of_support_infinite`: the lower bound
  `M ≥ exp (-6 d 5 ^ d R ^ d)` for cubes `D = V ∩ Q_t(z)`, `t ≤ 2 R`.
-/

open Filter Topology

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

/-! ### Exterior fluxes and compact representations -/

section Flux

variable {D : Finset (Site d)}

/-- The Laplacian of a function vanishing off `D` vanishes off `D` and its exit set. -/
theorem laplacian_eq_zero_of_notMem_exitSet {w : Site d → ℝ} (hw : ∀ z, z ∉ D → w z = 0)
    {x : Site d} (hxD : x ∉ D) (hx : x ∉ exitSet ω D) : laplacian ω w x = 0 := by
  have : laplacian ω w x = laplacian ω (0 : Site d → ℝ) x :=
    laplacian_congr (hw x hxD) fun z hz =>
      hw z fun hzD => hx (mem_exitSet_of_openAdj hzD hz.symm hxD)
  rw [this, laplacian_zero]
  rfl

/-- **Zero exterior fluxes.** Let `D` be a finite set of sites of the infinite cluster. If the
Laplacian of the killed potential `G_D f` vanishes on the exit set of `D`, then
`L (G_D f) = f 1_D` at every site. -/
theorem laplacian_killedPotential_eq_ite (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (f : Site d → ℝ) (hflux : ∀ y ∈ exitSet ω D, laplacian ω (killedPotential ω D f) y = 0)
    (x : Site d) : laplacian ω (killedPotential ω D f) x = if x ∈ D then f x else 0 := by
  by_cases hxD : x ∈ D
  · simp only [hxD, ↓reduceIte]
    exact laplacian_killedPotential hD f hxD
  · simp only [hxD, ↓reduceIte]
    by_cases hx : x ∈ exitSet ω D
    · exact hflux x hx
    · exact laplacian_eq_zero_of_notMem_exitSet
        (fun z hz => killedPotential_eq_zero_of_notMem f hz) hxD hx

/-- **Zero exterior fluxes give a compact representation.** Let `D` be a finite set of sites of
the infinite cluster and `f` an integer charge. If all exterior fluxes of `G_D f` vanish, then
the restriction of `f` to `D` is compactly representable, with witness `G_D f`. -/
theorem mem_compactLattice_of_forall_exitSet (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (f : Site d → ℤ)
    (hflux : ∀ y ∈ exitSet ω D, laplacian ω (killedPotential ω D fun x => (f x : ℝ)) y = 0) :
    (fun x : D => f x) ∈ compactLattice ω D := by
  rw [mem_compactLattice]
  refine ⟨killedPotential ω D fun x => (f x : ℝ), ?_, fun x hx => ?_, fun x => ?_⟩
  · refine D.finite_toSet.subset fun x hx => ?_
    by_contra hxD
    exact hx (killedPotential_eq_zero_of_notMem _ hxD)
  · exact killedPotential_eq_zero_of_notMem _ fun hxD => hx (hD hxD)
  · rw [laplacian_killedPotential_eq_ite hD _ hflux]
    by_cases hxD : x ∈ D
    · simp only [hxD, ↓reduceIte, extendByZero_of_mem _ hxD]
    · simp only [hxD, ↓reduceIte, extendByZero_of_notMem _ hxD, Int.cast_zero]

/-- **Some exterior flux is nonzero.** If the restriction to `D` of an integer charge `f` is not
compactly representable, then some exterior flux of `G_D f` is nonzero. -/
theorem exists_mem_exitSet_laplacian_killedPotential_ne_zero
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℤ}
    (hnc : (fun x : D => f x) ∉ compactLattice ω D) :
    ∃ y ∈ exitSet ω D, laplacian ω (killedPotential ω D fun x => (f x : ℝ)) y ≠ 0 := by
  by_contra h
  push Not at h
  exact hnc (mem_compactLattice_of_forall_exitSet hD f h)

end Flux

/-! ### Decaying potentials -/

section Decay

/-- **Decaying potentials with infinite support are not compact.** Let `f` be an integer charge
vanishing off a finite set `S`, and let `L u = f` on the infinite cluster `V` with `u → 0` at
infinity along `V`. If `u` does not vanish at all but finitely many sites of `V`, then the
restriction of `f` to `S` is not compactly representable.

Indeed, for a compact representation `w`, the difference `u - w` is harmonic on `V` and tends to
zero at infinity, so it is the limit of the killed potentials of `0` on large balls, which
vanish. -/
theorem notMem_compactLattice_of_tendsto_zero {S : Finset (Site d)} {f : Site d → ℤ}
    (hf : ∀ x, x ∉ S → f x = 0) {u : Site d → ℝ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hnc : (Function.support u ∩ infiniteCluster ω).Infinite) :
    (fun x : S => f x) ∉ compactLattice ω S := by
  intro hmem
  obtain ⟨w, hwf, -, hw⟩ := mem_compactLattice.1 hmem
  have hext : ∀ x, (extendByZero S (fun x : S => f x) x : ℝ) = f x := by
    intro x
    by_cases hx : x ∈ S
    · rw [extendByZero_of_mem _ hx]
    · rw [extendByZero_of_notMem _ hx, hf x hx, Int.cast_zero]
  have hF : ∀ z ∈ infiniteCluster ω,
      laplacian ω (fun x => u x - w x) z = (fun _ => (0 : ℝ)) z := by
    intro z hz
    rw [laplacian_sub_apply, hu z hz, hw z, hext, sub_self]
  have hw0 : Tendsto (fun z : infiniteCluster ω => w z) cofinite (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_cofinite.2 ?_)
    exact (hwf.preimage Subtype.val_injective.injOn).subset fun z hz h0 => hz h0.symm
  have hF0 : Tendsto (fun z : infiniteCluster ω => u z - w z) cofinite (𝓝 0) := by
    simpa only [sub_zero] using hu0.sub hw0
  -- `u = w` on the infinite cluster.
  have hzero : ∀ x ∈ infiniteCluster ω, u x = w x := by
    intro x hx
    have hlim := tendsto_killedPotential_clusterBall hF hF0 0 hx
    have hk : ∀ R : ℝ, killedPotential ω (clusterBall ω 0 R) (fun _ => (0 : ℝ)) x = 0 := by
      intro R
      have h := eq_killedPotential (coe_clusterBall_subset (ω := ω) 0 R) (f := fun _ => (0 : ℝ))
        (u := 0) (fun _ _ => rfl) fun z _ => by rw [laplacian_zero]; rfl
      rw [← h]
      rfl
    simp only [hk] at hlim
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim tendsto_const_nhds)
  apply hnc
  refine hwf.subset fun x hx => ?_
  rw [Function.mem_support, ← hzero x hx.2]
  exact hx.1

end Decay

/-! ### The lower bound -/

section LowerBound

variable {D : Finset (Site d)}

/-- **Exterior fluxes are controlled by the far field.** Let `D` be a finite set of sites of the
infinite cluster, `L u = f` on `D`, and `|u| ≤ M` on `V ∖ D`. At a site `y` of the exit set of `D`
where `L u (y) = 0`, the exterior flux of the killed potential `G_D f` is at most `4 d M`. -/
theorem abs_laplacian_killedPotential_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {f u : Site d → ℝ} {M : ℝ} (hu : ∀ x ∈ D, laplacian ω u x = f x)
    (hM : ∀ x ∈ infiniteCluster ω, x ∉ D → |u x| ≤ M) {y : Site d} (hy : y ∈ exitSet ω D)
    (huy : laplacian ω u y = 0) :
    |laplacian ω (killedPotential ω D f) y| ≤ 4 * d * M := by
  set w := killedPotential ω D f
  have hyV : y ∈ infiniteCluster ω := coe_exitSet_subset_infiniteCluster hD hy
  have hyD : y ∉ D := notMem_of_mem_exitSet hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hyV hyD)
  -- `|w - u| ≤ M` on the infinite cluster.
  have hcmp : ∀ z ∈ infiniteCluster ω, |w z - u z| ≤ M := by
    intro z hz
    by_cases hzD : z ∈ D
    · rw [abs_sub_comm]
      exact abs_sub_killedPotential_le hD hu (fun x hx => hM x
        (coe_exitSet_subset_infiniteCluster hD hx) (notMem_of_mem_exitSet hx)) hzD
    · have hwz : w z = 0 := killedPotential_eq_zero_of_notMem f hzD
      rw [hwz, zero_sub, abs_neg]
      exact hM z hz hzD
  have hL : laplacian ω w y = laplacian ω (fun z => w z - u z) y := by
    rw [laplacian_sub_apply, huy, sub_zero]
  have hb : ∀ z, OpenAdj ω y z → |(w y - u y) - (w z - u z)| ≤ 2 * M := by
    intro z hz
    calc |(w y - u y) - (w z - u z)| ≤ |w y - u y| + |w z - u z| := abs_sub _ _
      _ ≤ M + M := add_le_add (hcmp y hyV) (hcmp z (mem_infiniteCluster_of_openAdj hyV hz))
      _ = 2 * M := by ring
  rw [hL]
  calc |laplacian ω (fun z => w z - u z) y| ≤ 2 * d * (2 * M) :=
        abs_laplacian_le_two_mul_mul_of_forall (by linarith) hb
    _ = 4 * d * M := by ring

/-- **Lower bound for the far field.** Let `D` be a finite set of sites of the infinite cluster,
`f` an integer charge vanishing off `D` whose restriction to `D` is not compactly representable,
and `L u = f` on the infinite cluster `V`. If `|u| ≤ M` on `V ∖ D`, then
`1 ≤ 4 d (2 d + 1) ^ #D M`. -/
theorem one_le_four_mul_pow_mul_of_notMem_compactLattice
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℤ} (hf : ∀ x, x ∉ D → f x = 0)
    {u : Site d → ℝ} (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x) {M : ℝ}
    (hM : ∀ x ∈ infiniteCluster ω, x ∉ D → |u x| ≤ M)
    (hnc : (fun x : D => f x) ∉ compactLattice ω D) :
    1 ≤ 4 * d * (2 * d + 1) ^ D.card * M := by
  obtain ⟨y, hy, hne⟩ := exists_mem_exitSet_laplacian_killedPotential_ne_zero hD hnc
  have hyV := coe_exitSet_subset_infiniteCluster hD hy
  have hyD := notMem_of_mem_exitSet hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hyV hyD)
  have h1 := one_le_abs_det_mul_abs_laplacian_killedPotential hD f hne
  have h2 := abs_laplacian_killedPotential_le hD (f := fun x => (f x : ℝ))
    (fun x hx => hu x (hD hx)) hM hy (by rw [hu y hyV, hf y hyD, Int.cast_zero])
  have h3 := abs_det_dirichletMatrix_le_real ω D
  calc (1 : ℝ) ≤ |((dirichletMatrix ω D).det : ℝ)| *
        |laplacian ω (killedPotential ω D fun x => (f x : ℝ)) y| := h1
    _ ≤ (2 * d + 1) ^ D.card * (4 * d * M) :=
        mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    _ = 4 * d * (2 * d + 1) ^ D.card * M := by ring

/-- `4 d (2 d + 1) ^ N ≤ exp (6 d 5 ^ d R ^ d)` whenever `N ≤ 5 ^ d R ^ d` and `R ≥ 1`. -/
theorem four_mul_pow_le_exp {N R : ℕ} (hR : 1 ≤ R) (hN : N ≤ 5 ^ d * R ^ d) :
    4 * (d : ℝ) * (2 * d + 1) ^ N ≤ Real.exp (6 * d * 5 ^ d * (R : ℝ) ^ d) := by
  set K : ℝ := 5 ^ d * (R : ℝ) ^ d with hK_def
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ hR')
  have hNK : (N : ℝ) ≤ K := by
    rw [hK_def]
    exact_mod_cast hN
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : 4 * (d : ℝ) ≤ Real.exp (4 * d * K) := by
    calc 4 * (d : ℝ) ≤ 4 * d * K := le_mul_of_one_le_right (by positivity) hK1
      _ ≤ 4 * d * K + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ Real.exp (4 * d * K) := Real.add_one_le_exp _
  have h2 : ((2 * d + 1 : ℝ)) ^ N ≤ Real.exp (2 * d * K) := by
    calc ((2 * d + 1 : ℝ)) ^ N ≤ Real.exp (2 * d) ^ N :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) N
      _ = Real.exp (N * (2 * d)) := (Real.exp_nat_mul _ N).symm
      _ ≤ Real.exp (2 * d * K) := by
          rw [Real.exp_le_exp, mul_comm]
          exact mul_le_mul_of_nonneg_left hNK (by positivity)
  calc 4 * (d : ℝ) * (2 * d + 1) ^ N ≤ Real.exp (4 * d * K) * Real.exp (2 * d * K) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp (6 * d * 5 ^ d * (R : ℝ) ^ d) := by
        rw [← Real.exp_add, hK_def]
        ring_nf

/-- The sites of the infinite cluster in `Q_t(z)` number at most `(2 t + 1) ^ d`. -/
theorem card_cubeSites_le_pow (ω : Config d) (z : Site d) (t : ℕ) :
    (cubeSites ω z t).card ≤ (2 * t + 1) ^ d := by
  classical
  unfold cubeSites
  exact (card_filter_le _ _).trans_eq (card_siteCubeAt z t)

/-- **Lower bound for the far field on cubes** (the bound `M(t) ≥ e^{-C₂ R^d}`). Let `R ≥ 1`,
`t ≤ 2 R`, and let `f` be an integer charge vanishing off `V ∩ Q_t(z)` whose restriction to
`V ∩ Q_t(z)` is not compactly representable. If `L u = f` on the infinite cluster `V` and
`|u| ≤ M` on `V ∖ Q_t(z)`, then `M ≥ exp (-6 d 5 ^ d R ^ d)`. -/
theorem exp_neg_le_of_notMem_compactLattice {z : Site d} {R t : ℕ} (hR : 1 ≤ R)
    (ht : t ≤ 2 * R) {f : Site d → ℤ} (hf : ∀ x, x ∉ cubeSites ω z t → f x = 0)
    {u : Site d → ℝ} (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x) {M : ℝ}
    (hM : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → |u x| ≤ M)
    (hnc : (fun x : cubeSites ω z t => f x) ∉ compactLattice ω (cubeSites ω z t)) :
    Real.exp (-(6 * d * 5 ^ d * (R : ℝ) ^ d)) ≤ M := by
  have h := one_le_four_mul_pow_mul_of_notMem_compactLattice (coe_cubeSites_subset ω z t) hf hu
    (fun x hx hxQ => hM x hx fun hxQ' => hxQ (mem_cubeSites.2 ⟨hxQ', hx⟩)) hnc
  have hN : (cubeSites ω z t).card ≤ 5 ^ d * R ^ d := by
    calc (cubeSites ω z t).card ≤ (2 * t + 1) ^ d := card_cubeSites_le_pow ω z t
      _ ≤ (5 * R) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 5 ^ d * R ^ d := mul_pow 5 R d
  have hE := four_mul_pow_le_exp (d := d) hR hN
  set E := Real.exp (6 * d * 5 ^ d * (R : ℝ) ^ d)
  have hM0 : 0 ≤ M := by
    by_contra hneg
    have : 4 * (d : ℝ) * (2 * d + 1) ^ (cubeSites ω z t).card * M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hneg)
    linarith
  have h1 : 1 ≤ E * M := h.trans (mul_le_mul_of_nonneg_right hE hM0)
  calc Real.exp (-(6 * d * 5 ^ d * (R : ℝ) ^ d)) = E⁻¹ := Real.exp_neg _
    _ ≤ E⁻¹ * (E * M) := le_mul_of_one_le_right (inv_nonneg.2 (Real.exp_pos _).le) h1
    _ = M := by rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- **Lower bound for the far field of a noncompact decaying potential** (the bound
`M(t) ≥ e^{-C₂ R^d}`). Let `R ≥ 1`, `t ≤ 2 R`, and let `f` be an integer charge vanishing off
`V ∩ Q_t(z)`. Let `L u = f` on the infinite cluster `V`, with `u → 0` at infinity along `V`, and
suppose that `u` does not vanish at all but finitely many sites of `V`. If `|u| ≤ M` on
`V ∖ Q_t(z)`, then `M ≥ exp (-6 d 5 ^ d R ^ d)`. -/
theorem exp_neg_le_of_support_infinite {z : Site d} {R t : ℕ} (hR : 1 ≤ R) (ht : t ≤ 2 * R)
    {f : Site d → ℤ} (hf : ∀ x, x ∉ cubeSites ω z t → f x = 0) {u : Site d → ℝ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hnc : (Function.support u ∩ infiniteCluster ω).Infinite) {M : ℝ}
    (hM : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → |u x| ≤ M) :
    Real.exp (-(6 * d * 5 ^ d * (R : ℝ) ^ d)) ≤ M :=
  exp_neg_le_of_notMem_compactLattice hR ht hf hu hM
    (notMem_compactLattice_of_tendsto_zero hf hu hu0 hnc)

end LowerBound

end SandpileBall
