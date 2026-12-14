import SandpilePercolationBall.Sandpile.Growth
import SandpilePercolationBall.Probability.TorusHaar
import SandpilePercolationBall.Percolation.ErgodicMaximal
import SandpilePercolationBall.Green.Normalized

/-!
# Basic objects of the local density argument

This file introduces the objects in terms of which the local density theorem is proved: cubes of
the infinite cluster, exterior stencils, phases and their potentials, the lattice of compactly
representable integer charges and its local version, rows of centres, and annealed probabilities
of phase events. Throughout, `V = infiniteCluster ω`, `L = laplacian ω` and `𝕋 = ℝ / ℤ` is
`UnitAddCircle`.

## Main definitions

* `cubeSites ω z n = V ∩ Q_n(z)`, where `Q_n(z) = latticeCube z n` is the closed cube of sup
  radius `n` about `z`.
* `stencil ω D`: the exterior stencil of `D`, the open neighbours of sites of `D` outside `D`.
* `drop h x y = h x - h y`: the drop of `h` along the ordered pair `(x, y)`.
* `fracRep r ∈ [0, 1)`: the representative of a point `r` of `𝕋`.
* `extendPhase r`: a phase on a finite set `S`, extended by `0` off `S`.
* `phasePotential ω D r`: for a phase `r` with `L r = 0` (in `𝕋`) on a finite `D ⊆ V`, the
  unique real `v` with phase `r`, with `v = fracRep ∘ r` off `D`, and with `L v` integer, stable
  and burnable on `D`.
* `representableLattice ω S P`: the integer charges `f` on `S` such that `f`, extended by zero,
  is `L w` for a finitely supported real `w` vanishing off `V ∩ P`.
* `compactLattice ω S`: the compactly representable integer charges on `S` (the case
  `P = ℤ^d`). The Haar law of phases on `S` is the Haar measure of its annihilator in `𝕋^S`.
* `localLattice ω z m A`: the charges on `S_z = cubeSites ω z (m + 1)` represented by witnesses
  supported in `Q_{Am}(z)`; `localHaar ω z m A` is the Haar measure of its annihilator.
* `IsRow Z sep`: the centres `Z` lie on a line parallel to the first coordinate axis, at mutual
  sup distance at least `sep`.
* `annealedProb p S B`: the integral over `ω` of the Haar probability of `B ω` on the
  annihilator of `compactLattice ω (S ω)`.
* `testEvent ω z m lam η`: the phases `r` on `S_z` for which `v_{D_m(z)}(r) - lam τ_{D_m(z)}`
  exceeds `η m²` in absolute value at some site of `D_m(z) = clusterBall ω z m`.

## Main statements

* `phasePotential_spec`, `phasePotential_eq_of`, `eqOn_phasePotential_of`: the phase potential
  is the unique potential with the stated phase, exterior values, and Laplacian.
* `phasePotential_congr`: the phase potential only reads the phase on `D` and its stencil.
* `comap_representableLattice`, `map_restrict_haarAnnihilator_compactLattice`: consistency of the
  lattices and of their Haar laws under restriction to a smaller set.
* `clusterBall_subset_cubeSites`, `stencil_clusterBall_subset_cubeSites`: `D_m(z)` and its
  stencil lie in `S_z`.
-/

open MeasureTheory
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Cubes of the infinite cluster and exterior stencils -/

section Cubes

open Classical in
/-- The sites of the infinite cluster in the closed cube of sup radius `n` about `z`:
`V ∩ Q_n(z)`. -/
noncomputable def cubeSites (ω : Config d) (z : Site d) (n : ℕ) : Finset (Site d) :=
  (siteCubeAt z n).filter (· ∈ infiniteCluster ω)

variable {x y z : Site d} {n : ℕ}

theorem mem_cubeSites : x ∈ cubeSites ω z n ↔ x ∈ latticeCube z n ∧ x ∈ infiniteCluster ω := by
  classical
  simp only [cubeSites, Finset.mem_filter, mem_siteCubeAt]
  rfl

theorem coe_cubeSites (ω : Config d) (z : Site d) (n : ℕ) :
    (cubeSites ω z n : Set (Site d)) = latticeCube z n ∩ infiniteCluster ω :=
  Set.ext fun _ => mem_cubeSites

theorem coe_cubeSites_subset (ω : Config d) (z : Site d) (n : ℕ) :
    (cubeSites ω z n : Set (Site d)) ⊆ infiniteCluster ω :=
  fun _ hx => (mem_cubeSites.1 hx).2

theorem cubeSites_mono {n n' : ℕ} (h : n ≤ n') : cubeSites ω z n ⊆ cubeSites ω z n' := by
  intro x hx
  obtain ⟨hxQ, hxV⟩ := mem_cubeSites.1 hx
  exact mem_cubeSites.2 ⟨fun i => (hxQ i).trans (by exact_mod_cast h), hxV⟩

/-- The exterior stencil of a finite set `D`: the open neighbours of sites of `D` that lie
outside `D`. -/
def stencil (ω : Config d) (D : Finset (Site d)) : Set (Site d) :=
  {y | y ∉ D ∧ ∃ x ∈ D, OpenAdj ω x y}

variable {D : Finset (Site d)}

theorem mem_stencil : y ∈ stencil ω D ↔ y ∉ D ∧ ∃ x ∈ D, OpenAdj ω x y :=
  Iff.rfl

/-- An open neighbour of a site of `D` lies in `D` or in its stencil. -/
theorem mem_or_mem_stencil_of_openAdj (hx : x ∈ D) (hxy : OpenAdj ω x y) :
    y ∈ D ∨ y ∈ stencil ω D := by
  by_cases hy : y ∈ D
  · exact Or.inl hy
  · exact Or.inr ⟨hy, x, hx, hxy⟩

/-- The stencil of a set of sites of the infinite cluster lies in the infinite cluster. -/
theorem stencil_subset_infiniteCluster (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) :
    stencil ω D ⊆ infiniteCluster ω :=
  fun _ ⟨_, _, hx, hxy⟩ => mem_infiniteCluster_of_openAdj (hD hx) hxy

/-- A site at Euclidean distance less than `r` from `z` has all coordinates within `r` of those
of `z`. -/
theorem abs_sub_lt_of_dist_toEuclidean_lt {r : ℝ}
    (h : dist (toEuclidean x) (toEuclidean z) < r) (i : Fin d) : ((|x i - z i| : ℤ) : ℝ) < r := by
  have h1 := PiLp.dist_apply_le (toEuclidean x) (toEuclidean z) i
  have h2 : dist (toEuclidean x i) (toEuclidean z i) = |(x i : ℝ) - (z i : ℝ)| := by
    simp [Real.dist_eq]
  push_cast
  linarith

/-- The cluster ball `D_m(z) = V ∩ B_m(z)` lies in `S_z = V ∩ Q_{m+1}(z)`. -/
theorem clusterBall_subset_cubeSites (ω : Config d) (z : Site d) (m : ℕ) :
    clusterBall ω z m ⊆ cubeSites ω z (m + 1) := by
  intro x hx
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  refine mem_cubeSites.2 ⟨fun i => ?_, hxV⟩
  have := abs_sub_lt_of_dist_toEuclidean_lt hxz i
  have : |x i - z i| < (m : ℤ) := by exact_mod_cast this
  push_cast
  omega

/-- The stencil of the cluster ball `D_m(z)` lies in `S_z = V ∩ Q_{m+1}(z)`. -/
theorem stencil_clusterBall_subset_cubeSites (ω : Config d) (z : Site d) (m : ℕ) :
    stencil ω (clusterBall ω z m) ⊆ cubeSites ω z (m + 1) := by
  rintro y ⟨-, x, hx, hxy⟩
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  refine mem_cubeSites.2 ⟨fun i => ?_, mem_infiniteCluster_of_openAdj hxV hxy⟩
  have h₁ : |x i - z i| < (m : ℤ) := by
    exact_mod_cast abs_sub_lt_of_dist_toEuclidean_lt hxz i
  have h₂ := abs_sub_le_one_of_openAdj hxy i
  have h₃ := abs_sub_le (y i) (x i) (z i)
  rw [abs_sub_comm (y i) (x i)] at h₃
  push_cast
  omega

end Cubes

/-! ### Drops -/

section Drop

/-- The drop `D_e h = ⟨δ_x - δ_y, h⟩ = h x - h y` of `h` along the ordered pair `e = (x, y)`. -/
def drop {G : Type*} [Sub G] (h : Site d → G) (x y : Site d) : G :=
  h x - h y

variable {G : Type*} [AddCommGroup G]

@[simp]
theorem drop_apply (h : Site d → G) (x y : Site d) : drop h x y = h x - h y :=
  rfl

theorem drop_swap (h : Site d → G) (x y : Site d) : drop h y x = -drop h x y :=
  (neg_sub _ _).symm

theorem drop_add (h h' : Site d → G) (x y : Site d) :
    drop (h + h') x y = drop h x y + drop h' x y := by
  simp only [drop_apply, Pi.add_apply]
  abel

theorem drop_sub (h h' : Site d → G) (x y : Site d) :
    drop (h - h') x y = drop h x y - drop h' x y := by
  simp only [drop_apply, Pi.sub_apply]
  abel

end Drop

/-! ### Phases -/

section Phase

/-- The representative in `[0, 1)` of a point of `𝕋 = ℝ / ℤ`. -/
noncomputable def fracRep (r : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco 1 0 r : ℝ)

theorem fracRep_mem_Ico (r : UnitAddCircle) : fracRep r ∈ Set.Ico (0 : ℝ) 1 := by
  have h : fracRep r ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 r).2
  rwa [zero_add] at h

theorem fracRep_nonneg (r : UnitAddCircle) : 0 ≤ fracRep r :=
  (fracRep_mem_Ico r).1

theorem fracRep_lt_one (r : UnitAddCircle) : fracRep r < 1 :=
  (fracRep_mem_Ico r).2

@[simp]
theorem coe_fracRep (r : UnitAddCircle) : ((fracRep r : ℝ) : UnitAddCircle) = r :=
  AddCircle.coe_equivIco

@[simp]
theorem fracRep_coe (x : ℝ) : fracRep (x : UnitAddCircle) = Int.fract x := by
  simp [fracRep]

@[simp]
theorem fracRep_zero : fracRep 0 = 0 := by
  simpa using fracRep_coe 0

/-- Two reals have the same image in `𝕋` exactly when they differ by an integer. -/
theorem coe_eq_coe_iff_exists_int {a b : ℝ} :
    (a : UnitAddCircle) = b ↔ ∃ k : ℤ, a - b = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

/-- A real `a` has phase `r` exactly when `a - fracRep r` is an integer. -/
theorem coe_eq_iff_exists_int_sub_fracRep {a : ℝ} {r : UnitAddCircle} :
    (a : UnitAddCircle) = r ↔ ∃ k : ℤ, a - fracRep r = k := by
  conv_lhs => rw [← coe_fracRep r]
  exact coe_eq_coe_iff_exists_int

/-- The Laplacian commutes with additive group homomorphisms. -/
theorem map_laplacian {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (ω : Config d) (h : Site d → G) (x : Site d) :
    φ (laplacian ω h x) = laplacian ω (fun y => φ (h y)) x := by
  unfold laplacian
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The Laplacian commutes with the projection `ℝ → 𝕋`. -/
theorem coe_laplacian (ω : Config d) (h : Site d → ℝ) (x : Site d) :
    ((laplacian ω h x : ℝ) : UnitAddCircle) = laplacian ω (fun y => (h y : UnitAddCircle)) x :=
  map_laplacian (QuotientAddGroup.mk' _) ω h x

/-- The Laplacian of the representatives projects to the Laplacian of the phase. -/
theorem coe_laplacian_fracRep (ω : Config d) (r : Site d → UnitAddCircle) (x : Site d) :
    ((laplacian ω (fun y => fracRep (r y)) x : ℝ) : UnitAddCircle) = laplacian ω r x := by
  rw [coe_laplacian]
  simp only [coe_fracRep]

/-- `L r = 0` in `𝕋` at `x` exactly when the Laplacian of the representatives of `r` is an
integer at `x`. -/
theorem laplacian_eq_zero_iff_exists_int {r : Site d → UnitAddCircle} {x : Site d} :
    laplacian ω r x = 0 ↔ ∃ k : ℤ, laplacian ω (fun y => fracRep (r y)) x = k := by
  rw [← coe_laplacian_fracRep, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

/-- A phase on a finite set `S`, extended by `0` off `S`. -/
def extendPhase {S : Finset (Site d)} (r : S → UnitAddCircle) : Site d → UnitAddCircle :=
  fun x => if hx : x ∈ S then r ⟨x, hx⟩ else 0

variable {S : Finset (Site d)}

theorem extendPhase_of_mem (r : S → UnitAddCircle) {x : Site d} (hx : x ∈ S) :
    extendPhase r x = r ⟨x, hx⟩ := by
  simp [extendPhase, hx]

theorem extendPhase_of_notMem (r : S → UnitAddCircle) {x : Site d} (hx : x ∉ S) :
    extendPhase r x = 0 := by
  simp [extendPhase, hx]

@[simp]
theorem extendPhase_coe (r : S → UnitAddCircle) (x : S) : extendPhase r x = r x :=
  extendPhase_of_mem r x.2

end Phase

/-! ### Phase potentials -/

section PhasePotential

variable {D : Finset (Site d)} {r r' : Site d → UnitAddCircle} {x : Site d}

open Classical in
/-- The phase potential `v_D(r)`. Let `D` be a finite set of sites of the infinite cluster and
`r` a phase with `L r = 0` in `𝕋` on `D`. Then `v_D(r)` is the unique real function with phase
`r` (that is, `v_D(r) - fracRep ∘ r` is an integer), equal to `fracRep ∘ r` off `D`, and whose
Laplacian is an integer, stable and burnable function on `D` (`phasePotential_spec`,
`phasePotential_eq_of`). If `D` is not a set of sites of the infinite cluster, or if `L r ≠ 0`
somewhere on `D`, the definition returns `fracRep ∘ r`. -/
noncomputable def phasePotential (ω : Config d) (D : Finset (Site d))
    (r : Site d → UnitAddCircle) : Site d → ℝ :=
  if h : (D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ x ∈ D, laplacian ω r x = 0 then
    (existsUnique_phasePotential ω h.1 (fun y => fracRep (r y))
      fun x hx => laplacian_eq_zero_iff_exists_int.1 (h.2 x hx)).choose
  else fun y => fracRep (r y)

/-- Outside of its hypotheses, the phase potential is `fracRep ∘ r`. -/
theorem phasePotential_of_not
    (h : ¬((D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ x ∈ D, laplacian ω r x = 0)) :
    phasePotential ω D r = fun y => fracRep (r y) := by
  unfold phasePotential
  split_ifs
  rfl

/-- The phase potential differs from the representatives of its phase by integers. -/
theorem exists_int_phasePotential_sub_fracRep (ω : Config d) (D : Finset (Site d))
    (r : Site d → UnitAddCircle) (x : Site d) :
    ∃ k : ℤ, phasePotential ω D r x - fracRep (r x) = k := by
  unfold phasePotential
  split_ifs with h
  · set hc := existsUnique_phasePotential ω h.1 (fun y => fracRep (r y))
      fun x hx => laplacian_eq_zero_iff_exists_int.1 (h.2 x hx)
    by_cases hx : x ∈ D
    · exact hc.choose_spec.1 x hx
    · exact ⟨0, by rw [hc.choose_spec.2.1 x hx, sub_self, Int.cast_zero]⟩
  · exact ⟨0, by rw [sub_self, Int.cast_zero]⟩

/-- The phase potential has phase `r`. -/
@[simp]
theorem coe_phasePotential (ω : Config d) (D : Finset (Site d)) (r : Site d → UnitAddCircle)
    (x : Site d) : ((phasePotential ω D r x : ℝ) : UnitAddCircle) = r x :=
  coe_eq_iff_exists_int_sub_fracRep.2 (exists_int_phasePotential_sub_fracRep ω D r x)

/-- Off `D`, the phase potential is the representative of the phase in `[0, 1)`. -/
theorem phasePotential_of_notMem (hx : x ∉ D) : phasePotential ω D r x = fracRep (r x) := by
  unfold phasePotential
  split_ifs with h
  · exact (existsUnique_phasePotential ω h.1 (fun y => fracRep (r y))
      fun x hx => laplacian_eq_zero_iff_exists_int.1 (h.2 x hx)).choose_spec.2.1 x hx
  · rfl

/-- The Laplacian of the phase potential is an integer, stable and burnable function on `D`. -/
theorem exists_laplacian_phasePotential (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hr : ∀ x ∈ D, laplacian ω r x = 0) :
    ∃ s : Site d → ℤ, (∀ x ∈ D, laplacian ω (phasePotential ω D r) x = s x) ∧
      IsStableOn ω s D ∧ IsBurnable ω s D := by
  unfold phasePotential
  split_ifs with h
  · exact (existsUnique_phasePotential ω h.1 (fun y => fracRep (r y))
      fun x hx => laplacian_eq_zero_iff_exists_int.1 (h.2 x hx)).choose_spec.2.2
  · exact absurd ⟨hD, hr⟩ h

/-- **Characterization of the phase potential.** Let `D` be a finite set of sites of the infinite
cluster and `r` a phase with `L r = 0` on `D`. The phase potential `v = v_D(r)` has phase `r`,
equals the representatives `fracRep ∘ r ∈ [0, 1)` off `D`, and its Laplacian is an integer,
stable and burnable function on `D`. -/
theorem phasePotential_spec (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hr : ∀ x ∈ D, laplacian ω r x = 0) :
    (∀ x, ((phasePotential ω D r x : ℝ) : UnitAddCircle) = r x) ∧
      (∀ x, x ∉ D → phasePotential ω D r x = fracRep (r x)) ∧
      ∃ s : Site d → ℤ, (∀ x ∈ D, laplacian ω (phasePotential ω D r) x = s x) ∧
        IsStableOn ω s D ∧ IsBurnable ω s D :=
  ⟨coe_phasePotential ω D r, fun _ hx => phasePotential_of_notMem hx,
    exists_laplacian_phasePotential hD hr⟩

/-- If a real `v` has phase `r` on `D` and on its stencil, and `L v` is an integer on `D`, then
`L r = 0` in `𝕋` on `D`. -/
theorem laplacian_eq_zero_of_coe_eq {v : Site d → ℝ} {s : Site d → ℤ}
    (hv : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (v y : UnitAddCircle) = r y)
    (hs : ∀ x ∈ D, laplacian ω v x = s x) : ∀ x ∈ D, laplacian ω r x = 0 := by
  intro x hx
  have hcongr : laplacian ω r x = laplacian ω (fun y => (v y : UnitAddCircle)) x :=
    laplacian_congr (hv x (Or.inl hx)).symm fun y hxy =>
      (hv y (mem_or_mem_stencil_of_openAdj hx hxy)).symm
  rw [hcongr, ← coe_laplacian, hs x hx, AddCircle.coe_eq_zero_iff]
  exact ⟨s x, by simp⟩

/-- **Uniqueness of the phase potential on `D`.** Let `D` be a finite set of sites of the
infinite cluster. A real `v` with phase `r` on `D`, equal to `fracRep ∘ r` on the stencil of `D`,
whose Laplacian is an integer, stable and burnable function on `D`, agrees with `v_D(r)` on
`D`. -/
theorem eqOn_phasePotential_of (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {v : Site d → ℝ}
    {s : Site d → ℤ} (hv : ∀ x ∈ D, (v x : UnitAddCircle) = r x)
    (hvS : ∀ y ∈ stencil ω D, v y = fracRep (r y))
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hst : IsStableOn ω s D) (hb : IsBurnable ω s D) :
    ∀ x ∈ D, v x = phasePotential ω D r x := by
  classical
  have hv' : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (v y : UnitAddCircle) = r y := by
    rintro y (hy | hy)
    · exact hv y hy
    · rw [hvS y hy, coe_fracRep]
  have hr := laplacian_eq_zero_of_coe_eq hv' hs
  obtain ⟨s', hs', hst', hb'⟩ := exists_laplacian_phasePotential hD hr
  have hk : ∀ y, (y ∈ D ∨ ∃ z ∈ D, OpenAdj ω z y) →
      ∃ k : ℤ, v y - phasePotential ω D r y = k := by
    intro y hy
    have hy' : y ∈ D ∨ y ∈ stencil ω D := by
      rcases hy with hy | ⟨z, hz, hzy⟩
      · exact Or.inl hy
      · exact mem_or_mem_stencil_of_openAdj hz hzy
    exact coe_eq_coe_iff_exists_int.1 (by rw [hv' y hy', coe_phasePotential])
  choose! k hk using hk
  refine eq_of_isStableOn_of_isBurnableOn hs hs' hst hb hst' hb' hk fun x hx y hxy hy => ?_
  rw [hvS y ⟨hy, x, hx, hxy⟩, phasePotential_of_notMem hy]

/-- **Uniqueness of the phase potential.** Let `D` be a finite set of sites of the infinite
cluster. A real `v` with phase `r` on `D`, equal to `fracRep ∘ r` off `D`, whose Laplacian is an
integer, stable and burnable function on `D`, is the phase potential `v_D(r)`. -/
theorem phasePotential_eq_of (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {v : Site d → ℝ}
    {s : Site d → ℤ} (hv : ∀ x ∈ D, (v x : UnitAddCircle) = r x)
    (hvD : ∀ x, x ∉ D → v x = fracRep (r x))
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hst : IsStableOn ω s D) (hb : IsBurnable ω s D) :
    v = phasePotential ω D r := by
  funext x
  by_cases hx : x ∈ D
  · exact eqOn_phasePotential_of hD hv (fun y hy => hvD y hy.1) hs hst hb x hx
  · rw [hvD x hx, phasePotential_of_notMem hx]

/-- The phase potential `v_D(r)` only depends on the phase `r` on `D` and its stencil. -/
theorem phasePotential_congr (h : ∀ x, (x ∈ D ∨ x ∈ stencil ω D) → r x = r' x) :
    ∀ x, (x ∈ D ∨ x ∈ stencil ω D) → phasePotential ω D r x = phasePotential ω D r' x := by
  have hL : ∀ x ∈ D, laplacian ω r x = laplacian ω r' x := fun x hx =>
    laplacian_congr (h x (Or.inl hx)) fun y hxy => h y (mem_or_mem_stencil_of_openAdj hx hxy)
  by_cases hyp : (D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ x ∈ D, laplacian ω r x = 0
  · obtain ⟨hD, hr⟩ := hyp
    obtain ⟨s, hs, hst, hb⟩ := exists_laplacian_phasePotential hD hr
    have hD' := eqOn_phasePotential_of (r := r') hD
      (fun x hx => by rw [coe_phasePotential, h x (Or.inl hx)])
      (fun y hy => by rw [phasePotential_of_notMem hy.1, h y (Or.inr hy)]) hs hst hb
    rintro x (hx | hx)
    · exact hD' x hx
    · rw [phasePotential_of_notMem hx.1, phasePotential_of_notMem hx.1, h x (Or.inr hx)]
  · have hyp' : ¬((D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ x ∈ D, laplacian ω r' x = 0) :=
      fun ⟨hD, hr'⟩ => hyp ⟨hD, fun x hx => (hL x hx).trans (hr' x hx)⟩
    intro x hx
    simp only [phasePotential_of_not hyp, phasePotential_of_not hyp', h x hx]

end PhasePotential

/-! ### Representable integer charges -/

section Lattice

variable {S S' : Finset (Site d)}

theorem extendByZero_zero (S : Finset (Site d)) : extendByZero S (0 : S → ℤ) = 0 := by
  funext x
  unfold extendByZero
  split_ifs <;> rfl

theorem extendByZero_add (f g : S → ℤ) :
    extendByZero S (f + g) = extendByZero S f + extendByZero S g := by
  funext x
  simp only [extendByZero, Pi.add_apply]
  split_ifs <;> simp

theorem extendByZero_neg (f : S → ℤ) : extendByZero S (-f) = -extendByZero S f := by
  funext x
  simp only [extendByZero, Pi.neg_apply]
  split_ifs <;> simp

private theorem injective_inclusion (h : S ⊆ S') :
    Function.Injective fun s : S => (⟨s, h s.2⟩ : S') :=
  fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)

/-- Extending by zero from `S` to `S' ⊇ S` and then from `S'` to all sites is extending by zero
from `S`. -/
theorem extendByZero_extend (h : S ⊆ S') (f : S → ℤ) :
    extendByZero S' (Function.extend (fun s : S => (⟨s, h s.2⟩ : S')) f 0) =
      extendByZero S f := by
  have hinj := injective_inclusion h
  funext x
  by_cases hx : x ∈ S
  · rw [extendByZero_of_mem _ (h hx), extendByZero_of_mem _ hx]
    exact hinj.extend_apply f 0 ⟨x, hx⟩
  · rw [extendByZero_of_notMem _ hx]
    by_cases hx' : x ∈ S'
    · rw [extendByZero_of_mem _ hx', Function.extend_apply', Pi.zero_apply]
      rintro ⟨s, hs⟩
      have hsx : (s : Site d) = x := congrArg Subtype.val hs
      exact hx (hsx ▸ s.2)
    · rw [extendByZero_of_notMem _ hx']

/-- `representableLattice ω S P`: the integer charges `f` on the finite set `S` such that `f`,
extended by zero, is the Laplacian `L w` of a finitely supported real function `w` vanishing off
`V ∩ P`. -/
def representableLattice (ω : Config d) (S : Finset (Site d)) (P : Set (Site d)) :
    AddSubgroup (S → ℤ) where
  carrier := {f | ∃ w : Site d → ℝ, (Function.support w).Finite ∧
    Function.support w ⊆ P ∩ infiniteCluster ω ∧
    ∀ x, laplacian ω w x = (extendByZero S f x : ℝ)}
  zero_mem' := ⟨0, by simp, by simp, fun x => by simp [extendByZero_zero]⟩
  add_mem' := by
    rintro f g ⟨w, hwf, hwP, hw⟩ ⟨w', hwf', hwP', hw'⟩
    refine ⟨w + w', (hwf.union hwf').subset (Function.support_add w w'),
      (Function.support_add w w').trans (Set.union_subset hwP hwP'), fun x => ?_⟩
    rw [laplacian_add, Pi.add_apply, hw, hw', extendByZero_add, Pi.add_apply, Int.cast_add]
  neg_mem' := by
    rintro f ⟨w, hwf, hwP, hw⟩
    refine ⟨-w, by rwa [Function.support_neg], by rwa [Function.support_neg], fun x => ?_⟩
    rw [laplacian_neg, Pi.neg_apply, hw, extendByZero_neg, Pi.neg_apply, Int.cast_neg]

variable {P P' : Set (Site d)}

theorem mem_representableLattice {f : S → ℤ} :
    f ∈ representableLattice ω S P ↔ ∃ w : Site d → ℝ, (Function.support w).Finite ∧
      Function.support w ⊆ P ∩ infiniteCluster ω ∧
      ∀ x, laplacian ω w x = (extendByZero S f x : ℝ) :=
  Iff.rfl

theorem representableLattice_mono (h : P ⊆ P') :
    representableLattice ω S P ≤ representableLattice ω S P' := by
  rintro f ⟨w, hwf, hwP, hw⟩
  exact ⟨w, hwf, hwP.trans (Set.inter_subset_inter_left _ h), hw⟩

/-- **Consistency under restriction.** For `S ⊆ S'`, the charges on `S` whose extension by zero
to `S'` is representable are exactly the representable charges on `S`. -/
theorem comap_representableLattice (h : S ⊆ S') (P : Set (Site d)) :
    (representableLattice ω S' P).comap
        (Function.ExtendByZero.hom ℤ fun s : S => (⟨s, h s.2⟩ : S')) =
      representableLattice ω S P := by
  ext f
  rw [AddSubgroup.mem_comap, mem_representableLattice, mem_representableLattice]
  have hext : Function.ExtendByZero.hom ℤ (fun s : S => (⟨s, h s.2⟩ : S')) f =
      Function.extend (fun s : S => (⟨s, h s.2⟩ : S')) f 0 := rfl
  rw [hext, extendByZero_extend h f]

/-- `LL(S)`: the integer charges `f` on the finite set `S` that are *compactly representable*:
`f`, extended by zero, is the Laplacian `L w` of a finitely supported real function `w` on the
infinite cluster (vanishing off it). The Haar law of phases on `S` is the Haar measure of the
annihilator of `compactLattice ω S` in `𝕋^S`. -/
def compactLattice (ω : Config d) (S : Finset (Site d)) : AddSubgroup (S → ℤ) :=
  representableLattice ω S Set.univ

theorem mem_compactLattice {f : S → ℤ} :
    f ∈ compactLattice ω S ↔ ∃ w : Site d → ℝ, (Function.support w).Finite ∧
      (∀ x, x ∉ infiniteCluster ω → w x = 0) ∧
      ∀ x, laplacian ω w x = (extendByZero S f x : ℝ) := by
  rw [compactLattice, mem_representableLattice]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [Set.univ_inter]
  exact ⟨fun h x hx => by_contra fun hw => hx (h hw), fun h x hx => by_contra fun hV => hx (h x hV)⟩

theorem representableLattice_le_compactLattice (P : Set (Site d)) :
    representableLattice ω S P ≤ compactLattice ω S :=
  representableLattice_mono (Set.subset_univ P)

/-- **Consistency under restriction.** For `S ⊆ S'`, a charge on `S` is compactly representable
exactly when its extension by zero to `S'` is. -/
theorem comap_compactLattice (h : S ⊆ S') :
    (compactLattice ω S').comap (Function.ExtendByZero.hom ℤ fun s : S => (⟨s, h s.2⟩ : S')) =
      compactLattice ω S :=
  comap_representableLattice h Set.univ

/-- **Consistency of the Haar laws of phases under restriction.** For `S ⊆ S'`, the restriction
to `S` of a Haar-distributed phase on the annihilator of `LL(S')` is Haar distributed on the
annihilator of `LL(S)`. -/
theorem map_restrict_haarAnnihilator_compactLattice (h : S ⊆ S') :
    (haarAnnihilator (compactLattice ω S')).map (fun r (s : S) => r ⟨s, h s.2⟩) =
      haarAnnihilator (compactLattice ω S) := by
  rw [map_restrict_haarAnnihilator _ (injective_inclusion h), comap_compactLattice h]

/-- The local version of `LL(S_z)` on `S_z = cubeSites ω z (m + 1)`: the integer charges on
`S_z` that, extended by zero, are `L w` for a real `w` supported in `V ∩ Q_{Am}(z)`. Since `L w`
vanishes more than one step outside `Q_{Am}(z)`, the equations `L w = f` only need to be tested
on `S_z` and on `Q_{Am}(z)` enlarged by one step. -/
noncomputable def localLattice (ω : Config d) (z : Site d) (m A : ℕ) :
    AddSubgroup (cubeSites ω z (m + 1) → ℤ) :=
  representableLattice ω (cubeSites ω z (m + 1)) (latticeCube z (A * m))

theorem localLattice_le_compactLattice (ω : Config d) (z : Site d) (m A : ℕ) :
    localLattice ω z m A ≤ compactLattice ω (cubeSites ω z (m + 1)) :=
  representableLattice_le_compactLattice _

/-- The Haar law of phases on the local group `𝒯_z`, the annihilator of
`localLattice ω z m A`. -/
noncomputable def localHaar (ω : Config d) (z : Site d) (m A : ℕ) :
    Measure (cubeSites ω z (m + 1) → UnitAddCircle) :=
  haarAnnihilator (localLattice ω z m A)

instance (ω : Config d) (z : Site d) (m A : ℕ) : IsProbabilityMeasure (localHaar ω z m A) := by
  rw [localHaar]
  infer_instance

end Lattice

/-! ### Rows of centres -/

section Row

/-- A row of centres with spacing `sep`: all centres lie on one line parallel to the first
coordinate axis (they agree in every other coordinate), and distinct centres are at sup distance
at least `sep`. -/
def IsRow (Z : Finset (Site d)) (sep : ℕ) : Prop :=
  (∀ z ∈ Z, ∀ y ∈ Z, ∀ i : Fin d, (i : ℕ) ≠ 0 → z i = y i) ∧
    ∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → ∃ i : Fin d, (sep : ℤ) ≤ |z i - y i|

variable {Z Z' : Finset (Site d)} {sep sep' : ℕ}

theorem IsRow.subset (hZ : IsRow Z sep) (h : Z' ⊆ Z) : IsRow Z' sep :=
  ⟨fun z hz y hy => hZ.1 z (h hz) y (h hy), fun z hz y hy => hZ.2 z (h hz) y (h hy)⟩

theorem IsRow.mono (hZ : IsRow Z sep) (h : sep' ≤ sep) : IsRow Z sep' :=
  ⟨hZ.1, fun z hz y hy hzy => by
    obtain ⟨i, hi⟩ := hZ.2 z hz y hy hzy
    exact ⟨i, le_trans (by exact_mod_cast h) hi⟩⟩

theorem isRow_singleton (z : Site d) (sep : ℕ) : IsRow {z} sep :=
  ⟨by simp, by simp⟩

/-- On a row, distinct centres are at distance at least `sep` along the first coordinate. -/
theorem IsRow.le_abs_sub (hZ : IsRow Z sep) (hd : 0 < d) {z y : Site d} (hz : z ∈ Z)
    (hy : y ∈ Z) (hzy : z ≠ y) : (sep : ℤ) ≤ |z ⟨0, hd⟩ - y ⟨0, hd⟩| := by
  obtain ⟨i, hi⟩ := hZ.2 z hz y hy hzy
  by_cases hi0 : (i : ℕ) = 0
  · have : i = ⟨0, hd⟩ := Fin.ext hi0
    rwa [this] at hi
  · rw [hZ.1 z hz y hy i hi0, sub_self, abs_zero] at hi
    exact hi.trans (abs_nonneg _)

end Row

/-! ### Annealed probabilities and the test events -/

section Annealed

/-- The annealed probability of an event `B ω` on the phases of a finite set `S ω`: the
integral over the bond configuration `ω` of the Haar probability of `B ω` on the annihilator of
`LL(S ω)`. -/
noncomputable def annealedProb (p : unitInterval) (S : Config d → Finset (Site d))
    (B : (ω : Config d) → Set (S ω → UnitAddCircle)) : ℝ≥0∞ :=
  ∫⁻ ω, haarAnnihilator (compactLattice ω (S ω)) (B ω) ∂percolation d p

theorem annealedProb_mono {p : unitInterval} {S : Config d → Finset (Site d)}
    {B B' : (ω : Config d) → Set (S ω → UnitAddCircle)} (h : ∀ ω, B ω ⊆ B' ω) :
    annealedProb p S B ≤ annealedProb p S B' :=
  lintegral_mono fun ω => measure_mono (h ω)

theorem annealedProb_le_one (p : unitInterval) (S : Config d → Finset (Site d))
    (B : (ω : Config d) → Set (S ω → UnitAddCircle)) : annealedProb p S B ≤ 1 := by
  calc annealedProb p S B ≤ ∫⁻ _, 1 ∂percolation d p := lintegral_mono fun ω => prob_le_one
    _ = 1 := by simp

/-- The test event `B_z(η)` on the phases of `S_z = V ∩ Q_{m+1}(z)`: for the phase potential
`v_{D_m(z)}(r)` of the cluster ball `D_m(z) = V ∩ B_m(z)` and its torsion function
`τ_{D_m(z)}`, some site `x ∈ D_m(z)` has `|v_{D_m(z)}(r)(x) - lam τ_{D_m(z)}(x)| > η m²`. -/
def testEvent (ω : Config d) (z : Site d) (m : ℕ) (lam η : ℝ) :
    Set (cubeSites ω z (m + 1) → UnitAddCircle) :=
  {r | ∃ x ∈ clusterBall ω z m, η * (m : ℝ) ^ 2 <
    |phasePotential ω (clusterBall ω z m) (extendPhase r) x -
      lam * torsion ω (clusterBall ω z m) x|}

/-- The test events decrease as the threshold increases. -/
theorem testEvent_anti {z : Site d} {m : ℕ} {lam η η' : ℝ} (h : η ≤ η') :
    testEvent ω z m lam η' ⊆ testEvent ω z m lam η := by
  rintro r ⟨x, hx, hlt⟩
  refine ⟨x, hx, lt_of_le_of_lt ?_ hlt⟩
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end Annealed

end SandpileBall
