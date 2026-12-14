import SandpilePercolationBall.LocalDensity.DetLower
import SandpilePercolationBall.LocalDensity.ProtectMoment

/-!
# The estimate (massmoment)

Let `V = infiniteCluster ω` and `L = laplacian ω`. An integer charge `f : ℤ^d → ℤ` is *compactly
representable* (`IsCompactCharge ω f`) if `f = L w` at every site for a finitely supported real
`w` vanishing off `V`. For a charge vanishing off a finite set `S` this is membership of its
restriction in `compactLattice ω S`. For a neutral charge carried by a finite set `S ⊆ V` and the
Green function `g` of `V` normalized at infinity, it is finiteness of the support on `V` of the
Green potential `G f = ∑_{y ∈ S} g(·, y) f(y)`: a decaying solution of `L u = f` on `V` is unique,
so `G f` is a compact representation when one exists.

The estimate (massmoment) of Section 6 says that there are `C, c > 0` and `D₀` such that, for
`D ≥ D₀` and every neutral integer charge `f` vanishing off `Q_{D/4}(0)` with
`‖f‖₁ ≤ D^{2d}`,
`ℙ{f is carried by V, G f is not finitely supported, |β(f)| ≤ exp(-C D^d)} ≤ exp(-c (log D)^{1.8})`,
where `β(f) = ∑_x f(x) Φ(x)_2` is the moment of `f` against the second coordinate of a coordinate
lift `Φ`. We state it with the noncompactness written as `¬ IsCompactCharge ω f` and the moment
taken against some coordinate lift at the origin (`MassMomentInput`). Coordinate lifts are almost
surely unique up to constants, so for a neutral charge carried by `V` the moment does not depend
on the lift; accordingly the estimate follows from the same bound for the moment against the
chosen lift (`massMomentInput_of_liftMoment`).

## Main definitions

* `IsCompactCharge ω f`: `f = L w` for a finitely supported `w` vanishing off `V`.
* `MassMomentInput d p`: the estimate (massmoment).

## Main statements

* `isCompactCharge_iff_mem_compactLattice`, `isCompactCharge_extendByZero_iff`: compact
  representability is membership in `compactLattice ω S`.
* `IsNormalizedGreenFunction.isCompactCharge_iff`: a neutral charge carried by `V` is compactly
  representable if and only if its Green potential is finitely supported on `V`.
* `massMomentInput_of_liftMoment`: (massmoment) for the moment against the chosen coordinate lift
  gives `MassMomentInput`, when coordinate lifts are almost surely unique up to constants.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Compactly representable charges -/

/-- The integer charge `f` is *compactly representable* on the infinite cluster `V`: `f = L w` at
every site for a finitely supported real function `w` vanishing off `V`. -/
def IsCompactCharge (ω : Config d) (f : Site d → ℤ) : Prop :=
  ∃ w : Site d → ℝ, (Function.support w).Finite ∧ (∀ x, x ∉ infiniteCluster ω → w x = 0) ∧
    ∀ x, laplacian ω w x = f x

/-- A charge on a finite set `S` lies in `compactLattice ω S` if and only if its extension by zero
is compactly representable. -/
theorem isCompactCharge_extendByZero_iff {S : Finset (Site d)} {f : S → ℤ} :
    IsCompactCharge ω (extendByZero S f) ↔ f ∈ compactLattice ω S :=
  mem_compactLattice.symm

/-- A charge `F` vanishing off a finite set `S` is compactly representable if and only if its
restriction to `S` lies in `compactLattice ω S`. -/
theorem isCompactCharge_iff_mem_compactLattice {S : Finset (Site d)} {F : Site d → ℤ}
    (hF : ∀ x, x ∉ S → F x = 0) :
    IsCompactCharge ω F ↔ (fun x : S => F x) ∈ compactLattice ω S := by
  have hext : extendByZero S (fun x : S => F x) = F := by
    funext x
    by_cases hx : x ∈ S
    · rw [extendByZero_of_mem _ hx]
    · rw [extendByZero_of_notMem _ hx, hF x hx]
  rw [← isCompactCharge_extendByZero_iff, hext]

/-- **Compact representations through the Green potential.** Let `d ≥ 2`, `g` the Green function
of `V` normalized at infinity, and `f` a neutral integer charge carried by a finite set `S ⊆ V`.
Then `f` is compactly representable if and only if its Green potential
`G f = ∑_{y ∈ S} g(·, y) f(y)` vanishes at all but finitely many sites of `V`.

If `G f` is finitely supported on `V`, then `G f` on `V`, extended by zero, is a compact
representation. Conversely `G f` solves `L u = f` on `V` and tends to zero at infinity, and a
decaying potential with infinite support is not compactly representable. -/
theorem IsNormalizedGreenFunction.isCompactCharge_iff (hd : 2 ≤ d) {a : ℝ}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℤ} (hf : ∀ x, x ∉ S → f x = 0)
    (hneutral : ∑ y ∈ S, f y = 0) :
    IsCompactCharge ω f ↔
      (Function.support (fun x => ∑ y ∈ S, g x y * (f y : ℝ)) ∩ infiniteCluster ω).Finite := by
  classical
  obtain ⟨hu0, hu⟩ := hg.tendsto_and_laplacian_sum_mul_intCast hd hS hneutral
  set u : Site d → ℝ := fun x => ∑ y ∈ S, g x y * (f y : ℝ)
  have hLu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x := by
    intro x hx
    rw [hu x hx]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
    · simp only [hxS, ↓reduceIte, hf x hxS, Int.cast_zero]
  constructor
  · intro hc
    by_contra hinf
    exact notMem_compactLattice_of_tendsto_zero hf hLu hu0 hinf
      ((isCompactCharge_iff_mem_compactLattice hf).1 hc)
  · intro hfin
    refine ⟨fun x => if x ∈ infiniteCluster ω then u x else 0, hfin.subset fun x hx => ?_,
      fun x hx => by simp only [hx, ↓reduceIte], fun x => ?_⟩
    · by_cases hxV : x ∈ infiniteCluster ω
      · simp only [Function.mem_support, hxV, ↓reduceIte] at hx
        exact ⟨hx, hxV⟩
      · simp only [Function.mem_support, hxV, ↓reduceIte, ne_eq, not_true_eq_false] at hx
    · by_cases hxV : x ∈ infiniteCluster ω
      · rw [← hLu x hxV]
        refine laplacian_congr (by simp only [hxV, ↓reduceIte]) fun y hxy => ?_
        simp only [mem_infiniteCluster_of_openAdj hxV hxy, ↓reduceIte]
      · have hfx : f x = 0 := hf x fun hxS => hxV (hS hxS)
        have h0 : laplacian ω (fun x => if x ∈ infiniteCluster ω then u x else 0) x =
            laplacian ω (0 : Site d → ℝ) x := by
          refine laplacian_congr (by simp only [hxV, ↓reduceIte, Pi.zero_apply])
            fun y hxy => ?_
          have hyV : y ∉ infiniteCluster ω := fun hyV =>
            hxV (mem_infiniteCluster_of_openAdj hyV hxy.symm)
          simp only [hyV, ↓reduceIte, Pi.zero_apply]
        rw [h0, laplacian_zero, hfx, Int.cast_zero]
        rfl

/-! ### The estimate (massmoment) -/

/-- **The estimate (massmoment).** There are constants `C, c > 0` and `D₀` with the following
property. Let `D ≥ D₀` and let `f` be an integer charge vanishing off the cube `Q_{D/4}(0)`, with
`∑_x f(x) = 0` and `∑_x |f(x)| ≤ D^{2d}`, and let `i` be the second coordinate. Then the
probability that `f` vanishes off the infinite cluster `V`, is not compactly representable on `V`
(equivalently, its Green potential is not finitely supported), and has moment
`β(f) = ∑_x f(x) Φ(x)_i` of absolute value at most `exp(-C D^d)` against some coordinate lift `Φ`
at the origin, is at most `exp(-c (log D)^{1.8})`. -/
def MassMomentInput (d : ℕ) (p : unitInterval) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ f : Site d → ℤ,
    (∀ x, x ∉ latticeCube 0 (D / 4) → f x = 0) → ∑ x ∈ siteCubeAt 0 (D / 4), f x = 0 →
    ∑ x ∈ siteCubeAt 0 (D / 4), |f x| ≤ (D : ℤ) ^ (2 * d) → ∀ i : Fin d, (i : ℕ) = 1 →
    (percolation d p).real {ω | Function.support f ⊆ infiniteCluster ω ∧
      ¬ IsCompactCharge ω f ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ ∧
        |∑ x ∈ siteCubeAt 0 (D / 4), (f x : ℝ) * Φ x i| ≤ Real.exp (-(C * (D : ℝ) ^ d))} ≤
      Real.exp (-(c * Real.log D ^ (1.8 : ℝ)))

/-- **(massmoment) through the chosen lift.** Suppose coordinate lifts are almost surely unique up
to constants. If the bound of (massmoment) holds for the moment `β(f)` against the chosen
coordinate lift at the origin, on the event that a coordinate lift at the origin exists, then
`MassMomentInput` holds: for a neutral charge carried by `V` the moment does not depend on the
lift. -/
theorem massMomentInput_of_liftMoment {p : unitInterval}
    (hU : ∀ᵐ ω ∂percolation d p, CoordinateLiftsUnique ω)
    (h : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ f : Site d → ℤ,
      (∀ x, x ∉ latticeCube 0 (D / 4) → f x = 0) → ∑ x ∈ siteCubeAt 0 (D / 4), f x = 0 →
      ∑ x ∈ siteCubeAt 0 (D / 4), |f x| ≤ (D : ℤ) ^ (2 * d) → ∀ i : Fin d, (i : ℕ) = 1 →
      (percolation d p).real {ω | Function.support f ⊆ infiniteCluster ω ∧
        ¬ IsCompactCharge ω f ∧ (∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) ∧
          |liftMoment i ω f| ≤ Real.exp (-(C * (D : ℝ) ^ d))} ≤
        Real.exp (-(c * Real.log D ^ (1.8 : ℝ)))) :
    MassMomentInput d p := by
  classical
  obtain ⟨C, c, hC, hc, D₀, hD⟩ := h
  refine ⟨C, c, hC, hc, D₀, fun D hD₀ f hsupp hsum hl1 i hi => ?_⟩
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (hD D hD₀ f hsupp hsum hl1 i hi)
  filter_upwards [hU] with ω hω hmem
  obtain ⟨hV, hnc, Φ, hΦ, hβ⟩ := hmem
  have hT : ∀ x, x ∉ siteCubeAt 0 (D / 4) → f x = 0 :=
    fun x hx => hsupp x fun h => hx (mem_siteCubeAt_iff_mem_latticeCube.2 h)
  have hpole : IsNeutralPoleOn ω f := by
    refine ⟨(siteCubeAt 0 (D / 4)).filter fun x => f x ≠ 0, fun x hx => hV ?_,
      fun x hx => ?_, by rw [Finset.sum_filter_ne_zero, hsum]⟩
    · exact (Finset.mem_filter.1 hx).2
    · by_contra hfx
      by_cases hxQ : x ∈ siteCubeAt 0 (D / 4)
      · exact hx (Finset.mem_filter.2 ⟨hxQ, hfx⟩)
      · exact hfx (hT x hxQ)
  refine ⟨hV, hnc, ⟨Φ, hΦ⟩, ?_⟩
  rwa [liftMoment_eq hω hΦ hpole hT i]

end SandpileBall
