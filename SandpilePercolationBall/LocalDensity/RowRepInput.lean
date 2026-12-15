import SandpilePercolationBall.LocalDensity.DetLower
import SandpilePercolationBall.LocalDensity.ProtectMoment

/-!
# Integer charges with a compact potential

Let `V = infiniteCluster ω`. An integer charge `f : ℤ^d → ℤ` has a compact potential
(`IsCompactCharge ω f`) if `-Δ w = f` at every site for a finitely supported real `w` vanishing
off `V`. For a charge vanishing off a finite set `S` this is membership of its restriction in
`compactLattice ω S`. For a neutral charge carried by a finite set `S ⊆ V`, it holds if and only
if the potential `G f = ∑_{y ∈ S} g(·, y) f(y)` has finite support on `V`, where `g` is the Green
function of `V` normalized at infinity. A decaying solution of `-Δ u = f` on `V` is unique.

`MassMomentInput` is a quantitative form of Proposition 3.4. There are `C, c > 0` and `D₀` such
that, for `D ≥ D₀` and every neutral integer charge `f` vanishing off `Q_{D/4}(0)` with
`‖f‖₁ ≤ D^{2d}`,
`ℙ{f is carried by V, has no compact potential, |⟨f, Φ_2⟩| ≤ exp(-C D^d)} ≤ exp(-c (log D)^{1.8})`.
Here `Φ` is a harmonic coordinate at the origin. Since harmonic coordinates are almost surely
unique up to constants, for a neutral charge carried by `V` the pairing does not depend on the
choice, and `massMomentInput_of_liftMoment` deduces `MassMomentInput` from the bound for the
chosen `Φ`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Compact potentials -/

/-- The integer charge `f` has a compact potential: `-Δ w = f` at every site for a finitely
supported real function `w` vanishing off `V`. -/
def IsCompactCharge (ω : Config d) (f : Site d → ℤ) : Prop :=
  ∃ w : Site d → ℝ, (Function.support w).Finite ∧ (∀ x, x ∉ infiniteCluster ω → w x = 0) ∧
    ∀ x, laplacian ω w x = f x

/-- A charge on a finite set `S` lies in `compactLattice ω S` if and only if its extension by zero
has a compact potential. -/
theorem isCompactCharge_extendByZero_iff {S : Finset (Site d)} {f : S → ℤ} :
    IsCompactCharge ω (extendByZero S f) ↔ f ∈ compactLattice ω S :=
  mem_compactLattice.symm

/-- A charge `F` vanishing off a finite set `S` has a compact potential if and only if its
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

/-- **Compact potentials through the Green function.** Let `g` be the Green function of `V`
normalized at infinity, and `f` a neutral integer charge carried by a finite set `S ⊆ V`. Then `f`
has a compact potential if and only if `G f = ∑_{y ∈ S} g(·, y) f(y)` vanishes at all but finitely
many sites of `V`.

If `G f` is finitely supported on `V`, then `G f` on `V`, extended by zero, is a compact
potential. Conversely `G f` solves `-Δ u = f` on `V` and tends to zero at infinity, and a
decaying solution with infinite support is not a compact potential. -/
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

/-! ### The pairing bound -/

/-- **Lower bound for the pairing.** There are constants `C, c > 0` and `D₀` with the following
property. Let `D ≥ D₀` and let `f` be an integer charge vanishing off `Q_{D/4}(0)`, with
`∑_x f(x) = 0` and `∑_x |f(x)| ≤ D^{2d}`. The probability that `f` vanishes off `V`, has no
compact potential, and has pairing `|⟨f, Φ_i⟩| ≤ exp(-C D^d)` against some harmonic coordinate `Φ`
at the origin, for the second coordinate `i`, is at most `exp(-c (log D)^{1.8})`. -/
def MassMomentInput (d : ℕ) (p : unitInterval) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ f : Site d → ℤ,
    (∀ x, x ∉ latticeCube 0 (D / 4) → f x = 0) → ∑ x ∈ siteCubeAt 0 (D / 4), f x = 0 →
    ∑ x ∈ siteCubeAt 0 (D / 4), |f x| ≤ (D : ℤ) ^ (2 * d) → ∀ i : Fin d, (i : ℕ) = 1 →
    (percolation d p).real {ω | Function.support f ⊆ infiniteCluster ω ∧
      ¬ IsCompactCharge ω f ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ ∧
        |∑ x ∈ siteCubeAt 0 (D / 4), (f x : ℝ) * Φ x i| ≤ Real.exp (-(C * (D : ℝ) ^ d))} ≤
      Real.exp (-(c * Real.log D ^ (1.8 : ℝ)))

/-- **The pairing bound through the chosen harmonic coordinates.** Suppose harmonic coordinates
are almost surely unique up to constants. If the bound of `MassMomentInput` holds with the pairing
taken against the chosen harmonic coordinate at the origin, on the event that one exists, then
`MassMomentInput` holds. -/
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
