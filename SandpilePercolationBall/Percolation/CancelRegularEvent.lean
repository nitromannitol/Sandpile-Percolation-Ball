import SandpilePercolationBall.Percolation.CancelBridge

/-!
# The regularity events of Sections 5 and 7

Section 5 of the proof, "A supply of bonds": "Include in regularity that every cube of side
`D^{.16}` in `Q_{2D²}(o')` contains open horizontal edges on the indicated mesh, in `V` with such
bypasses, in each neighborhood before restriction to `A'`."

Fix the data of the band regularity `IsBandRegular` (the conductivity `a`, the constant `C_g` of
`(dg)`, random Green scales `M(y)` and an exponent `K`), supply data `sd`, an orientation `i` and a
bypass bound `B`. A configuration is *cancel-regular* at scale `D` about `o'`
(`IsCancelRegular`) when

* it is band-regular about each of the `3^d` centres `o' + D² (ε - 1)`, `ε ∈ {0, 1, 2}^d`
  (`bandCentre`), whose boxes `Q_{D² + 3D}` cover `Q_{2D² + 3D}(o')`;
* every normalized Green function is symmetric on the infinite cluster;
* the supply condition holds for every neighbourhood `U_b = B(ζ_b, r_b)` (`SupplyHolds`): near
  every point `q` of `Q_{2D²}(o')`, within sup-distance `D^{0.16}`, some mesh site
  `x ∈ ⌈D^{0.04}⌉ ℤ^d` has the bond `(x, i)` open, `x ∈ V`, a bypass of length at most `B` and the
  drop of the coordinate lift across `(x, i)` in `U_b`.

The regularity event `cancelReg` is the band regularity event `regBand` about `o'` intersected
with the complement of a measurable hull of the configurations which are not cancel-regular.
On it, every reveal of scale `D` about `o'` with orientation `i` and bypass bound `B` is regular
(`RevealData.Regular`) for every normalized Green function, with the constants of
`RevealData.regular_of_isBandRegular`.

## Main definitions

* `SupplyHolds U i B D o' ω`: the supply condition for the set `U`.
* `bandCentre D o' ε`: the centres of the covering boxes.
* `IsCancelRegular`, `cancelReg`: the cancel-regular configurations and the regularity events.

## Main statements

* `measurableSet_cancelReg`, `isCancelRegular_of_mem_cancelReg`, `cancelReg_subset_regBand`,
  `measureReal_compl_cancelReg_le_add`.
* `regular_of_mem_cancelReg`, `cancelReg_subset_regularEvents`: the regularity of the reveal.
-/

open MeasureTheory Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### The supply condition and the covering boxes -/

/-- **The supply condition** for the set `U` at scale `D` about `o'`, orientation `i` and bypass
bound `B`: near every point `q` of `Q_{2D²}(o')`, within sup-distance `D^{0.16}`, some mesh site
`x ∈ ⌈D^{0.04}⌉ ℤ^d` has the bond `(x, i)` open, `x` in the infinite cluster, a bypass of length
at most `B` and the drop of the coordinate lift across `(x, i)` in `U`. -/
def SupplyHolds (U : Set (Space d)) (i : Fin d) (B D : ℕ) (o' : Site d) (ω : Config d) : Prop :=
  ∀ q : Space d, (∀ k, |q k - o' k| ≤ 2 * (D : ℝ) ^ 2) →
    ∃ x : Site d, (∀ k, |(x k : ℝ) - q k| ≤ (D : ℝ) ^ (0.16 : ℝ)) ∧
      (∀ k, (meshSpacing D : ℤ) ∣ x k) ∧ ω (x, i) = true ∧
      x ∈ infiniteCluster ω ∧ HasBypass ω (x, i) B ∧ liftDrop ω (x, i) ∈ U

/-- The centres `o' + D² (ε - 1)`, `ε ∈ {0, 1, 2}^d`, of the boxes `Q_{D² + 3D}` covering
`Q_{2D² + 3D}(o')`. -/
def bandCentre (D : ℕ) (o' : Site d) (ε : Fin d → Fin 3) : Site d :=
  fun k => o' k + (D : ℤ) ^ 2 * (((ε k : ℕ) : ℤ) - 1)

/-- The centre of index `(1, …, 1)` is `o'`. -/
theorem bandCentre_one (D : ℕ) (o' : Site d) : bandCentre D o' (fun _ => 1) = o' := by
  funext k
  simp [bandCentre]

/-- The boxes `Q_{D² + 3D}` about the centres `bandCentre D o' ε` cover `Q_{2D² + 3D}(o')`. -/
theorem exists_mem_latticeCube_bandCentre {D : ℕ} {o' x : Site d}
    (hx : x ∈ latticeCube o' (2 * D ^ 2 + 3 * D)) :
    ∃ ε : Fin d → Fin 3, x ∈ latticeCube (bandCentre D o' ε) (D ^ 2 + 3 * D) := by
  classical
  refine ⟨fun k => if (D : ℤ) ^ 2 < x k - o' k then 2 else
    if x k - o' k < -(D : ℤ) ^ 2 then 0 else 1, fun k => ?_⟩
  have h := hx k
  have hD : (0 : ℤ) ≤ D := by positivity
  push_cast at h ⊢
  rw [abs_le] at h ⊢
  simp only [bandCentre]
  split_ifs with h₁ h₂
  · simp only [Fin.isValue, Fin.val_two]
    push_cast
    constructor <;> linarith
  · simp only [Fin.isValue, Fin.val_zero]
    push_cast
    constructor <;> linarith
  · simp only [Fin.isValue, Fin.val_one]
    push_cast
    constructor <;> linarith

/-! ### The regularity events -/

/-- **Cancel-regular configurations** at scale `D` about `o'`: band-regular (exponent `K`) about
the `3^d` centres `bandCentre D o' ε`, with symmetric normalized Green functions on the infinite
cluster, and with the supply condition for every neighbourhood `U_b` of the supply data, the
orientation `i` and the bypass bound `B`. -/
structure IsCancelRegular (p : unitInterval) (a Cg : ℝ) (M : Site d → Config d → ℝ) (K : ℕ)
    (sd : SupplyData d) (i : Fin d) (B D : ℕ) (o' : Site d) (ω : Config d) : Prop where
  band : ∀ ε : Fin d → Fin 3, IsBandRegular p a Cg M K D (bandCentre D o' ε) ω
  symm : ∀ g, IsNormalizedGreenFunction d a ω g →
    ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x
  supply : ∀ b : Fin sd.N, SupplyHolds (ball (sd.ζ b) (sd.r b)) i B D o' ω

/-- **The regularity event** at scale `D` about `o'`: the band regularity event about `o'`,
intersected with the complement of a measurable hull of the configurations which are not
cancel-regular. -/
noncomputable def cancelReg (p : unitInterval) (a Cg : ℝ) (M : Site d → Config d → ℝ) (K : ℕ)
    (sd : SupplyData d) (i : Fin d) (B D : ℕ) (o' : Site d) : Set (Config d) :=
  regBand p a Cg M K D o' ∩
    (toMeasurable (percolation d p) {ω | ¬ IsCancelRegular p a Cg M K sd i B D o' ω})ᶜ

variable {p : unitInterval} {a Cg : ℝ} {M : Site d → Config d → ℝ} {K : ℕ} {sd : SupplyData d}
  {i : Fin d} {B D : ℕ} {o' : Site d}

/-- The regularity events are measurable. -/
theorem measurableSet_cancelReg : MeasurableSet (cancelReg p a Cg M K sd i B D o') :=
  measurableSet_regBand.inter (measurableSet_toMeasurable _ _).compl

/-- The regularity events consist of cancel-regular configurations. -/
theorem isCancelRegular_of_mem_cancelReg {ω : Config d}
    (h : ω ∈ cancelReg p a Cg M K sd i B D o') : IsCancelRegular p a Cg M K sd i B D o' ω := by
  by_contra hω
  exact h.2 (subset_toMeasurable _ _ hω)

/-- The regularity events lie in the band regularity events. -/
theorem cancelReg_subset_regBand : cancelReg p a Cg M K sd i B D o' ⊆ regBand p a Cg M K D o' :=
  Set.inter_subset_left

/-- The regularity events fail with at most the outer probability that the configuration is not
band-regular about `o'` plus the outer probability that it is not cancel-regular. -/
theorem measureReal_compl_cancelReg_le_add :
    (percolation d p).real (cancelReg p a Cg M K sd i B D o')ᶜ ≤
      (percolation d p).real {ω | ¬ IsBandRegular p a Cg M K D o' ω} +
        (percolation d p).real {ω | ¬ IsCancelRegular p a Cg M K sd i B D o' ω} := by
  rw [cancelReg, Set.compl_inter, compl_compl]
  refine (measureReal_union_le _ _).trans (le_of_eq ?_)
  rw [measureReal_def, measureReal_def, measure_compl_regBand, measureReal_def,
    measureReal_def, measure_toMeasurable]

/-! ### The regularity of the reveal -/

/-- **Regularity of the reveal.** Let `ω` lie in the regularity event at scale `D` about `o'`
for the orientation `i` and the bypass bound `B`, and let the reveal `rd` have scale `D`, centre
`o'`, direction `i`, bypass length `B` and reference `ω`. Then for every normalized Green
function `g` of `ω` the reveal is regular, with `θ = θ(p)`, the density constant at radius `10`,
the constant `C_g` and `P_D = (log D)^K`. -/
theorem regular_of_mem_cancelReg {ω : Config d} (h : ω ∈ cancelReg p a Cg M K sd i B D o')
    (rd : RevealData d) (hD : rd.D = D) (ho : rd.o' = o') (hω : rd.ω₀ = ω) (hi : rd.dir = i)
    (hB : rd.B = B) {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) :
    rd.Regular sd g a (percolationProbability d p) (densityConstant d 10) Cg K := by
  subst hD ho hω hi hB
  have hreg := isCancelRegular_of_mem_cancelReg h
  have hband := hreg.band fun _ => 1
  rw [bandCentre_one] at hband
  exact rd.regular_of_isBandRegular sd hband hg (hreg.symm g hg) fun b q hq => hreg.supply b q hq

/-- The regularity events for the first coordinate direction lie in the events `regularEvents`
of regularity of the reveal, with `θ = θ(p)`, the density constant at radius `10`, the constant
`C_g` and `P_D = (log D)^K`. -/
theorem cancelReg_subset_regularEvents (hd : 1 ≤ d) :
    cancelReg p a Cg M K sd ⟨0, hd⟩ B D o' ⊆
      regularEvents hd sd a (percolationProbability d p) (densityConstant d 10) Cg K B D o' := by
  intro ω hω
  obtain ⟨g, hg⟩ := ((isCancelRegular_of_mem_cancelReg hω).band fun _ => 1).green.1
  exact ⟨g, regular_of_mem_cancelReg hω _ rfl rfl rfl rfl rfl hg⟩

end SandpileBall
