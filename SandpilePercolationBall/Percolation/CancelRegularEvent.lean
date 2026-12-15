import SandpilePercolationBall.Percolation.CancelBridge

/-!
# The regularity events of the cancellation step

A configuration is *regular* at scale `D` about `o'` (`IsCancelRegular`) when

* it satisfies `IsBandRegular` about each of the `3^d` centers `o' + D² (ε - 1)`,
  `ε ∈ {0, 1, 2}^d` (`bandCentre`), whose boxes `Q_{D² + 3D}` cover `Q_{2D² + 3D}(o')`;
* every Green function normalized at infinity is symmetric on `V`;
* the supply condition `SupplyHolds` holds for every neighborhood `U_b = B(ζ_b, r_b)` of the
  supply data: near every point `q` of `Q_{2D²}(o')`, within sup-distance `D^{0.16}`, some vertex
  `x` of the mesh `⌈D^{0.04}⌉ ℤ^d` has the bond `(x, i)` open, `x ∈ V`, a bypass of length at
  most `B`, and the drop of the harmonic coordinates across `(x, i)` in `U_b`. This is a form of
  the event `S_R(z_0)` of Section 8.6.

The regularity event `cancelReg` is `regBand` about `o'` minus a measurable hull of the
configurations that are not regular. On it every reveal of scale `D` about `o'` is regular
(`RevealData.Regular`) for every Green function.
-/

open MeasureTheory Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### The supply condition and the covering boxes -/

/-- **The supply condition** for the set `U`: near every point `q` of `Q_{2D²}(o')`, within
sup-distance `D^{0.16}`, some vertex `x` of the mesh `⌈D^{0.04}⌉ ℤ^d` has the bond `(x, i)` open,
`x ∈ V`, a bypass of length at most `B`, and the drop of the harmonic coordinates across
`(x, i)` in `U`. -/
def SupplyHolds (U : Set (Space d)) (i : Fin d) (B D : ℕ) (o' : Site d) (ω : Config d) : Prop :=
  ∀ q : Space d, (∀ k, |q k - o' k| ≤ 2 * (D : ℝ) ^ 2) →
    ∃ x : Site d, (∀ k, |(x k : ℝ) - q k| ≤ (D : ℝ) ^ (0.16 : ℝ)) ∧
      (∀ k, (meshSpacing D : ℤ) ∣ x k) ∧ ω (x, i) = true ∧
      x ∈ infiniteCluster ω ∧ HasBypass ω (x, i) B ∧ liftDrop ω (x, i) ∈ U

/-- The centers `o' + D² (ε - 1)`, `ε ∈ {0, 1, 2}^d`, of the boxes `Q_{D² + 3D}` that cover
`Q_{2D² + 3D}(o')`. -/
def bandCentre (D : ℕ) (o' : Site d) (ε : Fin d → Fin 3) : Site d :=
  fun k => o' k + (D : ℤ) ^ 2 * (((ε k : ℕ) : ℤ) - 1)

/-- The center of index `(1, …, 1)` is `o'`. -/
theorem bandCentre_one (D : ℕ) (o' : Site d) : bandCentre D o' (fun _ => 1) = o' := by
  funext k
  simp [bandCentre]

/-- The boxes `Q_{D² + 3D}` about the centers `bandCentre D o' ε` cover `Q_{2D² + 3D}(o')`. -/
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

/-- **Regular configurations** at scale `D` about `o'`: `IsBandRegular` about the `3^d` centers
`bandCentre D o' ε`, with symmetric Green functions on `V`, and with the supply condition for
every neighborhood `U_b` of the supply data. -/
structure IsCancelRegular (p : unitInterval) (a Cg : ℝ) (M : Site d → Config d → ℝ) (K : ℕ)
    (sd : SupplyData d) (i : Fin d) (B D : ℕ) (o' : Site d) (ω : Config d) : Prop where
  band : ∀ ε : Fin d → Fin 3, IsBandRegular p a Cg M K D (bandCentre D o' ε) ω
  symm : ∀ g, IsNormalizedGreenFunction d a ω g →
    ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x
  supply : ∀ b : Fin sd.N, SupplyHolds (ball (sd.ζ b) (sd.r b)) i B D o' ω

/-- **The regularity event** at scale `D` about `o'`: `regBand` about `o'` minus a measurable hull
of the configurations that are not regular. -/
noncomputable def cancelReg (p : unitInterval) (a Cg : ℝ) (M : Site d → Config d → ℝ) (K : ℕ)
    (sd : SupplyData d) (i : Fin d) (B D : ℕ) (o' : Site d) : Set (Config d) :=
  regBand p a Cg M K D o' ∩
    (toMeasurable (percolation d p) {ω | ¬ IsCancelRegular p a Cg M K sd i B D o' ω})ᶜ

variable {p : unitInterval} {a Cg : ℝ} {M : Site d → Config d → ℝ} {K : ℕ} {sd : SupplyData d}
  {i : Fin d} {B D : ℕ} {o' : Site d}

/-- The regularity events are measurable. -/
theorem measurableSet_cancelReg : MeasurableSet (cancelReg p a Cg M K sd i B D o') :=
  measurableSet_regBand.inter (measurableSet_toMeasurable _ _).compl

/-- The regularity events consist of regular configurations. -/
theorem isCancelRegular_of_mem_cancelReg {ω : Config d}
    (h : ω ∈ cancelReg p a Cg M K sd i B D o') : IsCancelRegular p a Cg M K sd i B D o' ω := by
  by_contra hω
  exact h.2 (subset_toMeasurable _ _ hω)

/-- The regularity events lie in `regBand`. -/
theorem cancelReg_subset_regBand : cancelReg p a Cg M K sd i B D o' ⊆ regBand p a Cg M K D o' :=
  Set.inter_subset_left

/-- The regularity events fail with probability at most that of `IsBandRegular` failing about
`o'` plus the outer probability that the configuration is not regular. -/
theorem measureReal_compl_cancelReg_le_add :
    (percolation d p).real (cancelReg p a Cg M K sd i B D o')ᶜ ≤
      (percolation d p).real {ω | ¬ IsBandRegular p a Cg M K D o' ω} +
        (percolation d p).real {ω | ¬ IsCancelRegular p a Cg M K sd i B D o' ω} := by
  rw [cancelReg, Set.compl_inter, compl_compl]
  refine (measureReal_union_le _ _).trans (le_of_eq ?_)
  rw [measureReal_def, measureReal_def, measure_compl_regBand, measureReal_def,
    measureReal_def, measure_toMeasurable]

/-! ### The regularity of the reveal -/

/-- **Regularity of the reveal.** If `ω` lies in `cancelReg` and the reveal `rd` has scale `D`,
center `o'`, direction `i`, bypass length `B` and reference `ω`, then `rd` is regular for every
Green function `g` of `ω`. -/
theorem regular_of_mem_cancelReg {ω : Config d} (h : ω ∈ cancelReg p a Cg M K sd i B D o')
    (rd : RevealData d) (hD : rd.D = D) (ho : rd.o' = o') (hω : rd.ω₀ = ω) (hi : rd.dir = i)
    (hB : rd.B = B) {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) :
    rd.Regular sd g a (percolationProbability d p) (densityConstant d 10) Cg K := by
  subst hD ho hω hi hB
  have hreg := isCancelRegular_of_mem_cancelReg h
  have hband := hreg.band fun _ => 1
  rw [bandCentre_one] at hband
  exact rd.regular_of_isBandRegular sd hband hg (hreg.symm g hg) fun b q hq => hreg.supply b q hq

/-- The regularity events for the first coordinate direction lie in the events `regularEvents`. -/
theorem cancelReg_subset_regularEvents (hd : 1 ≤ d) :
    cancelReg p a Cg M K sd ⟨0, hd⟩ B D o' ⊆
      regularEvents hd sd a (percolationProbability d p) (densityConstant d 10) Cg K B D o' := by
  intro ω hω
  obtain ⟨g, hg⟩ := ((isCancelRegular_of_mem_cancelReg hω).band fun _ => 1).green.1
  exact ⟨g, regular_of_mem_cancelReg hω _ rfl rfl rfl rfl rfl hg⟩

end SandpileBall
