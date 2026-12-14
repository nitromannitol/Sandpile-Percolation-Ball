import SandpilePercolationBall.Percolation.CancelBridge
import SandpilePercolationBall.Green.Representation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The hypotheses of (finiteF) and the reveal of Section 5

The hypotheses `FiniteFData` of (finiteF) concern the poles `f_z`, `z ∈ Z`, on the cube
`Q_{D²}(o')`, the tangent solution `H` and the coordinate lifts `Φ` of the completions; the
estimate `(cancel)` in its linear form concerns one neutral pole carried by a finite subset of the
infinite cluster `V`, with the reveal `RevealData`. This file translates the former into the
latter, for the reveal `RevealData.ofFirst` with candidates in the first coordinate direction.

* The poles are carried by the sites `clusterCube` of `Q_{D²}(o')` in `V`, and each of them is
  neutral there; so is the total pole `totalPole = ∑_z f_z`, which vanishes off `clusterCube`.
* The phase `F` of (finiteF) is the pairing of the total pole with `H` plus the linear phases
  `⟨f_z, b_z · Φ⟩` (`finiteFPhase_eq_add`).
* The display (signal) of (finiteF) is the display `RevealData.SignalWitness` for the total pole,
  with the Green function `1_V g`, which is normalized whenever `g` is.
* The coordinate lifts of `FiniteFData` are coordinate lifts of the completions of the reveal.
* `RevealData.Regular` and `RevealData.SignalWitness` are monotone in the exponent `C_P` of the
  threshold `P_D = (log D)^{C_P}` for `D ≥ 3`, since then `log D ≥ 1`.

## Main statements

* `FiniteFSetup.totalPole`, `FiniteFSetup.clusterCube`: the total pole and its carrier.
* `IsNormalizedGreenFunction.indicator_infiniteCluster`: `1_V g` is normalized.
* `RevealData.Regular.mono`, `RevealData.SignalWitness.mono`: monotonicity in `C_P`.
* `FiniteFData.exists_signalWitness`, `FiniteFData.lift_completion`, `finiteFPhase_eq_add`.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### The total pole and its carrier -/

namespace FiniteFSetup

variable (S : FiniteFSetup d)

/-- The total pole `∑_{z ∈ Z} f_z`. -/
noncomputable def totalPole (x : Site d) : ℝ := ∑ z ∈ S.Z, (S.f z x : ℝ)

open Classical in
/-- The sites of the cube `Q_{D²}(o')` in the infinite cluster of `ω`. -/
noncomputable def clusterCube (ω : Config d) : Finset (Site d) :=
  S.cube.filter (· ∈ infiniteCluster ω)

variable {S}

theorem mem_clusterCube {ω : Config d} {x : Site d} :
    x ∈ S.clusterCube ω ↔ x ∈ S.cube ∧ x ∈ infiniteCluster ω := by
  classical
  exact Finset.mem_filter

theorem clusterCube_subset (ω : Config d) : S.clusterCube ω ⊆ S.cube :=
  fun _ hx => (mem_clusterCube.1 hx).1

theorem coe_clusterCube_subset (ω : Config d) :
    (S.clusterCube ω : Set (Site d)) ⊆ infiniteCluster ω :=
  fun _ hx => (mem_clusterCube.1 (Finset.mem_coe.1 hx)).2

/-- A pole supported in `V` vanishes at the sites of the cube outside `V`. -/
theorem f_eq_zero_of_notMem_clusterCube {ω₀ : Config d}
    (hsupp : ∀ z ∈ S.Z, ∀ x, S.f z x ≠ 0 → x ∈ infiniteCluster ω₀) {z x : Site d}
    (hz : z ∈ S.Z) (hx : x ∈ S.cube) (hx' : x ∉ S.clusterCube ω₀) : S.f z x = 0 := by
  by_contra hne
  exact hx' (mem_clusterCube.2 ⟨hx, hsupp z hz x hne⟩)

/-- For poles supported in `V`, the potential `∑_y (1_V g)(·, y) f(y)` of the total pole `f`
carried by the cube sites in `V` is `1_V ∑_z ∑_{y ∈ Q_{D²}(o')} g(·, y) f_z(y)`. -/
theorem sum_clusterCube_indicator_mul_totalPole {ω₀ : Config d}
    (hsupp : ∀ z ∈ S.Z, ∀ x, S.f z x ≠ 0 → x ∈ infiniteCluster ω₀)
    (g : Site d → Site d → ℝ) (x : Site d) :
    ∑ y ∈ S.clusterCube ω₀, (infiniteCluster ω₀).indicator (fun x => g x y) x * S.totalPole y =
      (infiniteCluster ω₀).indicator (fun x => ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y) x := by
  by_cases hx : x ∈ infiniteCluster ω₀
  · simp only [Set.indicator_of_mem hx, totalPole, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun z hz =>
      Finset.sum_subset (clusterCube_subset ω₀) fun y hy hy' => ?_)
    rw [f_eq_zero_of_notMem_clusterCube hsupp hz hy hy', Int.cast_zero, mul_zero]
  · simp only [Set.indicator_of_notMem hx, zero_mul, Finset.sum_const_zero]

end FiniteFSetup

/-! ### Monotonicity in the exponent of the threshold -/

/-- `log D ≥ 1` for `D ≥ 3`, since `e < 3`. -/
theorem one_le_log_natCast_of_three_le {D : ℕ} (hD : 3 ≤ D) : 1 ≤ Real.log D := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact Real.exp_one_lt_three.le.trans h3

theorem polylogThreshold_pos (CP : ℝ) {D : ℕ} (hD : 3 ≤ D) : 0 < polylogThreshold CP D :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_log_natCast_of_three_le hD)) _

/-- For `D ≥ 3`, `P_D = (log D)^{C_P}` is monotone in `C_P`. -/
theorem polylogThreshold_le_polylogThreshold {CP CP' : ℝ} {D : ℕ} (hCP : CP ≤ CP')
    (hD : 3 ≤ D) : polylogThreshold CP D ≤ polylogThreshold CP' D :=
  Real.rpow_le_rpow_of_exponent_le (one_le_log_natCast_of_three_le hD) hCP

/-- The regularity of the reference persists when the exponent `C_P` increases, for `D ≥ 3`. -/
theorem RevealData.Regular.mono {rd : RevealData d} {sd : SupplyData d}
    {g : Site d → Site d → ℝ} {a θ C₀ Cg CP CP' : ℝ} (h : rd.Regular sd g a θ C₀ Cg CP)
    (hCP : CP ≤ CP') (hD : 3 ≤ rd.D) : rd.Regular sd g a θ C₀ Cg CP' := by
  have hP := polylogThreshold_le_polylogThreshold hCP hD
  obtain ⟨T, hT, hgood⟩ := h.green
  exact ⟨h.normalized, h.symm, ⟨T, hT, fun z hz hzV s hs => hgood z hz hzV s (hP.trans hs)⟩,
    h.preGood, fun z hz => (h.connThreshold_le z hz).trans hP, h.supply⟩

/-- The display `(signal)` persists when the exponent `C_P` increases, for `D ≥ 3`. -/
theorem RevealData.SignalWitness.mono {rd : RevealData d} {CP CP' : ℝ}
    {g : Site d → Site d → ℝ} {S : Finset (Site d)} {f : Site d → ℝ} {W : ℝ} {xs : Site d}
    (h : rd.SignalWitness CP g S f W xs) (hCP : CP ≤ CP') (hD : 3 ≤ rd.D) :
    rd.SignalWitness CP' g S f W xs := by
  have hP := polylogThreshold_le_polylogThreshold hCP hD
  have hPW := mul_le_mul_of_nonneg_right hP h.pos.le
  obtain ⟨i, hi, hiV, hlow⟩ := h.witness
  exact ⟨h.pos, h.subset, h.neutral, h.mem, h.cube_subset, h.harmonic,
    ⟨i, hi, hiV, (div_le_div_of_nonneg_left h.pos.le (polylogThreshold_pos CP hD) hP).trans hlow⟩,
    fun e he h₁ h₂ => (h.drop_le_open e he h₁ h₂).trans hPW,
    fun e he => (h.drop_le_unrevealed e he).trans hPW⟩

/-! ### Normalized Green functions restricted to the infinite cluster -/

/-- The restriction `1_V g` of a normalized Green function `g` to the infinite cluster `V` (in the
first variable) is a normalized Green function: at a site of `V` the Laplacian only sees open
neighbours, which lie in `V`. -/
theorem IsNormalizedGreenFunction.indicator_infiniteCluster {a : ℝ} {ω : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) :
    IsNormalizedGreenFunction d a ω
      (fun x y => (infiniteCluster ω).indicator (fun x => g x y) x) := by
  intro y hy
  refine ⟨fun x hx => ?_, (hg y hy).2.congr fun x => ?_⟩
  · rw [← (hg y hy).1 x hx]
    exact laplacian_congr (Set.indicator_of_mem hx _) fun z hz =>
      Set.indicator_of_mem (mem_infiniteCluster_of_openAdj hx hz) _
  · simp only [Set.indicator_of_mem x.2]

/-! ### The phase of (finiteF) -/

/-- For poles supported in the infinite cluster `V` of `ω₀`, the phase `F` of (finiteF) is the
pairing of the total pole with the tangent solution `H` plus the linear phases
`⟨f_z, b_z · Φ⟩`, `z ∈ Z`, of the poles carried by the cube sites in `V`. -/
theorem finiteFPhase_eq_add {S : FiniteFSetup d} {ω₀ ω : Config d}
    (hsupp : ∀ z ∈ S.Z, ∀ x, S.f z x ≠ 0 → x ∈ infiniteCluster ω₀)
    (Ψ : Config d → Site d → Space d) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t : ℝ) :
    finiteFPhase Ψ X₀ ρ P t S.R S.Z S.cube S.f S.b ω =
      ∑ x ∈ S.cube, S.totalPole x * tangentSolution ω X₀ ρ P t S.R x +
        ∑ z ∈ S.Z, linearPhase 1 (S.b z) (S.clusterCube ω₀) (fun y => (S.f z y : ℝ)) (Ψ ω) := by
  simp only [finiteFPhase, FiniteFSetup.totalPole, linearPhase, one_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun z hz =>
      (Finset.sum_subset (FiniteFSetup.clusterCube_subset ω₀) fun y hy hy' => ?_).symm
    rw [FiniteFSetup.f_eq_zero_of_notMem_clusterCube hsupp hz hy hy', Int.cast_zero, zero_mul]

/-! ### The hypotheses of (finiteF) -/

section FiniteFData

variable (hd : 1 ≤ d) {p : unitInterval} {a : ℝ} {Reg : ℕ → Site d → Set (Config d)} {B : ℕ}
  {Ψ : Config d → Site d → Space d} {X₀ : Space d} {ρ : ℝ} {P : Space d → ℝ}
  {t C c γ δ : ℝ} {S : FiniteFSetup d} {ω₀ : Config d}

/-- The total pole vanishes off the cube sites in `V`. -/
theorem FiniteFData.totalPole_eq_zero (h : FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀)
    {x : Site d} (hx : x ∉ S.clusterCube ω₀) : S.totalPole x = 0 := by
  refine Finset.sum_eq_zero fun z hz => ?_
  by_cases hne : S.f z x = 0
  · rw [hne, Int.cast_zero]
  · exact absurd (FiniteFSetup.mem_clusterCube.2 ⟨mem_siteCubeAt.2 (h.support z hz x hne),
      h.support_cluster z hz x hne⟩) hx

/-- Each pole is neutral on the cube sites in `V`. -/
theorem FiniteFData.sum_clusterCube_f (h : FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀)
    {z : Site d} (hz : z ∈ S.Z) : ∑ y ∈ S.clusterCube ω₀, (S.f z y : ℝ) = 0 := by
  rw [Finset.sum_subset (FiniteFSetup.clusterCube_subset ω₀) fun y hy hy' => by
      rw [FiniteFSetup.f_eq_zero_of_notMem_clusterCube h.support_cluster hz hy hy',
        Int.cast_zero],
    ← Int.cast_sum, h.neutral z hz, Int.cast_zero]

/-- The total pole is neutral on the cube sites in `V`. -/
theorem FiniteFData.sum_clusterCube_totalPole
    (h : FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀) :
    ∑ y ∈ S.clusterCube ω₀, S.totalPole y = 0 := by
  unfold FiniteFSetup.totalPole
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun z hz => h.sum_clusterCube_f hz

/-- **The display (signal) of (finiteF) for the reveal.** The total pole, carried by the cube
sites in `V`, satisfies the display `RevealData.SignalWitness` of the reveal in the first
coordinate direction, with the normalized Green function `1_V g` and the witness `x_*` of the
display (signal) of (finiteF). -/
theorem FiniteFData.exists_signalWitness (h : FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀) :
    ∃ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d a ω₀ g ∧ ∃ xs : Site d,
      (RevealData.ofFirst hd S.D S.o' S.A' h.subset_cube B ω₀).SignalWitness C g
        (S.clusterCube ω₀) S.totalPole S.W xs := by
  obtain ⟨g, hg, e₀, hopen, hmem, hcube, hnopole, hW, hlow, hup, hbits⟩ := h.signal
  obtain ⟨g', hg'⟩ : ∃ g' : Site d → Site d → ℝ,
      g' = fun x y => (infiniteCluster ω₀).indicator (fun x => g x y) x := ⟨_, rfl⟩
  have hu : (fun x => ∑ y ∈ S.clusterCube ω₀, g' x y * S.totalPole y) =
      (infiniteCluster ω₀).indicator fun x => ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y := by
    subst hg'
    exact funext (FiniteFSetup.sum_clusterCube_indicator_mul_totalPole h.support_cluster g)
  have hdiff : ∀ e : Bond d,
      bondDiff (fun x => ∑ y ∈ S.clusterCube ω₀, g' x y * S.totalPole y) e =
        bondDiff ((infiniteCluster ω₀).indicator fun x =>
          ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y) e := fun e => congrArg (bondDiff · e) hu
  have hgn : IsNormalizedGreenFunction d a ω₀ g' := by
    rw [hg']
    exact hg.indicator_infiniteCluster
  have hpole : ∀ x ∈ S.signalCube e₀.1, S.totalPole x = 0 := fun x hx =>
    Finset.sum_eq_zero fun z hz => by rw [hnopole x hx z hz, Int.cast_zero]
  refine ⟨g', hgn, e₀.1, hW, fun y hy => (FiniteFSetup.mem_clusterCube.1 hy).2,
    h.sum_clusterCube_totalPole, hmem, fun z hz => hcube hz, fun z hz hzV => ?_,
    ⟨e₀.2, hopen, mem_infiniteCluster_of_openAdj hmem (openAdj_add_unitVec hopen), ?_⟩,
    fun e he he₁ _ => ?_, fun e he => ?_⟩
  · refine (hgn.laplacian_sum_mul (FiniteFSetup.coe_clusterCube_subset ω₀) S.totalPole
      hzV).trans ?_
    rw [hpole z hz, ite_self]
  · rw [hdiff]
    exact hlow
  · rw [hdiff]
    exact hup e he (Or.inl he₁)
  · rw [RevealData.unrevealed_ofFirst] at he
    rw [hdiff]
    exact hbits e he

/-- **The coordinate lifts of (finiteF) on the completions of the reveal.** The selection `Ψ`
gives a coordinate lift on every completion of the reveal in the first coordinate direction: its
unrevealed bits are those of (finiteF). -/
theorem FiniteFData.lift_completion (h : FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀)
    (x : (RevealData.ofFirst hd S.D S.o' S.A' h.subset_cube B ω₀).unrevealed → Bool) :
    IsCoordinateLift ((RevealData.ofFirst hd S.D S.o' S.A' h.subset_cube B ω₀).completion x) 0
      (Ψ ((RevealData.ofFirst hd S.D S.o' S.A' h.subset_cube B ω₀).completion x)) := by
  have key : ∀ T : Finset (Bond d), T = S.bits B ω₀ → ∀ x : T → Bool,
      IsCoordinateLift (overwrite ω₀ T x) 0 (Ψ (overwrite ω₀ T x)) := by
    rintro T rfl x
    exact h.lift x
  exact key _ (RevealData.unrevealed_ofFirst hd S.D S.o' S.A' h.subset_cube B ω₀) x

end FiniteFData

end SandpileBall
