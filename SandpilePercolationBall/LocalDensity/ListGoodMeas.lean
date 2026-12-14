import SandpilePercolationBall.LocalDensity.ListCatch
import SandpilePercolationBall.LocalDensity.ListGoodMeasGreen
import SandpilePercolationBall.LocalDensity.ListGoodMeasPhase
import SandpilePercolationBall.LocalDensity.ListGoodMeasSimul
import SandpilePercolationBall.LocalDensity.MedianClaimLiftMeas
import SandpilePercolationBall.Percolation.CancelRegularEvent
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Null measurability of the list events

Section 7 of the source (S4(b)). The list event of a label (`ListGood`) is the intersection of
five events, each of which is null measurable under the published estimates.

* **Regularity**: the regularity events are measurable.
* **Lifts on the completions**: almost surely, coordinate lifts exist and are unique up to
  constants on every finite modification of the configuration, so this event has full measure.
* **The centres**: for each centre `z`, membership in the infinite cluster, the event `E_m` and the
  local Haar probability of `B_z(η / 2)` are measurable, and the marking is null measurable. The
  phase `r_z` reads the coordinate lift `Φ` on `S_z ⊆ V` only up to the constant `⟨b_z, Φ(z)⟩`,
  which is absorbed by the shift `c`; the differences `Φ(x) - Φ(z)` are almost surely equal to a
  random variable (`exists_measurable_ae_chosenLift_sub`). The shift may be taken rational
  (`exists_rat_phaseShiftTest_iff`), and for a fixed shift the test condition is jointly
  measurable in the configuration and the phase (`measurableSet_phaseShiftTest`).
* **The comparison `(simul)`**: the norms only read the normalized Green function on pairs of
  sites of `V`, where it is unique and almost surely equal to a random variable
  (`exists_measurable_ae_eq_isNormalizedGreenFunction`); the comparison is jointly measurable in
  the configuration and the Green function (`measurableSet_simulComparison`).
* **The tangent estimate**: both endpoints of an unrevealed bit lie in `V`, so the drop of the
  chosen lift across it is the drop `ξ_e`, almost surely equal to a random variable
  (`aemeasurable_liftDrop`).

## Main statements

* `listGoodNullMeasurable_of`: null measurability of the list events from measurability of the
  regularity events and of the events `E_m`, uniqueness of lifts on finite modifications and
  existence of the normalized Green function.
* `listGoodNullMeasurable`: the list events of the regularity events `cancelReg` are null
  measurable, under the published estimates.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace NNReal

namespace SandpileBall

variable {d : ℕ} {p : unitInterval}

/-- An event containing almost every configuration is null measurable. -/
theorem nullMeasurableSet_of_ae_mem {s : Set (Config d)} (h : ∀ᵐ ω ∂percolation d p, ω ∈ s) :
    NullMeasurableSet s (percolation d p) :=
  MeasurableSet.univ.nullMeasurableSet.congr (ae_eq_univ.2 (ae_iff.1 h)).symm

/-- **The tangent clause.** If almost surely coordinate lifts exist and are unique up to
constants, the event that `|D_e H - ⟨v_e, Φ(e) - Φ(e + e_i)⟩| ≤ C` across every retained
candidate `e` with an endpoint in the infinite cluster is null measurable, where `H` is the
tangent solution and `Φ` the chosen coordinate lift. -/
theorem nullMeasurableSet_tangentClause
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (Cand : Finset (Bond d)) (B : ℕ) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t R : ℝ)
    (v : Bond d → Space d) (C : ℝ) :
    NullMeasurableSet {ω | ∀ e ∈ retainedBondsInCluster Cand B ω,
      |bondDiff (tangentSolution ω X₀ ρ P t R) e -
        ⟪v e, chosenLift ω e.1 - chosenLift ω (e.1 + unitVec e.2)⟫| ≤ C}
      (percolation d p) := by
  set μ := percolation d p
  have hL := fun e : Bond d => aemeasurable_liftDrop p hae e
  have hLae : ∀ᵐ ω ∂μ, ∀ e : Bond d, liftDrop ω e = (hL e).mk _ ω :=
    ae_all_iff.2 fun e => (hL e).ae_eq_mk
  have hT : MeasurableSet {ω | ∀ e ∈ retainedBondsInCluster Cand B ω,
      |bondDiff (tangentSolution ω X₀ ρ P t R) e - ⟪v e, (hL e).mk _ ω⟫| ≤ C} := by
    refine measurableSet_setOfPred.2 (Measurable.forall fun e => ?_)
    refine (measurableSet_setOfPred.1 (measurableSet_mem_retainedBondsInCluster e)).imp
      (measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const))
    unfold bondDiff
    exact continuous_abs.measurable.comp (((measurable_tangentSolution X₀ ρ P t R _).sub
      (measurable_tangentSolution X₀ ρ P t R _)).sub
        (hL e).measurable_mk.const_inner)
  refine hT.nullMeasurableSet.congr ?_
  filter_upwards [hae, hLae] with ω hω hωL
  refine propext (forall₂_congr fun e he => ?_)
  obtain ⟨h₁, h₂⟩ := mem_infiniteCluster_of_mem_retainedBondsInCluster he
  rw [← hωL e, liftDrop_eq hω.1 (isCoordinateLift_chosenLift hω.2) h₁ h₂]

/-- **The phase clause.** If almost surely coordinate lifts exist and are unique up to
constants, the event that `z` lies in the infinite cluster and that the phase `r_z`, computed with
the tangent solution `H` and the chosen coordinate lift, lies in the test event `B_z(η)` up to a
constant is null measurable. -/
theorem nullMeasurableSet_phaseClause
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t' R t : ℝ) (A m : ℕ) (z : Site d) (b : Space d)
    (lam η : ℝ) :
    NullMeasurableSet {ω | z ∈ infiniteCluster ω ∧ ∃ c : ℝ,
      (fun x => testPhase ω (tangentSolution ω X₀ ρ P t' R) (chosenLift ω) t A m z b x +
        (c : UnitAddCircle)) ∈ testEvent ω z m lam η} (percolation d p) := by
  obtain ⟨F, hF, hFae⟩ := exists_measurable_ae_chosenLift_sub hae z
  set φ : Config d → Site d → ℝ := fun ω y =>
    -tangentSolution ω X₀ ρ P t' R y - ⟪b, F ω y⟫ + t * localTorsion ω A m z y with hφ
  have hφm : Measurable φ := by
    refine Measurable.of_eval fun y => ?_
    exact ((measurable_tangentSolution X₀ ρ P t' R y).neg.sub
      ((measurable_pi_apply y).comp hF).const_inner).add
        ((measurable_torsion_clusterBall z _ y).const_mul t)
  have hT : MeasurableSet
      {ω | z ∈ infiniteCluster ω ∧ ∃ c : ℚ, PhaseShiftTest ω (φ ω) z m lam η c} := by
    rw [Set.ofPred_and, Set.ofPred_exists]
    exact (measurableSet_mem_infiniteCluster z).inter (MeasurableSet.iUnion fun c : ℚ =>
      (measurable_id.prodMk hφm) (measurableSet_phaseShiftTest z m lam η c))
  refine hT.nullMeasurableSet.congr ?_
  filter_upwards [hFae] with ω hω
  refine propext (and_congr_right fun hz => ?_)
  simp only [testPhase_add_mem_testEvent_iff]
  rw [← exists_rat_phaseShiftTest_iff]
  have key : ∀ y ∈ cubeSites ω z (m + 1),
      -tangentSolution ω X₀ ρ P t' R y - ⟪b, chosenLift ω y⟫ + t * localTorsion ω A m z y =
        φ ω y + -⟪b, chosenLift ω z⟫ := by
    intro y hy
    simp only [hφ, hω hz y (mem_cubeSites.1 hy).2, inner_sub_right]
    ring
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c + ⟪b, chosenLift ω z⟫, (phaseShiftTest_iff_of_eq_add key lam η _).2 ?_⟩
    rwa [neg_add_cancel_comm_assoc]
  · rintro ⟨c, hc⟩
    exact ⟨_, (phaseShiftTest_iff_of_eq_add key lam η c).1 hc⟩

/-- **The comparison clause `(simul)`.** If almost surely a normalized Green function exists, the
event that some normalized Green function satisfies the comparison `N_i ≤ C N_j` of the norms on
the poles supported on the sets `S_z`, neutral on each, is null measurable. -/
theorem nullMeasurableSet_simulClause {a : ℝ}
    (hg : ∀ᵐ ω ∂percolation d p, ∃ g, IsNormalizedGreenFunction d a ω g)
    (Z : Finset (Site d)) (m : ℕ) (κ : ℝ≥0) (C : ℝ) (Zs : Finset (Site d)) (D L₀ K i j : ℕ) :
    NullMeasurableSet {ω | ∃ g, IsNormalizedGreenFunction d a ω g ∧ ∀ f ∈ poleSpace ω Z m,
      simulNorm (poleSites ω Z m) g κ (annulusBonds ω Zs D L₀ K i) f ≤
        C * simulNorm (poleSites ω Z m) g κ (annulusBonds ω Zs D L₀ K j) f}
      (percolation d p) := by
  obtain ⟨G, hG, hGae⟩ := exists_measurable_ae_eq_isNormalizedGreenFunction hg
  have hT := (measurable_id.prodMk hG) (measurableSet_simulComparison Z m κ C
    (E₁ := fun ω => annulusBonds ω Zs D L₀ K i) (E₂ := fun ω => annulusBonds ω Zs D L₀ K j)
    (measurableSet_annulusBonds_eq Zs D L₀ K i) (measurableSet_annulusBonds_eq Zs D L₀ K j))
  refine hT.nullMeasurableSet.congr ?_
  filter_upwards [hg, hGae] with ω ⟨g₀, hg₀⟩ hGω
  have hcongr : ∀ g, IsNormalizedGreenFunction d a ω g → ∀ k f,
      simulNorm (poleSites ω Z m) (G ω) κ (annulusBonds ω Zs D L₀ K k) f =
        simulNorm (poleSites ω Z m) g κ (annulusBonds ω Zs D L₀ K k) f := by
    intro g hg k f
    refine simulNorm_congr_green (fun e he y hy => ?_) f
    obtain ⟨hω, hV, -⟩ := mem_annulusBonds.1 he
    have hV' := mem_infiniteCluster_of_openAdj hV (openAdj_add_unitVec hω)
    obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.1 hy
    have hy' : y ∈ infiniteCluster ω := (mem_cubeSites.1 hz).2
    exact ⟨hGω g hg _ hV _ hy', hGω g hg _ hV' _ hy'⟩
  change (∀ f ∈ poleSpace ω Z m,
      simulNorm (poleSites ω Z m) (G ω) κ (annulusBonds ω Zs D L₀ K i) f ≤
        C * simulNorm (poleSites ω Z m) (G ω) κ (annulusBonds ω Zs D L₀ K j) f) = _
  refine propext ⟨fun h => ⟨g₀, hg₀, fun f hf => ?_⟩, fun ⟨g, hg, h⟩ f hf => ?_⟩
  · rw [← hcongr g₀ hg₀, ← hcongr g₀ hg₀]
    exact h f hf
  · rw [hcongr g hg, hcongr g hg]
    exact h f hf

/-- **The clause of the lifts.** If almost surely coordinate lifts exist and are unique up to
constants on every finite modification of the configuration, then almost surely, on every
completion of a finite set of bits, coordinate lifts are unique up to constants and the chosen
lift is one; in particular this event is null measurable. -/
theorem nullMeasurableSet_liftsClause (huniq : LiftsUniqueOnOverwrite d p)
    (S : Config d → Finset (Bond d)) :
    NullMeasurableSet {ω | ∀ x : S ω → Bool, CoordinateLiftsUnique (overwrite ω (S ω) x) ∧
      IsCoordinateLift (overwrite ω (S ω) x) 0 (chosenLift (overwrite ω (S ω) x))}
      (percolation d p) :=
  nullMeasurableSet_of_ae_mem (huniq.mono fun ω hω x =>
    ⟨(hω (S ω) x).1, isCoordinateLift_chosenLift (hω (S ω) x).2⟩)

/-- **Null measurability of the list events.** Let the regularity events and the events `E_m` be
measurable, and assume that almost surely coordinate lifts exist and are unique up to constants,
also on every finite modification of the configuration, and that a normalized Green function
exists. Then the list events are null measurable. -/
theorem listGoodNullMeasurable_of {Γ : ListEnv d}
    (hReg : ∀ D o, MeasurableSet (Γ.Reg D o)) (hE : ∀ m, MeasurableSet (Γ.E m))
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (huniq : LiftsUniqueOnOverwrite d p)
    (hgreen : ∀ᵐ ω ∂percolation d p, ∃ g, IsNormalizedGreenFunction d Γ.a ω g) :
    ListGoodNullMeasurable p Γ := by
  intro Θ _ ℓ n
  have hcentre : ∀ z, NullMeasurableSet {ω | z ∈ infiniteCluster ω ∧
      shiftConfig z ω ∈ Γ.E Θ.m ∧
      ¬ IsMarkedSite (listProtectSetup Γ Θ.m) (liftMoment Γ.coord) Θ.s₀ ω z ∧
      localHaar ω z Θ.m Γ.A (testEvent ω z Θ.m Θ.lam (Θ.η / 2)) ≤ ENNReal.ofReal Θ.q ∧
      ∃ c : ℝ, (fun x => testPhase ω (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n))
        (chosenLift ω) Θ.t Γ.A Θ.m z (listSlope Θ ℓ z) x + (c : UnitAddCircle)) ∈
          testEvent ω z Θ.m Θ.lam Θ.η} (percolation d p) := by
    intro z
    have h := (nullMeasurableSet_phaseClause hae Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n) Θ.t Γ.A Θ.m z
      (listSlope Θ ℓ z) Θ.lam Θ.η).inter
      ((((measurable_shiftConfig z) (hE Θ.m)).nullMeasurableSet.inter
        (nullMeasurableSet_isMarkedSite_liftMoment hae (listProtectSetup Γ Θ.m) (hE Θ.m) Θ.s₀
          Γ.coord z).compl).inter
        (measurableSet_le (measurable_localHaar_testEvent z Θ.m Γ.A Θ.lam (Θ.η / 2))
          (measurable_const (a := ENNReal.ofReal Θ.q))).nullMeasurableSet)
    convert h using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
    tauto
  have hset : listGood Γ Θ ℓ n = Γ.Reg (listD Θ n) ℓ.o ∩
      {ω | ∀ x : listBits Γ Θ n ℓ ω → Bool,
        CoordinateLiftsUnique (overwrite ω (listBits Γ Θ n ℓ ω) x) ∧
          IsCoordinateLift (overwrite ω (listBits Γ Θ n ℓ ω) x) 0
            (chosenLift (overwrite ω (listBits Γ Θ n ℓ ω) x))} ∩
      (⋂ z ∈ ℓ.Z, {ω | z ∈ infiniteCluster ω ∧ shiftConfig z ω ∈ Γ.E Θ.m ∧
        ¬ IsMarkedSite (listProtectSetup Γ Θ.m) (liftMoment Γ.coord) Θ.s₀ ω z ∧
        localHaar ω z Θ.m Γ.A (testEvent ω z Θ.m Θ.lam (Θ.η / 2)) ≤ ENNReal.ofReal Θ.q ∧
        ∃ c : ℝ, (fun x => testPhase ω (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n))
          (chosenLift ω) Θ.t Γ.A Θ.m z (listSlope Θ ℓ z) x + (c : UnitAddCircle)) ∈
            testEvent ω z Θ.m Θ.lam Θ.η}) ∩
      {ω | ∃ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d Γ.a ω g ∧
        ∀ f ∈ poleSpace ω ℓ.Z Θ.m,
          simulNorm (poleSites ω ℓ.Z Θ.m) g (listFloor d n) (listBonds Γ Θ n ℓ ω ℓ.i) f ≤
            32 * (listRank Θ n + 1) *
              simulNorm (poleSites ω ℓ.Z Θ.m) g (listFloor d n)
                (listBonds Γ Θ n ℓ ω (ℓ.i + 1)) f} ∩
      {ω | ∀ e ∈ listBits Γ Θ n ℓ ω,
        |bondDiff (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n)) e -
          ⟪scale d n • gradient (paraboloid Γ.κ Θ.X₀ Θ.ρ Θ.P Θ.t)
            ((scale d n)⁻¹ • toEuclidean e.1),
            chosenLift ω e.1 - chosenLift ω (e.1 + unitVec e.2)⟫| ≤
          Θ.Ctan * scale d n ^ (1 - Θ.γ)} := by
    ext ω
    simp only [listGood, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.regular, h.lifts⟩, h.centre⟩, h.simul⟩, h.tangent⟩,
      fun ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩
  rw [hset]
  exact ((((hReg _ _).nullMeasurableSet.inter (nullMeasurableSet_liftsClause huniq _)).inter
    (NullMeasurableSet.biInter ℓ.Z.countable_toSet fun z _ => hcentre z)).inter
    (nullMeasurableSet_simulClause hgreen ℓ.Z Θ.m _ _ _ _ _ _ _ _)).inter
    (nullMeasurableSet_tangentClause hae _ _ _ _ _ _ _ _ _)

/-- **Null measurability of the list events of the cancellation regularity events** (S4(b)).
Let `d ≥ 2`, `0 < p < 1` with the good-cube and Green function estimates for the diffusivity
`κ > 0` and the density tail, and let the events `E_m` be measurable. Then the list events of the
environment with conductivity `θ(p) κ`, the regularity events `cancelReg` in the direction `e₁`
with bypass length `B`, and the data `A, K, E` are null measurable. -/
theorem listGoodNullMeasurable (hd : 2 ≤ d) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) {A K : ℕ} {E : ℕ → Set (Config d)}
    (hE : ∀ m, MeasurableSet (E m)) (sd : SupplyData d) (B : ℕ) (Cg : ℝ)
    (M : Site d → Config d → ℝ) (K' : ℕ) :
    ListGoodNullMeasurable p (listEnvOf hd p κ
      (cancelReg p (homogenizedConductivity d p κ) Cg M K' sd ⟨0, by omega⟩ B) B A K E) :=
  listGoodNullMeasurable_of (fun _ _ => measurableSet_cancelReg) hE
    (ae_coordinateLiftsUnique hd hκ hgood hdens hgreen)
    (liftsUniqueOnOverwrite hd hp₀ hp₁ hκ hgood hdens hgreen)
    (ae_exists_isNormalizedGreenFunction hd hgreen)

end SandpileBall
