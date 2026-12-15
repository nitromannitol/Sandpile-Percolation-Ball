import SandpilePercolationBall.Percolation.PerimEvent
import SandpilePercolationBall.Percolation.RevealOverwrite
import SandpilePercolationBall.Percolation.Local
import SandpilePercolationBall.Percolation.SparseFailuresCount
import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Green.Flip
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Failures of the outer boundary event and their certificates

A failure of the event of Definition 6.16 is witnessed by a finitely supported rational function
`w`, a finite set `A` of tiles with `Δ w` supported in the tiles of `A`, and a tile `τ`
(`IsPerimFailure`). Let `C` be the component of `τ` among the tiles of `A` and the tiles where
`w` is nonzero, `F` the filled set of `C`, `u` the restriction of `w` to the tiles of `C`
(`witnessPot`), and `N` the number of bonds leaving `F`. Outside the event there is such a
witness (`exists_isPerimFailure_of_notMem`).

The proof of Lemma 6.13 closes bonds near selected centers `o`, the outer endpoints of bonds leaving
`F`, which are tiles where `u` vanishes. The fixed data are in `PerimSetup`. For each center `o`
and class `κ` there is a list of `q` candidate bonds `letter o κ k` in a finite set of bonds
`zone o` attached to `o`, and these sets are disjoint for separated centers, like the sets `Λ_i`
of Lemma 6.12. The data also contain a regularity predicate on tiles, Green functions on a set of
configurations, and linear observations of functions near each center, like `O_i` in
Lemma 6.13.

A candidate bond `b` at `o` is good for `ω` and `u` (`IsGoodLetter`) if it is open, `D_b u ≠ 0`,
its base point lies in the infinite cluster, its endpoints are joined by an open path in `zone o`
avoiding `b`, and one more measurable condition holds. This is a form of the conditions on the
bonds in Lemma 6.13(iii).

Let `P` be a set of pairs `(o, κ)` of pairwise separated centers `o` with classes `κ`, and let
`T` and `R` be sets of sites. `IsPerimCert` says that a failure has the centers of `P` as outer
endpoints of bonds leaving `F`, that `Δ u = 0` off `T ∪ R`, that the neighbors of the sites of `R`
lie in `R ∪ T`, that the sites of `R` avoid the centers and their candidate bonds, that the
centers are regular, and that at least `m` candidate bonds of class `κ` at each `(o, κ) ∈ P` are
good. The set `perimFrameSet` of configurations with a Green function admitting such a failure
is measurable (`measurableSet_perimFrameSet`).
-/

namespace SandpileBall

open Finset MeasureTheory

variable {d : ℕ}

/-! ### Witnesses -/

/-- The component of `τ` among the tiles of `A` and the tiles where `w` is nonzero. -/
noncomputable def witnessComp (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) :
    Finset (Site d) :=
  componentFor (supAdj 2) (markedTiles l (fun y => (w y : ℝ)) w.support A) τ

/-- The filled set of the component of a witness. -/
noncomputable def witnessFill (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) :
    Finset (Site d) :=
  filledThickening (witnessComp l w A τ)

/-- The restriction of `w` to the tiles of the component of a witness. -/
noncomputable def witnessPot (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) :
    Site d → ℝ :=
  tileRestrict l ↑(witnessComp l w A τ) fun y => (w y : ℝ)

/-- The part of a failure that does not depend on the configuration: `N ≥ n`, some tile of the
component lies within `C_* N` of `ρ`, and either (a) fails, so that the tiles of `A` in the
component lie near the bonds leaving `F` and `C₁ b₀ < N`, or (b) fails, so that `A` is the union
of the cubes of radius `M ≥ 1` about `j` centers `Y` on a row and `C₂ j M^(d-1) < N`. -/
def PerimFailureData (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ) (w : Site d →₀ ℚ)
    (A : Finset (Site d)) (τ : Site d) : Prop :=
  n ≤ #(edgeBoundary (witnessFill l w A τ)) ∧
    (∃ c ∈ witnessComp l w A τ, ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤
      Cstar * #(edgeBoundary (witnessFill l w A τ))) ∧
    (((∀ a ∈ witnessComp l w A τ, a ∈ A →
        ∃ b ∈ edgeBoundary (witnessFill l w A τ), ∀ i, |a i - b.1 i| ≤ 5) ∧
      C₁ * #{a ∈ witnessComp l w A τ | a ∈ A} < #(edgeBoundary (witnessFill l w A τ))) ∨
    ∃ (Y : Finset (Site d)) (M : ℕ), A = Y.biUnion (fun y => boxFinsetAt y M) ∧ 1 ≤ M ∧
      (∀ y ∈ Y, ∀ y' ∈ Y, ∀ i : Fin d, (i : ℕ) ≠ 0 → y i = y' i) ∧
      (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∃ i, ((2 * M + 3 : ℕ) : ℤ) ≤ |y i - y' i|) ∧
      C₂ * #{y ∈ Y | y ∈ witnessComp l w A τ} * (M : ℝ) ^ (d - 1) <
        #(edgeBoundary (witnessFill l w A τ)))

/-- A failure of the event of Definition 6.16 witnessed by `(w, A, τ)`. -/
def IsPerimFailure (ω : Config d) (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ)
    (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) : Prop :=
  IsAllowedRat ω l w A ∧ PerimFailureData l ρ n C₁ C₂ Cstar w A τ

/-- Outside `perimEvent` there is a failing rational witness. -/
theorem exists_isPerimFailure_of_notMem {ω : Config d} {l : ℕ} {ρ : Site d} {n : ℕ}
    {C₁ C₂ Cstar : ℝ} (h : ω ∉ perimEvent l ρ n C₁ C₂ Cstar) :
    ∃ w A τ, IsPerimFailure ω l ρ n C₁ C₂ Cstar w A τ := by
  by_contra hne
  push Not at hne
  refine h ⟨perimLineOne_iff.2 fun w A τ hw hn hc hnear => ?_,
    perimLineTwo_iff.2 fun w Y M τ hw hM hrow hgap hn hc => ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hne w A τ ⟨hw, hn, hc, Or.inl ⟨hnear, hlt⟩⟩
  · by_contra hlt
    push Not at hlt
    exact hne w _ τ ⟨hw, hn, hc, Or.inr ⟨Y, M, rfl, hM, hrow, hgap, hlt⟩⟩

theorem measurable_isPerimFailure (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ)
    (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) :
    Measurable fun ω : Config d => IsPerimFailure ω l ρ n C₁ C₂ Cstar w A τ :=
  (measurable_isAllowedRat l w A).and measurable_const

/-! ### The fixed data for closing bonds -/

/-- The configuration that keeps the open bonds of `ω` in `Z` and closes all others. -/
def restrictConfig (ω : Config d) (Z : Finset (Bond d)) : Config d :=
  fun b => ω b && decide (b ∈ Z)

/-- The fixed data for closing bonds near the centers, at tile side `l`: candidate bonds, regular
tiles, Green functions and observations. -/
structure PerimSetup (d : ℕ) where
  /-- The tile side. -/
  l : ℕ
  /-- The number of classes of candidate bonds. -/
  L : ℕ
  /-- The number of candidate bonds of a class. -/
  q : ℕ
  /-- The separation of centers. -/
  K₀ : ℕ
  /-- The size of the values of an observation. -/
  bsz : ℕ
  /-- The candidate bonds of class `κ` at the center `o`. -/
  letter : Site d → Fin L → Fin q → Bond d
  /-- The set of bonds attached to the center `o`. -/
  zone : Site d → Finset (Bond d)
  letter_mem_zone : ∀ o κ k, letter o κ k ∈ zone o
  letter_injective : ∀ o κ, Function.Injective (letter o κ)
  disjoint_zone : ∀ o o', SupSeparated K₀ o o' → Disjoint (zone o) (zone o')
  /-- One more measurable condition on a candidate bond at a center. -/
  extra : Config d → Site d → Bond d → Prop
  measurable_extra : ∀ o b, Measurable fun ω => extra ω o b
  /-- Regularity of a tile. -/
  reg : Site d → Config d → Prop
  measurable_reg : ∀ o, Measurable (reg o)
  /-- The conductivity normalizing the Green functions. -/
  a : ℝ
  /-- The Green functions. -/
  green : Config d → Site d → Site d → ℝ
  /-- The configurations with a Green function. -/
  greenSet : Set (Config d)
  measurableSet_greenSet : MeasurableSet greenSet
  isGreen : ∀ ω ∈ greenSet, IsNormalizedGreenFunction d a ω (green ω)
  /-- The observed sites at a center. -/
  obsSites : Site d → Finset (Site d)
  tileIndex_of_mem_obsSites : ∀ o x, x ∈ obsSites o → tileIndex l x = o
  /-- The observation at a center. -/
  obs : Config d → Site d → (Site d → ℝ) →ₗ[ℝ] (Fin bsz → ℝ)
  obs_eq_zero : ∀ ω o (h : Site d → ℝ),
    (∀ x ∈ obsSites o, x ∈ infiniteCluster ω → h x = 0) → obs ω o h = 0
  /-- The rescaled location of a center. -/
  pos : Site d → EuclideanSpace ℝ (Fin d)
  one_le_dist_pos : ∀ o o', SupSeparated K₀ o o' → 1 ≤ dist (pos o) (pos o')

namespace PerimSetup

variable (S : PerimSetup d)

/-- The observation `O_o G_ω b_e` at `o` of the potential of the charge `b_e` of the bond `e`. -/
noncomputable def col (ω : Config d) (o : Site d) (e : Bond d) : Fin S.bsz → ℝ :=
  S.obs ω o fun x => S.green ω x e.1 - S.green ω x (e.1 + unitVec e.2)

/-- A candidate bond `b` at the center `o` is good for `ω` and `u`. -/
def IsGoodLetter (ω : Config d) (u : Site d → ℝ) (o : Site d) (b : Bond d) : Prop :=
  ω b = true ∧ bondDiff u b ≠ 0 ∧ b.1 ∈ infiniteCluster ω ∧
    (openGraph (restrictConfig ω ((S.zone o).erase b))).Reachable b.1 (b.1 + unitVec b.2) ∧
    S.extra ω o b

theorem measurable_isGoodLetter (u : Site d → ℝ) (o : Site d) (b : Bond d) :
    Measurable fun ω => S.IsGoodLetter ω u o b := by
  refine ((measurable_pi_apply b).eq_const true).and (measurable_const.and
    ((measurable_mem_infiniteCluster b.1).and (Measurable.and ?_ (S.measurable_extra o b))))
  refine measurableSet_setOfPred.1 (measurableSet_of_local (S := ↑(S.zone o))
    (S.zone o).finite_toSet fun ω ω' h => ?_)
  have : restrictConfig ω ((S.zone o).erase b) = restrictConfig ω' ((S.zone o).erase b) := by
    funext c
    by_cases hc : c ∈ (S.zone o).erase b
    · simp only [restrictConfig, hc, decide_true, Bool.and_true]
      exact h c (mem_of_mem_erase hc)
    · simp only [restrictConfig, hc, decide_false, Bool.and_false]
  simp only [Set.mem_ofPred_eq, this]

open scoped Classical in
/-- The conditions of `IsPerimCert` that do not depend on the configuration. -/
def CertGeom (P : Finset (Site d × Fin S.L)) (T R : Finset (Site d)) (w : Site d →₀ ℚ)
    (A : Finset (Site d)) (τ : Site d) : Prop :=
  (∀ π ∈ P, π.1 ∈ (edgeBoundary (witnessFill S.l w A τ)).image
      (outerEnd (witnessFill S.l w A τ))) ∧
    (∀ π ∈ P, ∀ π' ∈ P, π ≠ π' → SupSeparated S.K₀ π.1 π'.1) ∧
    (∀ x ∈ R, ∀ y, LatticeAdj x y → y ∈ R ∨ y ∈ T) ∧
    (∀ x ∈ R, ∀ π ∈ P, tileIndex S.l x ≠ π.1) ∧
    ∀ x ∈ R, ∀ π ∈ P, ∀ k, (S.letter π.1 π.2 k).1 ≠ x ∧
      (S.letter π.1 π.2 k).1 + unitVec (S.letter π.1 π.2 k).2 ≠ x

open scoped Classical in
/-- A failure at `(P, T, R)` with `m` good candidate bonds at each center. -/
def IsPerimCert (ρ : Site d) (n m : ℕ) (C₁ C₂ Cstar : ℝ) (ω : Config d)
    (P : Finset (Site d × Fin S.L)) (T R : Finset (Site d)) (w : Site d →₀ ℚ)
    (A : Finset (Site d)) (τ : Site d) : Prop :=
  IsPerimFailure ω S.l ρ n C₁ C₂ Cstar w A τ ∧ S.CertGeom P T R w A τ ∧
    (∀ x, x ∉ T → x ∉ R → laplacian ω (witnessPot S.l w A τ) x = 0) ∧
    (∀ π ∈ P, S.reg π.1 ω) ∧
    ∀ π ∈ P, m ≤ #{k | S.IsGoodLetter ω (witnessPot S.l w A τ) π.1 (S.letter π.1 π.2 k)}

/-- The configurations with a Green function that admit a failure as in `IsPerimCert`. -/
def perimFrameSet (ρ : Site d) (n m : ℕ) (C₁ C₂ Cstar : ℝ) (P : Finset (Site d × Fin S.L))
    (T R : Finset (Site d)) : Set (Config d) :=
  {ω | ω ∈ S.greenSet ∧ ∃ w A τ, S.IsPerimCert ρ n m C₁ C₂ Cstar ω P T R w A τ}

/-- A lower bound on the size of a filter holds iff there is a large subset. -/
theorem le_card_filter_iff_exists {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (m : ℕ) : m ≤ #(univ.filter p) ↔ ∃ s : Finset α, m ≤ #s ∧ ∀ k ∈ s, p k :=
  ⟨fun h => ⟨_, h, fun _ hk => (mem_filter.1 hk).2⟩, fun ⟨_, hs, hp⟩ =>
    hs.trans (card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, hp k hk⟩)⟩

theorem measurable_isPerimCert (ρ : Site d) (n m : ℕ) (C₁ C₂ Cstar : ℝ)
    (P : Finset (Site d × Fin S.L)) (T R : Finset (Site d)) (w : Site d →₀ ℚ)
    (A : Finset (Site d)) (τ : Site d) :
    Measurable fun ω => S.IsPerimCert ρ n m C₁ C₂ Cstar ω P T R w A τ := by
  classical
  refine (measurable_isPerimFailure _ _ _ _ _ _ _ _ _).and (measurable_const.and
    (Measurable.and ?_ (Measurable.and ?_ ?_)))
  · exact Measurable.forall fun x => measurable_const.imp (measurable_const.imp
      (measurable_laplacian_eq _ x 0))
  · exact Measurable.forall fun π => measurable_const.imp (S.measurable_reg π.1)
  · refine Measurable.forall fun π => measurable_const.imp ?_
    simp only [le_card_filter_iff_exists]
    exact Measurable.exists fun s => measurable_const.and (Measurable.forall fun k =>
      measurable_const.imp (S.measurable_isGoodLetter _ _ _))

/-- The set `perimFrameSet` is measurable. -/
theorem measurableSet_perimFrameSet (ρ : Site d) (n m : ℕ) (C₁ C₂ Cstar : ℝ)
    (P : Finset (Site d × Fin S.L)) (T R : Finset (Site d)) :
    MeasurableSet (S.perimFrameSet ρ n m C₁ C₂ Cstar P T R) :=
  S.measurableSet_greenSet.inter (Measurable.setOf (Measurable.exists fun w =>
    Measurable.exists fun A => Measurable.exists fun τ =>
      S.measurable_isPerimCert ρ n m C₁ C₂ Cstar P T R w A τ))

end PerimSetup

end SandpileBall
