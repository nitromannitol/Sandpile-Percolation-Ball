import SandpilePercolationBall.Percolation.PerimEvent
import SandpilePercolationBall.Percolation.RevealOverwrite
import SandpilePercolationBall.Percolation.Local
import SandpilePercolationBall.Percolation.SparseFailuresCount
import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Green.Flip
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Frames and certificates for the perimeter bound

A failure of the perimeter bound is witnessed by a finitely supported rational function `w`,
allowed tiles `A` and a tile `τ` (`IsPerimFailure`). For such a witness, write `C` for the
component of `τ` among the marked tiles, `F` for its filled thickening, `u` for the restriction of
`w` to the tiles of `C` (the potential of the component) and `N` for the number of boundary bonds
of `F`.

The switching argument changes the configuration near selected *positions*: outer endpoints `o`
of boundary bonds, which are tiles where `u` vanishes. The fixed data of the argument
(`PerimSetup`) are, for each position `o` and each class `κ`, a list of `q` candidate bonds
`letter o κ k` inside a finite zone of bonds attached to `o`, the zones of separated positions
being disjoint; a regularity predicate of tiles; Green functions on a set of configurations; and
local linear observations of functions near each position.

A letter `b` at the position `o` is *good* for `ω` and `u` (`IsGoodLetter`) if it is open, the
increment `D_b u` does not vanish, its base point lies in the infinite cluster, its endpoints are
joined by an open path inside the zone of `o` avoiding `b`, and an additional measurable
requirement holds.

A *frame* consists of labelled positions `P` (pairs `(o, κ)` with pairwise separated positions),
a set `T` of pole sites and a set `R` of reduction sites. A *certificate* (`IsPerimCert`) for a
frame is a failing witness whose boundary has the positions of `P` as outer endpoints, with `L u`
vanishing off `T ∪ R`, the reduction sites surrounded by `R ∪ T` and away from the positions and
their letters, regular positions, and at least `m` good letters of class `κ` at each `(o, κ) ∈ P`.
The *frame set* (`perimFrameSet`) consists of the configurations with Green function admitting a
certificate; it is measurable (`measurableSet_perimFrameSet`).

## Main definitions

* `PerimSetup`: the fixed data of the switching argument.
* `IsPerimFailure`, `IsGoodLetter`, `IsPerimCert`, `perimFrameSet`.

## Main statements

* `exists_isPerimFailure_of_notMem`: outside the perimeter event there is a failing witness.
* `measurableSet_perimFrameSet`.
-/

namespace SandpileBall

open Finset MeasureTheory

variable {d : ℕ}

/-! ### Witnesses -/

/-- The component of `τ` among the marked tiles of a rational function `w` and allowed tiles
`A`. -/
noncomputable def witnessComp (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) :
    Finset (Site d) :=
  componentFor (supAdj 2) (markedTiles l (fun y => (w y : ℝ)) w.support A) τ

/-- The filled thickening of the component of a witness. -/
noncomputable def witnessFill (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) :
    Finset (Site d) :=
  filledThickening (witnessComp l w A τ)

/-- The potential of the component of a witness: the restriction of `w` to its tiles. -/
noncomputable def witnessPot (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) :
    Site d → ℝ :=
  tileRestrict l ↑(witnessComp l w A τ) fun y => (w y : ℝ)

/-- The configuration-independent part of a failure of the perimeter bound: the boundary has
`N ≥ n` bonds, some tile of the component lies within `C_* N` of `ρ`, and either the first line
fails (all allowed tiles of the component near the boundary and `C₁ b₀ < N`) or the second line
fails (allowed tiles the cubes of radius `M ≥ 1` about centres `Y` on a row with gaps at least
three, and `C₂ j M^(d-1) < N`). -/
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

/-- A **failure of the perimeter bound** witnessed by `(w, A, τ)`. -/
def IsPerimFailure (ω : Config d) (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ)
    (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) : Prop :=
  IsAllowedRat ω l w A ∧ PerimFailureData l ρ n C₁ C₂ Cstar w A τ

/-- Outside the perimeter event there is a failing rational witness. -/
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

/-! ### The fixed data of the switching argument -/

/-- The configuration keeping the open bonds of `ω` in `Z` and closing all others. -/
def restrictConfig (ω : Config d) (Z : Finset (Bond d)) : Config d :=
  fun b => ω b && decide (b ∈ Z)

/-- **The fixed data of the switching argument** at tile side `l`: letters and zones of
positions, regular tiles, Green functions and observations. -/
structure PerimSetup (d : ℕ) where
  /-- The tile side. -/
  l : ℕ
  /-- The number of classes of letters. -/
  L : ℕ
  /-- The number of letters of a class. -/
  q : ℕ
  /-- The separation of positions. -/
  K₀ : ℕ
  /-- The size of an observation block. -/
  bsz : ℕ
  /-- The letters of class `κ` at the position `o`. -/
  letter : Site d → Fin L → Fin q → Bond d
  /-- The zone of bonds attached to the position `o`. -/
  zone : Site d → Finset (Bond d)
  letter_mem_zone : ∀ o κ k, letter o κ k ∈ zone o
  letter_injective : ∀ o κ, Function.Injective (letter o κ)
  disjoint_zone : ∀ o o', SupSeparated K₀ o o' → Disjoint (zone o) (zone o')
  /-- An additional requirement on a letter at a position. -/
  extra : Config d → Site d → Bond d → Prop
  measurable_extra : ∀ o b, Measurable fun ω => extra ω o b
  /-- Regularity of a tile. -/
  reg : Site d → Config d → Prop
  measurable_reg : ∀ o, Measurable (reg o)
  /-- The normalization of the Green functions. -/
  a : ℝ
  /-- The Green functions. -/
  green : Config d → Site d → Site d → ℝ
  /-- The configurations with a Green function. -/
  greenSet : Set (Config d)
  measurableSet_greenSet : MeasurableSet greenSet
  isGreen : ∀ ω ∈ greenSet, IsNormalizedGreenFunction d a ω (green ω)
  /-- The observed sites at a position. -/
  obsSites : Site d → Finset (Site d)
  tileIndex_of_mem_obsSites : ∀ o x, x ∈ obsSites o → tileIndex l x = o
  /-- The observation at a position. -/
  obs : Config d → Site d → (Site d → ℝ) →ₗ[ℝ] (Fin bsz → ℝ)
  obs_eq_zero : ∀ ω o (h : Site d → ℝ),
    (∀ x ∈ obsSites o, x ∈ infiniteCluster ω → h x = 0) → obs ω o h = 0
  /-- The rescaled location of a position. -/
  pos : Site d → EuclideanSpace ℝ (Fin d)
  one_le_dist_pos : ∀ o o', SupSeparated K₀ o o' → 1 ≤ dist (pos o) (pos o')

namespace PerimSetup

variable (S : PerimSetup d)

/-- The observed Green potential `O_o G_ω b_e` of the dipole of the bond `e` at the position
`o`. -/
noncomputable def col (ω : Config d) (o : Site d) (e : Bond d) : Fin S.bsz → ℝ :=
  S.obs ω o fun x => S.green ω x e.1 - S.green ω x (e.1 + unitVec e.2)

/-- A **good letter** `b` at the position `o` for `ω` and the potential `u`. -/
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
/-- The configuration-independent conditions of a certificate on a frame `(P, T, R)`. -/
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
/-- A **certificate** for the frame `(P, T, R)` with `m` good letters per position. -/
def IsPerimCert (ρ : Site d) (n m : ℕ) (C₁ C₂ Cstar : ℝ) (ω : Config d)
    (P : Finset (Site d × Fin S.L)) (T R : Finset (Site d)) (w : Site d →₀ ℚ)
    (A : Finset (Site d)) (τ : Site d) : Prop :=
  IsPerimFailure ω S.l ρ n C₁ C₂ Cstar w A τ ∧ S.CertGeom P T R w A τ ∧
    (∀ x, x ∉ T → x ∉ R → laplacian ω (witnessPot S.l w A τ) x = 0) ∧
    (∀ π ∈ P, S.reg π.1 ω) ∧
    ∀ π ∈ P, m ≤ #{k | S.IsGoodLetter ω (witnessPot S.l w A τ) π.1 (S.letter π.1 π.2 k)}

/-- **The frame set**: configurations with a Green function admitting a certificate for the
frame `(P, T, R)`. -/
def perimFrameSet (ρ : Site d) (n m : ℕ) (C₁ C₂ Cstar : ℝ) (P : Finset (Site d × Fin S.L))
    (T R : Finset (Site d)) : Set (Config d) :=
  {ω | ω ∈ S.greenSet ∧ ∃ w A τ, S.IsPerimCert ρ n m C₁ C₂ Cstar ω P T R w A τ}

/-- A lower bound on the size of a filter is the existence of a large subset. -/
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

/-- **Measurability of the frame set.** -/
theorem measurableSet_perimFrameSet (ρ : Site d) (n m : ℕ) (C₁ C₂ Cstar : ℝ)
    (P : Finset (Site d × Fin S.L)) (T R : Finset (Site d)) :
    MeasurableSet (S.perimFrameSet ρ n m C₁ C₂ Cstar P T R) :=
  S.measurableSet_greenSet.inter (Measurable.setOf (Measurable.exists fun w =>
    Measurable.exists fun A => Measurable.exists fun τ =>
      S.measurable_isPerimCert ρ n m C₁ C₂ Cstar P T R w A τ))

end PerimSetup

end SandpileBall
