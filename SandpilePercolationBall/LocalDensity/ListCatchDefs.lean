import SandpilePercolationBall.LocalDensity.PropTest
import SandpilePercolationBall.Combinatorics.PatternsLabelled
import SandpilePercolationBall.Combinatorics.PatternsHits
import SandpilePercolationBall.LocalDensity.Majorant
import SandpilePercolationBall.LocalDensity.SimulNormsSignal

/-!
# The list events of Proposition `test`

Section 7 of the source (S2–S4 of the blueprint). At the scale `n`, with `R = n^{1/d}`,
`N = listLength R s₀` and `D = listScale R s₀`, a *list label* consists of a start `o`, a set `Z`
of centres among the `N` positions `o + p_t e₁` of the list, integer slope labels `k_z` (the
slopes are `b_z = ζ m k_z`), a reference centre `z₀ ∈ Z` and an annulus index `i < I`,
`I = ⌊D^{0.02}⌋`. The labels arise from the labelled lists of `labelledLists` (a translation, a set
of selected positions, slope labels) and an index `i`; the admissible ones obey the bounds of
Proposition `test` (`IsAdmissibleLabel`).

The *list event* of a label (`listGood`) is the set of configurations `ω` such that

* `ω` is regular at scale `D` about `o`;
* on every completion of the reveal for `A' = A_i` (the annuli of radii in
  `[D + i L₀, 2 D - i L₀]`, `L₀ = ⌈4 D^{0.85}⌉`, about the starts of the copies) coordinate lifts
  are unique up to constants, and the chosen lift is one;
* every centre `z ∈ Z` is a cluster site where the event `E_m` holds, unmarked, with Haar
  probability of `B_z(η / 2)` at most `q`, and its phase `r_z`, computed with the chosen lift, lies
  in `B_z(η)` up to a constant;
* `(simul)` holds at the index `i` for the poles supported on the sets `S_z`, neutral separately;
* the tangent estimate `|D_e H - R ∇P_t(e / R) · ξ_e| ≤ C_tan R^{1-γ}` holds at the unrevealed bits.

## Main definitions

* `ListEnv`, `ListData`: the fixed environment and data.
* `listCentre`, `listStarts`, `listRevealSet`, `poleSites`, `poleSpace`: the geometry of a list.
* `majorantDegree`, `listProtectSetup`, `listJ`: the degree of the majorants, the marking, and the
  bound on the sums of the coefficients.
* `ListLabel`, `IsAdmissibleLabel`, `listLabels`: the labels at scale `n`.
* `ListGood`, `listGood`, `listEventData`: the list events.
-/

open MeasureTheory Filter Topology Finset
open scoped RealInnerProductSpace NNReal Real

namespace SandpileBall

variable {d : ℕ}

/-! ### The data -/

/-- The environment of the list events: the Green conductivity `a`, the regularity events `Reg`,
the bypass length `B`, the diffusivity `κ` of the paraboloid, the integers `A`, `K` and the events
`E` of Proposition `row`, and the coordinate of the lift moments. -/
structure ListEnv (d : ℕ) where
  /-- The Green conductivity. -/
  a : ℝ
  /-- The regularity events. -/
  Reg : ℕ → Site d → Set (Config d)
  /-- The bypass length. -/
  B : ℕ
  /-- The diffusivity of the paraboloid. -/
  κ : ℝ
  /-- The integer `A` of the local lattices. -/
  A : ℕ
  /-- The spacing factor `K` of the rows. -/
  K : ℕ
  /-- The events `E_m` of Proposition `row`. -/
  E : ℕ → Set (Config d)
  /-- The coordinate of the lift moments. -/
  coord : Fin d

/-- The data of the list events: the data `X₀, ρ, P, t, lam, ζ, η, C` of Proposition `test`, the
threshold `q`, the radius `m`, the initial size `s₀`, the margin `δ`, and the exponent `γ` and
constant `C_tan` of the tangent estimate. -/
structure ListData (d : ℕ) where
  /-- The centre of the ball. -/
  X₀ : Space d
  /-- The radius of the ball. -/
  ρ : ℝ
  /-- The harmonic quadratic. -/
  P : Space d → ℝ
  /-- The forcing of the tangent solution. -/
  t : ℝ
  /-- The constant of the test events. -/
  lam : ℝ
  /-- The mesh of the slopes. -/
  ζ : ℝ
  /-- The threshold of the test events. -/
  η : ℝ
  /-- The constant of the slope bounds. -/
  C : ℝ
  /-- The bound on the Haar probabilities. -/
  q : ℝ
  /-- The radius of the local data. -/
  m : ℕ
  /-- The initial size of the patterns. -/
  s₀ : ℕ
  /-- The interior margin. -/
  δ : ℝ
  /-- The exponent of the tangent estimate. -/
  γ : ℝ
  /-- The constant of the tangent estimate. -/
  Ctan : ℝ

/-- The conditions on the data: positivity, `η m² ≥ 6`, `m, s₀ ≥ 1`, `s₀` large compared with
the spacing `K m`, and `γ < 1`. -/
structure ListData.IsValid (Γ : ListEnv d) (Θ : ListData d) : Prop where
  ρ_pos : 0 < Θ.ρ
  harmonic : IsHarmonicQuadratic Θ.P
  ζ_pos : 0 < Θ.ζ
  η_pos : 0 < Θ.η
  C_pos : 0 < Θ.C
  q_pos : 0 < Θ.q
  six_le : 6 ≤ Θ.η * Θ.m ^ 2
  one_le_m : 1 ≤ Θ.m
  one_le_s₀ : 1 ≤ Θ.s₀
  largeBase : IsLargeBase Θ.s₀ (Γ.K * Θ.m)
  δ_pos : 0 < Θ.δ
  γ_pos : 0 < Θ.γ
  γ_lt_one : Θ.γ < 1
  Ctan_nonneg : 0 ≤ Θ.Ctan

/-! ### The geometry of a list -/

/-- The number `N = listLength R s₀` of positions of the list at scale `n`. -/
noncomputable abbrev listN (Θ : ListData d) (n : ℕ) : ℕ := listLength (scale d n) Θ.s₀

/-- The scale `D = listScale R s₀` of the list at scale `n`. -/
noncomputable abbrev listD (Θ : ListData d) (n : ℕ) : ℕ := listScale (scale d n) Θ.s₀

/-- The positions `p_t` of the list at scale `n`, with spacing `K m`. -/
noncomputable def listPosAt (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) : ℕ → ℤ :=
  listPos Θ.s₀ (Γ.K * Θ.m) (listExp (scale d n) Θ.s₀) (listD Θ n)

/-- The centre `o + p_t e₁` of the index `t` of the list with start `o`. -/
noncomputable def listCentre (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) (o : Site d) (t : ℕ) :
    Site d :=
  o + axisPoint (listPosAt Γ Θ n t)

/-- The `N` centres of the list with start `o`. -/
noncomputable def listCentres (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) (o : Site d) :
    Finset (Site d) :=
  (range (listN Θ n)).image (listCentre Γ Θ n o)

/-- The left endpoints `o + 20 D u e₁` of the copies of the list with start `o`. -/
noncomputable def listStarts (Θ : ListData d) (n : ℕ) (o : Site d) : Finset (Site d) :=
  (range (listCopies (scale d n) Θ.s₀)).image fun u : ℕ =>
    o + axisPoint (20 * listD Θ n * (u : ℤ))

/-- The width `L₀ = ⌈4 D^{0.85}⌉` of the steps of the annuli. -/
noncomputable def annulusStep (D : ℕ) : ℕ := ⌈4 * (D : ℝ) ^ (0.85 : ℝ)⌉₊

/-- The number `I = ⌊D^{0.02}⌋` of steps of the annuli. -/
noncomputable def annulusCount (D : ℕ) : ℕ := ⌊(D : ℝ) ^ (0.02 : ℝ)⌋₊

/-- The floor `R^{-2}` of the norms `N_i`. -/
noncomputable def listFloor (d n : ℕ) : ℝ≥0 := Real.toNNReal ((scale d n ^ 2)⁻¹)

/-- The bound `r = N (2m + 3)^d` on the dimension of the space of poles. -/
noncomputable def listRank (Θ : ListData d) (n : ℕ) : ℕ := listN Θ n * (2 * Θ.m + 3) ^ d

/-- The sites `⋃_{z ∈ Z} S_z`, `S_z = V ∩ Q_{m+1}(z)`, carrying the poles. -/
noncomputable def poleSites (ω : Config d) (Z : Finset (Site d)) (m : ℕ) : Finset (Site d) :=
  Z.biUnion fun z => cubeSites ω z (m + 1)

/-- The real space of poles supported on `⋃_{z ∈ Z} S_z`, neutral on each `S_z`. -/
def poleSpace (ω : Config d) (Z : Finset (Site d)) (m : ℕ) : Submodule ℝ (Site d → ℝ) where
  carrier := {f | (∀ y, y ∉ poleSites ω Z m → f y = 0) ∧
    ∀ z ∈ Z, ∑ x ∈ cubeSites ω z (m + 1), f x = 0}
  add_mem' := by
    rintro f f' ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · simp [hf y hy, hg y hy]
    · simp [Finset.sum_add_distrib, hf' z hz, hg' z hz]
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · simp [hf y hy]
    · simp [← Finset.mul_sum, hf' z hz]

open Classical in
/-- The degree `N(m, d)` of the majorants: the least `N` with
`cos^{2N}(π / (8 d)) ≤ (2N + 1)^{-(2m+3)^d} / 2`. -/
noncomputable def majorantDegree (d m : ℕ) : ℕ :=
  if h : ∃ N : ℕ, Real.cos (π / (8 * d)) ^ (2 * N) ≤ ((2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d)⁻¹ / 2
  then Nat.find h else 0

theorem majorantDegree_spec (hd : 0 < d) (m : ℕ) :
    Real.cos (π / (8 * d)) ^ (2 * majorantDegree d m) ≤
      ((2 * majorantDegree d m + 1 : ℝ) ^ (2 * m + 3) ^ d)⁻¹ / 2 := by
  classical
  have h : ∃ N : ℕ, Real.cos (π / (8 * d)) ^ (2 * N) ≤
      ((2 * N + 1 : ℝ) ^ (2 * m + 3) ^ d)⁻¹ / 2 :=
    (eventually_cos_pow_le_majorant hd m).exists
  simp only [majorantDegree, h, ↓reduceDIte]
  exact Nat.find_spec h

/-- The protect setup of the lists: axis `e₁`, spacing `K m`, radius `m`, coefficients at most
the degree `N(m, d)`, the local lattices of index `A` and the event `E_m`. -/
noncomputable def listProtectSetup (Γ : ListEnv d) (m : ℕ) : ProtectSetup d where
  e := axisPoint 1
  b₀ := Γ.K * m
  m := m
  J₀ := majorantDegree d m
  A := Γ.A
  E := Γ.E m

/-- The bound `J = 2 + 2 (2N + 1)^{(2m+3)^d}` on the sums of the coefficients of the majorants. -/
noncomputable def listJ (d m : ℕ) : ℝ :=
  2 + 2 * (2 * majorantDegree d m + 1 : ℝ) ^ (2 * m + 3) ^ d

/-! ### Labels -/

/-- A list label: the start `o`, the centres `Z`, the integer slope labels `k`, the reference
centre `z₀` and the annulus index `i`. -/
structure ListLabel (d : ℕ) where
  /-- The start. -/
  o : Site d
  /-- The centres. -/
  Z : Finset (Site d)
  /-- The integer slope labels. -/
  k : Site d → Site d
  /-- The reference centre. -/
  z₀ : Site d
  /-- The annulus index. -/
  i : ℕ

/-- The slope `b_z = ζ m k_z` of a centre. -/
noncomputable def listSlope (Θ : ListData d) (ℓ : ListLabel d) (z : Site d) : Space d :=
  (Θ.ζ * Θ.m) • toEuclidean (ℓ.k z)

/-- The tangent slope `h = R ∇P_t(o / R)` at the start `o`. -/
noncomputable def listTangentSlope (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) (o : Site d) :
    Space d :=
  scale d n • gradient (paraboloid Γ.κ Θ.X₀ Θ.ρ Θ.P Θ.t) ((scale d n)⁻¹ • toEuclidean o)

open Classical in
/-- The set `A' = A_i ∩ Q_{D²}(o)` of the reveal of a label. -/
noncomputable def listRevealSet (Θ : ListData d) (n : ℕ) (ℓ : ListLabel d) : Finset (Site d) :=
  (siteCubeAt ℓ.o (listD Θ n ^ 2)).filter
    (· ∈ annulusUnion (listStarts Θ n ℓ.o) (listD Θ n) (annulusStep (listD Θ n)) ℓ.i)

/-- The bonds `E_i` of the norms `N_i` of a label: the open bonds of `V` within sup distance
`B + 5` of `A_i`. -/
noncomputable def listBonds (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) (ℓ : ListLabel d)
    (ω : Config d) (i : ℕ) : Finset (Bond d) :=
  annulusBonds ω (listStarts Θ n ℓ.o) (listD Θ n) (annulusStep (listD Θ n)) (Γ.B + 5) i

/-- The translations `Q_{⌈(|X₀| + ρ + 1) R⌉}(0)` of the lists. -/
noncomputable def listTranslations (Θ : ListData d) (n : ℕ) : Finset (Site d) :=
  siteCubeAt 0 ⌈(‖Θ.X₀‖ + Θ.ρ + 1) * scale d n⌉₊

/-- The bound `M = ⌊C R / ζ⌋` on the slope labels. -/
noncomputable def listLabelBound (Θ : ListData d) (n : ℕ) : ℕ := ⌊Θ.C * scale d n / Θ.ζ⌋₊

open Classical in
/-- The label of a labelled list `(o, S, k)` and an index `i`: the centres `o + p_t e₁`, `t ∈ S`,
with the labels `k_t`, the reference centre of the least `t ∈ S`, and the index `i`. -/
noncomputable def listLabelOf (Γ : ListEnv d) (Θ : ListData d) (n : ℕ)
    (x : Site d × Finset (Fin (listN Θ n)) × (Fin (listN Θ n) → Fin d → ℤ)) (i : ℕ) :
    ListLabel d where
  o := x.1
  Z := x.2.1.image fun t : Fin (listN Θ n) => listCentre Γ Θ n x.1 t
  k := fun z => if h : ∃ t ∈ x.2.1, listCentre Γ Θ n x.1 t = z then x.2.2 h.choose else 0
  z₀ := if h : x.2.1.Nonempty then listCentre Γ Θ n x.1 (x.2.1.min' h) else x.1
  i := i

/-- **Admissible labels** at scale `n`: at least `c₁ N` centres, all among the centres of the
list, the reference centre among them, the start at interior margin `δ`, the slopes obeying
`|b_z| ≤ C R`, `|b_z - b_y| ≤ C (|z - y| + m)` and `|a_z| ≥ c_* R`, and the index `i < I`. -/
structure IsAdmissibleLabel (Γ : ListEnv d) (Θ : ListData d) (cstar c₁ : ℝ) (n : ℕ)
    (ℓ : ListLabel d) : Prop where
  le_card : c₁ * listN Θ n ≤ ℓ.Z.card
  subset_centres : ℓ.Z ⊆ listCentres Γ Θ n ℓ.o
  z₀_mem : ℓ.z₀ ∈ ℓ.Z
  margin : dist (toEuclidean ℓ.o) (scale d n • Θ.X₀) ≤ scale d n * (Θ.ρ - Θ.δ)
  norm_slope_le : ∀ z ∈ ℓ.Z, ‖listSlope Θ ℓ z‖ ≤ Θ.C * scale d n
  slope_sub_le : ∀ z ∈ ℓ.Z, ∀ y ∈ ℓ.Z,
    ‖listSlope Θ ℓ z - listSlope Θ ℓ y‖ ≤ Θ.C * (dist (toEuclidean z) (toEuclidean y) + Θ.m)
  le_testSlope : ∀ z ∈ ℓ.Z,
    cstar * scale d n ≤ ‖testSlope Γ.κ Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n) z (listSlope Θ ℓ z)‖
  index_lt : ℓ.i < annulusCount (listD Θ n)

open Classical in
/-- The admissible labels at scale `n`, images of the labelled lists with translations in
`listTranslations`, slope labels at most `M = ⌊C R / ζ⌋` with increments bounded with `Λ = C / ζ`,
and the indices `i < I`. -/
noncomputable def listLabels (Γ : ListEnv d) (Θ : ListData d) (cstar c₁ : ℝ) (n : ℕ) :
    Finset (ListLabel d) :=
  ((labelledLists d (listTranslations Θ n) (listN Θ n) (listLabelBound Θ n) (listPosAt Γ Θ n)
      (Θ.C / Θ.ζ) Θ.m ×ˢ range (annulusCount (listD Θ n))).image
    fun x => listLabelOf Γ Θ n x.1 x.2).filter (IsAdmissibleLabel Γ Θ cstar c₁ n)

/-! ### The list events -/

/-- The unrevealed bits of the reveal of a label on `ω`. -/
noncomputable abbrev listBits (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) (ℓ : ListLabel d)
    (ω : Config d) : Finset (Bond d) :=
  revealBits (listRevealSet Θ n ℓ) (listD Θ n) Γ.B ω

/-- **The list event of a label** at scale `n`, on the configuration `ω`. -/
structure ListGood (Γ : ListEnv d) (Θ : ListData d) (ℓ : ListLabel d) (n : ℕ) (ω : Config d) :
    Prop where
  regular : ω ∈ Γ.Reg (listD Θ n) ℓ.o
  lifts : ∀ x : listBits Γ Θ n ℓ ω → Bool,
    CoordinateLiftsUnique (overwrite ω (listBits Γ Θ n ℓ ω) x) ∧
      IsCoordinateLift (overwrite ω (listBits Γ Θ n ℓ ω) x) 0
        (chosenLift (overwrite ω (listBits Γ Θ n ℓ ω) x))
  centre : ∀ z ∈ ℓ.Z, z ∈ infiniteCluster ω ∧ shiftConfig z ω ∈ Γ.E Θ.m ∧
    ¬ IsMarkedSite (listProtectSetup Γ Θ.m) (liftMoment Γ.coord) Θ.s₀ ω z ∧
    localHaar ω z Θ.m Γ.A (testEvent ω z Θ.m Θ.lam (Θ.η / 2)) ≤ ENNReal.ofReal Θ.q ∧
    ∃ c : ℝ, (fun x => testPhase ω (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n))
      (chosenLift ω) Θ.t Γ.A Θ.m z (listSlope Θ ℓ z) x + (c : UnitAddCircle)) ∈
        testEvent ω z Θ.m Θ.lam Θ.η
  simul : ∃ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d Γ.a ω g ∧
    ∀ f ∈ poleSpace ω ℓ.Z Θ.m,
      simulNorm (poleSites ω ℓ.Z Θ.m) g (listFloor d n) (listBonds Γ Θ n ℓ ω ℓ.i) f ≤
        32 * (listRank Θ n + 1) *
          simulNorm (poleSites ω ℓ.Z Θ.m) g (listFloor d n) (listBonds Γ Θ n ℓ ω (ℓ.i + 1)) f
  tangent : ∀ e ∈ listBits Γ Θ n ℓ ω,
    |bondDiff (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n)) e -
      ⟪scale d n • gradient (paraboloid Γ.κ Θ.X₀ Θ.ρ Θ.P Θ.t) ((scale d n)⁻¹ • toEuclidean e.1),
        chosenLift ω e.1 - chosenLift ω (e.1 + unitVec e.2)⟫| ≤ Θ.Ctan * scale d n ^ (1 - Θ.γ)

/-- The list event of a label, as a set of configurations. -/
def listGood (Γ : ListEnv d) (Θ : ListData d) (ℓ : ListLabel d) (n : ℕ) : Set (Config d) :=
  {ω | ListGood Γ Θ ℓ n ω}

/-- The data of the list event of a label, with the event `T`. -/
noncomputable def listEventData (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) (ℓ : ListLabel d)
    (T : Set (Config d)) : ListEventData d where
  Ψ := chosenLift
  o' := ℓ.o
  A' := listRevealSet Θ n ℓ
  R := scale d n
  Z := ℓ.Z
  b := listSlope Θ ℓ
  b₀ := listSlope Θ ℓ ℓ.z₀
  h := listTangentSlope Γ Θ n ℓ.o
  T := T

/-! ### Majorants of smaller events -/

/-- Majorants of a list on `ω₀` for the event `T` are majorants for every smaller event. -/
theorem IsListMajorant.mono {p : unitInterval} {a : ℝ} {Reg : ℕ → Site d → Set (Config d)}
    {B : ℕ} {Ψ : Config d → Site d → Space d} {X₀ : Space d} {ρ : ℝ} {P : Space d → ℝ}
    {t C c γ δ : ℝ} {D : ℕ} {o' : Site d} {A' : Finset (Site d)} {R : ℝ} {Z : Finset (Site d)}
    {b : Site d → Space d} {b₀ h : Space d} {q J : ℝ} {T T' : Set (Config d)}
    {M : ListMajorant d} {ω₀ : Config d}
    (hM : IsListMajorant p a Reg B Ψ X₀ ρ P t C c γ δ D o' A' R Z b b₀ h q J T M ω₀)
    (hT : T' ⊆ T) :
    IsListMajorant p a Reg B Ψ X₀ ρ P t C c γ δ D o' A' R Z b b₀ h q J T' M ω₀ where
  zero_mem := hM.zero_mem
  coeff_zero := hM.coeff_zero
  sum_norm_le := hM.sum_norm_le
  indicator_le x := (Set.indicator_le_indicator_of_subset hT (fun _ => zero_le_one) _).trans
    (hM.indicator_le x)
  finiteF := hM.finiteF

end SandpileBall
