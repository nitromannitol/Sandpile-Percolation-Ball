import SandpilePercolationBall.Combinatorics.PatternsDef
import SandpilePercolationBall.LocalDensity.Interface

/-!
# Protecting sums against cancellation: choices and exceptional patterns

Fix an axis vector `e`, a spacing `b₀`, integers `m`, `J₀`, `A` and an event `E` (the event `E_m`
of Proposition `row`). The pattern of size `s = 2^j s₀` with left endpoint `start` has the centres
`start + p e`, for the positions `p` of `patternPositions s₀ b₀ j`.

A *choice list* `c` assigns to every position `p` an integer pole `c p` on `ℤ^d`, given by its
ambient coefficients, so that the lists do not depend on the configuration. The list is
*admissible* for the pattern at `start` in the configuration `ω` if at every centre
`z = start + p e` the pole `c p` is supported in the cube `Q_{m+1}(z)`, has entries at most `J₀`
in absolute value and is neutral, and if every nonzero pole is supported in the infinite cluster
`V`, the event `E` holds at `z`, and the restriction of the pole to `S_z = V ∩ Q_{m+1}(z)` is not in
the local lattice of `z`. The sum of the list is the pole `∑_p c p`.

The moment `β ω f` of a pole `f` is a parameter; in the application it is `∑_x f(x) Φ(x)_2` for a
coordinate lift `Φ`. With the thresholds `θ_j = exp (-P₀ - (2^j s₀)^{1.3})`,
`P₀ = exp ((d + 2) s₀^{0.78})`, a pattern is *exceptional* if
* at size `s₀`: some admissible list with a nonzero choice has `|β| < θ_0`;
* at size `2^{j+1} s₀`: some admissible list has a child, the restriction to one of its two halves
  of size `2^j s₀`, with `|β| ≥ θ_j`, while the whole list has `|β| < θ_{j+1}`.

A site is *marked* if it is a centre of an exceptional pattern of some size and some translate.

## Main statements

* `SandpileBall.listPole_succ`: the sum of a list is the sum of the sums of its two children.
* `SandpileBall.IsAdmissibleList.left`, `SandpileBall.IsAdmissibleList.right`: the restrictions
  of an admissible list to the two halves are admissible.
* `SandpileBall.protect`: **(protect)**. If an admissible list has a nonzero choice at an unmarked
  centre, then the moment of its sum is at least `θ_j` in absolute value.
* `SandpileBall.protect_of_forall`: the same when every nonzero choice is at an unmarked centre
  and some choice is nonzero.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- The data of the patterns and of the choices: the axis vector `e`, the spacing `b₀` of the
initial patterns, the radius `m`, the bound `J₀` on the coefficients, the integer `A` of the local
lattices, and the event `E`; a nonzero choice at `z` requires `shiftConfig z ω ∈ E`. -/
structure ProtectSetup (d : ℕ) where
  /-- The axis vector along which the centres are placed. -/
  e : Site d
  /-- The spacing of the initial patterns. -/
  b₀ : ℕ
  /-- The radius: a choice at `z` lives on `Q_{m+1}(z)`. -/
  m : ℕ
  /-- The bound on the coefficients of a choice. -/
  J₀ : ℕ
  /-- The integer `A` of the local lattice `localLattice ω z m A`. -/
  A : ℕ
  /-- The event required at a centre with a nonzero choice. -/
  E : Set (Config d)

/-- The constant `P₀ = exp ((d + 2) s₀^{0.78})`. -/
noncomputable def protectP₀ (d s₀ : ℕ) : ℝ := Real.exp (((d : ℝ) + 2) * (s₀ : ℝ) ^ (0.78 : ℝ))

/-- The threshold `exp (-P₀ - s^{1.3})` at the size `s = 2^j s₀`. -/
noncomputable def protectBound (d s₀ j : ℕ) : ℝ :=
  Real.exp (-protectP₀ d s₀ - ((2 ^ j * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ))

theorem protectBound_pos (d s₀ j : ℕ) : 0 < protectBound d s₀ j := Real.exp_pos _

variable (P : ProtectSetup d)

/-- The centre `start + p e` of the position `p` of the pattern with left endpoint `start`. -/
def patternCentre (start : Site d) (p : ℤ) : Site d := start + p • P.e

/-- A coefficient at the centre `z`: an integer pole supported in the cube `Q_{m+1}(z)`, with
entries at most `J₀` in absolute value, and neutral. -/
def IsPatternCoeff (z : Site d) (g : Site d → ℤ) : Prop :=
  (∀ x, x ∉ siteCubeAt z (P.m + 1) → g x = 0) ∧ (∀ x, |g x| ≤ P.J₀) ∧
    ∑ x ∈ siteCubeAt z (P.m + 1), g x = 0

/-- A pole `g` is a good choice at the centre `z` for the configuration `ω`: it is supported in the
infinite cluster, the event `E` holds at `z`, and the restriction of `g` to `S_z = V ∩ Q_{m+1}(z)`
is not in the local lattice of `z`. -/
def IsGoodChoice (ω : Config d) (z : Site d) (g : Site d → ℤ) : Prop :=
  (∀ x, g x ≠ 0 → x ∈ infiniteCluster ω) ∧ shiftConfig z ω ∈ P.E ∧
    (fun x : cubeSites ω z (P.m + 1) => g x) ∉ localLattice ω z P.m P.A

/-- A choice list `c` is admissible for the pattern of size `2^j s₀` with left endpoint `start`:
at every centre the pole is a coefficient, and every nonzero pole is a good choice. -/
def IsAdmissibleList (s₀ : ℕ) (ω : Config d) (j : ℕ) (start : Site d) (c : ℤ → Site d → ℤ) :
    Prop :=
  ∀ p ∈ patternPositions s₀ P.b₀ j, IsPatternCoeff P (patternCentre P start p) (c p) ∧
    (c p ≠ 0 → IsGoodChoice P ω (patternCentre P start p) (c p))

/-- The sum `∑_p c p` of a choice list over the pattern of size `2^j s₀`. -/
noncomputable def listPole (s₀ j : ℕ) (c : ℤ → Site d → ℤ) : Site d → ℤ :=
  fun x => ∑ p ∈ patternPositions s₀ P.b₀ j, c p x

/-- A pattern of size `2^j s₀` with left endpoint `start` is exceptional for the moment `β`. At the
initial size: some admissible list with a nonzero choice has a sum of moment less than `θ_0` in
absolute value. At the size `2^{j+1} s₀`: for some admissible list, one of the two children (the
lists on the halves with left endpoints `start` and `start + patternShift s₀ b₀ j • e`) has a sum
of moment at least `θ_j`, while the sum of the list has moment less than `θ_{j+1}`. -/
def IsExceptionalPattern (β : Config d → (Site d → ℤ) → ℝ) (s₀ : ℕ) (ω : Config d) :
    ℕ → Site d → Prop
  | 0, start => ∃ c, IsAdmissibleList P s₀ ω 0 start c ∧
      (∃ p ∈ patternPositions s₀ P.b₀ 0, c p ≠ 0) ∧
      |β ω (listPole P s₀ 0 c)| < protectBound d s₀ 0
  | j + 1, start => ∃ c, IsAdmissibleList P s₀ ω (j + 1) start c ∧
      (protectBound d s₀ j ≤ |β ω (listPole P s₀ j c)| ∨
        protectBound d s₀ j ≤
          |β ω (listPole P s₀ j fun p => c (p + patternShift s₀ P.b₀ j))|) ∧
      |β ω (listPole P s₀ (j + 1) c)| < protectBound d s₀ (j + 1)

/-- A site is marked if it is a centre of an exceptional pattern of some size and translate. -/
def IsMarkedSite (β : Config d → (Site d → ℤ) → ℝ) (s₀ : ℕ) (ω : Config d) (x : Site d) : Prop :=
  ∃ j start, IsExceptionalPattern P β s₀ ω j start ∧
    ∃ p ∈ patternPositions s₀ P.b₀ j, patternCentre P start p = x

variable {P}

/-! ### The two children -/

section Children

variable {s₀ j : ℕ} {p : ℤ}

theorem mem_patternPositions_succ_left (hp : p ∈ patternPositions s₀ P.b₀ j) :
    p ∈ patternPositions s₀ P.b₀ (j + 1) := by
  rw [patternPositions_succ]
  exact mem_union_left _ hp

theorem mem_patternPositions_succ_right (hp : p ∈ patternPositions s₀ P.b₀ j) :
    p + patternShift s₀ P.b₀ j ∈ patternPositions s₀ P.b₀ (j + 1) := by
  rw [patternPositions_succ]
  exact mem_union_right _ (mem_image_of_mem _ hp)

theorem mem_patternPositions_succ_iff :
    p ∈ patternPositions s₀ P.b₀ (j + 1) ↔ p ∈ patternPositions s₀ P.b₀ j ∨
      ∃ q ∈ patternPositions s₀ P.b₀ j, q + patternShift s₀ P.b₀ j = p := by
  rw [patternPositions_succ, mem_union, mem_image]

/-- The centre of the position `q` in the right half is the centre of `q + patternShift`. -/
theorem patternCentre_shift (start : Site d) (q : ℤ) :
    patternCentre P (start + patternShift s₀ P.b₀ j • P.e) q =
      patternCentre P start (q + patternShift s₀ P.b₀ j) := by
  simp only [patternCentre, add_smul]
  abel

/-- The sum of a list over the pattern of size `2^{j+1} s₀` is the sum of the sums of its two
children. -/
theorem listPole_succ (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ P.b₀) (c : ℤ → Site d → ℤ) :
    listPole P s₀ (j + 1) c =
      listPole P s₀ j c + listPole P s₀ j fun p => c (p + patternShift s₀ P.b₀ j) := by
  funext x
  simp only [listPole, Pi.add_apply]
  rw [patternPositions_succ, sum_union (disjoint_patternPositions_shift hs₀ hb₀ j),
    sum_image fun a _ b _ h => add_right_cancel h]

variable {ω : Config d} {start : Site d} {c : ℤ → Site d → ℤ}

/-- The restriction of an admissible list to the left half is admissible. -/
theorem IsAdmissibleList.left (hc : IsAdmissibleList P s₀ ω (j + 1) start c) :
    IsAdmissibleList P s₀ ω j start c :=
  fun p hp => hc p (mem_patternPositions_succ_left hp)

/-- The restriction of an admissible list to the right half is admissible for the right half. -/
theorem IsAdmissibleList.right (hc : IsAdmissibleList P s₀ ω (j + 1) start c) :
    IsAdmissibleList P s₀ ω j (start + patternShift s₀ P.b₀ j • P.e)
      (fun p => c (p + patternShift s₀ P.b₀ j)) := by
  intro p hp
  rw [patternCentre_shift]
  exact hc _ (mem_patternPositions_succ_right hp)

end Children

/-! ### The induction -/

section Induction

variable {β : Config d → (Site d → ℤ) → ℝ} {s₀ : ℕ} {ω : Config d}

/-- A pattern having an unmarked site among its centres is not exceptional. -/
theorem not_isExceptionalPattern_of_not_isMarkedSite {j : ℕ} {start : Site d} {p : ℤ}
    (hp : p ∈ patternPositions s₀ P.b₀ j)
    (hun : ¬ IsMarkedSite P β s₀ ω (patternCentre P start p)) :
    ¬ IsExceptionalPattern P β s₀ ω j start :=
  fun hex => hun ⟨j, start, hex, p, hp, rfl⟩

/-- **(protect).** If an admissible list for the pattern of size `2^j s₀` has a nonzero choice at
an unmarked centre, then the moment of its sum is at least `θ_j = exp (-P₀ - (2^j s₀)^{1.3})` in
absolute value. -/
theorem protect {j : ℕ} {start : Site d} {c : ℤ → Site d → ℤ}
    (hc : IsAdmissibleList P s₀ ω j start c) {p₀ : ℤ} (hp₀ : p₀ ∈ patternPositions s₀ P.b₀ j)
    (hne : c p₀ ≠ 0) (hun : ¬ IsMarkedSite P β s₀ ω (patternCentre P start p₀)) :
    protectBound d s₀ j ≤ |β ω (listPole P s₀ j c)| := by
  induction j generalizing start c p₀ with
  | zero =>
    by_contra h
    push Not at h
    exact not_isExceptionalPattern_of_not_isMarkedSite hp₀ hun ⟨c, hc, ⟨p₀, hp₀, hne⟩, h⟩
  | succ j ih =>
    by_contra h
    push Not at h
    refine not_isExceptionalPattern_of_not_isMarkedSite hp₀ hun ⟨c, hc, ?_, h⟩
    rcases mem_patternPositions_succ_iff.1 hp₀ with hl | ⟨q, hq, rfl⟩
    · exact Or.inl (ih hc.left hl hne hun)
    · refine Or.inr (ih hc.right hq hne ?_)
      rwa [patternCentre_shift]

/-- **(protect), all nonzero choices unmarked.** If every nonzero choice of an admissible list
for the pattern of size `2^j s₀` is at an unmarked centre and some choice is nonzero, then the
moment of its sum is at least `θ_j = exp (-P₀ - (2^j s₀)^{1.3})` in absolute value. -/
theorem protect_of_forall {j : ℕ} {start : Site d} {c : ℤ → Site d → ℤ}
    (hc : IsAdmissibleList P s₀ ω j start c)
    (hne : ∃ p ∈ patternPositions s₀ P.b₀ j, c p ≠ 0)
    (hun : ∀ p ∈ patternPositions s₀ P.b₀ j, c p ≠ 0 →
      ¬ IsMarkedSite P β s₀ ω (patternCentre P start p)) :
    protectBound d s₀ j ≤ |β ω (listPole P s₀ j c)| := by
  obtain ⟨p₀, hp₀, hc₀⟩ := hne
  exact protect hc hp₀ hc₀ (hun p₀ hp₀ hc₀)

end Induction

end SandpileBall
