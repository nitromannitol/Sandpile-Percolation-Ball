import SandpilePercolationBall.LocalDensity.PropTestList
import SandpilePercolationBall.LocalDensity.PropTestNumeric
import SandpilePercolationBall.LocalDensity.PropTestRegular

/-!
# Proposition 3.6 from the counting of lists

A form of Proposition 3.6 (`PropTest`) from the cancellation estimate, regularity, and the fact that
a set of centers as in (3.4) belongs to one of a small number of events described by lists of
centers (`ListCatch`).

At scale `n`, with `R = n^{1/d}`, there are at most `C R^{2d} e^{C₃ N} D^{0.02}` such events, where
`N = listLength R s₀` and `D = listScale R s₀`. Each has probability at most
`(2q)^{c₁ N} + J^N e^{-D^{0.1}}`. For small `q` the sum is at most `n^{-2}`, and we conclude by the
Borel–Cantelli lemma.

## Main definitions

* `ListEventData`: the data of an event described by a list.
* `TestViolation`: there is a set of centers as excluded by Proposition 3.6 at scale `n`.
* `ListCatch`: such a set lies in one of few events, each with Fourier majorants.

## Main statements

* `prop_test_of_listCatch`: `PropTest` from the cancellation estimate and `ListCatch`.
* `prop_test_of_inputs`: the same with the further inputs.
-/

open MeasureTheory Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Lists and the sets of Proposition 3.6 -/

/-- The data of an event described by a list: the harmonic coordinates `Ψ`, the start `o'`, the set
`A'` of the conditioning, the radius `R`, the centers `Z` with vectors `b`, the vectors `b₀` and
`h`, and the event `T`. -/
structure ListEventData (d : ℕ) where
  /-- The selection of harmonic coordinates. -/
  Ψ : Config d → Site d → Space d
  /-- The start of the list. -/
  o' : Site d
  /-- The set of the conditioning. -/
  A' : Finset (Site d)
  /-- The radius. -/
  R : ℝ
  /-- The selected centers. -/
  Z : Finset (Site d)
  /-- The vectors `b_z`. -/
  b : Site d → Space d
  /-- The reference vector. -/
  b₀ : Space d
  /-- The vector `h`. -/
  h : Space d
  /-- The event. -/
  T : Set (Config d)

/-- There is a set `Z` as excluded by Proposition 3.6 at scale `n`: at least `α R^d` centers in the
ball `B_{R ρ}(R X₀)`, with local Haar probability of `B_z(η/2)` at most `q`, vectors
`b_z ∈ ζ m ℤ^d` satisfying the bounds (3.4), and `r_z(b_z) ∈ B_z(η)`. -/
def TestViolation (κ : ℝ) (A : ℕ) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ)
    (t lam α ζ η C q : ℝ) (m : ℕ) (cstar : ℝ) (ω : Config d) (Φ : Site d → Space d) (n : ℕ) :
    Prop :=
  ∃ (Z : Finset (Site d)) (b : Site d → Space d),
    α * scale d n ^ d ≤ Z.card ∧ ∀ z ∈ Z,
      z ∈ infiniteCluster ω ∧
      dist (toEuclidean z) (scale d n • X₀) + torsionRadius d A * m ≤ scale d n * ρ ∧
      localHaar ω z m A (testEvent ω z m lam (η / 2)) ≤ ENNReal.ofReal q ∧
      (∃ k : Site d, b z = (ζ * m) • toEuclidean k) ∧
      ‖b z‖ ≤ C * scale d n ∧
      (∀ y ∈ Z, ‖b z - b y‖ ≤ C * (dist (toEuclidean z) (toEuclidean y) + m)) ∧
      cstar * scale d n ≤ ‖testSlope κ X₀ ρ P t (scale d n) z (b z)‖ ∧
      testPhase ω (tangentSolution ω X₀ ρ P t (scale d n)) Φ t A m z (b z) ∈
        testEvent ω z m lam η

/-- **The sets of Proposition 3.6 lie in few events.** For every `q > 0` and large `m` there are, at
each scale `n`, at most `C R^{2d} e^{C₃ N} D^{0.02}` measurable events `T_{n,k}`, each listing
between `c₁ N` and `N` centers and carrying Fourier majorants with constant terms at most `2q`,
such that almost surely, under regularity at scale `D`, every set `Z` as in `TestViolation` at
large scales `n` puts `ω` in one of them. -/
def ListCatch (d : ℕ) (p : unitInterval) (a : ℝ) (Reg : ℕ → Site d → Set (Config d)) (B : ℕ)
    (κ : ℝ) (A : ℕ) : Prop :=
  ∀ (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ), 0 < ρ → IsHarmonicQuadratic P →
  ∀ (t lam α ζ η C : ℝ), 0 < α → 0 < ζ → 0 < η → 0 < C →
  ∃ (γ δ c₁ C₃ Ccnt : ℝ), 0 < γ ∧ 0 < δ ∧ 0 < c₁ ∧
  ∀ q : ℝ, 0 < q → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
  ∃ (J Cst : ℝ) (s₀ : ℕ), 1 ≤ J ∧ 1 ≤ s₀ ∧ ∀ cstar : ℝ, 0 < cstar →
  ∃ (c : ℝ) (K : ℕ → ℕ) (L : ℕ → ℕ → ListEventData d), 0 < c ∧
    (∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ Ccnt * scale d n ^ (2 * d) *
      Real.exp (C₃ * listLength (scale d n) s₀) * (listScale (scale d n) s₀ : ℝ) ^ (0.02 : ℝ)) ∧
    (∀ n k, k < K n → MeasurableSet (L n k).T ∧
      c₁ * listLength (scale d n) s₀ ≤ (L n k).Z.card ∧
      (L n k).Z.card ≤ listLength (scale d n) s₀ ∧
      ∀ ω₀ ∈ (L n k).T, ∃ M : ListMajorant d,
        IsListMajorant p a Reg B (L n k).Ψ X₀ ρ P t Cst c γ δ (listScale (scale d n) s₀)
          (L n k).o' (L n k).A' (L n k).R (L n k).Z (L n k).b (L n k).b₀ (L n k).h q J
          (L n k).T M ω₀) ∧
    ∀ᵐ ω ∂percolation d p,
      (∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ o' ∈ siteCubeAt 0 ⌈c * scale d n⌉₊,
        ω ∈ Reg (listScale (scale d n) s₀) o') →
      ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ →
        ∀ᶠ n : ℕ in atTop, TestViolation κ A X₀ ρ P t lam α ζ η C q m cstar ω Φ n →
          ∃ k < K n, ω ∈ (L n k).T

/-! ### Proposition 3.6 -/

/-- **`PropTest` from the cancellation estimate, regularity and `ListCatch`.** The events have
probabilities summing to at most `n^{-2}`, and we conclude by the Borel–Cantelli lemma. -/
theorem prop_test_of_listCatch (hd : 1 ≤ d) {p : unitInterval} {κ : ℝ} {A : ℕ} {a : ℝ}
    {Reg : ℕ → Site d → Set (Config d)} {B : ℕ} (hcancel : CancelFiniteInput d p a Reg B)
    (hreg : RegularityInput d p Reg) (hcatch : ListCatch d p a Reg B κ A) :
    PropTest d p κ A := by
  intro X₀ ρ P hρ hP t lam α ζ η C hα hζ hη hC
  obtain ⟨γ, δ, c₁, C₃, Ccnt, hγ, hδ, hc₁, hrest⟩ :=
    hcatch X₀ ρ P hρ hP t lam α ζ η C hα hζ hη hC
  obtain ⟨q₀, hq₀, hq₀'⟩ := exists_q₀_listBound d hc₁ C₃
  refine ⟨q₀, hq₀, fun q hq hqq₀ => ?_⟩
  obtain ⟨hq1, hqC⟩ := hq₀' q hq hqq₀
  obtain ⟨m₀, hm₀⟩ := hrest q hq
  refine ⟨m₀, fun m hm cstar hcstar => ?_⟩
  obtain ⟨J, Cst, s₀, hJ, hs₀, hcs⟩ := hm₀ m hm
  obtain ⟨c, K, L, hc, hK, hL, hae⟩ := hcs cstar hcstar
  obtain ⟨D₀, hD₀⟩ := list_event_prob_le hcancel t hρ hP Cst c γ δ hc hγ hδ
  have hbound : ∀ᶠ n : ℕ in atTop, ∑ k ∈ range (K n), (percolation d p).real (L n k).T ≤
      ((n : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hK, eventually_le_listScale_scale hd hs₀ D₀,
      eventually_listBound_le d s₀ hd hs₀ (Ccnt := Ccnt) hq hJ hqC] with n hKn hDn hnum
    set N := listLength (scale d n) s₀
    set D := listScale (scale d n) s₀
    set ε := Real.exp (-(D : ℝ) ^ (0.1 : ℝ))
    have hε : 0 ≤ ε := (Real.exp_pos _).le
    have hev : ∀ k ∈ range (K n), (percolation d p).real (L n k).T ≤
        (2 * q) ^ (c₁ * N) + J ^ N * ε := by
      intro k hk
      obtain ⟨hTm, hZ₁, hZ₂, hmaj⟩ := hL n k (mem_range.1 hk)
      refine (hD₀ D hDn (L n k).Ψ (L n k).o' (L n k).A' (L n k).R (L n k).Z (L n k).b
        (L n k).b₀ (L n k).h q J (L n k).T hTm hq.le (by linarith) hmaj).trans ?_
      exact listBound_le_of_card hq hq1 hJ hZ₁ hZ₂ ε hε
    have hnn : 0 ≤ (2 * q) ^ (c₁ * N) + J ^ N * ε := by positivity
    calc ∑ k ∈ range (K n), (percolation d p).real (L n k).T
        ≤ ∑ _k ∈ range (K n), ((2 * q) ^ (c₁ * N) + J ^ N * ε) := Finset.sum_le_sum hev
      _ = (K n : ℝ) * ((2 * q) ^ (c₁ * N) + J ^ N * ε) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
      _ ≤ Ccnt * scale d n ^ (2 * d) * Real.exp (C₃ * N) * (D : ℝ) ^ (0.02 : ℝ) *
            ((2 * q) ^ (c₁ * N) + J ^ N * ε) := mul_le_mul_of_nonneg_right hKn hnn
      _ ≤ ((n : ℝ) ^ 2)⁻¹ := hnum
  have hregae : ∀ᵐ ω ∂percolation d p, ∀ c : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ o' ∈ siteCubeAt 0 ⌈c * scale d n⌉₊, ω ∈ Reg (listScale (scale d n) s₀) o' :=
    ae_all_iff.2 fun c => ae_eventually_regular hd hreg hs₀ c
  filter_upwards [hae, hregae, ae_eventually_forall_notMem (fun n => range (K n))
    (fun n k => (L n k).T) hbound] with ω hω hωreg hBC Φ hΦ
  filter_upwards [hω hωreg Φ hΦ, hBC] with n hn hn' hviol
  obtain ⟨k, hk, hωk⟩ := hn hviol
  exact hn' k (mem_range.2 hk) hωk

/-- **`PropTest` from its inputs.** Let `d ≥ 2`. Assume the cancellation estimate, the failure
bounds for marked sites, regularity and `RowProperty`, a form of Propositions 3.4 and 3.5. If these
imply `ListCatch`, then `PropTest` holds. -/
theorem prop_test_of_inputs (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} {A K : ℕ}
    {E : ℕ → Set (Config d)} {Reg : ℕ → Site d → Set (Config d)} {B : ℕ}
    (hcancel : CancelFiniteInput d p (homogenizedConductivity d p κ) Reg B)
    (hprotect : ProtectFailureInput d p A K E ⟨1, by omega⟩)
    (hreg : RegularityInput d p Reg) (hrow : RowProperty d p A K E)
    (hcatch : ProtectFailureInput d p A K E ⟨1, by omega⟩ → RegularityInput d p Reg →
      RowProperty d p A K E → ListCatch d p (homogenizedConductivity d p κ) Reg B κ A) :
    PropTest d p κ A :=
  prop_test_of_listCatch (by omega) hcancel hreg (hcatch hprotect hreg hrow)

end SandpileBall
