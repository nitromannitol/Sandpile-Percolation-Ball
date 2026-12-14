import SandpilePercolationBall.Percolation.RegularTileTest
import SandpilePercolationBall.Percolation.RegularTileTail
import SandpilePercolationBall.Percolation.SparseFailures

/-!
# Regular tiles: failure probability of the tile tests

Under the good-cube estimate, the density estimate of Dario and Gu, for `p < 1`, and given random
Green scales `M(y)` with stretched exponential tails such that almost surely every configuration
has a normalized Green function and all of them satisfy `(dg)` beyond `max (M(y), 1)`, the tile
test at scale `s ≥ 1` fails with probability at most `C exp(-s^c / C)`, uniformly in the center.

## Proof

The actual configuration is a completion of its own pattern. It is a good completion unless it
lies in a null set (the almost sure Green property and the almost sure pre-goodness of large
cubes) or, at one of the `(4 s^B + 1)^d` sites `y` of the cube `Q_{2 s^B}(c)`, `M(y) ≥ s^μ`, the
connectivity threshold is at least `s^μ`, or the density estimate fails at some scale `t ≥ s^μ`.
Each of these has a stretched exponential tail in `s^μ` (`measure_not_goodCompletion_le`). The
pattern test then fails with probability at most the probability of `Gᶜ` plus that of a finite
cluster reaching distance `2 s^B` (`exists_measure_localLabel_notMem_le`); single deletions cost
the polynomial factor `1 + d (8 s^B + 1)^d / (1 - p)`, and the agreement of labels fails with
probability at most the same finite cluster bound. The resulting bound is a polynomial in `s`
times a sum of stretched exponentials, which has a stretched exponential bound.

## Main statements

* `measure_not_goodCompletion_le`: the outer probability that `ω` is not a good completion.
* `exists_measureReal_not_tileTest_le`: the failure probability of the tile tests.
* `exists_isSparseFailureFamily_tileTest`: the failures of the tile tests at the scales `2^j l`
  on the tiles of side `l` and centers `l • τ` form a sparse failure family.
-/

open MeasureTheory Filter Finset
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ} {p : unitInterval}

private lemma card_boxFinsetAt_tile (z : Site d) (r : ℕ) :
    #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- **Good completions are typical.** Suppose that almost surely a normalized Green function
exists, every normalized Green function satisfies `(dg)` beyond `max (M(y), 1)`, and for every
center all large cubes are pre-good. If at every site `y` the outer probabilities of
`s^μ ≤ M(y)`, of `s^μ ≤ T(y)` (connectivity threshold) and of a failure of the density estimate
at some scale `t ≥ s^μ` are at most `q₁, q₂, q₃`, then `ω` fails to be a good completion at scale
`s` about `c` with outer probability at most `(4 s^B + 1)^d (q₁ + q₂ + q₃)`. -/
theorem measure_not_goodCompletion_le {P : TileParams d} {s : ℕ} {c : Site d} {q₁ q₂ q₃ : ℝ}
    (hae : ∀ᵐ ω ∂(percolation d p), ((∃ g, IsNormalizedGreenFunction d P.a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d P.a ω g →
        HasGreenAsymptotics d P.a P.Cg ω g fun y => max (P.M y ω) 1) ∧
      ∀ z, ∀ᶠ N in atTop, IsPreGoodCube ω z N)
    (h₁ : ∀ y, percolation d p {ω | (s : ℝ) ^ P.μ ≤ P.M y ω} ≤ ENNReal.ofReal q₁)
    (h₂ : ∀ y, percolation d p {ω | (s : ℝ) ^ P.μ ≤ (connThreshold ω y : ℝ)} ≤ ENNReal.ofReal q₂)
    (h₃ : ∀ y, percolation d p {ω | ∃ t ≥ (s : ℝ) ^ P.μ, ¬ HasDensityAt ω P.θ 10 P.C₀ y t} ≤
      ENNReal.ofReal q₃) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃) :
    percolation d p {ω | ¬ GoodCompletion P s c ω} ≤
      ENNReal.ofReal ((2 * ((2 * s ^ P.B : ℕ) : ℝ) + 1) ^ d * (q₁ + q₂ + q₃)) := by
  set r := 2 * s ^ P.B with hr
  set N₀ : Set (Config d) := {ω | ¬ (((∃ g, IsNormalizedGreenFunction d P.a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d P.a ω g →
        HasGreenAsymptotics d P.a P.Cg ω g fun y => max (P.M y ω) 1) ∧
      ∀ z, ∀ᶠ N in atTop, IsPreGoodCube ω z N)} with hN₀def
  have hN₀ : percolation d p N₀ = 0 := ae_iff.1 hae
  set E : Site d → Set (Config d) := fun y =>
    {ω | (s : ℝ) ^ P.μ ≤ P.M y ω} ∪ {ω | (s : ℝ) ^ P.μ ≤ (connThreshold ω y : ℝ)} ∪
      {ω | ∃ t ≥ (s : ℝ) ^ P.μ, ¬ HasDensityAt ω P.θ 10 P.C₀ y t} with hE
  have hsub : {ω | ¬ GoodCompletion P s c ω} ⊆ N₀ ∪ ⋃ y ∈ boxFinsetAt c r, E y := by
    intro ω hω
    by_cases h0 : ω ∈ N₀
    · exact Or.inl h0
    · right
      have h0' : ((∃ g, IsNormalizedGreenFunction d P.a ω g) ∧
          ∀ g, IsNormalizedGreenFunction d P.a ω g →
            HasGreenAsymptotics d P.a P.Cg ω g fun y => max (P.M y ω) 1) ∧
          ∀ z, ∀ᶠ N in atTop, IsPreGoodCube ω z N := not_not.1 h0
      have hnot : ¬ ∀ y ∈ latticeCube c r, P.M y ω ≤ (s : ℝ) ^ P.μ ∧
          (connThreshold ω y : ℝ) ≤ (s : ℝ) ^ P.μ ∧
          ∀ t ≥ (s : ℝ) ^ P.μ, HasDensityAt ω P.θ 10 P.C₀ y t :=
        fun hD => hω ⟨h0'.1.1, h0'.1.2, h0'.2, hD⟩
      obtain ⟨y, hy, hfail⟩ := not_forall₂.1 hnot
      refine Set.mem_biUnion (mem_boxFinsetAt.2 hy) ?_
      by_cases hM : P.M y ω ≤ (s : ℝ) ^ P.μ
      · by_cases hC : (connThreshold ω y : ℝ) ≤ (s : ℝ) ^ P.μ
        · exact Or.inr (by_contra fun hD =>
            hfail ⟨hM, hC, fun t ht => by_contra fun hDt => hD ⟨t, ht, hDt⟩⟩)
        · exact Or.inl (Or.inr (not_le.1 hC).le)
      · exact Or.inl (Or.inl (not_le.1 hM).le)
  have hEy : ∀ y, percolation d p (E y) ≤ ENNReal.ofReal (q₁ + q₂ + q₃) := fun y => by
    rw [ENNReal.ofReal_add (by positivity) hq₃, ENNReal.ofReal_add hq₁ hq₂]
    exact (measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (h₁ y) (h₂ y))) (h₃ y))
  have hcard : ENNReal.ofReal ((2 * (r : ℝ) + 1) ^ d * (q₁ + q₂ + q₃)) =
      (#(boxFinsetAt c r) : ℝ≥0∞) * ENNReal.ofReal (q₁ + q₂ + q₃) := by
    rw [ENNReal.ofReal_mul (by positivity), card_boxFinsetAt_tile,
      show (2 * (r : ℝ) + 1) ^ d = (((2 * r + 1) ^ d : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
  calc percolation d p {ω | ¬ GoodCompletion P s c ω}
      ≤ percolation d p N₀ + percolation d p (⋃ y ∈ boxFinsetAt c r, E y) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑ y ∈ boxFinsetAt c r, percolation d p (E y) := by
        rw [hN₀, zero_add]
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ boxFinsetAt c r, ENNReal.ofReal (q₁ + q₂ + q₃) := sum_le_sum fun y _ => hEy y
    _ = ENNReal.ofReal ((2 * (r : ℝ) + 1) ^ d * (q₁ + q₂ + q₃)) := by
        rw [sum_const, nsmul_eq_mul, hcard]

/-- **Failure probability of the tile tests.** Let `d ≥ 2`, assume the good-cube estimate, the
density estimate of Dario and Gu and `p < 1`. Let the parameters have `B ≥ 1`, `μ > 0`,
`θ = θ(p)` and `C₀` at least the density constant for the radius `10`. Suppose that the Green
scales satisfy `ℙ(M(y) ≥ R) ≤ C_M exp(-R^{c_M} / C_M)` and that almost surely a normalized Green
function exists and every normalized Green function satisfies `(dg)` with constant `C_g` beyond
`max (M(y), 1)`. Then there are `C, c > 0` such that for every scale `s ≥ 1` and every center
`z`, the tile test fails with probability at most `C exp(-s^c / C)`. -/
theorem exists_measureReal_not_tileTest_le (hd : 2 ≤ d) (hp : GoodCubeEstimate d p)
    (hp₁ : (p : ℝ) < 1) (hdens : ClusterDensityEstimate d p) {P : TileParams d} (hB : 1 ≤ P.B)
    (hμ : 0 < P.μ) (hθ : P.θ = percolationProbability d p)
    (hC₀ : densityConstant d 10 ≤ P.C₀) {CM cM : ℝ} (hCM : 0 < CM) (hcM : 0 < cM)
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ P.M y ω} ≤ CM * Real.exp (-(R ^ cM) / CM))
    (hae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d P.a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d P.a ω g →
        HasGreenAsymptotics d P.a P.Cg ω g fun y => max (P.M y ω) 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (s : ℕ) (z : Site d), 1 ≤ s →
      (percolation d p).real {ω | ¬ tileTest P s z ω} ≤ C * Real.exp (-((s : ℝ) ^ c) / C) := by
  obtain ⟨A₁, hA₁, hlab⟩ := exists_measure_localLabel_notMem_le hp
  obtain ⟨A₂, hA₂, hconn⟩ := exists_measureReal_le_connThreshold_le hp
  obtain ⟨A₃, c₃, hA₃, hc₃, hden⟩ := measureReal_exists_not_hasDensityAt_le hd hdens 10
  simp only [Nat.cast_ofNat] at hden
  have hae' := hae.and (ae_forall_eventually_isPreGoodCube hp)
  have hp₀ : 0 < 1 - (p : ℝ) := by linarith
  set B := P.B with hBdef
  set μ := P.μ with hμdef
  set K₁ : ℝ := 1 + 9 ^ d * d / (1 - (p : ℝ)) with hK₁
  have hK₁₀ : 0 ≤ K₁ := by positivity
  set q : ℝ → ℝ := fun x => CM * Real.exp (-((x ^ μ) ^ cM) / CM) +
    A₂ * Real.exp (-(x ^ μ) / A₂) + A₃ * Real.exp (-((x ^ μ) ^ c₃) / A₃) with hq
  set t : ℝ → ℝ := fun x => A₁ * Real.exp (-x / A₁) with ht
  set F : ℝ → ℝ := fun x => (K₁ * 5 ^ d + 5 ^ d) * (x ^ (B * d * 2) * (q x + t x)) with hF
  have hFb : StretchedExpBound F :=
    ((((((StretchedExpBound.exp_neg_rpow hCM hcM).comp_rpow hμ).add
      ((StretchedExpBound.exp_neg hA₂).comp_rpow hμ)).add
      ((StretchedExpBound.exp_neg_rpow hA₃ hc₃).comp_rpow hμ)).add
      (StretchedExpBound.exp_neg hA₁)).pow_mul _).const_mul (by positivity)
  obtain ⟨C, c, hC, hc, hFC⟩ := hFb
  refine ⟨C, c, hC, hc, fun s z hs => ?_⟩
  set x : ℝ := (s : ℝ) with hx
  have hx₁ : 1 ≤ x := by rw [hx]; exact_mod_cast hs
  refine le_trans ?_ (hFC x hx₁)
  have hxB : 1 ≤ x ^ B := one_le_pow₀ hx₁
  set Y : ℝ := x ^ (B * d) with hY
  have hY₁ : 1 ≤ Y := one_le_pow₀ hx₁
  have hYB : Y = (x ^ B) ^ d := by rw [hY, pow_mul]
  have hxμ : 1 ≤ x ^ μ := Real.one_le_rpow hx₁ hμ.le
  have hq₀ : 0 ≤ q x := by positivity
  have ht₀ : 0 ≤ t x := by positivity
  -- The good completions.
  set G : Set (Config d) := {ω' | GoodCompletion P s z ω'} with hGdef
  set r := 2 * s ^ B with hr
  set R := 4 * s ^ B with hR
  have hrx : (r : ℝ) = 2 * x ^ B := by rw [hr]; push_cast; rfl
  have hRx : (R : ℝ) = 4 * x ^ B := by rw [hR]; push_cast; rfl
  have hbox : (2 * (r : ℝ) + 1) ^ d ≤ 5 ^ d * Y := by
    rw [hrx, hYB, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hG : percolation d p Gᶜ ≤ ENNReal.ofReal (5 ^ d * Y * q x) := by
    refine (measure_not_goodCompletion_le (c := z) hae'
      (fun y => measure_le_ofReal_of_measureReal_le (hM y _ (by positivity)))
      (fun y => measure_le_ofReal_of_measureReal_le (hconn y _))
      (fun y => (measure_mono ?_).trans (measure_le_ofReal_of_measureReal_le (hden y _ hxμ)))
      (by positivity) (by positivity) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbox hq₀))
    rintro ω ⟨u, hu, hfail⟩
    refine ⟨u, hu, fun hgood => hfail ?_⟩
    rw [hθ]
    exact hgood.mono le_rfl hC₀ (by linarith)
  -- Finite clusters reaching far.
  have hexpR : A₁ * Real.exp (-((R : ℝ) - r) / A₁) ≤ t x := by
    have hxx : x ≤ x ^ B := le_self_pow₀ hx₁ (by omega)
    have h₁ : -((R : ℝ) - r) / A₁ ≤ -x / A₁ := by
      rw [hrx, hRx]
      exact div_le_div_of_nonneg_right (by linarith) hA₁.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h₁) hA₁.le
  have hL : percolation d p {ω | ∃ y ∈ latticeCube z r, localLabel ω z R y ∧
      y ∉ infiniteCluster ω} ≤ ENNReal.ofReal (5 ^ d * Y * t x) :=
    (hlab z r R).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hbox hexpR (by positivity) (by positivity)))
  -- The pattern test, with and without deletions.
  have hpT : percolation d p {ω | ¬ patternTest G z r R ω} ≤
      ENNReal.ofReal (5 ^ d * Y * (q x + t x)) := by
    refine (measure_not_patternTest_le p G z r R).trans ((add_le_add hG hL).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hfac : (1 + ((2 * R + 1) ^ d * d : ℕ) * (ENNReal.ofReal (1 - p))⁻¹ : ℝ≥0∞) ≤
      ENNReal.ofReal (K₁ * Y) := by
    rw [← ENNReal.ofReal_inv_of_pos hp₀, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : (((2 * R + 1) ^ d * d : ℕ) : ℝ) ≤ 9 ^ d * Y * d := by
      have h₁ : (2 * (R : ℝ) + 1) ^ d ≤ 9 ^ d * Y := by
        rw [hRx, hYB, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) d
      push_cast
      exact mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg d)
    have h₂ : (((2 * R + 1) ^ d * d : ℕ) : ℝ) * (1 - (p : ℝ))⁻¹ ≤
        9 ^ d * d / (1 - (p : ℝ)) * Y := by
      calc (((2 * R + 1) ^ d * d : ℕ) : ℝ) * (1 - (p : ℝ))⁻¹ ≤ 9 ^ d * Y * d * (1 - (p : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hn (inv_nonneg.2 hp₀.le)
        _ = 9 ^ d * d / (1 - (p : ℝ)) * Y := by ring
    have h₃ : 0 ≤ 9 ^ d * (d : ℝ) / (1 - (p : ℝ)) := by positivity
    rw [hK₁, add_mul, one_mul]
    linarith
  have hdel : percolation d p {ω | ¬ patternTestWithDeletions G z r R ω} ≤
      ENNReal.ofReal (K₁ * Y * (5 ^ d * Y * (q x + t x))) := by
    refine (measure_not_patternTestWithDeletions_le hp₁ G z r R).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' hfac hpT
  -- The agreement of labels.
  have hRR : R ≤ 4 * (2 * s) ^ B := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)
  have hla : percolation d p {ω | ¬ labelsAgree z r R (4 * (2 * s) ^ B) ω} ≤
      ENNReal.ofReal (5 ^ d * Y * t x) :=
    (measure_not_labelsAgree_le p z r hRR).trans hL
  -- Assembling.
  have hsub : {ω | ¬ tileTest P s z ω} ⊆ {ω | ¬ patternTestWithDeletions G z r R ω} ∪
      {ω | ¬ labelsAgree z r R (4 * (2 * s) ^ B) ω} := fun ω hω => by
    simp only [tileTest, Set.mem_ofPred_eq, not_and_or] at hω
    exact hω
  have htot : percolation d p {ω | ¬ tileTest P s z ω} ≤ ENNReal.ofReal (F x) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add hdel hla).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : 5 ^ d * Y * t x ≤ 5 ^ d * (Y * Y * (q x + t x)) :=
      calc 5 ^ d * Y * t x ≤ 5 ^ d * Y * (q x + t x) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hq₀) (by positivity)
        _ ≤ 5 ^ d * Y * (q x + t x) * Y := le_mul_of_one_le_right (by positivity) hY₁
        _ = 5 ^ d * (Y * Y * (q x + t x)) := by ring
    have hYY : x ^ (B * d * 2) = Y * Y := by rw [hY, pow_mul, sq]
    simp only [hF, hYY]
    linarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

/-- **The tile tests form a sparse failure family.** Under the hypotheses of
`exists_measureReal_not_tileTest_le`, the failures of the tile tests at the scales `2^j l` on the
tiles of side `l` and centers `l • τ` are measurable, have probability at most
`C exp(-(2^j l)^c / C)` and are determined by the bonds within sup-distance `C (2^j l)^C` of the
center, for some `C ≥ 1` and `c > 0`. -/
theorem exists_isSparseFailureFamily_tileTest (hd : 2 ≤ d) (hp : GoodCubeEstimate d p)
    (hp₁ : (p : ℝ) < 1) (hdens : ClusterDensityEstimate d p) {P : TileParams d} (hB : 1 ≤ P.B)
    (hμ : 0 < P.μ) (hθ : P.θ = percolationProbability d p)
    (hC₀ : densityConstant d 10 ≤ P.C₀) {CM cM : ℝ} (hCM : 0 < CM) (hcM : 0 < cM)
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ P.M y ω} ≤ CM * Real.exp (-(R ^ cM) / CM))
    (hae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d P.a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d P.a ω g →
        HasGreenAsymptotics d P.a P.Cg ω g fun y => max (P.M y ω) 1) :
    ∃ C c : ℝ, IsSparseFailureFamily p
      (fun l j τ => {ω | ¬ tileTest P (2 ^ j * l) (l • τ) ω}) C c := by
  obtain ⟨C, c, hC, hc, hbound⟩ := exists_measureReal_not_tileTest_le hd hp hp₁ hdens hB hμ hθ
    hC₀ hCM hcM hM hae
  set C' : ℝ := max (max C 1) (max (4 * 2 ^ P.B) P.B) with hC'
  have hCC' : C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hC'1 : 1 ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  have hC'4 : 4 * 2 ^ P.B ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC'B : (P.B : ℝ) ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C', c, ⟨hC'1, hc, fun l j τ _ => (measurableSet_tileTest _ _ _).compl,
    fun l j τ hl => ?_, fun l j τ hl => ?_⟩⟩
  · have hs : 1 ≤ 2 ^ j * l := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hs' : (1 : ℝ) ≤ ((2 ^ j * l : ℕ) : ℝ) := by exact_mod_cast hs
    exact (hbound _ _ hs).trans (mul_le_mul hCC' (exp_neg_rpow_div_le hC hCC' le_rfl hs')
      (Real.exp_pos _).le (by linarith))
  · set S : ℝ := ((2 ^ j * l : ℕ) : ℝ) with hS
    have hS₁ : 1 ≤ S := by
      rw [hS]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    have hrad : ((4 * (2 * (2 ^ j * l)) ^ P.B : ℕ) : ℝ) ≤ C' * S ^ C' := by
      have h₁ : ((4 * (2 * (2 ^ j * l)) ^ P.B : ℕ) : ℝ) = 4 * 2 ^ P.B * S ^ (P.B : ℝ) := by
        rw [hS, Real.rpow_natCast]
        push_cast
        ring
      have h₂ : S ^ (P.B : ℝ) ≤ S ^ C' := Real.rpow_le_rpow_of_exponent_le hS₁ hC'B
      rw [h₁]
      exact mul_le_mul hC'4 h₂ (Real.rpow_nonneg (by linarith) _) (by linarith)
    intro ω ω' h
    have := dependsOn_tileTest P (2 ^ j * l) (l • τ) fun b hb => h b (bondsNear_mono hrad hb)
    simp only [Set.mem_ofPred_eq, this]

end SandpileBall
