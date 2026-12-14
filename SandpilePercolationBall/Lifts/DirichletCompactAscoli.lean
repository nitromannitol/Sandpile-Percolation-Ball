import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# An asymptotic Arzelà–Ascoli theorem on a compact set

Let `K` be a compact subset of a pseudometric space. We prove two compactness statements for
sequences of real functions which are uniformly bounded and equicontinuous on `K` only
*asymptotically*: for every `ε > 0` there is `δ > 0` such that, for all large indices `k`, the
`k`-th function oscillates by at most `ε` between any two points of `K` at distance less than
`δ`. Exact equicontinuity is not assumed, so that the statements apply to functions which are
regular only down to a scale that tends to zero, such as rescaled functions on a lattice.

The first statement concerns functions `w k : α → ℝ`. A subsequence converges uniformly on `K`
to a function which is uniformly continuous on `K`. The proof follows the classical one: `K` is
separable, so it contains a sequence `q` with dense range; a diagonal extraction (here obtained
from the sequential compactness of the product of intervals `[-B, B]^ℕ`) makes the values at
every `q n` converge; and the asymptotic equicontinuity, together with a finite `δ`-net of `K`
extracted from the `q n`, upgrades this pointwise convergence to a uniform Cauchy property.

The second statement is a discrete version: the `k`-th function `f k` is defined on a set of
indices `S k`, whose positions `pos k x` lie in `K` and become dense in `K` as `k → ∞`. We
transfer `f k` to a function on `K` by evaluating it at an index whose position is almost
closest to the given point, apply the first statement, and obtain a uniformly continuous limit
`W` on `K` with `f (φ k) x - W (pos (φ k) x) → 0` uniformly in `x ∈ S (φ k)`.

## Main results

* `SandpileBall.exists_subseq_tendstoUniformlyOn_of_eventually_equicontinuous`: a bounded,
  asymptotically equicontinuous sequence of real functions has a subsequence converging
  uniformly on `K` to a uniformly continuous function.
* `SandpileBall.exists_subseq_tendsto_of_eventually_equicontinuous`: the version for functions
  defined on moving sets of indices whose positions become dense in `K`.
-/

open Filter Topology Metric Set

namespace SandpileBall

/-- A nonempty compact set in a pseudometric space contains a sequence whose range is dense
in it. -/
private lemma exists_seq_dense_of_isCompact {α : Type*} [PseudoMetricSpace α] {K : Set α}
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ q : ℕ → α, (∀ n, q n ∈ K) ∧ K ⊆ closure (range q) := by
  obtain ⟨t, htK, htc, hKt⟩ := hK.isSeparable.exists_countable_dense_subset
  obtain ⟨q, rfl⟩ := htc.exists_eq_range (closure_nonempty_iff.1 (hne.mono hKt))
  exact ⟨q, fun n => htK (mem_range_self n), hKt⟩

/-- If the range of `q` is dense in the compact set `K`, then finitely many of the points
`q n` form a `δ`-net of `K`. -/
private lemma exists_finset_dist_lt {α : Type*} [PseudoMetricSpace α] {K : Set α}
    (hK : IsCompact K) {q : ℕ → α} (hq : K ⊆ closure (range q)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset ℕ, ∀ X ∈ K, ∃ n ∈ t, dist X (q n) < δ := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun n => ball (q n) δ) (fun _ => isOpen_ball)
    (fun X hX => by
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.1 (hq hX) δ hδ
      exact mem_iUnion.2 ⟨n, mem_ball.2 hn⟩)
  refine ⟨t, fun X hX => ?_⟩
  obtain ⟨n, hn, hX⟩ := mem_iUnion₂.1 (ht hX)
  exact ⟨n, hn, hX⟩

/-- The asymptotic Arzelà–Ascoli theorem on a compact set, under a bound valid for every
index. -/
private lemma exists_subseq_tendstoUniformlyOn_aux {α : Type*}
    [PseudoMetricSpace α] {K : Set α} (hK : IsCompact K) {w : ℕ → α → ℝ} {B : ℝ}
    (hb : ∀ k, ∀ X ∈ K, |w k X| ≤ B)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ X ∈ K, ∀ Y ∈ K, dist X Y < δ →
      |w k X - w k Y| ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : α → ℝ, UniformContinuousOn W K ∧
      TendstoUniformlyOn (fun k => w (φ k)) W atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, strictMono_id, 0, uniformContinuous_const.uniformContinuousOn,
      tendstoUniformlyOn_empty⟩
  obtain ⟨q, hqK, hKq⟩ := exists_seq_dense_of_isCompact hK hne
  -- Extract a subsequence along which the values at every `q n` converge.
  have hcpt : IsCompact (Set.pi univ fun _ : ℕ => Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun k n => w k (q n))
    fun k n _ => abs_le.1 (hb k (q n) (hqK n))
  have hlim' : ∀ n, Tendsto (fun k => w (φ k) (q n)) atTop (𝓝 (a n)) :=
    fun n => tendsto_pi_nhds.1 hlim n
  have heq' : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ X ∈ K, ∀ Y ∈ K, dist X Y < δ →
      |w (φ k) X - w (φ k) Y| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := heq ε hε
    exact ⟨δ, hδ, hφ.tendsto_atTop.eventually h⟩
  -- The subsequence is uniformly Cauchy on `K`, by comparison with a finite `δ`-net.
  have hcauchy : UniformCauchySeqOn (fun k => w (φ k)) atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := heq' (ε / 4) (by positivity)
    obtain ⟨t, ht⟩ := exists_finset_dist_lt hK hKq hδ
    have hc : ∀ᶠ k in atTop, ∀ n ∈ t, dist (w (φ k) (q n)) (a n) < ε / 4 :=
      (eventually_all_finset t).2 fun n _ => hlim' n (ball_mem_nhds _ (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and hc)
    refine ⟨N, fun m hm l hl X hX => ?_⟩
    obtain ⟨i, hi, hXi⟩ := ht X hX
    have h1 := abs_le.1 ((hN m hm).1 X hX (q i) (hqK i) hXi)
    have h2 := abs_le.1 ((hN l hl).1 X hX (q i) (hqK i) hXi)
    have h3 := abs_lt.1 ((hN m hm).2 i hi)
    have h4 := abs_lt.1 ((hN l hl).2 i hi)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  choose! W hW using fun X (hX : X ∈ K) =>
    cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hX)
  refine ⟨φ, hφ, W, ?_, hcauchy.tendstoUniformlyOn_of_tendsto hW⟩
  -- The limit inherits the modulus of continuity.
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := heq' (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun X hX Y hY hXY => ?_⟩
  have hXY' : Tendsto (fun k => |w (φ k) X - w (φ k) Y|) atTop (𝓝 |W X - W Y|) :=
    ((hW X hX).sub (hW Y hY)).abs
  have : |W X - W Y| ≤ ε / 2 := le_of_tendsto hXY' (h.mono fun k hk => hk X hX Y hY hXY)
  rw [Real.dist_eq]
  linarith

/-- **Asymptotic Arzelà–Ascoli theorem** on a compact set `K` of a pseudometric space. Let
`w k : α → ℝ` be eventually bounded by `B` on `K` and asymptotically equicontinuous on `K`: for
every `ε > 0` there is `δ > 0` such that, for all large `k`, `|w k X - w k Y| ≤ ε` whenever
`X, Y ∈ K` and `dist X Y < δ`. Then a subsequence of `w` converges uniformly on `K` to a function
`W` which is uniformly continuous on `K`. -/
theorem exists_subseq_tendstoUniformlyOn_of_eventually_equicontinuous {α : Type*}
    [PseudoMetricSpace α] {K : Set α} (hK : IsCompact K) {w : ℕ → α → ℝ} {B : ℝ}
    (hb : ∀ᶠ k in atTop, ∀ X ∈ K, |w k X| ≤ B)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ X ∈ K, ∀ Y ∈ K, dist X Y < δ →
      |w k X - w k Y| ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : α → ℝ, UniformContinuousOn W K ∧
      TendstoUniformlyOn (fun k => w (φ k)) W atTop K := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hb
  have htail : Tendsto (fun k => k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  obtain ⟨φ, hφ, W, hW, hconv⟩ := exists_subseq_tendstoUniformlyOn_aux hK
    (w := fun k => w (k + k₀)) (B := B) (fun k => hk₀ _ (Nat.le_add_left k₀ k))
    (fun ε hε => let ⟨δ, hδ, h⟩ := heq ε hε; ⟨δ, hδ, htail.eventually h⟩)
  exact ⟨fun k => φ k + k₀, fun a b hab => Nat.add_lt_add_right (hφ hab) k₀, W, hW, hconv⟩

/-- **Asymptotic Arzelà–Ascoli theorem, discrete version.** Let `K` be a compact set of a
pseudometric space, and for each `k` let `f k` be a real function on a set of indices `S k`,
whose positions `pos k x` eventually lie in `K` and become `δ`-dense in `K` for every `δ > 0`.
Assume that the `f k` are eventually bounded by `B` and asymptotically equicontinuous with
respect to the positions: for every `ε > 0` there is `δ > 0` such that, for all large `k`,
`|f k x - f k y| ≤ ε` whenever `x, y ∈ S k` and `dist (pos k x) (pos k y) < δ`. Then there are a
subsequence `φ` and a function `W` uniformly continuous on `K` such that
`f (φ k) x - W (pos (φ k) x)` tends to zero uniformly in `x ∈ S (φ k)`. -/
theorem exists_subseq_tendsto_of_eventually_equicontinuous {α ι : Type*} [PseudoMetricSpace α]
    {K : Set α} (hK : IsCompact K) {S : ℕ → Set ι} {pos : ℕ → ι → α} {f : ℕ → ι → ℝ} {B : ℝ}
    (hpos : ∀ᶠ k in atTop, ∀ x ∈ S k, pos k x ∈ K)
    (hdense : ∀ δ > 0, ∀ᶠ k in atTop, ∀ X ∈ K, ∃ x ∈ S k, dist (pos k x) X < δ)
    (hb : ∀ᶠ k in atTop, ∀ x ∈ S k, |f k x| ≤ B)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ x ∈ S k, ∀ y ∈ S k,
      dist (pos k x) (pos k y) < δ → |f k x - f k y| ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : α → ℝ, UniformContinuousOn W K ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ S (φ k), |f (φ k) x - W (pos (φ k) x)| ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨id, strictMono_id, 0, uniformContinuous_const.uniformContinuousOn,
      fun _ _ => Eventually.of_forall fun _ x _ => isEmptyElim x⟩
  -- For each point `X`, an index of `S k` whose position is almost closest to `X`.
  have hchoice : ∀ (k : ℕ) (X : α), ∃ x : ι, (S k).Nonempty → x ∈ S k ∧
      dist (pos k x) X < infDist X (pos k '' S k) + 1 / (k + 1) := by
    intro k X
    by_cases hS : (S k).Nonempty
    · have hlt : infDist X (pos k '' S k) < infDist X (pos k '' S k) + 1 / (k + 1) :=
        lt_add_of_pos_right _ (by positivity)
      obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := (infDist_lt_iff (hS.image _)).1 hlt
      exact ⟨x, fun _ => ⟨hx, by rwa [dist_comm]⟩⟩
    · exact ⟨i₀, fun h => absurd h hS⟩
  choose n hn using hchoice
  have hnear : ∀ δ > 0, ∀ᶠ k in atTop, ∀ X ∈ K, n k X ∈ S k ∧ dist (pos k (n k X)) X < δ := by
    intro δ hδ
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (half_pos hδ)
    filter_upwards [hdense (δ / 2) (half_pos hδ), eventually_ge_atTop k₁] with k hk hkk X hX
    obtain ⟨x, hx, hxX⟩ := hk X hX
    obtain ⟨hmem, hdist⟩ := hn k X ⟨x, hx⟩
    refine ⟨hmem, ?_⟩
    have h1 : infDist X (pos k '' S k) ≤ dist X (pos k x) :=
      infDist_le_dist_of_mem (mem_image_of_mem _ hx)
    have h2 : (1 : ℝ) / (k + 1) ≤ 1 / (k₁ + 1) := by gcongr
    rw [dist_comm] at hxX
    linarith
  -- Apply the continuous version to `X ↦ f k (n k X)`.
  obtain ⟨φ, hφ, W, hW, hconv⟩ := exists_subseq_tendstoUniformlyOn_of_eventually_equicontinuous
    hK (w := fun k X => f k (n k X)) (B := B)
    (by
      filter_upwards [hb, hnear 1 one_pos] with k hbk hk X hX
      exact hbk _ (hk X hX).1)
    (by
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := heq ε hε
      refine ⟨δ / 3, by positivity, ?_⟩
      filter_upwards [h, hnear (δ / 3) (by positivity)] with k hk hnk X hX Y hY hXY
      obtain ⟨hXm, hXd⟩ := hnk X hX
      obtain ⟨hYm, hYd⟩ := hnk Y hY
      refine hk _ hXm _ hYm ?_
      have := dist_triangle4 (pos k (n k X)) X Y (pos k (n k Y))
      rw [dist_comm Y] at this
      linarith)
  refine ⟨φ, hφ, W, hW, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := heq (ε / 2) (half_pos hε)
  have hφt := hφ.tendsto_atTop
  filter_upwards [hφt.eventually hpos, hφt.eventually h, hφt.eventually (hnear δ hδ),
    Metric.tendstoUniformlyOn_iff.1 hconv (ε / 2) (half_pos hε)] with k hposk hk hnk hck x hx
  have hX := hposk x hx
  obtain ⟨hym, hyd⟩ := hnk _ hX
  have h1 := abs_le.1 (hk _ hym x hx hyd)
  have h2 := abs_lt.1 (by simpa only [Real.dist_eq] using hck _ hX)
  rw [abs_le]
  constructor <;> linarith

end SandpileBall
