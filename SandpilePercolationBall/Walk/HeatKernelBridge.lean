import SandpilePercolationBall.Percolation.GoodCubeBridge
import SandpilePercolationBall.Walk.Diffusivity
import SandpilePercolationBall.Walk.LocalLimitGaussian
import Rigidity.Proofs.Green.BondHeat
import Rigidity.Proofs.Green.GreenTimeIntegralThree
import Rigidity.Proofs.Partition.Uniqueness

/-!
# The heat kernel of the walk in the encoding of Lattice-Probability

The vendored heat kernel `Rigidity.Green.openHeatD ω' t x y` is the heat kernel of the walk with
rate one along each open bond of a configuration `ω'` of Lattice-Probability. It is the Poisson
average `∑ₙ e^{-2dt} (2dt)ⁿ / n! · Qⁿ(x, y)` of the powers of the lazy kernel `Q`, with
`Q(x, z) = 1/(2d)` for each open neighbour `z` and `Q(x, x) = 1 - deg x / (2d)`. The lazy step
`f ↦ f - L f / (2d)` of `heatSemigroup` is the same kernel, so on bounded functions
`exp(-tL) f (x) = ∑_y p_t(x, y) f(y)` with `p_t = openHeatD (toLatticeConfig ω) t`
(`heatSemigroup_eq_tsum_openHeatD`).

The file also transfers the other objects of the vendored statement of Theorem 1 of Dario and
Gu: almost sure uniqueness of the infinite open component, the identification of its support with
`infiniteCluster`, the displacement `edzD x 0` and the Gaussian kernel `gaussianHeatD`.

## Main statements

* `sum_neighborFinset_latticeOpenGraph`: sums over the open neighbours, bond by bond.
* `lazyStep_eq_neighborFinset`: the lazy step through the open neighbours.
* `iterate_lazyStep_eq_tsum_lazyPow`: the iterates of the lazy step are given by `lazyPow`.
* `heatSemigroup_eq_tsum_openHeatD`: the heat semigroup is given by `openHeatD`.
* `ae_percolation_of_ae_latticeBondLaw`: almost sure statements transfer to `percolation`.
* `ae_hasUniqueInfiniteOpenComponent_toLatticeConfig`,
  `uniqueInfiniteComponent_supp_toLatticeConfig`: the unique infinite open component.
* `edzD_zero_right`, `gaussianHeatD_eq_gaussianKernel`: the displacement and the Gaussian kernel.
* `openHeatD_symm`, `openHeatD_toLatticeConfig_eq_zero`: symmetry of the heat kernel, and its
  vanishing between different open clusters.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Open neighbours -/

/-- A sum over the open neighbours of `x` in the transported configuration is a sum over the open
bonds at `x`: the bond `(x, i)` contributes the neighbour `x + eᵢ` and the bond `(x - eᵢ, i)`
contributes `x - eᵢ`. -/
theorem sum_neighborFinset_latticeOpenGraph {M : Type*} [AddCommMonoid M] (ω : Config d)
    (x : Site d) (g : Site d → M) :
    ∑ z ∈ (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).neighborFinset x, g z =
      ∑ i : Fin d, ((if ω (x, i) then g (x + unitVec i) else 0) +
        (if ω (x - unitVec i, i) then g (x - unitVec i) else 0)) := by
  classical
  set nb : Fin d × Bool → Site d := fun ib => if ib.2 then x + unitVec ib.1 else x - unitVec ib.1
  set S : Finset (Fin d × Bool) :=
    Finset.univ.filter fun ib => (if ib.2 then ω (x, ib.1) else ω (x - unitVec ib.1, ib.1)) = true
  have hinj : Set.InjOn nb S := by
    rintro ⟨i, b⟩ - ⟨j, c⟩ - h
    have hi := congrFun h i
    cases b <;> cases c <;>
      simp only [nb, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.sub_apply, unitVec,
        Pi.single_apply] at hi <;>
      split_ifs at hi with hij <;> first | omega | rw [hij]
  have himage : S.image nb =
      (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).neighborFinset x := by
    ext z
    rw [Finset.mem_image, SimpleGraph.mem_neighborFinset, latticeOpenGraph_adj_toLatticeConfig_iff]
    constructor
    · rintro ⟨⟨i, b⟩, hS, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hS
        exact ⟨i, Or.inr ⟨(sub_add_cancel x (unitVec i)).symm, hS⟩⟩
      · simp only [↓reduceIte] at hS
        exact ⟨i, Or.inl ⟨rfl, hS⟩⟩
    · rintro ⟨i, ⟨hz, ho⟩ | ⟨hx, ho⟩⟩
      · refine ⟨(i, true), ?_, ?_⟩
        · simpa [S] using ho
        · simp [nb, hz]
      · have hz : z = x - unitVec i := eq_sub_of_add_eq hx.symm
        subst hz
        refine ⟨(i, false), ?_, ?_⟩
        · simpa [S] using ho
        · simp [nb]
  rw [← himage, Finset.sum_image hinj, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [nb]

/-- The lazy step through the open neighbours:
`P f (x) = (1 - deg x / (2d)) f(x) + (1 / (2d)) ∑_{z ∼ x} f(z)`. -/
theorem lazyStep_eq_neighborFinset (ω : Config d) (f : Site d → ℂ) (x : Site d) :
    lazyStep ω f x =
      (1 - ((LatticeProb.Percolation.openGraph (toLatticeConfig ω)).degree x : ℂ) / (2 * d)) *
          f x +
        1 / (2 * d) *
          ∑ z ∈ (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).neighborFinset x,
            f z := by
  have hL : laplacian ω f x =
      ∑ z ∈ (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).neighborFinset x,
        (f x - f z) := by
    rw [sum_neighborFinset_latticeOpenGraph, laplacian]
  rw [lazyStep, hL, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

/-! ### The heat semigroup -/

/-- Against a bounded function, each row of `Qⁿ` gives a summable series. -/
lemma summable_lazyPow_mul_of_norm_le [NeZero d] (ω : Config d) {f : Site d → ℂ} {B : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ B) (n : ℕ) (x : Site d) :
    Summable fun y => (Rigidity.Green.lazyPow
      (LatticeProb.Percolation.openGraph (toLatticeConfig ω)) (2 * d) n x y : ℂ) * f y := by
  have hD : 0 < 2 * d := Rigidity.Green.two_mul_dim_pos
  have hdeg := LatticeProb.Percolation.openGraph_degree_le (toLatticeConfig ω)
  have h0 := fun y => (Rigidity.Green.lazyPow_mem_Icc hD hdeg n x y).1
  refine ((Rigidity.Green.hasSum_lazyPow_of_degree_le hD hdeg n x).summable.mul_right
    B).of_norm_bounded fun y => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
  exact mul_le_mul_of_nonneg_left (hf y) (h0 y)

/-- The iterates of the lazy step are given by the powers of the lazy kernel:
`Pᵏ f (x) = ∑_y Qᵏ(x, y) f(y)` for bounded `f`. -/
theorem iterate_lazyStep_eq_tsum_lazyPow [NeZero d] (ω : Config d) {f : Site d → ℂ} {B : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ B) (k : ℕ) (x : Site d) :
    (lazyStep ω)^[k] f x =
      ∑' y, (Rigidity.Green.lazyPow (LatticeProb.Percolation.openGraph (toLatticeConfig ω))
        (2 * d) k x y : ℂ) * f y := by
  induction k generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, tsum_eq_single x fun y hy => by
      simp [Rigidity.Green.lazyPow_zero, Ne.symm hy]]
    simp [Rigidity.Green.lazyPow_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', lazyStep_eq_neighborFinset]
    simp only [ih]
    symm
    calc ∑' y, (Rigidity.Green.lazyPow (LatticeProb.Percolation.openGraph (toLatticeConfig ω))
          (2 * d) (k + 1) x y : ℂ) * f y
        = ∑' y, ((1 - ((LatticeProb.Percolation.openGraph (toLatticeConfig ω)).degree x : ℂ) /
            (2 * d)) * ((Rigidity.Green.lazyPow
              (LatticeProb.Percolation.openGraph (toLatticeConfig ω)) (2 * d) k x y : ℂ) * f y) +
          1 / (2 * d) *
            ∑ z ∈ (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).neighborFinset x,
              (Rigidity.Green.lazyPow (LatticeProb.Percolation.openGraph (toLatticeConfig ω))
                (2 * d) k z y : ℂ) * f y) := by
          refine tsum_congr fun y => ?_
          rw [Rigidity.Green.lazyPow_succ]
          push_cast
          simp only [add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = _ := by
          rw [Summable.tsum_add ((summable_lazyPow_mul_of_norm_le ω hf k x).mul_left _)
              ((summable_sum fun z _ => summable_lazyPow_mul_of_norm_le ω hf k z).mul_left _),
            tsum_mul_left, tsum_mul_left,
            Summable.tsum_finsetSum fun z _ => summable_lazyPow_mul_of_norm_le ω hf k z]

/-- The Poisson weights of `heatSemigroup` are those of `vsrwHeat` with clock `2d`. -/
lemma poissonWeight_two_mul (t : ℝ) (k : ℕ) :
    Rigidity.Green.poissonWeight (2 * d) t k =
      Real.exp (-(2 * d * t)) * (2 * d * t) ^ k / k.factorial := by
  simp only [Rigidity.Green.poissonWeight, Nat.cast_mul, Nat.cast_ofNat, neg_mul]

/-- **The heat semigroup is given by the vendored heat kernel.** For bounded `f` and `t ≥ 0`,
`exp(-tL) f (x) = ∑_y p_t(x, y) f(y)`, where `p_t = openHeatD (toLatticeConfig ω) t` is the
heat kernel of the walk with rate one along each open bond. -/
theorem heatSemigroup_eq_tsum_openHeatD [NeZero d] (ω : Config d) {t : ℝ} (ht : 0 ≤ t)
    {f : Site d → ℂ} (hf : ∃ B, ∀ y, ‖f y‖ ≤ B) (x : Site d) :
    heatSemigroup ω t f x =
      ∑' y, (Rigidity.Green.openHeatD (toLatticeConfig ω) t x y : ℂ) * f y := by
  obtain ⟨B, hB⟩ := hf
  have hD : 0 < 2 * d := Rigidity.Green.two_mul_dim_pos
  have hdeg := LatticeProb.Percolation.openGraph_degree_le (toLatticeConfig ω)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hw0 : ∀ n, 0 ≤ Rigidity.Green.poissonWeight (2 * d) t n :=
    Rigidity.Green.poissonWeight_nonneg ht
  have hQ := fun n y => Rigidity.Green.lazyPow_mem_Icc hD hdeg n x y
  have hrow := fun n => Rigidity.Green.hasSum_lazyPow_of_degree_le hD hdeg n x
  have hrow' : ∀ n, ∑' y, Rigidity.Green.lazyPow
      (LatticeProb.Percolation.openGraph (toLatticeConfig ω)) (2 * d) n x y = 1 :=
    fun n => (hrow n).tsum_eq
  have hbound : Summable fun q : ℕ × Site d => Rigidity.Green.poissonWeight (2 * d) t q.1 *
      Rigidity.Green.lazyPow (LatticeProb.Percolation.openGraph (toLatticeConfig ω)) (2 * d)
        q.1 x q.2 * B := by
    refine (summable_prod_of_nonneg ?_).2 ⟨fun n => ?_, ?_⟩
    · exact fun q => mul_nonneg (mul_nonneg (hw0 q.1) (hQ q.1 q.2).1) hB0
    · dsimp only
      exact ((hrow n).summable.mul_left _).mul_right B
    · simp only [tsum_mul_right, tsum_mul_left, hrow', mul_one]
      exact (Rigidity.Green.hasSum_poissonWeight t).summable.mul_right B
  have hF : Summable (Function.uncurry fun n y =>
      ((Rigidity.Green.poissonWeight (2 * d) t n *
        Rigidity.Green.lazyPow (LatticeProb.Percolation.openGraph (toLatticeConfig ω)) (2 * d)
          n x y : ℝ) : ℂ) * f y) := by
    refine hbound.of_norm_bounded fun q => ?_
    rw [Function.uncurry_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hw0 _) (hQ _ _).1)]
    exact mul_le_mul_of_nonneg_left (hB _) (mul_nonneg (hw0 _) (hQ _ _).1)
  rw [heatSemigroup]
  calc ∑' k : ℕ, ((Real.exp (-(2 * d * t)) * (2 * d * t) ^ k / k.factorial : ℝ) : ℂ) *
        (lazyStep ω)^[k] f x
      = ∑' n, ∑' y, ((Rigidity.Green.poissonWeight (2 * d) t n *
          Rigidity.Green.lazyPow (LatticeProb.Percolation.openGraph (toLatticeConfig ω)) (2 * d)
            n x y : ℝ) : ℂ) * f y := by
        refine tsum_congr fun n => ?_
        rw [iterate_lazyStep_eq_tsum_lazyPow ω hB, ← tsum_mul_left, ← poissonWeight_two_mul]
        refine tsum_congr fun y => ?_
        push_cast
        ring
    _ = ∑' y, ∑' n, ((Rigidity.Green.poissonWeight (2 * d) t n *
          Rigidity.Green.lazyPow (LatticeProb.Percolation.openGraph (toLatticeConfig ω)) (2 * d)
            n x y : ℝ) : ℂ) * f y := hF.tsum_comm.symm
    _ = _ := by
        refine tsum_congr fun y => ?_
        rw [tsum_mul_right, ← Complex.ofReal_tsum]
        rfl

/-! ### The objects of Theorem 1 of Dario and Gu -/

/-- An almost sure property under the law of Lattice-Probability holds almost surely for the
transported configuration under bond percolation. The property need not be measurable. -/
theorem ae_percolation_of_ae_latticeBondLaw {p : unitInterval}
    {P : LatticeProb.Percolation.Configuration d → Prop}
    (h : ∀ᵐ ω ∂LatticeProb.Percolation.latticeBondLaw d p, P ω) :
    ∀ᵐ ω ∂percolation d p, P (toLatticeConfig ω) := by
  rw [← map_toLatticeConfig_percolation] at h
  exact ae_of_ae_map toLatticeConfig.measurable.aemeasurable h

/-- **Uniqueness of the infinite cluster, transported.** For supercritical bond percolation in
dimension `d ≥ 2`, the transported configuration almost surely has a unique infinite open
component. -/
theorem ae_hasUniqueInfiniteOpenComponent_toLatticeConfig (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) :
    ∀ᵐ ω ∂percolation d p,
      LatticeProb.Percolation.HasUniqueInfiniteOpenComponent (toLatticeConfig ω) := by
  have : NeZero d := ⟨by omega⟩
  exact ae_percolation_of_ae_latticeBondLaw
    (Rigidity.Percolation.ae_hasUniqueInfiniteOpenComponent hd (lpCriticalProbability_lt hpc))

/-- The open component of `x` in the transported configuration is infinite exactly when `x` is in
the infinite cluster. -/
theorem toLatticeConfig_mem_infiniteComponentEvent_iff (ω : Config d) (x : Site d) :
    toLatticeConfig ω ∈ LatticeProb.Percolation.infiniteComponentEvent x ↔
      x ∈ infiniteCluster ω := by
  have hsupp : ((openGraph ω).connectedComponentMk x).supp = cluster ω x := by
    ext y
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm
  simp only [LatticeProb.Percolation.infiniteComponentEvent, Set.mem_ofPred_eq, infiniteCluster]
  rw [latticeOpenGraph_toLatticeConfig, hsupp]

/-- The support of the unique infinite open component of the transported configuration is the
infinite cluster. -/
theorem uniqueInfiniteComponent_supp_toLatticeConfig {ω : Config d}
    (h : LatticeProb.Percolation.HasUniqueInfiniteOpenComponent (toLatticeConfig ω)) :
    (LatticeProb.Percolation.uniqueInfiniteComponent h).supp = infiniteCluster ω := by
  ext x
  rw [LatticeProb.Percolation.mem_uniqueInfiniteComponent_iff,
    toLatticeConfig_mem_infiniteComponentEvent_iff]

/-- The displacement from the origin is the position. -/
lemma edzD_zero_right (x : Site d) : Rigidity.Green.edzD x 0 = toEuclidean x := by
  ext i
  change ((x i : ℤ) : ℝ) - (((0 : Site d) i : ℤ) : ℝ) = (x i : ℝ)
  simp

/-- The vendored Gaussian kernel is `gaussianKernel`. -/
lemma gaussianHeatD_eq_gaussianKernel (σ t : ℝ) (z : Space d) :
    Rigidity.Green.gaussianHeatD d σ t z = gaussianKernel σ t z := rfl

/-- The vendored heat kernel is symmetric. -/
theorem openHeatD_symm [NeZero d] (ω : LatticeProb.Percolation.Configuration d) (t : ℝ)
    (x y : Site d) : Rigidity.Green.openHeatD ω t x y = Rigidity.Green.openHeatD ω t y x :=
  Rigidity.Green.vsrwHeat_symm Rigidity.Green.two_mul_dim_pos
    (LatticeProb.Percolation.openGraph_degree_le ω) t x y

/-- The vendored heat kernel vanishes between sites in different open clusters. -/
theorem openHeatD_toLatticeConfig_eq_zero {ω : Config d} {x y : Site d}
    (h : ¬ (openGraph ω).Reachable x y) (t : ℝ) :
    Rigidity.Green.openHeatD (toLatticeConfig ω) t x y = 0 := by
  rw [← latticeOpenGraph_toLatticeConfig] at h
  exact Rigidity.Green.vsrwHeat_eq_zero_of_not_reachable h t

end SandpileBall
