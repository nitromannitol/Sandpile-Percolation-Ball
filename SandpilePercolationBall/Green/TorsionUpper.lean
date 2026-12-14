import SandpilePercolationBall.Green.NearSource
import SandpilePercolationBall.Green.PotentialLimitLattice
import SandpilePercolationBall.Sandpile.HarmonicMeasureBall
import SandpilePercolationBall.Sandpile.Torsion
import SandpilePercolationBall.Continuum.NewtonRadial

/-!
# An upper bound for the torsion function of a ball of the infinite cluster

Let `V` be the infinite cluster, let `g` be its Green function normalized at infinity by the
fundamental solution `Γ`, and suppose that `g` satisfies the bound `(dg)` with constant `C`
beyond the thresholds `T` (`HasGreenAsymptotics`). For a site `x` of `V` and `s ≥ 1`, let `u` be
the torsion function of the ball `D = clusterBall ω x s`: `u = 0` off `D` and `L u = 1` on `D`.
If `0 ≤ T ≤ t ≤ s` at the sites of `V` within distance `s + 1` of `x`, then
`u(x) ≤ K (s² + (2t + 3)^d ((1 + t)^d + s))`, with `K` depending only on `d`, `a` and `C`. In
particular `u(x) ≤ K s²` when the thresholds are at most `s^{1/(4d)}`.

The proof represents `u` through the Green function. The Laplacian of `u` is `1` on `D`,
nonpositive on the exit set `E` of `D` and zero elsewhere, and it sums to zero. Hence
`u(x) = ∑_{z ∈ D} g(x, z) + ∑_{y ∈ E} g(x, y) L u(y)` with `∑_{y ∈ E} L u(y) = -|D|`, and a lower
bound `m ≤ g(x, y)` on `E` gives `u(x) ≤ ∑_{z ∈ D} (g(x, z) - m)`. The exit set lies at distance
in `[s, s + 1)` from `x`, where `(dg)` gives `m = Γ(s + 1) - |C| s^{3/2 - d}`. The sum over `D` is
split into the sites `z ≠ x` with `T(z) ≤ |x - z|`, where `(dg)` and the bound
`Γ(r) - Γ(R) ≤ K R^{1/2} r^{3/2 - d}` for `1 ≤ r ≤ R` reduce it to the lattice sum
`∑ |x - z|^{3/2 - d} ≤ A (s + 1)^{3/2}`, and the at most `(2t + 3)^d` remaining sites, where the
Green function is bounded by `C' (1 + t)^d` near its pole.

## Main statements

* `torsion_le_sum_sub`: the Green representation bound `u(x) ≤ ∑_{z ∈ D} (g(x, z) - m)`.
* `exists_fundamentalSolution_sub_le`: `Γ(r) - Γ(R) ≤ K R^{1/2} r^{3/2 - d}` for `1 ≤ r ≤ R`.
* `exists_torsion_clusterBall_le`: the bound `u(x) ≤ K (s² + (2t + 3)^d ((1 + t)^d + s))`.
* `exists_torsion_clusterBall_le_mul_sq`: the bound `u(x) ≤ K s²` for thresholds at most
  `s^{1/(4d)}`.
-/

open Real

namespace SandpileBall

variable {d : ℕ}

/-! ### The Green representation of the torsion function -/

section Representation

variable {ω : Config d} {D : Finset (Site d)}

/-- The Laplacian of the torsion function of `D` vanishes off `D` and its exit set: such a site
and all its open neighbours lie outside `D`. -/
theorem laplacian_torsion_eq_zero_of_notMem_union {z : Site d} (hz : z ∉ D ∪ exitSet ω D) :
    laplacian ω (torsion ω D) z = 0 := by
  rw [Finset.mem_union, not_or] at hz
  rw [laplacian_congr (g := fun _ => (0 : ℝ)) (torsion_eq_zero_of_notMem hz.1) fun w hzw =>
      torsion_eq_zero_of_notMem fun hw => hz.2 (mem_exitSet_of_openAdj hw hzw.symm hz.1),
    laplacian_const]

/-- The Laplacian of the torsion function of a set `D` of sites of the infinite cluster sums to
`-|D|` over the exit set of `D`. -/
theorem sum_exitSet_laplacian_torsion (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) :
    ∑ y ∈ exitSet ω D, laplacian ω (torsion ω D) y = -(D.card : ℝ) := by
  have h := sum_laplacian_eq_zero (ω := ω) (A := D) (S := D ∪ exitSet ω D) (u := torsion ω D)
    (fun _ hz => torsion_eq_zero_of_notMem hz)
    fun _ hz => laplacian_torsion_eq_zero_of_notMem_union hz
  have hD' : ∑ z ∈ D, laplacian ω (torsion ω D) z = ∑ _z ∈ D, (1 : ℝ) :=
    Finset.sum_congr rfl fun z hz => laplacian_torsion hD hz
  rw [Finset.sum_union disjoint_exitSet, hD', Finset.sum_const, nsmul_eq_mul, mul_one] at h
  linarith

/-- The Laplacian of the torsion function of a set of sites of the infinite cluster is
nonpositive on the exit set, where the torsion function vanishes. -/
theorem laplacian_torsion_nonpos_of_mem_exitSet (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {y : Site d} (hy : y ∈ exitSet ω D) : laplacian ω (torsion ω D) y ≤ 0 :=
  laplacian_apply_nonpos_of_le fun w _ => by
    rw [torsion_eq_zero_of_notMem (notMem_of_mem_exitSet hy)]
    exact torsion_nonneg hD w

/-- **Green representation bound for the torsion function.** Let `D` be a finite set of sites of
the infinite cluster, `x` a site of the infinite cluster, and `m ≤ g(x, y)` for every site `y` of
the exit set of `D`. Then the torsion function `u` of `D` satisfies
`u(x) ≤ ∑_{z ∈ D} (g(x, z) - m)`. -/
theorem torsion_le_sum_sub (hd : 2 ≤ d) {a : ℝ} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {x : Site d} (hx : x ∈ infiniteCluster ω) {m : ℝ} (hm : ∀ y ∈ exitSet ω D, m ≤ g x y) :
    torsion ω D x ≤ ∑ z ∈ D, (g x z - m) := by
  have hfin : {z | z ∈ infiniteCluster ω ∧ torsion ω D z ≠ 0}.Finite :=
    D.finite_toSet.subset fun z hz => by
      by_contra h
      exact hz.2 (torsion_eq_zero_of_notMem h)
  have hS : ((D ∪ exitSet ω D : Finset (Site d)) : Set (Site d)) ⊆ infiniteCluster ω := by
    rw [Finset.coe_union]
    exact Set.union_subset hD (coe_exitSet_subset_infiniteCluster hD)
  have hrep := hg.eq_sum_mul_laplacian hd hfin hS
    (fun _ _ hy => laplacian_torsion_eq_zero_of_notMem_union hy) hx
  have hD' : ∑ z ∈ D, g x z * laplacian ω (torsion ω D) z = ∑ z ∈ D, g x z :=
    Finset.sum_congr rfl fun z hz => by rw [laplacian_torsion hD hz, mul_one]
  rw [Finset.sum_union disjoint_exitSet, hD'] at hrep
  have hE : ∑ y ∈ exitSet ω D, g x y * laplacian ω (torsion ω D) y ≤
      ∑ y ∈ exitSet ω D, m * laplacian ω (torsion ω D) y :=
    Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonpos_right (hm y hy) (laplacian_torsion_nonpos_of_mem_exitSet hD hy)
  rw [← Finset.mul_sum, sum_exitSet_laplacian_torsion hD] at hE
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

end Representation

/-! ### Differences of the fundamental solution -/

/-- In dimension `d ≥ 2` with `a > 0`, there is `K ≥ 0` with
`Γ(r) - Γ(R) ≤ K R^{1/2} r^{3/2 - d}` for `1 ≤ r ≤ R`. For `d = 2` this follows from
`log v ≤ 2 v^{1/2}`; for `d ≥ 3` from `Γ(R) ≥ 0` and `r^{2 - d} = r^{1/2} r^{3/2 - d}`. -/
theorem exists_fundamentalSolution_sub_le (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r R : ℝ, 1 ≤ r → r ≤ R →
      fundamentalSolution d a r - fundamentalSolution d a R ≤
        K * R ^ (1 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - d) := by
  rcases hd.eq_or_lt with rfl | hd₃
  · refine ⟨1 / (π * a), by positivity, fun r R hr hrR => ?_⟩
    have hr₀ : 0 < r := by linarith
    have hR₀ : 0 < R := by linarith
    have hr₁ : 0 < r ^ (1 / 2 : ℝ) := rpow_pos_of_pos hr₀ _
    have hlog := log_le_rpow_div (div_nonneg hR₀.le hr₀.le) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [log_div hR₀.ne' hr₀.ne', div_rpow hR₀.le hr₀.le] at hlog
    have hexp : (3 / 2 : ℝ) - ((2 : ℕ) : ℝ) = -(1 / 2) := by norm_num
    have hπa : 0 < 2 * π * a := by positivity
    rw [hexp, rpow_neg hr₀.le]
    simp only [fundamentalSolution, ↓reduceIte]
    calc -log r / (2 * π * a) - -log R / (2 * π * a) = (log R - log r) / (2 * π * a) := by ring
      _ ≤ R ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ) / (1 / 2) / (2 * π * a) :=
        div_le_div_of_nonneg_right hlog hπa.le
      _ = 1 / (π * a) * R ^ (1 / 2 : ℝ) * (r ^ (1 / 2 : ℝ))⁻¹ := by
        field_simp
  · have hd₂ : d ≠ 2 := by omega
    have hd₃' : (3 : ℝ) ≤ d := by exact_mod_cast hd₃
    set c : ℝ := (d : ℝ) * (d - 2) * unitBallVolume d * a
    have hc : 0 < c :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (unitBallVolume_pos d)) ha
    refine ⟨1 / c, (one_div_pos.2 hc).le, fun r R hr hrR => ?_⟩
    have hr₀ : 0 < r := by linarith
    simp only [fundamentalSolution, hd₂, ↓reduceIte]
    have hR : 0 ≤ R ^ ((2 : ℝ) - d) / c := div_nonneg (rpow_nonneg (by linarith) _) hc.le
    have hsplit : r ^ ((2 : ℝ) - d) = r ^ (1 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - d) := by
      rw [← rpow_add hr₀]
      congr 1
      ring
    have hle : r ^ (1 / 2 : ℝ) ≤ R ^ (1 / 2 : ℝ) := rpow_le_rpow hr₀.le hrR (by norm_num)
    have hpos : 0 ≤ r ^ ((3 / 2 : ℝ) - d) := rpow_nonneg hr₀.le _
    calc r ^ ((2 : ℝ) - d) / c - R ^ ((2 : ℝ) - d) / c ≤ r ^ ((2 : ℝ) - d) / c := by linarith
      _ = 1 / c * (r ^ (1 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - d)) := by rw [hsplit]; ring
      _ ≤ 1 / c * (R ^ (1 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hpos) (one_div_pos.2 hc).le
      _ = 1 / c * R ^ (1 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - d) := by ring

/-! ### The bound on the torsion function -/

/-- Scalar bookkeeping for `exists_torsion_clusterBall_le`. -/
private lemma torsion_bound_aux {u F N M s P Q α γ C K : ℝ} (hs : 1 ≤ s) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hu : u ≤ F + N + M)
    (hF : F ≤ α * (4 * s ^ 2)) (hN : N ≤ P * (C * Q + K * (s + 1))) (hM : M ≤ γ * s ^ 2) :
    u ≤ (α * 4 + γ + C + K * 2 + 1) * (s ^ 2 + P * (Q + s)) := by
  have hs₀ : 0 ≤ s := by linarith
  have hPQ := mul_nonneg hP hQ
  have hPs := mul_nonneg hP hs₀
  have h₁ := mul_nonneg (mul_nonneg hP hK) (by linarith : 0 ≤ s - 1)
  have h₂ := mul_nonneg (add_nonneg (add_nonneg hC (mul_nonneg hK zero_le_two)) zero_le_one)
    (sq_nonneg s)
  have h₃ := mul_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hα zero_le_four) hγ)
    (mul_nonneg hK zero_le_two)) zero_le_one) hPQ
  have h₄ := mul_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hα zero_le_four) hγ)
    hC) zero_le_one) hPs
  nlinarith

/-- **Upper bound for the torsion function of a ball.** In dimension `d ≥ 2` with `a > 0`, there
is `K > 0` depending only on `d`, `a` and `C` such that the following holds. Let `g` be the
normalized Green function of the infinite cluster satisfying `(dg)` with constant `C` beyond the
thresholds `T`, let `x` be a site of the infinite cluster, and let `1 ≤ s` and `t ≤ s` be such
that `0 ≤ T(y) ≤ t` at all sites `y` of the infinite cluster with `|y - x| < s + 1`. Then the
torsion function `u` of the ball `clusterBall ω x s` satisfies
`u(x) ≤ K (s² + (2t + 3)^d ((1 + t)^d + s))`. -/
theorem exists_torsion_clusterBall_le (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (Cg : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ x ∈ infiniteCluster ω, ∀ s t : ℝ, 1 ≤ s → t ≤ s →
      (∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) < s + 1 →
        0 ≤ T y ∧ T y ≤ t) →
      torsion ω (clusterBall ω x s) x ≤ K * (s ^ 2 + (2 * t + 3) ^ d * ((1 + t) ^ d + s)) := by
  classical
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he₀ : (3 / 2 : ℝ) - d ≤ 0 := by linarith
  obtain ⟨C', hC', hnear⟩ := exists_abs_le_of_hasGreenAsymptotics hd ha Cg
  obtain ⟨A, hA, hsum⟩ := exists_sum_dist_rpow_le (d := d) (κ := 3 / 2) (by norm_num)
    (by linarith)
  obtain ⟨K₁, hK₁, hΓ⟩ := exists_fundamentalSolution_sub_le hd ha
  obtain ⟨K₂, hK₂, hΓbd⟩ : ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ r : ℝ, 1 ≤ r → |fundamentalSolution d a r| ≤ K₂ * r :=
    ⟨_, by positivity, fun r hr => abs_fundamentalSolution_le hd a hr⟩
  refine ⟨(K₁ + |Cg|) * A * 4 + 5 ^ d * |Cg| + C' + K₂ * 2 + 1, by positivity, ?_⟩
  intro ω g T hg hT x hx s t hs hts hTb
  have hs₀ : 0 < s := by linarith
  have hR₁ : (1 : ℝ) ≤ s + 1 := by linarith
  have hR₀ : (0 : ℝ) < s + 1 := by linarith
  have hDV : (clusterBall ω x s : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset x s
  have hTx := hTb x hx (by rw [dist_self]; linarith)
  have ht₀ : 0 ≤ t := hTx.1.trans hTx.2
  -- The bound `(dg)` with the pole `z` and the point `x`.
  have hdg : ∀ z ∈ infiniteCluster ω, x ≠ z → T z ≤ dist (toEuclidean x) (toEuclidean z) →
      |g x z - fundamentalSolution d a (dist (toEuclidean x) (toEuclidean z))| ≤
        |Cg| * dist (toEuclidean x) (toEuclidean z) ^ ((3 / 2 : ℝ) - d) := by
    intro z hz hxz hTz
    have h := hT z hz x hx hxz hTz
    rw [show (2 : ℝ) - d - 1 / 2 = 3 / 2 - d by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self Cg) (rpow_nonneg dist_nonneg _))
  -- The lower bound on the exit set.
  have hm : ∀ y ∈ exitSet ω (clusterBall ω x s),
      fundamentalSolution d a (s + 1) - |Cg| * s ^ ((3 / 2 : ℝ) - d) ≤ g x y := by
    intro y hy
    have hyV := coe_exitSet_subset_infiniteCluster hDV hy
    have hr₁ := le_dist_of_mem_exitSet_clusterBall hy
    have hr₂ := dist_lt_of_mem_exitSet_clusterBall hy
    have hTy := (hTb y hyV hr₂).2
    rw [dist_comm] at hr₁ hr₂
    have hxy : x ≠ y := by
      rintro rfl
      rw [dist_self] at hr₁
      linarith
    have h := (abs_le.1 (hdg y hyV hxy (by linarith))).1
    have hmono : fundamentalSolution d a (s + 1) ≤
        fundamentalSolution d a (dist (toEuclidean x) (toEuclidean y)) :=
      antitoneOn_fundamentalSolution hd ha (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 hR₀)
        hr₂.le
    have hpow : dist (toEuclidean x) (toEuclidean y) ^ ((3 / 2 : ℝ) - d) ≤
        s ^ ((3 / 2 : ℝ) - d) := rpow_le_rpow_of_nonpos hs₀ hr₁ he₀
    have := mul_le_mul_of_nonneg_left hpow (abs_nonneg Cg)
    linarith
  have hrep := torsion_le_sum_sub hd hg hDV hx hm
  -- Split off the correction coming from the exit set.
  have hsplit : ∑ z ∈ clusterBall ω x s,
      (g x z - (fundamentalSolution d a (s + 1) - |Cg| * s ^ ((3 / 2 : ℝ) - d))) =
      ∑ z ∈ clusterBall ω x s, (g x z - fundamentalSolution d a (s + 1)) +
        ((clusterBall ω x s).card : ℝ) * (|Cg| * s ^ ((3 / 2 : ℝ) - d)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hcorr : ((clusterBall ω x s).card : ℝ) * (|Cg| * s ^ ((3 / 2 : ℝ) - d)) ≤
      5 ^ d * |Cg| * s ^ 2 := by
    have hcard : ((clusterBall ω x s).card : ℝ) ≤ (2 * s + 3) ^ d :=
      card_le_of_forall_dist_le x hs₀.le fun z hz => by
        rw [dist_comm]
        exact (mem_clusterBall.1 hz).2.le
    have h₁ : (2 * s + 3) ^ d ≤ 5 ^ d * s ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) d
    have h₂ : s ^ d * s ^ ((3 / 2 : ℝ) - d) ≤ s ^ 2 := by
      rw [← rpow_natCast s d, ← rpow_add hs₀, ← rpow_two s]
      exact rpow_le_rpow_of_exponent_le hs (by linarith)
    calc ((clusterBall ω x s).card : ℝ) * (|Cg| * s ^ ((3 / 2 : ℝ) - d))
        ≤ (5 ^ d * s ^ d) * (|Cg| * s ^ ((3 / 2 : ℝ) - d)) :=
          mul_le_mul_of_nonneg_right (hcard.trans h₁) (by positivity)
      _ = 5 ^ d * |Cg| * (s ^ d * s ^ ((3 / 2 : ℝ) - d)) := by ring
      _ ≤ 5 ^ d * |Cg| * s ^ 2 := mul_le_mul_of_nonneg_left h₂ (by positivity)
  -- The sites far from the pole: `z ≠ x` with `T(z) ≤ |x - z|`.
  set far := (clusterBall ω x s).filter
    (fun z => x ≠ z ∧ T z ≤ dist (toEuclidean x) (toEuclidean z))
  set near := (clusterBall ω x s).filter
    (fun z => ¬(x ≠ z ∧ T z ≤ dist (toEuclidean x) (toEuclidean z)))
  have hfar : ∑ z ∈ far, (g x z - fundamentalSolution d a (s + 1)) ≤
      (K₁ + |Cg|) * A * (4 * s ^ 2) := by
    have hdist : ∀ z ∈ far, 1 ≤ dist (toEuclidean x) (toEuclidean z) ∧
        dist (toEuclidean x) (toEuclidean z) ≤ s + 1 := by
      intro z hz
      obtain ⟨hzD, hxz, -⟩ := Finset.mem_filter.1 hz
      have hzs := (mem_clusterBall.1 hzD).2
      rw [dist_comm] at hzs
      exact ⟨one_le_dist_toEuclidean hxz, by linarith⟩
    have hterm : ∀ z ∈ far, g x z - fundamentalSolution d a (s + 1) ≤
        (K₁ * (s + 1) ^ (1 / 2 : ℝ) + |Cg|) *
          dist (toEuclidean x) (toEuclidean z) ^ ((3 / 2 : ℝ) - d) := by
      intro z hz
      obtain ⟨hzD, hxz, hTz⟩ := Finset.mem_filter.1 hz
      have hzV := (mem_clusterBall.1 hzD).1
      obtain ⟨hr₁, hr₂⟩ := hdist z hz
      have h₁ := (abs_le.1 (hdg z hzV hxz hTz)).2
      have h₂ := hΓ _ (s + 1) hr₁ hr₂
      linarith
    have hS := hsum x (s + 1) hR₁ far hdist
    have hRpow : (s + 1) ^ (1 / 2 : ℝ) * (s + 1) ^ (3 / 2 : ℝ) = (s + 1) ^ 2 := by
      rw [← rpow_add hR₀, ← rpow_two]
      norm_num
    have hR32 : (s + 1) ^ (3 / 2 : ℝ) ≤ (s + 1) ^ 2 := by
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_le hR₁ (by norm_num)
    have hR2 : (s + 1) ^ 2 ≤ 4 * s ^ 2 := by
      calc (s + 1) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hR₀.le (by linarith) 2
        _ = 4 * s ^ 2 := by ring
    have h₃ := mul_le_mul_of_nonneg_left hR32 (mul_nonneg (abs_nonneg Cg) hA)
    have h₄ := mul_le_mul_of_nonneg_left hR2 (mul_nonneg (add_nonneg hK₁ (abs_nonneg Cg)) hA)
    calc ∑ z ∈ far, (g x z - fundamentalSolution d a (s + 1))
        ≤ ∑ z ∈ far, (K₁ * (s + 1) ^ (1 / 2 : ℝ) + |Cg|) *
            dist (toEuclidean x) (toEuclidean z) ^ ((3 / 2 : ℝ) - d) := Finset.sum_le_sum hterm
      _ = (K₁ * (s + 1) ^ (1 / 2 : ℝ) + |Cg|) *
            ∑ z ∈ far, dist (toEuclidean x) (toEuclidean z) ^ ((3 / 2 : ℝ) - d) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (K₁ * (s + 1) ^ (1 / 2 : ℝ) + |Cg|) * (A * (s + 1) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = K₁ * A * ((s + 1) ^ (1 / 2 : ℝ) * (s + 1) ^ (3 / 2 : ℝ)) +
            |Cg| * A * (s + 1) ^ (3 / 2 : ℝ) := by ring
      _ ≤ (K₁ + |Cg|) * A * (4 * s ^ 2) := by
          rw [hRpow]
          linarith
  -- The sites near the pole: `z = x` or `|x - z| < T(z)`, all within distance `t` of `x`.
  have hnear_close : ∀ z ∈ near, z ∈ infiniteCluster ω ∧
      dist (toEuclidean x) (toEuclidean z) ≤ T z ∧ T z ≤ t := by
    intro z hz
    obtain ⟨hzD, hz⟩ := Finset.mem_filter.1 hz
    obtain ⟨hzV, hzs⟩ := mem_clusterBall.1 hzD
    have hTz := hTb z hzV (by linarith)
    refine ⟨hzV, ?_, hTz.2⟩
    by_cases hxz : x = z
    · subst hxz
      rw [dist_self]
      exact hTz.1
    · exact (not_le.1 fun h => hz ⟨hxz, h⟩).le
  have hnear_sum : ∑ z ∈ near, (g x z - fundamentalSolution d a (s + 1)) ≤
      (2 * t + 3) ^ d * (C' * (1 + t) ^ d + K₂ * (s + 1)) := by
    have hterm : ∀ z ∈ near, g x z - fundamentalSolution d a (s + 1) ≤
        C' * (1 + t) ^ d + K₂ * (s + 1) := by
      intro z hz
      obtain ⟨hzV, hxz, hTz⟩ := hnear_close z hz
      have h₁ := hnear ω g T hg hT z hzV x hx hxz
      have h₂ : (1 + T z) ^ d ≤ (1 + t) ^ d :=
        pow_le_pow_left₀ (by linarith [dist_nonneg (x := toEuclidean x) (y := toEuclidean z)])
          (by linarith) d
      have h₃ := hΓbd (s + 1) hR₁
      have h₄ := mul_le_mul_of_nonneg_left h₂ hC'.le
      linarith [le_abs_self (g x z), neg_abs_le (fundamentalSolution d a (s + 1))]
    have hcard : (near.card : ℝ) ≤ (2 * t + 3) ^ d :=
      card_le_of_forall_dist_le x ht₀ fun z hz =>
        (hnear_close z hz).2.1.trans (hnear_close z hz).2.2
    calc ∑ z ∈ near, (g x z - fundamentalSolution d a (s + 1))
        ≤ near.card • (C' * (1 + t) ^ d + K₂ * (s + 1)) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (near.card : ℝ) * (C' * (1 + t) ^ d + K₂ * (s + 1)) := nsmul_eq_mul _ _
      _ ≤ (2 * t + 3) ^ d * (C' * (1 + t) ^ d + K₂ * (s + 1)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hfilter := Finset.sum_filter_add_sum_filter_not (clusterBall ω x s)
    (fun z => x ≠ z ∧ T z ≤ dist (toEuclidean x) (toEuclidean z))
    (fun z => g x z - fundamentalSolution d a (s + 1))
  rw [hsplit, ← hfilter] at hrep
  exact torsion_bound_aux hs (by positivity) (by positivity) (mul_nonneg (add_nonneg hK₁
    (abs_nonneg Cg)) hA) (by positivity) hC'.le hK₂ hrep hfar hnear_sum hcorr

/-- **Quadratic bound for the torsion function of a ball.** In dimension `d ≥ 2` with `a > 0`,
there is `K > 0` depending only on `d`, `a` and `C` such that the following holds. Let `g` be the
normalized Green function of the infinite cluster satisfying `(dg)` with constant `C` beyond the
thresholds `T`, let `x` be a site of the infinite cluster and `s ≥ 1`, and suppose that
`0 ≤ T(y) ≤ s^{1/(4d)}` at all sites `y` of the infinite cluster with `|y - x| < s + 1`. Then the
torsion function `u` of the ball `clusterBall ω x s` satisfies `u(x) ≤ K s²`. -/
theorem exists_torsion_clusterBall_le_mul_sq (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (Cg : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ x ∈ infiniteCluster ω, ∀ s : ℝ, 1 ≤ s →
      (∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) < s + 1 →
        0 ≤ T y ∧ T y ≤ s ^ (1 / (4 * (d : ℝ)))) →
      torsion ω (clusterBall ω x s) x ≤ K * s ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_torsion_clusterBall_le hd ha Cg
  refine ⟨K * (1 + 5 ^ d * (2 ^ d + 1)), by positivity, fun ω g T hg hT x hx s hs hTb => ?_⟩
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hs₀ : 0 ≤ s := by linarith
  set t := s ^ (1 / (4 * (d : ℝ))) with ht_def
  have ht₁ : 1 ≤ t := one_le_rpow hs (by positivity)
  have hts : t ≤ s := by
    calc t ≤ s ^ (1 : ℝ) := by
          refine rpow_le_rpow_of_exponent_le hs ?_
          rw [div_le_one (by linarith)]
          linarith
      _ = s := rpow_one s
  have htd : t ^ d = s ^ (1 / 4 : ℝ) := by
    rw [ht_def, ← rpow_natCast, ← rpow_mul hs₀]
    congr 1
    field_simp
  have hq : s ^ (1 / 4 : ℝ) ≤ s := by
    calc s ^ (1 / 4 : ℝ) ≤ s ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hs (by norm_num)
      _ = s := rpow_one s
  have h₁ : (2 * t + 3) ^ d ≤ 5 ^ d * s := by
    calc (2 * t + 3) ^ d ≤ (5 * t) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
      _ = 5 ^ d * s ^ (1 / 4 : ℝ) := by rw [mul_pow, htd]
      _ ≤ 5 ^ d * s := mul_le_mul_of_nonneg_left hq (by positivity)
  have h₂ : (1 + t) ^ d + s ≤ (2 ^ d + 1) * s := by
    have : (1 + t) ^ d ≤ 2 ^ d * s := by
      calc (1 + t) ^ d ≤ (2 * t) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
        _ = 2 ^ d * s ^ (1 / 4 : ℝ) := by rw [mul_pow, htd]
        _ ≤ 2 ^ d * s := mul_le_mul_of_nonneg_left hq (by positivity)
    linarith
  have h₃ : (2 * t + 3) ^ d * ((1 + t) ^ d + s) ≤ 5 ^ d * (2 ^ d + 1) * s ^ 2 := by
    calc (2 * t + 3) ^ d * ((1 + t) ^ d + s) ≤ (5 ^ d * s) * ((2 ^ d + 1) * s) :=
          mul_le_mul h₁ h₂ (add_nonneg (pow_nonneg (by linarith) d) hs₀)
            (mul_nonneg (by positivity) hs₀)
      _ = 5 ^ d * (2 ^ d + 1) * s ^ 2 := by ring
  calc torsion ω (clusterBall ω x s) x
      ≤ K * (s ^ 2 + (2 * t + 3) ^ d * ((1 + t) ^ d + s)) := h ω g T hg hT x hx s t hs hts hTb
    _ ≤ K * (s ^ 2 + 5 ^ d * (2 ^ d + 1) * s ^ 2) := by gcongr
    _ = K * (1 + 5 ^ d * (2 ^ d + 1)) * s ^ 2 := by ring

end SandpileBall
