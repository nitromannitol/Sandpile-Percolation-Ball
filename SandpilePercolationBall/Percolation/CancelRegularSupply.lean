import SandpilePercolationBall.Percolation.CancelRegularEvent
import SandpilePercolationBall.Percolation.CancelRegularTrial
import SandpilePercolationBall.Percolation.CancelRegularCells
import SandpilePercolationBall.Percolation.CancelRegularNumeric

/-!
# The supply condition fails rarely

Section 5 of the proof, "A supply of bonds": "The finite tests are independent on the mesh and
there are `≥ c D^{.12d}` in each cube. A union bound (use slightly shrunken lattice cubes) gives
the claimed regularity probability."

Fix a neighbourhood `B(ζ, r)` whose supply event has positive probability, and choose `η > 0`
such that the supply event with the ball `B(ζ, r - η)` has positive probability `m`. At scale
`D`, with `d₀ = ⌈D^{0.04}⌉`, the local tests have radius `n = ⌊D^{0.02}⌋` and the ball
`B(ζ, r - η / 2)`.

* *Cells.* For every site `q ∈ Q_{2D²}(o')`, the cell of `q` consists of the
  `m_D^d` mesh sites `cellSite d₀ q t`, `m_D = ⌊D^{0.16} / (2 d₀)⌋`, within sup-distance
  `D^{0.16} / 2` of `q`. Every point of `Q_{2D²}(o')` is within sup-distance `1 / 2` of such a
  `q` (rounding).
* *Deterministic step.* On a configuration band-regular about the `3^d` centres, every site `x`
  of `Q_{2D² + 3D}(o')` has good scales beyond `(log D)^K` and connectivity threshold at most
  `(log D)^K`; for `D` large the comparison error `d K (log D)^K n^{-1/8}` is at most `η / 2`, so a
  passing local test at `x` gives the supply at `x` with the ball `B(ζ, r)`. Hence if the supply
  condition fails, all the local tests of some cell fail.
* *Independence.* The local tests at distinct sites of a cell depend on disjoint sets of bonds,
  since `2 (n + 2) < d₀`; each passes with probability at least `m / 2` for `D` large. So all of
  them fail with probability at most `(1 - m / 2)^{m_D^d} ≤ (1 - m / 2)^{m_D}`.
* *Union bound.* Over the `(4 D² + 1)^d` cells, the failure probability is at most
  `(4 D² + 1)^d (1 - m / 2)^{m_D}`, which is `o(exp(-(log D)^8))` since `m_D ≥ c D^{0.12}`.

## Main statements

* `supplyHolds_of_forall_cell`: the deterministic step.
* `eventually_mul_measureReal_not_supplyHolds_le`: the failure probability of the supply
  condition on band-regular configurations.
-/

open MeasureTheory Filter Metric

namespace SandpileBall

variable {d : ℕ}

/-- **Passing cells give the supply.** Let `D ≥ 1`, assume that a passing local test at a site
`x` of `Q_{2D² + 3D}(o')` gives the supply at `x` with the set `U`, and that every cell of a site
`q ∈ Q_{2D²}(o')` contains a passing local test. Then the supply condition holds for `U`. -/
theorem supplyHolds_of_forall_cell {ω : Config d} {i : Fin d} {B D n : ℕ} {o' : Site d}
    {V U : Set (Space d)} (hD : 1 ≤ D)
    (hloc : ∀ x ∈ latticeCube o' (2 * D ^ 2 + 3 * D), ω ∈ localSupplyTest i V B n x →
      ω (x, i) = true ∧ x ∈ infiniteCluster ω ∧ HasBypass ω (x, i) B ∧ liftDrop ω (x, i) ∈ U)
    (hcell : ∀ q ∈ siteCubeAt o' (2 * D ^ 2), ∃ t : Fin d → Fin (meshCellCount D),
      ω ∈ localSupplyTest i V B n (cellSite (meshSpacing D) q t)) :
    SupplyHolds U i B D o' ω := by
  intro q₀ hq₀
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h16 : 1 ≤ (D : ℝ) ^ (0.16 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have h16' : (D : ℝ) ^ (0.16 : ℝ) ≤ D := by
    have h := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (0.16 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  set q : Site d := fun k => round (q₀ k) with hqdef
  have hqq : ∀ k, |(q k : ℝ) - q₀ k| ≤ 1 / 2 := fun k => by
    rw [abs_sub_comm]
    exact abs_sub_round (q₀ k)
  have hq : q ∈ siteCubeAt o' (2 * D ^ 2) := by
    refine mem_siteCubeAt.2 fun k => ?_
    have hr : |((q k - o' k : ℤ) : ℝ)| < ((2 * D ^ 2 + 1 : ℤ) : ℝ) := by
      push_cast
      calc |(q k : ℝ) - o' k| ≤ |(q k : ℝ) - q₀ k| + |q₀ k - o' k| := abs_sub_le _ _ _
        _ < 2 * (D : ℝ) ^ 2 + 1 := by linarith [hqq k, hq₀ k]
    have hz : |q k - o' k| < 2 * (D : ℤ) ^ 2 + 1 := by
      rw [← Int.cast_abs] at hr
      exact_mod_cast hr
    push_cast
    omega
  obtain ⟨t, ht⟩ := hcell q hq
  set x := cellSite (meshSpacing D) q t with hxdef
  have hxq : ∀ k, |(x k : ℝ) - q k| ≤ (D : ℝ) ^ (0.16 : ℝ) / 2 := fun k => by
    have h₁ := abs_cellSite_sub_le (meshSpacing_pos hD) q t k
    have h₂ : |(x k : ℝ) - q k| ≤ (meshSpacing D : ℝ) * meshCellCount D := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast h₁
    linarith [meshSpacing_mul_meshCellCount_le D]
  have hxbox : x ∈ latticeCube o' (2 * D ^ 2 + 3 * D) := fun k => by
    have h₂ := (mem_siteCubeAt.1 hq) k
    have h₂' : |(q k : ℝ) - o' k| ≤ 2 * (D : ℝ) ^ 2 := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast h₂
    have h₃ : |((x k - o' k : ℤ) : ℝ)| ≤ ((2 * D ^ 2 + 3 * D : ℕ) : ℝ) := by
      push_cast
      calc |(x k : ℝ) - o' k| ≤ |(x k : ℝ) - q k| + |(q k : ℝ) - o' k| := abs_sub_le _ _ _
        _ ≤ 2 * (D : ℝ) ^ 2 + 3 * D := by linarith [hxq k]
    rw [← Int.cast_abs] at h₃
    exact_mod_cast h₃
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hloc x hxbox ht
  refine ⟨x, fun k => ?_, dvd_cellSite _ q t, h₁, h₂, h₃, h₄⟩
  calc |(x k : ℝ) - q₀ k| ≤ |(x k : ℝ) - q k| + |(q k : ℝ) - q₀ k| := abs_sub_le _ _ _
    _ ≤ (D : ℝ) ^ (0.16 : ℝ) / 2 + 1 / 2 := add_le_add (hxq k) (hqq k)
    _ ≤ (D : ℝ) ^ (0.16 : ℝ) := by linarith

/-- **The supply condition fails rarely.** In dimension `d ≥ 2`, with `θ(p) > 0` and `a > 0`,
assume the good-cube and density estimates, and random Green scales `M(y)` with
`ℙ(M(y) ≥ R) ≤ C_g exp(-R^c / C_g)` such that almost surely a normalized Green function exists and
every one satisfies `(dg)` beyond the thresholds `max (M(y), 1)`. Let the supply event with the
ball `B(ζ, r)` have positive probability, and let `K ≥ 1` and `A > 0`. For all large `D` and
every centre `o'`, `A` times the outer probability that a configuration is band-regular about
the `3^d` centres `bandCentre D o' ε` and fails the supply condition for `B(ζ, r)` is at most
`exp(-(log D)^8)`. -/
theorem eventually_mul_measureReal_not_supplyHolds_le (hd : 2 ≤ d) {p : unitInterval}
    (hθ : 0 < percolationProbability d p) (hgood : GoodCubeEstimate d p)
    (hdens : ClusterDensityEstimate d p) {a Cg c : ℝ} (ha : 0 < a) (hCg : 0 < Cg) (hc : 0 < c)
    {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    (hMae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1)
    (i : Fin d) (B : ℕ) (ζ : Space d) {r : ℝ}
    (hpos : 0 < percolation d p (supplyEvent i (ball ζ r) B)) {K : ℕ} (hK : 1 ≤ K) {A : ℝ}
    (hA : 0 < A) :
    ∀ᶠ D : ℕ in atTop, ∀ o' : Site d,
      A * (percolation d p).real {ω | (∀ ε, IsBandRegular p a Cg M K D (bandCentre D o' ε) ω) ∧
        ¬ SupplyHolds (ball ζ r) i B D o' ω} ≤ Real.exp (-Real.log D ^ 8) := by
  set μ := percolation d p with hμ
  obtain ⟨η, hη, hpos'⟩ := exists_pos_measure_supplyEvent_ball_sub hpos
  set m := μ.real (supplyEvent i (ball ζ (r - η)) B) with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hpos'.ne' (measure_ne_top _ _)
  have hm1 : m ≤ 1 := measureReal_le_one
  obtain ⟨n₀, hn₀⟩ := exists_measureReal_localSupplyTest_ge hd hθ hgood hdens ha hCg hc hM hMae
    i B ζ (r - η) (half_pos hη)
  obtain ⟨Kc, T₁, hKc, hT₁, hcmp⟩ :=
    exists_norm_liftDrop_sub_localDrop_le hd ha hθ (densityConstant d 10) Cg
  filter_upwards [eventually_localTestRadius K hK (d * Kc) T₁ (η / 2) (half_pos hη) (max n₀ B),
    eventually_cell_tail d (half_pos hm0) (by linarith) hA] with D hDn htail o'
  obtain ⟨hD1, hT₁D, h4n, herr, hn₀n, hd₀n⟩ := hDn
  set n := localTestRadius D with hn
  set mc := meshCellCount D with hmc
  set Tst : Site d → Set (Config d) := fun x =>
    localSupplyTest i (ball ζ (r - η + η / 2)) B n x with hTst
  have hBn : B ≤ n + 2 := by
    have := le_of_max_le_right hn₀n
    omega
  have herr' : (d : ℝ) * (Kc * Real.log D ^ K * (n : ℝ) ^ (-(1 / 8 : ℝ))) ≤ η / 2 := by
    calc (d : ℝ) * (Kc * Real.log D ^ K * (n : ℝ) ^ (-(1 / 8 : ℝ)))
        = d * Kc * Real.log D ^ K * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
      _ ≤ η / 2 := herr
  -- the deterministic step
  have hsub : {ω | (∀ ε, IsBandRegular p a Cg M K D (bandCentre D o' ε) ω) ∧
      ¬ SupplyHolds (ball ζ r) i B D o' ω} ⊆
      ⋃ q ∈ siteCubeAt o' (2 * D ^ 2),
        ⋂ t : Fin d → Fin mc, (Tst (cellSite (meshSpacing D) q t))ᶜ := by
    rintro ω ⟨hband, hns⟩
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, not_exists, not_forall,
      not_not] at hcon
    refine hns (supplyHolds_of_forall_cell hD1 (fun x hx hT => ?_) hcon)
    obtain ⟨ε', hε'⟩ := exists_mem_latticeCube_bandCentre hx
    have hb := hband ε'
    obtain ⟨g, hg⟩ := hb.green.1
    have hconn : (connThreshold ω x : ℝ) ≤ Real.log D ^ K :=
      (Nat.cast_le.2 (hb.connThreshold_le x hε')).trans
        (Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg _) _))
    obtain ⟨hmem, hdrop⟩ := hcmp ω g _ hg (hb.green.2 g hg) x (Real.log D ^ K) hT₁D
      (hb.goodScale x hε') (hb.preGood x) hconn n h4n i
    have h := supply_of_mem_localSupplyTest hBn hmem
      (fun hx' hxi => (hdrop hx' hxi).trans herr') hT
    rwa [show r - η + η / 2 + η / 2 = r by ring] at h
  -- independence in each cell
  have hcell : ∀ q, μ.real (⋂ t : Fin d → Fin mc, (Tst (cellSite (meshSpacing D) q t))ᶜ) ≤
      (1 - m / 2) ^ (mc ^ d) := fun q =>
    measureReal_iInter_compl_cellSite_le p (E := Tst) (R := ((n + 2 : ℕ) : ℝ))
      (fun _ => measurableSet_localSupplyTest) (fun _ => dependsOn_localSupplyTest)
      (by push_cast; exact hd₀n) (fun x => hn₀ n (le_of_max_le_left hn₀n) x) q
  have hpow : (1 - m / 2) ^ (mc ^ d) ≤ (1 - m / 2) ^ mc :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_self_pow (by omega) mc)
  -- the union bound
  calc A * μ.real {ω | (∀ ε, IsBandRegular p a Cg M K D (bandCentre D o' ε) ω) ∧
        ¬ SupplyHolds (ball ζ r) i B D o' ω}
      ≤ A * μ.real (⋃ q ∈ siteCubeAt o' (2 * D ^ 2),
          ⋂ t : Fin d → Fin mc, (Tst (cellSite (meshSpacing D) q t))ᶜ) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) hA.le
    _ ≤ A * ∑ q ∈ siteCubeAt o' (2 * D ^ 2),
          μ.real (⋂ t : Fin d → Fin mc, (Tst (cellSite (meshSpacing D) q t))ᶜ) :=
        mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) hA.le
    _ ≤ A * ∑ _q ∈ siteCubeAt o' (2 * D ^ 2), (1 - m / 2) ^ mc :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => (hcell q).trans hpow) hA.le
    _ = A * (4 * (D : ℝ) ^ 2 + 1) ^ d * (1 - m / 2) ^ mc := by
        rw [Finset.sum_const, card_siteCubeAt, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Real.exp (-Real.log D ^ 8) := htail

end SandpileBall
