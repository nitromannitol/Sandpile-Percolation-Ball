/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/MainTheorem.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.WholeSequence
import RandomSandpile.Periodic.Hausdorff
import RandomSandpile.Periodic.Confinement
import RandomSandpile.Periodic.UniquenessAE


open SandpileBall

/-!
# The Pegden–Smart theorem on periodic digraphs

Theorems 1.1 and 1.2 of the note *The Pegden–Smart scaling limit of the sandpile on periodic
digraphs*, which writes out how the argument of Pegden and Smart (2013) extends from `ℤ^d` to
periodic digraphs. Assembly of the proof (§7.4): the existence of a harmonic offset (Lemma 2.2) and
of the odometers (Proposition 3.2), the positive definiteness of `B` (Lemma 2.3(a)), confinement
(Proposition 5.1), the convergence of the whole sequence to the only pair satisfying conditions (i)
and (ii) (`WholeSequence.lean`), and the Hausdorff convergence (`Hausdorff.lean`). The Hausdorff
argument uses that `0` lies in the closure of `{U > 0}`, since `U = Φ - Φ * f` tends to `+∞` at the
origin.

Theorem 1.2 (§7.5) combines `AlmostEverywhere.lean` (second-order expansions almost everywhere and
the Hessian condition) with `UniquenessAE.lean` (uniqueness under the almost-everywhere condition).

## Main results

* `tendsto_fundamentalSolution_nhdsGT_zero`, `tendsto_ellipticFundamentalSolution_nhdsNE_zero`:
  the fundamental solution tends to `+∞` at the origin.
* `PeriodicGraph.periodicSandpileStatement`: Theorem 1.1.
* `PeriodicGraph.periodicSandpileAEStatement`: Theorem 1.2.
-/

namespace RandomSandpile

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- The radial fundamental solution `Γ(r)` tends to `+∞` as `r → 0⁺`, for `d ≥ 2`. -/
theorem tendsto_fundamentalSolution_nhdsGT_zero (hd : 2 ≤ d) :
    Tendsto (fundamentalSolution d 1) (𝓝[>] 0) atTop := by
  unfold fundamentalSolution
  by_cases h2 : d = 2
  · simp only [h2, ite_true]
    exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const
      (by positivity)
  · simp only [h2, ite_false]
    have hd3 : (0 : ℝ) < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      linarith
    have hpow : Tendsto (fun r : ℝ => r ^ ((2 : ℝ) - d)) (𝓝[>] 0) atTop := by
      refine ((tendsto_rpow_atTop hd3).comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp only [Function.comp_apply]
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_sub]
    have hden : 0 < (d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d * 1 := by
      have := unitBallVolume_pos d
      have : (0 : ℝ) < d := by linarith
      positivity
    exact hpow.atTop_div_const hden

/-- The fundamental solution `Φ_B` tends to `+∞` at the origin, for `d ≥ 2`. -/
theorem tendsto_ellipticFundamentalSolution_nhdsNE_zero (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    Tendsto (ellipticFundamentalSolution hB) (𝓝[≠] 0) atTop := by
  have hnorm : Tendsto (fun X : Space d => ‖(ellipticSqrtEquiv hB).symm X‖) (𝓝[≠] 0)
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun X : Space d => ‖(ellipticSqrtEquiv hB).symm X‖ :=
        continuous_norm.comp (ellipticSqrtEquiv hB).symm.continuous_of_finiteDimensional
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with X (hX : X ≠ 0)
      refine norm_pos_iff.2 fun h0 => hX ?_
      simpa using congrArg (ellipticSqrtEquiv hB) h0
  have hdet : 0 < (√(B.det))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hB.det_pos)
  exact ((tendsto_fundamentalSolution_nhdsGT_zero hd).comp hnorm).const_mul_atTop hdet

namespace PeriodicGraph

variable {F A : Type*} [Fintype F] [DecidableEq F] [Fintype A] (G : PeriodicGraph d F A)

/-- **Theorem 1.1 of the note (Pegden and Smart, on periodic digraphs).** For a `ℤ^d`-periodic
Eulerian digraph satisfying (H1)–(H3), `d ≥ 2`, and the sandpile `n δ_o` at `o = (0, i₀)`. -/
theorem periodicSandpileStatement (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd_drift : G.HasZeroDrift) (i₀ : F) : G.PeriodicSandpileStatement i₀ := by
  have : Nonempty F := ⟨i₀⟩
  have : Nonempty A := nonempty_arrow_of_pos (G := G) hc (by omega)
  obtain ⟨cQ, -, hhQ⟩ := G.exists_harmonicOffset hc hb hd_drift i₀
  refine ⟨⟨_, hhQ⟩, fun n => exists_isOdometer (G := G) hc hb hd_drift (by omega) (0, i₀) n,
    fun c hh => ⟨G.bMatrix_posDef hc c, fun hB u hu => ?_⟩⟩
  have hconf := G.exists_confinement_family hd hc hb hd_drift i₀ u hu
  refine ⟨hconf, ?_⟩
  obtain ⟨f, U, hw, hunif, hlim, ht, huniq⟩ :=
    G.exists_tendsto_limit hd hc hb hd_drift hh i₀ hB hu
  -- `U = Φ - Φ * f` off the origin tends to `+∞` there
  have hN : Continuous (ellipticNewtonPotential hB f) :=
    (contDiff_one_ellipticNewtonPotential hd hB hlim.1 ⟨_, hlim.abs_density_le⟩
      hlim.hasCompactSupport_density).continuous
  have hU : Tendsto U (𝓝[≠] (0 : Space d)) atTop := by
    have h1 := (tendsto_ellipticFundamentalSolution_nhdsNE_zero hd hB).atTop_add
      (((hN.tendsto 0).neg).mono_left nhdsWithin_le_nhds)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with X (hX : X ≠ 0)
    rw [hlim.2.2.2.2.1 X hX, sub_eq_add_neg]
  have h0K := zero_mem_closure_pos_of_tendsto_atTop (by omega) hU
  obtain ⟨C, hC⟩ := hconf
  have hconf' : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Site d × F,
      C * rootScale d n < ‖toEuclidean x.1‖ → u n x = 0 :=
    ⟨C, fun n hn x hx => (hC n hn x hx).1⟩
  exact ⟨f, U, hw, hunif,
    tendsto_hausdorffEDist_toppled hd hc hb hd_drift hh hu hconf' hunif h0K,
    tendsto_hausdorffEDist_heights hd hc hb hd_drift hh hu hconf' hunif h0K, hlim, ht, huniq⟩

/-- **Theorem 1.2 of the note.** For a `ℤ^d`-periodic Eulerian digraph
satisfying (H1)–(H3) and `d ≥ 2`, a pair satisfying conditions (i) and (ii) of Theorem 1.1 is
twice differentiable almost everywhere, its Hessian lies in `∂Γ` where it is positive, and it is
the only pair satisfying condition (i) and that almost-everywhere condition. -/
theorem periodicSandpileAEStatement (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd_drift : G.HasZeroDrift) : G.PeriodicSandpileAEStatement := by
  refine ⟨?_, fun c _ => ⟨G.bMatrix_posDef hc c, fun hB U f hU tU => ⟨?_, ?_, ?_⟩⟩⟩
  · rcases isEmpty_or_nonempty F with hF | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun x => isEmptyElim x.2⟩
    · have : Nonempty F := ⟨i₀⟩
      obtain ⟨cQ, -, hhQ⟩ := G.exists_harmonicOffset hc hb hd_drift i₀
      exact ⟨_, hhQ⟩
  · exact hU.ae_exists_isTwiceDifferentiableAt hd
  · exact fun X hX hpos S hS =>
      IsTwiceDifferentiableAt.mem_symBoundary_of_satisfiesQuadraticTests tU hX hpos hS
  · exact fun U' f' hU' hb' =>
      G.eq_of_satisfiesQuadraticTests_of_ae_mem_symBoundary hd hc hb hd_drift hU tU hU' hb'

end PeriodicGraph

end RandomSandpile
