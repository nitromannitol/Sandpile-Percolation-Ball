import SandpilePercolationBall.LocalDensity.Splitting
import SandpilePercolationBall.LocalDensity.SplittingShift
import SandpilePercolationBall.LocalDensity.SplittingMeasurable

/-!
# The good event of the splitting has probability tending to one

The good event `E_m(0)` (`goodRowEvent`) asks for `PerimAt` at the tile of the origin for every
shift `s` of the tiling. By the translation covariance of `PerimAt`, the condition for `s` only
depends on the residue `s mod l ∈ {0, …, l - 1}^d` (`perimAt_shiftConfig_iff_tileResidue`),
and each of these `l^d` conditions has the probability of `PerimAt` at the root `0`, by
stationarity. Hence `E_m(0)` is measurable (`measurableSet_goodRowEvent`), and if `PerimAt` at the
root `0` with threshold `n` has probability tending to one as `n → ∞`, then so does `E_m(0)` as
`m → ∞` (`tendsto_measure_goodRowEvent`), since its threshold `M = ⌈(m + 1) / l⌉ + 1` tends to
infinity.
-/

namespace SandpileBall

open Finset MeasureTheory Filter Topology

variable {d : ℕ} {l : ℕ}

/-- The residue `s mod l`, coordinatewise in `{0, …, l - 1}`. -/
def tileResidue (l : ℕ) (s : Site d) : Site d := fun i => s i % l

/-- The residues `{0, …, l - 1}^d`. -/
def tileResidues (d l : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) l

theorem tileResidue_add_smul_tileIndex (s : Site d) :
    tileResidue l s + (l : ℤ) • tileIndex l s = s := by
  funext i
  simp only [tileResidue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tileIndex_apply]
  exact Int.emod_add_mul_ediv (s i) l

theorem tileResidue_mem_tileResidues (hl : 0 < l) (s : Site d) :
    tileResidue l s ∈ tileResidues d l := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨?_, ?_⟩
  · exact Int.emod_nonneg _ (by exact_mod_cast hl.ne')
  · exact Int.emod_lt_of_pos _ (by exact_mod_cast hl)

/-- `PerimAt` at the tile of the origin for the tiling shifted by `s` only depends on the residue
of `s` modulo `l`. -/
theorem perimAt_shiftConfig_iff_tileResidue (hd : 2 ≤ d) (hl : 0 < l) (ω : Config d)
    (s : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ) :
    PerimAt (shiftConfig s ω) l (tileIndex l (-s)) n C₁ C₂ Cstar ↔
      PerimAt (shiftConfig (tileResidue l s) ω) l (tileIndex l (-tileResidue l s)) n
        C₁ C₂ Cstar := by
  have hs := tileResidue_add_smul_tileIndex (l := l) s
  have hω : shiftConfig s ω =
      shiftConfig ((l : ℤ) • tileIndex l s) (shiftConfig (tileResidue l s) ω) := by
    funext b
    simp only [shiftConfig]
    rw [add_assoc, add_comm ((l : ℤ) • tileIndex l s), hs]
  have hρ : tileIndex l (-s) = tileIndex l (-tileResidue l s) + -tileIndex l s := by
    conv_lhs => rw [← hs]
    rw [neg_add, ← smul_neg, tileIndex_add_smul hl]
  rw [hω, hρ, perimAt_shiftConfig_smul_iff hd hl, neg_add_cancel_right]

/-- The good event `E_m(0)` is measurable. -/
theorem measurableSet_goodRowEvent (l : ℕ) (C₁ C₂ Cstar : ℝ) (m : ℕ) :
    MeasurableSet (goodRowEvent (d := d) l C₁ C₂ Cstar m) := by
  have h : goodRowEvent (d := d) l C₁ C₂ Cstar m = {_ω | 0 < m} ∩ ⋂ s : Site d,
      shiftConfig s ⁻¹' {ω | PerimAt ω l (tileIndex l (-s)) (splitRadius l m) C₁ C₂ Cstar} := by
    ext ω
    simp only [goodRowEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage]
  rw [h]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun s =>
    (measurableSet_perimAt _ _ _ _ _ _).preimage (measurable_shiftConfig s))

/-- By stationarity and covariance, the failure of `PerimAt` at any root for any shifted
configuration has the probability of its failure at the root `0`. -/
theorem measure_not_perimAt_shiftConfig (hd : 2 ≤ d) (hl : 0 < l) (p : unitInterval)
    (v ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ) :
    percolation d p {ω | ¬PerimAt (shiftConfig v ω) l ρ n C₁ C₂ Cstar} =
      percolation d p {ω | ¬PerimAt ω l 0 n C₁ C₂ Cstar} := by
  have h : {ω | ¬PerimAt (shiftConfig v ω) l ρ n C₁ C₂ Cstar} =
      shiftConfig ((l : ℤ) • ρ + v) ⁻¹' {ω | ¬PerimAt ω l 0 n C₁ C₂ Cstar} := by
    ext ω
    have hω : shiftConfig ((l : ℤ) • ρ + v) ω =
        shiftConfig ((l : ℤ) • ρ) (shiftConfig v ω) := by
      funext b
      simp only [shiftConfig, add_assoc]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hω,
      perimAt_shiftConfig_smul_iff hd hl, zero_add]
  rw [h]
  exact (measurePreserving_shiftConfig p _).measure_preimage
    (measurableSet_perimAt _ _ _ _ _ _).compl.nullMeasurableSet

/-- The complement of `E_m(0)` has probability at most `l^d` times the probability that
`PerimAt` fails at the root `0` with threshold `M = ⌈(m + 1) / l⌉ + 1`. -/
theorem measure_compl_goodRowEvent_le (hd : 2 ≤ d) (hl : 0 < l) (p : unitInterval)
    (C₁ C₂ Cstar : ℝ) {m : ℕ} (hm : 0 < m) :
    percolation d p (goodRowEvent l C₁ C₂ Cstar m)ᶜ ≤
      #(tileResidues d l) * percolation d p {ω | ¬PerimAt ω l 0 (splitRadius l m) C₁ C₂ Cstar} := by
  have hsub : (goodRowEvent (d := d) l C₁ C₂ Cstar m)ᶜ ⊆ ⋃ r ∈ tileResidues d l,
      {ω | ¬PerimAt (shiftConfig r ω) l (tileIndex l (-r)) (splitRadius l m) C₁ C₂ Cstar} := by
    intro ω hω
    simp only [goodRowEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, hm, true_and,
      not_forall] at hω
    obtain ⟨s, hs⟩ := hω
    rw [perimAt_shiftConfig_iff_tileResidue hd hl] at hs
    exact Set.mem_biUnion (tileResidue_mem_tileResidues hl s) hs
  calc percolation d p (goodRowEvent l C₁ C₂ Cstar m)ᶜ
      ≤ percolation d p (⋃ r ∈ tileResidues d l,
          {ω | ¬PerimAt (shiftConfig r ω) l (tileIndex l (-r)) (splitRadius l m) C₁ C₂ Cstar}) :=
        measure_mono hsub
    _ ≤ ∑ r ∈ tileResidues d l, percolation d p
          {ω | ¬PerimAt (shiftConfig r ω) l (tileIndex l (-r)) (splitRadius l m) C₁ C₂ Cstar} :=
        measure_biUnion_finset_le _ _
    _ = _ := by
        rw [Finset.sum_congr rfl fun r _ => measure_not_perimAt_shiftConfig hd hl p r _ _ _ _ _,
          Finset.sum_const, nsmul_eq_mul]

theorem tendsto_splitRadius_atTop (hl : 0 < l) : Tendsto (splitRadius l) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨b * l, fun m hm => ?_⟩
  unfold splitRadius
  have : b ≤ (m + l) / l := (Nat.le_div_iff_mul_le hl).2 (by omega)
  omega

/-- **The good event has probability tending to one.** Let `d ≥ 2` and `l ≥ 1`. If `PerimAt` at
the root `0`, with threshold `n` and constants `C₁, C₂, C_*`, has probability tending to one as
`n → ∞`, then the good event `E_m(0)` has probability tending to one as `m → ∞`. -/
theorem tendsto_measure_goodRowEvent (hd : 2 ≤ d) (hl : 0 < l) (p : unitInterval)
    {C₁ C₂ Cstar : ℝ}
    (hperim : Tendsto (fun n => percolation d p {ω | PerimAt ω l 0 n C₁ C₂ Cstar}) atTop (𝓝 1)) :
    Tendsto (fun m => percolation d p (goodRowEvent l C₁ C₂ Cstar m)) atTop (𝓝 1) := by
  have hq : Tendsto (fun n => percolation d p {ω | ¬PerimAt ω l 0 n C₁ C₂ Cstar}) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds hperim (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h
    refine h.congr fun n => ?_
    rw [← prob_compl_eq_one_sub (measurableSet_perimAt _ _ _ _ _ _)]
    rfl
  have hq' := ENNReal.Tendsto.const_mul (hq.comp (tendsto_splitRadius_atTop hl))
    (Or.inr (ENNReal.natCast_ne_top #(tileResidues d l)))
  rw [mul_zero] at hq'
  have hc : Tendsto (fun m => percolation d p (goodRowEvent l C₁ C₂ Cstar m)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq'
      (Eventually.of_forall fun _ => zero_le)
      ((eventually_ge_atTop 1).mono fun m hm =>
        measure_compl_goodRowEvent_le hd hl p C₁ C₂ Cstar hm)
  have h := ENNReal.Tendsto.sub tendsto_const_nhds hc (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h
  refine h.congr fun m => ?_
  rw [← prob_compl_eq_one_sub (measurableSet_goodRowEvent l C₁ C₂ Cstar m).compl, compl_compl]

end SandpileBall
