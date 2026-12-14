import SandpilePercolationBall.LocalDensity.ListMajConstruct
import SandpilePercolationBall.LocalDensity.ListMajGeom
import SandpilePercolationBall.LocalDensity.ListMajLocal

/-!
# The majorants bound the indicator of the list event

Section 7 of the source (S2 of the blueprint). Let `ω₀` be a configuration of the list event of a
label, and `ω` a completion of its reveal. The bits lie in the annuli, far from the centres, and
the reveal does not change the infinite cluster, so `ω` and `ω₀` have the same labelled graph in
`Q_{R_loc}(z)` for every centre `z`. Hence the phase `r_z = t τ_z - (H + b_z · Φ)` of `ω`, with the
chosen lift `Φ` of `ω` (a coordinate lift, by the list event of `ω₀`), lies in the local group of
`ω₀`, and the factor of `z` in the product of the majorants is `p_z(r_z) ≥ 0`. If moreover `ω` is
in the list event, then `r_z + c ∈ B_z(η)` for some constant `c`, so `p_z(r_z) = p_z(r_z + c) ≥ 1`.

## Main statements

* `listMajorant_indicator_le`: the indicator of the list event on the completions of the reveal is
  at most the real part of the product of the majorants.
-/

open MeasureTheory Complex Finset
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ} {Γ : ListEnv d} {Θ : ListData d} {cstar c₁ : ℝ} {n : ℕ} {ℓ : ListLabel d}
  {ω₀ : Config d}

private theorem listLocRadius_facts (hm : 1 ≤ Θ.m) :
    torsionRadius d Γ.A * Θ.m + 1 ≤ listLocRadius Γ Θ ∧ Γ.A * Θ.m ≤ listLocRadius Γ Θ ∧
      Θ.m + 2 ≤ listLocRadius Γ Θ := by
  have : (torsionRadius d Γ.A + Γ.A + 2) * Θ.m =
      torsionRadius d Γ.A * Θ.m + Γ.A * Θ.m + 2 * Θ.m := by ring
  simp only [listLocRadius]
  omega

/-- The sites of the cubes about a centre, of radius at most `D`, lie in `Q_{D²}(o)`. -/
private theorem mem_siteCubeAt_of_mem_latticeCube_listCentres (hK : 1 ≤ Γ.K)
    (hΘ : Θ.IsValid Γ) (hs : ListScaleGood Θ n) (hD : 2 ≤ listD Θ n) {r : ℕ}
    (hr : r ≤ listD Θ n) {o z y : Site d}
    (hz : z ∈ listCentres Γ Θ n o) (hy : y ∈ latticeCube z r) :
    y ∈ siteCubeAt o (listD Θ n ^ 2) := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨h0, h4⟩ := listPosAt_bounds hK hΘ hs (Finset.mem_range.1 ht)
  refine mem_siteCubeAt.2 fun i => ?_
  have h1 := hy i
  have h2 : |(axisPoint (listPosAt Γ Θ n t) : Site d) i| ≤ |listPosAt Γ Θ n t| := by
    by_cases h : (i : ℕ) = 0 <;> simp [axisPoint, h]
  rw [abs_of_nonneg h0] at h2
  simp only [listCentre, Pi.add_apply] at h1
  have h3 := abs_sub_le (y i) (o i + (axisPoint (listPosAt Γ Θ n t) : Site d) i) (o i)
  rw [add_sub_cancel_left] at h3
  have hD2 : (2 : ℤ) ≤ listD Θ n := by exact_mod_cast hD
  have hD0 : (0 : ℤ) ≤ listD Θ n := by linarith
  have hr' : (r : ℤ) ≤ listD Θ n := by exact_mod_cast hr
  have h5 := mul_le_mul_of_nonneg_left hD2 hD0
  have h6 : |(axisPoint (listPosAt Γ Θ n t) : Site d) i| ≤ listPosAt Γ Θ n t := h2
  push_cast
  nlinarith

private theorem sameLabeledGraph_listBits (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (x : listBits Γ Θ n ℓ ω₀ → Bool) {z : Site d} (hz : z ∈ ℓ.Z) :
    SameLabeledGraph (latticeCube z (listLocRadius Γ Θ))
      (overwrite ω₀ (listBits Γ Θ n ℓ ω₀) x) ω₀ := by
  have hlt : 4 * (listLocRadius Γ Θ + 1) + listD Θ n < 4 * listD Θ n := by
    have := hH.loc_le
    omega
  refine sameLabeledGraph_overwrite x (fun e he _ => ?_)
    (infiniteCluster_overwrite_retainedBondsInCluster x)
  exact (notMem_latticeCube_of_mem_listBits (by have := hH.five_le_K; omega) hH.valid hlt he
    (hH.label.subset_centres hz)).2

private theorem dist_lt_of_mem_latticeCube (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) {z y : Site d}
    (hz : z ∈ ℓ.Z) (hy : y ∈ latticeCube z (Γ.A * Θ.m)) :
    dist (toEuclidean y) (scale d n • Θ.X₀) < scale d n * Θ.ρ := by
  have hAm := (listLocRadius_facts (Γ := Γ) hH.valid.one_le_m).2.1
  have hD := hH.loc_le
  have hy' := mem_siteCubeAt_of_mem_latticeCube_listCentres (by have := hH.five_le_K; omega)
    hH.valid hH.scale (by omega) (by omega) (hH.label.subset_centres hz) hy
  have h1 := norm_sub_le_of_mem_siteCubeAt_sq hH.scale hy'
  have h2 := hH.label.margin
  have h3 : 0 < Θ.δ * scale d n := mul_pos hH.valid.δ_pos (by linarith [hH.scale.one_le])
  have h4 := dist_triangle (toEuclidean y) (toEuclidean ℓ.o) (scale d n • Θ.X₀)
  have h5 : dist (toEuclidean y) (toEuclidean ℓ.o) = ‖toEuclidean y - toEuclidean ℓ.o‖ :=
    dist_eq_norm _ _
  linarith

/-- The factor of a centre is the real majorant of its phase, which is at least `1` when the
completion is in the list event. -/
private theorem listFactor_spec (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (x : listBits Γ Θ n ℓ ω₀ → Bool) {z : Site d} (hz : z ∈ ℓ.Z) :
    ∃ p : ℝ, 0 ≤ p ∧ (overwrite ω₀ (listBits Γ Θ n ℓ ω₀) x ∈ listGood Γ Θ ℓ n → 1 ≤ p) ∧
      ∑ g ∈ (listMajorant Γ Θ ω₀).freq z, (listMajorant Γ Θ ω₀).coeff z g *
        listChar chosenLift Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n) (siteCubeAt ℓ.o (listD Θ n ^ 2))
          ((listMajorant Γ Θ ω₀).offset z) (listSlope Θ ℓ z) g
            (overwrite ω₀ (listBits Γ Θ n ℓ ω₀) x) = (p : ℂ) := by
  have hd : 0 < d := by have := hH.two_le_d; omega
  have hm := hH.valid.one_le_m
  obtain ⟨hR1, hRA, hR2⟩ := listLocRadius_facts (Γ := Γ) hm
  have hD := hH.loc_le
  set ω := overwrite ω₀ (listBits Γ Θ n ℓ ω₀) x with hω
  have hloc : SameLabeledGraph (latticeCube z (listLocRadius Γ Θ)) ω ω₀ :=
    sameLabeledGraph_listBits hH x hz
  have hball : ∀ y ∈ latticeCube z (Γ.A * Θ.m), y ∈ infiniteCluster ω₀ →
      y ∈ clusterBallAt ω (scale d n • Θ.X₀) (scale d n * Θ.ρ) := fun y hy hy0 =>
    mem_clusterBallAt.2 ⟨dist_lt_of_mem_latticeCube hH hz hy,
      (hloc.2 y (latticeCube_mono hRA hy)).2 hy0⟩
  set r : cubeSites ω₀ z (Θ.m + 1) → UnitAddCircle := fun y =>
    ((Θ.t * localTorsion ω₀ Γ.A Θ.m z y - (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n) y +
      ⟪listSlope Θ ℓ z, chosenLift ω y⟫) : ℝ) : UnitAddCircle) with hr_def
  have hr : r ∈ torusAnnihilator (localLattice ω₀ z Θ.m Γ.A) :=
    listPhase_mem_torusAnnihilator hd hm hloc le_rfl (hH.good.lifts x).2 hball (listSlope Θ ℓ z)
  have hsum := listMajorant_sum_eq_majorant hr
    (χ := fun g => listChar chosenLift Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n)
      (siteCubeAt ℓ.o (listD Θ n ^ 2)) ((listMajorant Γ Θ ω₀).offset z) (listSlope Θ ℓ z) g ω)
    (fun g hg => listChar_eq_mFourier chosenLift Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n)
      (fun y hy => mem_siteCubeAt_of_mem_cubeSites (by have := hH.five_le_K; omega) hH.valid
        hH.scale (by omega) (hH.label.subset_centres hz) hy) _ (listSlope Θ ℓ z)
      (fun y hy => listMajorant_freq_support hg hy) ω)
  refine ⟨_, majorant_nonneg _ _ _ _ _ _ _, fun hgood => ?_, hsum⟩
  obtain ⟨c, hc⟩ := (show ListGood Γ Θ ℓ n ω from hgood).centre z hz |>.2.2.2.2
  have hτ := localTorsion_eq_of_sameLabeledGraph hloc hR1
  have heq : (fun y : cubeSites ω z (Θ.m + 1) =>
      ((Θ.t * localTorsion ω₀ Γ.A Θ.m z y - (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n) y +
        ⟪listSlope Θ ℓ z, chosenLift ω y⟫) : ℝ) : UnitAddCircle) + (c : UnitAddCircle)) =
      fun y => testPhase ω (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n)) (chosenLift ω) Θ.t
        Γ.A Θ.m z (listSlope Θ ℓ z) y + (c : UnitAddCircle) := by
    funext y
    simp only [testPhase, hτ]
    congr 2
    ring
  have hu := mem_testEvent_of_sameLabeledGraph hloc hR2 (R := listLocRadius Γ Θ)
    (u := fun y => ((Θ.t * localTorsion ω₀ Γ.A Θ.m z y -
      (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n) y + ⟪listSlope Θ ℓ z, chosenLift ω y⟫) : ℝ) :
        UnitAddCircle) + (c : UnitAddCircle)) (by rw [heq]; exact hc)
  have h1 := indicator_le_majorant (ω := ω₀) (z := z) (A := Γ.A) (lam := Θ.lam)
    hH.one_le_A hH.valid.six_le (majorantDegree_spec hd Θ.m) (r + fun _ => (c : UnitAddCircle))
  have hu' : r + (fun _ => (c : UnitAddCircle)) ∈ testEvent ω₀ z Θ.m Θ.lam Θ.η := hu
  rw [Set.indicator_of_mem hu', Pi.one_apply, majorant_add_const hr c] at h1
  exact h1

/-- **The majorants bound the indicator of the list event** on every completion of the reveal. -/
theorem listMajorant_indicator_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (x : listBits Γ Θ n ℓ ω₀ → Bool) :
    (listGood Γ Θ ℓ n).indicator 1 (overwrite ω₀ (listBits Γ Θ n ℓ ω₀) x) ≤
      (∏ z ∈ ℓ.Z, ∑ g ∈ (listMajorant Γ Θ ω₀).freq z, (listMajorant Γ Θ ω₀).coeff z g *
        listChar chosenLift Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n) (siteCubeAt ℓ.o (listD Θ n ^ 2))
          ((listMajorant Γ Θ ω₀).offset z) (listSlope Θ ℓ z) g
            (overwrite ω₀ (listBits Γ Θ n ℓ ω₀) x)).re := by
  choose! p hp0 hp1 hp using fun z (hz : z ∈ ℓ.Z) => listFactor_spec hH x hz
  rw [Finset.prod_congr rfl hp, ← Complex.ofReal_prod, Complex.ofReal_re]
  by_cases hω : overwrite ω₀ (listBits Γ Θ n ℓ ω₀) x ∈ listGood Γ Θ ℓ n
  · rw [Set.indicator_of_mem hω, Pi.one_apply]
    calc (1 : ℝ) = ∏ _z ∈ ℓ.Z, (1 : ℝ) := by simp
      _ ≤ ∏ z ∈ ℓ.Z, p z := Finset.prod_le_prod₀ (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
        (fun z hz => hp1 z hz hω)
  · rw [Set.indicator_of_notMem hω]
    exact Finset.prod_nonneg hp0

end SandpileBall
