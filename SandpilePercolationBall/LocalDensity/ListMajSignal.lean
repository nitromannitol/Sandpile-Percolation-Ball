import SandpilePercolationBall.LocalDensity.ListMajFields
import SandpilePercolationBall.LocalDensity.ListMajPole
import SandpilePercolationBall.LocalDensity.ListMajWitness

/-!
# The signal of the poles of a list

Section 7 of the source (S3(d) of the blueprint). Let `ω₀` be a configuration of the list event of
a label, `σ` a choice of frequencies of the majorants, not all zero, and `F` the total pole. By
(protect) and the cut identity at radius `r = 3 D / 2` about the left endpoint of a copy with a
nonzero choice, the norm `N_I(F)` of the last annulus is at least
`L = exp(-P₀ - s^{1.3}) / (2 D)^{2d+1}`, which exceeds the floor `R^{-2} ‖F‖_∞`. By (simul) at the
index `i` of the label, the witness lemma gives a level `W = N_{i+1}(F) ≥ L` and an open bond `e₀`
of `V` in the annulus `A_{i+1}`, with the cube `Q_{D^{0.84}}(e₀)` inside `A_i`, where the potential
`u = ∑_y g(·, y) F(y)` has drop `W` across `e₀` and drops at most `32 (r + 1) W` across the open
bonds near `A_i`, and at most `32 B (r + 1) W` across the bits (along their bypasses). The unit
current bound gives `W ≤ (1 + r) N(m, d)`.

## Main definitions

* `FiniteFSignal`: the signal hypothesis of (finiteF).

## Main statements

* `exists_listSignal`: the signal hypothesis and the bounds on the level `W`.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **The signal hypothesis of (finiteF)** for the setup `S` on `ω₀`, with the Green conductivity
`a`, the bypass length `B` and the constant `C`. -/
def FiniteFSignal (a : ℝ) (B : ℕ) (C : ℝ) (S : FiniteFSetup d) (ω₀ : Config d) : Prop :=
  ∃ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d a ω₀ g ∧
    ∃ e₀ : Bond d, ω₀ e₀ = true ∧ e₀.1 ∈ infiniteCluster ω₀ ∧
      S.signalCube e₀.1 ⊆ (S.A' : Set (Site d)) ∧
      (∀ x ∈ S.signalCube e₀.1, ∀ z ∈ S.Z, S.f z x = 0) ∧ 0 < S.W ∧
      S.W / S.polylog C ≤ |bondDiff ((infiniteCluster ω₀).indicator fun x =>
        ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y) e₀| ∧
      (∀ e : Bond d, ω₀ e = true →
        (e.1 ∈ S.signalCube e₀.1 ∨ e.1 + unitVec e.2 ∈ S.signalCube e₀.1) →
        |bondDiff ((infiniteCluster ω₀).indicator fun x =>
          ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y) e| ≤ S.polylog C * S.W) ∧
      ∀ e ∈ S.bits B ω₀, |bondDiff ((infiniteCluster ω₀).indicator fun x =>
          ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y) e| ≤ S.polylog C * S.W

section Signal

variable {Γ : ListEnv d} {Θ : ListData d} {cstar c₁ C G Creg : ℝ} {k n : ℕ} {ℓ : ListLabel d}
  {ω₀ : Config d} {σ : ∀ z ∈ ℓ.Z, Site d → ℤ}

/-- The `K'`-neighbourhoods of the annuli, `K' = B + 5`, avoid the cubes `Q_{m+1}(z)` of the
centres. -/
private theorem four_lt (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) :
    4 * (Θ.m + 1 + (Γ.B + 5)) + listD Θ n < 4 * listD Θ n := by
  have h := hH.loc_le
  have hm : Θ.m ≤ listLocRadius Γ Θ := by
    unfold listLocRadius
    have := Nat.le_mul_of_pos_left Θ.m (by omega : 0 < torsionRadius d Γ.A + Γ.A + 2)
    omega
  omega

/-- **The signal hypothesis from the comparable scale.** If `N_i(F) ≤ 32 (r + 1) W` for
`W = N_{i+1}(F)` and the floor is dominated by `N_I(F)`, the signal hypothesis of (finiteF) holds
at the level `W`. -/
theorem finiteFSignal_of_simul (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq)
    (hnum : ListMajNumeric Γ Θ C G Creg cstar k n) {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d Γ.a ω₀ g) {W : ℝ}
    (hsimul : simulNorm (poleSites ω₀ ℓ.Z Θ.m) g (listFloor d n) (listBonds Γ Θ n ℓ ω₀ ℓ.i)
      (listTotalPole ℓ.Z σ) ≤ 32 * ((listRank Θ n : ℝ) + 1) * simulNorm
        (poleSites ω₀ ℓ.Z Θ.m) g (listFloor d n) (listBonds Γ Θ n ℓ ω₀ (ℓ.i + 1))
        (listTotalPole ℓ.Z σ))
    (hW : W = simulNorm (poleSites ω₀ ℓ.Z Θ.m) g (listFloor d n)
      (listBonds Γ Θ n ℓ ω₀ (ℓ.i + 1)) (listTotalPole ℓ.Z σ))
    (hfloor : (listFloor d n : ℝ) * siteSupSeminorm (poleSites ω₀ ℓ.Z Θ.m) (listTotalPole ℓ.Z σ) <
      simulNorm (poleSites ω₀ ℓ.Z Θ.m) g (listFloor d n)
        (listBonds Γ Θ n ℓ ω₀ (annulusCount (listD Θ n))) (listTotalPole ℓ.Z σ)) :
    FiniteFSignal Γ.a Γ.B C (listSetup Γ Θ n ℓ σ W) ω₀ := by
  classical
  have hlr := hH.loc_le
  obtain ⟨u, hu⟩ : ∃ u : Site d → ℝ, u = (infiniteCluster ω₀).indicator fun x =>
      ∑ y ∈ poleSites ω₀ ℓ.Z Θ.m, g x y * listTotalPole ℓ.Z σ y := ⟨_, rfl⟩
  obtain ⟨e₀, he₀, hcube, hW0, hdiff, -, hnear, hwalk⟩ := exists_witness_of_simulNorm_le
    (K := Γ.B + 5) (ρ := ⌈(listD Θ n : ℝ) ^ (0.84 : ℝ)⌉₊) (B := Γ.B)
    (I := annulusCount (listD Θ n)) (Z := listStarts Θ n ℓ.o) (D := listD Θ n)
    (L₀ := annulusStep (listD Θ n)) hH.label.index_lt hnum.signal_le (by omega) hsimul hfloor hW
    hu
  have hpot : (infiniteCluster ω₀).indicator (fun x => ∑ z ∈ (listSetup Γ Θ n ℓ σ W).Z,
      ∑ y ∈ (listSetup Γ Θ n ℓ σ W).cube, g x y * (((listSetup Γ Θ n ℓ σ W).f z y : ℤ) : ℝ)) =
        u := by
    rw [hu]
    congr 1
    funext x
    exact sum_sum_mul_eq_listTotalPole hH hσ g x
  have hc0 : (0 : ℝ) ≤ 32 * ((listRank Θ n : ℝ) + 1) := by positivity
  have hP := hnum.rank_le
  have hcP : 32 * ((listRank Θ n : ℝ) + 1) ≤ Real.log (listD Θ n) ^ C := by
    refine le_trans ?_ hP
    exact le_mul_of_one_le_left hc0 (by exact_mod_cast Nat.le_add_left 1 Γ.B)
  have hBP : (Γ.B : ℝ) * (32 * ((listRank Θ n : ℝ) + 1)) ≤ Real.log (listD Θ n) ^ C :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hc0) hP
  refine ⟨g, hg, e₀, (mem_annulusBonds.1 he₀).1, (mem_annulusBonds.1 he₀).2.1, ?_, ?_, hW0, ?_,
    ?_, ?_⟩
  · intro x hx
    have hn := annulusUnion_subset_annulusNbhd (K := Γ.B + 5) _ (hcube hx)
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨mem_siteCubeAt_of_mem_annulusNbhd hH.valid hH.scale (by omega) (by omega) hn, hcube hx⟩)
  · intro x hx z hz
    by_contra hne
    have hx1 := (mem_cubeSites.1 (listSetup_mem_cubeSites hσ hz hne)).1
    exact notMem_annulusNbhd_of_mem_listCentres (by have := hH.five_le_K; omega) hH.valid
      (four_lt hH) (hH.label.subset_centres hz) hx1 _ _
      (annulusUnion_subset_annulusNbhd _ (hcube hx))
  · rw [hpot, hdiff]
    exact div_le_self hW0.le hnum.one_le_polylog
  · intro e he hx
    rw [hpot]
    exact (hnear e he hx).trans (mul_le_mul_of_nonneg_right hcP hW0.le)
  · intro e he
    rw [hpot]
    have he' : e ∈ listBits Γ Θ n ℓ ω₀ := he
    obtain ⟨hr, -⟩ := mem_retainedBondsInCluster.1 he'
    obtain ⟨-, p, hp⟩ := mem_retainedBonds.1 hr
    have hann := mem_annulusUnion_of_mem_listRevealSet (fst_mem_listRevealSet_of_mem_listBits he')
    have h1 := hwalk e.1 hann _ (p.mapLe (openGraph_mono fun b h =>
      apply_eq_true_of_overwrite_false h fun _ _ => rfl)) (by rwa [SimpleGraph.Walk.length_mapLe])
    have h2 : |bondDiff u e| ≤ Γ.B * (32 * ((listRank Θ n : ℝ) + 1) * W) := h1
    refine h2.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBP hW0.le

end Signal

/-- **The signal of the poles of a list** and the bounds on its level `W`: for `D` large, on the
list event, for every choice of frequencies not all zero, the signal hypothesis of (finiteF) holds
with a level `W`, `|log W| ≤ (log R)^{0.9}` and `D^{100 d} ≤ |b₀ + h| W ≤ exp((log D)^{1.9})`. -/
theorem exists_listSignal (Γ : ListEnv d) (Creg : ℝ) (k : ℕ) :
    ∃ D₀ : ℕ, ∀ (Θ : ListData d) (cstar c₁ C G : ℝ) (n : ℕ) (ℓ : ListLabel d) (ω₀ : Config d)
      (σ : ∀ z ∈ ℓ.Z, Site d → ℤ),
      D₀ ≤ listD Θ n → 0 < Γ.a → ListMajHyp Γ Θ cstar c₁ n ℓ ω₀ →
      ListMajNumeric Γ Θ C G Creg cstar k n → RegularAt (listD Θ n) ℓ.o ω₀ Creg k →
      σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq → (∃ z, ∃ hz : z ∈ ℓ.Z, σ z hz ≠ 0) →
      cstar / 2 * scale d n ≤ ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖ →
      ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖ ≤ C * scale d n →
      ∃ W : ℝ, FiniteFSignal Γ.a Γ.B C (listSetup Γ Θ n ℓ σ W) ω₀ ∧
        |Real.log W| ≤ Real.log (scale d n) ^ (0.9 : ℝ) ∧
        (listD Θ n : ℝ) ^ (100 * d) ≤
          ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖ * W ∧
        ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖ * W ≤
          Real.exp (Real.log (listD Θ n) ^ (1.9 : ℝ)) := by
  obtain ⟨D₀, hD₀⟩ := exists_listLower Γ Creg k
  refine ⟨D₀, fun Θ cstar c₁ C G n ℓ ω₀ σ hD ha hH hnum hreg hσ hne hlo hhi => ?_⟩
  obtain ⟨g, hg, hsimul⟩ := hH.good.simul
  have hlow := hD₀ Θ cstar c₁ C G n ℓ ω₀ σ g hD hH hnum hreg hσ hne hg
  have hsim := hsimul _ (listTotalPole_mem_poleSpace hH hσ)
  have hsup : siteSupSeminorm (poleSites ω₀ ℓ.Z Θ.m) (listTotalPole ℓ.Z σ) ≤
      majorantDegree d Θ.m :=
    siteSupSeminorm_le (Nat.cast_nonneg _) fun y _ => abs_listTotalPole_le hH hσ y
  have hfl := hnum.floor_lt
  have hfl0 : 0 ≤ (listFloor d n : ℝ) * majorantDegree d Θ.m := by positivity
  have hlpos : 0 < listLowerLevel Θ n := hfl0.trans_lt hfl
  have hfloor : (listFloor d n : ℝ) * siteSupSeminorm (poleSites ω₀ ℓ.Z Θ.m)
      (listTotalPole ℓ.Z σ) < simulNorm (poleSites ω₀ ℓ.Z Θ.m) g (listFloor d n)
        (listBonds Γ Θ n ℓ ω₀ (annulusCount (listD Θ n))) (listTotalPole ℓ.Z σ) :=
    ((mul_le_mul_of_nonneg_left hsup (NNReal.coe_nonneg _)).trans_lt hfl).trans_le hlow
  obtain ⟨W, hW⟩ : ∃ W, W = simulNorm (poleSites ω₀ ℓ.Z Θ.m) g (listFloor d n)
      (listBonds Γ Θ n ℓ ω₀ (ℓ.i + 1)) (listTotalPole ℓ.Z σ) := ⟨_, rfl⟩
  have hWlow : listLowerLevel Θ n ≤ W := by
    refine hlow.trans ?_
    rw [hW]
    exact simulNorm_mono (annulusBonds_anti (by have := hH.label.index_lt; omega)) _
  have hWup : W ≤ listUpperLevel Θ n := hW ▸ simulNorm_listTotalPole_le hH hσ ha hg _
  have hWpos : 0 < W := hlpos.trans_le hWlow
  have hup0 : 0 ≤ listUpperLevel Θ n := hWpos.le.trans hWup
  have hn0 := norm_nonneg (listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o)
  refine ⟨W, finiteFSignal_of_simul hH hσ hnum hg (hW ▸ hsim) hW hfloor, ?_, ?_, ?_⟩
  · rw [abs_le]
    refine ⟨?_, (Real.log_le_log hWpos hWup).trans hnum.log_upper⟩
    have := Real.log_le_log hlpos hWlow
    linarith [hnum.log_lower]
  · calc (listD Θ n : ℝ) ^ (100 * d) ≤ cstar / 2 * scale d n * listLowerLevel Θ n :=
          hnum.band_lower
      _ ≤ _ * listLowerLevel Θ n := mul_le_mul_of_nonneg_right hlo hlpos.le
      _ ≤ _ * W := mul_le_mul_of_nonneg_left hWlow hn0
  · calc _ ≤ ‖listSlope Θ ℓ ℓ.z₀ + listTangentSlope Γ Θ n ℓ.o‖ * listUpperLevel Θ n :=
          mul_le_mul_of_nonneg_left hWup hn0
      _ ≤ C * scale d n * listUpperLevel Θ n := mul_le_mul_of_nonneg_right hhi hup0
      _ ≤ _ := hnum.band_upper

end SandpileBall
