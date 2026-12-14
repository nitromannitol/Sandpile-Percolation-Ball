import SandpilePercolationBall.LocalDensity.ListMajFields
import SandpilePercolationBall.LocalDensity.ListMajPole

/-!
# The levels of the signal of the poles of a list

Section 7 of the source (S3(d) of the blueprint). For the total pole `F` of a nonzero choice of
frequencies, the norm `N_I(F)` of the last annulus is at least the lower level
`exp(-P₀ - s^{1.3}) / (2 D)^{2d+1}` (by the cut identity at radius `r = D + D / 2` about the left
endpoint of a copy), and every norm `N_i(F)` is at most the upper level `(1 + r) N(m, d)`.

## Main statements

* `exists_listLower`: the lower bound `N_I(F) ≥ listLowerLevel`.
* `simulNorm_listTotalPole_le`: the upper bound `N_i(F) ≤ listUpperLevel`.
-/

open MeasureTheory Finset
open scoped NNReal

namespace SandpileBall

variable {d : ℕ}

/-- The poles of a list lie on the infinite cluster. -/
theorem poleSites_subset_infiniteCluster (ω : Config d) (Z : Finset (Site d)) (m : ℕ) :
    ((poleSites ω Z m : Finset (Site d)) : Set (Site d)) ⊆ infiniteCluster ω := by
  intro x hx
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
  exact (mem_cubeSites.1 hz).2

/-- **The lower bound on the last annulus.** For `D` large, on the list event, for every nonzero
choice of frequencies, the norm `N_I(F)` of the total pole is at least `listLowerLevel`. -/
theorem exists_listLower (Γ : ListEnv d) (Creg : ℝ) (k : ℕ) :
    ∃ D₀ : ℕ, ∀ (Θ : ListData d) (cstar c₁ C G : ℝ) (n : ℕ) (ℓ : ListLabel d) (ω₀ : Config d)
      (σ : ∀ z ∈ ℓ.Z, Site d → ℤ) (g : Site d → Site d → ℝ),
      D₀ ≤ listD Θ n → ListMajHyp Γ Θ cstar c₁ n ℓ ω₀ →
      ListMajNumeric Γ Θ C G Creg cstar k n → RegularAt (listD Θ n) ℓ.o ω₀ Creg k →
      σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq → (∃ z, ∃ hz : z ∈ ℓ.Z, σ z hz ≠ 0) →
      IsNormalizedGreenFunction d Γ.a ω₀ g →
      listLowerLevel Θ n ≤ simulNorm (poleSites ω₀ ℓ.Z Θ.m) g (listFloor d n)
        (listBonds Γ Θ n ℓ ω₀ (annulusCount (listD Θ n))) (listTotalPole ℓ.Z σ) := by
  obtain ⟨D₀, hD₀⟩ := le_simulNorm_of_moment (d := d) (a := Γ.a) Creg k
  refine ⟨D₀, fun Θ cstar c₁ C G n ℓ ω₀ σ g hD hH hnum hreg hσ hne hg => ?_⟩
  obtain ⟨y₀, hy₀, hneut, hmom⟩ := exists_listMoment hH hσ hne
  have hΦ : IsCoordinateLift ω₀ 0 (chosenLift ω₀) := by
    have := (hH.good.lifts fun b => ω₀ b).2
    rwa [overwrite_restrict] at this
  have hmem : y₀ ∈ latticeCube ℓ.o (listD Θ n ^ 2) :=
    mem_latticeCube_of_mem_listStarts hH.valid hH.scale hy₀
  have hDle : listD Θ n ≤ listD Θ n + listD Θ n / 2 := by omega
  have hrle : listD Θ n + listD Θ n / 2 ≤ 2 * listD Θ n := by omega
  have hwr : listD Θ n / 8 ≤ listD Θ n + listD Θ n / 2 := by omega
  have hband := hreg.band y₀ hmem _ hDle hrle
  have hdrop : ∀ x y, OpenAdj ω₀ x y → x ∈ infiniteCluster ω₀ →
      x ∈ cutBand y₀ (listD Θ n + listD Θ n / 2) (listD Θ n / 8) →
        ‖chosenLift ω₀ x - chosenLift ω₀ y‖ ≤ Creg * Real.log (listD Θ n) ^ k :=
    fun x y h1 h2 h3 => hreg.lift_drop _ hΦ y₀ hmem _ hDle hrle x y h1 h2 h3
  have hcb : cutBand y₀ (listD Θ n + listD Θ n / 2) (listD Θ n / 8) ⊆
      annulusUnion (listStarts Θ n ℓ.o) (listD Θ n) (annulusStep (listD Θ n))
        (annulusCount (listD Θ n)) := by
    have hb := hnum.band_le
    exact cutBand_subset_annulusUnion hy₀ (by omega) (by omega)
  exact hD₀ (listD Θ n) hD ω₀ g (chosenLift ω₀) Γ.coord (poleSites ω₀ ℓ.Z Θ.m)
    (listStarts Θ n ℓ.o) (listTotalPole ℓ.Z σ) y₀ _ _ (annulusStep (listD Θ n)) (Γ.B + 5)
    (annulusCount (listD Θ n)) (listFloor d n) _ hg hΦ (poleSites_subset_infiniteCluster _ _ _)
    (listTotalPole_mem_poleSpace hH hσ).1 hDle hrle hwr hcb hneut (protectBound_pos _ _ _) hmom
    hband hdrop

variable {Γ : ListEnv d} {Θ : ListData d} {cstar c₁ : ℝ} {n : ℕ} {ℓ : ListLabel d}
  {ω₀ : Config d} {σ : ∀ z ∈ ℓ.Z, Site d → ℤ}

/-- The floor `R^{-2}` is at most `1` once `R ≥ 1`. -/
theorem listFloor_le_one (hR : 1 ≤ scale d n) : ((listFloor d n : ℝ≥0) : ℝ) ≤ 1 := by
  unfold listFloor
  rw [Real.coe_toNNReal']
  exact max_le (inv_le_one_of_one_le₀ (one_le_pow₀ hR)) zero_le_one

/-- **The upper bound on the norms.** For every `i`, `N_i(F) ≤ (1 + r) N(m, d)`. -/
theorem simulNorm_listTotalPole_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (ha : 0 < Γ.a) {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d Γ.a ω₀ g) (i : ℕ) :
    simulNorm (poleSites ω₀ ℓ.Z Θ.m) g (listFloor d n) (listBonds Γ Θ n ℓ ω₀ i)
      (listTotalPole ℓ.Z σ) ≤ listUpperLevel Θ n := by
  have hsup : siteSupSeminorm (poleSites ω₀ ℓ.Z Θ.m) (listTotalPole ℓ.Z σ) ≤
      majorantDegree d Θ.m :=
    siteSupSeminorm_le (Nat.cast_nonneg _) fun y _ => abs_listTotalPole_le hH hσ y
  have hcard : ℓ.Z.card ≤ listN Θ n :=
    (Finset.card_le_card hH.label.subset_centres).trans
      ((Finset.card_image_le (s := Finset.range (listN Θ n))).trans (Finset.card_range _).le)
  have hS : ((poleSites ω₀ ℓ.Z Θ.m).card : ℝ) ≤ listRank Θ n :=
    Nat.cast_le.2 (card_poleSites_le ω₀ hcard)
  refine (simulNorm_le_of_open (κ := listFloor d n) hH.two_le_d ha hg
    (poleSites_subset_infiniteCluster _ _ _)
    (fun e he => ⟨(mem_annulusBonds.1 he).1, (mem_annulusBonds.1 he).2.1⟩)
    (listTotalPole ℓ.Z σ)).trans ?_
  unfold listUpperLevel
  exact mul_le_mul (add_le_add (listFloor_le_one hH.scale.one_le) hS) hsup
    (apply_nonneg _ _) (by positivity)

end SandpileBall
