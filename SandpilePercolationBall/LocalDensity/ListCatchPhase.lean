import SandpilePercolationBall.LocalDensity.ListCatchScale

/-!
# Phases under a change of lift, and the index of `(simul)` for the lists

Two coordinate lifts differing by a constant vector `c` on the infinite cluster give phases
`r_z` differing by the constant `⟨b, c⟩` (`testPhase_add_const`). For the poles supported on the
sets `S_z`, `z ∈ Z`, with `#Z ≤ N`, some index `i < I = ⌊D^{0.02}⌋` satisfies the comparison
`N_i ≤ 32 (r + 1) N_{i+1}` of `(simul)` at a large scale (`exists_simul_index_poleSpace`).

## Main statements

* `testPhase_add_const`: the phase under a constant change of lift.
* `exists_simul_index_poleSpace`: the index of `(simul)` for the poles of a list.
-/

open Finset
open scoped RealInnerProductSpace NNReal

namespace SandpileBall

variable {d : ℕ}

/-- **The phase under a constant change of lift.** If `Ψ = Φ + c` on the infinite cluster, then
the phase `r_z` computed with `Ψ`, shifted by `⟨b, c⟩`, is the phase computed with `Φ`. -/
theorem testPhase_add_const {ω : Config d} {Φ Ψ : Site d → Space d} {c : Space d}
    (h : ∀ x ∈ infiniteCluster ω, Ψ x = Φ x + c) (H : Site d → ℝ) (t : ℝ) (A m : ℕ)
    (z : Site d) (b : Space d) :
    (fun x => testPhase ω H Ψ t A m z b x + ((⟪b, c⟫ : ℝ) : UnitAddCircle)) =
      testPhase ω H Φ t A m z b := by
  funext x
  have hx : (x : Site d) ∈ infiniteCluster ω := (mem_cubeSites.1 x.2).2
  simp only [testPhase, h _ hx, inner_add_right]
  rw [← AddCircle.coe_add]
  congr 1
  ring

/-- The floor `R^{-2}` of the norms is positive. -/
theorem listFloor_pos {n : ℕ} (hR : 0 < scale d n) : 0 < listFloor d n := by
  unfold listFloor
  exact Real.toNNReal_pos.2 (inv_pos.2 (pow_pos hR 2))

/-- The poles of a list with at most `N` centres are carried by at most `r = N (2m + 3)^d`
sites. -/
theorem card_poleSites_le (ω : Config d) {Θ : ListData d} {n : ℕ} {Z : Finset (Site d)}
    (hZ : Z.card ≤ listN Θ n) : (poleSites ω Z Θ.m).card ≤ listRank Θ n := by
  have h1 : ∀ z ∈ Z, (cubeSites ω z (Θ.m + 1)).card ≤ (2 * Θ.m + 3) ^ d := by
    intro z _
    classical
    calc (cubeSites ω z (Θ.m + 1)).card ≤ (siteCubeAt z (Θ.m + 1)).card := card_filter_le _ _
      _ = (2 * Θ.m + 3) ^ d := by rw [card_siteCubeAt]; ring_nf
  calc (poleSites ω Z Θ.m).card ≤ ∑ z ∈ Z, (cubeSites ω z (Θ.m + 1)).card := card_biUnion_le
    _ ≤ ∑ _z ∈ Z, (2 * Θ.m + 3) ^ d := sum_le_sum h1
    _ = Z.card * (2 * Θ.m + 3) ^ d := by rw [sum_const, smul_eq_mul]
    _ ≤ listRank Θ n := Nat.mul_le_mul_right _ hZ

/-- **The index of `(simul)` for the poles of a list.** Let `d ≥ 2`, `a > 0` and `g` the
normalized Green function. At a large scale, for at most `N` centres `Z` and every start `o`,
some index `i < I = ⌊D^{0.02}⌋` satisfies `N_i f ≤ 32 (r + 1) N_{i+1} f` for all poles `f`
supported on the sets `S_z`, neutral on each, where `N_i` is the norm with floor `R^{-2}` on the
open bonds of the infinite cluster within sup distance `B + 5` of the annuli `A_i` about the
starts of the copies of the list. -/
theorem exists_simul_index_poleSpace (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) {ω : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {Θ : ListData d}
    {n : ℕ} (hs : ListScaleGood Θ n) {Z : Finset (Site d)} (hZ : Z.card ≤ listN Θ n)
    (o : Site d) (B : ℕ) :
    ∃ i < annulusCount (listD Θ n), ∀ f ∈ poleSpace ω Z Θ.m,
      simulNorm (poleSites ω Z Θ.m) g (listFloor d n)
          (annulusBonds ω (listStarts Θ n o) (listD Θ n) (annulusStep (listD Θ n)) B i) f ≤
        32 * (listRank Θ n + 1) * simulNorm (poleSites ω Z Θ.m) g (listFloor d n)
          (annulusBonds ω (listStarts Θ n o) (listD Θ n) (annulusStep (listD Θ n)) B (i + 1))
          f := by
  have hR : 0 < scale d n := lt_of_lt_of_le one_pos hs.one_le
  have hκ := listFloor_pos (d := d) (n := n) hR
  have hcard : (poleSites ω Z Θ.m).card ≤ listRank Θ n := card_poleSites_le ω hZ
  have h𝒱 : ∀ f ∈ poleSpace ω Z Θ.m, ∀ y ∉ poleSites ω Z Θ.m, f y = 0 :=
    fun f hf y hy => hf.1 y hy
  have hS : ((poleSites ω Z Θ.m : Finset (Site d)) : Set (Site d)) ⊆ infiniteCluster ω := by
    intro x hx
    obtain ⟨z, _, hz⟩ := mem_biUnion.1 (Finset.mem_coe.1 hx)
    exact (mem_cubeSites.1 hz).2
  have hr : Module.finrank ℝ (poleSpace ω Z Θ.m) ≤ listRank Θ n :=
    (finrank_le_card_of_forall_notMem_eq_zero h𝒱).trans hcard
  have hκR : ((listFloor d n : ℝ≥0) : ℝ) = (scale d n ^ 2)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.2 (sq_nonneg _))
  have hκpos : (0 : ℝ) < (scale d n ^ 2)⁻¹ := inv_pos.2 (pow_pos hR 2)
  refine exists_simul_index_annulusBonds hd ha hg hS h𝒱 hκ hr ?_
  rw [hκR]
  refine lt_of_le_of_lt ?_ hs.simul
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  gcongr

end SandpileBall
