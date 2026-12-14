import SandpilePercolationBall.Percolation.CancelFiniteCore
import SandpilePercolationBall.Percolation.CancelFiniteBridge
import SandpilePercolationBall.Percolation.CancelRegularEvent
import SandpilePercolationBall.Percolation.BondSupplyEnvironment
import SandpilePercolationBall.Percolation.Uniqueness
import SandpilePercolationBall.Walk.Diffusivity
import SandpilePercolationBall.Main.Statement

/-!
# The estimate `(cancel)` for `(finiteF)`

Section 5 of the proof, Proposition `(cancel)` for the phase of `(finiteF)`,
`F = ∑_z ⟨f_z, H + b_z · Φ⟩`, where `H` is the tangent solution on the cluster ball of radius
`R ρ` about `R X₀`. Take the reveal in the first coordinate direction of the setup, with the
reference `ω₀`. On the cube `Q_{D²}(o')` the phase is `⟨f, H⟩ + ∑_z ⟨f_z, b_z · Φ⟩` with the total
pole `f = ∑_z f_z` (`finiteFPhase_eq_add`); the display `(signal)` of `f` at level `W` is a signal
witness of the reveal (`FiniteFData.exists_signalWitness`), and `cancel_finite_reveal` bounds the
conditional characteristic function of this phase given the reveal by `exp (-D^{0.1})`.

## Main statements

* `cancel_finite`: the estimate `(cancel)` for `(finiteF)`, for regularity events `Reg` whose
  members are regular references of the reveals.
* `cancelFiniteInput_cancelReg`: the estimate for the regularity events `cancelReg`.
* `cancelFiniteInput_of_goodCube`: the estimate for the regularity events `cancelReg` at the
  conductivity `a = θ(p) κ`, for all supply data, bypass lengths and constants, when the
  good-cube estimate holds (so that `θ(p) > 0`).
-/

open Finset Filter

namespace SandpileBall

variable {d : ℕ}

/-- Under the hypotheses of `(finiteF)` with `D ≥ 3` the radius `R` is positive: otherwise the
bound `‖b₀ + h‖ ≤ C R`, with `‖b₀ + h‖ > 0` by the band, forces `C < 0`; then the integer poles,
of total mass at most `D^C < 1`, vanish, against the display `(signal)`. -/
theorem FiniteFData.radius_pos {p : unitInterval} {a : ℝ} {Reg : ℕ → Site d → Set (Config d)}
    {B : ℕ} {Ψ : Config d → Site d → Space d} {X₀ : Space d} {ρ : ℝ} {P : Space d → ℝ}
    {t C c γ δ : ℝ} {S : FiniteFSetup d} {ω₀ : Config d}
    (h : FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀) (hD : 3 ≤ S.D) : 0 < S.R := by
  classical
  obtain ⟨g, -, e₀, -, -, -, -, hW, hlo, -⟩ := h.signal
  have hD1 : (1 : ℝ) < S.D := by exact_mod_cast (show 1 < S.D by omega)
  have hTW : 0 < ‖S.b₀ + S.h‖ * S.W := lt_of_lt_of_le (by positivity) h.band_lower
  have hT : 0 < ‖S.b₀ + S.h‖ := by
    by_contra hT
    rw [le_antisymm (not_lt.1 hT) (norm_nonneg _), zero_mul] at hTW
    exact lt_irrefl _ hTW
  by_contra hR
  have hC : C < 0 := by
    by_contra hC
    have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hC) (not_lt.1 hR)
    linarith [hT.trans_le h.norm_add_le]
  have hf0 : ∀ z ∈ S.Z, ∀ y ∈ S.cube, S.f z y = 0 := by
    intro z hz y hy
    have h1 : |(S.f z y : ℝ)| < 1 :=
      ((single_le_sum (fun y _ => abs_nonneg ((S.f z y : ℝ))) hy).trans
        (single_le_sum (f := fun z => ∑ x ∈ S.cube, |(S.f z x : ℝ)|)
          (fun z _ => sum_nonneg fun _ _ => abs_nonneg _) hz)).trans_lt
        (h.norm_le.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hD1 hC))
    have h2 : |S.f z y| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h2
  have hzero : (infiniteCluster ω₀).indicator
      (fun x => ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * (S.f z y : ℝ)) = 0 := by
    funext x
    rw [Set.indicator_apply]
    split_ifs
    · exact sum_eq_zero fun z hz => sum_eq_zero fun y hy => by
        rw [hf0 z hz y hy, Int.cast_zero, mul_zero]
    · rfl
  have hb : bondDiff (0 : Site d → ℝ) e₀ = 0 := by simp [bondDiff]
  rw [hzero, hb, abs_zero] at hlo
  have hP : 0 < S.polylog C := Real.rpow_pos_of_pos (Real.log_pos hD1) C
  linarith [div_pos hW hP]

/-- **The estimate `(cancel)` for `(finiteF)`.** Let `d ≥ 2` and `0 < p < 1`, fix the constants of
the regularity, the supply data and the bypass length `B`, and let `Reg D o'` be events such that,
for all large `D`, every reveal of scale `D` about `o'` in the first coordinate direction with
bypass length `B`, whose reference lies in `Reg D o'`, is regular with each normalized Green
function of its reference. Then the conditional characteristic function of the phase of
`(finiteF)` given the reveal has modulus at most `exp (-D^{0.1})` for all large `D`. -/
theorem cancel_finite (hd : 2 ≤ d) {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {a θ C₀ Cg CP : ℝ} (ha : 0 < a) (hθ : 0 < θ) (sd : SupplyData d)
    {Reg : ℕ → Site d → Set (Config d)} (B : ℕ)
    (hReg : ∀ᶠ D in atTop, ∀ (o' : Site d) (ω : Config d), ω ∈ Reg D o' →
      ∀ rd : RevealData d, rd.D = D → rd.o' = o' → rd.ω₀ = ω → (rd.dir : ℕ) = 0 → rd.B = B →
      ∀ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d a ω g →
        rd.Regular sd g a θ C₀ Cg CP) :
    CancelFiniteInput d p a Reg B := by
  have hd1 : 1 ≤ d := by omega
  intro X₀ ρ P t hρ _ C c γ δ hc hγ hδ
  have hCP' : 0 < max (max CP C) 0 + 1 := by positivity
  obtain ⟨D₁, hD₁⟩ := cancel_finite_reveal hd hp₀ hp₁ ha hθ hCP' sd B (C := C) hc hγ hδ hρ X₀ P t
  obtain ⟨D₂, hD₂⟩ := eventually_atTop.1 hReg
  refine ⟨max (max D₁ D₂) 3, fun S hD Ψ ω₀ h => ?_⟩
  have hD3 : 3 ≤ S.D := le_of_max_le_right hD
  obtain ⟨g, hg, xs, hsig⟩ := h.exists_signalWitness hd1
  set rd := RevealData.ofFirst hd1 S.D S.o' S.A' h.subset_cube B ω₀
  have hreg : rd.Regular sd g a θ C₀ Cg (max (max CP C) 0 + 1) :=
    (hD₂ S.D (le_of_max_le_right (le_of_max_le_left hD)) S.o' ω₀ h.regular rd rfl rfl rfl rfl
      rfl g hg).mono (by linarith [le_max_left CP C, le_max_left (max CP C) 0]) hD3
  have hsig' := hsig.mono (CP' := max (max CP C) 0 + 1)
    (by linarith [le_max_right CP C, le_max_left (max CP C) 0]) hD3
  have hbits : S.bits B ω₀ = rd.unrevealed :=
    (RevealData.unrevealed_ofFirst hd1 S.D S.o' S.A' h.subset_cube B ω₀).symm
  have hphase : finiteFPhase Ψ X₀ ρ P t S.R S.Z S.cube S.f S.b = fun ω =>
      ∑ x ∈ S.cube, S.totalPole x * tangentSolution ω X₀ ρ P t S.R x +
        ∑ z ∈ S.Z, linearPhase 1 (S.b z) (S.clusterCube ω₀) (fun y => (S.f z y : ℝ)) (Ψ ω) :=
    funext fun ω => finiteFPhase_eq_add h.support_cluster Ψ X₀ ρ P t
  have hnorm : ∑ z ∈ S.Z, ∑ y ∈ S.clusterCube ω₀, |(S.f z y : ℝ)| ≤ (S.D : ℝ) ^ C :=
    (sum_le_sum fun z _ => sum_le_sum_of_subset_of_nonneg (S.clusterCube_subset ω₀)
      fun _ _ _ => abs_nonneg _).trans h.norm_le
  have hQ : ∀ x, (if x ∈ S.cube then S.totalPole x else 0) = S.totalPole x := by
    intro x
    by_cases hx : x ∈ S.cube
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      exact (h.totalPole_eq_zero fun hx' => hx (S.clusterCube_subset ω₀ hx')).symm
  rw [hbits, hphase]
  exact hD₁ rd (le_of_max_le_left (le_of_max_le_left hD)) rfl g hreg (S.clusterCube ω₀)
    S.totalPole S.W xs hsig' (fun y hy => mem_siteCubeAt.1 (S.clusterCube_subset ω₀ hy))
    (fun y hy => h.totalPole_eq_zero hy) S.Z (fun z y => (S.f z y : ℝ))
    (fun z hz => h.sum_clusterCube_f hz) (fun _ => rfl) hnorm S.b S.b₀ S.h h.slope_le S.R
    (h.radius_pos hD3) h.margin h.log_D_le h.abs_log_W_le h.norm_h_le h.le_norm_add
    h.band_lower h.band_upper Ψ (h.lift_completion hd1)
    (fun q => h.tangent q (by rw [hbits]; exact q.2)) S.cube S.totalPole hQ

/-- **The estimate `(cancel)` for `(finiteF)` on the regularity events `cancelReg`** in the first
coordinate direction: the events of Sections 5 and 7 for the percolation parameter `p`, the Green
conductivity `a`, the constants `Cg`, `M`, `K`, the supply data and the bypass length `B`. -/
theorem cancelFiniteInput_cancelReg (hd : 2 ≤ d) {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {a Cg : ℝ} (ha : 0 < a) (hθ : 0 < percolationProbability d p)
    (M : Site d → Config d → ℝ) (K : ℕ) (sd : SupplyData d) (B : ℕ) :
    CancelFiniteInput d p a (cancelReg p a Cg M K sd ⟨0, by omega⟩ B) B :=
  cancel_finite (C₀ := densityConstant d 10) (Cg := Cg) (CP := (K : ℝ)) hd hp₀ hp₁ ha hθ sd B
    (Eventually.of_forall
    fun _ _ _ hω rd hD ho hω' hi hB _ hg =>
      regular_of_mem_cancelReg hω rd hD ho hω' (Fin.ext hi) hB hg)

/-- **The estimate `(cancel)` for `(finiteF)` at the homogenized conductivity.** Let `d ≥ 2`,
`p < 1` with the good-cube estimate, and `κ` the homogenized diffusivity. For all supply data,
bypass lengths `B` and constants `Cg, M, K'`, the estimate `(cancel)` for `(finiteF)` holds with
the Green conductivity `a = θ(p) κ` on the regularity events `cancelReg` in the first coordinate
direction. -/
theorem cancelFiniteInput_of_goodCube (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1)
    {κ : ℝ} (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p) :
    ∀ (sd : SupplyData d) (B : ℕ) (Cg : ℝ) (M : Site d → Config d → ℝ) (K' : ℕ),
      CancelFiniteInput d p (homogenizedConductivity d p κ)
        (cancelReg p (homogenizedConductivity d p κ) Cg M K' sd ⟨0, by omega⟩ B) B := by
  intro sd B Cg M K'
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  exact cancelFiniteInput_cancelReg hd (pos_of_percolationProbability_pos hθ) hp₁
    (mul_pos hθ hκ.1) hθ M K' sd B

end SandpileBall
