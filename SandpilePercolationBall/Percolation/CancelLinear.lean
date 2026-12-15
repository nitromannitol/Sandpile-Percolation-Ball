import SandpilePercolationBall.Percolation.CancelBlockBound
import SandpilePercolationBall.Percolation.CancelGradient
import SandpilePercolationBall.Percolation.CancelNumeric
import SandpilePercolationBall.Percolation.CancelRegime
import SandpilePercolationBall.Percolation.CancelSlots
import SandpilePercolationBall.Percolation.CancelUnrevealed

/-!
# The cancellation estimate in its linear form

A form of the bound of Lemma 8.8 for the phase `F = T ⟨f, v · Φ⟩`, `|v| = 1`. Take `RevealData` of
scale `D` with path length `B`, a regular reference `ω₀`, and a neutral charge `f` on `V` with a
bond whose drop is comparable to the largest drop nearby, at level `W`, in the band
`D^{100 d} ≤ T W ≤ exp ((log D)^{1.9})`. Then for `D` large, the conditional characteristic
function of `F` given the bonds that are not changed has modulus at most `exp (-D^{0.1})`.

The proof has the following steps:

* the local gradient `g₁` at the bond with a large drop (`RevealData.exists_gradient`) fixes the
  scale `M = T |g₁|` in the band of the regime for the selected bonds;
* a neighborhood `U_a` of the supply data gives `⟪v, ·⟫` and `⟪g₁ / |g₁|, ·⟫` fixed signs, and the
  points `slotPoint` about `x_*` are moved to open bonds that may be changed, with drops in `U_a`
  (`RevealData.exists_slot_selection`). This splits these bonds into `J = N²` blocks of `k`
  selected bonds and the remaining bonds;
* at the bonds that may be changed the mixed kernel decays like the mesh kernel and has the mixed
  asymptotics, and the drops are bounded (`RevealData.exists_unrevealed_bounds`);
* for every state of the remaining bonds, the block expectation is bounded by
  `RevealData.norm_blockExpect_flip_le`, with the bounds on the placement of the selected bonds
  (`exists_slots_reveal`) and the numerical lemma `cancel_numeric`, and
  `norm_condChar_le_of_forall_blockExpect` concludes.
-/

open Finset Function Metric Filter Real
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **The cancellation estimate, linear form.** Let `d ≥ 2` and `0 < p < 1`. For all large `D`:
for every `RevealData` of scale `D` with path length `B` whose reference `ω₀` is regular with the
Green function `g` normalized at infinity, every neutral charge `f` with a bond of large drop at
level `W`, every `T` and unit vector `v` with `D^{100 d} ≤ T W ≤ exp ((log D)^{1.9})`, and every
family `Φ` of harmonic coordinates of the configurations obtained by changing bonds, the
conditional characteristic function of `F = T ⟨f, v · Φ⟩` given the bonds that are not changed has
modulus at most `exp (-D^{0.1})`. -/
theorem cancel_linear (hd : 2 ≤ d) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {a θ C₀ Cg CP : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hCP : 0 < CP) (sd : SupplyData d) (B : ℕ) :
    ∃ D₀ : ℕ, ∀ rd : RevealData d, D₀ ≤ rd.D → rd.B = B →
      ∀ g : Site d → Site d → ℝ, rd.Regular sd g a θ C₀ Cg CP →
      ∀ (S : Finset (Site d)) (f : Site d → ℝ) (W : ℝ) (xs : Site d),
      rd.SignalWitness CP g S f W xs →
      ∀ (T : ℝ) (v : Space d), ‖v‖ = 1 →
      (rd.D : ℝ) ^ (100 * d) ≤ T * W → T * W ≤ Real.exp (Real.log rd.D ^ (1.9 : ℝ)) →
      ∀ Φ : Config d → Site d → Space d,
        (∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x))) →
      ‖condChar p rd.ω₀ rd.unrevealed (fun ω => linearPhase T v S f (Φ ω))‖ ≤
        Real.exp (-(rd.D : ℝ) ^ (0.1 : ℝ)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  -- the constants of the ingredients
  obtain ⟨Cu, Tu, hCu, hTu, hunrev⟩ := RevealData.exists_unrevealed_bounds hd ha hθ C₀ Cg
  obtain ⟨C5, T5, hC5, hT5, hgradL⟩ := RevealData.exists_gradient hd ha hθ C₀ Cg
  have hc := sd.c_pos
  obtain ⟨Cξ, hCξ⟩ : ∃ Cξ : ℝ, Cξ = ∑ b, (‖sd.ζ b‖ + |sd.r b|) := ⟨_, rfl⟩
  have hCξ0 : 0 ≤ Cξ := hCξ ▸ sum_nonneg fun b _ => by positivity
  have hvol := unitBallVolume_pos d
  have hlam0 : 0 < 2 * (1 + (B : ℝ)) := by positivity
  -- the numerical lemma and the regimes
  obtain ⟨Cstar, hCstar, ε₀, hε₀, Dnum, hnum⟩ := cancel_numeric hd hp₀ hp₁ (CP := 2 * CP + 1)
    (cU := π * sd.c) (CU := 2 * π * (Cξ + sd.c / 2)) (cV := 2 * (1 + (B : ℝ)) * sd.c / 2)
    (CV := 2 * (1 + (B : ℝ)) * (Cξ + sd.c / 2)) (τ₀ := 1 / (2 * (2 * (1 + (B : ℝ)))))
    (cK := sd.c / (2 * (d * unitBallVolume d * a / (2 * (1 + (B : ℝ))))))
    (CK := ((1 + d) * Cξ ^ 2 + sd.c / 2) / (d * unitBallVolume d * a / (2 * (1 + (B : ℝ)))))
    (by positivity) (by positivity)
    (by have : 0 ≤ 2 * π * Cξ := by positivity
        linarith) (by positivity)
    (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hlam0.le)
    (by positivity) (by rw [div_le_one (by positivity)]; linarith) (by positivity)
    (by positivity)
  obtain ⟨Dslots, hslotsD⟩ := exists_slots_reveal hd1 (C := CP * d + 2 * CP + 2)
    (Cstar := Cstar) (Cp := CP) (A₀ := d * unitBallVolume d * a) (Cmix := Cu) (C5 := C5)
    (c := sd.c) (Cξ := Cξ) (lam := 2 * (1 + (B : ℝ))) (by positivity) hCstar (by positivity)
    hCu hC5.le hc hlam0
  obtain ⟨Dreg, -, hregD⟩ := exists_slot_regime hd1 (C := CP * d + 2 * CP + 2) (Cp := CP)
    (δ₀ := sd.c / 2) (Λ := 0) (Λ' := 0) (by positivity) hCstar (by positivity) le_rfl
  obtain ⟨Dkl, hkl⟩ := slotCount_slotSpacing_bounds hd1 (C := CP * d + 2 * CP + 2)
    (by positivity) hCstar hε₀
  obtain ⟨Dmesh, hmesh⟩ := exists_mesh_regime hd B (CP := CP) (Ck := Cu) (Cl := Cu) (C5 := C5)
    (c := sd.c) (T₁ := max Tu T5) hCP hCu hCu hC5.le hc
  obtain ⟨Dband, hband⟩ := exists_band_regime d hd1 hCP hC5
  refine ⟨max (max Dmesh Dband) ⌈max (max Dnum Dslots) (max Dreg Dkl)⌉₊, ?_⟩
  intro rd hD hB g hreg S f W xs hsig T v hv hTW₁ hTW₂ Φ hΦ
  subst hB
  have hDceil : max (max Dnum Dslots) (max Dreg Dkl) ≤ (rd.D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hD)
  obtain ⟨hD1, hd₀, hd₀D, hBd₀, hPD2, hT₁PD, hPD1, hC5PD, hPf⟩ :=
    hmesh rd.D (le_of_max_le_left (le_of_max_le_left hD))
  obtain ⟨Tg, hG, hgood⟩ := hreg.green
  have hPDl : Real.log (rd.D : ℝ) ^ CP = polylogThreshold CP rd.D := rfl
  rw [hPDl] at hPD2 hT₁PD hPD1 hC5PD hPf
  set PD := polylogThreshold CP rd.D with hPD
  have hPD0 : 0 < PD := by linarith only [hPD1]
  have hW := hsig.pos
  -- the harmonic coordinates of the reference and its uniqueness
  have hΦ₀ : IsCoordinateLift rd.ω₀ 0 (Φ rd.ω₀) := by
    have := hΦ fun q => rd.ω₀ q
    rwa [show rd.completion (fun q => rd.ω₀ q) = rd.ω₀ from overwrite_restrict _ _] at this
  have hxsA : xs ∈ rd.A' :=
    hsig.cube_subset xs (mem_latticeCube_ceil_of_dist_le (by rw [dist_self]; positivity))
  have hgxs : ∀ s ≥ PD, IsGoodScale rd.ω₀ θ C₀ Tg xs s :=
    hgood xs (rd.mem_cube_of_dist_le hxsA hD1 (by rw [dist_self]; positivity)) hsig.mem
  have hU : CoordinateLiftsUnique rd.ω₀ := fun _ _ _ _ h₁ h₂ =>
    exists_eq_add_of_isCoordinateLift hd ha hθ C₀ Cg hreg.normalized hG hgxs h₁.of_center h₂
  -- the local gradient at the bond with a large drop
  obtain ⟨g₁, hg₁n, hg₁lo, hgrad⟩ := hgradL rd sd g Tg CP PD S f W xs hreg hG hgood
    ((le_max_right _ _).trans hT₁PD) le_rfl hD1 hC5PD hsig
  have hT : 0 < T := by
    have h1 : 0 < T * W := lt_of_lt_of_le (by positivity) hTW₁
    exact lt_of_mul_lt_mul_right (by rwa [zero_mul]) hW.le
  have hg₁pos : 0 < ‖g₁‖ := lt_of_lt_of_le (by positivity) hg₁lo
  -- the scale `M = T |g₁|` and the regime for the selected bonds
  obtain ⟨hM1, hlo, hhi⟩ := hband rd.D (le_of_max_le_right (le_of_max_le_left hD)) T W ‖g₁‖ hT hW
    hTW₁ hTW₂ hg₁lo hg₁n
  obtain ⟨hk2, hl₁, -, -, -, hsum, h2kl, h8ρ, -, -, -, -, -⟩ :=
    hregD (rd.D : ℝ) (le_of_max_le_left (le_of_max_le_right hDceil)) _ hM1 hlo hhi
  obtain ⟨-, hklogε, -, -, hl02, hl24⟩ :=
    hkl (rd.D : ℝ) (le_of_max_le_right (le_of_max_le_right hDceil)) _ hM1 hlo hhi
  obtain ⟨hNsq, hslots⟩ :=
    hslotsD (rd.D : ℝ) (le_of_max_le_right (le_of_max_le_left hDceil)) _ hM1 hlo hhi
  obtain ⟨n, hn⟩ : ∃ n, slotCount d (rd.D : ℝ) (T * ‖g₁‖) = n + 1 :=
    ⟨slotCount d (rd.D : ℝ) (T * ‖g₁‖) - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hkR : ((slotCount d (rd.D : ℝ) (T * ‖g₁‖) : ℕ) : ℝ) = (n : ℝ) + 1 := by
    rw [hn]
    push_cast
    ring
  rw [hkR] at hsum h2kl hklogε
  have hl0 : 0 < (slotSpacing d Cstar (rd.D : ℝ) (T * ‖g₁‖) : ℝ) :=
    lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hl₁
  -- the supply neighborhood and the selection
  obtain ⟨aa, hSv, hSg⟩ :=
    sd.fixedSign v (‖g₁‖⁻¹ • g₁) hv (norm_smul_inv_norm (norm_pos_iff.1 hg₁pos))
  obtain ⟨e₁, e₂, he₁, he₂, he⟩ := exists_orthonormal_pair hd
  obtain ⟨κ, τ, hopen, hpos, hξball, hnear⟩ := rd.exists_slot_selection sd hreg.supply aa hxsA
    (fun z hz => hsig.cube_subset z (mem_latticeCube_ceil_of_dist_le (hz.le.trans
      (by linarith [(rpow_bounds_of_one_le hD1).2.1,
        Real.rpow_nonneg (Nat.cast_nonneg rd.D) (37 / 50 : ℝ)]))))
    hD1 hBd₀ hU hΦ₀ he₁ he₂ he (N := blockMeshSide (rd.D : ℝ)) hl0 hn1 hsum h2kl h8ρ
  -- the kernel bounds at the bonds that may be changed
  obtain ⟨hoff, hmixU, hincr⟩ := hunrev rd g Tg PD (Φ rd.ω₀) hreg.normalized hG hreg.symm
    ((le_max_left _ _).trans hT₁PD) hd₀ hPD2
    (fun q => hgood _ (rd.mem_box_of_mem_unrevealed q)
      (rd.mem_infiniteCluster_of_mem_unrevealed q).1) hΦ₀
  have hP0 : 0 ≤ Cu * PD ^ 2 := by positivity
  obtain ⟨hsmall, hdiag, hPs, hUs, hVs, hP'le⟩ := hPf (Cu * PD ^ 2) hP0 le_rfl
  have hw0 : ∀ q : rd.unrevealed, |⟪v, bondIncr (Φ rd.ω₀) q⟫| ≤ Cu * PD := fun q =>
    (abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul]; exact hincr q)
  -- the numerical conditions
  have hsand := slotSpacing_pow_bounds hd1 hCstar hM1 hn hn1
  obtain ⟨hq, hπ, htail, hfinal⟩ := hnum (rd.D : ℝ)
    (le_of_max_le_left (le_of_max_le_left hDceil)) n hn1 hklogε (T * ‖g₁‖) _ hM1 hl02 hl24
    hsand.1 hsand.2 (blockMeshSide (rd.D : ℝ) * blockMeshSide (rd.D : ℝ))
    (by rw [Nat.cast_mul, ← sq]; exact hNsq) (2 * (1 + (rd.B : ℝ)) * (Cu * PD ^ 2 + 1))
    (by positivity) hP'le
  -- the bound for every value of the remaining bonds
  refine norm_condChar_le_of_forall_blockExpect hp₀.le hp₁.le τ (fun q => rd.ω₀ q) fun y => ?_
  refine le_trans ?_ hfinal
  refine rd.norm_blockExpect_flip_le hd ha hθ hreg.normalized hG hreg.symm hgxs hΦ hsig.subset
    hsig.neutral hT v hn1 τ hopen (ξ := fun i => bondIncr (Φ rd.ω₀) (rd.selected τ i))
    (yE := fun i => rd.unrevealedPos (rd.selected τ i)) (fun _ => rfl) (fun _ => rfl) hp₀ hp₁
    rfl rfl hd₀ hd₀D hP0 hoff hsmall hdiag hPs (MU0 := PD * W) (Mw := Cu * PD) (by positivity)
    (by positivity) (fun q => hsig.drop_le_unrevealed q q.2) hw0 (g₁ := g₁) (c := sd.c)
    (Cξ := Cξ) (A₀ := d * unitBallVolume d * a) (Cmix := Cu) (C5 := C5) (T₀ := PD)
    (Q := PD ^ (d + 1) * (rd.D : ℝ) ^ (-(3 / 40 : ℝ)) * W) hc hCξ0 (by positivity)
    (by linarith only [hPD1]) ?hUs hVs ?hmix ?hgrad ?hc₀ ?hC₁ ?hε ?hslots rfl rfl rfl rfl rfl rfl
    hq hπ htail y
  case hUs =>
    calc _ = 2 * (Cu * PD ^ 2) * meshBound d (meshSpacing rd.D)
          (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) * (1 + (rd.B : ℝ)) ^ 2 * PD * W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hUs hW.le
  case hmix =>
    intro b m m' hmm
    exact hmixU _ _ fun h => hmm (Prod.ext_iff.1 (rd.selected_injective τ h)).2
  case hgrad =>
    intro i
    exact (hgrad (Φ rd.ω₀) hΦ₀ _ (hnear i) (rd.mem_infiniteCluster_of_mem_unrevealed _).1
      (rd.mem_infiniteCluster_of_mem_unrevealed _).2).trans_eq (by ring)
  case hslots =>
    have hS := hslots n hn (toEuclidean xs) e₁ e₂ (sd.n₀ aa) v g₁ (ball (sd.ζ aa) (sd.r aa))
      (fun i => rd.unrevealedPos (rd.selected τ i)) (fun i => bondIncr (Φ rd.ω₀) (rd.selected τ i))
      PD PD W (Cu * PD ^ 2) (meshSpacing rd.D) he₁ he₂ he (sd.norm_n₀ aa) hv hpos hξball
      (fun ζ hζ => hCξ ▸ sd.norm_le_of_mem_ball aa hζ)
      (fun ζ hζ ζ' hζ' w hw => sd.le_form aa hζ hζ' hw) (sd.sign_comm aa hSv)
      (sd.sign_comm aa hSg) hPD0.le le_rfl hPD0 le_rfl hW.le
      ((div_le_div_of_nonneg_left hW.le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))).trans hg₁lo) hP0
    intro K U V t h1 h2 h3 h4 h5
    have h6 := hS K U V t h1 h2 h3 h4 h5
    refine ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · exact h6.2.2.2.2.2.2.1
    · exact h6.2.2.2.2.2.2.2.1
    · exact h6.2.2.2.2.2.2.2.2.1
    · exact h6.2.2.2.2.2.2.2.2.2
  all_goals positivity

end SandpileBall
