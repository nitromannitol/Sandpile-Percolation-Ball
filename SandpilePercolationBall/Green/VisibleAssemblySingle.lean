import SandpilePercolationBall.Green.VisibleAssembly
import SandpilePercolationBall.Green.VisibleDiscreteField
import SandpilePercolationBall.Green.VisibleDiscreteKernel
import SandpilePercolationBall.Green.VisibleDiscreteTest

/-!
# Lemma 4.6(a) for one pair

A form of Lemma 4.6(a) for a charge `f = a₁ b₁` carried by one pair `b₁ = (x₁, k₁)`, where
`𝔪(f) = |a₁ ξ₁| / l` and `ξ₁` is the drop of the harmonic coordinates. The field `l^{d-2} G f` is
within `o(𝔪(f))` of `𝔪(f)` times the potential of a single dipole in the continuum, so the norm
`obsNorm` of `G f` is at least `c₁ l^{2-d} 𝔪(f)`. The test norm `M_R(f)` is at most a constant
times `𝔪(f)`, since the bound `|ξ₁| ≥ l^{-α/4}` absorbs the error term when `μ + α/4 < 1/32`.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- For `e < 0`, `M l^e ≤ ε` for all large `l`. -/
theorem exists_forall_mul_rpow_le {e : ℝ} (he : e < 0) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l : ℝ, l₁ ≤ l → M * l ^ e ≤ ε := by
  have hM : 0 < |M| + 1 := by positivity
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_rpow_neg_atTop (neg_pos.2 he))).2 (ε / (|M| + 1))
      (div_pos hε hM))
  refine ⟨max S₀ 1, lt_max_of_lt_right one_pos, fun l hl => ?_⟩
  have h₁ := hS₀ l ((le_max_left _ _).trans hl)
  rw [neg_neg] at h₁
  have hl0 : 0 ≤ l := by linarith [le_max_right S₀ 1]
  have hp : 0 ≤ l ^ e := Real.rpow_nonneg hl0 _
  calc M * l ^ e ≤ (|M| + 1) * l ^ e :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hp
    _ ≤ (|M| + 1) * (ε / (|M| + 1)) := mul_le_mul_of_nonneg_left h₁.le hM.le
    _ = ε := by field_simp

/-- **A form of Lemma 4.6(a) for one pair.** Let `T₀ ≤ K₁ l^μ` and `|ξ₁| ≥ l^{-α/4}` with
`μ + α/4 < 1/32`, let `T₀² ≤ κ₁ l`, let the bond be at distance between `(1/10 + κ₁/2) l` and `R l`
from `o`, and let `l` be large. Then the norm `obsNorm` of `G f`, `f = a₁ b`, on `V ∩ B_{l/10}(o)`,
taken orthogonally to `A_{d+3}`, is at least `c₁ l^{2-d} |a₁ ξ₁| / l`, and at least `c₁ l^{2-d}`
times the test norm `M_{R_t}(f)` on any ball `B_{R_t}(c)` containing the `l`-neighborhood of the
bond. -/
theorem exists_rpow_mul_testNorm_le_obsNorm_single {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg R : ℝ) :
    ∃ c₁ T₁ : ℝ, 0 < c₁ ∧ ∀ κ₁ K₁ μ α : ℝ, 0 < κ₁ → 0 ≤ α → μ + α / 4 < 1 / 32 →
      ∃ l₀ : ℝ, ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 1 → Bond d) (cf : Fin 1 → ℝ) (T₀ : ℝ) (o : Site d), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b 0).1 s) →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T o s) →
      (b 0).1 ∈ infiniteCluster ω → (b 0).1 + unitVec (b 0).2 ∈ infiniteCluster ω →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ l : ℝ, l₀ ≤ l → T₀ ^ 2 ≤ κ₁ * l → T₀ ≤ K₁ * l ^ μ →
      l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b 0)‖ →
      (1 / 10 + κ₁ / 2) * l ≤ dist (toEuclidean (b 0).1) (toEuclidean o) →
      dist (toEuclidean (b 0).1) (toEuclidean o) ≤ R * l →
      c₁ * l ^ (2 - (d : ℝ)) * (‖cf 0 • liftDiff Φ (b 0)‖ / l) ≤
          obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
            (dipolePotential g b cf) ∧
        ∀ (c : Site d) (Rt : ℝ) (S : Finset (Site d)),
          dist (toEuclidean (b 0).1) (toEuclidean c) + l ≤ Rt →
          (b 0).1 ∈ S → (b 0).1 + unitVec (b 0).2 ∈ S →
          c₁ * l ^ (2 - (d : ℝ)) * testNorm ω c Rt (dipoleCharge b cf) ≤
            obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
              (fun x => ∑ y ∈ S, g x y * dipoleCharge b cf y) := by
  obtain ⟨CL, TL, -, -, hLift⟩ := exists_isLift hd ha hθ C₀ Cg (d + 3)
  obtain ⟨c, ε, lc, hc, hε, hV⟩ := exists_mul_rpow_le_obsNorm (a := a) hd ha.ne' hθ C₀ R CL
  obtain ⟨CT, TT, hCT, hTT, hTest⟩ := exists_testNorm_dipoleCharge_le_single hd ha hθ C₀ Cg
  obtain ⟨CF, TF, hCF, hTF, hField⟩ :=
    exists_abs_rpow_mul_dipolePotential_sub_le_jetsNorm_single hd ha hθ C₀ Cg
  refine ⟨c / (2 * CT + 1), max TL (max TT TF), by positivity,
    fun κ₁ K₁ μ α hκ₁ hα hexp => ?_⟩
  obtain ⟨l₁, -, hl₁⟩ := exists_forall_mul_rpow_le (e := μ + α / 4 - 1 / 32) (by linarith)
    (CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * K₁) hε
  obtain ⟨l₂, -, hl₂⟩ := exists_forall_mul_rpow_le (e := μ + μ + α / 4 - 15 / 16)
    (by linarith) (K₁ ^ 2) one_pos
  refine ⟨max lc (max (100 * κ₁ + 1) (max l₁ l₂)), ?_⟩
  intro ω g T hg hG hsymm b cf T₀ o hT₁ hgood hgoodo hx hy z Φ hΦ l hl hT₀κ hTμ hξ hdo hdoR
  have hlc : lc ≤ l := (le_max_left _ _).trans hl
  have hlκ : 100 * κ₁ + 1 ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hll₁ : l₁ ≤ l :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hl
  have hll₂ : l₂ ≤ l :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hl
  have hl0 : 0 < l := by linarith
  have hTT₀ : TT ≤ T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₁
  have hTF₀ : TF ≤ T₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT₁
  have hT₀ : 0 < T₀ := by linarith
  -- `T₀ ≤ l / 10`, since `T₀² ≤ κ₁ l` and `l > 100 κ₁`
  have hT₀l : T₀ ≤ l / 10 := by
    by_contra h
    push Not at h
    have h₁ : l / 10 * (l / 10) < T₀ * T₀ := mul_lt_mul'' h h (by positivity) (by positivity)
    have h₂ : (100 * κ₁ + 1) * l ≤ l * l := mul_le_mul_of_nonneg_right hlκ hl0.le
    have h₃ : T₀ * T₀ ≤ κ₁ * l := by rw [← sq]; exact hT₀κ
    linarith
  set ξ := liftDiff Φ (b 0) with hξdef
  set N := jetsNorm l 0 (cf 0 • ξ) 0 with hNdef
  have hNeq : N = ‖cf 0 • ξ‖ / l := by simp [hNdef, jetsNorm]
  have hN0 : 0 ≤ N := by rw [hNeq]; positivity
  have hlp : 0 < l ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hl0 _
  have hm : 0 < l ^ (-(α / 4)) := Real.rpow_pos_of_pos hl0 _
  -- `T₀² ≤ l^{15/16} |ξ|`
  have habs : T₀ ^ 2 ≤ l ^ (15 / 16 : ℝ) * ‖ξ‖ := by
    have hsplit : l ^ (μ + μ) =
        l ^ (μ + μ + α / 4 - 15 / 16) * (l ^ (15 / 16 : ℝ) * l ^ (-(α / 4))) := by
      rw [← Real.rpow_add hl0, ← Real.rpow_add hl0]
      congr 1
      ring
    calc T₀ ^ 2 ≤ (K₁ * l ^ μ) ^ 2 := pow_le_pow_left₀ hT₀.le hTμ 2
      _ = K₁ ^ 2 * l ^ (μ + μ + α / 4 - 15 / 16) * (l ^ (15 / 16 : ℝ) * l ^ (-(α / 4))) := by
          rw [mul_pow, sq (l ^ μ), ← Real.rpow_add hl0, hsplit]
          ring
      _ ≤ 1 * (l ^ (15 / 16 : ℝ) * l ^ (-(α / 4))) :=
          mul_le_mul_of_nonneg_right (hl₂ l hll₂) (by positivity)
      _ ≤ l ^ (15 / 16 : ℝ) * ‖ξ‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hξ (by positivity)
  -- the lower bound by the size of the jets
  have hjets : c * l ^ (2 - (d : ℝ)) * N ≤
      obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
        (dipolePotential g b cf) := by
    rcases hN0.eq_or_lt with hN | hN
    · rw [← hN, mul_zero]
      exact obsNorm_nonneg _
    obtain ⟨L, hL⟩ := hLift ω g T hg hG o T₀ ((le_max_left _ _).trans hT₁) hgoodo
    have hA : ‖cf 0 • ξ‖ = l * N := by
      rw [hNeq]
      field_simp
    have hnorm : ‖l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o)‖ =
        l⁻¹ * dist (toEuclidean (b 0).1) (toEuclidean o) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl0, ← dist_eq_norm]
    have hκl : 0 ≤ κ₁ / 2 * l := by positivity
    have hR : 0 ≤ R := by
      have h₁ : (1 / 10 + κ₁ / 2) * l ≤ R * l := hdo.trans hdoR
      have h₂ := le_of_mul_le_mul_right h₁ hl0
      linarith
    have hz₁ : 1 / 10 ≤ ‖l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o)‖ := by
      rw [hnorm, le_inv_mul_iff₀ hl0]
      linarith
    set n : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hn : ‖n‖ = 1 := by simp [n]
    have hpar : (l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o), n, (0 : ℝ),
        (l * N)⁻¹ • (cf 0 • ξ), (0 : Space d)) ∈ dipolePairParams d (1 / 10) R := by
      rw [mem_dipolePairParams]
      refine ⟨hz₁, ?_, hn, le_rfl, hR, by rwa [zero_smul, add_zero], ?_⟩
      · rw [hnorm, inv_mul_le_iff₀ hl0]
        linarith
      · rw [zero_smul, sub_zero, norm_zero, add_zero, add_zero, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (mul_pos hl0 hN), hA]
        exact inv_mul_cancel₀ (mul_pos hl0 hN).ne'
    have hker : ∀ X, N * dipolePairKernel d a (l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o)) n 0
        ((l * N)⁻¹ • (cf 0 • ξ)) 0 X =
          dipoleKernel d a (l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o)) (l⁻¹ • (cf 0 • ξ)) X := by
      intro X
      have h0 : dipoleDerivKernel d a (l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o)) 0 n X = 0 := by
        simp [dipoleDerivKernel]
      have hNB : N • (l * N)⁻¹ • (cf 0 • ξ) = l⁻¹ • (cf 0 • ξ) := by
        rw [smul_smul]
        congr 1
        field_simp
      rw [dipolePairKernel_zero, h0, add_zero, ← dipoleKernel_smul, hNB]
    refine hV ω o l T₀ L (dipolePotential g b cf) N _ _ _ _ _ hlc hL hT₀ hT₀l
      (hgoodo l (by linarith)).1 hpar hN0 fun x hxB => ?_
    obtain ⟨hxV, hxo⟩ := mem_clusterBall.1 hxB
    have hrx : ∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1) := by
      intro i
      rw [Fin.fin_one_eq_zero i]
      have := dist_triangle (toEuclidean (b 0).1) (toEuclidean x) (toEuclidean o)
      rw [dist_comm (toEuclidean (b 0).1) (toEuclidean x)] at this
      linarith
    have h := hField ω g T hg hG hsymm b cf T₀ hTF₀
      (fun i => by rw [Fin.fin_one_eq_zero i]; exact hgood)
      (fun i => by rw [Fin.fin_one_eq_zero i]; exact hx)
      (fun i => by rw [Fin.fin_one_eq_zero i]; exact hy) z Φ hΦ o l κ₁ (l ^ (-(α / 4))) hl0
      hκ₁ hT₀κ hm hξ x hxV hrx
    rw [Fin.sum_univ_one, dipoleHessianKernel_zero_right] at h
    rw [hker]
    refine h.trans ?_
    -- the error is at most `ε N`
    have hκ : 0 ≤ CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) :=
      mul_nonneg hCF (Real.rpow_nonneg hκ₁.le _)
    have hrate : T₀ * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4)) ≤
        K₁ * l ^ (μ + α / 4 - 1 / 32) := by
      have hq : 0 ≤ l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4)) := by positivity
      calc T₀ * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))
          = T₀ * (l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) := by ring
        _ ≤ K₁ * l ^ μ * (l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) :=
            mul_le_mul_of_nonneg_right hTμ hq
        _ = K₁ * l ^ (μ + α / 4 - 1 / 32) := by
            rw [← Real.rpow_sub hl0, mul_assoc, ← Real.rpow_add hl0]
            congr 2
            ring
    calc CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ * l ^ (-(1 / 32 : ℝ)) * N / l ^ (-(α / 4))
        = CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * (T₀ * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) *
            N := by ring
      _ ≤ CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * (K₁ * l ^ (μ + α / 4 - 1 / 32)) * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hκ) hN0
      _ = CF * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * K₁ * l ^ (μ + α / 4 - 1 / 32) * N := by ring
      _ ≤ ε * N := mul_le_mul_of_nonneg_right (hl₁ l hll₁) hN0
  have hc' : c / (2 * CT + 1) * (2 * CT) ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  refine ⟨?_, fun c' Rt S hRt hxS hyS => ?_⟩
  · rw [← hNeq]
    refine le_trans ?_ hjets
    gcongr
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hc.le (by linarith)
  · have hpot : (fun x => ∑ y ∈ S, g x y * dipoleCharge b cf y) = dipolePotential g b cf :=
      funext fun x => sum_green_mul_dipoleCharge g cf
        (fun i => by rw [Fin.fin_one_eq_zero i]; exact hxS)
        (fun i => by rw [Fin.fin_one_eq_zero i]; exact hyS) x
    rw [hpot]
    refine le_trans ?_ hjets
    have hM := hTest ω g T hg hG b cf T₀ hTT₀ hgood hx hy z Φ hΦ c' Rt l (by linarith) hRt
    -- the error term of the test norm is absorbed by the drop
    have hp : 0 < l ^ (15 / 16 : ℝ) := Real.rpow_pos_of_pos hl0 _
    have hsplit : l ^ ((2 : ℝ) - 1 / 16) = l * l ^ (15 / 16 : ℝ) := by
      rw [show (2 : ℝ) - 1 / 16 = 1 + 15 / 16 by norm_num, Real.rpow_add hl0, Real.rpow_one]
    have herr : T₀ ^ 2 * |cf 0| / l ^ ((2 : ℝ) - 1 / 16) ≤ N := by
      rw [hsplit, hNeq, norm_smul, Real.norm_eq_abs, div_le_div_iff₀ (mul_pos hl0 hp) hl0]
      calc T₀ ^ 2 * |cf 0| * l ≤ l ^ (15 / 16 : ℝ) * ‖ξ‖ * |cf 0| * l := by
            gcongr
        _ = |cf 0| * ‖ξ‖ * (l * l ^ (15 / 16 : ℝ)) := by ring
    have hM' : testNorm ω c' Rt (dipoleCharge b cf) ≤ 2 * CT * N := by
      refine hM.trans ?_
      rw [← hNeq]
      linarith [mul_le_mul_of_nonneg_left herr hCT]
    calc c / (2 * CT + 1) * l ^ (2 - (d : ℝ)) * testNorm ω c' Rt (dipoleCharge b cf)
        ≤ c / (2 * CT + 1) * l ^ (2 - (d : ℝ)) * (2 * CT * N) :=
          mul_le_mul_of_nonneg_left hM' (by positivity)
      _ = c / (2 * CT + 1) * (2 * CT) * (l ^ (2 - (d : ℝ)) * N) := by ring
      _ ≤ c * (l ^ (2 - (d : ℝ)) * N) :=
          mul_le_mul_of_nonneg_right hc' (mul_nonneg hlp.le hN0)
      _ = c * l ^ (2 - (d : ℝ)) * N := by ring

end SandpileBall
