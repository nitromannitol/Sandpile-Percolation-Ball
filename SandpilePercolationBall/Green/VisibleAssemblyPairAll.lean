import SandpilePercolationBall.Green.VisibleAssemblyPair
import SandpilePercolationBall.Green.VisibleAssemblySingle
import SandpilePercolationBall.Green.VisibleCloseRegimes

/-!
# The visibility estimate for two dipoles at all separations `s ≥ l^α / 2`

Section 4.3 of the proof ("Seeing one or two changes"), two dipoles at separation
`s = |x₂ - x₁| ≥ l^α / 2`. The field `l^{d-2} G f` is within
`ε(l) N`, `ε(l) = C (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8} + l^{μ + η + α/4 - 1/32})`, of `N K`
on the observation ball (`exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le_of_le`),
and `ε(l) → 0` when `η, α > 0` and `μ + η + α/4 < 1/32`. This discharges the field hypothesis of
`exists_rpow_mul_testNorm_le_obsNorm_of_field`.

The conditions `T₀ ≤ s` and `T₀² (1 + s l^{-15/16}) ≤ s |ξ_i|` of that theorem follow for `l`
large from `T₀ ≤ K₁ l^μ`, `|ξ_i| ≥ l^{-α/4}` and `2 s ≥ l^α` when `μ ≤ α/4`.

## Main statements

* `exists_rpow_mul_testNorm_le_obsNorm_pair`: `(visible)` for two dipoles at separation
  `s ≥ l^α / 2`.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The scalar absorption: `T₀ ≤ s` and `T₀² (1 + s l^{-15/16}) ≤ s m` when `T₀ ≤ K₁ l^μ`,
`m ≥ l^{-α/4}`, `2 s ≥ l^α`, `1 ≤ T₀`, `1 ≤ l`, `0 ≤ α` and the two powers
`4 K₁² l^{2μ - 3α/4}`, `2 K₁² l^{2μ + α/4 - 15/16}` are at most one. -/
private lemma le_and_absorb {l T₀ K₁ μ α s m : ℝ} (hl : 1 ≤ l) (hT₀ : 1 ≤ T₀) (hα : 0 ≤ α)
    (hTμ : T₀ ≤ K₁ * l ^ μ) (hm : l ^ (-(α / 4)) ≤ m) (hs : l ^ α ≤ 2 * s)
    (h₁ : 4 * K₁ ^ 2 * l ^ (μ + μ - 3 * α / 4) ≤ 1)
    (h₂ : 2 * K₁ ^ 2 * l ^ (μ + μ + α / 4 - 15 / 16) ≤ 1) :
    T₀ ≤ s ∧ T₀ ^ 2 * (1 + s / l ^ ((15 : ℝ) / 16)) ≤ s * m := by
  have hl0 : 0 < l := by linarith
  have hsq : T₀ ^ 2 ≤ K₁ ^ 2 * l ^ (μ + μ) := by
    calc T₀ ^ 2 ≤ (K₁ * l ^ μ) ^ 2 := pow_le_pow_left₀ (by linarith) hTμ 2
      _ = K₁ ^ 2 * l ^ (μ + μ) := by rw [mul_pow, sq (l ^ μ), ← Real.rpow_add hl0]
  have hA : 0 < l ^ ((15 : ℝ) / 16) := Real.rpow_pos_of_pos hl0 _
  have hs0 : 0 < s := by linarith [Real.rpow_pos_of_pos hl0 α]
  have hpα : 0 ≤ l ^ (-(α / 4)) := Real.rpow_nonneg hl0.le _
  -- `K₁² l^{2μ} ≤ l^{3α/4} / 4`
  have hi : K₁ ^ 2 * l ^ (μ + μ) ≤ l ^ (3 * α / 4) / 4 := by
    have hsplit : l ^ (μ + μ) = l ^ (μ + μ - 3 * α / 4) * l ^ (3 * α / 4) := by
      rw [← Real.rpow_add hl0]
      congr 1
      ring
    have hp : 0 ≤ l ^ (3 * α / 4) := Real.rpow_nonneg hl0.le _
    have hh : K₁ ^ 2 * l ^ (μ + μ - 3 * α / 4) ≤ 1 / 4 := by linarith
    rw [hsplit, ← mul_assoc]
    calc K₁ ^ 2 * l ^ (μ + μ - 3 * α / 4) * l ^ (3 * α / 4) ≤ 1 / 4 * l ^ (3 * α / 4) :=
          mul_le_mul_of_nonneg_right hh hp
      _ = l ^ (3 * α / 4) / 4 := by ring
  -- `l^{3α/4} = l^α l^{-α/4} ≤ 2 s m`
  have hii : l ^ (3 * α / 4) ≤ 2 * s * m := by
    have he : l ^ (3 * α / 4) = l ^ α * l ^ (-(α / 4)) := by
      rw [← Real.rpow_add hl0]
      congr 1
      ring
    rw [he]
    exact mul_le_mul hs hm hpα (by positivity)
  -- `K₁² l^{2μ} ≤ l^{15/16} l^{-α/4} / 2 ≤ l^{15/16} m / 2`
  have hiii : K₁ ^ 2 * l ^ (μ + μ) ≤ l ^ ((15 : ℝ) / 16) * m / 2 := by
    have hsplit : l ^ (μ + μ) =
        l ^ (μ + μ + α / 4 - 15 / 16) * (l ^ ((15 : ℝ) / 16) * l ^ (-(α / 4))) := by
      rw [← Real.rpow_add hl0, ← Real.rpow_add hl0]
      congr 1
      ring
    have hp : l ^ ((15 : ℝ) / 16) * l ^ (-(α / 4)) ≤ l ^ ((15 : ℝ) / 16) * m :=
      mul_le_mul_of_nonneg_left hm hA.le
    have hp0 : 0 ≤ l ^ ((15 : ℝ) / 16) * l ^ (-(α / 4)) := by positivity
    have hh : K₁ ^ 2 * l ^ (μ + μ + α / 4 - 15 / 16) ≤ 1 / 2 := by linarith
    rw [hsplit, ← mul_assoc]
    calc K₁ ^ 2 * l ^ (μ + μ + α / 4 - 15 / 16) * (l ^ ((15 : ℝ) / 16) * l ^ (-(α / 4)))
        ≤ 1 / 2 * (l ^ ((15 : ℝ) / 16) * m) :=
          mul_le_mul hh hp hp0 (by norm_num)
      _ = l ^ ((15 : ℝ) / 16) * m / 2 := by ring
  refine ⟨?_, ?_⟩
  · have hT : T₀ ≤ T₀ ^ 2 := le_self_pow₀ hT₀ two_ne_zero
    have hαle : l ^ (3 * α / 4) ≤ l ^ α := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
    have hp : 0 ≤ l ^ (3 * α / 4) := Real.rpow_nonneg hl0.le _
    linarith
  · have h₃ : T₀ ^ 2 * s / l ^ ((15 : ℝ) / 16) ≤ l ^ ((15 : ℝ) / 16) * m / 2 * s /
        l ^ ((15 : ℝ) / 16) := by
      gcongr
      linarith
    have h₄ : l ^ ((15 : ℝ) / 16) * m / 2 * s / l ^ ((15 : ℝ) / 16) = s * m / 2 := by
      field_simp
    calc T₀ ^ 2 * (1 + s / l ^ ((15 : ℝ) / 16)) = T₀ ^ 2 + T₀ ^ 2 * s / l ^ ((15 : ℝ) / 16) := by
          ring
      _ ≤ s * m := by linarith

/-- **(visible) for two dipoles at separation `s ≥ l^α / 2`.** Let `d ≥ 2`, `a, θ > 0`, `C₀`,
`Cg` and `R` be given. There is `c₁ > 0` such that for all `0 < κ₁ ≤ 1`, `K₁`, and exponents
with `0 < η ≤ 1/17`, `0 ≤ μ ≤ α/4`, `α > 0` and `μ + η + α/4 < 1/32` there are `T₁` and `l₀`
with the following property. Let `g` be a normalized Green function, symmetric on the infinite
cluster, with `(dg)` beyond the thresholds `T`, let `b_i = (x_i, k_i)`, `i = 1, 2`, be bonds
with both endpoints in the infinite cluster, all scales `s ≥ T₀ ≥ T₁` being good at `x_i` and at
the observation center `o`, and let `Φ` be a coordinate lift, `ξ_i = Φ x_i - Φ y_i`. Let
`l ≥ l₀`, `T₀² ≤ κ₁ l`, `T₀ ≤ K₁ l^μ`, `|ξ_i| ≥ l^{-α/4}`, `l^α ≤ 2 s`, `s = |x₂ - x₁| ≤ R l`,
`(1/10 + κ₁/2) l ≤ |x_i - o|` and `|x₁ - o| ≤ R l`. Then the observed norm of `G f`,
`f = a₁ b₁ + a₂ b₂`, on `V ∩ B_{l/10}(o)`, projected off `A_{d+3}`, is at least `c₁ l^{2-d} N`,
`N = jetsNorm l s (a₁ ξ₁) (a₂ ξ₂)`; and at least `c₁ l^{2-d} M_R(f)` for the test norm at any
center `c` with `B_l(x_i) ⊆ B_R(c)`, the observed function being written
`x ↦ ∑_{y ∈ S} g(x, y) f(y)` for any finite `S` containing the endpoints. -/
theorem exists_rpow_mul_testNorm_le_obsNorm_pair {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg R : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ κ₁ K₁ μ η α : ℝ, 0 < κ₁ → κ₁ ≤ 1 → 0 < η → η ≤ 1 / 17 → 0 ≤ μ →
      μ ≤ α / 4 → 0 < α → μ + η + α / 4 < 1 / 32 →
      ∃ T₁ l₀ : ℝ, ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (cf : Fin 2 → ℝ) (T₀ : ℝ) (o : Site d), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T o s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ l : ℝ, l₀ ≤ l → T₀ ^ 2 ≤ κ₁ * l → T₀ ≤ K₁ * l ^ μ →
      (∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b i)‖) →
      let s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
      l ^ α ≤ 2 * s → s ≤ R * l →
      (∀ i, (1 / 10 + κ₁ / 2) * l ≤ dist (toEuclidean (b i).1) (toEuclidean o)) →
      dist (toEuclidean (b 0).1) (toEuclidean o) ≤ R * l →
      c₁ * l ^ (2 - (d : ℝ)) * jetsNorm l s (cf 0 • liftDiff Φ (b 0)) (cf 1 • liftDiff Φ (b 1)) ≤
          obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
            (dipolePotential g b cf) ∧
        ∀ (c : Site d) (Rt : ℝ) (S : Finset (Site d)),
          (∀ i, dist (toEuclidean (b i).1) (toEuclidean c) + l ≤ Rt) →
          (∀ i, (b i).1 ∈ S) → (∀ i, (b i).1 + unitVec (b i).2 ∈ S) →
          c₁ * l ^ (2 - (d : ℝ)) * testNorm ω c Rt (dipoleCharge b cf) ≤
            obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
              (fun x => ∑ y ∈ S, g x y * dipoleCharge b cf y) := by
  obtain ⟨c₂, ε, T₂, l₂, hc₂, hε, hV2⟩ :=
    exists_rpow_mul_testNorm_le_obsNorm_of_field hd ha hθ C₀ Cg R
  obtain ⟨CF, TF, hCF, hTF, hF⟩ :=
    exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le_of_le hd ha hθ C₀ Cg
  refine ⟨c₂, hc₂, fun κ₁ K₁ μ η α hκ₁ hκ₁1 hη hη' hμ hμα hα hexp => ?_⟩
  set M : ℝ := CF * (1 + K₁ ^ 2) / κ₁ ^ (d + 2) with hMdef
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨la, -, hLa⟩ := exists_forall_mul_rpow_le (e := -η) (by linarith) M hε3
  obtain ⟨lb, -, hLb⟩ := exists_forall_mul_rpow_le (e := -(α / 8)) (by linarith) M hε3
  obtain ⟨lc, -, hLc⟩ := exists_forall_mul_rpow_le (e := μ + η + α / 4 - 1 / 32)
    (by linarith) M hε3
  obtain ⟨l₅, -, hL₅⟩ := exists_forall_mul_rpow_le (e := μ + μ - 3 * α / 4) (by linarith)
    (4 * K₁ ^ 2) one_pos
  obtain ⟨l₆, -, hL₆⟩ := exists_forall_mul_rpow_le (e := μ + μ + α / 4 - 15 / 16)
    (by linarith) (2 * K₁ ^ 2) one_pos
  refine ⟨max 1 (max T₂ TF),
    max l₂ (max (max la (max lb lc)) (max l₅ (max l₆ (100 * κ₁ + 1)))), ?_⟩
  intro ω g T hg hG hsymm b cf T₀ o hT₁ hgood hgoodo hx hy z Φ hΦ l hl hT₀κ hTμ hξ s hsα hsR
    hdo hdo₀
  have hl₂ : l₂ ≤ l := (le_max_left _ _).trans hl
  have hl' : max la (max lb lc) ≤ l :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hl'' : max l₅ (max l₆ (100 * κ₁ + 1)) ≤ l :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have hla : la ≤ l := (le_max_left _ _).trans hl'
  have hlb : lb ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl'
  have hlc : lc ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hl'
  have hl₅ : l₅ ≤ l := (le_max_left _ _).trans hl''
  have hl₆ : l₆ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl''
  have hlκ : 100 * κ₁ + 1 ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hl''
  have hT₀1 : 1 ≤ T₀ := (le_max_left _ _).trans hT₁
  have hT₂ : T₂ ≤ T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₁
  have hTF₀ : TF ≤ T₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT₁
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  obtain ⟨hTs, -⟩ := le_and_absorb hl1 hT₀1 hα.le hTμ (hξ 0) hsα (hL₅ l hl₅) (hL₆ l hl₆)
  have habs : ∀ i, T₀ ^ 2 * (1 + s / l ^ ((15 : ℝ) / 16)) ≤ s * ‖liftDiff Φ (b i)‖ := fun i =>
    (le_and_absorb hl1 hT₀1 hα.le hTμ (hξ i) hsα (hL₅ l hl₅) (hL₆ l hl₆)).2
  -- `T₀ ≤ l / 10`, since `T₀² ≤ κ₁ l` and `l > 100 κ₁`
  have hT₀l : T₀ ≤ l / 10 := by
    by_contra h
    push Not at h
    have h₁ : l / 10 * (l / 10) < T₀ * T₀ := mul_lt_mul'' h h (by positivity) (by linarith)
    have h₂ : (100 * κ₁ + 1) * l ≤ l * l := mul_le_mul_of_nonneg_right hlκ hl0.le
    have h₃ : T₀ * T₀ ≤ κ₁ * l := by rw [← sq]; exact hT₀κ
    linarith
  have hN0 : 0 ≤ jetsNorm l s (cf 0 • liftDiff Φ (b 0)) (cf 1 • liftDiff Φ (b 1)) :=
    jetsNorm_nonneg hl0.le dist_nonneg _ _
  -- the rate of the field approximation is at most `ε`
  have hrate : M * (l ^ (-η) + l ^ (-(α / 8)) + l ^ (μ + η + α / 4 - 1 / 32)) ≤ ε := by
    have h₁ := hLa l hla
    have h₂ := hLb l hlb
    have h₃ := hLc l hlc
    rw [mul_add, mul_add]
    linarith
  refine hV2 ω g T hg hG b cf T₀ o hT₂ hgood hgoodo hx hy z Φ hΦ l hl₂ hT₀l hTs hsR
    (fun i => by linarith [hdo i, mul_pos hκ₁ hl0]) hdo₀ habs fun x hxB => ?_
  obtain ⟨hxV, hxo⟩ := mem_clusterBall.1 hxB
  have hrx : ∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1) := by
    intro i
    have := dist_triangle (toEuclidean (b i).1) (toEuclidean x) (toEuclidean o)
    rw [dist_comm (toEuclidean (b i).1) (toEuclidean x)] at this
    linarith [hdo i]
  have h := hF ω g T hg hG hsymm b cf T₀ hTF₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ η α hl1 hκ₁ hκ₁1
    hT₀κ hη.le hη' hμ hμα hTμ hξ hTs hsα x hxV hrx
  dsimp only at h
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right hrate hN0

end SandpileBall
