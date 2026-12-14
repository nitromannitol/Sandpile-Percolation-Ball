import SandpilePercolationBall.LocalDensity.MedianClaimContra
import SandpilePercolationBall.LocalDensity.CellChoiceCount

/-!
# The forcing identity

Let `S` be median subsequences: parent radii `l_j` with `Law(Ṽ_{l_j}) → Q`, child medians
`d^{(k)}` and their limit `d_*`.

**Theorem** (`MedianSubseq.measure_designated_eq_zero`). Every compact designated family has
`Q(𝒞) = 0`, where `𝒞` is its projection on `C(B̄₁)`.

**Theorem** (`MedianSubseq.ae_forcing_eq_const`). For `Q`-almost every `W`, every forcing of `W`
equals `2 d θ κ d_*` almost everywhere in `B₁`.

## Proof

Let `F` be a designated family with cube `J = b + [0, L]^d`, sign `σ`, margin `ν` and density
`α`, and assume `Q(𝒞) > 0`. Take `j = 0`, `ζ = ν / (8 (2d + 1))`, `a = α log 2 / (4 L^{d-1})`,
`c = min(1, a / (4L))`, `θ₁ = c² / 36`, `θ₂ = c² / (36 (d + 1))`, and `ε > 0` below `a / 4`,
`ν / 16` and the thresholds of `exists_isValidChoice_of_isCellApprox`. The cell lemma gives a net
`𝒩` with `log #𝒩 ≤ ε k` and cell approximations of all profiles of `𝒞` for large `k`; the cube
lies in a ball `B_{R₀}`, `R₀ < 1`. Choose `k = k_i` so large that `|d^{(k)} - d_*| ≤ ν`,
`K k (1 - R₀) ≥ 2`, and
`e^{ε k} (L k)^{d-1} (C k + 5)^d e^{c L k} e^{-a k} < Q(𝒞)`, `C = 2 ε K / ζ`. With
`B = ⌈ε K k / ζ⌉ + 1`, `MedianSubseq.measure_le_card_mul` gives `Q(𝒞) ≤ #𝒳 2^{-M}`, and the
count of choices (`card_cellChoices_floor_le_exp`) bounds the right side by the left side of the
last inequality, a contradiction. The forcing identity follows from the compact family
(`exists_designatedFamily`).
-/

open MeasureTheory Filter Topology Metric Finset
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- The number of counted choices is at most `#𝒩 n^{d-1} (2B+1)^d e^{c n}`. -/
private lemma card_countedChoices_le {b : Fin d → ℝ} {L : ℝ} {k : ℕ} {dstar ν α σ : ℝ}
    (𝒩 : Finset (Space d → ℝ)) (j : Fin d) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (B : ℕ) :
    (#(countedChoices b L k dstar ν α σ 𝒩 j (c ^ 2 / 36) (c ^ 2 / (36 * (d + 1))) B) : ℝ) ≤
      #𝒩 * (cellCount L k : ℝ) ^ (d - 1) * (2 * B + 1) ^ d * Real.exp (c * cellCount L k) := by
  have h : #(countedChoices b L k dstar ν α σ 𝒩 j (c ^ 2 / 36) (c ^ 2 / (36 * (d + 1))) B) ≤
      #(cellChoices (cellCount L k) 𝒩 j ⌊c ^ 2 / 36 * cellCount L k⌋₊ B
        ⌊c ^ 2 / (36 * (d + 1)) * cellCount L k⌋₊) := card_filter_le _ _
  exact le_trans (Nat.cast_le.2 h) (card_cellChoices_floor_le_exp hc hc1 le_rfl 𝒩 j B)

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **Designated families are negligible.** See the module docstring. -/
theorem MedianSubseq.measure_designated_eq_zero (hgood : GoodCubeEstimate d p) {A K : ℕ}
    {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K E) (S : MedianSubseq d p K)
    (F : DesignatedFamily d θ κ S.dstar) :
    (S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)) (Prod.fst '' F.pairs) = 0 := by
  classical
  by_contra hQ0
  set 𝒞 := Prod.fst '' F.pairs with h𝒞
  set q : ℝ := ((S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)) 𝒞).toReal with hq_def
  have hq : 0 < q := ENNReal.toReal_pos hQ0 (measure_ne_top _ _)
  have hK : 0 < K := by have := hrow.lt; omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hL : (0 : ℝ) < F.L := by exact_mod_cast F.pos_L
  have hν : (0 : ℝ) < F.ν := by exact_mod_cast F.pos_ν
  have hα : (0 : ℝ) < F.α := by exact_mod_cast F.pos_α
  set b : Fin d → ℝ := fun i => (F.b i : ℝ) with hb
  set L : ℝ := (F.L : ℝ) with hL_def
  set ν : ℝ := (F.ν : ℝ) with hν_def
  set α : ℝ := (F.α : ℝ) with hα_def
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set j : Fin d := ⟨0, by omega⟩ with hj
  set ζ : ℝ := ν / (8 * (2 * d + 1)) with hζ_def
  have hζ : 0 < ζ := by positivity
  have hζe : ζ * (8 * (2 * d + 1)) = ν := by
    rw [hζ_def]
    field_simp
  set a : ℝ := α * Real.log 2 / (4 * L ^ (d - 1)) with ha_def
  have ha : 0 < a := by
    have := Real.log_pos one_lt_two
    positivity
  set c : ℝ := min 1 (a / (4 * L)) with hc_def
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcL : c * L ≤ a / 4 := by
    have h := min_le_right 1 (a / (4 * L))
    rw [← hc_def, le_div_iff₀ (by positivity)] at h
    linarith
  set θ₁ : ℝ := c ^ 2 / 36 with hθ₁_def
  set θ₂ : ℝ := c ^ 2 / (36 * (d + 1)) with hθ₂_def
  have hθ₁ : 0 < θ₁ := by positivity
  have hθ₂ : 0 < θ₂ := by positivity
  set ε : ℝ := min (min (a / 4) (α / 12)) (min (α * θ₁ / 12) (min (α * ζ * θ₂ / (12 * K))
    (ν / 16))) with hε_def
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεa : ε ≤ a / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε : 12 * ε ≤ α := by
    have : ε ≤ α / 12 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hε₁ : 12 * ε ≤ α * θ₁ := by
    have : ε ≤ α * θ₁ / 12 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε₂ : 12 * ε * K ≤ α * ζ * θ₂ := by
    have h : ε ≤ α * ζ * θ₂ / (12 * K) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hεν : ε ≤ ν / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hζν : 2 * (ζ + (2 * d * ζ + 2 * ε)) ≤ ν / 2 := by linarith
  -- the net and the radius of the cube
  obtain ⟨𝒩, h𝒩, k₀, hk₀⟩ := F.exists_cellApprox hd hθ hκ (K := (K : ℝ))
    (by exact_mod_cast hK) hε0
  have h𝒩₂ : ∀ G ∈ 𝒩, ContDiff ℝ 2 G := fun G hG => (h𝒩 G hG).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨R₀, hR₀1, hsub⟩ := exists_lt_subset_ball (isCompact_cube b L).isClosed
    F.cube_subset_ball
  have hR : ∀ X ∈ cube b L, ‖X‖ ≤ R₀ := fun X hX => (mem_ball_zero_iff.1 (hsub hX)).le
  -- the choice of `k`
  set C : ℝ := 2 * ε * K / ζ with hC_def
  have hC : 0 ≤ C := by positivity
  have hks : Tendsto S.ks atTop atTop := S.strictMono_ks.tendsto_atTop
  have ev₁ : ∀ᶠ i in atTop, k₀ ≤ S.ks i ∧ 1 ≤ S.ks i :=
    hks.eventually ((eventually_ge_atTop k₀).and (eventually_ge_atTop 1))
  have ev₂ : ∀ᶠ i in atTop, |S.dk (S.ks i) - S.dstar| ≤ ν := by
    filter_upwards [S.tendsto_dk.eventually (closedBall_mem_nhds S.dstar hν)] with i hi
    rwa [Real.dist_eq] at hi
  have ev₃ : ∀ᶠ i in atTop, 2 ≤ ((K * S.ks i : ℕ) : ℝ) * (1 - R₀) := by
    filter_upwards [hks.eventually (eventually_ge_atTop ⌈2 / (1 - R₀)⌉₊)] with i hi
    have h₁ : 2 / (1 - R₀) ≤ S.ks i := Nat.ceil_le.1 hi
    rw [div_le_iff₀ (by linarith)] at h₁
    have h₂ : (S.ks i : ℝ) ≤ ((K * S.ks i : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ hK
    have h₃ := mul_le_mul_of_nonneg_right h₂ (by linarith : (0 : ℝ) ≤ 1 - R₀)
    linarith
  have ev₄ := hks.eventually (eventually_count_mul_exp_lt hL.le hC ha
    (by linarith : ε + c * L ≤ a / 2) (d - 1) d hq)
  obtain ⟨i, ⟨hk₀i, hk1⟩, hdk, hKR, hcount⟩ := (ev₁.and (ev₂.and (ev₃.and ev₄))).exists
  set k := S.ks i with hk_def
  have hk : 0 < k := hk1
  obtain ⟨hlog, hcellF⟩ := hk₀ k hk₀i
  have hcell : ∀ W ∈ 𝒞, ∃ G ∈ 𝒩, ∃ s : (Fin d → Fin (cellCount L k)) → Fin d → ℝ,
      IsCellApprox b L K k S.dstar ν α F.σ ε (extendBall W) G s := by
    rintro _ ⟨P, hP, rfl⟩
    exact hcellF P hP
  set B : ℕ := ⌈ε * K * k / ζ⌉₊ + 1 with hB_def
  have hx0 : 0 ≤ ε * K * k / ζ := by positivity
  have hB : ε * K * k / ζ + 1 ≤ B := by
    rw [hB_def]
    push_cast
    linarith [Nat.le_ceil (ε * K * k / ζ)]
  have hfix := S.measure_le_card_mul hd hθ hκ hgreen hdens hgood hrow hk hL.le hν hα F.sign
    h𝒩₂ hcell j rfl hζ hθ₁ hθ₂ hε hε₁ hε₂ hB hR hKR hdk hζν
  set n := cellCount L k with hn
  set M := ⌈α / (4 * L ^ (d - 1)) * k⌉₊ with hM
  set Ch := countedChoices b L k S.dstar ν α F.σ 𝒩 j θ₁ θ₂ B with hCh
  -- the count against the geometric decay
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcard₁ : (#Ch : ℝ) ≤ #𝒩 * n ^ (d - 1) * (2 * B + 1) ^ d * Real.exp (c * n) :=
    card_countedChoices_le 𝒩 j hc hc1 B
  have h𝒩e : (#𝒩 : ℝ) ≤ Real.exp (ε * k) := by
    rcases Nat.eq_zero_or_pos #𝒩 with h0 | h0
    · rw [h0, Nat.cast_zero]
      exact (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h0)).1 hlog
  have hnL : (n : ℝ) ≤ L * k := Nat.floor_le (by positivity)
  have hBC : (2 * B + 1 : ℝ) ≤ C * k + 5 := by
    have h := Nat.ceil_lt_add_one hx0
    have e : C * k = 2 * (ε * K * k / ζ) := by
      rw [hC_def]
      ring
    rw [hB_def, e]
    push_cast
    linarith
  have hpow : (2⁻¹ : ℝ) ^ M ≤ Real.exp (-(a * k)) := by
    have e : (2⁻¹ : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log two_pos]
    rw [e, ← Real.exp_nat_mul, Real.exp_le_exp]
    have h₁ : α / (4 * L ^ (d - 1)) * k ≤ M := Nat.le_ceil _
    have h₂ : a * k = α / (4 * L ^ (d - 1)) * k * Real.log 2 := by
      rw [ha_def]
      ring
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Real.log_pos one_lt_two).le
    rw [h₂]
    linarith
  have hreal : (#Ch : ℝ) * (2⁻¹ : ℝ) ^ M < q := by
    calc (#Ch : ℝ) * (2⁻¹ : ℝ) ^ M
        ≤ #𝒩 * n ^ (d - 1) * (2 * B + 1) ^ d * Real.exp (c * n) * Real.exp (-(a * k)) :=
          mul_le_mul hcard₁ hpow (by positivity) (by positivity)
      _ ≤ Real.exp (ε * k) * (L * k) ^ (d - 1) * (C * k + 5) ^ d * Real.exp (c * (L * k)) *
            Real.exp (-(a * k)) := by
          gcongr
      _ < q := hcount
  have e : (#Ch : ℝ≥0∞) * 2⁻¹ ^ M = ENNReal.ofReal ((#Ch : ℝ) * (2⁻¹ : ℝ) ^ M) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hlt : (#Ch : ℝ≥0∞) * 2⁻¹ ^ M < (S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)) 𝒞 := by
    rw [e, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)]
    exact hreal
  exact (hfix.trans_lt hlt).false

/-- **The forcing identity.** See the module docstring. -/
theorem MedianSubseq.ae_forcing_eq_const (hgood : GoodCubeEstimate d p) {A K : ℕ}
    {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K E) (S : MedianSubseq d p K) :
    ∀ᵐ W ∂(S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)),
      ∀ f : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)), (W, f) ∈ profilePairs d θ κ →
        (f : Space d → ℝ) =ᵐ[volume.restrict (ball (0 : Space d) 1)]
          fun _ => 2 * d * (θ * κ) * S.dstar := by
  by_contra h
  obtain ⟨F, hF⟩ := exists_designatedFamily (by omega) (mul_pos hθ hκ)
    (S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)) S.dstar h
  exact hF.ne' (S.measure_designated_eq_zero hd hθ hκ hgreen hdens hgood hrow F)

end SandpileBall
