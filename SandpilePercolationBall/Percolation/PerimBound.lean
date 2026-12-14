import SandpilePercolationBall.Percolation.PerimCover

/-!
# The perimeter bound

We prove the perimeter bound (perim) from explicit inputs (`PerimInputs`): for `C₁, C₂` large
and every `C_* ≥ 0`, the configurations satisfying both lines of (perim) at the root `ρ` with
threshold `n` have probability tending to one as `n → ∞` (`perim_bound`).

## The inputs

* (i) *selection* (`PerimInputs.select`): on an event `Good C_* n` (in the application: at most
  a small fraction of irregular tiles in every connected set of `N ≥ n` tiles within `C_* N` of
  the root), every failing witness with boundary of `N` bonds admits a certificate on a frame
  `(P, T, R)` with `N / D` labelled positions, at least `m` good letters per position, poles `T`
  from a family of at most `K_T Λ_T ^ N` choices with `#T min(C₁, C₂) ≤ λ_T N`;
* (ii) *visibility* (`VisibleSingle`, `VisiblePair`) with smallness `perimEps d` and exponent
  `2d + 3/2`;
* Green functions almost surely, and `P(Good C_* n) → 1`.

## The argument

Outside the perimeter event and inside `Good C_* n`, the frame of a certificate lies in the
finite family `perimFrames N`: the boundary is a plaquette-connected set of `N` bonds based in a
box of radius linear in `N` (`plaquetteAnimals`), the poles come from the pole family, and the
labelled positions from the endpoints of the boundary bonds. There are at most
`(2R + 1)^d Λ^N K_T Λ_T^N 4^N L^(N/D)` frames, with `Λ = plaquetteConst d`, and each frame set
has probability at most `r^(N/D)` with `r = (p/(1-p)) e / m` (`measureReal_perimFrameSet_le` with
rate `c = 1`). If `(4 Λ Λ_T)^D L (p/(1-p)) e < m` this is summable in `N` with vanishing tails.
-/

namespace SandpileBall

open Finset MeasureTheory Filter Topology

variable {d : ℕ}

namespace PerimInputs

variable {S : PerimSetup d} {p : unitInterval} {ρ : Site d} {Good : ℝ → ℕ → Set (Config d)}

/-- The frame sets of size `N` have total probability at most `#frames · r^(N/D)` with
`r = (p/(1-p)) e / m`. -/
theorem measureReal_biUnion_perimFrames_le (I : PerimInputs S p ρ Good) (hd : 2 ≤ d)
    (hp₁ : (p : ℝ) < 1) (hb : 2 ≤ S.bsz) (hm : 0 < I.m) (C₁ C₂ Cstar : ℝ) (N : ℕ) :
    (percolation d p).real (⋃ φ ∈ S.perimFrames I.poles I.D ρ Cstar
        (perimDelta d S.bsz S.q 1) N, S.perimFrameSet ρ 0 I.m C₁ C₂ Cstar φ.1 φ.2.1 φ.2.2) ≤
      #(S.perimFrames I.poles I.D ρ Cstar (perimDelta d S.bsz S.q 1) N) *
        ((p / (1 - p)) * Real.exp 1 / I.m) ^ (N / I.D) := by
  classical
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun φ hφ => ?_
  obtain ⟨E, -, hφ⟩ := mem_biUnion.1 hφ
  obtain ⟨TR, -, hφ⟩ := mem_biUnion.1 hφ
  obtain ⟨P, hP, rfl⟩ := mem_image.1 hφ
  obtain ⟨hPmem, hT⟩ := mem_filter.1 hP
  have hcard := card_of_mem_labelledSubsets hPmem
  have h := S.measureReal_perimFrameSet_le hd p hp₁ hb (Q := S.q) one_pos le_rfl
    I.visibleSingle I.visiblePair (ρ := ρ) (n := 0) (C₁ := C₁) (C₂ := C₂) (Cstar := Cstar)
    (P := P) (T := TR.1) (R := TR.2) hm (by rw [hcard]; exact hT)
  rw [hcard] at h
  exact h

/-- **The perimeter bound, on the good event.** If `(4 Λ Λ_T)^D L (p/(1-p)) e < m`, then for
`C₁, C₂` large and every `C_* ≥ 0` the probability of failing (perim) on `Good C_* n` tends to
zero. -/
theorem tendsto_measureReal_compl_perimEvent_inter (I : PerimInputs S p ρ Good) (hd : 2 ≤ d)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (hb : 2 ≤ S.bsz) (hL : 0 < S.L)
    (hm : ((4 * plaquetteConst d * I.ΛT : ℕ) : ℝ) ^ I.D * (S.L * (p / (1 - p)) * Real.exp 1) <
      I.m) :
    ∃ C₀ : ℝ, ∀ C₁ C₂ : ℝ, C₀ ≤ C₁ → C₀ ≤ C₂ → ∀ Cstar : ℝ, 0 ≤ Cstar →
      Tendsto (fun n => (percolation d p).real
        ((perimEvent S.l ρ n C₁ C₂ Cstar)ᶜ ∩ Good Cstar n)) atTop (𝓝 0) := by
  classical
  set δ := perimDelta d S.bsz S.q 1 with hδdef
  have hδ : 0 < δ := perimDelta_pos _ _ _ _
  refine ⟨max I.Csel (2 * I.D * |I.lamT| / δ + 1), fun C₁ C₂ hC₁ hC₂ Cstar hCs => ?_⟩
  have h1p : 0 < 1 - (p : ℝ) := by linarith
  set A : ℝ := ((4 * plaquetteConst d * I.ΛT : ℕ) : ℝ) with hA
  have hA1 : 1 ≤ A := by
    have h₁ : 0 < plaquetteConst d := Nat.mul_pos (by omega) (pow_pos (by norm_num) _)
    have h₂ : 1 ≤ 4 * plaquetteConst d * I.ΛT :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by norm_num) h₁) I.one_le_ΛT)
    rw [hA]
    exact_mod_cast h₂
  have hm0 : 0 < I.m := by
    have : (0 : ℝ) < I.m := lt_of_le_of_lt (by positivity) hm
    exact_mod_cast this
  set r : ℝ := (p / (1 - p)) * Real.exp 1 / I.m with hr
  set x : ℝ := S.L * r with hx
  have hx0 : 0 < x := by
    have : (0 : ℝ) < S.L := by exact_mod_cast hL
    have : (0 : ℝ) < I.m := by exact_mod_cast hm0
    positivity
  have hAx : A ^ I.D * x < 1 := by
    have hm' : (0 : ℝ) < I.m := by exact_mod_cast hm0
    have : A ^ I.D * x = A ^ I.D * (S.L * (p / (1 - p)) * Real.exp 1) / I.m := by
      rw [hx, hr]
      ring
    rw [this, div_lt_one hm']
    exact hm
  obtain ⟨hx1, hθ⟩ := PerimSetup.perim_theta_lt_one I.D_pos hA1 hx0 hAx
  set θ : ℝ := A * x ^ (1 / (I.D : ℝ)) with hθdef
  have hθ0 : 0 ≤ θ := mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)
  set c₀ : ℕ := 2 * (∑ i, (ρ i).natAbs) + 2 * ⌈Cstar⌉₊ + 3 with hc₀
  set K : ℝ := I.KT * (c₀ : ℝ) ^ d * x⁻¹ with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (inv_nonneg.2 hx0.le)
  set B : ℕ → Set (Config d) := fun N => if 2 * I.D ≤ N then
    ⋃ φ ∈ S.perimFrames I.poles I.D ρ Cstar δ N,
      S.perimFrameSet ρ 0 I.m C₁ C₂ Cstar φ.1 φ.2.1 φ.2.2 else ∅ with hBdef
  have hB : ∀ N, (percolation d p).real (B N) ≤ K * ((N : ℝ) + 1) ^ d * θ ^ N := by
    intro N
    by_cases hN : 2 * I.D ≤ N
    · simp only [B, hN, ↓reduceIte]
      refine (I.measureReal_biUnion_perimFrames_le hd hp₁ hb hm0 C₁ C₂ Cstar N).trans ?_
      have hcard := S.card_perimFrames_le I.card_poles_le I.D ρ Cstar δ N
      have hcard' : (#(S.perimFrames I.poles I.D ρ Cstar δ N) : ℝ) ≤
          (((2 * perimRadius ρ Cstar N + 1 : ℕ) : ℝ) ^ d * (plaquetteConst d : ℝ) ^ N *
            ((I.KT * (I.ΛT : ℝ) ^ N) * (2 ^ (2 * N) * (S.L : ℝ) ^ (N / I.D)))) := by
        exact_mod_cast hcard
      have hrad : ((2 * perimRadius ρ Cstar N + 1 : ℕ) : ℝ) ≤ c₀ * ((N : ℝ) + 1) := by
        have : 2 * perimRadius ρ Cstar N + 1 ≤ c₀ * (N + 1) := by
          unfold perimRadius
          rw [hc₀]
          nlinarith [Nat.zero_le ((∑ i, (ρ i).natAbs) * N), Nat.zero_le (⌈Cstar⌉₊ * N)]
        exact_mod_cast this
      have hxJ := pow_div_le_inv_mul_rpow hx0 hx1 N I.D I.D_pos
      have hr0 : 0 ≤ r := by
        have : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
        positivity
      have h4 : (2 : ℝ) ^ (2 * N) = 4 ^ N := by
        rw [pow_mul]
        norm_num
      calc (#(S.perimFrames I.poles I.D ρ Cstar δ N) : ℝ) * r ^ (N / I.D)
          ≤ (((2 * perimRadius ρ Cstar N + 1 : ℕ) : ℝ) ^ d * (plaquetteConst d : ℝ) ^ N *
            ((I.KT * (I.ΛT : ℝ) ^ N) * (2 ^ (2 * N) * (S.L : ℝ) ^ (N / I.D)))) *
              r ^ (N / I.D) := by gcongr
        _ = ((2 * perimRadius ρ Cstar N + 1 : ℕ) : ℝ) ^ d * I.KT * A ^ N * x ^ (N / I.D) := by
            rw [h4, hA, hx]
            push_cast
            ring
        _ ≤ (c₀ * ((N : ℝ) + 1)) ^ d * I.KT * A ^ N *
              (x⁻¹ * (x ^ (1 / (I.D : ℝ))) ^ N) := by gcongr
        _ = K * ((N : ℝ) + 1) ^ d * θ ^ N := by
            rw [hK, hθdef, mul_pow (c₀ : ℝ), mul_pow A]
            ring
    · simp only [B, hN, ↓reduceIte, measureReal_empty]
      positivity
  have htail := tendsto_measureReal_iUnion_ge (percolation d p) B d hK0 hθ0 hθ hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (2 * I.D + 1)] with n hn
  have hsub : (perimEvent S.l ρ n C₁ C₂ Cstar)ᶜ ∩ Good Cstar n ⊆
      S.greenSetᶜ ∪ ⋃ N : ℕ, ⋃ (_ : n ≤ N), B N := by
    rintro ω ⟨hω, hG⟩
    by_cases hg : ω ∈ S.greenSet
    · right
      obtain ⟨N, hnN, φ, hφ, hωφ⟩ := I.exists_mem_perimFrameSet hd hδ
        (le_of_max_le_left hC₁) (le_of_max_le_left hC₂) (le_of_max_le_right hC₁)
        (le_of_max_le_right hC₂) hCs (by omega) (by omega) hω hG hg
      have hN : 2 * I.D ≤ N := by omega
      refine Set.mem_iUnion₂.2 ⟨N, hnN, ?_⟩
      simp only [B, hN, ↓reduceIte]
      exact Set.mem_iUnion₂.2 ⟨φ, hφ, hωφ⟩
    · exact Or.inl hg
  calc (percolation d p).real ((perimEvent S.l ρ n C₁ C₂ Cstar)ᶜ ∩ Good Cstar n)
      ≤ (percolation d p).real (S.greenSetᶜ ∪ ⋃ N : ℕ, ⋃ (_ : n ≤ N), B N) :=
        measureReal_mono hsub
    _ ≤ (percolation d p).real S.greenSetᶜ +
        (percolation d p).real (⋃ N : ℕ, ⋃ (_ : n ≤ N), B N) := measureReal_union_le _ _
    _ = (percolation d p).real (⋃ N : ℕ, ⋃ (_ : n ≤ N), B N) := by
        rw [measureReal_def, I.measure_greenSet_compl, ENNReal.toReal_zero, zero_add]

end PerimInputs

/-- **The perimeter bound (perim).** Given the inputs at tile side `S.l` with
`(4 Λ Λ_T)^D L (p/(1-p)) e < m`, for `C₁, C₂` large and every `C_* ≥ 0`, both lines of (perim)
hold at the root `ρ` with probability tending to one as `n → ∞`. -/
theorem perim_bound {S : PerimSetup d} {p : unitInterval} {ρ : Site d}
    {Good : ℝ → ℕ → Set (Config d)} (I : PerimInputs S p ρ Good) (hd : 2 ≤ d)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (hb : 2 ≤ S.bsz) (hL : 0 < S.L)
    (hm : ((4 * plaquetteConst d * I.ΛT : ℕ) : ℝ) ^ I.D * (S.L * (p / (1 - p)) * Real.exp 1) <
      I.m) :
    ∃ C₀ : ℝ, ∀ C₁ C₂ : ℝ, C₀ ≤ C₁ → C₀ ≤ C₂ → ∀ Cstar : ℝ, 0 ≤ Cstar →
      Tendsto (fun n => percolation d p {ω | PerimAt ω S.l ρ n C₁ C₂ Cstar}) atTop (𝓝 1) := by
  obtain ⟨C₀, hC₀⟩ := I.tendsto_measureReal_compl_perimEvent_inter hd hp₀ hp₁ hb hL hm
  refine ⟨C₀, fun C₁ C₂ hC₁ hC₂ Cstar hCs => ?_⟩
  set μ := percolation d p
  have hbad := hC₀ C₁ C₂ hC₁ hC₂ Cstar hCs
  have hgood : Tendsto (fun n => μ (Good Cstar n)ᶜ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds (I.tendsto_good Cstar hCs)
      (Or.inl ENNReal.one_ne_top) (a := (1 : ENNReal))
    rw [tsub_self] at h
    refine h.congr fun n => ?_
    rw [prob_compl_eq_one_sub (I.measurableSet_good Cstar n)]
  have hbad' : Tendsto (fun n => μ ((perimEvent S.l ρ n C₁ C₂ Cstar)ᶜ ∩ Good Cstar n))
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_ofReal hbad)
    rw [ENNReal.ofReal_zero] at h
    exact h.congr fun n => ofReal_measureReal
  have hcompl : Tendsto (fun n => μ (perimEvent S.l ρ n C₁ C₂ Cstar)ᶜ) atTop (𝓝 0) := by
    have hsum := hbad'.add hgood
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    calc μ (perimEvent S.l ρ n C₁ C₂ Cstar)ᶜ
        ≤ μ (((perimEvent S.l ρ n C₁ C₂ Cstar)ᶜ ∩ Good Cstar n) ∪ (Good Cstar n)ᶜ) :=
          measure_mono fun ω hω => by
            by_cases hG : ω ∈ Good Cstar n
            · exact Or.inl ⟨hω, hG⟩
            · exact Or.inr hG
      _ ≤ _ := measure_union_le _ _
  have h := ENNReal.Tendsto.sub tendsto_const_nhds hcompl (Or.inl ENNReal.one_ne_top)
    (a := (1 : ENNReal))
  rw [tsub_zero] at h
  refine h.congr fun n => ?_
  rw [← prob_compl_eq_one_sub (measurableSet_perimEvent _ _ _ _ _ _).compl, compl_compl]
  rfl

end SandpileBall
