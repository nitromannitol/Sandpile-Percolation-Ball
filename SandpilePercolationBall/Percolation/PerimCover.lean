import SandpilePercolationBall.Percolation.PerimFrameBound
import SandpilePercolationBall.Percolation.PerimEnum
import SandpilePercolationBall.Percolation.PerimTail

/-!
# Covering the failures of the perimeter bound by frames

The inputs of the perimeter bound are collected in `PerimInputs`. A frame of size `N`
(`PerimSetup.perimFrames`) consists of `N / D` labeled tiles among the endpoints of a
plaquette-connected set `E` of `N` bonds based in a box of radius linear in `N`
(`plaquetteAnimals`), and a pair `(T, R)` of sets of sites carrying the charge, taken from the
family `poles E`. There are at most `(2R + 1)^d Λ^N K_T Λ_T^N 4^N L^(N/D)` frames of size `N`
(`card_perimFrames_le`). Outside the perimeter event, inside the good event and with a Green
function, a configuration lies in the frame set of a frame of some size `N ≥ n`
(`PerimInputs.exists_mem_perimFrameSet`).
-/

namespace SandpileBall

open Finset MeasureTheory Filter Topology

variable {d : ℕ}

/-- The endpoints of a set of bonds. -/
def bondEnds (E : Finset (Bond d)) : Finset (Site d) :=
  E.biUnion fun b => {b.1, b.1 + unitVec b.2}

theorem card_bondEnds_le (E : Finset (Bond d)) : #(bondEnds E) ≤ 2 * #E := by
  unfold bondEnds
  refine card_biUnion_le.trans ?_
  calc ∑ b ∈ E, #({b.1, b.1 + unitVec b.2} : Finset (Site d)) ≤ ∑ _b ∈ E, 2 :=
        sum_le_sum fun b _ => card_le_two
    _ = 2 * #E := by rw [sum_const, smul_eq_mul, mul_comm]

theorem outerEnd_mem_bondEnds {F : Finset (Site d)} {E : Finset (Bond d)} {b : Bond d}
    (hb : b ∈ E) : outerEnd F b ∈ bondEnds E := by
  refine mem_biUnion.2 ⟨b, hb, ?_⟩
  unfold outerEnd
  split_ifs <;> simp

/-- The radius of the box containing a base point of a boundary of `N` bonds within `C_* N` of
the root `ρ`. -/
noncomputable def perimRadius (ρ : Site d) (Cstar : ℝ) (N : ℕ) : ℕ :=
  (∑ i, (ρ i).natAbs) + (⌈Cstar⌉₊ + 1) * N

/-- **The inputs of the perimeter bound** at the root `ρ`, for the setup `S`, the percolation
parameter `p` and the events `Good C_* n`. -/
structure PerimInputs (S : PerimSetup d) (p : unitInterval) (ρ : Site d)
    (Good : ℝ → ℕ → Set (Config d)) where
  /-- The ratio of boundary bonds to labeled tiles. -/
  D : ℕ
  D_pos : 0 < D
  /-- The number of good candidate bonds per labeled tile. -/
  m : ℕ
  /-- The families of pairs `(T, R)` of sets of sites carrying the charge, indexed by the
boundary. -/
  poles : Finset (Bond d) → Finset (Finset (Site d) × Finset (Site d))
  /-- The prefactor of the number of choices of `(T, R)`. -/
  KT : ℕ
  /-- The growth rate of the number of choices of `(T, R)`. -/
  ΛT : ℕ
  one_le_ΛT : 1 ≤ ΛT
  card_poles_le : ∀ E, #(poles E) ≤ KT * ΛT ^ #E
  /-- The factor in the bound on the size of `T`. -/
  lamT : ℝ
  /-- The threshold for the constants `C₁, C₂` from which selection works. -/
  Csel : ℝ
  /-- A failure of the perimeter bound has a certificate for a frame with `(T, R)` in `poles`. -/
  select : ∀ (C₁ C₂ Cstar : ℝ) (n : ℕ) (ω : Config d), Csel ≤ C₁ → Csel ≤ C₂ → 0 ≤ Cstar →
    ω ∈ Good Cstar n → ω ∈ S.greenSet → ∀ w A τ, IsPerimFailure ω S.l ρ n C₁ C₂ Cstar w A τ →
      ∃ P T R, (T, R) ∈ poles (edgeBoundary (witnessFill S.l w A τ)) ∧
        (#T : ℝ) * min C₁ C₂ ≤ lamT * #(edgeBoundary (witnessFill S.l w A τ)) ∧
        #P = #(edgeBoundary (witnessFill S.l w A τ)) / D ∧
        S.IsPerimCert ρ n m C₁ C₂ Cstar ω P T R w A τ
  /-- Green functions exist almost surely. -/
  measure_greenSet_compl : percolation d p S.greenSetᶜ = 0
  /-- The good events are measurable. -/
  measurableSet_good : ∀ Cstar n, MeasurableSet (Good Cstar n)
  /-- The good events have probability tending to one. -/
  tendsto_good : ∀ Cstar : ℝ, 0 ≤ Cstar →
    Tendsto (fun n => percolation d p (Good Cstar n)) atTop (𝓝 1)
  /-- Detection of one candidate bond by the observations. -/
  visibleSingle : S.VisibleSingle (perimEps d) (2 * d + 3 / 2)
  /-- Detection of two candidate bonds by the observations. -/
  visiblePair : S.VisiblePair (perimEps d) (2 * d + 3 / 2)

namespace PerimSetup

variable (S : PerimSetup d)

theorem isPerimCert_zero {ρ : Site d} {n m : ℕ} {C₁ C₂ Cstar : ℝ} {ω : Config d}
    {P : Finset (Site d × Fin S.L)} {T R : Finset (Site d)} {w : Site d →₀ ℚ}
    {A : Finset (Site d)} {τ : Site d} (h : S.IsPerimCert ρ n m C₁ C₂ Cstar ω P T R w A τ) :
    S.IsPerimCert ρ 0 m C₁ C₂ Cstar ω P T R w A τ :=
  ⟨⟨h.1.1, Nat.zero_le _, h.1.2.2⟩, h.2⟩

open scoped Classical in
/-- **The frames of size `N`**: `N / D` labeled tiles among the endpoints of a plaquette-connected
set `E` of `N` bonds based near the root, and a pair `(T, R)` from `poles E` with
`#T ≤ δ (N / D)`. -/
noncomputable def perimFrames (poles : Finset (Bond d) → Finset (Finset (Site d) × Finset (Site d)))
    (D : ℕ) (ρ : Site d) (Cstar δ : ℝ) (N : ℕ) :
    Finset (Finset (Site d × Fin S.L) × Finset (Site d) × Finset (Site d)) :=
  (plaquetteAnimals N (perimRadius ρ Cstar N)).biUnion fun E => (poles E).biUnion fun TR =>
    ((labelledSubsets S.L (bondEnds E) (N / D)).filter fun _ =>
      (#TR.1 : ℝ) ≤ δ * ((N / D : ℕ) : ℝ)).image fun P => (P, TR)

theorem card_perimFrames_le
    {poles : Finset (Bond d) → Finset (Finset (Site d) × Finset (Site d))} {KT ΛT : ℕ}
    (hpoles : ∀ E, #(poles E) ≤ KT * ΛT ^ #E) (D : ℕ) (ρ : Site d) (Cstar δ : ℝ) (N : ℕ) :
    #(S.perimFrames poles D ρ Cstar δ N) ≤
      (2 * perimRadius ρ Cstar N + 1) ^ d * plaquetteConst d ^ N *
        ((KT * ΛT ^ N) * (2 ^ (2 * N) * S.L ^ (N / D))) := by
  classical
  unfold perimFrames
  refine card_biUnion_le.trans ?_
  have hE : ∀ E ∈ plaquetteAnimals (d := d) N (perimRadius ρ Cstar N),
      #((poles E).biUnion fun TR =>
        ((labelledSubsets S.L (bondEnds E) (N / D)).filter fun _ =>
          (#TR.1 : ℝ) ≤ δ * ((N / D : ℕ) : ℝ)).image fun P => (P, TR)) ≤
        (KT * ΛT ^ N) * (2 ^ (2 * N) * S.L ^ (N / D)) := by
    intro E hE
    have hEc : #E = N := (mem_plaquetteAnimals.1 hE).1
    refine card_biUnion_le.trans ?_
    calc ∑ TR ∈ poles E, #(((labelledSubsets S.L (bondEnds E) (N / D)).filter fun _ =>
          (#TR.1 : ℝ) ≤ δ * ((N / D : ℕ) : ℝ)).image fun P => (P, TR))
        ≤ ∑ _TR ∈ poles E, 2 ^ (2 * N) * S.L ^ (N / D) := by
          refine sum_le_sum fun TR _ => card_image_le.trans ((card_filter_le _ _).trans
            ((card_labelledSubsets_le _ _ _).trans (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right two_pos ?_))))
          rw [← hEc]
          exact card_bondEnds_le E
      _ = #(poles E) * (2 ^ (2 * N) * S.L ^ (N / D)) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (hEc ▸ hpoles E)
  calc _ ≤ ∑ _E ∈ plaquetteAnimals (d := d) N (perimRadius ρ Cstar N),
        (KT * ΛT ^ N) * (2 ^ (2 * N) * S.L ^ (N / D)) := sum_le_sum hE
    _ = #(plaquetteAnimals (d := d) N (perimRadius ρ Cstar N)) *
        ((KT * ΛT ^ N) * (2 ^ (2 * N) * S.L ^ (N / D))) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_plaquetteAnimals_le N _)

/-- The numeric core of the bound on `#T`: from `#T min(C₁, C₂) ≤ λ N` with `min(C₁, C₂)` at least
`2 D |λ| / δ + 1` and `N ≥ 2D`, we get `#T ≤ δ (N / D)`. -/
theorem le_delta_mul_div_of_mul_le {t M lam δ : ℝ} {N D : ℕ} (hD : 0 < D) (hN : 2 * D ≤ N)
    (hδ : 0 < δ) (hM : 2 * D * |lam| / δ + 1 ≤ M) (h : t * M ≤ lam * N) :
    t ≤ δ * ((N / D : ℕ) : ℝ) := by
  set J : ℕ := N / D with hJ
  have hlt : N < J * D + D := Nat.lt_div_mul_add hD
  have hlt' : (N : ℝ) < J * D + D := by exact_mod_cast hlt
  have hN' : (2 * D : ℝ) ≤ N := by exact_mod_cast hN
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hNJ : (N : ℝ) ≤ 2 * D * J := by nlinarith
  have hJpos : (0 : ℝ) < J := by
    by_contra hJ0
    have : (J : ℝ) = 0 := le_antisymm (not_lt.1 hJ0) (Nat.cast_nonneg J)
    rw [this] at hlt'
    linarith
  have hδJ : 0 < δ * J := mul_pos hδ hJpos
  have hlam : 0 ≤ 2 * D * |lam| / δ := by positivity
  have hM₀ : 0 < M := by linarith
  have key : t * M < δ * J * M := by
    calc t * M ≤ lam * N := h
      _ ≤ |lam| * N := mul_le_mul_of_nonneg_right (le_abs_self lam) (Nat.cast_nonneg N)
      _ ≤ |lam| * (2 * D * J) := mul_le_mul_of_nonneg_left hNJ (abs_nonneg lam)
      _ = 2 * D * |lam| / δ * (δ * J) := by field_simp
      _ ≤ (M - 1) * (δ * J) := mul_le_mul_of_nonneg_right (by linarith) hδJ.le
      _ < δ * J * M := by nlinarith
  exact (lt_of_mul_lt_mul_right key hM₀.le).le

/-- The numeric core of the summation: if `A ≥ 1`, `x > 0` and `A^D x < 1`, then `x ≤ 1` and
`θ = A x^(1/D) < 1`. -/
theorem perim_theta_lt_one {A x : ℝ} {D : ℕ} (hD : 0 < D) (hA : 1 ≤ A) (hx₀ : 0 < x)
    (hAx : A ^ D * x < 1) : x ≤ 1 ∧ A * x ^ (1 / (D : ℝ)) < 1 := by
  have hAD : 1 ≤ A ^ D := one_le_pow₀ hA
  have hA0 : 0 < A := by linarith
  have hAD0 : 0 < A ^ D := by positivity
  refine ⟨by linarith [le_mul_of_one_le_left hx₀.le hAD], ?_⟩
  have hx' : x < (A ^ D)⁻¹ := by
    rw [lt_inv_comm₀ hx₀ hAD0, inv_eq_one_div, lt_div_iff₀ hx₀]
    linarith
  have h1 : x ^ (1 / (D : ℝ)) < ((A ^ D)⁻¹) ^ (1 / (D : ℝ)) :=
    Real.rpow_lt_rpow hx₀.le hx' (by positivity)
  have h2 : ((A ^ D)⁻¹) ^ (1 / (D : ℝ)) = A⁻¹ := by
    rw [Real.inv_rpow hAD0.le, one_div, Real.pow_rpow_inv_natCast hA0.le hD.ne']
  rw [h2] at h1
  calc A * x ^ (1 / (D : ℝ)) < A * A⁻¹ := mul_lt_mul_of_pos_left h1 hA0
    _ = 1 := mul_inv_cancel₀ hA0.ne'

end PerimSetup

namespace PerimInputs

variable {S : PerimSetup d} {p : unitInterval} {ρ : Site d} {Good : ℝ → ℕ → Set (Config d)}

/-- **Covering the failures.** Outside the perimeter event, inside the good event and with a
Green function, the configuration lies in the frame set of a frame of size `N ≥ n`. -/
theorem exists_mem_perimFrameSet (I : PerimInputs S p ρ Good) (hd : 2 ≤ d) {C₁ C₂ Cstar δ : ℝ}
    (hδ : 0 < δ) (hC₁ : I.Csel ≤ C₁) (hC₂ : I.Csel ≤ C₂)
    (hC₁' : 2 * I.D * |I.lamT| / δ + 1 ≤ C₁) (hC₂' : 2 * I.D * |I.lamT| / δ + 1 ≤ C₂)
    (hCs : 0 ≤ Cstar) {n : ℕ} (hn : 2 * I.D ≤ n) (hn₁ : 1 ≤ n) {ω : Config d}
    (hω : ω ∉ perimEvent S.l ρ n C₁ C₂ Cstar) (hG : ω ∈ Good Cstar n) (hg : ω ∈ S.greenSet) :
    ∃ N, n ≤ N ∧ ∃ φ ∈ S.perimFrames I.poles I.D ρ Cstar δ N,
      ω ∈ S.perimFrameSet ρ 0 I.m C₁ C₂ Cstar φ.1 φ.2.1 φ.2.2 := by
  classical
  obtain ⟨w, A, τ, hfail⟩ := exists_isPerimFailure_of_notMem hω
  obtain ⟨P, T, R, hTR, hTcard, hPcard, hcert⟩ :=
    I.select C₁ C₂ Cstar n ω hC₁ hC₂ hCs hG hg w A τ hfail
  have hnN : n ≤ #(edgeBoundary (witnessFill S.l w A τ)) := hfail.2.1
  obtain ⟨c, hcC, hcρ⟩ := hfail.2.2.1
  have hconn : IsConnectedFor (supAdj 2) (witnessComp S.l w A τ) :=
    isConnectedFor_componentFor fun _ _ h => h.symm
  refine ⟨_, hnN, (P, T, R), ?_, hg, w, A, τ, S.isPerimCert_zero hcert⟩
  obtain ⟨b, hb⟩ : (edgeBoundary (witnessFill S.l w A τ)).Nonempty := card_pos.1 (by omega)
  have hEmem : edgeBoundary (witnessFill S.l w A τ) ∈ plaquetteAnimals
      #(edgeBoundary (witnessFill S.l w A τ))
      (perimRadius ρ Cstar #(edgeBoundary (witnessFill S.l w A τ))) := by
    refine mem_plaquetteAnimals.2 ⟨rfl, ⟨b, hb, mem_boxFinset.2 fun k => ?_⟩,
      isConnectedFor_plaquetteAdj_edgeBoundary_filledThickening hd hconn⟩
    have h₁ : |b.1 k - c k| ≤ (#(edgeBoundary (witnessFill S.l w A τ)) : ℤ) :=
      abs_fst_sub_le_card_edgeBoundary_filledThickening hd hconn hcC hb k
    have h₃ : |c k - ρ k| ≤ ((⌈Cstar⌉₊ * #(edgeBoundary (witnessFill S.l w A τ)) : ℕ) : ℤ) := by
      have h₂ : ((|c k - ρ k| : ℤ) : ℝ) ≤
          ((⌈Cstar⌉₊ * #(edgeBoundary (witnessFill S.l w A τ)) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact (hcρ k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil Cstar) (Nat.cast_nonneg _))
      exact_mod_cast h₂
    have h₄ : |ρ k| ≤ ((∑ i, (ρ i).natAbs : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast single_le_sum (fun i _ => Nat.zero_le ((ρ i).natAbs)) (mem_univ k)
    have h₅ : |b.1 k| ≤ |b.1 k - c k| + |c k - ρ k| + |ρ k| := by
      calc |b.1 k| = |(b.1 k - c k) + (c k - ρ k) + ρ k| := by ring_nf
        _ ≤ |(b.1 k - c k) + (c k - ρ k)| + |ρ k| := abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    have hR : ((perimRadius ρ Cstar #(edgeBoundary (witnessFill S.l w A τ)) : ℕ) : ℤ) =
        ((∑ i, (ρ i).natAbs : ℕ) : ℤ) +
          ((⌈Cstar⌉₊ * #(edgeBoundary (witnessFill S.l w A τ)) : ℕ) : ℤ) +
          (#(edgeBoundary (witnessFill S.l w A τ)) : ℤ) := by
      unfold perimRadius
      push_cast
      ring
    rw [hR]
    linarith
  refine mem_biUnion.2 ⟨_, hEmem, mem_biUnion.2 ⟨(T, R), hTR, mem_image.2 ⟨P, ?_, rfl⟩⟩⟩
  refine mem_filter.2 ⟨mem_labelledSubsets (fun π hπ => ?_) (fun π hπ π' hπ' h => ?_) hPcard, ?_⟩
  · obtain ⟨b', hb', hb'eq⟩ := mem_image.1 (hcert.2.1.1 π hπ)
    rw [← hb'eq]
    exact outerEnd_mem_bondEnds hb'
  · by_contra hne
    obtain ⟨i, hi⟩ := hcert.2.1.2.1 π hπ π' hπ' hne
    rw [h, sub_self, abs_zero] at hi
    exact absurd hi (not_lt.2 (Nat.cast_nonneg _))
  · have hmin : 2 * I.D * |I.lamT| / δ + 1 ≤ min C₁ C₂ := le_min hC₁' hC₂'
    exact PerimSetup.le_delta_mul_div_of_mul_le I.D_pos (hn.trans hnN) hδ hmin hTcard

end PerimInputs

end SandpileBall
