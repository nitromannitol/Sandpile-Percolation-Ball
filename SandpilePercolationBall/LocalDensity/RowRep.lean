import SandpilePercolationBall.LocalDensity.RowRepInput
import SandpilePercolationBall.LocalDensity.SplittingRow
import SandpilePercolationBall.LocalDensity.InterfacePairing

/-!
# Proposition `row`, first assertion, from (massmoment)

Let `V = infiniteCluster ω`, `L = laplacian ω` and `Φ` a coordinate lift. Almost surely, a
neutral integer charge `f` on a finite set `S ⊆ V` annihilates the second coordinate `Φ_2`,
`β(f) = ∑_{x ∈ S} f(x) Φ(x)_2 = 0`, if and only if it is compactly representable,
`f ∈ compactLattice ω S`.

* *If.* For `f = L w` with `w` finitely supported on `V`, summation by parts gives
  `∑_x L w (x) Φ_2(x) = ∑_x w(x) L Φ_2 (x) = 0`, since `Φ_2` is harmonic on `V`
  (`IsCompactCharge.sum_mul_eq_zero`). This holds for every configuration.
* *Only if.* Fix a neutral integer charge `F` vanishing off a finite set `T`. For `D` large, `T`
  lies in `Q_{D/4}(0)` and `‖F‖₁ ≤ D^{2d}`, and the event that `F` is carried by `V`, is not
  compactly representable, and has `β(F) = 0` against some coordinate lift lies in the event of
  (massmoment). Its probability is therefore at most `exp(-c (log D)^{1.8})` for all large `D`,
  so it is null (`measure_massMoment_eq_zero`). The pairs `(S, f)` with `S` finite and
  `f : S → ℤ` are countably many, which gives the statement for all of them at once, and for all
  coordinate lifts (`rep_of_massMoment`).

Combined with the splitting of Section 5 (`rowProperty_goodRowEvent`), (massmoment) and (perim)
give Proposition `row` (`rowProperty_goodRowEvent_of_massMoment`,
`rowProperty_of_massMoment_perim`).

## Main statements

* `IsCompactCharge.sum_mul_eq_zero`, `sum_mul_eq_zero_of_mem_compactLattice`: compactly
  representable charges annihilate functions harmonic on `V`.
* `measure_massMoment_eq_zero`: a fixed neutral charge is almost surely not both noncompact and
  annihilating the second coordinate of a coordinate lift.
* `rep_of_massMoment`: the field `rep` of `RowProperty`.
* `rowProperty_goodRowEvent_of_massMoment`, `rowProperty_of_massMoment_perim`: Proposition `row`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Compact charges annihilate harmonic functions -/

/-- **Summation by parts.** A compactly representable charge `F` annihilates every function `h`
harmonic on the infinite cluster: `∑_{x ∈ T} F(x) h(x) = 0` for every finite set `T` off which `F`
vanishes. -/
theorem IsCompactCharge.sum_mul_eq_zero {F : Site d → ℤ} (hF : IsCompactCharge ω F)
    {h : Site d → ℝ} (hh : ∀ x ∈ infiniteCluster ω, laplacian ω h x = 0) {T : Finset (Site d)}
    (hT : ∀ x, x ∉ T → F x = 0) : ∑ x ∈ T, (F x : ℝ) * h x = 0 := by
  classical
  obtain ⟨w, hwf, hwV, hw⟩ := hF
  obtain ⟨B, hAB, hB⟩ := exists_finset_superset_openAdj (ω := ω) hwf.toFinset
  have hwA : ∀ y, y ∉ hwf.toFinset → w y = 0 := fun y hy => by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hy
  calc ∑ x ∈ T, (F x : ℝ) * h x = ∑ x ∈ T ∪ B, (F x : ℝ) * h x :=
        Finset.sum_subset Finset.subset_union_left fun x _ hx => by
          rw [hT x hx, Int.cast_zero, zero_mul]
    _ = ∑ x ∈ T ∪ B, laplacian ω w x • h x :=
        Finset.sum_congr rfl fun x _ => by rw [hw x, smul_eq_mul]
    _ = ∑ x ∈ T ∪ B, w x • laplacian ω h x :=
        sum_laplacian_smul_eq_sum_smul_laplacian hwA (hAB.trans Finset.subset_union_right)
          (fun x hx y hxy => Finset.subset_union_right (hB x hx y hxy)) h
    _ = 0 := Finset.sum_eq_zero fun x _ => by
        by_cases hx : x ∈ infiniteCluster ω
        · rw [hh x hx, smul_zero]
        · rw [hwV x hx, zero_smul]

/-- The coordinates of a coordinate lift are harmonic on the infinite cluster. -/
theorem IsCoordinateLift.laplacian_coord_eq_zero {z : Site d} {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω z Φ) (i : Fin d) {x : Site d} (hx : x ∈ infiniteCluster ω) :
    laplacian ω (fun y => Φ y i) x = 0 := by
  rw [← laplacian_apply_coord, hΦ.laplacian_eq_zero x hx]
  rfl

/-- Summing a charge on a finite set `S` is summing its extension by zero over `S`. -/
theorem sum_extendByZero {S : Finset (Site d)} (f : S → ℤ) :
    ∑ x ∈ S, extendByZero S f x = ∑ x : S, f x := by
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun s _ => extendByZero_of_mem f s.2

/-- Pairing a charge on a finite set `S` with `h` is pairing its extension by zero over `S`. -/
theorem sum_extendByZero_mul {S : Finset (Site d)} (f : S → ℤ) (h : Site d → ℝ) :
    ∑ x ∈ S, (extendByZero S f x : ℝ) * h x = ∑ x : S, (f x : ℝ) * h x := by
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun s _ => by rw [extendByZero_of_mem f s.2]

/-- **Compact charges annihilate the coordinates of a lift.** If `f ∈ compactLattice ω S`, then
`∑_{x ∈ S} f(x) Φ(x)_i = 0` for every coordinate lift `Φ` and every coordinate `i`. -/
theorem sum_mul_eq_zero_of_mem_compactLattice {S : Finset (Site d)} {f : S → ℤ}
    (hf : f ∈ compactLattice ω S) {z : Site d} {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω z Φ) (i : Fin d) : ∑ x : S, (f x : ℝ) * Φ x i = 0 := by
  rw [← sum_extendByZero_mul f fun y => Φ y i]
  exact (isCompactCharge_extendByZero_iff.2 hf).sum_mul_eq_zero
    (fun x hx => hΦ.laplacian_coord_eq_zero i hx) fun x hx => extendByZero_of_notMem f hx

/-! ### Noncompact charges do not annihilate the second coordinate -/

/-- `exp(-c (log D)^{1.8}) → 0` as `D → ∞`, for `c > 0`. -/
theorem tendsto_exp_neg_mul_log_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun D : ℕ => Real.exp (-(c * Real.log D ^ (1.8 : ℝ)))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun D : ℕ => Real.log D) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1.8)).comp h₁).const_mul_atTop hc
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h₂)

/-- **A fixed noncompact charge does not annihilate the second coordinate.** Assume
(massmoment). Let `F` be an integer charge vanishing off a finite set `T` with
`∑_{x ∈ T} F(x) = 0`, and let `i` be the second coordinate. Almost surely, it is not the case
that `F` vanishes off the infinite cluster, is not compactly representable, and satisfies
`∑_{x ∈ T} F(x) Φ(x)_i = 0` for some coordinate lift `Φ` at the origin.

For `D` large, `T ⊆ Q_{D/4}(0)` and `‖F‖₁ ≤ D^{2d}`, and this event lies in the event of
(massmoment), whose probability is at most `exp(-c (log D)^{1.8}) → 0`. -/
theorem measure_massMoment_eq_zero {p : unitInterval} (hmass : MassMomentInput d p)
    {F : Site d → ℤ} {T : Finset (Site d)} (hT : ∀ x, x ∉ T → F x = 0)
    (hneutral : ∑ x ∈ T, F x = 0) {i : Fin d} (hi : (i : ℕ) = 1) :
    percolation d p {ω | Function.support F ⊆ infiniteCluster ω ∧ ¬ IsCompactCharge ω F ∧
      ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ ∧ ∑ x ∈ T, (F x : ℝ) * Φ x i = 0} = 0 := by
  classical
  obtain ⟨C, c, -, hc, D₀, hD⟩ := hmass
  have hd : d ≠ 0 := (Fin.pos i).ne'
  obtain ⟨N, hN⟩ := exists_subset_latticeCube T.finite_toSet (0 : Site d)
  set A : Set (Config d) := {ω | Function.support F ⊆ infiniteCluster ω ∧
    ¬ IsCompactCharge ω F ∧
      ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ ∧ ∑ x ∈ T, (F x : ℝ) * Φ x i = 0}
  have hev : ∀ᶠ D : ℕ in atTop,
      (percolation d p).real A ≤ Real.exp (-(c * Real.log D ^ (1.8 : ℝ))) := by
    filter_upwards [eventually_ge_atTop D₀, eventually_ge_atTop (4 * N),
      eventually_ge_atTop (∑ x ∈ T, (F x).natAbs)] with D hD₀ hDN hDl
    have hTQ : ∀ x ∈ T, x ∈ latticeCube 0 (D / 4) :=
      fun x hx => latticeCube_mono (by omega) (hN hx)
    have hsub : T ⊆ siteCubeAt 0 (D / 4) :=
      fun x hx => mem_siteCubeAt_iff_mem_latticeCube.2 (hTQ x hx)
    have hzero : ∀ x ∈ siteCubeAt 0 (D / 4), x ∉ T → F x = 0 := fun x _ hx => hT x hx
    have hsum : ∑ x ∈ siteCubeAt 0 (D / 4), F x = 0 := by
      rw [← Finset.sum_subset hsub hzero, hneutral]
    have hl1 : ∑ x ∈ siteCubeAt 0 (D / 4), |F x| ≤ (D : ℤ) ^ (2 * d) := by
      rw [← Finset.sum_subset hsub fun x hQ hx => by rw [hzero x hQ hx, abs_zero]]
      have h₁ : ∑ x ∈ T, |F x| = ((∑ x ∈ T, (F x).natAbs : ℕ) : ℤ) := by
        push_cast [Int.natCast_natAbs]
        rfl
      have h₂ : D ≤ D ^ (2 * d) := Nat.le_self_pow (by omega) D
      rw [h₁]
      exact_mod_cast hDl.trans h₂
    refine (measureReal_mono fun ω hω => ?_).trans
      (hD D hD₀ F (fun x hx => hT x fun hxT => hx (hTQ x hxT)) hsum hl1 i hi)
    obtain ⟨hV, hnc, Φ, hΦ, hβ⟩ := hω
    refine ⟨hV, hnc, Φ, hΦ, ?_⟩
    rw [← Finset.sum_subset hsub fun x hQ hx => by rw [hzero x hQ hx, Int.cast_zero, zero_mul],
      hβ, abs_zero]
    exact (Real.exp_pos _).le
  have hA : (percolation d p).real A ≤ 0 := ge_of_tendsto (tendsto_exp_neg_mul_log_rpow hc) hev
  exact (measureReal_eq_zero_iff).1 (le_antisymm hA measureReal_nonneg)

/-! ### The field `rep` -/

/-- **Proposition `row`, first assertion.** Assume (massmoment). Almost surely, for every
coordinate lift `Φ` at the origin, the second coordinate `i`, every finite set `S` of sites of the
infinite cluster and every integer charge `f` on `S` with `∑_{x ∈ S} f(x) = 0`,
`∑_{x ∈ S} f(x) Φ(x)_i = 0` if and only if `f` is compactly representable. -/
theorem rep_of_massMoment {p : unitInterval} (hmass : MassMomentInput d p) :
    ∀ᵐ ω ∂percolation d p, ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ →
      ∀ i : Fin d, (i : ℕ) = 1 → ∀ S : Finset (Site d), (S : Set (Site d)) ⊆ infiniteCluster ω →
        ∀ f : S → ℤ, ∑ x, f x = 0 → (∑ x, (f x : ℝ) * Φ x i = 0 ↔ f ∈ compactLattice ω S) := by
  have hae : ∀ᵐ ω ∂percolation d p, ∀ (S : Finset (Site d)) (f : S → ℤ) (i : Fin d),
      (i : ℕ) = 1 → ∑ x, f x = 0 →
      ¬ (Function.support (extendByZero S f) ⊆ infiniteCluster ω ∧
        ¬ IsCompactCharge ω (extendByZero S f) ∧ ∃ Φ : Site d → Space d,
          IsCoordinateLift ω 0 Φ ∧ ∑ x ∈ S, (extendByZero S f x : ℝ) * Φ x i = 0) := by
    refine ae_all_iff.2 fun S => ae_all_iff.2 fun f => ae_all_iff.2 fun i => ?_
    by_cases hi : (i : ℕ) = 1
    · by_cases hf : ∑ x, f x = 0
      · have hnull := measure_massMoment_eq_zero hmass (fun x hx => extendByZero_of_notMem f hx)
          (by rw [sum_extendByZero, hf]) hi
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω _ _
        exact hω
      · exact Eventually.of_forall fun ω _ hf' => absurd hf' hf
    · exact Eventually.of_forall fun ω hi' => absurd hi' hi
  filter_upwards [hae] with ω hω Φ hΦ i hi S hS f hf
  refine ⟨fun hβ => ?_, fun hmem => sum_mul_eq_zero_of_mem_compactLattice hmem hΦ i⟩
  by_contra hnc
  refine hω S f i hi hf ⟨fun x hx => ?_, fun hc => hnc (isCompactCharge_extendByZero_iff.1 hc),
    Φ, hΦ, by rw [sum_extendByZero_mul, hβ]⟩
  by_contra hxV
  exact hx (extendByZero_of_notMem f fun hxS => hxV (hS hxS))

/-! ### Proposition `row` -/

variable {l : ℕ}

/-- **Proposition `row` from (massmoment) and (perim).** Let `d ≥ 2`, `l ≥ 1`, `C₁ > 0`,
`C₂ ≥ 0`, `C_* ≥ 2`. If (perim) at the root `0`, with threshold `n` and constants `C₁, C₂, C_*`,
has probability tending to one as `n → ∞`, and (massmoment) holds, then Proposition `row` holds
with the constants `A = splitA l D₀`, `K = splitK l D₀`, `D₀ = splitFactor d C₁ C₂`, and the
events `goodRowEvent l C₁ C₂ C_*`. -/
theorem rowProperty_goodRowEvent_of_massMoment (hd : 2 ≤ d) (hl : 0 < l) {p : unitInterval}
    {C₁ C₂ Cstar : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hCstar : 2 ≤ Cstar)
    (hperim : Tendsto (fun n => percolation d p {ω | PerimAt ω l 0 n C₁ C₂ Cstar}) atTop (𝓝 1))
    (hmass : MassMomentInput d p) :
    RowProperty d p (splitA l (splitFactor d C₁ C₂)) (splitK l (splitFactor d C₁ C₂))
      (goodRowEvent l C₁ C₂ Cstar) :=
  rowProperty_goodRowEvent hd hl hC₁ hC₂ hCstar hperim (rep_of_massMoment hmass)

/-- **Proposition `row`.** Let `d ≥ 2`, `l ≥ 1`, `C₁ > 0`, `C₂ ≥ 0`, `C_* ≥ 2`. If (perim) at
the root `0`, with threshold `n` and constants `C₁, C₂, C_*`, has probability tending to one as
`n → ∞`, and (massmoment) holds, then there are integers `A, K` and events `E m` for which
Proposition `row` holds. -/
theorem rowProperty_of_massMoment_perim (hd : 2 ≤ d) (hl : 0 < l) {p : unitInterval}
    {C₁ C₂ Cstar : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hCstar : 2 ≤ Cstar)
    (hperim : Tendsto (fun n => percolation d p {ω | PerimAt ω l 0 n C₁ C₂ Cstar}) atTop (𝓝 1))
    (hmass : MassMomentInput d p) :
    ∃ (A K : ℕ) (E : ℕ → Set (Config d)), RowProperty d p A K E :=
  ⟨_, _, _, rowProperty_goodRowEvent_of_massMoment hd hl hC₁ hC₂ hCstar hperim hmass⟩

end SandpileBall
