import SandpilePercolationBall.Lifts.DifferencesPoisson
import SandpilePercolationBall.Sandpile.HarmonicMeasureBall

/-!
# Tangent planes of solutions of `L H = t`

Section 2.1 of the proof, paragraph "Differences", display `(tangent)`, in deterministic form.
Let `D = V ∩ B_ρ(z₀)` be a ball of the infinite cluster `V` and let `H` solve `L H = t` on `D`.

**Values.** Let `IsLift ω z₀ T₀ C j L` with `T₀ ≤ ρ`, and let `P` be a harmonic polynomial of
degree at most `j`. If `|H - P(· - z₀)| ≤ E` on the exit set of `D`, then on `D`
`|H - P(· - z₀) - t τ_D| ≤ E + 2 C ∑_{k ≤ j} ‖P_k‖ (ρ + 1)^{k - 1/8}`
(`IsLift.abs_sub_sub_mul_torsion_le`). Indeed `H - Q - t τ_D` is harmonic on `D` for the lift `Q`
of `P`, and on the exit set of `D`, where `τ_D` vanishes, it is at most `E` plus the lift error,
so the comparison principle bounds it on `D` (`abs_sub_sub_mul_torsion_le`). Together with the
torsion estimate `(torsion)`,
`τ_D(w) = (ρ² - |w - z₀|²) / (2 d κ) + O(ρ^{2 - δ})`, this is the first assertion of `(tangent)`:
`H` is close to `P_t(X) = P(X - z₀) + t (ρ² - |X - z₀|²) / (2 d κ)`.

**Differences.** Let `IsLift ω x T₀ C 1 L`, let `y ∈ V` be at distance at most one from `x`, and
let `T₀ ≤ s₀ ≤ s` with the torsion bound `τ ≤ C_t r²` on the balls `V ∩ B_r(x)`, `r ∈ [s₀, s]`,
as in `(poisd)`. If `|L H| ≤ M` and `|H - c - ⟪G, · - x⟫| ≤ K` on `V ∩ B_s(x)`, then
`|D_e H - ⟪G, ξ_e⟫| ≤ C_p s₀ ((K + 2 C |G| s^{1 - 1/8}) / s + C_t M s)`
(`IsLift.abs_sub_sub_inner_le_of_abs_sub_le`), with `C_p = 6 (C² (1 + 2 C) + 2 C) + 4`: apply
`(poisd)` to `H - c - ⟪G, Φ - Φ(x)⟫`, using that the coordinate lift `Φ` is within
`C s^{1 - 1/8}` of the coordinates on `V ∩ B_s(x)`. If `H` is within `E` of a function `W` on
`V ∩ B_s(x)` whose derivative is `B`-Lipschitz, the second-order Taylor bound
`|W(X) - W(x) - DW(x)(X - x)| ≤ B |X - x|²` (`abs_sub_sub_fderiv_le_mul_norm_sq`) gives
`K = E + B s²` and `G = ∇W(x)` (`IsLift.abs_sub_sub_fderiv_le`). This is the second assertion
of `(tangent)`: `D_e H = DW(x) ξ_e + O(s₀ ((E + B s² + |DW(x)| s^{1 - 1/8}) / s + C_t |t| s))`.

With `ρ = R l`, `P` replaced by `R² P(·/R)`, `W = R² P_t(·/R)` (so that `B = O(1)` and
`|DW| = O(R)`), the torsion estimate with a power rate, and `s = R^{1 - δ/2}`, the errors are
`O(R^{2 - δ})` for the values and `O(s₀ R^{1 - γ})` for the differences.

## Main results

* `abs_sub_sub_mul_torsion_le`: comparison for `L H = t` with a harmonic function on a finite set.
* `IsLift.abs_sub_sub_mul_torsion_le`, `exists_abs_sub_sub_mul_torsion_le`: the values.
* `abs_sub_sub_fderiv_le_mul_norm_sq`: the second-order Taylor bound for a function with
  Lipschitz derivative.
* `IsLift.abs_sub_sub_inner_le_of_abs_sub_le`, `IsLift.abs_sub_sub_fderiv_le`,
  `exists_abs_sub_sub_fderiv_le`: the differences.
-/

open InnerProductSpace Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Values -/

/-- **Comparison for `L H = t`.** Let `D` be a finite set of sites of the infinite cluster, let
`L H = t` and `L Q = 0` on `D`. If `|H - Q| ≤ E` on the exit set of `D`, then
`|H - Q - t τ_D| ≤ E` on `D`. -/
theorem abs_sub_sub_mul_torsion_le {ω : Config d} {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {H Q : Site d → ℝ} {t E : ℝ}
    (hH : ∀ z ∈ D, laplacian ω H z = t) (hQ : ∀ z ∈ D, laplacian ω Q z = 0)
    (hE : ∀ z ∈ exitSet ω D, |H z - Q z| ≤ E) {w : Site d} (hw : w ∈ D) :
    |H w - Q w - t * torsion ω D w| ≤ E := by
  have hL : ∀ z ∈ D, laplacian ω (fun v => H v - Q v - t * torsion ω D v) z = 0 := by
    intro z hz
    rw [laplacian_sub_apply ω (fun v => H v - Q v), laplacian_sub_apply,
      laplacian_const_mul_apply, laplacian_torsion hD hz, hH z hz, hQ z hz]
    ring
  have hb : ∀ z ∈ exitSet ω D, H z - Q z - t * torsion ω D z = H z - Q z := fun z hz => by
    rw [torsion_eq_zero_of_notMem (notMem_of_mem_exitSet hz), mul_zero, sub_zero]
  have h₁ := le_of_laplacian_le_of_le_on_exitSet hD
    (u := fun v => H v - Q v - t * torsion ω D v) (v := fun _ => E)
    (fun z hz => by rw [hL z hz, laplacian_const])
    (fun z hz => by rw [hb z hz]; exact (abs_le.1 (hE z hz)).2) hw
  have h₂ := le_of_laplacian_le_of_le_on_exitSet hD
    (u := fun _ => -E) (v := fun v => H v - Q v - t * torsion ω D v)
    (fun z hz => by rw [hL z hz, laplacian_const])
    (fun z hz => by rw [hb z hz]; exact (abs_le.1 (hE z hz)).1) hw
  exact abs_le.2 ⟨h₂, h₁⟩

/-- **Values of solutions of `L H = t` with polynomial exterior values.** Let
`IsLift ω z₀ T₀ C j L` with `T₀ ≤ ρ`, let `P` be a harmonic polynomial of degree at most `j`, and
let `L H = t` on `D = V ∩ B_ρ(z₀)` with `|H - P(· - z₀)| ≤ E` on the exit set of `D`. Then on `D`,
`|H - P(· - z₀) - t τ_D| ≤ E + 2 C ∑_{k ≤ j} ‖P_k‖ (ρ + 1)^{k - 1/8}`. -/
theorem IsLift.abs_sub_sub_mul_torsion_le {ω : Config d} {z₀ : Site d} {T₀ C : ℝ} {j : ℕ}
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω z₀ T₀ C j L) {ρ : ℝ}
    (hρ : T₀ ≤ ρ) (P : harmonicPolys d j) {H : Site d → ℝ} {t E : ℝ}
    (hH : ∀ z ∈ clusterBall ω z₀ ρ, laplacian ω H z = t)
    (hE : ∀ z ∈ exitSet ω (clusterBall ω z₀ ρ),
      |H z - (P : Space d → ℝ) (toEuclidean z - toEuclidean z₀)| ≤ E)
    {w : Site d} (hw : w ∈ clusterBall ω z₀ ρ) :
    |H w - (P : Space d → ℝ) (toEuclidean w - toEuclidean z₀) -
        t * torsion ω (clusterBall ω z₀ ρ) w| ≤
      E + 2 * (C * ∑ k ∈ Finset.range (j + 1),
        polyNorm (homComponent k (P : Space d → ℝ)) * (ρ + 1) ^ ((k : ℝ) - 1 / 8)) := by
  set Λ := C * ∑ k ∈ Finset.range (j + 1),
    polyNorm (homComponent k (P : Space d → ℝ)) * (ρ + 1) ^ ((k : ℝ) - 1 / 8) with hΛ
  have hD := coe_clusterBall_subset (ω := ω) z₀ ρ
  have hlift : ∀ z ∈ clusterBall ω z₀ (ρ + 1),
      |liftOf L j P z - (P : Space d → ℝ) (toEuclidean z - toEuclidean z₀)| ≤ Λ :=
    fun z hz => abs_liftOf_sub_le hL.isHomLift P (by linarith) hz
  have hexit : ∀ z ∈ exitSet ω (clusterBall ω z₀ ρ), z ∈ clusterBall ω z₀ (ρ + 1) :=
    fun z hz => mem_clusterBall.2 ⟨coe_exitSet_subset_infiniteCluster hD hz,
      dist_lt_of_mem_exitSet_clusterBall hz⟩
  have h₁ := SandpileBall.abs_sub_sub_mul_torsion_le hD (Q := liftOf L j P) (E := E + Λ) hH
    (fun z hz => laplacian_liftOf hL.isHomLift P (hD hz))
    (fun z hz => by
      have h₂ := hE z hz
      have h₃ := hlift z (hexit z hz)
      calc |H z - liftOf L j P z|
          ≤ |H z - (P : Space d → ℝ) (toEuclidean z - toEuclidean z₀)| +
              |(P : Space d → ℝ) (toEuclidean z - toEuclidean z₀) - liftOf L j P z| :=
            abs_sub_le _ _ _
        _ ≤ E + Λ := add_le_add h₂ (by rwa [abs_sub_comm])) hw
  have h₄ := hlift w (clusterBall_mono z₀ (by linarith) hw)
  calc |H w - (P : Space d → ℝ) (toEuclidean w - toEuclidean z₀) -
        t * torsion ω (clusterBall ω z₀ ρ) w|
      = |(H w - liftOf L j P w - t * torsion ω (clusterBall ω z₀ ρ) w) +
          (liftOf L j P w - (P : Space d → ℝ) (toEuclidean w - toEuclidean z₀))| := by
        congr 1
        ring
    _ ≤ |H w - liftOf L j P w - t * torsion ω (clusterBall ω z₀ ρ) w| +
          |liftOf L j P w - (P : Space d → ℝ) (toEuclidean w - toEuclidean z₀)| :=
        abs_add_le _ _
    _ ≤ (E + Λ) + Λ := add_le_add h₁ h₄
    _ = E + 2 * Λ := by ring

/-! ### Differences -/

/-- **Second-order Taylor bound.** If `W` is differentiable on the closed ball of radius `r`
about `X`, with `‖DW(V) - DW(X)‖ ≤ B ‖V - X‖` there and `B ≥ 0`, then for `Y` in this ball
`|W(Y) - W(X) - DW(X)(Y - X)| ≤ B ‖Y - X‖²`. -/
theorem abs_sub_sub_fderiv_le_mul_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} {X Y : E} {r B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ V ∈ closedBall X r, DifferentiableAt ℝ W V)
    (hW' : ∀ V ∈ closedBall X r, ‖fderiv ℝ W V - fderiv ℝ W X‖ ≤ B * ‖V - X‖)
    (hY : Y ∈ closedBall X r) :
    |W Y - W X - fderiv ℝ W X (Y - X)| ≤ B * ‖Y - X‖ ^ 2 := by
  set A := fderiv ℝ W X
  set g : E → ℝ := fun V => W V - A V with hg
  have hsub : closedBall X ‖Y - X‖ ⊆ closedBall X r := closedBall_subset_closedBall (by
    rw [← dist_eq_norm]
    exact mem_closedBall.1 hY)
  have hdiff : ∀ V ∈ closedBall X ‖Y - X‖, DifferentiableAt ℝ g V :=
    fun V hV => (hW V (hsub hV)).sub A.differentiableAt
  have hderiv : ∀ V ∈ closedBall X ‖Y - X‖, ‖fderiv ℝ g V‖ ≤ B * ‖Y - X‖ := by
    intro V hV
    have h₁ : fderiv ℝ g V = fderiv ℝ W V - A := by
      rw [hg, fderiv_fun_sub (hW V (hsub hV)) A.differentiableAt, ContinuousLinearMap.fderiv]
    rw [h₁]
    refine (hW' V (hsub hV)).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [← dist_eq_norm]
    exact mem_closedBall.1 hV
  have h := (convex_closedBall X ‖Y - X‖).norm_image_sub_le_of_norm_fderiv_le hdiff hderiv
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have h₂ : g Y - g X = W Y - W X - A (Y - X) := by
    rw [hg, map_sub]
    ring
  rw [h₂, Real.norm_eq_abs] at h
  calc |W Y - W X - A (Y - X)| ≤ B * ‖Y - X‖ * ‖Y - X‖ := h
    _ = B * ‖Y - X‖ ^ 2 := by ring

namespace IsLift

variable {ω : Config d} {x y : Site d} {T₀ C : ℝ}
  {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}

/-- **Differences from a first-order approximation.** Let `IsLift ω x T₀ C 1 L` with `T₀ > 1`,
let `x, y` be sites of the infinite cluster at distance at most one, `Φ` a coordinate lift at
`x`, and `T₀ ≤ s₀ ≤ s` with the torsion of `V ∩ B_r(x)` at most `C_t r²` for `r ∈ [s₀, s]`. If
`|L H| ≤ M` and `|H - c - ⟪G, · - x⟫| ≤ K` on `V ∩ B_s(x)`, then
`|D_e H - ⟪G, ξ_e⟫| ≤ C_p s₀ ((K + 2 C |G| s^{1 - 1/8}) / s + C_t M s)`, where
`C_p = 6 (C² (1 + 2 C) + 2 C) + 4`. -/
theorem abs_sub_sub_inner_le_of_abs_sub_le (hL : IsLift ω x T₀ C 1 L) (hT₀ : 1 < T₀)
    (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxy : dist (toEuclidean y) (toEuclidean x) ≤ 1) {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω x Φ) {s₀ s Ct M K c : ℝ} {G : Space d} (hs₀ : T₀ ≤ s₀)
    (hs : s₀ ≤ s)
    (htors : ∀ r, s₀ ≤ r → r ≤ s → ∀ z, torsion ω (clusterBall ω x r) z ≤ Ct * r ^ 2)
    {H : Site d → ℝ} (hLH : ∀ z ∈ clusterBall ω x s, |laplacian ω H z| ≤ M)
    (hK : ∀ z ∈ clusterBall ω x s, |H z - c - ⟪G, toEuclidean z - toEuclidean x⟫_ℝ| ≤ K) :
    |H x - H y - ⟪G, Φ x - Φ y⟫_ℝ| ≤
      (6 * (C ^ 2 * (1 + 2 * C) + 2 * C) + 4) * s₀ *
        ((K + 2 * C * ‖G‖ * s ^ ((1 : ℝ) - 1 / 8)) / s + Ct * M * s) := by
  have hT₀0 : 0 < T₀ := by linarith
  have hs' : T₀ ≤ s := hs₀.trans hs
  set ℓ : Site d → ℝ := fun z => L 1 (innerPoly G) z - L 1 (innerPoly G) x with hℓ
  have hℓL : ∀ z ∈ infiniteCluster ω, laplacian ω ℓ z = 0 := fun z hz => by
    rw [hℓ, laplacian_sub_apply, laplacian_const,
      (hL.isHomLift 1 le_rfl).laplacian_eq_zero _ z hz, sub_zero]
  have hℓ' : ∀ z, ℓ z = ⟪G, coordinateLift (L 1) z⟫_ℝ - ⟪G, coordinateLift (L 1) x⟫_ℝ :=
    fun z => by simp only [hℓ, apply_innerPoly]
  have hxs : x ∈ clusterBall ω x s := mem_clusterBall.2 ⟨hx, by rw [dist_self]; linarith⟩
  have hf := hL.abs_sub_le_of_abs_laplacian_le hT₀ hx hy hxy hs₀ hs htors
    (h := fun z => H z - c - ℓ z) (M := M) (c := 0)
    (K := K + 2 * C * ‖G‖ * s ^ ((1 : ℝ) - 1 / 8))
    (fun z hz => by
      rw [laplacian_sub_apply ω (fun w => H w - c), laplacian_sub_apply, laplacian_const,
        hℓL z (coe_clusterBall_subset x s hz), sub_zero, sub_zero]
      exact hLH z hz)
    (fun z hz => by
      have h₁ := hK z hz
      have h₂ := hL.abs_inner_coordinateLift_sub_le G hs' hz
      have h₃ := hL.abs_inner_coordinateLift_sub_le G hs' hxs
      rw [sub_self, inner_zero_right, sub_zero] at h₃
      rw [sub_zero, hℓ' z]
      calc |H z - c - (⟪G, coordinateLift (L 1) z⟫_ℝ - ⟪G, coordinateLift (L 1) x⟫_ℝ)|
          = |(H z - c - ⟪G, toEuclidean z - toEuclidean x⟫_ℝ) -
              (⟪G, coordinateLift (L 1) z⟫_ℝ - ⟪G, toEuclidean z - toEuclidean x⟫_ℝ) +
              ⟪G, coordinateLift (L 1) x⟫_ℝ| := by
            congr 1
            ring
        _ ≤ |H z - c - ⟪G, toEuclidean z - toEuclidean x⟫_ℝ| +
              |⟪G, coordinateLift (L 1) z⟫_ℝ - ⟪G, toEuclidean z - toEuclidean x⟫_ℝ| +
              |⟪G, coordinateLift (L 1) x⟫_ℝ| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ K + C * ‖G‖ * s ^ ((1 : ℝ) - 1 / 8) + C * ‖G‖ * s ^ ((1 : ℝ) - 1 / 8) :=
            add_le_add (add_le_add h₁ h₂) h₃
        _ = K + 2 * C * ‖G‖ * s ^ ((1 : ℝ) - 1 / 8) := by ring)
  have h₄ : (H x - c - ℓ x) - (H y - c - ℓ y) = H x - H y - ⟪G, Φ x - Φ y⟫_ℝ := by
    rw [hℓ', hℓ', hL.sub_eq_of_isCoordinateLift hT₀0 hΦ hx hy, inner_sub_right]
    ring
  rwa [h₄] at hf

/-- **`(tangent)`, differences.** Let `IsLift ω x T₀ C 1 L` with `T₀ > 1`, let `x, y` be sites of
the infinite cluster at distance at most one, `Φ` a coordinate lift at `x`, and `T₀ ≤ s₀ ≤ s` with
the torsion of `V ∩ B_r(x)` at most `C_t r²` for `r ∈ [s₀, s]`. Let `W` be differentiable on the
closed ball of radius `s` about `x`, with `‖DW(V) - DW(x)‖ ≤ B |V - x|` there. If `|L H| ≤ M` and
`|H - W| ≤ E` on `V ∩ B_s(x)`, then
`|D_e H - DW(x) ξ_e| ≤ C_p s₀ ((E + B s² + 2 C ‖DW(x)‖ s^{1 - 1/8}) / s + C_t M s)`, where
`C_p = 6 (C² (1 + 2 C) + 2 C) + 4`. -/
theorem abs_sub_sub_fderiv_le (hL : IsLift ω x T₀ C 1 L) (hT₀ : 1 < T₀)
    (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxy : dist (toEuclidean y) (toEuclidean x) ≤ 1) {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω x Φ) {s₀ s Ct M E B : ℝ} (hs₀ : T₀ ≤ s₀) (hs : s₀ ≤ s)
    (htors : ∀ r, s₀ ≤ r → r ≤ s → ∀ z, torsion ω (clusterBall ω x r) z ≤ Ct * r ^ 2)
    {W : Space d → ℝ} (hB : 0 ≤ B)
    (hW : ∀ V ∈ closedBall (toEuclidean x) s, DifferentiableAt ℝ W V)
    (hW' : ∀ V ∈ closedBall (toEuclidean x) s,
      ‖fderiv ℝ W V - fderiv ℝ W (toEuclidean x)‖ ≤ B * ‖V - toEuclidean x‖)
    {H : Site d → ℝ} (hLH : ∀ z ∈ clusterBall ω x s, |laplacian ω H z| ≤ M)
    (hE : ∀ z ∈ clusterBall ω x s, |H z - W (toEuclidean z)| ≤ E) :
    |H x - H y - fderiv ℝ W (toEuclidean x) (Φ x - Φ y)| ≤
      (6 * (C ^ 2 * (1 + 2 * C) + 2 * C) + 4) * s₀ *
        ((E + B * s ^ 2 + 2 * C * ‖fderiv ℝ W (toEuclidean x)‖ * s ^ ((1 : ℝ) - 1 / 8)) / s +
          Ct * M * s) := by
  set A := fderiv ℝ W (toEuclidean x)
  set G := (toDual ℝ (Space d)).symm A with hG
  have hGA : ∀ v, ⟪G, v⟫_ℝ = A v := fun v => toDual_symm_apply
  have hGn : ‖G‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A
  have h := hL.abs_sub_sub_inner_le_of_abs_sub_le hT₀ hx hy hxy hΦ (G := G)
    (c := W (toEuclidean x)) (K := E + B * s ^ 2) hs₀ hs htors hLH (fun z hz => by
      have hz' : toEuclidean z ∈ closedBall (toEuclidean x) s :=
        mem_closedBall.2 (mem_clusterBall.1 hz).2.le
      have h₁ := abs_sub_sub_fderiv_le_mul_norm_sq hB hW hW' hz'
      have h₂ : ‖toEuclidean z - toEuclidean x‖ ^ 2 ≤ s ^ 2 := by
        rw [← dist_eq_norm]
        exact pow_le_pow_left₀ dist_nonneg (mem_clusterBall.1 hz).2.le 2
      rw [hGA]
      calc |H z - W (toEuclidean x) - A (toEuclidean z - toEuclidean x)|
          ≤ |H z - W (toEuclidean z)| +
              |W (toEuclidean z) - W (toEuclidean x) - A (toEuclidean z - toEuclidean x)| := by
            rw [show H z - W (toEuclidean x) - A (toEuclidean z - toEuclidean x) =
              (H z - W (toEuclidean z)) +
                (W (toEuclidean z) - W (toEuclidean x) - A (toEuclidean z - toEuclidean x)) by
              ring]
            exact abs_add_le _ _
        _ ≤ E + B * s ^ 2 := add_le_add (hE z hz)
            (h₁.trans (mul_le_mul_of_nonneg_left h₂ hB)))
  rwa [hGA, hGn] at h

end IsLift

/-! ### At centers with good scales -/

/-- **`(tangent)`, values, at a center with good scales.** For every degree `j` there are `C` and
`T₁ ≥ 1`, depending only on `d`, `a`, `θ`, `C₀`, `Cg` and `j`, with the following property. Let
`g` be the normalized Green function with `(dg)` beyond the thresholds `T`, and let `z₀` be a
site all of whose scales `s ≥ T₀` are good, with `T₀ ≥ T₁`. Let `ρ ≥ T₀`, let `P` be a harmonic
polynomial of degree at most `j`, and let `L H = t` on `D = V ∩ B_ρ(z₀)` with
`|H - P(· - z₀)| ≤ E` on the exit set of `D`. Then on `D`,
`|H - P(· - z₀) - t τ_D| ≤ E + C ∑_{k ≤ j} ‖P_k‖ (ρ + 1)^{k - 1/8}`. -/
theorem exists_abs_sub_sub_mul_torsion_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) (j : ℕ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 1 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z₀ : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T z₀ s) →
      ∀ ρ, T₀ ≤ ρ → ∀ (P : harmonicPolys d j) (H : Site d → ℝ) (t E : ℝ),
      (∀ z ∈ clusterBall ω z₀ ρ, laplacian ω H z = t) →
      (∀ z ∈ exitSet ω (clusterBall ω z₀ ρ),
        |H z - (P : Space d → ℝ) (toEuclidean z - toEuclidean z₀)| ≤ E) →
      ∀ w ∈ clusterBall ω z₀ ρ,
        |H w - (P : Space d → ℝ) (toEuclidean w - toEuclidean z₀) -
            t * torsion ω (clusterBall ω z₀ ρ) w| ≤
          E + C * ∑ k ∈ Finset.range (j + 1),
            polyNorm (homComponent k (P : Space d → ℝ)) * (ρ + 1) ^ ((k : ℝ) - 1 / 8) := by
  obtain ⟨C, T₁, hC, hT₁, hL⟩ := exists_isLift hd ha hθ C₀ Cg j
  refine ⟨2 * C, T₁, by linarith, hT₁, ?_⟩
  intro ω g T hg hG z₀ T₀ hT₀ hgood ρ hρ P H t E hH hE w hw
  obtain ⟨L, hL⟩ := hL ω g T hg hG z₀ T₀ hT₀ hgood
  have h := hL.abs_sub_sub_mul_torsion_le hρ P hH hE hw
  rwa [← mul_assoc] at h

/-- **`(tangent)`, differences, at a center with good scales.** There are `C` and `T₁ ≥ 2`,
depending only on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be the
normalized Green function with `(dg)` beyond the thresholds `T`, let `x` be a site of the infinite
cluster all of whose scales `s ≥ T₀` are good, with `T₀ ≥ T₁`, let `Φ` be a coordinate lift at
`x`, and let `y` be a site of the infinite cluster at distance at most one from `x`. Let
`T₀ ≤ s₀ ≤ s` with the torsion of `V ∩ B_r(x)` at most `C_t r²` for `r ∈ [s₀, s]`. Let `W` be
differentiable on the closed ball of radius `s` about `x`, with `‖DW(V) - DW(x)‖ ≤ B |V - x|`
there, `B ≥ 0`. If `|L H| ≤ M` and `|H - W| ≤ E` on `V ∩ B_s(x)`, then
`|D_e H - DW(x) ξ_e| ≤ C s₀ ((E + B s² + ‖DW(x)‖ s^{1 - 1/8}) / s + C_t M s)`. -/
theorem exists_abs_sub_sub_fderiv_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ Φ : Site d → Space d, IsCoordinateLift ω x Φ →
      ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
      ∀ s₀ s Ct M E B : ℝ, T₀ ≤ s₀ → s₀ ≤ s →
      (∀ r, s₀ ≤ r → r ≤ s → ∀ z, torsion ω (clusterBall ω x r) z ≤ Ct * r ^ 2) →
      ∀ W : Space d → ℝ, 0 ≤ B →
      (∀ V ∈ closedBall (toEuclidean x) s, DifferentiableAt ℝ W V) →
      (∀ V ∈ closedBall (toEuclidean x) s,
        ‖fderiv ℝ W V - fderiv ℝ W (toEuclidean x)‖ ≤ B * ‖V - toEuclidean x‖) →
      ∀ H : Site d → ℝ, (∀ z ∈ clusterBall ω x s, |laplacian ω H z| ≤ M) →
      (∀ z ∈ clusterBall ω x s, |H z - W (toEuclidean z)| ≤ E) →
        |H x - H y - fderiv ℝ W (toEuclidean x) (Φ x - Φ y)| ≤
          C * s₀ * ((E + B * s ^ 2 + ‖fderiv ℝ W (toEuclidean x)‖ * s ^ ((1 : ℝ) - 1 / 8)) / s +
            Ct * M * s) := by
  obtain ⟨C, T₁, hC, hT₁, hL⟩ := exists_isLift_one hd ha hθ C₀ Cg
  set Cp := 6 * (C ^ 2 * (1 + 2 * C) + 2 * C) + 4 with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  refine ⟨Cp * (1 + 2 * C), T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hx Φ hΦ y hy hxy s₀ s Ct M E B hs₀ hs htors W hB hW hW' H
    hLH hE
  obtain ⟨L, hL⟩ := hL ω g T hg hG x T₀ hT₀ hgood
  have h := hL.abs_sub_sub_fderiv_le (by linarith) hx hy hxy hΦ hs₀ hs htors hB hW hW' hLH hE
  refine h.trans ?_
  -- scalar comparison of the two bounds
  have hs0 : 0 < s := by linarith
  have hxs : x ∈ clusterBall ω x s := mem_clusterBall.2 ⟨hx, by rw [dist_self]; exact hs0⟩
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE x hxs)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hLH x hxs)
  have hCt : 0 ≤ Ct := by
    have h₁ := (torsion_nonneg (coe_clusterBall_subset x s) x).trans (htors s hs le_rfl x)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (pow_pos hs0 2)
  set X := ‖fderiv ℝ W (toEuclidean x)‖ * s ^ ((1 : ℝ) - 1 / 8)
  have hX : 0 ≤ X := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs0.le _)
  have hEB : 0 ≤ E + B * s ^ 2 := by positivity
  have hs₀0 : 0 ≤ s₀ := by linarith
  have h₁ : (E + B * s ^ 2 + 2 * C * ‖fderiv ℝ W (toEuclidean x)‖ *
      s ^ ((1 : ℝ) - 1 / 8)) / s ≤ (1 + 2 * C) * ((E + B * s ^ 2 + X) / s) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    have : 2 * C * ‖fderiv ℝ W (toEuclidean x)‖ * s ^ ((1 : ℝ) - 1 / 8) = 2 * C * X := by
      simp only [X]
      ring
    rw [this]
    have : 0 ≤ 2 * C * (E + B * s ^ 2) := by positivity
    linarith
  have h₂ : Ct * M * s ≤ (1 + 2 * C) * (Ct * M * s) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  calc Cp * s₀ * ((E + B * s ^ 2 + 2 * C * ‖fderiv ℝ W (toEuclidean x)‖ *
        s ^ ((1 : ℝ) - 1 / 8)) / s + Ct * M * s)
      ≤ Cp * s₀ * ((1 + 2 * C) * ((E + B * s ^ 2 + X) / s) + (1 + 2 * C) * (Ct * M * s)) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (mul_nonneg hCp0 hs₀0)
    _ = Cp * (1 + 2 * C) * s₀ * ((E + B * s ^ 2 + X) / s + Ct * M * s) := by ring

end SandpileBall
