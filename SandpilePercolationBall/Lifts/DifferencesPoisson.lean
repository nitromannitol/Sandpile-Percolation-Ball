import SandpilePercolationBall.Lifts.Differences
import SandpilePercolationBall.Sandpile.Torsion

/-!
# Differences of functions with bounded Laplacian

Section 2.1 of the proof, paragraph "Differences", display `(poisd)`. Let `x` be a site of the
infinite cluster `V` and `y ∈ V` a site at distance at most one from `x`. Suppose that for all
radii `r ∈ [s₀, s]`:

* the bound `(dif)` holds: `|f x - f y| ≤ C_d (T₀ / r) N_r(f)` for every `f` harmonic on
  `V ∩ B_r(x)`;
* the torsion function `τ_r` of the ball `V ∩ B_r(x)` is at most `C_t r²`.

If `|L h| ≤ M` and `|h - c| ≤ K` on `V ∩ B_s(x)`, and `T₀ ≤ s₀ ≤ s`, then
`|h x - h y| ≤ (6 C_d + 4) s₀ (K / s + C_t M s)` (`abs_sub_le_of_abs_laplacian_le`). Taking for
`c` the midpoint of the range of `h` on `V ∩ B_s(x)`, `K` is half the oscillation of `h` there.

The proof uses harmonic replacements. Let `u_r` be the solution of `L u_r = L h` on `V ∩ B_r(x)`
with zero exterior values. By the maximum principle `|u_r| ≤ M τ_r ≤ C_t M r²`
(`abs_le_mul_torsion_of_abs_laplacian_le`). The function `h - c - u_s` is harmonic on
`V ∩ B_s(x)` and at most `K + C_t M s²` there, and `u_r - u_{r/2}` is harmonic on `V ∩ B_{r/2}(x)`
and at most `(5/4) C_t M r²` there. Applying `(dif)` to these functions, and following the dyadic
radii from `s` down to `s₀`, the increments of the `u_r` across the bond sum to at most
`(5 C_d T₀ + 4 s₀) C_t M s`; the last replacement, of radius `r < 2 s₀`, is bounded directly by
`2 C_t M r² ≤ 4 C_t M s₀ r`.

The factor `s₀` is the loss `P_l` of the proof: in a region where the thresholds are
polylogarithmic in the scale `l`, the radius `s₀ ≥ T₀` from which on the torsion bound holds is
polylogarithmic as well. The torsion bound is a hypothesis here; above polylogarithmic radii it
follows from the torsion estimate `(torsion)` (with `C_t = 1 / (2 d κ) + 1`).

## Main results

* `abs_le_mul_torsion_of_abs_laplacian_le`: `|f| ≤ M τ_D` if `f` vanishes off `D` and
  `|L f| ≤ M` on `D`.
* `abs_sub_le_of_abs_laplacian_le`: `(poisd)` given `(dif)` and the torsion bound.
* `IsLift.abs_sub_le_of_abs_laplacian_le`: `(poisd)` given lifts of degree one at `x`.
* `exists_abs_sub_le_of_abs_laplacian_le`: `(poisd)` at a center with good scales, with a constant
  depending only on `d`, `a`, `θ`, `C₀` and `Cg`.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **Comparison with the torsion function.** Let `D` be a finite set of sites of the infinite
cluster. If `f` vanishes off `D` and `|L f| ≤ M` on `D`, then `|f| ≤ M τ_D`. -/
theorem abs_le_mul_torsion_of_abs_laplacian_le {ω : Config d} {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ} {M : ℝ}
    (hf : ∀ z, z ∉ D → f z = 0) (hL : ∀ z ∈ D, |laplacian ω f z| ≤ M) (z : Site d) :
    |f z| ≤ M * torsion ω D z := by
  have h₁ := nonneg_of_laplacian_nonneg hD (f := fun w => M * torsion ω D w - f w)
    (fun w hw => by simp [torsion_eq_zero_of_notMem hw, hf w hw])
    (fun w hw => by
      rw [laplacian_sub_apply, laplacian_const_mul_apply, laplacian_torsion hD hw, mul_one]
      linarith [(abs_le.1 (hL w hw)).2]) z
  have h₂ := nonneg_of_laplacian_nonneg hD (f := fun w => M * torsion ω D w + f w)
    (fun w hw => by simp [torsion_eq_zero_of_notMem hw, hf w hw])
    (fun w hw => by
      rw [laplacian_add_apply, laplacian_const_mul_apply, laplacian_torsion hD hw, mul_one]
      linarith [(abs_le.1 (hL w hw)).1]) z
  rw [abs_le]
  constructor <;> linarith

/-- The final scalar step of `(poisd)`. -/
private theorem poisd_scalar {T₀ s₀ s Cd a K : ℝ} (hCd : 0 ≤ Cd) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hT₀ : 0 < T₀) (hs₀ : T₀ ≤ s₀) (hs : s₀ ≤ s) :
    Cd * (T₀ / s) * (K + a * s ^ 2) + (5 * Cd * T₀ * a + 4 * s₀ * a) * s ≤
      (6 * Cd + 4) * s₀ * (K / s + a * s) := by
  have hs0 : 0 < s := by linarith
  have h₁ : Cd * (T₀ / s) * (K + a * s ^ 2) = Cd * T₀ * (K / s) + Cd * T₀ * (a * s) := by
    field_simp
  have hKs : 0 ≤ K / s := div_nonneg hK hs0.le
  have has : 0 ≤ a * s := mul_nonneg ha hs0.le
  have h₂ : Cd * T₀ * (K / s) ≤ Cd * s₀ * (K / s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₀ hCd) hKs
  have h₃ : Cd * T₀ * (a * s) ≤ Cd * s₀ * (a * s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₀ hCd) has
  have h₄ : 0 ≤ Cd * s₀ * (K / s) := mul_nonneg (mul_nonneg hCd (by linarith)) hKs
  have h₅ : 0 ≤ s₀ * (K / s) := mul_nonneg (by linarith) hKs
  rw [h₁]
  linarith

/-- **`(poisd)` from `(dif)` and a torsion bound.** Let `x` be a site of the infinite cluster,
`0 < T₀ ≤ s₀ ≤ s`, and suppose that for all radii `r ∈ [s₀, s]` every `f` harmonic on
`V ∩ B_r(x)` satisfies `|f x - f y| ≤ C_d (T₀ / r) N_r(f)`, and that the torsion function of
`V ∩ B_r(x)` is at most `C_t r²`. If `|L h| ≤ M` and `|h - c| ≤ K` on `V ∩ B_s(x)`, then
`|h x - h y| ≤ (6 C_d + 4) s₀ (K / s + C_t M s)`. -/
theorem abs_sub_le_of_abs_laplacian_le {ω : Config d} {x y : Site d}
    {T₀ s₀ s Cd Ct M K c : ℝ} (hx : x ∈ infiniteCluster ω) (hCd : 0 ≤ Cd) (hT₀ : 0 < T₀)
    (hs₀ : T₀ ≤ s₀) (hs : s₀ ≤ s)
    (hdif : ∀ r, s₀ ≤ r → r ≤ s → ∀ f : Site d → ℝ,
      (∀ z ∈ clusterBall ω x r, laplacian ω f z = 0) →
        |f x - f y| ≤ Cd * (T₀ / r) * ballSup ω x r f)
    (htors : ∀ r, s₀ ≤ r → r ≤ s → ∀ z, torsion ω (clusterBall ω x r) z ≤ Ct * r ^ 2)
    {h : Site d → ℝ} (hLh : ∀ z ∈ clusterBall ω x s, |laplacian ω h z| ≤ M)
    (hK : ∀ z ∈ clusterBall ω x s, |h z - c| ≤ K) :
    |h x - h y| ≤ (6 * Cd + 4) * s₀ * (K / s + Ct * M * s) := by
  have hs₀0 : 0 < s₀ := hT₀.trans_le hs₀
  have hs0 : 0 < s := hs₀0.trans_le hs
  have hxs : x ∈ clusterBall ω x s := mem_clusterBall.2 ⟨hx, by rwa [dist_self]⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hLh x hxs)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK x hxs)
  have hCt : 0 ≤ Ct := by
    have h₁ := (torsion_nonneg (coe_clusterBall_subset x s) x).trans (htors s hs le_rfl x)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (pow_pos hs0 2)
  have hCtM : 0 ≤ Ct * M := mul_nonneg hCt hM
  -- the harmonic replacements: `u r` vanishes off `V ∩ B_r(x)` and `L (u r) = L h` there
  choose u hu0 huL using fun r : ℝ =>
    exists_laplacian_eq (coe_clusterBall_subset (ω := ω) x r) (laplacian ω h)
  have hu : ∀ r, s₀ ≤ r → r ≤ s → ∀ z, |u r z| ≤ Ct * M * r ^ 2 := by
    intro r hr₁ hr₂ z
    have h₁ := abs_le_mul_torsion_of_abs_laplacian_le (coe_clusterBall_subset x r) (hu0 r)
      (fun w hw => by rw [huL r w hw]; exact hLh w (clusterBall_mono x hr₂ hw)) z
    calc |u r z| ≤ M * torsion ω (clusterBall ω x r) z := h₁
      _ ≤ M * (Ct * r ^ 2) := mul_le_mul_of_nonneg_left (htors r hr₁ hr₂ z) hM
      _ = Ct * M * r ^ 2 := by ring
  -- the increments of the replacements across the bond, by induction on the dyadic radii
  set B := 5 * Cd * T₀ * (Ct * M) + 4 * s₀ * (Ct * M) with hB
  have key : ∀ n : ℕ, ∀ r, s₀ ≤ r → r ≤ s → r < 2 ^ n * s₀ → |u r x - u r y| ≤ B * r := by
    intro n
    induction n with
    | zero =>
      intro r hr₁ _ hr₃
      rw [pow_zero, one_mul] at hr₃
      exact absurd hr₁ (not_le.2 hr₃)
    | succ n ih =>
      intro r hr₁ hr₂ hr₃
      have hr0 : 0 < r := hs₀0.trans_le hr₁
      by_cases hr : r < 2 * s₀
      · have h₁ := hu r hr₁ hr₂ x
        have h₂ := hu r hr₁ hr₂ y
        have h₃ : Ct * M * r ^ 2 ≤ 2 * s₀ * (Ct * M) * r := by
          have : r * r ≤ 2 * s₀ * r := mul_le_mul_of_nonneg_right hr.le hr0.le
          calc Ct * M * r ^ 2 = (Ct * M) * (r * r) := by ring
            _ ≤ (Ct * M) * (2 * s₀ * r) := mul_le_mul_of_nonneg_left this hCtM
            _ = 2 * s₀ * (Ct * M) * r := by ring
        have h₄ : 0 ≤ 5 * Cd * T₀ * (Ct * M) * r := by positivity
        calc |u r x - u r y| ≤ |u r x| + |u r y| := abs_sub _ _
          _ ≤ 2 * (Ct * M * r ^ 2) := by linarith
          _ ≤ B * r := by rw [hB]; linarith
      · push Not at hr
        have hr₁' : s₀ ≤ r / 2 := by linarith
        have hr₂' : r / 2 ≤ s := by linarith
        have hr₃' : r / 2 < 2 ^ n * s₀ := by
          rw [pow_succ] at hr₃
          linarith
        have ih' := ih (r / 2) hr₁' hr₂' hr₃'
        have hharm : ∀ z ∈ clusterBall ω x (r / 2),
            laplacian ω (fun w => u r w - u (r / 2) w) z = 0 := by
          intro z hz
          rw [laplacian_sub_apply, huL r z (clusterBall_mono x (by linarith) hz),
            huL (r / 2) z hz, sub_self]
        have hN : ballSup ω x (r / 2) (fun w => u r w - u (r / 2) w) ≤
            5 / 4 * (Ct * M) * r ^ 2 := by
          refine ballSup_le (by positivity) fun z _ => ?_
          have h₁ := hu r hr₁ hr₂ z
          have h₂ := hu (r / 2) hr₁' hr₂' z
          calc |u r z - u (r / 2) z| ≤ |u r z| + |u (r / 2) z| := abs_sub _ _
            _ ≤ Ct * M * r ^ 2 + Ct * M * (r / 2) ^ 2 := add_le_add h₁ h₂
            _ = 5 / 4 * (Ct * M) * r ^ 2 := by ring
        have hd := hdif (r / 2) hr₁' hr₂' _ hharm
        have hd' : |(u r x - u (r / 2) x) - (u r y - u (r / 2) y)| ≤
            5 / 2 * Cd * T₀ * (Ct * M) * r := by
          refine hd.trans ?_
          calc Cd * (T₀ / (r / 2)) * ballSup ω x (r / 2) (fun w => u r w - u (r / 2) w)
              ≤ Cd * (T₀ / (r / 2)) * (5 / 4 * (Ct * M) * r ^ 2) :=
                mul_le_mul_of_nonneg_left hN (by positivity)
            _ = 5 / 2 * Cd * T₀ * (Ct * M) * r := by
                field_simp
                ring
        have h₅ : 0 ≤ 4 * s₀ * (Ct * M) * r := by positivity
        calc |u r x - u r y|
            = |((u r x - u (r / 2) x) - (u r y - u (r / 2) y)) + (u (r / 2) x - u (r / 2) y)| := by
              ring_nf
          _ ≤ |(u r x - u (r / 2) x) - (u r y - u (r / 2) y)| + |u (r / 2) x - u (r / 2) y| :=
              abs_add_le _ _
          _ ≤ 5 / 2 * Cd * T₀ * (Ct * M) * r + B * (r / 2) := add_le_add hd' ih'
          _ ≤ B * r := by rw [hB]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / s₀) (by norm_num : (1 : ℝ) < 2)
  have hus := key n s hs le_rfl (by rwa [div_lt_iff₀ hs₀0] at hn)
  -- the harmonic part `h - c - u s`
  have hharm : ∀ z ∈ clusterBall ω x s, laplacian ω (fun w => h w - c - u s w) z = 0 := by
    intro z hz
    rw [laplacian_sub_apply ω (fun w => h w - c), laplacian_sub_apply, laplacian_const,
      huL s z hz, sub_zero, sub_self]
  have hN : ballSup ω x s (fun w => h w - c - u s w) ≤ K + Ct * M * s ^ 2 := by
    refine ballSup_le (by positivity) fun z hz => ?_
    calc |h z - c - u s z| ≤ |h z - c| + |u s z| := abs_sub _ _
      _ ≤ K + Ct * M * s ^ 2 := add_le_add (hK z hz) (hu s hs le_rfl z)
  have hd := (hdif s hs le_rfl _ hharm).trans
    (mul_le_mul_of_nonneg_left hN (mul_nonneg hCd (div_nonneg hT₀.le hs0.le)))
  have hsc := poisd_scalar hCd hCtM hK0 hT₀ hs₀ hs
  calc |h x - h y| = |((h x - c - u s x) - (h y - c - u s y)) + (u s x - u s y)| := by
        ring_nf
    _ ≤ |(h x - c - u s x) - (h y - c - u s y)| + |u s x - u s y| := abs_add_le _ _
    _ ≤ Cd * (T₀ / s) * (K + Ct * M * s ^ 2) + B * s := add_le_add hd hus
    _ ≤ (6 * Cd + 4) * s₀ * (K / s + Ct * M * s) := by rw [hB]; exact hsc

/-- **`(poisd)` with lifts of degree one.** Let `IsLift ω x T₀ C 1 L` with `T₀ > 1`, let `x, y` be
sites of the infinite cluster at distance at most one, and `T₀ ≤ s₀ ≤ s`. If the torsion
function of `V ∩ B_r(x)` is at most `C_t r²` for all `r ∈ [s₀, s]`, and `|L h| ≤ M`,
`|h - c| ≤ K` on `V ∩ B_s(x)`, then
`|h x - h y| ≤ (6 (C² (1 + 2 C) + 2 C) + 4) s₀ (K / s + C_t M s)`. -/
theorem IsLift.abs_sub_le_of_abs_laplacian_le {ω : Config d} {x y : Site d} {T₀ C : ℝ}
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω x T₀ C 1 L)
    (hT₀ : 1 < T₀) (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxy : dist (toEuclidean y) (toEuclidean x) ≤ 1) {s₀ s Ct M K c : ℝ} (hs₀ : T₀ ≤ s₀)
    (hs : s₀ ≤ s)
    (htors : ∀ r, s₀ ≤ r → r ≤ s → ∀ z, torsion ω (clusterBall ω x r) z ≤ Ct * r ^ 2)
    {h : Site d → ℝ} (hLh : ∀ z ∈ clusterBall ω x s, |laplacian ω h z| ≤ M)
    (hK : ∀ z ∈ clusterBall ω x s, |h z - c| ≤ K) :
    |h x - h y| ≤ (6 * (C ^ 2 * (1 + 2 * C) + 2 * C) + 4) * s₀ * (K / s + Ct * M * s) := by
  have hC := hL.nonneg
  exact SandpileBall.abs_sub_le_of_abs_laplacian_le hx (by positivity) (by linarith) hs₀ hs
    (fun r hr₁ _ f hf => hL.abs_sub_le_mul_ballSup hT₀ hx (hs₀.trans hr₁) hf hy hxy) htors hLh hK

/-- **`(poisd)` at a center with good scales.** There are `C` and `T₁ ≥ 2`, depending only on `d`,
`a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be the normalized Green function
with `(dg)` beyond the thresholds `T`, let `x` be a site of the infinite cluster all of whose
scales `s ≥ T₀` are good, with `T₀ ≥ T₁`, and let `y` be a site of the infinite cluster at
distance at most one from `x`. Let `T₀ ≤ s₀ ≤ s` and suppose that the torsion function of
`V ∩ B_r(x)` is at most `C_t r²` for all `r ∈ [s₀, s]`. If `|L h| ≤ M` and `|h - c| ≤ K` on
`V ∩ B_s(x)`, then `|h x - h y| ≤ C s₀ (K / s + C_t M s)`. -/
theorem exists_abs_sub_le_of_abs_laplacian_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
      ∀ s₀ s Ct M K c : ℝ, T₀ ≤ s₀ → s₀ ≤ s →
      (∀ r, s₀ ≤ r → r ≤ s → ∀ z, torsion ω (clusterBall ω x r) z ≤ Ct * r ^ 2) →
      ∀ h : Site d → ℝ, (∀ z ∈ clusterBall ω x s, |laplacian ω h z| ≤ M) →
      (∀ z ∈ clusterBall ω x s, |h z - c| ≤ K) →
        |h x - h y| ≤ C * s₀ * (K / s + Ct * M * s) := by
  obtain ⟨C, T₁, hC, hT₁, hL⟩ := exists_isLift_one hd ha hθ C₀ Cg
  refine ⟨6 * (C ^ 2 * (1 + 2 * C) + 2 * C) + 4, T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hx y hy hxy s₀ s Ct M K c hs₀ hs htors h hLh hK
  obtain ⟨L, hL⟩ := hL ω g T hg hG x T₀ hT₀ hgood
  exact hL.abs_sub_le_of_abs_laplacian_le (by linarith) hx hy hxy hs₀ hs htors hLh hK

end SandpileBall
