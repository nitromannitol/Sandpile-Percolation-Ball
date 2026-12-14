import SandpilePercolationBall.LocalDensity.PropTestInputs
import SandpilePercolationBall.LocalDensity.CutIdentityPoly
import SandpilePercolationBall.LocalDensity.SimulNorms
import SandpilePercolationBall.LocalDensity.SimulNormsAnnuli

/-!
# A large moment gives a large norm

Let `V` be the infinite cluster, `g` the normalized Green function, `Φ` a coordinate lift and `f`
a charge carried by a finite set `S ⊆ V`, with potential `G f = ∑_{y ∈ S} g(·, y) f(y)`. Let
`D ≤ r ≤ 2 D` and let `V ∩ Q_r(y₀)` carry a neutral part of `f` with a large moment
`|∑_{x ∈ V ∩ Q_r(y₀)} f(x) Φ_i(x)| ≥ L > 0`. Suppose the cut edges of `V ∩ Q_r(y₀)` are joined by
open paths inside the band of sup radii `r ± w` about `y₀`, that `Φ` has drops at most
`C (log D)^k` across the open bonds of `V` starting in the band, and that the band lies in the
annulus union `A_I`. Since `L G f = f` and `L Φ_i = 0` on `V`, the cut identity gives, for `D`
large, an open bond of `V` starting in the band with `|D_e G f| ≥ r^{-(2 d + 1)} L`. This bond
belongs to `E_I`, so `N_{E_I}(f) ≥ (2 D)^{-(2 d + 1)} L`.

## Main statements

* `cutBand_subset_annulusUnion`: the band of sup radii `r ± w` about a start lies in `A_I` when
  `D + I L₀ + w ≤ r` and `r + w + I L₀ ≤ 2 D`.
* `le_simulNorm_of_moment`: the lower bound `N_{E_I}(f) ≥ (2 D)^{-(2 d + 1)} L`.
-/

open scoped NNReal

namespace SandpileBall

variable {d : ℕ}

/-- The band of sup radii `r ± w` about a start `y₀ ∈ Z` lies in the annulus union `A_I` when
`D + I L₀ + w ≤ r` and `r + w + I L₀ ≤ 2 D`. -/
theorem cutBand_subset_annulusUnion {Z : Finset (Site d)} {y₀ : Site d} {D L₀ I r w : ℕ}
    (hy₀ : y₀ ∈ Z) (h₁ : D + I * L₀ + w ≤ r) (h₂ : r + w + I * L₀ ≤ 2 * D) :
    cutBand y₀ r w ⊆ annulusUnion Z D L₀ I := by
  rintro x ⟨hx, k, hk⟩
  have h₁' : (D : ℤ) + I * L₀ + w ≤ r := by exact_mod_cast h₁
  have h₂' : (r : ℤ) + w + I * L₀ ≤ 2 * D := by exact_mod_cast h₂
  refine ⟨y₀, hy₀, fun j => ?_, k, by linarith⟩
  have hj := hx j
  push_cast at hj
  linarith

/-- **A large moment gives a large norm.** Let `C` be real and `k` natural. For all large `D`
the following holds. Let `V` be the infinite cluster, `g` the normalized Green function, `Φ` a
coordinate lift, `f` a charge carried by a finite set `S ⊆ V`, and `D ≤ r ≤ 2 D`, `w ≤ r`. Let
`f` be neutral on `V ∩ Q_r(y₀)` with moment `|∑_{x ∈ V ∩ Q_r(y₀)} f(x) Φ_i(x)| ≥ L > 0`. Let the
initial sites of the cut edges of `V ∩ Q_r(y₀)` be joined to a common site of `V` by open paths
inside the band of sup radii `r ± w` about `y₀`, let `‖Φ(x) - Φ(y)‖ ≤ C (log D)^k` across every
open bond `(x, y)` with `x ∈ V` in the band, and let the band lie in the annulus union `A_I`.
Then `N_{E_I}(f) ≥ (2 D)^{-(2 d + 1)} L`. -/
theorem le_simulNorm_of_moment {a : ℝ} (C : ℝ) (k : ℕ) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∀ (ω : Config d) (g : Site d → Site d → ℝ) (Φ : Site d → Space d) (i : Fin d)
      (S Z : Finset (Site d)) (f : Site d → ℝ) (y₀ : Site d) (r w L₀ K I : ℕ) (κ : ℝ≥0)
      (L : ℝ),
      IsNormalizedGreenFunction d a ω g → IsCoordinateLift ω 0 Φ →
      (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ x, x ∉ S → f x = 0) →
      D ≤ r → r ≤ 2 * D → w ≤ r →
      cutBand y₀ r w ⊆ annulusUnion Z D L₀ I →
      ∑ x ∈ cubeSites ω y₀ r, f x = 0 →
      0 < L → L ≤ |∑ x ∈ cubeSites ω y₀ r, f x * Φ x i| →
      (∃ x₀ ∈ infiniteCluster ω, x₀ ∈ cutBand y₀ r w ∧
        ∀ e ∈ cutEdges ω (cubeSites ω y₀ r),
          (openGraphIn ω (cutBand y₀ r w)).Reachable x₀ e.1) →
      (∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ cutBand y₀ r w →
        ‖Φ x - Φ y‖ ≤ C * Real.log D ^ k) →
      L / (2 * D : ℝ) ^ (2 * d + 1) ≤ simulNorm S g κ (annulusBonds ω Z D L₀ K I) f := by
  obtain ⟨D₀, hD₀⟩ := exists_div_pow_le_abs_sub_cubeSites (d := d) (max C 0) k
  refine ⟨max D₀ 1, fun D hD ω g Φ i S Z f y₀ r w L₀ K I κ L hg hΦ hS hf hDr hrD hwr hband
    hneut hL hLS ⟨x₀, hx₀V, hx₀Q, hreach⟩ hdrop => ?_⟩
  have hD1 : 1 ≤ D := (le_max_right D₀ 1).trans hD
  set u : Site d → ℝ := fun x => ∑ y ∈ S, g x y * f y with hu_def
  -- `L G f = f` and `L Φ_i = 0` on `V ∩ Q_r(y₀)`.
  have hu : ∀ x ∈ cubeSites ω y₀ r, laplacian ω u x = f x := fun x hx => by
    rw [hu_def, hg.laplacian_sum_mul hS f (mem_cubeSites.1 hx).2]
    split_ifs with hxS
    · rfl
    · exact (hf x hxS).symm
  have hφ : ∀ x ∈ cubeSites ω y₀ r, laplacian ω (fun y => Φ y i) x = 0 := fun x hx => by
    rw [← laplacian_apply_coord, hΦ.laplacian_eq_zero x (mem_cubeSites.1 hx).2, PiLp.zero_apply]
  have hQ : cutBand y₀ r w ⊆ latticeCube y₀ (2 * r) := fun x hx =>
    latticeCube_mono (by omega) hx.1
  -- The drops of `Φ_i` are at most `C (log D)^k ≤ max C 0 (log r)^k`.
  have hP : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ cutBand y₀ r w →
      |Φ x i - Φ y i| ≤ C * Real.log D ^ k := fun x y hxy hxV hxQ => by
    have h := PiLp.norm_apply_le (Φ x - Φ y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h
    exact h.trans (hdrop x y hxy hxV hxQ)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD1)
  have hlog : Real.log D ≤ Real.log r :=
    Real.log_le_log (Nat.cast_pos.2 (by omega)) (by exact_mod_cast hDr)
  have hPC : C * Real.log D ^ k ≤ max C 0 * Real.log r ^ k :=
    calc C * Real.log D ^ k ≤ max C 0 * Real.log D ^ k :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hlogD k)
      _ ≤ max C 0 * Real.log r ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogD hlog k) (le_max_right C 0)
  -- The cut identity gives a large drop of `G f` across an open bond starting in the band.
  obtain ⟨x, y, hxy, hxV, hxQ, h⟩ := hD₀ r ((le_max_left D₀ 1).trans (hD.trans hDr)) ω y₀
    (cutBand y₀ r w) f u (fun y => Φ y i) x₀ L (C * Real.log D ^ k) hQ hu hφ hneut hL hLS hx₀V
    hx₀Q hreach hP hPC
  -- This bond belongs to `E_I`.
  have hbond : ∃ e ∈ annulusBonds ω Z D L₀ K I, |u x - u y| = |bondDiff u e| := by
    have hyV := mem_infiniteCluster_of_openAdj hxV hxy
    have hxN : x ∈ annulusNbhd Z D L₀ K I := annulusUnion_subset_annulusNbhd I (hband hxQ)
    obtain ⟨i', ⟨rfl, hω⟩ | ⟨rfl, hω⟩⟩ := hxy
    · exact ⟨(x, i'), mem_annulusBonds.2 ⟨hω, hxV, Or.inl hxN⟩, rfl⟩
    · exact ⟨(y, i'), mem_annulusBonds.2 ⟨hω, hyV, Or.inr hxN⟩, abs_sub_comm _ _⟩
  obtain ⟨e, he, heq⟩ := hbond
  have hr : (0 : ℝ) < (r : ℝ) ^ (2 * d + 1) := pow_pos (Nat.cast_pos.2 (by omega)) _
  have hrD' : (r : ℝ) ≤ 2 * D := by exact_mod_cast hrD
  calc L / (2 * D : ℝ) ^ (2 * d + 1) ≤ L / (r : ℝ) ^ (2 * d + 1) :=
        div_le_div_of_nonneg_left hL.le hr (pow_le_pow_left₀ (Nat.cast_nonneg r) hrD' _)
    _ ≤ |u x - u y| := h
    _ = |bondDiff u e| := heq
    _ ≤ simulNorm S g κ (annulusBonds ω Z D L₀ K I) f := abs_bondDiff_le_simulNorm he

end SandpileBall
