import SandpilePercolationBall.LocalDensity.StationaryThresholdShift
import SandpilePercolationBall.Sandpile.HarmonicMeasureBall

/-!
# The local lift properties at a site and a radius

The Lipschitz bound for supporting slopes (`norm_sub_le_of_isMaxOn`) uses three local facts at
a site `x` of the infinite cluster `V` and a radius `s`, with a small relative error `ε`:

* the torsion function of the cluster ball `D = V ∩ B_s(x)` satisfies `τ_D(x) ≤ C s²`;
* every coordinate lift `Φ` is close to the identity: `|Φ(y) - Φ(x) - (y - x)| ≤ ε s` for the
  sites `y` of `V` with `|y - x| ≤ s + 1`, a range which contains `D` and its exit set;
* for every unit vector `v` there is a function `Q` harmonic on `V` (a quadratic lift) with
  `|Q(x)| ≤ ε s²` and `|Q(y) - (⟪v, y - x⟫² - |y - x|² / d)| ≤ ε s²` for the same sites `y`.

`LocalLiftProps ω x s ε C` bundles these properties, together with the existence of a coordinate
lift. The definition does not refer to a Green function or to random thresholds, so it is
canonical, and it is covariant under translations of the configuration
(`LocalLiftProps.shiftConfig_iff`): the properties at the origin of `shiftConfig x ω` are the
properties at `x` of `ω`.

## Main definitions

* `LocalLiftProps ω x s ε C`: the local properties above.

## Main results

* `LocalLiftProps.shiftConfig_iff`: translation covariance.
* `LocalLiftProps.norm_sub_le_of_mem_exitSet`, `LocalLiftProps.exists_quadratic_exitSet`: the
  linear and quadratic approximations in the form used on the exit set of `D`.
* `LocalLiftProps.norm_sub_le_of_isCoordinateLift`: the linear approximation for coordinate lifts
  with an arbitrary center.
-/

open scoped InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The local properties at the site `x` and the radius `s`, with relative error `ε` and torsion
constant `C`: the torsion function of `V ∩ B_s(x)` is at most `C s²` at `x`; a coordinate lift
exists, and every coordinate lift `Φ` at `x` satisfies `|Φ(y) - Φ(x) - (y - x)| ≤ ε s` at the
sites `y` of `V` with `|y - x| ≤ s + 1`; for every unit vector `v`, some `Q` harmonic on `V` has
`|Q(x)| ≤ ε s²` and `|Q(y) - (⟪v, y - x⟫² - |y - x|² / d)| ≤ ε s²` at these sites. -/
structure LocalLiftProps (ω : Config d) (x : Site d) (s ε C : ℝ) : Prop where
  torsion_le : torsion ω (clusterBall ω x s) x ≤ C * s ^ 2
  exists_isCoordinateLift : ∃ Φ : Site d → Space d, IsCoordinateLift ω x Φ
  norm_sub_le : ∀ Φ : Site d → Space d, IsCoordinateLift ω x Φ → ∀ y ∈ infiniteCluster ω,
    dist (toEuclidean y) (toEuclidean x) ≤ s + 1 →
      ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ ε * s
  exists_quadratic : ∀ v : Space d, ‖v‖ = 1 → ∃ Q : Site d → ℝ,
    (∀ y ∈ infiniteCluster ω, laplacian ω Q y = 0) ∧ |Q x| ≤ ε * s ^ 2 ∧
    ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ s + 1 →
      |Q y - (⟪v, toEuclidean y - toEuclidean x⟫_ℝ ^ 2 -
        ‖toEuclidean y - toEuclidean x‖ ^ 2 / d)| ≤ ε * s ^ 2

namespace LocalLiftProps

variable {ω : Config d} {x : Site d} {s ε C : ℝ}

/-- The linear approximation holds for coordinate lifts with any center. -/
theorem norm_sub_le_of_isCoordinateLift (h : LocalLiftProps ω x s ε C) {z : Site d}
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω z Φ) {y : Site d}
    (hy : y ∈ infiniteCluster ω) (hyx : dist (toEuclidean y) (toEuclidean x) ≤ s + 1) :
    ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ ε * s :=
  h.norm_sub_le Φ hΦ.of_center y hy hyx

/-- The linear approximation on the exit set of `V ∩ B_s(x)`. -/
theorem norm_sub_le_of_mem_exitSet (h : LocalLiftProps ω x s ε C) {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω x Φ) {y : Site d} (hy : y ∈ exitSet ω (clusterBall ω x s)) :
    ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ ε * s :=
  h.norm_sub_le Φ hΦ y (coe_exitSet_subset_infiniteCluster (coe_clusterBall_subset x s) hy)
    (dist_lt_of_mem_exitSet_clusterBall hy).le

/-- The quadratic lifts in the form used on the exit set of `V ∩ B_s(x)`. -/
theorem exists_quadratic_exitSet (h : LocalLiftProps ω x s ε C) (v : Space d) (hv : ‖v‖ = 1) :
    ∃ Q : Site d → ℝ, (∀ z ∈ clusterBall ω x s, laplacian ω Q z = 0) ∧ |Q x| ≤ ε * s ^ 2 ∧
      ∀ y ∈ exitSet ω (clusterBall ω x s),
        |Q y - (⟪v, toEuclidean y - toEuclidean x⟫_ℝ ^ 2 -
          ‖toEuclidean y - toEuclidean x‖ ^ 2 / d)| ≤ ε * s ^ 2 := by
  obtain ⟨Q, hQ, hQx, hQy⟩ := h.exists_quadratic v hv
  refine ⟨Q, fun z hz => hQ z (coe_clusterBall_subset x s hz), hQx, fun y hy => ?_⟩
  exact hQy y (coe_exitSet_subset_infiniteCluster (coe_clusterBall_subset x s) hy)
    (dist_lt_of_mem_exitSet_clusterBall hy).le

/-- The properties are monotone in the error and in the torsion constant. -/
theorem mono (h : LocalLiftProps ω x s ε C) {ε' C' : ℝ} (hs : 0 ≤ s) (hε : ε ≤ ε')
    (hC : C ≤ C') : LocalLiftProps ω x s ε' C' where
  torsion_le := h.torsion_le.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg s))
  exists_isCoordinateLift := h.exists_isCoordinateLift
  norm_sub_le Φ hΦ y hy hyx :=
    (h.norm_sub_le Φ hΦ y hy hyx).trans (mul_le_mul_of_nonneg_right hε hs)
  exists_quadratic v hv := by
    obtain ⟨Q, hQ, hQx, hQy⟩ := h.exists_quadratic v hv
    have h₁ : ε * s ^ 2 ≤ ε' * s ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg s)
    exact ⟨Q, hQ, hQx.trans h₁, fun y hy hyx => (hQy y hy hyx).trans h₁⟩

/-! ### Translation covariance -/

/-- `toEuclidean (y - v) - toEuclidean z = toEuclidean y - toEuclidean (z + v)`. -/
private lemma toEuclidean_sub_sub (y v z : Site d) :
    toEuclidean (y - v) - toEuclidean z = toEuclidean y - toEuclidean (z + v) := by
  rw [toEuclidean_sub, toEuclidean_add]
  abel

private lemma dist_toEuclidean_sub (y v z : Site d) :
    dist (toEuclidean (y - v)) (toEuclidean z) = dist (toEuclidean y) (toEuclidean (z + v)) := by
  rw [dist_eq_norm, dist_eq_norm, toEuclidean_sub_sub]

private lemma sub_mem_infiniteCluster_shiftConfig {v y : Site d}
    (hy : y ∈ infiniteCluster ω) : y - v ∈ infiniteCluster (shiftConfig v ω) := by
  rw [mem_infiniteCluster_shiftConfig, sub_add_cancel]
  exact hy

/-- The properties at `z` for the shifted configuration `shiftConfig v ω` give the properties at
`z + v` for `ω`. -/
theorem of_shiftConfig {v z : Site d} (h : LocalLiftProps (shiftConfig v ω) z s ε C) :
    LocalLiftProps ω (z + v) s ε C where
  torsion_le := by
    rw [← torsion_shiftConfig]
    exact h.torsion_le
  exists_isCoordinateLift := by
    obtain ⟨Φ, hΦ⟩ := h.exists_isCoordinateLift
    refine ⟨fun y => Φ (y - v), isCoordinateLift_shiftConfig_iff.1 ?_⟩
    simpa only [add_sub_cancel_right] using hΦ
  norm_sub_le Φ hΦ y hy hyx := by
    have h₁ := h.norm_sub_le _ (isCoordinateLift_shiftConfig_iff.2 hΦ) (y - v)
      (sub_mem_infiniteCluster_shiftConfig hy) (by rw [dist_toEuclidean_sub]; exact hyx)
    simp only [sub_add_cancel] at h₁
    rwa [toEuclidean_sub_sub] at h₁
  exists_quadratic w hw := by
    obtain ⟨Q, hQ, hQx, hQy⟩ := h.exists_quadratic w hw
    refine ⟨fun y => Q (y - v), fun y hy => ?_, ?_, fun y hy hyx => ?_⟩
    · have h₁ := laplacian_shiftConfig v ω (fun y => Q (y - v)) (y - v)
      simp only [add_sub_cancel_right, sub_add_cancel] at h₁
      rw [← h₁]
      exact hQ (y - v) (sub_mem_infiniteCluster_shiftConfig hy)
    · simpa only [add_sub_cancel_right] using hQx
    · have h₁ := hQy (y - v) (sub_mem_infiniteCluster_shiftConfig hy)
        (by rw [dist_toEuclidean_sub]; exact hyx)
      rwa [toEuclidean_sub_sub] at h₁

theorem _root_.SandpileBall.shiftConfig_zero (ω : Config d) : shiftConfig 0 ω = ω := by
  funext b
  simp [shiftConfig]

/-- **Translation covariance.** The properties at `z` for the shifted configuration
`shiftConfig v ω` are the properties at `z + v` for `ω`. In particular the properties at the
origin of `shiftConfig x ω` are the properties at `x` of `ω`. -/
theorem shiftConfig_iff {v z : Site d} :
    LocalLiftProps (shiftConfig v ω) z s ε C ↔ LocalLiftProps ω (z + v) s ε C := by
  refine ⟨of_shiftConfig, fun h => ?_⟩
  have h' : LocalLiftProps (shiftConfig (-v) (shiftConfig v ω)) (z + v) s ε C := by
    rwa [shiftConfig_shiftConfig, neg_add_cancel, shiftConfig_zero]
  simpa only [add_neg_cancel_right] using h'.of_shiftConfig

end LocalLiftProps

end SandpileBall
