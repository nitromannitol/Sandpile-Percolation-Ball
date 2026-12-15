import SandpilePercolationBall.Lifts.LiftCoordinate
import SandpilePercolationBall.LocalDensity.Anchor
import SandpilePercolationBall.Sandpile.Torsion
import SandpilePercolationBall.Percolation.ErgodicLocal

/-!
# Translation covariance of the Laplacian, the torsion function and harmonic coordinates

The shifted configuration `shiftConfig v ω` reads the bond at the site `x` from the bond of `ω`
at the site `x + v`. The objects attached to the open graph are therefore transported along the
translation `x ↦ x + v`: a function `h` on the sites of `ω` corresponds to the function
`y ↦ h (y + v)` on the sites of `shiftConfig v ω`, and the ball about `z` for the shifted
configuration corresponds to the ball about `z + v` for `ω`.

* `laplacian_shiftConfig`: the Laplacian of the shifted configuration applied to the translated
  function is the translated Laplacian.
* `mem_clusterBall_shiftConfig`: membership in the cluster balls of the shifted configuration.
* `torsion_shiftConfig`: the torsion function of the cluster ball of the shifted configuration
  about `z` is the translate of the torsion function of the cluster ball of `ω` about `z + v`.
* `ballSup_shiftConfig`: the suprema `N_s` over cluster balls are translation covariant.
* `isCoordinateLift_shiftConfig_iff`: `y ↦ Φ (y + v)` is a harmonic coordinate of the shifted
  configuration at the center `z` if and only if `Φ` is a harmonic coordinate of `ω` at the
  center `z + v`.
-/

open Asymptotics Filter

namespace SandpileBall

variable {d : ℕ}

/-- **Translation covariance of the Laplacian.** The Laplacian of the shifted configuration
`shiftConfig v ω`, applied to the translate `y ↦ h (y + v)` of `h`, is the Laplacian of `ω`
applied to `h`, evaluated at the translated site. -/
theorem laplacian_shiftConfig {G : Type*} [AddCommGroup G] (v : Site d) (ω : Config d)
    (h : Site d → G) (x : Site d) :
    laplacian (shiftConfig v ω) (fun y => h (y + v)) x = laplacian ω h (x + v) := by
  unfold laplacian shiftConfig
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_add_eq_add_sub, add_right_comm x (unitVec i) v]

/-- A site `x` lies in the cluster ball of the shifted configuration `shiftConfig v ω` about `z`
if and only if `x + v` lies in the cluster ball of `ω` about `z + v`. -/
theorem mem_clusterBall_shiftConfig {v z x : Site d} {r : ℝ} {ω : Config d} :
    x ∈ clusterBall (shiftConfig v ω) z r ↔ x + v ∈ clusterBall ω (z + v) r := by
  rw [clusterBall_shiftConfig, Finset.mem_map_equiv, Equiv.subRight_symm_apply]

/-- **Translation covariance of the torsion function.** The torsion function of the cluster ball
of the shifted configuration `shiftConfig v ω` about `z` is the translate of the torsion function
of the cluster ball of `ω` about `z + v`. -/
theorem torsion_shiftConfig (v z : Site d) (r : ℝ) (ω : Config d) (x : Site d) :
    torsion (shiftConfig v ω) (clusterBall (shiftConfig v ω) z r) x =
      torsion ω (clusterBall ω (z + v) r) (x + v) := by
  have hD : (clusterBall ω (z + v) r : Set (Site d)) ⊆ infiniteCluster ω :=
    coe_clusterBall_subset _ _
  have h := eq_torsion (ω := shiftConfig v ω) (D := clusterBall (shiftConfig v ω) z r)
    (coe_clusterBall_subset _ _) (f := fun y => torsion ω (clusterBall ω (z + v) r) (y + v))
    (fun _ hy => torsion_eq_zero_of_notMem (mt mem_clusterBall_shiftConfig.2 hy))
    fun _ hy => by
      rw [laplacian_shiftConfig, laplacian_torsion hD (mem_clusterBall_shiftConfig.1 hy)]
  exact (congrFun h x).symm

/-- **Translation covariance of `N_s`.** The supremum of `|h (y + v)|` over the cluster ball of
the shifted configuration `shiftConfig v ω` about `z` is the supremum of `|h|` over the cluster
ball of `ω` about `z + v`. -/
theorem ballSup_shiftConfig (v z : Site d) (s : ℝ) (ω : Config d) (h : Site d → ℝ) :
    ballSup (shiftConfig v ω) z s (fun y => h (y + v)) = ballSup ω (z + v) s h := by
  rw [ballSup, ballSup, clusterBall_shiftConfig, Finset.sup_map]
  congr 2
  funext y
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel]

/-- The errors `N_s(Φ_i - (x - z)_i)` of the translate `y ↦ Φ (y + v)` for the shifted
configuration at the center `z` are those of `Φ` for `ω` at the center `z + v`. -/
theorem ballSup_coord_sub_shiftConfig (v z : Site d) (ω : Config d) (Φ : Site d → Space d)
    (i : Fin d) (s : ℝ) :
    (ballSup (shiftConfig v ω) z s fun x => Φ (x + v) i - (toEuclidean x - toEuclidean z) i) =
      ballSup ω (z + v) s fun x => Φ x i - (toEuclidean x - toEuclidean (z + v)) i := by
  rw [← ballSup_shiftConfig]
  congr 1
  funext y
  rw [toEuclidean_add, toEuclidean_add, add_sub_add_right_eq_sub]

/-- **Translation covariance of harmonic coordinates.** The translate `y ↦ Φ (y + v)` is a
harmonic coordinate of the shifted configuration `shiftConfig v ω` at the center `z` if and only
if `Φ` is a harmonic coordinate of `ω` at the center `z + v`. -/
theorem isCoordinateLift_shiftConfig_iff {v z : Site d} {ω : Config d}
    {Φ : Site d → Space d} :
    IsCoordinateLift (shiftConfig v ω) z (fun y => Φ (y + v)) ↔ IsCoordinateLift ω (z + v) Φ := by
  constructor
  · rintro ⟨hL, hO⟩
    refine ⟨fun x hx => ?_, fun i => ?_⟩
    · have h := hL (x - v) (mem_infiniteCluster_shiftConfig.2 (by rwa [sub_add_cancel]))
      rwa [laplacian_shiftConfig, sub_add_cancel] at h
    · exact (hO i).congr_left fun s => ballSup_coord_sub_shiftConfig v z ω Φ i s
  · rintro ⟨hL, hO⟩
    refine ⟨fun x hx => ?_, fun i => ?_⟩
    · rw [laplacian_shiftConfig]
      exact hL _ (mem_infiniteCluster_shiftConfig.1 hx)
    · exact (hO i).congr_left fun s => (ballSup_coord_sub_shiftConfig v z ω Φ i s).symm

end SandpileBall
