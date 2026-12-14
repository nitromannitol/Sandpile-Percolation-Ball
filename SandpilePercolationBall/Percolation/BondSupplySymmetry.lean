import SandpilePercolationBall.Lifts.LiftCoordinate

/-!
# Symmetry of bond percolation under permutations of the coordinates

A permutation `σ` of the coordinate directions `Fin d` acts on the sites of `ℤ^d` by
`(σ x)_{σ k} = x_k` (`permSite`), on `ℝ^d` by the same formula (`permSpace`, a linear isometry),
and on bonds by `(x, i) ↦ (σ x, σ i)`: it maps the bond joining `x` and `x + eᵢ` onto the bond
joining `σ x` and `σ x + e_{σ i}`. The transported configuration `permConfig σ ω` gives the bond
`(σ x, σ i)` the state of the bond `(x, i)` of `ω`.

Since the bonds are i.i.d., `permConfig σ` preserves bond percolation. The map `x ↦ σ x` is an
isomorphism from the open graph of `ω` onto the open graph of `permConfig σ ω`; hence it maps
clusters onto clusters and the infinite cluster onto the infinite cluster, intertwines the
Laplacians, preserves Euclidean distances, and maps the cluster balls of `ω` onto those of
`permConfig σ ω`. Consequently coordinate lifts are covariant: if `Φ` is a coordinate lift of
`ω` at `z`, then `y ↦ σ Φ(σ⁻¹ y)` is a coordinate lift of `permConfig σ ω` at `σ z`.

## Main statements

* `measurePreserving_permConfig`: `permConfig σ` preserves bond percolation.
* `reachable_permConfig`, `mem_infiniteCluster_permConfig`: the open graph and the infinite
  cluster are transported by `σ`.
* `laplacian_permConfig`: covariance of the Laplacian.
* `ballSup_permConfig`: covariance of the suprema `N_s` over cluster balls.
* `IsCoordinateLift.permConfig`: covariance of coordinate lifts.
-/

open MeasureTheory ProbabilityTheory Asymptotics Filter

namespace SandpileBall

variable {d : ℕ}

/-! ### The action on sites, on `ℝ^d` and on configurations -/

/-- `σ` acting on sites by permuting coordinates: `(σ x)_{σ k} = x_k`. -/
def permSite (σ : Equiv.Perm (Fin d)) (x : Site d) : Site d := fun k => x (σ.symm k)

/-- The coordinate `σ k` of `σ x` is the coordinate `k` of `x`. -/
@[simp]
theorem permSite_apply (σ : Equiv.Perm (Fin d)) (x : Site d) (k : Fin d) :
    permSite σ x k = x (σ.symm k) :=
  rfl

/-- Permuting coordinates is additive. -/
theorem permSite_add (σ : Equiv.Perm (Fin d)) (x y : Site d) :
    permSite σ (x + y) = permSite σ x + permSite σ y :=
  rfl

/-- Permuting coordinates commutes with subtraction. -/
theorem permSite_sub (σ : Equiv.Perm (Fin d)) (x y : Site d) :
    permSite σ (x - y) = permSite σ x - permSite σ y :=
  rfl

/-- Permuting coordinates fixes the origin. -/
@[simp]
theorem permSite_zero (σ : Equiv.Perm (Fin d)) : permSite σ 0 = 0 :=
  rfl

/-- `σ⁻¹ (σ x) = x`. -/
@[simp]
theorem permSite_symm_permSite (σ : Equiv.Perm (Fin d)) (x : Site d) :
    permSite σ.symm (permSite σ x) = x := by
  funext k
  simp

/-- `σ (σ⁻¹ x) = x`. -/
@[simp]
theorem permSite_permSite_symm (σ : Equiv.Perm (Fin d)) (x : Site d) :
    permSite σ (permSite σ.symm x) = x := by
  funext k
  simp

/-- `σ` maps the unit vector `eᵢ` to `e_{σ i}`. -/
theorem permSite_unitVec (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    permSite σ (unitVec i) = unitVec (σ i) := by
  funext k
  simp only [permSite_apply, unitVec, Pi.single_apply, Equiv.symm_apply_eq]

/-- `σ x + e_{σ i} = σ (x + eᵢ)`. -/
theorem permSite_add_unitVec (σ : Equiv.Perm (Fin d)) (x : Site d) (i : Fin d) :
    permSite σ x + unitVec (σ i) = permSite σ (x + unitVec i) := by
  rw [permSite_add, permSite_unitVec]

/-- `σ x - e_{σ i} = σ (x - eᵢ)`. -/
theorem permSite_sub_unitVec (σ : Equiv.Perm (Fin d)) (x : Site d) (i : Fin d) :
    permSite σ x - unitVec (σ i) = permSite σ (x - unitVec i) := by
  rw [permSite_sub, permSite_unitVec]

/-- The permutation of coordinates of sites, as an equivalence. -/
def permSiteEquiv (σ : Equiv.Perm (Fin d)) : Site d ≃ Site d where
  toFun := permSite σ
  invFun := permSite σ.symm
  left_inv := permSite_symm_permSite σ
  right_inv := permSite_permSite_symm σ

/-- The equivalence `permSiteEquiv σ` is the map `x ↦ σ x`. -/
@[simp]
theorem coe_permSiteEquiv (σ : Equiv.Perm (Fin d)) : ⇑(permSiteEquiv σ) = permSite σ :=
  rfl

/-- Permuting coordinates is injective on sites. -/
theorem permSite_injective (σ : Equiv.Perm (Fin d)) : Function.Injective (permSite σ) :=
  (permSiteEquiv σ).injective

/-- `σ` acting on `ℝ^d` by permuting coordinates; a linear isometry. -/
noncomputable def permSpace (σ : Equiv.Perm (Fin d)) : Space d ≃ₗᵢ[ℝ] Space d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- The coordinate `σ k` of `σ X` is the coordinate `k` of `X`. -/
@[simp]
theorem permSpace_apply (σ : Equiv.Perm (Fin d)) (X : Space d) (k : Fin d) :
    permSpace σ X k = X (σ.symm k) :=
  rfl

/-- The embedding of sites into `ℝ^d` commutes with the permutation of coordinates. -/
theorem toEuclidean_permSite (σ : Equiv.Perm (Fin d)) (x : Site d) :
    toEuclidean (permSite σ x) = permSpace σ (toEuclidean x) := by
  ext k
  simp

/-- Permuting coordinates preserves Euclidean distances between sites. -/
theorem dist_toEuclidean_permSite (σ : Equiv.Perm (Fin d)) (x y : Site d) :
    dist (toEuclidean (permSite σ x)) (toEuclidean (permSite σ y)) =
      dist (toEuclidean x) (toEuclidean y) := by
  rw [toEuclidean_permSite, toEuclidean_permSite, LinearIsometryEquiv.dist_map]

/-- `σ` acting on bonds: the bond `(x, i)` is mapped to the bond `(σ x, σ i)`. -/
def permBondEquiv (σ : Equiv.Perm (Fin d)) : Bond d ≃ Bond d :=
  (permSiteEquiv σ).prodCongr σ

/-- The configuration transported by `σ`: the bond `(σ x, σ i)` of `permConfig σ ω` has the
state of the bond `(x, i)` of `ω`. -/
def permConfig (σ : Equiv.Perm (Fin d)) (ω : Config d) : Config d :=
  fun b => ω (permSite σ.symm b.1, σ.symm b.2)

/-- The bond `(σ x, σ i)` of `permConfig σ ω` has the state of the bond `(x, i)` of `ω`. -/
@[simp]
theorem permConfig_apply_perm (σ : Equiv.Perm (Fin d)) (ω : Config d) (x : Site d) (i : Fin d) :
    permConfig σ ω (permSite σ x, σ i) = ω (x, i) := by
  simp [permConfig]

/-! ### Invariance of bond percolation -/

/-- `permConfig σ` as a measurable equivalence, obtained by reindexing the bonds along `σ`. -/
def permConfigEquiv (σ : Equiv.Perm (Fin d)) : Config d ≃ᵐ Config d :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) (permBondEquiv σ)

/-- The measurable equivalence `permConfigEquiv σ` is the map `permConfig σ`. -/
@[simp]
theorem coe_permConfigEquiv (σ : Equiv.Perm (Fin d)) : ⇑(permConfigEquiv σ) = permConfig σ := by
  funext ω b
  rw [permConfigEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant]
  rfl

/-- Permuting the coordinate directions preserves bond percolation. -/
theorem measurePreserving_permConfig (p : unitInterval) (σ : Equiv.Perm (Fin d)) :
    MeasurePreserving (permConfig σ) (percolation d p) (percolation d p) := by
  rw [← coe_permConfigEquiv]
  exact ⟨(permConfigEquiv σ).measurable, Measure.infinitePi_map_piCongrLeft
    (fun _ : Bond d => bernoulliMeasure true false p) (permBondEquiv σ)⟩

/-! ### The open graph and the infinite cluster -/

/-- `σ x` and `σ y` are joined by an open bond of `permConfig σ ω` if and only if `x` and `y`
are joined by an open bond of `ω`. -/
theorem openAdj_permConfig {σ : Equiv.Perm (Fin d)} {ω : Config d} {x y : Site d} :
    OpenAdj (permConfig σ ω) (permSite σ x) (permSite σ y) ↔ OpenAdj ω x y := by
  refine (σ.exists_congr fun j => ?_).symm
  simp only [permSite_add_unitVec, (permSite_injective σ).eq_iff, permConfig_apply_perm]

/-- The permutation of coordinates is an isomorphism from the open graph of `ω` onto the open
graph of `permConfig σ ω`. -/
def openGraphPermIso (σ : Equiv.Perm (Fin d)) (ω : Config d) :
    openGraph ω ≃g openGraph (permConfig σ ω) where
  toEquiv := permSiteEquiv σ
  map_rel_iff' := openAdj_permConfig

/-- `σ x` and `σ y` are joined by an open path of `permConfig σ ω` if and only if `x` and `y`
are joined by an open path of `ω`. -/
theorem reachable_permConfig {σ : Equiv.Perm (Fin d)} {ω : Config d} {x y : Site d} :
    (openGraph (permConfig σ ω)).Reachable (permSite σ x) (permSite σ y) ↔
      (openGraph ω).Reachable x y :=
  SimpleGraph.Iso.reachable_iff (φ := openGraphPermIso σ ω)

/-- The open cluster of `σ x` in `permConfig σ ω` is the image under `σ` of the open cluster
of `x` in `ω`. -/
theorem cluster_permConfig (σ : Equiv.Perm (Fin d)) (ω : Config d) (x : Site d) :
    cluster (permConfig σ ω) (permSite σ x) = permSite σ.symm ⁻¹' cluster ω x := by
  ext y
  change _ ↔ (openGraph ω).Reachable x (permSite σ.symm y)
  rw [← reachable_permConfig (σ := σ), permSite_permSite_symm]
  rfl

/-- `σ x` lies in the infinite cluster of `permConfig σ ω` if and only if `x` lies in the
infinite cluster of `ω`. -/
theorem mem_infiniteCluster_permConfig {σ : Equiv.Perm (Fin d)} {ω : Config d} {x : Site d} :
    permSite σ x ∈ infiniteCluster (permConfig σ ω) ↔ x ∈ infiniteCluster ω := by
  change (cluster _ _).Infinite ↔ (cluster ω x).Infinite
  rw [cluster_permConfig]
  exact not_congr ⟨fun h => h.of_preimage (permSiteEquiv σ.symm).surjective,
    fun h => h.preimage (permSite_injective σ.symm).injOn⟩

/-! ### The Laplacian, cluster balls and coordinate lifts -/

/-- **Covariance of the Laplacian.** The Laplacian of `permConfig σ ω` applied to the transported
function `y ↦ h (σ⁻¹ y)` at `σ x` is the Laplacian of `ω` applied to `h` at `x`. -/
theorem laplacian_permConfig {G : Type*} [AddCommGroup G] (σ : Equiv.Perm (Fin d))
    (ω : Config d) (h : Site d → G) (x : Site d) :
    laplacian (permConfig σ ω) (fun y => h (permSite σ.symm y)) (permSite σ x) =
      laplacian ω h x := by
  unfold laplacian
  rw [← Equiv.sum_comp σ]
  simp only [permSite_add_unitVec, permSite_sub_unitVec, permConfig_apply_perm,
    permSite_symm_permSite]

/-- `σ x` lies in the cluster ball of `permConfig σ ω` about `σ z` if and only if `x` lies in
the cluster ball of `ω` about `z`. -/
theorem mem_clusterBall_permConfig {σ : Equiv.Perm (Fin d)} {ω : Config d} {x z : Site d}
    {r : ℝ} : permSite σ x ∈ clusterBall (permConfig σ ω) (permSite σ z) r ↔
      x ∈ clusterBall ω z r := by
  rw [mem_clusterBall, mem_clusterBall, mem_infiniteCluster_permConfig,
    dist_toEuclidean_permSite]

/-- The cluster ball of `permConfig σ ω` about `σ z` is the image under `σ` of the cluster ball
of `ω` about `z`. -/
theorem clusterBall_permConfig (σ : Equiv.Perm (Fin d)) (ω : Config d) (z : Site d) (r : ℝ) :
    clusterBall (permConfig σ ω) (permSite σ z) r =
      (clusterBall ω z r).map (permSiteEquiv σ).toEmbedding := by
  ext x
  obtain ⟨y, rfl⟩ := (permSiteEquiv σ).surjective x
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, coe_permSiteEquiv,
    mem_clusterBall_permConfig]

/-- **Covariance of `N_s`.** The supremum of `|h (σ⁻¹ y)|` over the cluster ball of
`permConfig σ ω` about `σ z` is the supremum of `|h|` over the cluster ball of `ω` about `z`. -/
theorem ballSup_permConfig (σ : Equiv.Perm (Fin d)) (ω : Config d) (z : Site d) (s : ℝ)
    (h : Site d → ℝ) :
    ballSup (permConfig σ ω) (permSite σ z) s (fun y => h (permSite σ.symm y)) =
      ballSup ω z s h := by
  rw [ballSup, ballSup, clusterBall_permConfig, Finset.sup_map]
  congr 2
  funext y
  simp

/-- **Covariance of coordinate lifts.** If `Φ` is a coordinate lift of `ω` at `z`, then
`y ↦ σ Φ(σ⁻¹ y)` is a coordinate lift of `permConfig σ ω` at `σ z`. -/
theorem IsCoordinateLift.permConfig {σ : Equiv.Perm (Fin d)} {ω : Config d} {z : Site d}
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω z Φ) :
    IsCoordinateLift (permConfig σ ω) (permSite σ z)
      (fun y => permSpace σ (Φ (permSite σ.symm y))) := by
  refine ⟨fun x hx => ?_, fun k => ?_⟩
  · rw [← permSite_permSite_symm σ x] at hx ⊢
    rw [← map_laplacian, laplacian_permConfig,
      hΦ.laplacian_eq_zero _ (mem_infiniteCluster_permConfig.1 hx), map_zero]
  · refine (hΦ.isLittleO (σ.symm k)).congr_left fun s => ?_
    rw [← ballSup_permConfig σ]
    congr 1
    funext y
    simp

end SandpileBall
