import SandpilePercolationBall.LocalDensity.PassLayer
import SandpilePercolationBall.LocalDensity.FluxChoices
import SandpilePercolationBall.Percolation.LayerSwitchingIterate

/-!
# The event that an annulus can fail

Fix a center `z`, a scale `D`, a charge `f` carried by a finite set `S`, and the annuli of
`PassLayer`.

A configuration is compatible with the conditioning in the annulus `k` (`IsLayerCompletion`) when
it is good, has a Green function and harmonic coordinates with the bounds of `LayerInputs` in the
half annulus, its infinite cluster contains `S`, and the annulus fails for a solution of
`-Δ u = f` tending to zero. A configuration `ω` lies in `layerEvent` when some such configuration
agrees with `ω` on the bonds with initial site in `Q_{b_k + 1}(z)`. So the event is measurable, and
it does not depend on the bonds of the later half annuli.

In a compatible configuration, the solution `w` of `-Δ w = f` on `V ∩ Q_{b_k}(z)` with zero values
outside has `|Δ w| ≤ 8 d D^{-J} A` outside `Q_{b_k}(z)`, where `A` is the maximum of `|w|` on the
half annulus (`IsLayerCompletion.flux`).

## Main definitions

* `PassData d`: the center, charge, good configurations, harmonic coordinates and path parameters.
* `LayerInputs`, `IsLayerCompletion`, `layerEvent`: as above.
* `layerBits z D k`: the bonds with initial site in the half annulus.
* `irregular P γ D`: the configurations that are not good or miss a bound in some annulus.

## Main statements

* `dependsOn_layerEvent`, `measurableSet_layerEvent`: locality and measurability.
* `dependsOn_layerEvent_compl_layerBits`: independence of the later half annuli.
* `mem_layerEvent_of_layerFails`: a regular configuration whose annulus fails lies in the event.
-/

open Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-- The data of the argument: a center `z`, a neutral charge `f` carried by a finite set `S`, a set
of good configurations, harmonic coordinates `Φ_ω` for each configuration, the constants `a` and
`C` of the Green function, and the radius and length of the paths joining the endpoints of a closed
bond. -/
structure PassData (d : ℕ) where
  /-- The center of the annuli. -/
  z : Site d
  /-- The charge. -/
  f : Site d → ℝ
  /-- The finite set carrying the charge. -/
  S : Finset (Site d)
  /-- The good configurations. -/
  good : Set (Config d)
  /-- The harmonic coordinates of each configuration. -/
  Φ : Config d → Site d → Space d
  /-- The constant of the normalized Green function. -/
  a : ℝ
  /-- The constant of the Green function bound (2.4). -/
  C : ℝ
  /-- The radius of the paths joining the endpoints of a closed bond. -/
  ρB : ℕ
  /-- The length of these paths. -/
  ℓB : ℕ
  /-- The charge vanishes off `S`. -/
  f_eq_zero : ∀ x, x ∉ S → f x = 0
  /-- The charge is neutral. -/
  neutral : ∑ x ∈ S, f x = 0

namespace PassData

variable (P : PassData d)

/-- The bounds in the annulus `k` for the configuration `ω`, at scale `D`: a normalized Green
function with the bound (2.4), a bound on the minimal scales on a shell, harmonic coordinates which
reproduce displacements in the half annulus, and, after closing an open bond on which `Φ_ω` has a
large drop, a short open path joining its endpoints. -/
structure LayerInputs (γ : ℝ) (D k : ℕ) (ω : Config d) : Prop where
  green : ∃ (g : Site d → Site d → ℝ) (T : Site d → ℝ),
    IsNormalizedGreenFunction d P.a ω g ∧ HasGreenAsymptotics d P.a P.C ω g T
  shell : ∃ Pt : ℕ, 16 * (Pt + 1) ≤ layerHi D k - layerLo D k ∧
    ∀ c ∈ latticeShell P.z (layerLo D k + (layerHi D k - layerLo D k) / 4),
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ Pt
  lift : ∃ ε E : ℝ, ε ≤ 1 / 4 ∧ E ≤ (⌈(D : ℝ) ^ γ⌉₊ : ℝ) / 8 ∧
    ∀ x ∈ infiniteCluster ω ∩ (latticeCube P.z (layerMid D k) \ latticeCube P.z (layerLo D k)),
      ∀ y ∈ infiniteCluster ω ∩ (latticeCube P.z (layerMid D k) \ latticeCube P.z (layerLo D k)),
        ‖P.Φ ω y - P.Φ ω x - (toEuclidean y - toEuclidean x)‖ ≤
          ε * ‖toEuclidean y - toEuclidean x‖ + E
  bypass : ∀ j : Bond d, ω j = true →
    j.1 ∈ infiniteCluster ω ∩ (latticeCube P.z (layerMid D k) \ latticeCube P.z (layerLo D k)) →
    (⌈(D : ℝ) ^ γ⌉₊ : ℝ) / (2 * (2 * (⌈(D : ℝ) ^ γ⌉₊ : ℝ) + 3) ^ d) ≤
      ‖P.Φ ω j.1 - P.Φ ω (j.1 + unitVec j.2)‖ →
    ∃ c : (openGraphIn (closeBond j ω) (latticeCube j.1 P.ρB)).Walk j.1 (j.1 + unitVec j.2),
      c.length ≤ P.ℓB

/-- A configuration *compatible with the conditioning* in the annulus `k`: a good configuration with
the bounds `LayerInputs`, whose infinite cluster contains `S`, and in which the annulus fails,
`M(b_k) < D^{-J} M(r_k)`, for a solution `u` of `-Δ u = f` on the infinite cluster tending to zero
at infinity. -/
def IsLayerCompletion (γ : ℝ) (D k : ℕ) (ω : Config d) : Prop :=
  ω ∈ P.good ∧ P.LayerInputs γ D k ω ∧ (P.S : Set (Site d)) ⊆ infiniteCluster ω ∧
    ∃ u : Site d → ℝ, (∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x) ∧
      Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0) ∧ LayerFails ω P.z D k u

/-- The *event of the annulus* `k`: some configuration compatible with the conditioning agrees with
`ω` on the bonds with initial site in `Q_{b_k + 1}(z)`. -/
def layerEvent (γ : ℝ) (D k : ℕ) : Set (Config d) :=
  {ω | ∃ ω', (∀ b ∈ bondsNear P.z ((layerHi D k + 1 : ℕ) : ℝ), ω' b = ω b) ∧
    P.IsLayerCompletion γ D k ω'}

/-- The *irregular* configurations at scale `D`: those which are not good or miss a bound of
`LayerInputs` in some annulus `k < K`. -/
def irregular (γ : ℝ) (D : ℕ) : Set (Config d) :=
  {ω | ¬ (ω ∈ P.good ∧ ∀ k < numLayers D, P.LayerInputs γ D k ω)}

/-! ### Locality and measurability -/

/-- **Locality.** The event of the annulus `k` only depends on the bonds with initial site in
`Q_{b_k + 1}(z)`. -/
theorem dependsOn_layerEvent (γ : ℝ) (D k : ℕ) :
    DependsOn (· ∈ P.layerEvent γ D k) (bondsNear P.z ((layerHi D k + 1 : ℕ) : ℝ)) := by
  intro ω₁ ω₂ h
  refine propext (exists_congr fun ω' => and_congr_left fun _ => ?_)
  exact forall₂_congr fun b hb => by rw [h b hb]

/-- `layerEvent` is measurable. -/
theorem measurableSet_layerEvent (γ : ℝ) (D k : ℕ) : MeasurableSet (P.layerEvent γ D k) :=
  measurableSet_of_local (finite_bondsNear_natCast P.z (layerHi D k + 1)) fun _ _ h =>
    (P.dependsOn_layerEvent γ D k h).to_iff

end PassData

/-! ### The bonds of a half annulus -/

open Classical in
/-- The set `S_k`: the bonds with initial site in the half annulus
`Q_{r_k}(z) ∖ Q_{a_k}(z)`. -/
noncomputable def layerBits (z : Site d) (D k : ℕ) : Finset (Bond d) :=
  (boxFinsetAt z (layerMid D k) ×ˢ univ).filter fun j => j.1 ∉ latticeCube z (layerLo D k)

theorem mem_layerBits {z : Site d} {D k : ℕ} {j : Bond d} :
    j ∈ layerBits z D k ↔
      j.1 ∈ latticeCube z (layerMid D k) ∧ j.1 ∉ latticeCube z (layerLo D k) := by
  classical
  simp only [layerBits, mem_filter, mem_product, mem_univ, and_true, mem_boxFinsetAt]
  rfl

/-- A bond with initial site in `Q_{r_k - m}(z) ∖ Q_{a_k + m}(z)` lies in `S_k`. -/
theorem mem_layerBits_of_mem {z : Site d} {D k m : ℕ} {j : Bond d}
    (h₁ : j.1 ∈ latticeCube z (layerMid D k - m)) (h₂ : j.1 ∉ latticeCube z (layerLo D k + m)) :
    j ∈ layerBits z D k :=
  mem_layerBits.2 ⟨latticeCube_mono (Nat.sub_le _ _) h₁,
    fun h => h₂ (latticeCube_mono (Nat.le_add_right _ _) h)⟩

/-- The bonds of `S_k` have initial site in `Q_{b_k + 1}(z)`. -/
theorem mem_bondsNear_of_mem_layerBits {z : Site d} {D k : ℕ} (hs : 2 ≤ layerStep D)
    {j : Bond d} (hj : j ∈ layerBits z D k) : j ∈ bondsNear z ((layerHi D k + 1 : ℕ) : ℝ) :=
  mem_bondsNear_natCast_iff.2 (latticeCube_mono ((layerMid_le_layerHi hs k).trans
    (Nat.le_succ _)) (mem_layerBits.1 hj).1)

/-- The bonds of `S_k`, `k > j`, have initial site outside `Q_{b_j + 1}(z)`. -/
theorem notMem_bondsNear_of_mem_layerBits {z : Site d} {D j k : ℕ} (hs : 2 ≤ layerStep D)
    (hjk : j < k) {b : Bond d} (hb : b ∈ layerBits z D k) :
    b ∉ bondsNear z ((layerHi D j + 1 : ℕ) : ℝ) := fun h =>
  (mem_layerBits.1 hb).2 (latticeCube_mono (by have := layerHi_add_two_le_layerLo hs hjk; omega)
    (mem_bondsNear_natCast_iff.1 h))

namespace PassData

variable (P : PassData d)

/-- For `j < k`, the event of the annulus `j` does not depend on the bonds of `S_k`. -/
theorem dependsOn_layerEvent_compl_layerBits (γ : ℝ) {D j k : ℕ} (hs : 2 ≤ layerStep D)
    (hjk : j < k) :
    DependsOn (· ∈ P.layerEvent γ D j) (layerBits P.z D k : Set (Bond d))ᶜ := fun _ _ h =>
  P.dependsOn_layerEvent γ D j fun b hb =>
    h b fun hbS => notMem_bondsNear_of_mem_layerBits hs hjk (Finset.mem_coe.1 hbS) hb

/-! ### Regular configurations -/

/-- Let `ω` be regular with `S` in its infinite cluster, and let `u` solve `-Δ u = f` on the
infinite cluster and tend to zero at infinity. If the annulus `k < K` fails, then `ω` lies in the
event of the annulus `k`. -/
theorem mem_layerEvent_of_layerFails {γ : ℝ} {D k : ℕ} {ω : Config d}
    (hreg : ω ∉ P.irregular γ D) (hk : k < numLayers D)
    (hS : (P.S : Set (Site d)) ⊆ infiniteCluster ω) {u : Site d → ℝ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hfail : LayerFails ω P.z D k u) : ω ∈ P.layerEvent γ D k := by
  have hreg' : ω ∈ P.good ∧ ∀ k < numLayers D, P.LayerInputs γ D k ω := not_not.1 hreg
  exact ⟨ω, fun _ _ => rfl, hreg'.1, hreg'.2 k hk, hS, u, hu, hu0, hfail⟩

/-- A regular configuration with `S` in its infinite cluster in which every annulus fails lies in
the events of all annuli. -/
theorem mem_biInter_layerEvent {γ : ℝ} {D : ℕ} {ω : Config d} (hreg : ω ∉ P.irregular γ D)
    (hS : (P.S : Set (Site d)) ⊆ infiniteCluster ω) {u : Site d → ℝ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hfail : ∀ k < numLayers D, LayerFails ω P.z D k u) :
    ω ∈ ⋂ k ∈ Finset.range (numLayers D), P.layerEvent γ D k := by
  simp only [Set.mem_iInter, Finset.mem_range]
  exact fun k hk => P.mem_layerEvent_of_layerFails hreg hk hS hu hu0 (hfail k hk)

/-! ### The bound outside the cube -/

/-- **The solution is almost harmonic outside the cube.** Let `ω` be compatible with the
conditioning in the annulus `k`, with `D ≥ 2`, `3 < s` and `S ⊆ Q_{a_k}(z)`, and let `w` solve
`-Δ w = f` on `V ∩ Q_{b_k}(z)` with zero values outside. Then
`A = max_{V ∩ (Q_{b_k}(z) ∖ Q_{r_k}(z))} |w| > 0` and `|Δ w| ≤ 8 d D^{-J} A` outside
`Q_{b_k}(z)`. -/
theorem IsLayerCompletion.flux {P : PassData d} {γ : ℝ} {D k : ℕ} {ω : Config d}
    (h : P.IsLayerCompletion γ D k ω) (hD : 2 ≤ D) (hs : 3 < layerStep D)
    (hSa : ∀ x ∈ P.S, x ∈ latticeCube P.z (layerLo D k)) :
    0 < annulusMax ω P.z (layerMid D k) (layerHi D k)
        (killedPotential ω (cubeSites ω P.z (layerHi D k)) P.f) ∧
      ∀ x, x ∉ latticeCube P.z (layerHi D k) →
        |laplacian ω (killedPotential ω (cubeSites ω P.z (layerHi D k)) P.f) x| ≤
          8 * d * ((D : ℝ) ^ passExponent d)⁻¹ * annulusMax ω P.z (layerMid D k) (layerHi D k)
            (killedPotential ω (cubeSites ω P.z (layerHi D k)) P.f) := by
  obtain ⟨-, -, -, u, hu, hu0, hfail⟩ := h
  have hf : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube P.z (layerMid D k) → P.f x = 0 :=
    fun x _ hx => P.f_eq_zero x fun hxS =>
      hx (latticeCube_mono (layerLo_lt_layerMid hs k).le (hSa x hxS))
  obtain ⟨-, -, hA, hflux⟩ := flux_small_of_fail_pow hu hu0 hf (layerMid_lt_layerHi hs k)
    (by exact_mod_cast hD) (one_le_passExponent d) hfail
  exact ⟨hA, hflux⟩

end PassData

end SandpileBall
