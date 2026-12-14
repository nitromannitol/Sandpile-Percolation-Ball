import SandpilePercolationBall.LocalDensity.PassLayer
import SandpilePercolationBall.LocalDensity.FluxChoices
import SandpilePercolationBall.Percolation.LayerSwitchingIterate

/-!
# The finite event of a failing layer

Section 6 of the proof, the finite event used for `(pass)`. Fix a center `z`, a scale `D`, and a
charge `f` carried by a finite set `S` of poles, and cut the radii from `D` to `2 D` into the
layers `(a_k, b_k]` with middle radii `r_k` (`PassLayer.lean`).

*Completions.* A configuration `ω'` is a *completion* for the layer `k` when it is regular (it
lies in a prescribed set of good configurations), it supplies the inputs of the selection of
choices in the first half-layer `Q_{r_k}(z) ∖ Q_{a_k}(z)` (a normalized Green function with
`(dg)`, connectivity thresholds on the shell at radius `a_k + ⌊(b_k - a_k) / 4⌋`, a lift
reproducing displacements, and bypasses of the open bonds with a large lift drop), its infinite
cluster contains the poles, and the layer `k` fails in `ω'` for a decaying solution of `L u = f`.
Bypasses are asked only of the open bonds with lift drop at least `t / (2 (2t + 3)^d)`,
`t = ⌈D^γ⌉`, the threshold guaranteed by the selection: dead ends attached to the cluster have
positive density and no bypass.

*The layer event.* The configuration `ω` lies in the layer event of the layer `k` when some
completion for the layer `k` agrees with `ω` on the bonds with initial site in `Q_{b_k + 1}(z)`;
these contain all bonds meeting `Q_{b_k}(z)`, the exits included. By construction the event only
depends on these finitely many bonds, so it is measurable, and it does not depend on the bonds
`S_l` switched in a later layer `l > k`, whose initial sites lie outside `Q_{a_l}(z)` and
`a_l ≥ b_k + 2`.

*Deterministic inclusion.* If `ω` is regular and supplies the inputs for every layer, its
infinite cluster contains the poles, and every layer fails, then `ω` is its own completion and
lies in every layer event.

*The flux bound.* A completion has the property `(flux)` of the source: with `w` the killed
solution of `L w = f` on `V ∩ Q_{b_k}(z)` and `A = max_{V ∩ (Q_{b_k}(z) ∖ Q_{r_k}(z))} |w|`,
`A > 0` and `|L w| ≤ 8 d D^{-J} A` outside `Q_{b_k}(z)` (`flux_small_of_fail_pow`).

## Main definitions

* `PassData d`: the center, charge, poles, good configurations, lift and bypass parameters.
* `LayerInputs P γ D k ω`: the inputs of the selection of choices in the layer `k`.
* `IsLayerCompletion P γ D k ω`: `ω` is a completion for the layer `k`.
* `layerEvent P γ D k`: the layer event.
* `layerBits z D k`: the bonds with initial site in `Q_{r_k}(z) ∖ Q_{a_k}(z)`, switched in the
  layer `k`.
* `irregular P γ D`: the configurations that are not good or miss an input in some layer.

## Main statements

* `dependsOn_layerEvent`, `measurableSet_layerEvent`: locality and measurability.
* `dependsOn_layerEvent_compl_layerBits`: an earlier layer event ignores the bits of a later
  layer.
* `mem_layerEvent_of_layerFails`: the deterministic inclusion.
* `IsLayerCompletion.flux`: the flux bound of a completion.
-/

open Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-- The data of the layer argument: a center `z`, a charge `f` carried by a finite set `S` of
poles with total charge zero, a set of good configurations, a lift `Φ_ω : ℤ^d → ℝ^d` for each
configuration, the constants `a` and `C` of the Green function and of `(dg)`, and the radius and
length of the bypasses. -/
structure PassData (d : ℕ) where
  /-- The center of the layers. -/
  z : Site d
  /-- The charge. -/
  f : Site d → ℝ
  /-- The poles carrying the charge. -/
  S : Finset (Site d)
  /-- The good configurations. -/
  good : Set (Config d)
  /-- The lift of each configuration. -/
  Φ : Config d → Site d → Space d
  /-- The constant of the normalized Green function. -/
  a : ℝ
  /-- The constant of `(dg)`. -/
  C : ℝ
  /-- The radius of the bypasses. -/
  ρB : ℕ
  /-- The length of the bypasses. -/
  ℓB : ℕ
  /-- The charge vanishes off the poles. -/
  f_eq_zero : ∀ x, x ∉ S → f x = 0
  /-- The charge is neutral. -/
  neutral : ∑ x ∈ S, f x = 0

namespace PassData

variable (P : PassData d)

/-- The inputs of the selection of choices in the layer `k` for the configuration `ω`, at scale
`D` with displacement exponent `γ`:
* a normalized Green function satisfying `(dg)`;
* a bound `T(c) ≤ P_t` on the connectivity thresholds at the sites `c` of the lattice shell at
  radius `a_k + ⌊(b_k - a_k) / 4⌋`, eventually pre-good cubes there, and `16 (P_t + 1) ≤ b_k - a_k`;
* a lift reproducing the displacements between sites of the infinite cluster in the half-layer
  `Q_{r_k}(z) ∖ Q_{a_k}(z)` up to a relative error `ε ≤ 1/4` and an additive error
  `E ≤ ⌈D^γ⌉ / 8`;
* for every open bond `j = (v, i)` with `v` in the infinite cluster and in the half-layer and with
  lift drop `‖Φ_ω v - Φ_ω (v + eᵢ)‖ ≥ t / (2 (2t + 3)^d)`, `t = ⌈D^γ⌉`, after closing `j`, an
  open path of length at most `ℓ_B` from `v` to `v + eᵢ` inside `Q_{ρ_B}(v)`. -/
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

/-- A *completion* for the layer `k`: a good configuration supplying the inputs of the selection
of choices in the layer `k`, whose infinite cluster contains the poles, and in which the layer `k`
fails, `M(b_k) < D^{-J} M(r_k)`, for a solution `u` of `L u = f` on the infinite cluster tending
to zero at infinity. -/
def IsLayerCompletion (γ : ℝ) (D k : ℕ) (ω : Config d) : Prop :=
  ω ∈ P.good ∧ P.LayerInputs γ D k ω ∧ (P.S : Set (Site d)) ⊆ infiniteCluster ω ∧
    ∃ u : Site d → ℝ, (∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x) ∧
      Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0) ∧ LayerFails ω P.z D k u

/-- The *layer event* of the layer `k`: some completion for the layer `k` agrees with `ω` on the
bonds with initial site in `Q_{b_k + 1}(z)`, which contain the bonds meeting `Q_{b_k}(z)`. -/
def layerEvent (γ : ℝ) (D k : ℕ) : Set (Config d) :=
  {ω | ∃ ω', (∀ b ∈ bondsNear P.z ((layerHi D k + 1 : ℕ) : ℝ), ω' b = ω b) ∧
    P.IsLayerCompletion γ D k ω'}

/-- The *irregular* configurations at scale `D`: those which are not good or miss an input of the
selection of choices in some layer `k < K`. -/
def irregular (γ : ℝ) (D : ℕ) : Set (Config d) :=
  {ω | ¬ (ω ∈ P.good ∧ ∀ k < numLayers D, P.LayerInputs γ D k ω)}

/-! ### Locality and measurability -/

/-- **Locality.** The layer event of the layer `k` only depends on the bonds with initial site in
`Q_{b_k + 1}(z)`. -/
theorem dependsOn_layerEvent (γ : ℝ) (D k : ℕ) :
    DependsOn (· ∈ P.layerEvent γ D k) (bondsNear P.z ((layerHi D k + 1 : ℕ) : ℝ)) := by
  intro ω₁ ω₂ h
  refine propext (exists_congr fun ω' => and_congr_left fun _ => ?_)
  exact forall₂_congr fun b hb => by rw [h b hb]

/-- The layer event is an event. -/
theorem measurableSet_layerEvent (γ : ℝ) (D k : ℕ) : MeasurableSet (P.layerEvent γ D k) :=
  measurableSet_of_local (finite_bondsNear_natCast P.z (layerHi D k + 1)) fun _ _ h =>
    (P.dependsOn_layerEvent γ D k h).to_iff

end PassData

/-! ### The bits of a layer -/

open Classical in
/-- The bits `S_k` switched in the layer `k`: the bonds with initial site in the half-layer
`Q_{r_k}(z) ∖ Q_{a_k}(z)`. -/
noncomputable def layerBits (z : Site d) (D k : ℕ) : Finset (Bond d) :=
  (boxFinsetAt z (layerMid D k) ×ˢ univ).filter fun j => j.1 ∉ latticeCube z (layerLo D k)

theorem mem_layerBits {z : Site d} {D k : ℕ} {j : Bond d} :
    j ∈ layerBits z D k ↔
      j.1 ∈ latticeCube z (layerMid D k) ∧ j.1 ∉ latticeCube z (layerLo D k) := by
  classical
  simp only [layerBits, mem_filter, mem_product, mem_univ, and_true, mem_boxFinsetAt]
  rfl

/-- A bond with initial site in `Q_{r_k - m}(z) ∖ Q_{a_k + m}(z)` is a bit of the layer `k`. -/
theorem mem_layerBits_of_mem {z : Site d} {D k m : ℕ} {j : Bond d}
    (h₁ : j.1 ∈ latticeCube z (layerMid D k - m)) (h₂ : j.1 ∉ latticeCube z (layerLo D k + m)) :
    j ∈ layerBits z D k :=
  mem_layerBits.2 ⟨latticeCube_mono (Nat.sub_le _ _) h₁,
    fun h => h₂ (latticeCube_mono (Nat.le_add_right _ _) h)⟩

/-- The bits of the layer `k` have initial site in `Q_{b_k + 1}(z)`. -/
theorem mem_bondsNear_of_mem_layerBits {z : Site d} {D k : ℕ} (hs : 2 ≤ layerStep D)
    {j : Bond d} (hj : j ∈ layerBits z D k) : j ∈ bondsNear z ((layerHi D k + 1 : ℕ) : ℝ) :=
  mem_bondsNear_natCast_iff.2 (latticeCube_mono ((layerMid_le_layerHi hs k).trans
    (Nat.le_succ _)) (mem_layerBits.1 hj).1)

/-- The bits of a later layer `k > j` have initial site outside `Q_{b_j + 1}(z)`. -/
theorem notMem_bondsNear_of_mem_layerBits {z : Site d} {D j k : ℕ} (hs : 2 ≤ layerStep D)
    (hjk : j < k) {b : Bond d} (hb : b ∈ layerBits z D k) :
    b ∉ bondsNear z ((layerHi D j + 1 : ℕ) : ℝ) := fun h =>
  (mem_layerBits.1 hb).2 (latticeCube_mono (by have := layerHi_add_two_le_layerLo hs hjk; omega)
    (mem_bondsNear_natCast_iff.1 h))

namespace PassData

variable (P : PassData d)

/-- **An earlier layer ignores the bits of a later layer.** For `j < k`, the layer event of the
layer `j` does not depend on the bonds of `S_k`. -/
theorem dependsOn_layerEvent_compl_layerBits (γ : ℝ) {D j k : ℕ} (hs : 2 ≤ layerStep D)
    (hjk : j < k) :
    DependsOn (· ∈ P.layerEvent γ D j) (layerBits P.z D k : Set (Bond d))ᶜ := fun _ _ h =>
  P.dependsOn_layerEvent γ D j fun b hb =>
    h b fun hbS => notMem_bondsNear_of_mem_layerBits hs hjk (Finset.mem_coe.1 hbS) hb

/-! ### The deterministic inclusion -/

/-- **Deterministic inclusion.** Let `ω` be regular (`ω ∉ irregular P γ D`), with the poles in its
infinite cluster, and let `u` solve `L u = f` on the infinite cluster and tend to zero at
infinity. If the layer `k < K` fails, then `ω` lies in the layer event of the layer `k`, with
itself as completion. -/
theorem mem_layerEvent_of_layerFails {γ : ℝ} {D k : ℕ} {ω : Config d}
    (hreg : ω ∉ P.irregular γ D) (hk : k < numLayers D)
    (hS : (P.S : Set (Site d)) ⊆ infiniteCluster ω) {u : Site d → ℝ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hfail : LayerFails ω P.z D k u) : ω ∈ P.layerEvent γ D k := by
  have hreg' : ω ∈ P.good ∧ ∀ k < numLayers D, P.LayerInputs γ D k ω := not_not.1 hreg
  exact ⟨ω, fun _ _ => rfl, hreg'.1, hreg'.2 k hk, hS, u, hu, hu0, hfail⟩

/-- **All layers fail.** A regular configuration with the poles in its infinite cluster in which
every layer fails, for a decaying solution of `L u = f`, lies in every layer event. -/
theorem mem_biInter_layerEvent {γ : ℝ} {D : ℕ} {ω : Config d} (hreg : ω ∉ P.irregular γ D)
    (hS : (P.S : Set (Site d)) ⊆ infiniteCluster ω) {u : Site d → ℝ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = P.f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hfail : ∀ k < numLayers D, LayerFails ω P.z D k u) :
    ω ∈ ⋂ k ∈ Finset.range (numLayers D), P.layerEvent γ D k := by
  simp only [Set.mem_iInter, Finset.mem_range]
  exact fun k hk => P.mem_layerEvent_of_layerFails hreg hk hS hu hu0 (hfail k hk)

/-! ### The flux bound -/

/-- **The flux bound of a completion.** Let `ω` be a completion for the layer `k`, at a scale
`D ≥ 2` with `3 < s`, and let the poles lie in `Q_{a_k}(z)`. With `w` the killed solution of
`L w = f` on `V ∩ Q_{b_k}(z)` and `A = max_{V ∩ (Q_{b_k}(z) ∖ Q_{r_k}(z))} |w|`, `A > 0` and the
exterior Laplacian of `w` is at most `8 d D^{-J} A` outside `Q_{b_k}(z)`. -/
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
