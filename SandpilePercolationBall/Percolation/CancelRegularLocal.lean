import SandpilePercolationBall.LocalDensity.AnnealedProductProxy
import SandpilePercolationBall.LocalDensity.PassRegularLift
import SandpilePercolationBall.LocalDensity.PassRegularCube
import SandpilePercolationBall.Percolation.BondSupplyNondegenerate

/-!
# Local tests for the supply of bonds

Section 5 of the proof, "A supply of bonds": to include the supply of bonds in the regularity,
"test at a mesh site by paths to the exterior and the harmonic extension of the identity on
radius `D^{.02}` with all exits".

Fix a site `x`, a radius `n` and the proxy `ω̃` of `ω` at the cube `Q_{n+2}(x)` (equal to `ω` on
the bonds with both endpoints in the cube, open on all other bonds). The *local supply test* at
`x` (`localSupplyTest i U B n x`) asks that, in `ω̃`, the bond `(x, i)` is open, `x` lies in the
infinite cluster (that is, `x` is joined inside `Q_{n+2}(x)` to the boundary layer of the cube),
the bond has a bypass of length at most `B`, and the *local drop* across the bond lies in `U`.
The local drop (`localDrop`) is the vector of the increments across `(x, i)` of the local
extensions `H_l` of the coordinates from outside the component of `x` in `Q_n(x)`. The test only
depends on the bonds with base point in `Q_{n+2}(x)`.

*Comparison.* Let `x` have good scales beyond `T₀`, connectivity threshold at most `T₀`, and let
`n ≥ 4 T₀`. A site labelled at `Q_{n+2}(x)` is joined to a site outside `Q_{n+1}(x)`, hence lies in
`V` above the threshold. If `x ∈ V`, the proxy agrees with `ω` on the bonds with base point in
`Q_{n+1}(x)`, so the local extensions, the state of `(x, i)` and the bypasses of length
`B ≤ n + 2` are those of `ω`; and the pre-good cube `Q_n(x)` puts `V ∩ Q_{n/4}(x)` into the
component of `x`, so the drop of the coordinate lift differs from the local drop by at most
`d K T₀ n^{-1/8}` (`exists_abs_liftDrop_sub_bondDiff_localExtension_le`). Hence the local test
with the neighbourhood `B(ζ, ρ)` implies the actual supply event with `B(ζ, ρ + ε)`, and
conversely, where `ε` bounds the comparison error.

## Main definitions

* `localDrop ω x n i`: the drop of the local extensions of the coordinates across `(x, i)`.
* `localSupplyTest i U B n x`: the local supply test.

## Main statements

* `hasBypass_openOutside_iff`: bypasses are local.
* `dependsOn_localSupplyTest`, `measurableSet_localSupplyTest`: locality and measurability.
* `exists_norm_liftDrop_sub_localDrop_le`: the comparison.
* `supply_of_mem_localSupplyTest`, `mem_localSupplyTest_of_supply`: the two transfers.
* `mem_preimage_shiftConfig_supplyEvent`: the supply event at a site.
-/

open MeasureTheory Filter Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Bypasses are local -/

/-- An open walk of length `m` started at `x` stays in the cube `Q_m(x)`. -/
private lemma mem_latticeCube_of_mem_support_supplyWalk {ω : Config d} {x z w : Site d}
    (q : (openGraph ω).Walk x z) (hw : w ∈ q.support) : w ∈ latticeCube x q.length := by
  induction q with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ center_mem_latticeCube _ _
  | cons h q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact center_mem_latticeCube _ _
    · intro j
      have h₁ := ih hw j
      have h₂ := OpenAdj.abs_sub_apply_le h j
      rw [SimpleGraph.Walk.length_cons]
      rw [abs_le] at h₁ h₂ ⊢
      push_cast
      omega

/-- A bypass of length at most `B` only uses open bonds between sites of `Q_B(x)`. -/
private lemma hasBypass_of_openAdj_imp {ω₁ ω₂ : Config d} {x : Site d} {i : Fin d} {B : ℕ}
    (h : ∀ a ∈ latticeCube x B, ∀ b ∈ latticeCube x B, OpenAdj ω₁ a b → OpenAdj ω₂ a b)
    (hb : HasBypass ω₁ (x, i) B) : HasBypass ω₂ (x, i) B := by
  obtain ⟨q, hq, hlen⟩ := hb
  have hQ : ∀ z ∈ q.support, z ∈ latticeCube x B := fun z hz =>
    latticeCube_mono hlen (mem_latticeCube_of_mem_support_supplyWalk q hz)
  refine ⟨q.transfer (openGraph ω₂) fun s hs => ?_, by rwa [SimpleGraph.Walk.edges_transfer],
    by rwa [SimpleGraph.Walk.length_transfer]⟩
  induction s using Sym2.ind with
  | h a b =>
    exact h a (hQ a (q.fst_mem_support_of_mem_edges hs)) b
      (hQ b (q.snd_mem_support_of_mem_edges hs)) (q.edges_subset_edgeSet hs)

/-- **Bypasses are local.** For `B ≤ R`, the bond `(x, i)` has a bypass of length at most `B` in
the proxy at `Q_R(x)` if and only if it has one in `ω`. -/
theorem hasBypass_openOutside_iff {ω : Config d} {x : Site d} {i : Fin d} {B R : ℕ}
    (hBR : B ≤ R) :
    HasBypass (openOutside (latticeCube x R) ω) (x, i) B ↔ HasBypass ω (x, i) B := by
  have hG := openGraphIn_openOutside (latticeCube x R) ω
  have key : ∀ a ∈ latticeCube x B, ∀ b ∈ latticeCube x B,
      (OpenAdj (openOutside (latticeCube x R) ω) a b ↔ OpenAdj ω a b) := fun a ha b hb => by
    have ha' := latticeCube_mono hBR ha
    have hb' := latticeCube_mono hBR hb
    constructor
    · intro hab
      have h' : (openGraphIn (openOutside (latticeCube x R) ω) (latticeCube x R)).Adj a b :=
        ⟨hab, ha', hb'⟩
      rw [hG] at h'
      exact h'.1
    · intro hab
      have h' : (openGraphIn ω (latticeCube x R)).Adj a b := ⟨hab, ha', hb'⟩
      rw [← hG] at h'
      exact h'.1
  exact ⟨hasBypass_of_openAdj_imp fun a ha b hb => (key a ha b hb).1,
    hasBypass_of_openAdj_imp fun a ha b hb => (key a ha b hb).2⟩

/-! ### The local drop and the local test -/

/-- The *local drop* across the bond `(x, i)`: the vector of the increments
`H_l(x) - H_l(x + eᵢ)` of the local extensions `H_l` of the coordinates from outside the
component of `x` in `Q_n(x)`. -/
noncomputable def localDrop (ω : Config d) (x : Site d) (n : ℕ) (i : Fin d) : Space d :=
  WithLp.toLp 2 fun l => bondDiff (localExtension ω x n l) (x, i)

theorem localDrop_apply (ω : Config d) (x : Site d) (n : ℕ) (i l : Fin d) :
    localDrop ω x n i l = bondDiff (localExtension ω x n l) (x, i) := rfl

/-- **The local supply test** at `x` with radius `n`, orientation `i`, set `U` and bypass bound
`B`: in the proxy of `ω` at `Q_{n+2}(x)`, the bond `(x, i)` is open, `x` is in the infinite
cluster, the bond has a bypass of length at most `B`, and the local drop across it lies in
`U`. -/
def localSupplyTest (i : Fin d) (U : Set (Space d)) (B n : ℕ) (x : Site d) : Set (Config d) :=
  openOutside (latticeCube x (n + 2)) ⁻¹'
    {ω | ω (x, i) = true ∧ x ∈ infiniteCluster ω ∧ HasBypass ω (x, i) B ∧ localDrop ω x n i ∈ U}

variable {i : Fin d} {U U' : Set (Space d)} {B n : ℕ} {x : Site d}

/-- The local test is monotone in the set of drops. -/
theorem localSupplyTest_mono (h : U ⊆ U') :
    localSupplyTest i U B n x ⊆ localSupplyTest i U' B n x :=
  fun _ ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h h₄⟩

/-- **Locality.** The local test at `x` of radius `n` only depends on the bonds with base point in
`Q_{n+2}(x)`. -/
theorem dependsOn_localSupplyTest :
    DependsOn (· ∈ localSupplyTest i U B n x) (bondsNear x ((n + 2 : ℕ) : ℝ)) := fun ω ω' h => by
  simp only [localSupplyTest, Set.mem_preimage, dependsOn_openOutside x (n + 2) h]

/-- The failure of the local test only depends on the bonds with base point in `Q_{n+2}(x)`. -/
theorem dependsOn_compl_localSupplyTest :
    DependsOn (· ∈ (localSupplyTest i U B n x)ᶜ) (bondsNear x ((n + 2 : ℕ) : ℝ)) :=
  fun _ _ h => by simp only [Set.mem_compl_iff, dependsOn_localSupplyTest h]

/-- The local tests are events. -/
theorem measurableSet_localSupplyTest : MeasurableSet (localSupplyTest i U B n x) :=
  measurableSet_of_local (finite_bondsNear_natCast x (n + 2)) fun _ _ h =>
    (dependsOn_localSupplyTest h).to_iff

/-- The proxy at `Q_{n+2}(x)` agrees with `ω` on the bonds with base point in `Q_{n+1}(x)`. -/
theorem openOutside_eq_of_mem_bondsNear {ω : Config d} {b : Bond d}
    (hb : b ∈ bondsNear x ((n + 1 : ℕ) : ℝ)) : openOutside (latticeCube x (n + 2)) ω b = ω b := by
  have hb' := mem_bondsNear_natCast_iff.1 hb
  exact openOutside_of_mem (latticeCube_mono (by omega) hb')
    (add_unitVec_mem_latticeCube hb' b.2)

/-- The proxy at `Q_{n+2}(x)` has the state of `ω` at the bond `(x, i)`. -/
theorem openOutside_apply_self {ω : Config d} :
    openOutside (latticeCube x (n + 2)) ω (x, i) = ω (x, i) :=
  openOutside_eq_of_mem_bondsNear (mem_bondsNear_natCast_iff.2 (center_mem_latticeCube x _))

/-- On the infinite cluster, the local drop of the proxy at `Q_{n+2}(x)` is that of `ω`. -/
theorem localDrop_openOutside {ω : Config d} (hx : x ∈ infiniteCluster ω) :
    localDrop (openOutside (latticeCube x (n + 2)) ω) x n i = localDrop ω x n i := by
  have h : ∀ l, localExtension (openOutside (latticeCube x (n + 2)) ω) x n l =
      localExtension ω x n l := fun l =>
    localExtension_congr (mem_infiniteCluster_openOutside_of_mem hx) hx fun b hb =>
      openOutside_eq_of_mem_bondsNear hb
  simp only [localDrop, h]

/-! ### Comparison with the drop of the coordinate lift -/

/-- **Comparison of the local test with the supply.** In dimension `d ≥ 2`, with `a, θ > 0`,
there are `K ≥ 0` and `T₁ ≥ 2`, depending only on `d, a, θ, C₀, C_g`, with the following
property. Let `g` be a normalized Green function with `(dg)` beyond thresholds `T`, let `x` be a
site all of whose scales `s ≥ T₀ ≥ T₁` are good, with only finitely many cubes of center `x` not
pre-good and connectivity threshold `T(x) ≤ T₀`, and let `n ≥ 4 T₀`. Then a site `x` in the
infinite cluster of the proxy at `Q_{n+2}(x)` is in the infinite cluster `V`; and if `x ∈ V` and
the bond `(x, i)` is open, the drop of the coordinate lift across it differs from the local drop
by at most `d K T₀ n^{-1/8}`. -/
theorem exists_norm_liftDrop_sub_localDrop_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ K T₁ : ℝ, 0 ≤ K ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      (∀ᶠ N in atTop, IsPreGoodCube ω x N) → (connThreshold ω x : ℝ) ≤ T₀ →
      ∀ n : ℕ, 4 * T₀ ≤ n → ∀ i : Fin d,
        (x ∈ infiniteCluster (openOutside (latticeCube x (n + 2)) ω) →
          x ∈ infiniteCluster ω) ∧
        (x ∈ infiniteCluster ω → ω (x, i) = true →
          ‖liftDrop ω (x, i) - localDrop ω x n i‖ ≤
            d * (K * T₀ * (n : ℝ) ^ (-(1 / 8 : ℝ)))) := by
  obtain ⟨K, T₁, hK, hT₁, hcmp⟩ := exists_abs_liftDrop_sub_bondDiff_localExtension_le hd ha hθ C₀ Cg
  refine ⟨K, T₁, hK, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hfin hconn n hn i
  have hconn_n : connThreshold ω x ≤ n := by
    have h : (connThreshold ω x : ℝ) ≤ n := by linarith
    exact_mod_cast h
  refine ⟨fun hx => ?_, fun hx hxi => ?_⟩
  · -- a site labelled at `Q_{n+2}(x)` leaves `Q_{n+1}(x)`
    rw [mem_infiniteCluster_openOutside_iff] at hx
    obtain ⟨w, hxw, k, hk⟩ := hx
    refine mem_infiniteCluster_of_reachable_notMem_of_connThreshold_le hfin (by omega)
      (N := n + 1) (by omega) (fun k => by rw [sub_self, abs_zero, mul_zero]; positivity)
      (fun hw => ?_) (hxw.mono (openGraphIn_le_openGraph _ _))
    have h₁ := hw k
    push_cast at hk h₁
    linarith
  · -- the drop of the coordinate lift and the local drop
    have hy : x + unitVec i ∈ infiniteCluster ω :=
      mem_infiniteCluster_of_openAdj hx ⟨i, Or.inl ⟨rfl, hxi⟩⟩
    obtain ⟨Φ, hΦ, -⟩ := exists_isCoordinateLift hd ha hθ C₀ Cg hg hG hgood
    have hU : CoordinateLiftsUnique ω := fun _ _ _ _ h₁ h₂ =>
      exists_eq_add_of_isCoordinateLift hd ha hθ C₀ Cg hg hG hgood h₁.of_center h₂
    have hpre : IsPreGoodCube ω x n := isPreGoodCube_of_connThreshold_le hfin hconn_n
    have hreach : ∀ y ∈ infiniteCluster ω, y ∈ latticeCube x (n / 4) →
        y ∈ reachSites ω x n {x} := fun y hyV hyQ => hpre.mem_reachSites hx hyV hyQ
    rw [liftDrop_eq hU hΦ hx hy]
    refine (norm_le_sum_abs _).trans ?_
    calc ∑ l, |(Φ x - Φ (x + unitVec i) - localDrop ω x n i) l|
        ≤ ∑ _l : Fin d, K * T₀ * (n : ℝ) ^ (-(1 / 8 : ℝ)) := Finset.sum_le_sum fun l _ => by
          rw [PiLp.sub_apply, localDrop_apply]
          exact hcmp ω g T hg hG x T₀ hT₀ hgood hx n hn hreach x Φ hΦ i hy l
      _ = d * (K * T₀ * (n : ℝ) ^ (-(1 / 8 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **From the local test to the supply.** Let `B ≤ n + 2`, let membership in the infinite
cluster of the proxy at `Q_{n+2}(x)` imply membership in `V`, and let the drop of the coordinate
lift across `(x, i)` differ from the local drop by at most `ε` when `x ∈ V` and `(x, i)` is open.
If the local test with the ball `B(ζ, ρ)` passes, then `(x, i)` is open, `x ∈ V`, the bond has a
bypass of length at most `B`, and its drop lies in `B(ζ, ρ + ε)`. -/
theorem supply_of_mem_localSupplyTest {ω : Config d} {ζ : Space d} {ρ ε : ℝ} (hB : B ≤ n + 2)
    (hmem : x ∈ infiniteCluster (openOutside (latticeCube x (n + 2)) ω) → x ∈ infiniteCluster ω)
    (hdrop : x ∈ infiniteCluster ω → ω (x, i) = true →
      ‖liftDrop ω (x, i) - localDrop ω x n i‖ ≤ ε)
    (h : ω ∈ localSupplyTest i (ball ζ ρ) B n x) :
    ω (x, i) = true ∧ x ∈ infiniteCluster ω ∧ HasBypass ω (x, i) B ∧
      liftDrop ω (x, i) ∈ ball ζ (ρ + ε) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hx := hmem h₂
  rw [openOutside_apply_self] at h₁
  rw [hasBypass_openOutside_iff hB] at h₃
  rw [localDrop_openOutside hx] at h₄
  refine ⟨h₁, hx, h₃, ?_⟩
  have h₅ := hdrop hx h₁
  rw [mem_ball] at h₄ ⊢
  rw [← dist_eq_norm] at h₅
  linarith [dist_triangle (liftDrop ω (x, i)) (localDrop ω x n i) ζ]

/-- **From the supply to the local test.** Let `B ≤ n + 2` and let the drop of the coordinate
lift across `(x, i)` differ from the local drop by at most `ε` when `x ∈ V` and `(x, i)` is open.
If `(x, i)` is open, `x ∈ V`, the bond has a bypass of length at most `B` and its drop lies in
`B(ζ, ρ)`, then the local test with the ball `B(ζ, ρ + ε)` passes. -/
theorem mem_localSupplyTest_of_supply {ω : Config d} {ζ : Space d} {ρ ε : ℝ} (hB : B ≤ n + 2)
    (hdrop : x ∈ infiniteCluster ω → ω (x, i) = true →
      ‖liftDrop ω (x, i) - localDrop ω x n i‖ ≤ ε)
    (h₁ : ω (x, i) = true) (h₂ : x ∈ infiniteCluster ω) (h₃ : HasBypass ω (x, i) B)
    (h₄ : liftDrop ω (x, i) ∈ ball ζ ρ) : ω ∈ localSupplyTest i (ball ζ (ρ + ε)) B n x := by
  refine ⟨by rw [openOutside_apply_self]; exact h₁, mem_infiniteCluster_openOutside_of_mem h₂,
    (hasBypass_openOutside_iff hB).2 h₃, ?_⟩
  rw [localDrop_openOutside h₂, mem_ball]
  have h₅ := hdrop h₂ h₁
  rw [← dist_eq_norm, dist_comm] at h₅
  rw [mem_ball] at h₄
  linarith [dist_triangle (localDrop ω x n i) (liftDrop ω (x, i)) ζ]

/-- The supply event read at the site `x`: the bond `(x, i)` is open, `x ∈ V`, the bond has a
bypass of length at most `B`, and its drop lies in `U`. -/
theorem mem_preimage_shiftConfig_supplyEvent {ω : Config d} :
    ω ∈ shiftConfig x ⁻¹' supplyEvent i U B ↔
      ω (x, i) = true ∧ x ∈ infiniteCluster ω ∧ HasBypass ω (x, i) B ∧
        liftDrop ω (x, i) ∈ U := by
  simp only [Set.mem_preimage, supplyEvent, Set.mem_ofPred_eq, shiftConfig,
    mem_infiniteCluster_shiftConfig, hasBypass_shiftConfig, liftDrop_shiftConfig, zero_add]

end SandpileBall
