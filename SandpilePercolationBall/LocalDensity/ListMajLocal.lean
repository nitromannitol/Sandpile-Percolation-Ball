import SandpilePercolationBall.LocalDensity.ListCatchDefs
import SandpilePercolationBall.LocalDensity.MajorantFourier
import SandpilePercolationBall.LocalDensity.AnnealedProductLocal
import SandpilePercolationBall.LocalDensity.InterfacePairing

/-!
# Locality of the majorants on the completions of a reveal

Section 7 of the source (S2 of the blueprint). Let `ω` agree with `ω₀` on the labelled graph of
`Q_{R_loc}(z)`. The phase `r_z = t τ_z - (H + b · Φ)` of `ω` restricted to `S_z`, with `τ_z` the
local torsion function, `H` the tangent solution and `Φ` a coordinate lift of `ω`, satisfies
`L r_z = t - t - 0 = 0` near `z`, so it lies in the local group `𝒯_z` of `ω₀`; the characters of
the frequencies on `S_z` are the characters `e(⟨g, r_z⟩)`; and the test events of `ω` and `ω₀` at
`z` coincide.

## Main statements

* `listChar_eq_mFourier`: characters of frequencies supported on `S` as characters of the torus.
* `sameLabeledGraph_overwrite`: completions of a reveal far from `Q` agree with `ω₀` on `Q`.
* `listPhase_mem_torusAnnihilator`: the phase of a centre lies in the local group.
* `mem_testEvent_of_sameLabeledGraph`, `localTorsion_eq_of_sameLabeledGraph`: locality of the
  test events and of the local torsion functions.
* `majorant_add_const`: the majorant is invariant under constant shifts on the local group.
-/

open MeasureTheory Complex Finset UnitAddTorus
open scoped Real RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The character of a frequency `g` supported on `S ⊆ Q` is the character `e(⟨g, r⟩)` of the
torus on `S`, at the phase `r = θ - (H + b · Ψ ω)`. -/
theorem listChar_eq_mFourier (Ψ : Config d → Site d → Space d) (X₀ : Space d) (ρ : ℝ)
    (P : Space d → ℝ) (t R : ℝ) {Q S : Finset (Site d)} (hSQ : S ⊆ Q) (θ : Site d → ℝ)
    (b : Space d) {g : Site d → ℤ} (hg : ∀ x, g x ≠ 0 → x ∈ S) (ω : Config d) :
    listChar Ψ X₀ ρ P t R Q θ b g ω = mFourier (fun x : S => g x)
      (fun x : S => ((θ x - (tangentSolution ω X₀ ρ P t R x + ⟪b, Ψ ω x⟫) : ℝ) :
        UnitAddCircle)) := by
  have hsub : ∑ s ∈ Q, (g s : ℝ) * (θ s - (tangentSolution ω X₀ ρ P t R s + ⟪b, Ψ ω s⟫)) =
      ∑ s ∈ S, (g s : ℝ) * (θ s - (tangentSolution ω X₀ ρ P t R s + ⟪b, Ψ ω s⟫)) := by
    refine (Finset.sum_subset hSQ fun x _ hx => ?_).symm
    have : g x = 0 := by
      by_contra h
      exact hx (hg x h)
    simp [this]
  simp only [listChar, hsub, mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_sum]
  rw [← Finset.sum_coe_sort S]
  push_cast
  simp only [Finset.mul_sum, mul_assoc]

/-- A completion of a reveal agrees with `ω₀` on the labelled graph of `Q` when no bit has both
endpoints in `Q` and the infinite cluster is unchanged. -/
theorem sameLabeledGraph_overwrite {Q : Set (Site d)} {ω₀ : Config d} {S : Finset (Bond d)}
    (x : S → Bool) (hS : ∀ e ∈ S, e.1 ∈ Q → e.1 + unitVec e.2 ∉ Q)
    (hV : infiniteCluster (overwrite ω₀ S x) = infiniteCluster ω₀) :
    SameLabeledGraph Q (overwrite ω₀ S x) ω₀ := by
  refine ⟨fun b h1 h2 => ?_, fun y _ => by rw [hV]⟩
  exact overwrite_apply_of_notMem x fun hb => hS b hb h1 h2

/-- The local torsion functions agree when the labelled graphs agree on
`Q_{4 d (A + 2) m + 1}(z)`. -/
theorem localTorsion_eq_of_sameLabeledGraph {ω ω' : Config d} {z : Site d} {m A R : ℕ}
    (h : SameLabeledGraph (latticeCube z R) ω ω') (hR : torsionRadius d A * m + 1 ≤ R) :
    localTorsion ω A m z = localTorsion ω' A m z := by
  have := h.torsion_clusterBall_eq (m := torsionRadius d A * m) hR
  push_cast at this
  exact this

/-- The test events agree when the labelled graphs agree on `Q_{m+2}(z)`. -/
theorem mem_testEvent_of_sameLabeledGraph {ω ω' : Config d} {z : Site d} {m R : ℕ}
    (h : SameLabeledGraph (latticeCube z R) ω ω') (hR : m + 2 ≤ R) {lam η : ℝ}
    {u : Site d → UnitAddCircle}
    (hu : (fun x : cubeSites ω z (m + 1) => u x) ∈ testEvent ω z m lam η) :
    (fun x : cubeSites ω' z (m + 1) => u x) ∈ testEvent ω' z m lam η := by
  have hS := h.cubeSites_eq (n := m + 1) (by omega)
  have hext : ∀ T : Finset (Site d), extendPhase (fun x : T => u x) =
      fun y => if y ∈ T then u y else 0 := by
    intro T
    funext y
    by_cases hy : y ∈ T
    · rw [extendPhase_of_mem _ hy]
      simp only [hy, ↓reduceIte]
    · rw [extendPhase_of_notMem _ hy]
      simp only [hy, ↓reduceIte]
  obtain ⟨x, hx, hlt⟩ := hu
  refine ⟨x, by rwa [← h.clusterBall_eq (by omega)], ?_⟩
  rw [← h.torsion_clusterBall_eq (by omega), ← h.phasePotential_clusterBall_eq (by omega),
    hext, ← hS]
  rwa [hext] at hlt

/-- The sites of `V ∩ Q_{A m}(z)` lie in the cluster ball of radius `C_A m`, `C_A = 4 d (A + 2)`. -/
private theorem mem_clusterBall_of_mem_latticeCube (hd : 0 < d) {ω : Config d} {z x : Site d}
    {m A : ℕ} (hm : 1 ≤ m) (hx : x ∈ latticeCube z (A * m)) (hV : x ∈ infiniteCluster ω) :
    x ∈ clusterBall ω z ((torsionRadius d A : ℝ) * m) := by
  refine mem_clusterBall.2 ⟨hV, ?_⟩
  have h1 := dist_toEuclidean_le_of_mem_latticeCube hx
  have h2 : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
    exact_mod_cast Nat.le_self_pow (by norm_num) d
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have h3 : Real.sqrt d * ((A * m : ℕ) : ℝ) ≤ d * (A * m) := by
    push_cast
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  refine (h1.trans h3).trans_lt ?_
  simp only [torsionRadius]
  push_cast
  nlinarith [mul_nonneg hA (zero_le_one.trans hm'),
    mul_pos (zero_lt_one.trans_le hd') (zero_lt_one.trans_le hm')]

/-- **The phase of a centre lies in the local group.** Let `ω` agree with `ω₀` on the labelled
graph of `Q_R(z)`, `R ≥ (4 d (A + 2) + A + 2) m + 2`, let `Φ` be a coordinate lift of `ω`, and let
the sites of `V ∩ Q_{A m}(z)` lie in the ball of the tangent solution `H` of `ω`. Then
`t τ_z - (H + b · Φ)`, restricted to `S_z`, lies in the local group `𝒯_z` of `ω₀`. -/
theorem listPhase_mem_torusAnnihilator (hd : 0 < d) {ω ω₀ : Config d} {z : Site d} {m A R : ℕ}
    (hm : 1 ≤ m) (hloc : SameLabeledGraph (latticeCube z R) ω ω₀)
    (hR : (torsionRadius d A + A + 2) * m + 2 ≤ R) {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω 0 Φ) {X₀ : Space d} {ρ : ℝ} {P : Space d → ℝ} {t R' : ℝ}
    (hball : ∀ x ∈ latticeCube z (A * m), x ∈ infiniteCluster ω₀ →
      x ∈ clusterBallAt ω (R' • X₀) (R' * ρ)) (b : Space d) :
    (fun x : cubeSites ω₀ z (m + 1) => ((t * localTorsion ω₀ A m z x -
      (tangentSolution ω X₀ ρ P t R' x + ⟪b, Φ x⟫) : ℝ) : UnitAddCircle)) ∈
        torusAnnihilator (localLattice ω₀ z m A) := by
  have hR1 : torsionRadius d A * m + 1 ≤ R := by
    have : (torsionRadius d A + A + 2) * m = torsionRadius d A * m + A * m + 2 * m := by ring
    omega
  have hR2 : A * m + 1 ≤ R := by
    have : (torsionRadius d A + A + 2) * m = torsionRadius d A * m + A * m + 2 * m := by ring
    omega
  have hτ := localTorsion_eq_of_sameLabeledGraph hloc.symm hR1
  refine coe_mem_torusAnnihilator_of_laplacian_eq_zero
    (u := fun y => t * localTorsion ω₀ A m z y - (tangentSolution ω X₀ ρ P t R' y + ⟪b, Φ y⟫))
    fun x hx hx₀ => ?_
  have hxV : x ∈ infiniteCluster ω := (hloc.2 x (latticeCube_mono (by omega) hx)).2 hx₀
  have hxB : x ∈ clusterBall ω z ((torsionRadius d A : ℝ) * m) :=
    mem_clusterBall_of_mem_latticeCube hd hm hx hxV
  have hHx : laplacian ω (tangentSolution ω X₀ ρ P t R') x = t :=
    laplacian_dirichletSolution (clusterBallAt_subset ω _ _) _ _ (hball x hx hx₀)
  have hTx : laplacian ω (localTorsion ω A m z) x = 1 :=
    laplacian_torsion (fun y hy => (mem_clusterBall.1 hy).1) hxB
  have hΦx : laplacian ω Φ x = 0 := hΦ.laplacian_eq_zero x hxV
  have hIx : laplacian ω (fun y => ⟪b, Φ y⟫) x = 0 := by
    have := map_laplacian (innerSL ℝ b) ω Φ x
    simp only [innerSL_apply_apply, hΦx, inner_zero_right] at this
    exact this.symm
  have hSm : laplacian ω (fun y => t * localTorsion ω A m z y) x = t := by
    have := laplacian_smul_apply ω t (localTorsion ω A m z) x
    simpa only [smul_eq_mul, hTx, mul_one] using this
  rw [laplacian_congr_config _ (fun i => hloc.symm.eq_and_eq hR2 hx i), hτ,
    laplacian_sub_apply ω (fun y => t * localTorsion ω A m z y)
      (fun y => tangentSolution ω X₀ ρ P t R' y + ⟪b, Φ y⟫) x,
    laplacian_add_apply ω (tangentSolution ω X₀ ρ P t R') (fun y => ⟪b, Φ y⟫) x,
    hSm, hHx, hIx]
  ring

/-- **Constant shifts.** On the local group, the majorant is invariant under constant shifts. -/
theorem majorant_add_const {ω : Config d} {z : Site d} {m A N : ℕ} {lam η : ℝ}
    {r : cubeSites ω z (m + 1) → UnitAddCircle} (hr : r ∈ torusAnnihilator (localLattice ω z m A))
    (c : ℝ) :
    majorant ω z m A N lam η (r + fun _ => (c : UnitAddCircle)) = majorant ω z m A N lam η r := by
  have hr' : r + (fun _ => (c : UnitAddCircle)) ∈ torusAnnihilator (localLattice ω z m A) :=
    AddSubgroup.add_mem _ hr (const_mem_torusAnnihilator_localLattice z m A c)
  have h1 := majorant_eq_trigPoly (N := N) (lam := lam) (η := η) hr'
  have h2 := majorant_eq_trigPoly (N := N) (lam := lam) (η := η) hr
  have h3 : ∀ g ∈ majorantFreq ω z m A N,
      mFourier g (r + fun _ => (c : UnitAddCircle)) = mFourier g r := by
    intro g hg
    rw [mFourier_add_apply, mFourier_const_apply, (mem_majorantFreq.1 hg).2.1]
    simp
  rw [Finset.sum_congr rfl fun g hg => by rw [h3 g hg]] at h1
  exact_mod_cast h1.trans h2.symm

end SandpileBall
