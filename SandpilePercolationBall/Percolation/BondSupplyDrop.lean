import SandpilePercolationBall.LocalDensity.StationaryThresholdShift

/-!
# The drop of the coordinate lift across a bond

Section 5 of the proof, "A supply of bonds". For a bond `e = (x, i)` with both endpoints in the
infinite cluster `V`, the *drop* of the coordinate lift `Φ` across `e` is
`ξ_e = Φ(x) - Φ(x + eᵢ) ∈ ℝ^d`. Coordinate lifts are unique up to an additive constant vector on
`V` (almost surely), so the drop does not depend on the choice of `Φ`.

We define the drop as a function of the configuration by reading it at the origin of the shifted
configuration: `originDrop ω i` is the drop across `(0, i)` of a coordinate lift chosen by
`Classical.choose` (or `0` if the endpoints of `(0, i)` are not both in `V`, or if there is no
coordinate lift), and `liftDrop ω (x, i) = originDrop (shiftConfig x ω) i`. With this choice the
drop is exactly translation covariant (`liftDrop_shiftConfig`), and on configurations for which
coordinate lifts are unique up to constants it is the drop of every coordinate lift
(`liftDrop_eq`).

## Main definitions

* `CoordinateLiftsUnique ω`: any two coordinate lifts, at any centers, differ by a constant
  vector on the infinite cluster.
* `originDrop ω i`, `liftDrop ω e`: the drop of the coordinate lift across a bond.

## Main results

* `liftDrop_shiftConfig`: translation covariance.
* `liftDrop_eq`: the drop is the drop of every coordinate lift.
* `IsCoordinateLift.add_const`, `IsCoordinateLift.congr`: a coordinate lift may be changed by a
  constant vector, and arbitrarily off the infinite cluster.
-/

open Asymptotics Filter

namespace SandpileBall

variable {d : ℕ}

/-- Any two coordinate lifts of `ω`, at arbitrary centers, differ by a constant vector on the
infinite cluster. -/
def CoordinateLiftsUnique (ω : Config d) : Prop :=
  ∀ (z z' : Site d) (Φ Ψ : Site d → Space d), IsCoordinateLift ω z Φ → IsCoordinateLift ω z' Ψ →
    ∃ c : Space d, ∀ x ∈ infiniteCluster ω, Ψ x = Φ x + c

open scoped Classical in
/-- The drop `Φ(0) - Φ(eᵢ)` across the bond `(0, i)` of a coordinate lift `Φ` chosen among the
coordinate lifts at the origin, when both endpoints lie in the infinite cluster and a coordinate
lift exists; `0` otherwise. -/
noncomputable def originDrop (ω : Config d) (i : Fin d) : Space d :=
  if h : (0 : Site d) ∈ infiniteCluster ω ∧ unitVec i ∈ infiniteCluster ω ∧
      ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ then
    h.2.2.choose 0 - h.2.2.choose (unitVec i)
  else 0

/-- The drop `ξ_e = Φ(x) - Φ(x + eᵢ)` of the coordinate lift across the bond `e = (x, i)`, read
at the origin of the configuration shifted by `x`. -/
noncomputable def liftDrop (ω : Config d) (e : Bond d) : Space d :=
  originDrop (shiftConfig e.1 ω) e.2

/-- **Translation covariance of the drop.** -/
theorem liftDrop_shiftConfig (v : Site d) (ω : Config d) (e : Bond d) :
    liftDrop (shiftConfig v ω) e = liftDrop ω (e.1 + v, e.2) := by
  simp only [liftDrop, shiftConfig_shiftConfig]

/-- At the origin, the drop is the drop of the coordinate lift centred at the origin. -/
theorem liftDrop_zero (ω : Config d) (i : Fin d) : liftDrop ω (0, i) = originDrop ω i := by
  have h : shiftConfig 0 ω = ω := funext fun b => by simp only [shiftConfig, add_zero]
  simp only [liftDrop, h]

/-- Outside the event that both endpoints of `(0, i)` lie in the infinite cluster, the drop at
the origin vanishes. -/
theorem originDrop_eq_zero {ω : Config d} {i : Fin d}
    (h : ¬ ((0 : Site d) ∈ infiniteCluster ω ∧ unitVec i ∈ infiniteCluster ω)) :
    originDrop ω i = 0 := by
  rw [originDrop]
  split_ifs with h'
  · exact absurd ⟨h'.1, h'.2.1⟩ h
  · rfl

/-! ### Changing a coordinate lift by constants and off the cluster -/

/-- A coordinate lift plus a constant vector is a coordinate lift. -/
theorem IsCoordinateLift.add_const {ω : Config d} {z : Site d} {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω z Φ) (c : Space d) : IsCoordinateLift ω z (fun x => Φ x + c) := by
  refine ⟨fun x hx => ?_, fun i => ?_⟩
  · rw [laplacian_add_apply, hΦ.laplacian_eq_zero x hx, laplacian_const, add_zero]
  · have hc : (fun s : ℝ => ballSup ω z s fun _ => c i) =o[atTop] fun s => s := by
      refine IsBigO.trans_isLittleO (g := fun _ : ℝ => (1 : ℝ)) ?_ (isLittleO_const_id_atTop 1)
      refine IsBigO.of_bound |c i| (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg ballSup_nonneg, norm_one, mul_one]
      exact ballSup_le (abs_nonneg _) fun _ _ => le_rfl
    refine IsBigO.trans_isLittleO ?_ ((hΦ.isLittleO i).add hc)
    refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg ballSup_nonneg,
      Real.norm_of_nonneg (add_nonneg ballSup_nonneg ballSup_nonneg), one_mul]
    have h₁ : (fun x => (Φ x + c) i - (toEuclidean x - toEuclidean z) i) =
        (fun x => Φ x i - (toEuclidean x - toEuclidean z) i) + fun _ => c i := by
      funext x
      simp only [PiLp.add_apply, Pi.add_apply]
      ring
    rw [h₁]
    exact ballSup_add_le

/-- A function agreeing with a coordinate lift on the infinite cluster is a coordinate lift. -/
theorem IsCoordinateLift.congr {ω : Config d} {z : Site d} {Φ Ψ : Site d → Space d}
    (hΦ : IsCoordinateLift ω z Φ) (h : ∀ x ∈ infiniteCluster ω, Ψ x = Φ x) :
    IsCoordinateLift ω z Ψ := by
  refine ⟨fun x hx => ?_, fun i => ?_⟩
  · rw [laplacian_congr (h x hx) fun y hy => h y (mem_infiniteCluster_of_openAdj hx hy)]
    exact hΦ.laplacian_eq_zero x hx
  · refine (hΦ.isLittleO i).congr_left fun s => ?_
    refine ballSup_eq_of_eqOn_infiniteCluster fun x hx => ?_
    simp only [h x hx]

/-! ### The drop is the drop of every coordinate lift -/

/-- **The drop does not depend on the choice of the lift.** If coordinate lifts of `ω` are
unique up to constants, then for every coordinate lift `Φ` (at any center) and every bond
`e = (x, i)` with both endpoints in the infinite cluster, `liftDrop ω e = Φ(x) - Φ(x + eᵢ)`. -/
theorem liftDrop_eq {ω : Config d} (hU : CoordinateLiftsUnique ω) {z : Site d}
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω z Φ) {e : Bond d}
    (hx : e.1 ∈ infiniteCluster ω) (hy : e.1 + unitVec e.2 ∈ infiniteCluster ω) :
    liftDrop ω e = Φ e.1 - Φ (e.1 + unitVec e.2) := by
  obtain ⟨x, i⟩ := e
  set ω₁ := shiftConfig x ω
  have h0 : (0 : Site d) ∈ infiniteCluster ω₁ := by
    rw [mem_infiniteCluster_shiftConfig, zero_add]
    exact hx
  have h1 : unitVec i ∈ infiniteCluster ω₁ := by
    rw [mem_infiniteCluster_shiftConfig, add_comm]
    exact hy
  have hex : ∃ Φ₁ : Site d → Space d, IsCoordinateLift ω₁ 0 Φ₁ :=
    ⟨fun y => Φ (y + x), isCoordinateLift_shiftConfig_iff.2 (by rw [zero_add]; exact hΦ.of_center)⟩
  have hdef : liftDrop ω (x, i) = hex.choose 0 - hex.choose (unitVec i) := by
    rw [liftDrop, originDrop]
    split_ifs with h'
    · rfl
    · exact absurd ⟨h0, h1, hex⟩ h'
  rw [hdef]
  set Φ₁ := hex.choose
  have hΨ : IsCoordinateLift ω (0 + x) fun y => Φ₁ (y - x) := by
    refine isCoordinateLift_shiftConfig_iff.1 ?_
    simpa only [add_sub_cancel_right] using hex.choose_spec
  obtain ⟨c, hc⟩ := hU z (0 + x) Φ (fun y => Φ₁ (y - x)) hΦ hΨ
  have e₀ := hc x hx
  have e₁ := hc (x + unitVec i) hy
  simp only [sub_self, add_sub_cancel_left] at e₀ e₁
  rw [e₀, e₁]
  abel

end SandpileBall
