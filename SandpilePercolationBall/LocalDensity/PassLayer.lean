import SandpilePercolationBall.Green.Shells
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Annuli between the radii `D` and `2 D`

Fix a scale `D` and cut the radii from `D` to `2 D` into `K = ⌈log D⌉` annuli `(a_k, b_k]`,
`k < K`, called layers in the names. With the step `s = ⌊D / K⌋`,

  `a_k = D + k s`,   `b_k = a_k + s - 2`,   `r_k = ⌊(a_k + b_k) / 2⌋`.

With `J = 100 (d + 1)` and `M(t) = sup_{V ∖ Q_t(z)} |u|`, the annulus `k` *fails* when
`M(b_k) < D^{-J} M(r_k)`. The files that follow show that, with high probability, some annulus does
not fail: there the maximum outside cubes decays at most polynomially.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### The annuli -/

/-- The exponent `J = 100 (d + 1)` in `LayerFails`. -/
def passExponent (d : ℕ) : ℕ := 100 * (d + 1)

/-- The number `K = ⌈log D⌉` of annuli between the radii `D` and `2 D`. -/
noncomputable def numLayers (D : ℕ) : ℕ := ⌈Real.log D⌉₊

/-- The step `s = ⌊D / K⌋` between the inner radii of consecutive annuli. -/
noncomputable def layerStep (D : ℕ) : ℕ := D / numLayers D

/-- The inner radius `a_k = D + k s` of the annulus `k`. -/
noncomputable def layerLo (D k : ℕ) : ℕ := D + k * layerStep D

/-- The outer radius `b_k = a_k + s - 2` of the annulus `k`. -/
noncomputable def layerHi (D k : ℕ) : ℕ := layerLo D k + layerStep D - 2

/-- The middle radius `r_k = ⌊(a_k + b_k) / 2⌋` of the annulus `k`. -/
noncomputable def layerMid (D k : ℕ) : ℕ := (layerLo D k + layerHi D k) / 2

/-- The annulus `k` *fails* when `M(b_k) < D^{-J} M(r_k)`, where `M(t) = sup_{V ∖ Q_t(z)} |u|` and
`J = 100 (d + 1)`. -/
def LayerFails (ω : Config d) (z : Site d) (D k : ℕ) (u : Site d → ℝ) : Prop :=
  exteriorSup ω z (layerHi D k) u <
    ((D : ℝ) ^ passExponent d)⁻¹ * exteriorSup ω z (layerMid D k) u

theorem one_le_passExponent (d : ℕ) : 1 ≤ passExponent d := by
  unfold passExponent
  omega

theorem four_mul_add_four_le_passExponent (d : ℕ) : 4 * d + 4 ≤ passExponent d := by
  unfold passExponent
  omega

/-! ### Bookkeeping -/

section Bookkeeping

variable {D j k : ℕ}

theorem le_layerLo (D k : ℕ) : D ≤ layerLo D k := Nat.le_add_right D _

theorem layerHi_sub_layerLo (D k : ℕ) : layerHi D k - layerLo D k = layerStep D - 2 := by
  unfold layerHi
  omega

/-- Consecutive annuli are separated by the two unused radii `b_k + 1` and `b_k + 2`. -/
theorem layerLo_succ (hs : 2 ≤ layerStep D) (k : ℕ) : layerLo D (k + 1) = layerHi D k + 2 := by
  unfold layerHi layerLo
  rw [add_mul, one_mul]
  omega

theorem layerLo_mono (hjk : j ≤ k) : layerLo D j ≤ layerLo D k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hjk) D

/-- An earlier annulus ends at least two radii before a later one begins. -/
theorem layerHi_add_two_le_layerLo (hs : 2 ≤ layerStep D) (hjk : j < k) :
    layerHi D j + 2 ≤ layerLo D k := by
  rw [← layerLo_succ hs]
  exact layerLo_mono hjk

/-- **Nesting.** `Q_{b_j + 2}(z) ⊆ Q_{a_k}(z)` for `j < k`; for `k = j + 1` this is the equality
`a_{j+1} = b_j + 2`. -/
theorem latticeCube_layerHi_add_two_subset (hs : 2 ≤ layerStep D) (hjk : j < k) (z : Site d) :
    latticeCube z (layerHi D j + 2) ⊆ latticeCube z (layerLo D k) :=
  latticeCube_mono (layerHi_add_two_le_layerLo hs hjk)

theorem layerLo_lt_layerMid (hs : 3 < layerStep D) (k : ℕ) : layerLo D k < layerMid D k := by
  unfold layerMid layerHi
  omega

theorem layerMid_lt_layerHi (hs : 3 < layerStep D) (k : ℕ) : layerMid D k < layerHi D k := by
  unfold layerMid layerHi
  omega

theorem layerMid_le_layerHi (hs : 2 ≤ layerStep D) (k : ℕ) : layerMid D k ≤ layerHi D k := by
  unfold layerMid layerHi
  omega

/-- The annuli end before the radius `2 D`: `b_k ≤ 2 D` for `k < K`. -/
theorem layerHi_le_two_mul (hk : k < numLayers D) : layerHi D k ≤ 2 * D := by
  have h₁ : numLayers D * layerStep D ≤ D := by
    rw [mul_comm]
    exact Nat.div_mul_le_self D _
  have h₂ : (k + 1) * layerStep D ≤ numLayers D * layerStep D := Nat.mul_le_mul_right _ hk
  unfold layerHi layerLo
  rw [add_mul, one_mul] at h₂
  omega

/-- There are at least `log D` annuli. -/
theorem log_le_numLayers (D : ℕ) : Real.log D ≤ numLayers D := Nat.le_ceil _

end Bookkeeping

end SandpileBall
