import SandpilePercolationBall.Green.Shells
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Layers between the radii `D` and `2 D`

Section 6 of the proof, the setting of `(pass)`. Fix a scale `D` and cut the radii from `D` to
`2 D` into `K = ⌈log D⌉` layers `(a_k, b_k]`, `k < K`, of equal integer widths, leaving two unused
layers of sites between consecutive layers. With the step `s = ⌊D / K⌋`,

  `a_k = D + k s`,   `b_k = a_k + s - 2`,   `r_k = ⌊(a_k + b_k) / 2⌋`,

so that `a_{k+1} = b_k + 2` and every layer has width `b_k - a_k = s - 2`. Since `K s ≤ D`, all
layers lie in `[D, 2 D]`. With `J = 100 (d + 1)` and `M(t) = sup_{V ∖ Q_t(z)} |u|`, the layer `k`
*fails* when `M(b_k) < D^{-J} M(r_k)`; the claim `(pass)` is that some layer does not fail.

## Main definitions

* `passExponent d`: the exponent `J = 100 (d + 1)`.
* `numLayers D`: the number `K = ⌈log D⌉` of layers.
* `layerStep D`: the step `s = ⌊D / K⌋`.
* `layerLo D k`, `layerHi D k`, `layerMid D k`: the radii `a_k`, `b_k` and `r_k`.
* `LayerFails ω z D k u`: the layer `k` fails, `M(b_k) < D^{-J} M(r_k)`.

## Main statements

* `layerLo_succ`, `layerHi_add_two_le_layerLo`, `latticeCube_layerHi_add_two_subset`: two unused
  layers of sites separate consecutive layers, and the cubes are nested.
* `layerHi_sub_layerLo`, `layerLo_lt_layerMid`, `layerMid_lt_layerHi`: widths and midpoints.
* `le_layerLo`, `layerHi_le_two_mul`: the layers lie between the radii `D` and `2 D`.
* `log_le_numLayers`: there are at least `log D` layers.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### The layers -/

/-- The exponent `J = 100 (d + 1)` of the condition `(pass)`. -/
def passExponent (d : ℕ) : ℕ := 100 * (d + 1)

/-- The number `K = ⌈log D⌉` of layers between the radii `D` and `2 D`. -/
noncomputable def numLayers (D : ℕ) : ℕ := ⌈Real.log D⌉₊

/-- The step `s = ⌊D / K⌋` between the inner radii of consecutive layers. -/
noncomputable def layerStep (D : ℕ) : ℕ := D / numLayers D

/-- The inner radius `a_k = D + k s` of the layer `k`. -/
noncomputable def layerLo (D k : ℕ) : ℕ := D + k * layerStep D

/-- The outer radius `b_k = a_k + s - 2` of the layer `k`. -/
noncomputable def layerHi (D k : ℕ) : ℕ := layerLo D k + layerStep D - 2

/-- The middle radius `r_k = ⌊(a_k + b_k) / 2⌋` of the layer `k`. -/
noncomputable def layerMid (D k : ℕ) : ℕ := (layerLo D k + layerHi D k) / 2

/-- The layer `k` *fails* when `M(b_k) < D^{-J} M(r_k)`, where `M(t) = sup_{V ∖ Q_t(z)} |u|` and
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

/-- Consecutive layers are separated by the two unused radii `b_k + 1` and `b_k + 2`. -/
theorem layerLo_succ (hs : 2 ≤ layerStep D) (k : ℕ) : layerLo D (k + 1) = layerHi D k + 2 := by
  unfold layerHi layerLo
  rw [add_mul, one_mul]
  omega

theorem layerLo_mono (hjk : j ≤ k) : layerLo D j ≤ layerLo D k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hjk) D

/-- An earlier layer ends at least two radii before a later one begins. -/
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

/-- The layers end before the radius `2 D`: `b_k ≤ 2 D` for `k < K`. -/
theorem layerHi_le_two_mul (hk : k < numLayers D) : layerHi D k ≤ 2 * D := by
  have h₁ : numLayers D * layerStep D ≤ D := by
    rw [mul_comm]
    exact Nat.div_mul_le_self D _
  have h₂ : (k + 1) * layerStep D ≤ numLayers D * layerStep D := Nat.mul_le_mul_right _ hk
  unfold layerHi layerLo
  rw [add_mul, one_mul] at h₂
  omega

/-- There are at least `log D` layers. -/
theorem log_le_numLayers (D : ℕ) : Real.log D ≤ numLayers D := Nat.le_ceil _

end Bookkeeping

end SandpileBall
