import SandpilePercolationBall.LocalDensity.CutIdentity
import SandpilePercolationBall.LocalDensity.MassMoment
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A polynomially large drop near the cut

By `exists_le_mul_abs_sub_of_cutEdges`, if `|∑_{x ∈ A} f(x) φ(x)| ≥ L > 0`, then some open bond
`(x, y)` near the cut carries a drop with `L ≤ 2 N ℓ P |u(x) - u(y)|`, where `N` bounds the number
of cut edges, `ℓ` the lengths of the open paths joining the cut to a common site, and `P` the
drops of `φ`. Since `(log D)^k = o(D)`, polynomial bounds `N ≤ C D^j`, `ℓ ≤ C D^a (log D)^k` and
polylogarithmic bounds `P ≤ C (log D)^k` give a drop `|u(x) - u(y)| ≥ D^{-(j + a + 1)} L` for all
`D ≥ D₀(C, j, a, k)`. For `j = d - 1` and `a = 0` this is the drop `D^{-d} L`.

For the cut of `V ∩ Q_D(z)` with all paths inside a set `Q ⊆ Q_{2D}(z)`, the cut has at most
`2 d (2 D + 1)^d` edges and simple paths in `Q` have fewer than `(4 D + 1)^d` steps, so
`P ≤ C (log D)^k` gives a drop `|u(x) - u(y)| ≥ D^{-(2 d + 1)} L` for all `D ≥ D₀(d, C, k)`.

## Main statements

* `exists_mul_log_pow_le`: `B (log D)^k ≤ D` for all large `D`.
* `exists_div_pow_le_abs_sub_of_cutEdges`: the drop `D^{-(j + a + 1)} L` near the cut.
* `exists_div_pow_le_abs_sub_cubeSites`: the drop `D^{-(2 d + 1)} L` near the cut of a cube.
-/

open Filter

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- For all real `B` and natural `k`, `B (log D)^k ≤ D` for all large natural numbers `D`. -/
theorem exists_mul_log_pow_le (B : ℝ) (k : ℕ) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → B * Real.log D ^ k ≤ D := by
  have hB : 0 < |B| + 1 := by positivity
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := k)).bound (c := 1 / (|B| + 1)) (by positivity))
  refine ⟨⌈x₀⌉₊, fun D hD => ?_⟩
  have h₁ := hx₀ D ((Nat.le_ceil x₀).trans (by exact_mod_cast hD))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, Nat.abs_cast] at h₁
  calc B * Real.log D ^ k ≤ |B * Real.log D ^ k| := le_abs_self _
    _ = |B| * |Real.log D ^ k| := abs_mul _ _
    _ ≤ |B| * (1 / (|B| + 1) * D) := mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
    _ = |B| / (|B| + 1) * D := by ring
    _ ≤ 1 * D :=
        mul_le_mul_of_nonneg_right ((div_le_one hB).2 (by linarith)) (Nat.cast_nonneg D)
    _ = D := one_mul _

/-- From `L ≤ K |t|` with `0 < L`, `K ≤ R` and `0 < R`, we get `L / R ≤ |t|`. -/
theorem div_le_abs_of_le_mul_abs {L K R t : ℝ} (hR : 0 < R) (hK : K ≤ R) (h : L ≤ K * |t|) :
    L / R ≤ |t| := by
  rw [div_le_iff₀ hR]
  exact h.trans ((mul_le_mul_of_nonneg_right hK (abs_nonneg t)).trans_eq (mul_comm _ _))

/-- **A polynomially large drop near the cut.** Let `C` be real and `j, a, k` natural numbers.
For all large `D` the following holds. Let `L u = f` and `L φ = 0` on a finite set `A`, with `f`
neutral on `A`, and `|∑_{x ∈ A} f(x) φ(x)| ≥ L > 0`. Let `A` have at most `C D^j` cut edges, let
`Q` be a finite set and `x₀ ∈ Q` a site of the infinite cluster such that the initial site of
every cut edge is joined to `x₀` by an open path of length at most `ℓ ≤ C D^a (log D)^k` inside
`Q`, and let `|φ(x) - φ(y)| ≤ P ≤ C (log D)^k` across every open bond `(x, y)` with `x` in the
infinite cluster and in `Q`. Then some such bond carries a drop
`|u(x) - u(y)| ≥ D^{-(j + a + 1)} L`. -/
theorem exists_div_pow_le_abs_sub_of_cutEdges (C : ℝ) (j a k : ℕ) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (ω : Config d) (A : Finset (Site d)) (Q : Set (Site d))
      (f u φ : Site d → ℝ) (x₀ : Site d) (ℓ : ℕ) (L P : ℝ), Q.Finite →
      (∀ x ∈ A, laplacian ω u x = f x) → (∀ x ∈ A, laplacian ω φ x = 0) →
      ∑ x ∈ A, f x = 0 → 0 < L → L ≤ |∑ x ∈ A, f x * φ x| →
      ((cutEdges ω A).card : ℝ) ≤ C * (D : ℝ) ^ j →
      x₀ ∈ infiniteCluster ω → x₀ ∈ Q →
      (∀ e ∈ cutEdges ω A, ∃ p : (openGraphIn ω Q).Walk x₀ e.1, p.length ≤ ℓ) →
      (ℓ : ℝ) ≤ C * (D : ℝ) ^ a * Real.log D ^ k →
      (∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |φ x - φ y| ≤ P) →
      P ≤ C * Real.log D ^ k →
      ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ x ∈ Q ∧
        L / (D : ℝ) ^ (j + a + 1) ≤ |u x - u y| := by
  obtain ⟨D₀, hD₀⟩ := exists_mul_log_pow_le (2 * C ^ 3) (2 * k)
  refine ⟨max D₀ 1, fun D hD ω A Q f u φ x₀ ℓ L P hQ hu hφ hf hL hLS hN hx₀ hx₀Q hwalk hℓ hP
    hPC => ?_⟩
  obtain ⟨x, y, hxy, hxV, hxQ, h⟩ :=
    exists_le_mul_abs_sub_of_cutEdges hQ hu hφ hf hL hLS le_rfl hx₀ hx₀Q hwalk hP
  refine ⟨x, y, hxy, hxV, hxQ, ?_⟩
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast (le_max_right D₀ 1).trans hD
  have hDpos : (0 : ℝ) < (D : ℝ) ^ (j + a + 1) := pow_pos (by linarith) _
  refine div_le_abs_of_le_mul_abs hDpos ?_ h
  rcases le_total P 0 with hP₀ | hP₀
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hP₀).trans hDpos.le
  -- `2 N ℓ P ≤ 2 C³ (log D)^{2k} D^{j + a} ≤ D^{j + a + 1}`.
  have hNℓ : ((cutEdges ω A).card : ℝ) * ℓ ≤ C * (D : ℝ) ^ j * (C * (D : ℝ) ^ a *
      Real.log D ^ k) :=
    mul_le_mul hN hℓ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hN)
  have hNℓP : ((cutEdges ω A).card : ℝ) * ℓ * P ≤ C * (D : ℝ) ^ j * (C * (D : ℝ) ^ a *
      Real.log D ^ k) * (C * Real.log D ^ k) :=
    mul_le_mul hNℓ hPC hP₀ ((by positivity : (0 : ℝ) ≤ _ * ℓ).trans hNℓ)
  have hlog := mul_le_mul_of_nonneg_right (hD₀ D ((le_max_left D₀ 1).trans hD))
    (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ (j + a))
  calc 2 * ((cutEdges ω A).card : ℝ) * ℓ * P = 2 * (((cutEdges ω A).card : ℝ) * ℓ * P) := by
        ring
    _ ≤ 2 * (C * (D : ℝ) ^ j * (C * (D : ℝ) ^ a * Real.log D ^ k) * (C * Real.log D ^ k)) :=
        mul_le_mul_of_nonneg_left hNℓP zero_le_two
    _ = 2 * C ^ 3 * Real.log D ^ (2 * k) * (D : ℝ) ^ (j + a) := by ring
    _ ≤ D * (D : ℝ) ^ (j + a) := hlog
    _ = (D : ℝ) ^ (j + a + 1) := by ring

/-- A cube `Q_D(z)` with `D ≥ 1` has at most `2 d 3^d D^d` cut edges in the infinite cluster. -/
theorem card_cutEdges_cubeSites_le (ω : Config d) (z : Site d) {D : ℕ} (hD : 1 ≤ D) :
    ((cutEdges ω (cubeSites ω z D)).card : ℝ) ≤ 2 * d * 3 ^ d * (D : ℝ) ^ d := by
  have h₁ : ((cutEdges ω (cubeSites ω z D)).card : ℝ) ≤ 2 * d * (2 * D + 1 : ℝ) ^ d := by
    have := (card_cutEdges_le ω (cubeSites ω z D)).trans
      (Nat.mul_le_mul_left (2 * d) (card_cubeSites_le_pow ω z D))
    exact_mod_cast this
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  calc ((cutEdges ω (cubeSites ω z D)).card : ℝ) ≤ 2 * d * (2 * D + 1 : ℝ) ^ d := h₁
    _ ≤ 2 * d * (3 * D : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d)
          (by positivity)
    _ = 2 * d * 3 ^ d * (D : ℝ) ^ d := by ring

/-- A set of sites in `Q_R(z)` has at most `(2 R + 1)^d` elements. -/
theorem ncard_le_of_subset_latticeCube {Q : Set (Site d)} {z : Site d} {R : ℕ}
    (hQ : Q ⊆ latticeCube z R) : Q.ncard ≤ (2 * R + 1) ^ d := by
  have hsub : Q ⊆ (siteCubeAt z R : Set (Site d)) := fun x hx => by
    rw [Finset.mem_coe, mem_siteCubeAt]
    exact hQ hx
  calc Q.ncard ≤ (siteCubeAt z R : Set (Site d)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (2 * R + 1) ^ d := by rw [Set.ncard_coe_finset, card_siteCubeAt]

/-- **A polynomially large drop near the cut of a cube.** Let `C` be real and `k` natural. For
all large `D` the following holds. Let `V` be the infinite cluster, `L u = f` and `L φ = 0` on
`V ∩ Q_D(z)`, with `f` neutral on `V ∩ Q_D(z)`, and `|∑_{x ∈ V ∩ Q_D(z)} f(x) φ(x)| ≥ L > 0`. Let
`Q ⊆ Q_{2D}(z)` and `x₀ ∈ Q ∩ V` be such that the initial site of every cut edge of
`V ∩ Q_D(z)` is joined to `x₀` by open bonds inside `Q`, and let
`|φ(x) - φ(y)| ≤ P ≤ C (log D)^k` across every open bond `(x, y)` with `x ∈ V ∩ Q`. Then some such
bond carries a drop `|u(x) - u(y)| ≥ D^{-(2 d + 1)} L`. -/
theorem exists_div_pow_le_abs_sub_cubeSites (C : ℝ) (k : ℕ) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (ω : Config d) (z : Site d) (Q : Set (Site d))
      (f u φ : Site d → ℝ) (x₀ : Site d) (L P : ℝ), Q ⊆ latticeCube z (2 * D) →
      (∀ x ∈ cubeSites ω z D, laplacian ω u x = f x) →
      (∀ x ∈ cubeSites ω z D, laplacian ω φ x = 0) → ∑ x ∈ cubeSites ω z D, f x = 0 →
      0 < L → L ≤ |∑ x ∈ cubeSites ω z D, f x * φ x| →
      x₀ ∈ infiniteCluster ω → x₀ ∈ Q →
      (∀ e ∈ cutEdges ω (cubeSites ω z D), (openGraphIn ω Q).Reachable x₀ e.1) →
      (∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |φ x - φ y| ≤ P) →
      P ≤ C * Real.log D ^ k →
      ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ x ∈ Q ∧
        L / (D : ℝ) ^ (2 * d + 1) ≤ |u x - u y| := by
  obtain ⟨D₀, hD₀⟩ := exists_mul_log_pow_le (4 * d * 3 ^ d * 5 ^ d * C) k
  refine ⟨max D₀ 1, fun D hD ω z Q f u φ x₀ L P hQz hu hφ hf hL hLS hx₀ hx₀Q hreach hP
    hPC => ?_⟩
  have hD1 : 1 ≤ D := (le_max_right D₀ 1).trans hD
  have hQ : Q.Finite := (finite_latticeCube z (2 * D)).subset hQz
  obtain ⟨x, y, hxy, hxV, hxQ, h⟩ :=
    exists_le_mul_abs_sub_of_cutEdges_reachable hQ hu hφ hf hL hLS le_rfl hx₀ hx₀Q hreach hP
  refine ⟨x, y, hxy, hxV, hxQ, ?_⟩
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDpos : (0 : ℝ) < (D : ℝ) ^ (2 * d + 1) := pow_pos (by linarith) _
  refine div_le_abs_of_le_mul_abs hDpos ?_ h
  rcases le_total P 0 with hP₀ | hP₀
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hP₀).trans hDpos.le
  -- `N ≤ 2 d 3^d D^d`, `|Q| ≤ 5^d D^d` and `P ≤ C (log D)^k`.
  have hN := card_cutEdges_cubeSites_le ω z hD1
  have hℓ : (Q.ncard : ℝ) ≤ 5 ^ d * (D : ℝ) ^ d := by
    have h₁ : (Q.ncard : ℝ) ≤ (2 * (2 * D) + 1 : ℝ) ^ d := by
      exact_mod_cast ncard_le_of_subset_latticeCube hQz
    calc (Q.ncard : ℝ) ≤ (2 * (2 * D) + 1 : ℝ) ^ d := h₁
      _ ≤ (5 * D : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = 5 ^ d * (D : ℝ) ^ d := mul_pow _ _ _
  have hNℓ : ((cutEdges ω (cubeSites ω z D)).card : ℝ) * Q.ncard ≤
      2 * d * 3 ^ d * (D : ℝ) ^ d * (5 ^ d * (D : ℝ) ^ d) :=
    mul_le_mul hN hℓ (Nat.cast_nonneg _) (by positivity)
  have hNℓP : ((cutEdges ω (cubeSites ω z D)).card : ℝ) * Q.ncard * P ≤
      2 * d * 3 ^ d * (D : ℝ) ^ d * (5 ^ d * (D : ℝ) ^ d) * (C * Real.log D ^ k) :=
    mul_le_mul hNℓ hPC hP₀ (by positivity)
  have hlog := mul_le_mul_of_nonneg_right (hD₀ D ((le_max_left D₀ 1).trans hD))
    (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ (2 * d))
  calc 2 * ((cutEdges ω (cubeSites ω z D)).card : ℝ) * Q.ncard * P =
        2 * (((cutEdges ω (cubeSites ω z D)).card : ℝ) * Q.ncard * P) := by ring
    _ ≤ 2 * (2 * d * 3 ^ d * (D : ℝ) ^ d * (5 ^ d * (D : ℝ) ^ d) * (C * Real.log D ^ k)) :=
        mul_le_mul_of_nonneg_left hNℓP zero_le_two
    _ = 4 * d * 3 ^ d * 5 ^ d * C * Real.log D ^ k * (D : ℝ) ^ (2 * d) := by ring
    _ ≤ D * (D : ℝ) ^ (2 * d) := hlog
    _ = (D : ℝ) ^ (2 * d + 1) := by ring

end SandpileBall
