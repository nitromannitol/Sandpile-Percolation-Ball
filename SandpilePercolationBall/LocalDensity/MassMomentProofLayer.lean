import SandpilePercolationBall.LocalDensity.SignalWitnessScale
import SandpilePercolationBall.LocalDensity.DetLower
import SandpilePercolationBall.LocalDensity.PassLayer

/-!
# The witness edge in a passing layer of (massmoment)

Section 6 of the proof, estimate (massmoment). Let `u = ∑_{y ∈ S} g(·, y) f(y)` be the potential
of a neutral integer charge carried by `S ⊆ V ∩ Q_{D/4}(0)`, with `g` the normalized Green
function satisfying `(dg)`, and suppose `u` is not finitely supported on `V`. If the layer `k`
does not fail, `M(b_k) ≥ D^{-J} M(r_k)` with `J = 100 (d + 1)`, then the doubling search from the
shell at `t = a_k + ⌊3 (b_k - a_k) / 4⌋` gives a witness edge `(x_*, y_*)` and a dyadic level `W`
(`exists_signal_witness_of_pass`). The determinant bound `M(s) ≥ e^{-C₂ D^d}` for `D ≤ s ≤ 2 D`,
`C₂ = 6 d 5^d` (`M_ge_exp`), gives `M(b_k) > 0` and the lower bound
`W ≥ M(r_k) / (2 · 5^d D^{d + J}) ≥ e^{-C₂ D^d} / (2 · 5^d D^{d + J})`.

## Main statements

* `exists_witness_of_not_layerFails`: the witness edge in a layer which does not fail.
-/

open Filter

namespace SandpileBall

variable {d : ℕ}

/-- **The witness edge in a layer which does not fail.** Let `d ≥ 2`, `g` the normalized Green
function of `V` with `a > 0` satisfying `(dg)`, `f` a neutral integer charge carried by a
nonempty finite set `S ⊆ V ∩ Q_{D/4}(0)` whose potential `u = ∑_{y ∈ S} g(·, y) f(y)` is not
finitely supported on `V`, `D ≥ 1` and `s = ⌊D / ⌈log D⌉⌋ ≥ 2`. Let the layer `k < ⌈log D⌉` not
fail, assume that at every site of `Q_{2D}(0)` all large cubes are pre-good and the connectivity
threshold is at most `P`, and that the layer leaves room for the doubling search with
`ρ = ⌈4 D^{0.84}⌉` and `n = 3 d + 1 + (⌊log₂ D⌋ + 1)(d + J)` moves. Let `P_D ≥ 4`. Then there is
an open bond `(x_*, y_*)` with `x_* ∈ V` and a level `W > 0`, with `Δ = |u x_* - u y_*|`, such that
`Q_ρ(x_*) ⊆ Q_{2D}(0)`, `u` is harmonic on `V ∩ Q_ρ(x_*)`, `W / P_D ≤ Δ < 2 W`, every open bond
of `V` meeting `Q_ρ(x_*)` has drop at most `P_D W`, open paths of length at most `B` in
`Q_ρ(x_*)` starting in `V` have drop at most `2 B Δ`, and
`W ≥ e^{-6 d 5^d D^d} / (2 · 5^d D^{d + J})`. -/
theorem exists_witness_of_not_layerFails (hd : 2 ≤ d) {a C : ℝ} (ha : 0 < a) {ω : Config d}
    {g : Site d → Site d → ℝ} {T : Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g)
    (hasym : HasGreenAsymptotics d a C ω g T) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) (hSne : S.Nonempty) {f : Site d → ℤ}
    (hneutral : ∑ y ∈ S, f y = 0) {u : Site d → ℝ}
    (hu : u = fun x => ∑ y ∈ S, g x y * (f y : ℝ)) {D : ℕ} (hD : 1 ≤ D)
    (hSD : ∀ y ∈ S, y ∈ latticeCube 0 (D / 4))
    (hnc : (Function.support u ∩ infiniteCluster ω).Infinite) (hs : 2 ≤ layerStep D) {k : ℕ}
    (hk : k < numLayers D) (hpass : ¬ LayerFails ω 0 D k u) {P : ℕ}
    (hT : ∀ c ∈ latticeCube (0 : Site d) (2 * D),
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P)
    (hroom : (layerLo D k + layerHi D k) / 2 + (2 * (P + 1) +
        ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ * signalMoves d (passExponent d) D + 1) <
          layerLo D k + 3 * (layerHi D k - layerLo D k) / 4 ∧
        layerLo D k + 3 * (layerHi D k - layerLo D k) / 4 + (2 * (P + 1) +
          ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ * signalMoves d (passExponent d) D) ≤ layerHi D k)
    {PD : ℝ} (hPD : 4 ≤ PD) :
    ∃ (xs ys : Site d) (W : ℝ), OpenAdj ω xs ys ∧ xs ∈ infiniteCluster ω ∧
      (∀ y ∈ latticeCube xs ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊, y ∈ latticeCube 0 (2 * D)) ∧
      (∀ x ∈ infiniteCluster ω, x ∈ latticeCube xs ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ →
        laplacian ω u x = 0) ∧
      0 < W ∧ W / PD ≤ |u xs - u ys| ∧ |u xs - u ys| < 2 * W ∧
      (∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω →
        (x ∈ latticeCube xs ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ ∨
          y ∈ latticeCube xs ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊) → |u x - u y| ≤ PD * W) ∧
      (∀ (B : ℕ) (x y : Site d)
        (q : (openGraphIn ω (latticeCube xs ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊)).Walk x y),
        x ∈ infiniteCluster ω → q.length ≤ B → |u x - u y| ≤ 2 * B * |u xs - u ys|) ∧
      Real.exp (-(6 * d * 5 ^ d * (D : ℝ) ^ d)) /
        (2 * 5 ^ d * (D : ℝ) ^ (d + passExponent d)) ≤ W := by
  classical
  subst hu
  set u : Site d → ℝ := fun x => ∑ y ∈ S, g x y * (f y : ℝ) with hu_def
  set t := layerLo D k + 3 * (layerHi D k - layerLo D k) / 4 with ht_def
  have hDlo : D ≤ layerLo D k := le_layerLo D k
  have hlohi : layerLo D k ≤ layerHi D k := by
    unfold layerHi
    omega
  have hhi2 : layerHi D k ≤ 2 * D := layerHi_le_two_mul hk
  have hmid : layerLo D k ≤ layerMid D k := by
    unfold layerMid
    omega
  have hmidhi : layerMid D k ≤ layerHi D k := layerMid_le_layerHi hs k
  have htlo : layerLo D k ≤ t := Nat.le_add_right _ _
  have hthi : t ≤ layerHi D k := by omega
  have hD4 : D / 4 ≤ D := Nat.div_le_self D 4
  obtain ⟨hu0, hLu⟩ := hg.tendsto_and_laplacian_sum_mul_intCast hd hS hneutral
  -- the determinant lower bounds at the radii `b_k` and `r_k`
  have hMb := M_ge_exp hd hg hS hneutral hD (hDlo.trans hlohi) hhi2 hSD hnc
  have hMr := M_ge_exp hd hg hS hneutral hD (hDlo.trans hmid) (hmidhi.trans hhi2) hSD hnc
  have hpass' : ((D : ℝ) ^ passExponent d)⁻¹ * exteriorSup ω 0 (layerMid D k) u ≤
      exteriorSup ω 0 (layerHi D k) u := not_lt.1 hpass
  obtain ⟨y₀, hy₀⟩ := hSne
  have hy₀t : y₀ ∈ latticeCube 0 t :=
    latticeCube_mono (hD4.trans (hDlo.trans htlo)) (hSD y₀ hy₀)
  have hSr : ∀ x ∈ S, x ∈ latticeCube 0 (layerMid D k) :=
    fun x hx => latticeCube_mono (hD4.trans (hDlo.trans hmid)) (hSD x hx)
  have hshell : ∀ c ∈ latticeShell 0 t,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P :=
    fun c hc => hT c (latticeCube_mono (hthi.trans hhi2) hc.1)
  have hfR : ∀ x ∈ infiniteCluster ω, x ∉ S →
      (((if x ∈ S then f x else 0 : ℤ)) : ℝ) = 0 := by
    intro x _ hx
    simp only [hx, ↓reduceIte, Int.cast_zero]
  have hneutralR : ∑ x ∈ S, (((if x ∈ S then f x else 0 : ℤ)) : ℝ) = 0 := by
    have h : ∀ x ∈ S, (((if x ∈ S then f x else 0 : ℤ)) : ℝ) = (f x : ℝ) :=
      fun x hx => by simp only [hx, ↓reduceIte]
    rw [Finset.sum_congr rfl h, ← Int.cast_sum, hneutral, Int.cast_zero]
  obtain ⟨xs, ys, W, hxy, hxs, hloc, hharm, -, hW, -, hWlt, hWP, hnear, hpath, -, hWlow⟩ :=
    exists_signal_witness_of_pass hd ha hg hasym hS hfR hneutralR hLu hu0 (z := 0)
      (J := passExponent d) (r := layerMid D k) (t := t) (b := layerHi D k) (P := P)
      (ρ := ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊) hD hhi2 hSr (hS hy₀) hy₀t hshell hroom.1 hroom.2
      (lt_of_lt_of_le (Real.exp_pos _) hMb) hpass' hPD
  refine ⟨xs, ys, W, hxy, hxs, fun y hy => latticeCube_mono hhi2 (hloc y hy).1, hharm, hW,
    hWP, hWlt, hnear, hpath, le_trans ?_ hWlow⟩
  exact div_le_div_of_nonneg_right hMr (by positivity)

end SandpileBall
