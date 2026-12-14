import SandpilePercolationBall.LocalDensity.PassLayerChoices
import SandpilePercolationBall.LocalDensity.LocalExtension
import SandpilePercolationBall.LocalDensity.UniqueOriginal
import SandpilePercolationBall.LocalDensity.SignalWitnessLayer

/-!
# Lift inputs for the uniqueness of the original

Section 6 of the proof, uniqueness of the original after deleting one chosen bond. Besides the
inputs of the selection of choices, the argument uses, at the completions, only the scale-`D`
estimates on the lifts that enter `(jets)` and the local extension comparison of Section 2.2
("Changing the graph"). We collect them in `PassData.LiftInputs`:

* the lift `Φ_ω` is a coordinate lift of `ω`;
* at every site of the infinite cluster in the half-layer `Q_{r_k}(z) ∖ Q_{a_k}(z)` there are
  lifts of the harmonic polynomials of degree at most one and of the homogeneous ones of degree
  two, beyond a scale `T₀` and with a constant `C` (`IsLift`, `IsHomLift`);
* *local extension comparison*: for every bond `e = (x, i)`, open or closed, with `x` in the
  infinite cluster and in the half-layer and `x + eᵢ` in the infinite cluster, each coordinate of
  the lift drop `Φ_ω x - Φ_ω (x + eᵢ)` is within `D^{-βₑ}` of the increment across `e` of the
  harmonic extension of that coordinate from outside the component of `x` in `Q_{ρ_E}(x)`
  (`localExtension`).

We also record the geometry of flux choices: they lie in the half-layer, cubes of radius at most
`m = ⌊(b_k - a_k) / 32⌋` about them lie in `Q_{b_k}(z)`, and two distinct flux choices of the same
class at spacing `q` are at sup distance at least `q`.

## Main definitions

* `PassData.LiftInputs P T₀ C βₑ ρE D k ω`: the lift inputs above.

## Main statements

* `PassData.IsFluxChoice.mem_halfLayer`, `PassData.IsFluxChoice.latticeCube_subset`,
  `PassData.IsFluxChoice.reachable_bypass`: geometry of a flux choice.
* `exists_le_abs_sub_of_bondClass_eq`, `notMem_bondsNear_of_bondClass_eq`,
  `le_dist_of_bondClass_eq`: distinct bonds of the same class are far apart.
* `exists_norm_le_mul_abs_apply`: some coordinate of a vector carries a `1 / d` share of its
  norm.
* `mul_add_rpow_le`: the numeric form of the lift drop condition for the alternative pair.
* `PassData.le_norm_liftDrop_of_closeBond`: the extension comparison for a closed pair.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

namespace PassData

variable (P : PassData d)

/-- The *lift inputs* of `ω` in the layer `k` at scale `D`, with lift threshold `T₀`, lift
constant `C`, extension radius `ρ_E` and extension error `D^{-βₑ}`:
* the lift `Φ_ω` is a coordinate lift of `ω`;
* at every site `x` of the infinite cluster in the half-layer `Q_{r_k}(z) ∖ Q_{a_k}(z)`, lifts
  of the harmonic polynomials of degree at most one and of the homogeneous harmonic polynomials
  of degree two centred at `x`, beyond the scale `T₀` with constant `C`;
* for every bond `e = (x, i)`, open or closed, with `x` in the infinite cluster and in the
  half-layer and `x + eᵢ` in the infinite cluster, and every coordinate `l`, the `l`-th coordinate
  of the lift drop `Φ_ω x - Φ_ω (x + eᵢ)` is within `D^{-βₑ}` of the increment across `e` of the
  harmonic extension of `X_l` from outside the component of `x` in `Q_{ρ_E}(x)`. -/
structure LiftInputs (T₀ C βₑ : ℝ) (ρE D k : ℕ) (ω : Config d) : Prop where
  isCoordinateLift : ∃ z' : Site d, IsCoordinateLift ω z' (P.Φ ω)
  lift : ∀ x ∈ infiniteCluster ω ∩
      (latticeCube P.z (layerMid D k) \ latticeCube P.z (layerLo D k)),
    (∃ L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ), IsLift ω x T₀ C 1 L) ∧
      ∃ L₂ : homHarmonicPolys d 2 →ₗ[ℝ] (Site d → ℝ), IsHomLift ω x T₀ C (1 / 8) 2 L₂
  extension : ∀ e : Bond d, e.1 ∈ infiniteCluster ω ∩
      (latticeCube P.z (layerMid D k) \ latticeCube P.z (layerLo D k)) →
    e.1 + unitVec e.2 ∈ infiniteCluster ω → ∀ l : Fin d,
      |(P.Φ ω e.1 - P.Φ ω (e.1 + unitVec e.2)) l - bondDiff (localExtension ω e.1 ρE l) e| ≤
        (D : ℝ) ^ (-βₑ)

variable {P} {β₀ : ℝ} {D k : ℕ} {ω : Config d} {j : Bond d}

/-! ### Geometry of a flux choice -/

/-- A flux choice has its base point in the infinite cluster and in the half-layer. -/
theorem IsFluxChoice.mem_halfLayer (h : P.IsFluxChoice β₀ D k ω j) :
    j.1 ∈ infiniteCluster ω ∩ (latticeCube P.z (layerMid D k) \ latticeCube P.z (layerLo D k)) :=
  ⟨h.2.1.1, latticeCube_mono (Nat.sub_le _ _) h.2.1.2.1,
    fun hj => h.2.1.2.2 (latticeCube_mono (Nat.le_add_right _ _) hj)⟩

/-- The cubes of radius at most `m = ⌊(b_k - a_k) / 32⌋` about a flux choice lie in
`Q_{b_k}(z)`. -/
theorem IsFluxChoice.latticeCube_subset (h : P.IsFluxChoice β₀ D k ω j) (hs : 2 ≤ layerStep D)
    {ρ : ℕ} (hρ : ρ ≤ (layerHi D k - layerLo D k) / 32) :
    latticeCube j.1 ρ ⊆ latticeCube P.z (layerHi D k) := by
  refine (latticeCube_subset_latticeCube_add h.2.1.2.1).trans (latticeCube_mono ?_)
  have h₁ := layerMid_le_layerHi hs k
  have h₂ := Nat.div_le_self (layerHi D k - layerLo D k) 32
  omega

/-- The bypass of a flux choice joins its endpoints inside every set containing `Q_{ρ_B}`
about it, once the bond is closed. -/
theorem IsFluxChoice.reachable_bypass (h : P.IsFluxChoice β₀ D k ω j) {Q : Set (Site d)}
    (hQ : latticeCube j.1 P.ρB ⊆ Q) :
    (openGraphIn (closeBond j ω) Q).Reachable j.1 (j.1 + unitVec j.2) := by
  obtain ⟨c, -⟩ := h.2.2.2.2.2
  exact c.reachable.mono (openGraphIn_mono _ hQ)

end PassData

/-! ### Distinct bonds of the same class -/

section Class

variable {q : ℕ} {j₁ j₂ : Bond d}

/-- Two distinct bonds of the same class at spacing `q` have base points differing by at least
`q` in some coordinate. -/
theorem exists_le_abs_sub_of_bondClass_eq (h : bondClass q j₁ = bondClass q j₂)
    (hne : j₁ ≠ j₂) : ∃ l, (q : ℤ) ≤ |j₁.1 l - j₂.1 l| := by
  simp only [bondClass, Prod.mk.injEq] at h
  obtain ⟨h₂, h₁⟩ := h
  have hne₁ : j₁.1 ≠ j₂.1 := fun h' => hne (Prod.ext h' h₂)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hne₁
  refine ⟨l, Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hl)) ((dvd_abs _ _).2 ?_)⟩
  exact Int.ModEq.dvd (congrFun h₁ l).symm

/-- A bond of the same class as `j₂` at spacing `q`, distinct from it, has its base point
outside `Q_ρ` about the base point of `j₂` for `ρ < q`. -/
theorem notMem_bondsNear_of_bondClass_eq (h : bondClass q j₁ = bondClass q j₂) (hne : j₁ ≠ j₂)
    {ρ : ℕ} (hρ : ρ < q) : j₁ ∉ bondsNear j₂.1 (ρ : ℝ) := by
  intro hb
  obtain ⟨l, hl⟩ := exists_le_abs_sub_of_bondClass_eq h hne
  have h₁ : |j₁.1 l - j₂.1 l| ≤ (ρ : ℤ) := mem_bondsNear_natCast_iff.1 hb l
  have h₂ : (ρ : ℤ) < q := by exact_mod_cast hρ
  linarith

/-- Two distinct bonds of the same class at spacing `q` have base points at Euclidean distance
at least `q`. -/
theorem le_dist_of_bondClass_eq (h : bondClass q j₁ = bondClass q j₂) (hne : j₁ ≠ j₂) :
    (q : ℝ) ≤ dist (toEuclidean j₂.1) (toEuclidean j₁.1) := by
  obtain ⟨l, hl⟩ := exists_le_abs_sub_of_bondClass_eq h hne
  have h₁ := PiLp.dist_apply_le (toEuclidean j₂.1) (toEuclidean j₁.1) l
  have h₂ : dist (toEuclidean j₂.1 l) (toEuclidean j₁.1 l) = ((|j₁.1 l - j₂.1 l| : ℤ) : ℝ) := by
    rw [toEuclidean_apply, toEuclidean_apply, Real.dist_eq, abs_sub_comm]
    push_cast
    rfl
  have h₃ : (q : ℝ) ≤ ((|j₁.1 l - j₂.1 l| : ℤ) : ℝ) := by exact_mod_cast hl
  linarith

end Class

/-! ### Norms and coordinates -/

/-- Some coordinate of a vector of `ℝ^d`, `d ≥ 1`, carries a `1 / d` share of its norm. -/
theorem exists_norm_le_mul_abs_apply (hd : 1 ≤ d) (η : Space d) :
    ∃ l : Fin d, ‖η‖ ≤ d * |η l| := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨l, -, hl⟩ := exists_max_image univ (fun i => |η i|) univ_nonempty
  refine ⟨l, ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : ‖η‖ ^ 2 ≤ d * |η l| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    calc ∑ i, ‖η i‖ ^ 2 ≤ ∑ _i : Fin d, |η l| ^ 2 := sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hl i (mem_univ _)) 2
      _ = d * |η l| ^ 2 := by simp
  have h₂ : (d : ℝ) * |η l| ^ 2 ≤ (d * |η l|) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h₁.trans h₂)

/-- `|x| - 2 ε ≤ |y|` when `|x - a| ≤ ε`, `|y - b| ≤ ε` and `|a| ≤ |b|`. -/
private theorem abs_sub_two_mul_le {a b x y ε : ℝ} (hx : |x - a| ≤ ε) (hy : |y - b| ≤ ε)
    (hab : |a| ≤ |b|) : |x| - 2 * ε ≤ |y| := by
  have h₁ := abs_sub_abs_le_abs_sub x a
  have h₂ := abs_sub_abs_le_abs_sub b y
  rw [abs_sub_comm b y] at h₂
  linarith

/-- `12 K₀ (x s^{1 - 1/8} + T₀²) ≤ s x` when `24 K₀ ≤ s^{1/8}` and `24 K₀ T₀² ≤ s x`. -/
theorem mul_add_rpow_le {K₀ s x T₀ : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (h₁ : 24 * K₀ ≤ s ^ (1 / 8 : ℝ)) (h₂ : 24 * K₀ * T₀ ^ 2 ≤ s * x) :
    12 * K₀ * (x * s ^ ((1 : ℝ) - 1 / 8) + T₀ ^ 2) ≤ s * x := by
  have hsplit : s = s ^ ((1 : ℝ) - 1 / 8) * s ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hs]
    norm_num
  have hp : 0 ≤ x * s ^ ((1 : ℝ) - 1 / 8) := mul_nonneg hx (Real.rpow_nonneg hs.le _)
  have h₃ : 12 * K₀ * (x * s ^ ((1 : ℝ) - 1 / 8)) ≤ s * x / 2 := by
    calc 12 * K₀ * (x * s ^ ((1 : ℝ) - 1 / 8))
        ≤ s ^ (1 / 8 : ℝ) / 2 * (x * s ^ ((1 : ℝ) - 1 / 8)) :=
          mul_le_mul_of_nonneg_right (by linarith) hp
      _ = s ^ ((1 : ℝ) - 1 / 8) * s ^ (1 / 8 : ℝ) * x / 2 := by ring
      _ = s * x / 2 := by rw [← hsplit]
  linarith

/-! ### The extension comparison for a closed pair -/

namespace PassData

variable (P : PassData d)

/-- **The extension comparison for a closed pair.** Let `j` be a flux choice of `ω₂` and let
`ω₁` have both endpoints of `j` in its infinite cluster and agree with `ω₂` with `j` closed on
the bonds with base point in `Q_{ρ_E + 1}` about `j`, both with the lift inputs, `ρ_B ≤ ρ_E`,
`1 ≤ ρ_E`, `d ≥ 1` and `4 d D^{-βₑ} ≤ D^{-β₀}`. Then the lift drop of `ω₁` across `j` has norm at
least `D^{-β₀} / (2 d)`: for a coordinate `l` with `|η_l| ≥ |η| / d`, `η` the lift drop of `ω₂`,
the increment of the local extension of `X_l` across the closed pair in `ω₁` is at least that
across the open bond in `ω₂` (`abs_bondDiff_localExtension_le`), and both are within `D^{-βₑ}`
of the `l`-th coordinates of the lift drops. -/
theorem le_norm_liftDrop_of_closeBond (hd : 1 ≤ d) {β₀ βₑ T₀ C : ℝ} {D k ρE : ℕ}
    {ω₁ ω₂ : Config d} {j : Bond d} (hl₁ : P.LiftInputs T₀ C βₑ ρE D k ω₁)
    (hl₂ : P.LiftInputs T₀ C βₑ ρE D k ω₂) (hf : P.IsFluxChoice β₀ D k ω₂ j)
    (hx : j.1 ∈ infiniteCluster ω₁) (hy : j.1 + unitVec j.2 ∈ infiniteCluster ω₁)
    (hρB : P.ρB ≤ ρE) (hρE : 1 ≤ ρE)
    (hagree : ∀ b ∈ bondsNear j.1 ((ρE + 1 : ℕ) : ℝ), ω₁ b = closeBond j ω₂ b)
    (hβₑ : 4 * d * (D : ℝ) ^ (-βₑ) ≤ (D : ℝ) ^ (-β₀)) :
    (D : ℝ) ^ (-β₀) / (2 * d) ≤ ‖P.Φ ω₁ j.1 - P.Φ ω₁ (j.1 + unitVec j.2)‖ := by
  have hhalf := hf.mem_halfLayer
  obtain ⟨l, hl⟩ := exists_norm_le_mul_abs_apply hd (P.Φ ω₂ j.1 - P.Φ ω₂ (j.1 + unitVec j.2))
  have e₂ := hl₂.extension j hhalf hf.2.2.1.1 l
  have e₁ := hl₁.extension j ⟨hx, hhalf.2⟩ hy l
  have hcmp := abs_bondDiff_localExtension_le hhalf.1 hf.1 hρE
    (hf.reachable_bypass (latticeCube_mono hρB)) hx hagree l
  have hchain := abs_sub_two_mul_le e₂ e₁ hcmp
  have hnorm := PiLp.norm_apply_le (P.Φ ω₁ j.1 - P.Φ ω₁ (j.1 + unitVec j.2)) l
  rw [Real.norm_eq_abs] at hnorm
  have hη : (D : ℝ) ^ (-β₀) ≤ ‖P.Φ ω₂ j.1 - P.Φ ω₂ (j.1 + unitVec j.2)‖ := hf.2.2.2.2.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (D : ℝ) ^ (-β₀) / d ≤ |(P.Φ ω₂ j.1 - P.Φ ω₂ (j.1 + unitVec j.2)) l| := by
    rw [div_le_iff₀ hd0]
    linarith
  have h₂ : 2 * (D : ℝ) ^ (-βₑ) ≤ (D : ℝ) ^ (-β₀) / (2 * d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h₃ : (D : ℝ) ^ (-β₀) / (2 * d) = (D : ℝ) ^ (-β₀) / d - (D : ℝ) ^ (-β₀) / (2 * d) := by
    field_simp
    ring
  linarith

end PassData

end SandpileBall
