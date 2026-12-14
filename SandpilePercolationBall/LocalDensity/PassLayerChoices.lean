import SandpilePercolationBall.LocalDensity.PassLayerEvent
import SandpilePercolationBall.LocalDensity.PassLayerSwitch
import SandpilePercolationBall.LocalDensity.PassLayerNumeric
import SandpilePercolationBall.LocalDensity.FluxChoicesScale
import SandpilePercolationBall.LocalDensity.PassLayerDipole

/-!
# Switching in one layer

Section 6 of the proof, the conditional bound for one layer. Fix the bonds outside the bits
`S_k` of the layer `k`, the bonds with initial site in the half-layer `Q_{r_k}(z) ∖ Q_{a_k}(z)`,
and average over the bits.

*Forward choices.* Let `η` lie in the layer event, with a completion `ω'`. The selection by
successive displacements along the heavy path of `ω'` (`eventually_exists_fluxChoices`) gives at
least `D^{9/10}` distinct *flux choices*: open bonds `j = (v, i)` of the infinite cluster with both
endpoints in `Q_{r_k - m}(z) ∖ Q_{a_k + m}(z)`, `m = ⌊(b_k - a_k) / 32⌋`, carrying a current
`|D_j w| ≥ D^{-3d} A`, with lift drop `|ξ_j| ≥ D^{-β₀}` and a bypass. They are bits of the layer,
and open in `η`, which agrees with `ω'` near `Q_{b_k}(z)`. Sort the bonds into the `d q^d`
classes given by the direction and the residues of the initial site modulo `q = ⌈D^α⌉`
(`bondClass`). Closing one flux choice of a largest class gives at least `D^{9/10} / (d q^d)`
choices, each closing exactly one open bond, with probability ratio `p / (1 - p)`.

*Inverse choices.* Assume that, given the resulting configuration and the class, there is at
most one original (`NoTwoOriginals`). In the proof this follows by comparing the killed
solutions of two completions through the dipole relation `L (w' - w) = c b_e + c' b_{e'} + h`
(`isDipoleRelation_killedPotential_of_two_flips`) and `unique_original_of_deletion`. Hence every
configuration is a choice of at most `d q^d` originals.

*Bound.* The switching inequality (`revealAverage_indicator_le_of_chosenBonds`) gives the
conditional probability at most `p / (1 - p) · (d q^d)² / ⌈D^{9/10}⌉ ≤ D^{-1/2}` for `D` large,
when `2 d α < 2/5` (`eventually_switchingRatio_le`).

## Main definitions

* `bondClass q j`, `bondClasses d q`: the class of a bond at spacing `q`, and the `d q^d`
  classes.
* `classSpacing α D`: the spacing `q = ⌈D^α⌉`.
* `PassData.IsFluxChoice P β₀ D k ω j`: `j` is a flux choice of `ω` in the layer `k`.
* `PassData.NoTwoOriginals P γ β₀ α D k`: two completions whose flux choices of the same class
  give the same bonds near `Q_{b_k}(z)` after closing were obtained by closing the same bond.

## Main statements

* `card_bondClasses`: there are `d q^d` classes.
* `PassData.exists_isFluxChoice`: at least `D^{9/10}` flux choices in a completion.
* `PassData.eventually_revealAverage_layerEvent_le`: the conditional probability of the layer
  event given the bonds outside `S_k` is at most `D^{-1/2}`.
-/

open Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Classes of bonds -/

/-- The class of a bond `j = (v, i)` at spacing `q`: its direction `i` and the residues modulo
`q` of the coordinates of its initial site `v`. -/
def bondClass (q : ℕ) (j : Bond d) : Fin d × (Fin d → ℤ) := (j.2, fun l => j.1 l % q)

/-- The `d q^d` classes of bonds at spacing `q`. -/
def bondClasses (d q : ℕ) : Finset (Fin d × (Fin d → ℤ)) :=
  univ ×ˢ Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q

theorem bondClass_mem_bondClasses {q : ℕ} (hq : 0 < q) (j : Bond d) :
    bondClass q j ∈ bondClasses d q := by
  simp only [bondClass, bondClasses, mem_product, mem_univ, true_and, Fintype.mem_piFinset,
    mem_Ico]
  intro l
  exact ⟨Int.emod_nonneg _ (by exact_mod_cast hq.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hq)⟩

/-- There are `d q^d` classes at spacing `q`. -/
theorem card_bondClasses (d q : ℕ) : #(bondClasses d q) = d * q ^ d := by
  simp [bondClasses, card_product, Fintype.card_piFinset, Int.card_Ico]

/-- The spacing `q = ⌈D^α⌉` of the classes. -/
noncomputable def classSpacing (α : ℝ) (D : ℕ) : ℕ := ⌈(D : ℝ) ^ α⌉₊

theorem classSpacing_pos {α : ℝ} {D : ℕ} (hD : 0 < D) : 0 < classSpacing α D :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hD) α)

namespace PassData

variable (P : PassData d)

/-! ### Flux choices -/

/-- A *flux choice* of the configuration `ω` in the layer `k`: an open bond `j = (v, i)` whose
endpoints `v, v + eᵢ` lie in the infinite cluster and in `Q_{r_k - m}(z) ∖ Q_{a_k + m}(z)`,
`m = ⌊(b_k - a_k) / 32⌋`, carrying a current `|D_j w| ≥ D^{-3d} A` of the killed solution `w` of
`L w = f` on `V ∩ Q_{b_k}(z)`, where `A = max_{V ∩ (Q_{b_k}(z) ∖ Q_{r_k}(z))} |w|`, with lift drop
`|Φ_ω v - Φ_ω (v + eᵢ)| ≥ D^{-β₀}`, and with a bypass: after closing `j`, an open path of length
at most `ℓ_B` from `v` to `v + eᵢ` inside `Q_{ρ_B}(v)`. -/
def IsFluxChoice (β₀ : ℝ) (D k : ℕ) (ω : Config d) (j : Bond d) : Prop :=
  ω j = true ∧
    (j.1 ∈ infiniteCluster ω ∧
      j.1 ∈ latticeCube P.z (layerMid D k - (layerHi D k - layerLo D k) / 32) ∧
      j.1 ∉ latticeCube P.z (layerLo D k + (layerHi D k - layerLo D k) / 32)) ∧
    (j.1 + unitVec j.2 ∈ infiniteCluster ω ∧
      j.1 + unitVec j.2 ∈ latticeCube P.z (layerMid D k - (layerHi D k - layerLo D k) / 32) ∧
      j.1 + unitVec j.2 ∉ latticeCube P.z (layerLo D k + (layerHi D k - layerLo D k) / 32)) ∧
    annulusMax ω P.z (layerMid D k) (layerHi D k)
        (killedPotential ω (cubeSites ω P.z (layerHi D k)) P.f) / (D : ℝ) ^ (3 * d) ≤
      |bondDiff (killedPotential ω (cubeSites ω P.z (layerHi D k)) P.f) j| ∧
    (D : ℝ) ^ (-β₀) ≤ ‖P.Φ ω j.1 - P.Φ ω (j.1 + unitVec j.2)‖ ∧
    ∃ c : (openGraphIn (closeBond j ω) (latticeCube j.1 P.ρB)).Walk j.1 (j.1 + unitVec j.2),
      c.length ≤ P.ℓB

/-- A flux choice is a bit of its layer. -/
theorem IsFluxChoice.mem_layerBits {P : PassData d} {β₀ : ℝ} {D k : ℕ} {ω : Config d}
    {j : Bond d} (h : P.IsFluxChoice β₀ D k ω j) : j ∈ layerBits P.z D k :=
  mem_layerBits_of_mem h.2.1.2.1 h.2.1.2.2

/-- **No two originals** in the layer `k`: uniqueness of the original after deleting one chosen
bond, given the class and the resulting configuration near `Q_{b_k}(z)`. Let `ω₁, ω₂` be
completions for the layer `k`, with flux choices `j₁` of `ω₁` and `j₂` of `ω₂` in the same class
at spacing `⌈D^α⌉`, such that `ω₁` with `j₁` closed and `ω₂` with `j₂` closed agree on the bonds
with initial site in `Q_{b_k + 1}(z)`. Then `j₁ = j₂`. -/
def NoTwoOriginals (γ β₀ α : ℝ) (D k : ℕ) : Prop :=
  ∀ (ω₁ ω₂ : Config d) (j₁ j₂ : Bond d), P.IsLayerCompletion γ D k ω₁ →
    P.IsLayerCompletion γ D k ω₂ → P.IsFluxChoice β₀ D k ω₁ j₁ → P.IsFluxChoice β₀ D k ω₂ j₂ →
    bondClass (classSpacing α D) j₁ = bondClass (classSpacing α D) j₂ →
    (∀ b ∈ bondsNear P.z ((layerHi D k + 1 : ℕ) : ℝ), closeBond j₁ ω₁ b = closeBond j₂ ω₂ b) →
    j₁ = j₂

/-- `D^{-J} ≤ 1 / 12` for `D ≥ 12`. -/
theorem inv_pow_passExponent_le {D : ℕ} (hD : 12 ≤ D) :
    ((D : ℝ) ^ passExponent d)⁻¹ ≤ 1 / 12 := by
  have hD' : (12 : ℝ) ≤ D := by exact_mod_cast hD
  have h : (D : ℝ) ≤ (D : ℝ) ^ passExponent d :=
    le_self_pow₀ (by linarith) (by have := one_le_passExponent d; omega)
  rw [one_div]
  exact inv_anti₀ (by norm_num) (hD'.trans h)

/-- **Flux choices in a completion.** Let `d ≥ 2`, `0 < γ < 1/10` and `γ (d - 1) < β₀`. For `D`
large, every completion for a layer `k < K`, with `a > 0` and nonempty poles in `Q_D(z)`, has a
set of at least `D^{9/10}` flux choices. -/
theorem exists_isFluxChoice (hd : 2 ≤ d) {γ β₀ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 10)
    (hβ : γ * (d - 1) < β₀) :
    ∀ᶠ D : ℕ in atTop, ∀ (P : PassData d) {k : ℕ} {ω : Config d}, k < numLayers D → 0 < P.a →
      P.S.Nonempty → (∀ x ∈ P.S, x ∈ latticeCube P.z D) → P.IsLayerCompletion γ D k ω →
      ∃ B : Finset (Bond d), (D : ℝ) ^ (9 / 10 : ℝ) ≤ #B ∧ ∀ j ∈ B, P.IsFluxChoice β₀ D k ω j := by
  filter_upwards [eventually_layerWidth, tendsto_natCast_atTop_atTop.eventually
      (eventually_exists_fluxChoices hd hγ hγ₁ hβ (show (0 : ℝ) < 1 / 4 by norm_num)),
    eventually_ge_atTop 12] with D ⟨_, hW⟩ hflux hD12
  intro P k ω hk ha hSne hSD hcomp
  obtain ⟨-, ⟨⟨g, T, hg, hasym⟩, ⟨Pt, hwidth, hT⟩, ⟨ε, E, hε, hE, hΦ⟩, hbyp⟩, hSV, u, hu, hu0,
    hfail⟩ := hcomp
  obtain ⟨y₀, hy₀⟩ := hSne
  have hSa : ∀ x ∈ P.S, x ∈ latticeCube P.z (layerLo D k) :=
    fun x hx => latticeCube_mono (le_layerLo D k) (hSD x hx)
  have hb : ((layerHi D k : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast layerHi_le_two_mul hk
  obtain ⟨B, hBnd, hBlen, hB⟩ := hflux (n := layerLo D k) (b := layerHi D k) ha hg hasym hSV
    (fun x _ hx => P.f_eq_zero x hx) P.neutral hu hu0 hSa (hSV hy₀) (hSa y₀ hy₀) hwidth
    (by rw [layerHi_sub_layerLo]; exact hW) hb (by positivity) (inv_pow_passExponent_le hD12)
    hfail hT hε hE hΦ hbyp
  refine ⟨B.toFinset, ?_, fun j hj => hB j (List.mem_toFinset.1 hj)⟩
  rw [List.toFinset_card_of_nodup hBnd]
  exact hBlen

/-! ### The conditional bound in one layer -/

/-- **Switching in one layer.** Let `d ≥ 2`, `0 < γ < 1/10`, `γ (d - 1) < β₀`, `0 ≤ α`,
`2 d α < 2/5` and `0 ≤ p < 1`. For `D` large, for a layer `k < K`, with `a > 0` and nonempty
poles in `Q_D(z)`, if there are no two originals in the layer `k`, then the conditional
probability of the layer event given the states of the bonds outside the bits `S_k` is at most
`D^{-1/2}`, for every configuration. -/
theorem eventually_revealAverage_layerEvent_le (hd : 2 ≤ d) {γ β₀ α : ℝ} (hγ : 0 < γ)
    (hγ₁ : γ < 1 / 10) (hβ : γ * (d - 1) < β₀) (hα : 0 ≤ α) (hα₁ : 2 * d * α < 2 / 5)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ (P : PassData d) {k : ℕ}, k < numLayers D → 0 < P.a →
      P.S.Nonempty → (∀ x ∈ P.S, x ∈ latticeCube P.z D) → P.NoTwoOriginals γ β₀ α D k →
      ∀ ω : Config d, revealAverage p (layerBits P.z D k) ((P.layerEvent γ D k).indicator 1) ω ≤
        (D : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hρ : 0 ≤ p / (1 - p) := div_nonneg hp₀ (by linarith)
  filter_upwards [eventually_layerWidth, eventually_switchingRatio_le d hα hα₁ hρ,
    exists_isFluxChoice hd hγ hγ₁ hβ, eventually_ge_atTop 1] with D ⟨hs, _⟩ hratio hchoice hD1
  intro P k hk ha hSne hSD huniq ω
  have hq0 : 0 < classSpacing α D := classSpacing_pos hD1
  have hN0 : 0 < ⌈(D : ℝ) ^ (9 / 10 : ℝ)⌉₊ :=
    Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hD1) _)
  refine (revealAverage_indicator_le_of_chosenBonds hp₀ hp₁ (bondClass (classSpacing α D))
    (bondClasses d (classSpacing α D)) (fun j _ => bondClass_mem_bondClasses hq0 j)
    (fun η j => ∃ ω', (∀ b ∈ bondsNear P.z ((layerHi D k + 1 : ℕ) : ℝ), ω' b = η b) ∧
      P.IsLayerCompletion γ D k ω' ∧ P.IsFluxChoice β₀ D k ω' j) hN0 ?_ ?_).trans ?_
  · -- forward choices: the flux choices of a completion
    intro x hx
    obtain ⟨ω', hagree, hcomp⟩ := hx
    obtain ⟨B, hBlen, hB⟩ := hchoice P hk ha hSne hSD hcomp
    have hBS : ∀ j ∈ B, j ∈ layerBits P.z D k := fun j hj => (hB j hj).mem_layerBits
    refine ⟨B, hBS, Nat.ceil_le.2 hBlen, fun j hj => ⟨?_, ω', hagree, hcomp, hB j hj⟩⟩
    rw [← hagree j (mem_bondsNear_of_mem_layerBits (by omega) (hBS j hj))]
    exact (hB j hj).1
  · -- inverse choices: no two originals
    rintro η η' j j' - - - - - - ⟨ω₁, hag₁, hc₁, hch₁⟩ ⟨ω₂, hag₂, hc₂, hch₂⟩ hκ hclose
    refine huniq ω₁ ω₂ j j' hc₁ hc₂ hch₁ hch₂ hκ fun b hb => ?_
    rw [closeBond_apply_eq_of_forall hag₁ j b hb, closeBond_apply_eq_of_forall hag₂ j' b hb,
      hclose]
  · rw [card_bondClasses]
    exact hratio

end PassData

end SandpileBall
