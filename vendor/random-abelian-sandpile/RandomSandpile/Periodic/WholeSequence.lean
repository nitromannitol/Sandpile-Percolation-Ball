/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/WholeSequence.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.OdometerLimit
import RandomSandpile.Periodic.LimitTests
import RandomSandpile.Periodic.Uniqueness


open SandpileBall

/-!
# Convergence of the whole sequence (Theorem 1.1(a) and (c))

The first paragraph of the proof of Theorem 1.1 (§7.4 of the note on periodic digraphs): along
every sequence `n_k → ∞`, a subsequence of the rescaled sandpiles converges to a pair satisfying
conditions (i) and (ii) (Propositions 5.2 and 6.3); by Proposition 7.3 the pair does not depend on
the subsequence, so the whole sequence converges.

## Main results

* `tendstoUniformlyOn_of_forall_subseq`: the subsequence principle for uniform convergence.
* `PeriodicGraph.exists_subseq_limit_satisfiesQuadraticTests`: Propositions 5.2 and 6.3 together.
* `PeriodicGraph.exists_tendsto_limit`: Theorem 1.1(a) and (c): the whole sequence converges to the
  only pair satisfying conditions (i) and (ii).
-/

namespace RandomSandpile

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- The subsequence principle for uniform convergence on a set: if every subsequence has a further
subsequence converging uniformly on `s` to `f`, the whole sequence converges uniformly on `s` to
`f`. -/
theorem tendstoUniformlyOn_of_forall_subseq {α β : Type*} [UniformSpace β] {F : ℕ → α → β}
    {f : α → β} {s : Set α}
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, TendstoUniformlyOn (fun k => F (ns (ms k))) f atTop s) :
    TendstoUniformlyOn F f atTop s := by
  have key : Tendsto (fun n => UniformOnFun.ofFun {s} (F n)) atTop
      (𝓝 (UniformOnFun.ofFun {s} f)) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, hms⟩ := h ns hns
    refine ⟨ms, UniformOnFun.tendsto_iff_tendstoUniformlyOn.2 fun t ht => ?_⟩
    rw [Set.mem_singleton_iff.1 ht]
    exact hms
  exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 key s rfl

namespace PeriodicGraph

variable {F A : Type*} [Fintype F] [DecidableEq F] [Fintype A] (G : PeriodicGraph d F A)

/-- **Propositions 5.2 and 6.3.** Along every sequence `n_k → ∞`, a subsequence of the rescaled
sandpiles converges to a pair `(Φ - Φ * f, f)` satisfying conditions (i) and (ii) of
Theorem 1.1. -/
theorem exists_subseq_limit_satisfiesQuadraticTests (hd : 2 ≤ d) (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift) {c : F → Fin d → ℝ}
    (hh : G.IsHarmonicOffset c) (i₀ : F) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℕ → Site d × F → ℕ} (hu : ∀ k, G.IsOdometer (0, i₀) (n k) (u k)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : Space d → ℝ,
      (∀ φ : Space d → ℝ, Integrable φ volume →
        Tendsto (fun j =>
          ∫ X, rescaledHeights (G.heights (0, i₀) (n (ψ j)) (u (ψ j)))
            (rootScale d (n (ψ j))) X * φ X)
          atTop (𝓝 (∫ X, f X * φ X))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ i : F,
        TendstoUniformlyOn
          (fun j X => rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X)
          (fun X => ellipticFundamentalSolution (G.bMatrix_posDef hc c) X -
            ellipticNewtonPotential (G.bMatrix_posDef hc c) f X)
          atTop {X | ε ≤ ‖X‖}) ∧
      IsLimitPotential (G.bMatrix_posDef hc c) (G.totalThreshold : ℝ)
        (fun X => ellipticFundamentalSolution (G.bMatrix_posDef hc c) X -
          ellipticNewtonPotential (G.bMatrix_posDef hc c) f X) f ∧
      SatisfiesQuadraticTests (G.gammaSet c)
        (fun X => ellipticFundamentalSolution (G.bMatrix_posDef hc c) X -
          ellipticNewtonPotential (G.bMatrix_posDef hc c) f X) := by
  have : Nonempty F := ⟨i₀⟩
  obtain ⟨ψ, hψ, f, hw, -, hunif, hC1, -, hlim⟩ :=
    G.exists_subseq_rescaledOdometer_limit hd hc hb hd_drift hh i₀ hn hu
  refine ⟨ψ, hψ, f, hw, hunif, hlim, ?_⟩
  have hUc : ContinuousOn (fun X => ellipticFundamentalSolution (G.bMatrix_posDef hc c) X -
      ellipticNewtonPotential (G.bMatrix_posDef hc c) f X) {X | X ≠ 0} :=
    (continuousOn_ellipticFundamentalSolution (G.bMatrix_posDef hc c)).sub
      hC1.continuous.continuousOn
  exact G.satisfiesQuadraticTests_of_tendstoUniformlyOn hc hb hd_drift hd hh
    (n := fun j => n (ψ j)) (u := fun j => u (ψ j)) (hn.comp hψ.tendsto_atTop)
    (fun j => hu (ψ j)) hUc hunif

/-- **Theorem 1.1(a) and (c).** The rescaled sandpiles converge, the heights weakly-* and the
odometers uniformly off every neighborhood of the origin, to a pair satisfying conditions (i) and
(ii) of Theorem 1.1, and this pair is the only one satisfying them (Proposition 7.3). -/
theorem exists_tendsto_limit (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd_drift : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ : F)
    (hB : (G.bMatrix c).PosDef) {u : ℕ → Site d × F → ℕ}
    (hu : ∀ n, G.IsOdometer (0, i₀) n (u n)) :
    ∃ f U : Space d → ℝ,
      (∀ φ : Space d → ℝ, Integrable φ →
        Tendsto (fun n => ∫ X, rescaledHeights (G.heights (0, i₀) n (u n)) (rootScale d n) X *
          φ X) atTop (𝓝 (∫ X, f X * φ X))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ i : F,
        TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i X) U atTop
          {X | ε ≤ ‖X‖}) ∧
      IsLimitPotential hB (G.totalThreshold : ℝ) U f ∧ SatisfiesQuadraticTests (G.gammaSet c) U ∧
      ∀ U' f' : Space d → ℝ, IsLimitPotential hB (G.totalThreshold : ℝ) U' f' →
        SatisfiesQuadraticTests (G.gammaSet c) U' →
        (∀ X, X ≠ 0 → U' X = U X) ∧ f' =ᵐ[volume] f := by
  have hΓ : ∀ S₁ S₂, S₂ ∈ G.gammaSet c → (S₂ - S₁).PosSemidef → S₁ ∈ G.gammaSet c :=
    fun _ _ h hsub => G.mem_gammaSet_of_posSemidef_sub h hsub
  obtain ⟨-, -, f₀, -, -, hlim₀, ht₀⟩ :=
    G.exists_subseq_limit_satisfiesQuadraticTests hd hc hb hd_drift hh i₀ tendsto_id hu
  set U₀ : Space d → ℝ := fun X => ellipticFundamentalSolution (G.bMatrix_posDef hc c) X -
    ellipticNewtonPotential (G.bMatrix_posDef hc c) f₀ X with hU₀
  have huniq : ∀ U' f' : Space d → ℝ, IsLimitPotential hB (G.totalThreshold : ℝ) U' f' →
      SatisfiesQuadraticTests (G.gammaSet c) U' →
      (∀ X, X ≠ 0 → U' X = U₀ X) ∧ f' =ᵐ[volume] f₀ := fun U' f' h' t' =>
    IsLimitPotential.eq_of_satisfiesQuadraticTests hd hΓ h' hlim₀ t' ht₀
  refine ⟨f₀, U₀, ?_, ?_, hlim₀, ht₀, huniq⟩
  · intro φ hφ
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, -, f, hw, -, hlim, ht⟩ :=
      G.exists_subseq_limit_satisfiesQuadraticTests hd hc hb hd_drift hh i₀ hns
        (u := fun k => u (ns k)) fun k => hu (ns k)
    have hf : f =ᵐ[volume] f₀ := (huniq _ _ hlim ht).2
    refine ⟨ψ, ?_⟩
    have he : ∫ X, f X * φ X = ∫ X, f₀ X * φ X :=
      integral_congr_ae (hf.mono fun X hX => by simp only [hX])
    simpa only [he] using hw φ hφ
  · intro ε hε i
    refine tendstoUniformlyOn_of_forall_subseq fun ns hns => ?_
    obtain ⟨ψ, -, f, -, hunif, hlim, ht⟩ :=
      G.exists_subseq_limit_satisfiesQuadraticTests hd hc hb hd_drift hh i₀ hns
        (u := fun k => u (ns k)) fun k => hu (ns k)
    have hU := (huniq _ _ hlim ht).1
    refine ⟨ψ, (hunif ε hε i).congr_right fun X hX => hU X ?_⟩
    intro h0
    simp only [Set.mem_ofPred_eq, h0, norm_zero] at hX
    linarith

end PeriodicGraph

end RandomSandpile
