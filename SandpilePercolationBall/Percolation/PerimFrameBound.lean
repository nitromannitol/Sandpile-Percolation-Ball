import SandpilePercolationBall.Percolation.PerimWordRel
import SandpilePercolationBall.Percolation.PerimDeletions

/-!
# The probability of a failure with given centers

Fix `(P, T, R)` with `J = #P` centers with classes. Closing, at each center, one good candidate
bond of its class maps a configuration of `perimFrameSet` to a configuration with the same
infinite cluster. There are at least `m ^ J` such choices for each configuration, and the
probability of a configuration is `(p / (1 - p)) ^ J` times that of the configuration obtained by
closing `J` bonds. As in Lemma 6.12, the configurations that give the same changed configuration
are counted. This uses `card_le_exp_of_pairwise_deletion_relations`, in place of Step 5 in the
proof of Lemma 6.13. It is applied to the observed potentials `O_i G b` of the closed bonds `b`,
with decay exponent `a₀ = 2d + 3/2`, and to the span of the observed potentials of the charges
carried by `T`. Its hypotheses are:

* `VisibleSingle` and `VisiblePair`, forms of Lemma 6.6(a): for one good candidate bond the
  observed potential is nonzero at its own center and decays at the other centers. For two good
  bonds of the same class at a center, in configurations that agree off the candidate bonds, the
  two observed potentials are linearly independent there, and all their combinations decay at the
  other centers;
* the relations between the observed potentials of two choices of closed bonds, proved in
  `PerimSetup.frame_relation`.

The result (`measureReal_perimFrameSet_le`) is
`P(perimFrameSet) ≤ ((p / (1 - p)) e^c / m) ^ J` whenever `#T ≤ δ J`, where
`δ = perimDelta d b Q c` depends only on the dimension, the size `b` of the observations, a bound
`Q` on the number of candidate bonds of a class and the rate `c > 0`.
-/

namespace SandpileBall

open Finset MeasureTheory

variable {d : ℕ}

/-- The decay exponent `2d + 3/2` exceeds `3d/2`. -/
theorem three_mul_div_two_lt_perimExponent (d : ℕ) : 3 * (d : ℝ) / 2 < 2 * d + 3 / 2 := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

/-- The smallness parameter of the decay condition of `card_le_exp_of_pairwise_deletion_relations`
for the decay exponent `2d + 3/2`. It depends only on `d`. -/
noncomputable def perimEps (d : ℕ) : ℝ :=
  (card_le_exp_of_pairwise_deletion_relations d (2 * d + 3 / 2)
    (three_mul_div_two_lt_perimExponent d)).choose

theorem perimEps_pos (d : ℕ) : 0 < perimEps d :=
  (card_le_exp_of_pairwise_deletion_relations d (2 * d + 3 / 2)
    (three_mul_div_two_lt_perimExponent d)).choose_spec.1

/-- The ratio `δ` of `card_le_exp_of_pairwise_deletion_relations` for observations of size `b ≥ 2`,
at most `Q` candidate bonds per class and rate `c > 0`. -/
noncomputable def perimDelta (d b : ℕ) (Q c : ℝ) : ℝ :=
  if h : 2 ≤ b ∧ 0 < c then
    ((card_le_exp_of_pairwise_deletion_relations d (2 * d + 3 / 2)
      (three_mul_div_two_lt_perimExponent d)).choose_spec.2 b Q c h.1 h.2).choose
  else 1

theorem perimDelta_pos (d b : ℕ) (Q c : ℝ) : 0 < perimDelta d b Q c := by
  unfold perimDelta
  split_ifs with h
  · exact ((card_le_exp_of_pairwise_deletion_relations d (2 * d + 3 / 2)
      (three_mul_div_two_lt_perimExponent d)).choose_spec.2 b Q c h.1 h.2).choose_spec.1
  · exact one_pos

/-- The Euclidean norm of a vector of `b` coordinates. -/
noncomputable def vecNorm {b : ℕ} (v : Fin b → ℝ) : ℝ := √(∑ β, v β ^ 2)

namespace PerimSetup

variable (S : PerimSetup d)

/-- For pairwise separated regular centers and a good candidate bond `b` of class `κ` at the center
`o`, the observed potential of `b` is nonzero at `o`, and at every other center `o'` its size is at
most `ε₀ (1 + |pos o - pos o'|)^(-a₀)` times its size at `o`. -/
def VisibleSingle (ε₀ a₀ : ℝ) : Prop :=
  ∀ (ω : Config d) (P : Finset (Site d × Fin S.L)) (u : Site d → ℝ) (π : Site d × Fin S.L)
    (k : Fin S.q), ω ∈ S.greenSet → (∀ π ∈ P, ∀ π' ∈ P, π ≠ π' → SupSeparated S.K₀ π.1 π'.1) →
    (∀ π ∈ P, S.reg π.1 ω) → π ∈ P → S.IsGoodLetter ω u π.1 (S.letter π.1 π.2 k) →
    S.col ω π.1 (S.letter π.1 π.2 k) ≠ 0 ∧ ∀ π' ∈ P, π' ≠ π →
      vecNorm (S.col ω π'.1 (S.letter π.1 π.2 k)) ≤
        ε₀ * (1 + dist (S.pos π.1) (S.pos π'.1)) ^ (-a₀) *
          vecNorm (S.col ω π.1 (S.letter π.1 π.2 k))

/-- Let `ω₁, ω₂` agree off the candidate bonds at pairwise separated centers and be regular there.
Let `b₁ ≠ b₂` be candidate bonds of class `κ` at the center `o`, good for `ω₁` and `ω₂`
respectively, each closed in the other configuration. Then the observed potentials of `b₁, b₂` in
`ω₁` are linearly independent at `o`, and at every other center `o'` every combination of them has
size at most `ε₀ (1 + |pos o - pos o'|)^(-a₀)` times its size at `o`. -/
def VisiblePair (ε₀ a₀ : ℝ) : Prop :=
  ∀ (ω₁ ω₂ : Config d) (P : Finset (Site d × Fin S.L)) (u₁ u₂ : Site d → ℝ)
    (π : Site d × Fin S.L) (k₁ k₂ : Fin S.q), ω₁ ∈ S.greenSet → ω₂ ∈ S.greenSet →
    (∀ π ∈ P, ∀ π' ∈ P, π ≠ π' → SupSeparated S.K₀ π.1 π'.1) →
    (∀ π ∈ P, S.reg π.1 ω₁) → (∀ π ∈ P, S.reg π.1 ω₂) → π ∈ P → k₁ ≠ k₂ →
    (∀ c, (∀ π' ∈ P, ∀ k, c ≠ S.letter π'.1 π'.2 k) → ω₁ c = ω₂ c) →
    S.IsGoodLetter ω₁ u₁ π.1 (S.letter π.1 π.2 k₁) →
    S.IsGoodLetter ω₂ u₂ π.1 (S.letter π.1 π.2 k₂) →
    ω₁ (S.letter π.1 π.2 k₂) = false → ω₂ (S.letter π.1 π.2 k₁) = false →
    LinearIndependent ℝ
        ![S.col ω₁ π.1 (S.letter π.1 π.2 k₁), S.col ω₁ π.1 (S.letter π.1 π.2 k₂)] ∧
      ∀ α β : ℝ, ∀ π' ∈ P, π' ≠ π →
        vecNorm (α • S.col ω₁ π'.1 (S.letter π.1 π.2 k₁) +
            β • S.col ω₁ π'.1 (S.letter π.1 π.2 k₂)) ≤
          ε₀ * (1 + dist (S.pos π.1) (S.pos π'.1)) ^ (-a₀) *
            vecNorm (α • S.col ω₁ π.1 (S.letter π.1 π.2 k₁) +
              β • S.col ω₁ π.1 (S.letter π.1 π.2 k₂))

/-- If `#T ≤ δ #P` with `δ = perimDelta d b Q c`, then `perimFrameSet` has probability at most
`((p / (1 - p)) e^c / m) ^ #P`. -/
theorem measureReal_perimFrameSet_le (hd : 2 ≤ d) (p : unitInterval) (hp₁ : (p : ℝ) < 1)
    (hb : 2 ≤ S.bsz) {Q c : ℝ} (hc : 0 < c) (hq : (S.q : ℝ) ≤ Q)
    (hvis₁ : S.VisibleSingle (perimEps d) (2 * d + 3 / 2))
    (hvis₂ : S.VisiblePair (perimEps d) (2 * d + 3 / 2))
    {ρ : Site d} {n m : ℕ} {C₁ C₂ Cstar : ℝ} {P : Finset (Site d × Fin S.L)}
    {T R : Finset (Site d)} (hm : 0 < m) (hT : (#T : ℝ) ≤ perimDelta d S.bsz Q c * #P) :
    (percolation d p).real (S.perimFrameSet ρ n m C₁ C₂ Cstar P T R) ≤
      ((p / (1 - p)) * Real.exp c / m) ^ #P := by
  classical
  set X := S.perimFrameSet ρ n m C₁ C₂ Cstar P T R with hXdef
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have h1p : 0 < 1 - (p : ℝ) := by linarith
  have hrhs : 0 ≤ ((p / (1 - p)) * Real.exp c / m) ^ #P := by positivity
  by_cases hsep : ∀ π ∈ P, ∀ π' ∈ P, π ≠ π' → SupSeparated S.K₀ π.1 π'.1
  swap
  · have hX : X = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
      obtain ⟨-, w, A, τ, hcert⟩ := hω
      exact hsep hcert.2.1.2.1
    rw [hX, measureReal_empty]
    exact hrhs
  have hβ := S.injective_frameLetter hsep
  have hne : ∀ i j : Fin #P, j ≠ i →
      (P.equivFin.symm j : Site d × Fin S.L) ≠ P.equivFin.symm i := fun i j hji h =>
    hji (P.equivFin.symm.injective (Subtype.ext h))
  obtain ⟨-, hspec⟩ := (card_le_exp_of_pairwise_deletion_relations d (2 * d + 3 / 2)
    (three_mul_div_two_lt_perimExponent d)).choose_spec
  have hδdef : perimDelta d S.bsz Q c = (hspec S.bsz Q c hb hc).choose := by
    simp only [perimDelta, hb, hc, and_self, ↓reduceDIte]
  obtain ⟨-, hcount⟩ := (hspec S.bsz Q c hb hc).choose_spec
  -- the configurations that give a changed configuration
  have horig : ∀ ω' w, w ∈ wordOrigins (S.frameLetter P) X (S.frameFwd ρ n m C₁ C₂ Cstar P T R)
      ω' → (∀ i, ω' (S.frameLetter P i (w i)) = false) ∧
        setWord (S.frameLetter P) true ω' w ∈ S.greenSet ∧
        ∃ w' A τ, S.IsPerimCert ρ n m C₁ C₂ Cstar (setWord (S.frameLetter P) true ω' w) P T R
          w' A τ ∧ ∀ i, S.IsGoodLetter (setWord (S.frameLetter P) true ω' w)
            (witnessPot S.l w' A τ) (S.framePos P i) (S.frameLetter P i (w i)) := by
    intro ω' w hw
    obtain ⟨hcl, hX', hfw⟩ := mem_wordOrigins.1 hw
    exact ⟨hcl, hX'.1, (mem_filter.1 hfw).2⟩
  have hother : ∀ ω' (w : Fin #P → Fin S.q) i k, k ≠ w i →
      setWord (S.frameLetter P) true ω' w (S.frameLetter P i k) = ω' (S.frameLetter P i k) := by
    intro ω' w i k hk
    refine setWord_apply_of_notMem fun ⟨j, hj⟩ => hk ?_
    have h := hβ (a₁ := (j, w j)) (a₂ := (i, k)) hj
    simp only [Prod.mk.injEq] at h
    rw [← h.2, h.1]
  have hinv : ∀ ω', #(wordOrigins (S.frameLetter P) X (S.frameFwd ρ n m C₁ C₂ Cstar P T R) ω') ≤
      ⌊Real.exp (c * #P)⌋₊ := by
    intro ω'
    refine Nat.le_floor (hcount #P S.q #T (fun i => S.pos (S.framePos P i)) hq
      (by rw [← hδdef]; exact hT) (fun i j hij => S.one_le_dist_pos _ _
        (hsep _ (P.equivFin.symm i).2 _ (P.equivFin.symm j).2 (hne j i hij)))
      _ (fun w i => S.frameCol P (setWord (S.frameLetter P) true ω' w) (S.frameLetter P i (w i)))
      (fun w i k => S.frameCol P (setWord (S.frameLetter P) true ω' w) (S.frameLetter P i k))
      (fun w => S.poleSpan P T (setWord (S.frameLetter P) true ω' w))
      (fun w _ => S.finrank_poleSpan_le P T _) ?_ ?_ fun w hw w' hw' =>
        S.frame_relation hd hw hw')
    · intro w hw i
      obtain ⟨-, hg, w', A, τ, hcert, hgood⟩ := horig ω' w hw
      have h := hvis₁ _ P _ _ (w i) hg hsep hcert.2.2.2.1 (P.equivFin.symm i).2 (hgood i)
      exact ⟨h.1, fun j hj => h.2 _ (P.equivFin.symm j).2 (hne i j hj)⟩
    · intro w hw w₂ hw₂ i hi
      obtain ⟨-, hg, w', A, τ, hcert, hgood⟩ := horig ω' w hw
      obtain ⟨hcl₂, hg₂, w'₂, A₂, τ₂, hcert₂, hgood₂⟩ := horig ω' w₂ hw₂
      obtain ⟨hcl, -⟩ := horig ω' w hw
      have hagree : ∀ e, (∀ π' ∈ P, ∀ k, e ≠ S.letter π'.1 π'.2 k) →
          setWord (S.frameLetter P) true ω' w e = setWord (S.frameLetter P) true ω' w₂ e := by
        intro e he
        have hnot : ∀ v : Fin #P → Fin S.q, e ∉ Set.range fun j => S.frameLetter P j (v j) :=
          fun v ⟨j, hj⟩ => he _ (P.equivFin.symm j).2 (v j) hj.symm
        rw [setWord_apply_of_notMem (hnot w), setWord_apply_of_notMem (hnot w₂)]
      have h := hvis₂ _ _ P _ _ _ (w i) (w₂ i) hg hg₂ hsep hcert.2.2.2.1 hcert₂.2.2.2.1
        (P.equivFin.symm i).2 (Ne.symm hi) hagree (hgood i) (hgood₂ i)
        ((hother ω' w i (w₂ i) hi).trans (hcl₂ i))
        ((hother ω' w₂ i (w i) (Ne.symm hi)).trans (hcl i))
      exact ⟨h.1, fun α β j hj => h.2 α β _ (P.equivFin.symm j).2 (hne i j hj)⟩
  have hmain := measureReal_le_of_wordSwitching p hp₁ (S.frameLetter P) hβ
    (S.measurableSet_perimFrameSet ρ n m C₁ C₂ Cstar P T R)
    (S.frameFwd ρ n m C₁ C₂ Cstar P T R) (N₁ := m ^ #P) (pow_pos hm _)
    (fun ω hω => S.pow_card_le_card_frameFwd hω)
    (fun ω _ w hw i => by
      obtain ⟨_, _, _, _, hgood⟩ := (mem_filter.1 hw).2
      exact (hgood i).1) hinv
  rw [Fintype.card_fin] at hmain
  refine hmain.trans ?_
  have hfl : (⌊Real.exp (c * #P)⌋₊ : ℝ) ≤ Real.exp c ^ #P := by
    rw [mul_comm, Real.exp_nat_mul]
    exact Nat.floor_le (by positivity)
  have hmP : (0 : ℝ) < (m : ℝ) ^ #P := pow_pos (by exact_mod_cast hm) _
  calc (p / (1 - p) : ℝ) ^ #P * (⌊Real.exp (c * #P)⌋₊ : ℝ) / ((m ^ #P : ℕ) : ℝ)
      ≤ (p / (1 - p) : ℝ) ^ #P * Real.exp c ^ #P / (m : ℝ) ^ #P := by
        push_cast
        gcongr
    _ = ((p / (1 - p)) * Real.exp c / m) ^ #P := by simp only [div_pow, mul_pow]

end PerimSetup

end SandpileBall
