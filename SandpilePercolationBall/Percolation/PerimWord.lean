import SandpilePercolationBall.Percolation.PerimFrame
import SandpilePercolationBall.Percolation.PerimSwitching

/-!
# Choices of one bond at each position of a frame

For a frame `(P, T, R)` (see `PerimFrame`) the labeled positions `P` are enumerated by `Fin #P`.
A function `Fin #P → Fin q` chooses one of the `q` candidate bonds of the given class at each
position. Such a choice is *forward* for `ω` (`frameFwd`) if, for some certificate of `ω`, every
chosen bond is good for the potential of the certificate. Each configuration of the frame set has
at least `m ^ #P` forward choices (`pow_card_le_card_frameFwd`), and the candidate bonds at
distinct positions are distinct (`injective_frameLetter`).

The observed Green potentials of the charges of the candidate bonds (`frameCol`) and of the
charges at the sites of `T` (`poleSpan`, of dimension at most `#T`) are the vectors that enter the
relations between two choices.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

namespace PerimSetup

variable (S : PerimSetup d)

/-- The site of the `i`-th labeled position of a frame. -/
noncomputable def framePos (P : Finset (Site d × Fin S.L)) (i : Fin #P) : Site d :=
  (P.equivFin.symm i : Site d × Fin S.L).1

/-- The `k`-th candidate bond at the `i`-th labeled position of a frame. -/
noncomputable def frameLetter (P : Finset (Site d × Fin S.L)) (i : Fin #P) (k : Fin S.q) :
    Bond d :=
  S.letter (P.equivFin.symm i : Site d × Fin S.L).1 (P.equivFin.symm i : Site d × Fin S.L).2 k

theorem frameLetter_mem (P : Finset (Site d × Fin S.L)) (i : Fin #P) :
    ((S.framePos P i, (P.equivFin.symm i : Site d × Fin S.L).2) : Site d × Fin S.L) ∈ P :=
  (P.equivFin.symm i).2

/-- **Distinct bonds.** For pairwise separated positions, the candidate bonds at distinct
pairs (position, index) are distinct. -/
theorem injective_frameLetter {P : Finset (Site d × Fin S.L)}
    (hP : ∀ π ∈ P, ∀ π' ∈ P, π ≠ π' → SupSeparated S.K₀ π.1 π'.1) :
    Function.Injective fun x : Fin #P × Fin S.q => S.frameLetter P x.1 x.2 := by
  rintro ⟨i, k⟩ ⟨i', k'⟩ h
  simp only at h
  by_cases hi : i = i'
  · subst hi
    exact Prod.ext rfl (S.letter_injective _ _ h)
  · exfalso
    have hne : (P.equivFin.symm i : Site d × Fin S.L) ≠ P.equivFin.symm i' := fun h' =>
      hi (P.equivFin.symm.injective (Subtype.ext h'))
    have hsep := hP _ (P.equivFin.symm i).2 _ (P.equivFin.symm i').2 hne
    have h₂ : S.frameLetter P i k ∈ S.zone (P.equivFin.symm i' : Site d × Fin S.L).1 := by
      rw [h]
      exact S.letter_mem_zone _ _ k'
    exact Finset.disjoint_left.1 (S.disjoint_zone _ _ hsep) (S.letter_mem_zone _ _ k) h₂

open scoped Classical in
/-- The **forward choices** for `ω`: the choices of one candidate bond at each position all of
whose bonds are good for the potential of a certificate of `ω` for the frame. -/
noncomputable def frameFwd (ρ : Site d) (n m : ℕ) (C₁ C₂ Cstar : ℝ)
    (P : Finset (Site d × Fin S.L)) (T R : Finset (Site d)) (ω : Config d) :
    Finset (Fin #P → Fin S.q) :=
  univ.filter fun word => ∃ w A τ, S.IsPerimCert ρ n m C₁ C₂ Cstar ω P T R w A τ ∧
    ∀ i, S.IsGoodLetter ω (witnessPot S.l w A τ) (S.framePos P i) (S.frameLetter P i (word i))

/-- A configuration of the frame set has at least `m ^ #P` forward choices. -/
theorem pow_card_le_card_frameFwd {ρ : Site d} {n m : ℕ} {C₁ C₂ Cstar : ℝ}
    {P : Finset (Site d × Fin S.L)} {T R : Finset (Site d)} {ω : Config d}
    (hω : ω ∈ S.perimFrameSet ρ n m C₁ C₂ Cstar P T R) :
    m ^ #P ≤ #(S.frameFwd ρ n m C₁ C₂ Cstar P T R ω) := by
  classical
  obtain ⟨-, w, A, τ, hcert⟩ := hω
  set G : Fin #P → Finset (Fin S.q) := fun i => univ.filter fun k =>
    S.IsGoodLetter ω (witnessPot S.l w A τ) (S.framePos P i) (S.frameLetter P i k) with hG
  have hsub : Fintype.piFinset G ⊆ S.frameFwd ρ n m C₁ C₂ Cstar P T R ω := by
    intro word hword
    rw [Fintype.mem_piFinset] at hword
    simp only [frameFwd, mem_filter, mem_univ, true_and]
    exact ⟨w, A, τ, hcert, fun i => (mem_filter.1 (hword i)).2⟩
  refine le_trans ?_ (card_le_card hsub)
  rw [Fintype.card_piFinset]
  calc m ^ #P = m ^ #(univ : Finset (Fin #P)) := by rw [card_univ, Fintype.card_fin]
    _ ≤ ∏ i, #(G i) := by
        refine Finset.pow_card_le_prod _ _ _ fun i _ => ?_
        exact hcert.2.2.2.2 _ (S.frameLetter_mem P i)

/-- The observed Green potentials, at all positions, of the charge of the bond `e`. -/
noncomputable def frameCol (P : Finset (Site d × Fin S.L)) (ω : Config d) (e : Bond d) :
    Fin #P → Fin S.bsz → ℝ :=
  fun j => S.col ω (S.framePos P j) e

/-- The span of the observed Green potentials of the charges at the sites of `T`. -/
noncomputable def poleSpan (P : Finset (Site d × Fin S.L)) (T : Finset (Site d))
    (ω : Config d) : Submodule ℝ (Fin #P → Fin S.bsz → ℝ) :=
  Submodule.span ℝ ((fun y => fun j => S.obs ω (S.framePos P j) fun x => S.green ω x y) '' ↑T)

theorem finrank_poleSpan_le (P : Finset (Site d × Fin S.L)) (T : Finset (Site d))
    (ω : Config d) : Module.finrank ℝ (S.poleSpan P T ω) ≤ #T := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ)
    (T.image fun y => fun j => S.obs ω (S.framePos P j) fun x => S.green ω x y)
  rw [coe_image] at h
  exact h.trans card_image_le

end PerimSetup

end SandpileBall
