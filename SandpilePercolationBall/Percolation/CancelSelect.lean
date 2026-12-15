import SandpilePercolationBall.Percolation.CancelPerturb
import SandpilePercolationBall.Percolation.BondSupplyDrop
import SandpilePercolationBall.Green.SlotsPlacement

/-!
# The selection of bonds near target points

Let `sp i`, `i ∈ Fin J × Fin k`, be target points in `Q_{2 D²}(o')`. The supply condition gives,
near every target point and for a fixed neighborhood `U_a` of drops of the harmonic coordinates, a
mesh vertex `x_i` within sup-distance `D^{0.16}` such that the bond `(x_i, dir)` is open, `x_i ∈ V`,
the bond has a bypass of length at most `B`, and its drop lies in `U_a`. If these vertices lie in
`A'` and `B + 1 < d₀`, the bonds are unrevealed (`RevealData.mem_unrevealed_of_hasBypass`). If the
target points stay distinct when moved by at most `√d D^{0.16}`, the selection is injective, and it
extends to a splitting `τ : Π ≃ (Fin J × Fin k) ⊕ κ` of the unrevealed bonds whose selected bonds
are the `(x_i, dir)`.
-/

open Finset Function Metric

namespace SandpileBall

variable {d : ℕ}

namespace RevealData

variable (rd : RevealData d)

/-- **The selection of bonds near the target points.** -/
theorem exists_selection (sd : SupplyData d)
    (hsupply : ∀ (b : Fin sd.N) (p : Space d), (∀ i, |p i - rd.o' i| ≤ 2 * (rd.D : ℝ) ^ 2) →
      ∃ x : Site d, (∀ i, |(x i : ℝ) - p i| ≤ (rd.D : ℝ) ^ (0.16 : ℝ)) ∧
        (∀ i, (meshSpacing rd.D : ℤ) ∣ x i) ∧ rd.ω₀ (x, rd.dir) = true ∧
        x ∈ infiniteCluster rd.ω₀ ∧ HasBypass rd.ω₀ (x, rd.dir) rd.B ∧
        liftDrop rd.ω₀ (x, rd.dir) ∈ ball (sd.ζ b) (sd.r b))
    (b : Fin sd.N) {J k : ℕ} (sp : Fin J × Fin k → Space d)
    (hsp : ∀ i j, |sp i j - rd.o' j| ≤ 2 * (rd.D : ℝ) ^ 2)
    (hcube : ∀ i, ∀ x : Site d, ‖toEuclidean x - sp i‖ ≤ √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ) →
      x ∈ rd.A')
    (hB : rd.B + 1 < meshSpacing rd.D)
    (hinj : ∀ y : Fin J × Fin k → Space d,
      (∀ i, ‖y i - sp i‖ ≤ √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ)) → Injective y)
    (hU : CoordinateLiftsUnique rd.ω₀) {z : Site d} {Φ₀ : Site d → Space d}
    (hΦ₀ : IsCoordinateLift rd.ω₀ z Φ₀) :
    ∃ (κ : Type) (τ : rd.unrevealed ≃ (Fin J × Fin k) ⊕ κ),
      (∀ i, rd.ω₀ (rd.selected τ i) = true) ∧
      (∀ i, ‖rd.unrevealedPos (rd.selected τ i) - sp i‖ ≤
        √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ)) ∧
      ∀ i, bondIncr Φ₀ (rd.selected τ i) ∈ ball (sd.ζ b) (sd.r b) := by
  classical
  choose x hx using fun i => hsupply b (sp i) (hsp i)
  have hpos : ∀ i, ‖toEuclidean (x i) - sp i‖ ≤ √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ) :=
    fun i => norm_sub_le_sqrt_mul_of_abs_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      fun j => by simpa only [PiLp.sub_apply, toEuclidean_apply] using (hx i).1 j
  have hmem : ∀ i, (x i, rd.dir) ∈ rd.unrevealed := fun i =>
    rd.mem_unrevealed_of_hasBypass (hcube i _ (hpos i)) (hx i).2.1 (hx i).2.2.2.1
      (hx i).2.2.2.2.1 hB
  set sel : Fin J × Fin k → rd.unrevealed := fun i => ⟨(x i, rd.dir), hmem i⟩ with hsel
  have hinj' : Injective sel := by
    intro i j hij
    apply hinj _ hpos
    simp only [hsel, Subtype.mk.injEq, Prod.mk.injEq] at hij
    simp only [hij.1]
  set E : (Fin J × Fin k) ⊕ {q : rd.unrevealed // q ∉ Set.range sel} ≃ rd.unrevealed :=
    (Equiv.sumCongr (Equiv.ofInjective sel hinj') (Equiv.refl _)).trans
      (Equiv.sumCompl fun q => q ∈ Set.range sel) with hE
  have hselτ : ∀ i, rd.selected E.symm i = sel i := fun i => by
    simp only [selected, Equiv.symm_symm, hE, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl, Equiv.ofInjective_apply]
  refine ⟨_, E.symm, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hselτ]
    exact (hx i).2.2.1
  · rw [hselτ]
    exact hpos i
  · rw [hselτ]
    obtain ⟨h₁, h₂⟩ := rd.mem_infiniteCluster_of_mem_unrevealed (sel i)
    have := liftDrop_eq hU hΦ₀ h₁ h₂
    simp only [hsel] at this h₁ h₂ ⊢
    rw [bondIncr, ← this]
    exact (hx i).2.2.2.2.2

end RevealData

end SandpileBall
