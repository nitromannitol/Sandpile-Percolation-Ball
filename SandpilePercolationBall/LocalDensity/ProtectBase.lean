import SandpilePercolationBall.LocalDensity.ProtectNeutral
import SandpilePercolationBall.LocalDensity.Props

/-!
# Nonzero sums of charges along a row have no compact potential

Let `e` be the first coordinate vector. The centers of the nonzero charges of an admissible list
form a row with spacing `b₀`. If `2 (m + 1) < b₀`, the cubes `Q_{m+1}(z)` of distinct centers are
disjoint, so on each of them the sum of the list agrees with the charge at that center. Under the
splitting of Proposition 3.5 with `b₀ = K m`, a nonzero sum therefore has no compact potential: the
charge at a center `z` is not in the lattice `L_z`.
-/

namespace SandpileBall

open Finset MeasureTheory

variable {d : ℕ}

open Classical in
/-- The centers of the nonzero charges of a list. -/
noncomputable def nonzeroCentres (P : ProtectSetup d) (s₀ j : ℕ) (start : Site d)
    (c : ℤ → Site d → ℤ) : Finset (Site d) :=
  ((patternPositions s₀ P.b₀ j).filter fun p => c p ≠ 0).image (patternCentre P start)

/-- The union of the sets `S_z = V ∩ Q_{m+1}(z)` over the centers of the nonzero charges. -/
noncomputable def nonzeroSupport (P : ProtectSetup d) (s₀ : ℕ) (ω : Config d) (j : ℕ)
    (start : Site d) (c : ℤ → Site d → ℤ) : Finset (Site d) :=
  (nonzeroCentres P s₀ j start c).biUnion fun z => cubeSites ω z (P.m + 1)

variable {P : ProtectSetup d} {s₀ j : ℕ} {start : Site d} {c : ℤ → Site d → ℤ}

theorem mem_nonzeroCentres {z : Site d} :
    z ∈ nonzeroCentres P s₀ j start c ↔
      ∃ p ∈ patternPositions s₀ P.b₀ j, c p ≠ 0 ∧ patternCentre P start p = z := by
  simp only [nonzeroCentres, mem_image, mem_filter, and_assoc]

section Coord

variable (hd : 0 < d) (he : P.e = Pi.single ⟨0, hd⟩ 1)
include he

/-- Along the first axis, the center of the position `p` is at `start₁ + p`. -/
theorem patternCentre_apply_zero (start : Site d) (p : ℤ) :
    patternCentre P start p ⟨0, hd⟩ = start ⟨0, hd⟩ + p := by
  simp [patternCentre, he]

/-- In the other coordinates, the center of every position agrees with `start`. -/
theorem patternCentre_apply_of_ne (start : Site d) (p : ℤ) {i : Fin d} (hi : (i : ℕ) ≠ 0) :
    patternCentre P start p i = start i := by
  have hi' : i ≠ ⟨0, hd⟩ := fun h => hi (by rw [h])
  simp [patternCentre, he, hi']

end Coord

/-- The centers of the nonzero charges form a row with spacing `b₀`: they agree in every
coordinate other than the first, and distinct centers are at distance at least `b₀` along the
first axis. -/
theorem isRow_nonzeroCentres (hd : 0 < d) {P : ProtectSetup d} (he : P.e = Pi.single ⟨0, hd⟩ 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (j : ℕ) (start : Site d) (c : ℤ → Site d → ℤ) :
    IsRow (nonzeroCentres P s₀ j start c) P.b₀ := by
  refine ⟨fun z hz y hy i hi => ?_, fun z hz y hy hzy => ⟨⟨0, hd⟩, ?_⟩⟩
  · obtain ⟨p, -, -, rfl⟩ := mem_nonzeroCentres.1 hz
    obtain ⟨q, -, -, rfl⟩ := mem_nonzeroCentres.1 hy
    rw [patternCentre_apply_of_ne hd he _ _ hi, patternCentre_apply_of_ne hd he _ _ hi]
  · obtain ⟨p, hp, -, rfl⟩ := mem_nonzeroCentres.1 hz
    obtain ⟨q, hq, -, rfl⟩ := mem_nonzeroCentres.1 hy
    rw [patternCentre_apply_zero hd he, patternCentre_apply_zero hd he, add_sub_add_left_eq_sub]
    exact le_abs_sub_of_mem_patternPositions hs₀ hp hq fun h => hzy (by rw [h])

variable {ω : Config d}

/-- **Disjoint cubes.** If `2 (m + 1) < b₀`, then on the cube `Q_{m+1}(z)` of the center `z` of
the position `p₀`, the sum of an admissible list is the charge `c p₀`: every other charge
vanishes off its own cube, which is disjoint from `Q_{m+1}(z)`. -/
theorem IsAdmissibleList.listPole_eq (hd : 0 < d) (he : P.e = Pi.single ⟨0, hd⟩ 1)
    (hm : 2 * (P.m + 1) < P.b₀) (hs₀ : 1 ≤ s₀) (hc : IsAdmissibleList P s₀ ω j start c)
    {p₀ : ℤ} (hp₀ : p₀ ∈ patternPositions s₀ P.b₀ j) {x : Site d}
    (hx : x ∈ siteCubeAt (patternCentre P start p₀) (P.m + 1)) :
    listPole P s₀ j c x = c p₀ x := by
  refine sum_eq_single p₀ (fun q hq hqp => (hc q hq).1.1 x fun hxq => ?_) fun h => absurd hp₀ h
  have h₁ := mem_siteCubeAt.1 hx ⟨0, hd⟩
  have h₂ := mem_siteCubeAt.1 hxq ⟨0, hd⟩
  rw [patternCentre_apply_zero hd he] at h₁ h₂
  have h₃ := le_abs_sub_of_mem_patternPositions hs₀ hq hp₀ hqp
  obtain ⟨h₁l, h₁r⟩ := abs_le.1 h₁
  obtain ⟨h₂l, h₂r⟩ := abs_le.1 h₂
  have h₄ : |q - p₀| ≤ 2 * ((P.m + 1 : ℕ) : ℤ) := abs_le.2 ⟨by linarith, by linarith⟩
  have h₅ : ((2 * (P.m + 1) : ℕ) : ℤ) < P.b₀ := by exact_mod_cast hm
  push_cast at h₄ h₅
  linarith

/-- **The sum has no compact potential.** Let `e` be the first coordinate vector, `b₀ = K m` and
`2 (m + 1) < b₀`, and assume the splitting of Proposition 3.5 for the configuration `ω`. Then for
an admissible list with a nonzero charge, the sum of the list restricted to the union of the sets
`S_z` over the centers of the nonzero charges has no compact potential. -/
theorem IsAdmissibleList.notMem_compactLattice (hd : 0 < d) {P : ProtectSetup d} {K : ℕ}
    (he : P.e = Pi.single ⟨0, hd⟩ 1) (hb₀ : P.b₀ = K * P.m) (hm : 2 * (P.m + 1) < P.b₀)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {ω : Config d} {j : ℕ} {start : Site d} {c : ℤ → Site d → ℤ}
    (hc : IsAdmissibleList P s₀ ω j start c)
    (hsplit : ∀ Z : Finset (Site d), IsRow Z (K * P.m) → (∀ z ∈ Z, shiftConfig z ω ∈ P.E) →
      ∀ f : Z.biUnion (fun z => cubeSites ω z (P.m + 1)) → ℤ,
        f ∈ compactLattice ω (Z.biUnion fun z => cubeSites ω z (P.m + 1)) →
        ∀ z (hz : z ∈ Z), (fun x : cubeSites ω z (P.m + 1) =>
          f ⟨x, Finset.mem_biUnion.2 ⟨z, hz, x.2⟩⟩) ∈ localLattice ω z P.m P.A)
    (hne : ∃ p ∈ patternPositions s₀ P.b₀ j, c p ≠ 0) :
    (fun x : nonzeroSupport P s₀ ω j start c => listPole P s₀ j c x) ∉
      compactLattice ω (nonzeroSupport P s₀ ω j start c) := by
  intro hmem
  obtain ⟨p₀, hp₀, hne₀⟩ := hne
  have hz₀ : patternCentre P start p₀ ∈ nonzeroCentres P s₀ j start c :=
    mem_nonzeroCentres.2 ⟨p₀, hp₀, hne₀, rfl⟩
  have hrow : IsRow (nonzeroCentres P s₀ j start c) (K * P.m) :=
    hb₀ ▸ isRow_nonzeroCentres hd he hs₀ j start c
  have hE : ∀ z ∈ nonzeroCentres P s₀ j start c, shiftConfig z ω ∈ P.E := by
    intro z hz
    obtain ⟨p, hp, hcp, rfl⟩ := mem_nonzeroCentres.1 hz
    exact ((hc p hp).2 hcp).2.1
  have hloc := hsplit _ hrow hE _ hmem _ hz₀
  refine ((hc p₀ hp₀).2 hne₀).2.2 ?_
  have heq : (fun x : cubeSites ω (patternCentre P start p₀) (P.m + 1) => c p₀ x) =
      fun x : cubeSites ω (patternCentre P start p₀) (P.m + 1) => listPole P s₀ j c x := by
    funext x
    refine (hc.listPole_eq hd he hm hs₀ hp₀ ?_).symm
    exact mem_siteCubeAt_iff_mem_latticeCube.2 (mem_cubeSites.1 x.2).1
  rw [heq]
  exact hloc

/-- **The sum has no compact potential, almost surely**, under `RowProperty`, for all patterns
with `b₀ = K m` and `m ≥ 1` and all admissible lists with a nonzero charge. -/
theorem RowProperty.ae_notMem_compactLattice {p : unitInterval} {A K : ℕ}
    {E : ℕ → Set (Config d)} (h : RowProperty d p A K E) (hd : 0 < d) :
    ∀ᵐ ω ∂percolation d p, ∀ P : ProtectSetup d, P.e = Pi.single ⟨0, hd⟩ 1 →
      P.b₀ = K * P.m → 1 ≤ P.m → P.A = A → P.E = E P.m → ∀ s₀, 1 ≤ s₀ →
      ∀ j start c, IsAdmissibleList P s₀ ω j start c →
        (∃ p ∈ patternPositions s₀ P.b₀ j, c p ≠ 0) →
        (fun x : nonzeroSupport P s₀ ω j start c => listPole P s₀ j c x) ∉
          compactLattice ω (nonzeroSupport P s₀ ω j start c) := by
  filter_upwards [h.split] with ω hω
  intro P he hb₀ hm hA hE s₀ hs₀ j start c hc hne
  have hK : 17 ≤ K := by
    have := h.lt
    omega
  have hbig : 2 * (P.m + 1) < P.b₀ := by
    rw [hb₀]
    calc 2 * (P.m + 1) < 17 * P.m := by omega
      _ ≤ K * P.m := Nat.mul_le_mul_right _ hK
  refine hc.notMem_compactLattice hd he hb₀ hbig hs₀ (fun Z hZ hZE f hf z hz => ?_) hne
  rw [hA]
  exact hω P.m Z hZ (fun z hz => hE ▸ hZE z hz) f hf z hz

end SandpileBall
