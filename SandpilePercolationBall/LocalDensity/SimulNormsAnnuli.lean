import SandpilePercolationBall.Percolation.Uniqueness

/-!
# Nested annuli about the starts of a list

Let `Z` be a finite set of sites (the starts), `D, L₀` positive integers and `i` an integer.
The set `A_i` is the union over `z ∈ Z` of the sup-norm annuli
`{x : D + i L₀ ≤ |x - z|_∞ ≤ 2 D - i L₀}`.

* *Nesting.* `A_{i+1} ⊆ A_i`; more precisely, the cube `Q_{L₀}(x)` of every `x ∈ A_{i+1}` lies
  in `A_i`, since moving by at most `L₀` in sup norm changes `|x - z|_∞` by at most `L₀`.
* *Avoidance.* If `x` lies within sup distance `ρ` of a start `z₀`, with `ρ + K < D`, and every
  other start is at sup distance more than `2 D + K + ρ` from `z₀`, then `x` is at sup distance
  more than `K` from every `A_i`. Indeed the annuli about `z₀` have inner radius at least `D`,
  and those about the other starts lie in their cubes of radius `2 D`.
* *Bonds.* `E_i` is the set of open bonds with initial site in the infinite cluster `V` and an
  endpoint within sup distance `K` of `A_i`. It is finite, since `A_i` lies in the cubes of
  radius `2 D` about the starts, and decreasing in `i`. If `e₀ ∈ E_{i+1}`, then its initial site
  `x₀` lies within `K + 1` of `A_{i+1}`, so `Q_ρ(x₀) ⊆ A_i` when `ρ + K + 1 ≤ L₀`, and every
  open bond of `V` with an endpoint in `Q_ρ(x₀)` belongs to `E_i`.

## Main definitions

* `annulusUnion Z D L₀ i`: the union `A_i` of the annuli about the starts.
* `annulusNbhd Z D L₀ K i`: the sites within sup distance `K` of `A_i`.
* `annulusBonds ω Z D L₀ K i`: the finite set `E_i` of open bonds of `V` meeting
  `annulusNbhd Z D L₀ K i`.

## Main statements

* `annulusUnion_succ_subset`, `annulusUnion_anti`: the annuli decrease.
* `latticeCube_subset_annulusUnion`: `Q_{L₀}(x) ⊆ A_i` for `x ∈ A_{i+1}`.
* `notMem_annulusNbhd`: sites near a start avoid the neighbourhoods of all annuli.
* `annulusBonds_succ_subset`, `annulusBonds_anti`: the bonds decrease.
* `latticeCube_subset_annulusUnion_of_mem_annulusBonds`,
  `mem_annulusBonds_of_mem_annulusBonds_succ`: the neighbourhood of a bond of `E_{i+1}`.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### The annuli -/

section Annuli

variable {Z : Finset (Site d)} {D L₀ K : ℕ}

/-- The union `A_i` over the starts `z ∈ Z` of the sup-norm annuli
`{x : D + i L₀ ≤ |x - z|_∞ ≤ 2 D - i L₀}`. -/
def annulusUnion (Z : Finset (Site d)) (D L₀ i : ℕ) : Set (Site d) :=
  {x | ∃ z ∈ Z, (∀ k, |x k - z k| ≤ 2 * (D : ℤ) - i * L₀) ∧ ∃ k, (D : ℤ) + i * L₀ ≤ |x k - z k|}

/-- Moving by at most `L₀` in sup norm from a point of `A_{i+1}` stays in `A_i`. -/
theorem latticeCube_subset_annulusUnion {i : ℕ} {x : Site d}
    (hx : x ∈ annulusUnion Z D L₀ (i + 1)) : latticeCube x L₀ ⊆ annulusUnion Z D L₀ i := by
  obtain ⟨z, hz, hle, k, hk⟩ := hx
  intro y hy
  refine ⟨z, hz, fun j => ?_, k, ?_⟩
  · have h₁ := hle j
    have h₂ := abs_sub_abs_le_abs_sub (y j - z j) (x j - z j)
    have h₃ := hy j
    rw [sub_sub_sub_cancel_right] at h₂
    push_cast at h₁ ⊢
    linarith
  · have h₂ := abs_sub_abs_le_abs_sub (x k - z k) (y k - z k)
    have h₃ := hy k
    rw [sub_sub_sub_cancel_right] at h₂
    have h₄ : |x k - y k| = |y k - x k| := abs_sub_comm _ _
    push_cast at hk ⊢
    linarith

/-- `A_{i+1} ⊆ A_i`. -/
theorem annulusUnion_succ_subset (i : ℕ) :
    annulusUnion Z D L₀ (i + 1) ⊆ annulusUnion Z D L₀ i :=
  fun x hx => latticeCube_subset_annulusUnion hx (center_mem_latticeCube x L₀)

/-- The annuli decrease: `A_j ⊆ A_i` for `i ≤ j`. -/
theorem annulusUnion_anti : Antitone (annulusUnion Z D L₀) :=
  antitone_nat_of_succ_le annulusUnion_succ_subset

/-- The sites within sup distance `K` of `A_i`. -/
def annulusNbhd (Z : Finset (Site d)) (D L₀ K i : ℕ) : Set (Site d) :=
  {x | ∃ a ∈ annulusUnion Z D L₀ i, x ∈ latticeCube a K}

theorem annulusUnion_subset_annulusNbhd (i : ℕ) :
    annulusUnion Z D L₀ i ⊆ annulusNbhd Z D L₀ K i :=
  fun x hx => ⟨x, hx, center_mem_latticeCube x K⟩

/-- The neighbourhoods decrease: `annulusNbhd … (i + 1) ⊆ annulusNbhd … i`. -/
theorem annulusNbhd_succ_subset (i : ℕ) :
    annulusNbhd Z D L₀ K (i + 1) ⊆ annulusNbhd Z D L₀ K i :=
  fun _ ⟨a, ha, hxa⟩ => ⟨a, annulusUnion_succ_subset i ha, hxa⟩

/-- The `K`-neighbourhood of `A_i` lies in the cubes of radius `2 D + K` about the starts. -/
theorem annulusNbhd_subset (i : ℕ) :
    annulusNbhd Z D L₀ K i ⊆ ⋃ z ∈ Z, latticeCube z (2 * D + K) := by
  rintro x ⟨a, ⟨z, hz, hle, -⟩, hxa⟩
  refine Set.mem_biUnion hz fun j => ?_
  have h₁ := hle j
  have h₂ := hxa j
  have h₃ := abs_sub_le (x j) (a j) (z j)
  push_cast at h₁ ⊢
  have h₄ : (0 : ℤ) ≤ i * L₀ := by positivity
  linarith

/-- **Avoidance.** Let `x` lie within sup distance `ρ` of a start `z₀ ∈ Z`, with `ρ + K < D`, and
let every other start lie outside the cube of radius `2 D + K + ρ` about `z₀`. Then `x` is at sup
distance more than `K` from every annulus union `A_i`. -/
theorem notMem_annulusNbhd {z₀ x : Site d} {ρ : ℕ} (hρK : ρ + K < D)
    (hZ : ∀ z ∈ Z, z ≠ z₀ → z ∉ latticeCube z₀ (2 * D + K + ρ)) (hx : x ∈ latticeCube z₀ ρ)
    (i : ℕ) : x ∉ annulusNbhd Z D L₀ K i := by
  rintro ⟨a, ⟨z, hz, hle, k, hk⟩, hxa⟩
  have h₀ : (0 : ℤ) ≤ i * L₀ := by positivity
  by_cases hzz : z = z₀
  · subst hzz
    have h₁ := hxa k
    have h₂ := hx k
    have h₃ := abs_sub_le (a k) (x k) (z k)
    rw [abs_sub_comm] at h₁
    have hρK' : (ρ : ℤ) + K < D := by exact_mod_cast hρK
    linarith
  · refine hZ z hz hzz fun j => ?_
    have h₁ := hle j
    have h₂ := hxa j
    have h₃ := hx j
    have h₄ := abs_sub_le (z j) (a j) (z₀ j)
    have h₅ := abs_sub_le (a j) (x j) (z₀ j)
    rw [abs_sub_comm] at h₁ h₂
    push_cast at h₁ ⊢
    linarith

end Annuli

/-! ### The bonds meeting the neighbourhoods of the annuli -/

section Bonds

variable {ω : Config d} {Z : Finset (Site d)} {D L₀ K : ℕ}

/-- The set of open bonds with initial site in the infinite cluster and an endpoint within sup
distance `K` of `A_i`. -/
def annulusBondSet (ω : Config d) (Z : Finset (Site d)) (D L₀ K i : ℕ) : Set (Bond d) :=
  {e | ω e = true ∧ e.1 ∈ infiniteCluster ω ∧
    (e.1 ∈ annulusNbhd Z D L₀ K i ∨ e.1 + unitVec e.2 ∈ annulusNbhd Z D L₀ K i)}

/-- The bonds meeting the `K`-neighbourhood of `A_i` form a finite set. -/
theorem annulusBondSet_finite (ω : Config d) (Z : Finset (Site d)) (D L₀ K i : ℕ) :
    (annulusBondSet ω Z D L₀ K i).Finite := by
  refine ((Set.Finite.biUnion Z.finite_toSet fun z _ => finite_latticeCube z (2 * D + K + 1)).prod
    (Set.finite_univ (α := Fin d))).subset ?_
  rintro e ⟨-, -, he⟩
  refine ⟨?_, Set.mem_univ _⟩
  rcases he with he | he
  · obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.1 (annulusNbhd_subset i he)
    exact Set.mem_biUnion hz (latticeCube_mono (by omega) hzx)
  · obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.1 (annulusNbhd_subset i he)
    refine Set.mem_biUnion hz fun j => ?_
    have h₁ := hzx j
    have h₂ := abs_unitVec_apply_le e.2 j
    have h₃ := abs_sub_le (e.1 j) (e.1 j + unitVec e.2 j) (z j)
    simp only [Pi.add_apply] at h₁
    rw [show e.1 j - (e.1 j + unitVec e.2 j) = -unitVec e.2 j by ring, abs_neg] at h₃
    push_cast at h₁ ⊢
    linarith

/-- The finite set `E_i` of open bonds with initial site in the infinite cluster and an endpoint
within sup distance `K` of `A_i`. -/
noncomputable def annulusBonds (ω : Config d) (Z : Finset (Site d)) (D L₀ K i : ℕ) :
    Finset (Bond d) :=
  (annulusBondSet_finite ω Z D L₀ K i).toFinset

theorem mem_annulusBonds {i : ℕ} {e : Bond d} :
    e ∈ annulusBonds ω Z D L₀ K i ↔ ω e = true ∧ e.1 ∈ infiniteCluster ω ∧
      (e.1 ∈ annulusNbhd Z D L₀ K i ∨ e.1 + unitVec e.2 ∈ annulusNbhd Z D L₀ K i) :=
  Set.Finite.mem_toFinset _

/-- `E_{i+1} ⊆ E_i`. -/
theorem annulusBonds_succ_subset (i : ℕ) :
    annulusBonds ω Z D L₀ K (i + 1) ⊆ annulusBonds ω Z D L₀ K i := by
  intro e he
  obtain ⟨hω, hV, h⟩ := mem_annulusBonds.1 he
  exact mem_annulusBonds.2 ⟨hω, hV, h.imp (annulusNbhd_succ_subset i ·)
    (annulusNbhd_succ_subset i ·)⟩

/-- The bonds decrease: `E_j ⊆ E_i` for `i ≤ j`. -/
theorem annulusBonds_anti : Antitone (annulusBonds ω Z D L₀ K) :=
  antitone_nat_of_succ_le annulusBonds_succ_subset

/-- **The neighbourhood of a bond of `E_{i+1}` lies in `A_i`.** If `e₀ ∈ E_{i+1}` and
`ρ + K + 1 ≤ L₀`, then the cube `Q_ρ` about the initial site of `e₀` lies in `A_i`. -/
theorem latticeCube_subset_annulusUnion_of_mem_annulusBonds {i ρ : ℕ} {e₀ : Bond d}
    (he₀ : e₀ ∈ annulusBonds ω Z D L₀ K (i + 1)) (hρ : ρ + K + 1 ≤ L₀) :
    latticeCube e₀.1 ρ ⊆ annulusUnion Z D L₀ i := by
  obtain ⟨-, -, h⟩ := mem_annulusBonds.1 he₀
  have hnear : ∃ a ∈ annulusUnion Z D L₀ (i + 1), e₀.1 ∈ latticeCube a (K + 1) := by
    rcases h with ⟨a, ha, hxa⟩ | ⟨a, ha, hxa⟩
    · exact ⟨a, ha, latticeCube_mono (by omega) hxa⟩
    · refine ⟨a, ha, fun j => ?_⟩
      have h₁ := hxa j
      have h₂ := abs_unitVec_apply_le e₀.2 j
      have h₃ := abs_sub_le (e₀.1 j) (e₀.1 j + unitVec e₀.2 j) (a j)
      simp only [Pi.add_apply] at h₁
      rw [show e₀.1 j - (e₀.1 j + unitVec e₀.2 j) = -unitVec e₀.2 j by ring, abs_neg] at h₃
      push_cast
      linarith
  obtain ⟨a, ha, hxa⟩ := hnear
  intro y hy
  refine latticeCube_subset_annulusUnion ha fun j => ?_
  have h₁ := hxa j
  have h₂ := hy j
  have h₃ := abs_sub_le (y j) (e₀.1 j) (a j)
  have hρ' : (ρ : ℤ) + K + 1 ≤ L₀ := by exact_mod_cast hρ
  push_cast at h₁
  linarith

/-- **Bonds near a bond of `E_{i+1}` belong to `E_i`.** If `e₀ ∈ E_{i+1}` and `ρ + K + 1 ≤ L₀`,
then every open bond with initial site in the infinite cluster and an endpoint in the cube `Q_ρ`
about the initial site of `e₀` belongs to `E_i`. -/
theorem mem_annulusBonds_of_mem_annulusBonds_succ {i ρ : ℕ} {e₀ e : Bond d}
    (he₀ : e₀ ∈ annulusBonds ω Z D L₀ K (i + 1)) (hρ : ρ + K + 1 ≤ L₀) (he : ω e = true)
    (heV : e.1 ∈ infiniteCluster ω)
    (hx : e.1 ∈ latticeCube e₀.1 ρ ∨ e.1 + unitVec e.2 ∈ latticeCube e₀.1 ρ) :
    e ∈ annulusBonds ω Z D L₀ K i := by
  have hsub := latticeCube_subset_annulusUnion_of_mem_annulusBonds he₀ hρ
  exact mem_annulusBonds.2 ⟨he, heV, hx.imp (fun h => annulusUnion_subset_annulusNbhd i (hsub h))
    (fun h => annulusUnion_subset_annulusNbhd i (hsub h))⟩

end Bonds

end SandpileBall
