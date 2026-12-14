import SandpilePercolationBall.LocalDensity.UniqueOriginalPairing

/-!
# The equation for the difference of two solutions

Let `ω₁` and `ω₂` agree off two distinct bonds `j₁, j₂`, with `j₁` open only in `ω₁` and `j₂`
open only in `ω₂`. For any `w₁, w₂`,

  `-Δ_{ω₁} (w₂ - w₁) = (D_{j₁} w₂) b_{j₁} - (D_{j₂} w₂) b_{j₂} + (Δ_{ω₁} w₁ - Δ_{ω₂} w₂)`.

If `w_i` solves the Dirichlet problem in `ω_i` on a common finite set `D` of sites of both infinite
clusters, then the last term vanishes on `D`, and `w₂ - w₁` vanishes off `D`. This is the relation
`IsDipoleRelation` with reference `ω₁`, `c₁ = D_{j₁} w₂` and `c₂ = -D_{j₂} w₂`.

## Main statements

* `laplacian_sub_eq_of_two_flips`: the identity above.
* `isDipoleRelation_killedPotential_of_two_flips`: the relation for two Dirichlet solutions.
-/

namespace SandpileBall

variable {d : ℕ} {ω₁ ω₂ : Config d} {j₁ j₂ : Bond d}

/-- **Two configurations differing at two bonds.** If `ω₁` and `ω₂` agree off the distinct bonds
`j₁, j₂`, with `j₁` open only in `ω₁` and `j₂` open only in `ω₂`, then for all `w₁, w₂`,
`-Δ_{ω₁} (w₂ - w₁) = (D_{j₁} w₂) b_{j₁} - (D_{j₂} w₂) b_{j₂} + (Δ_{ω₁} w₁ - Δ_{ω₂} w₂)`. -/
theorem laplacian_sub_eq_of_two_flips (hj : j₁ ≠ j₂) (h₁ : ω₁ j₁ = true) (h₁' : ω₂ j₁ = false)
    (h₂ : ω₁ j₂ = false) (h₂' : ω₂ j₂ = true) (hagree : ∀ j, j ≠ j₁ → j ≠ j₂ → ω₁ j = ω₂ j)
    (w₁ w₂ : Site d → ℝ) (x : Site d) :
    laplacian ω₁ (fun y => w₂ y - w₁ y) x =
      bondDiff w₂ j₁ * bondDipole j₁ x + -bondDiff w₂ j₂ * bondDipole j₂ x +
        (laplacian ω₂ w₂ x - laplacian ω₁ w₁ x) := by
  classical
  have hJ : ∀ j ∉ ({j₁, j₂} : Finset (Bond d)), ω₁ j = ω₂ j := fun j hjJ => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjJ
    exact hagree j hjJ.1 hjJ.2
  have hflip := laplacian_eq_add_sum_flipSign hJ w₂ x
  rw [Finset.sum_pair hj] at hflip
  have hσ₁ : flipSign ω₂ ω₁ j₁ = 1 := by simp [flipSign, h₁, h₁']
  have hσ₂ : flipSign ω₂ ω₁ j₂ = -1 := by simp [flipSign, h₂, h₂']
  rw [hσ₁, hσ₂] at hflip
  rw [laplacian_sub_apply, hflip]
  ring

/-- **The relation for two Dirichlet solutions.** Let `ω₁` and `ω₂` agree off the distinct bonds
`j₁, j₂`, with `j₁` open only in `ω₁` and `j₂` open only in `ω₂`, let `D` be a finite set of sites
of both infinite clusters, and let `w_i` solve `-Δ w = f` on `D` in `ω_i` with zero values outside.
On every large enough finite set,
`-Δ_{ω₁} (w₂ - w₁) = (D_{j₁} w₂) b_{j₁} - (D_{j₂} w₂) b_{j₂} + h` with
`h = Δ_{ω₁} w₁ - Δ_{ω₂} w₂`, and `h` vanishes on `D`. -/
theorem isDipoleRelation_killedPotential_of_two_flips (hj : j₁ ≠ j₂) (h₁ : ω₁ j₁ = true)
    (h₁' : ω₂ j₁ = false) (h₂ : ω₁ j₂ = false) (h₂' : ω₂ j₂ = true)
    (hagree : ∀ j, j ≠ j₁ → j ≠ j₂ → ω₁ j = ω₂ j) {D B : Finset (Site d)}
    (hD₁ : (D : Set (Site d)) ⊆ infiniteCluster ω₁)
    (hD₂ : (D : Set (Site d)) ⊆ infiniteCluster ω₂) (f : Site d → ℝ) (hDB : D ⊆ B)
    (hexit : exitSet ω₁ D ⊆ B) (hx₁ : j₁.1 ∈ B) (hy₁ : j₁.1 + unitVec j₁.2 ∈ B)
    (hx₂ : j₂.1 ∈ B) (hy₂ : j₂.1 + unitVec j₂.2 ∈ B) :
    IsDipoleRelation ω₁ D B (fun y => killedPotential ω₂ D f y - killedPotential ω₁ D f y)
        (fun x => laplacian ω₂ (killedPotential ω₂ D f) x -
          laplacian ω₁ (killedPotential ω₁ D f) x)
        j₁ j₂ (bondDiff (killedPotential ω₂ D f) j₁) (-bondDiff (killedPotential ω₂ D f) j₂) ∧
      ∀ x ∈ D, laplacian ω₂ (killedPotential ω₂ D f) x -
        laplacian ω₁ (killedPotential ω₁ D f) x = 0 := by
  refine ⟨⟨fun x hx => ?_, hDB, hexit, hx₁, hy₁, hx₂, hy₂, fun x _ =>
    laplacian_sub_eq_of_two_flips hj h₁ h₁' h₂ h₂' hagree _ _ x⟩, fun x hx => ?_⟩
  · simp only [killedPotential_eq_zero_of_notMem f hx, sub_zero]
  · rw [laplacian_killedPotential hD₂ f hx, laplacian_killedPotential hD₁ f hx, sub_self]

end SandpileBall
