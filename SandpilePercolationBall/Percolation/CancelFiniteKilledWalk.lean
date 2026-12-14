import SandpilePercolationBall.Green.CancelWalk
import SandpilePercolationBall.LocalDensity.Props

/-!
# The walk system of the selected bits for a Dirichlet solution

Section 5 of the proof, paragraph "Mixed differences", display `(walk)`, for the phases of
Section 3.3. Fix a reveal with reference `ω₀`, a finite set `D` of sites of the infinite cluster
`V` of `ω₀`, and a family `H ω` of functions such that, for every completion `ω`, `H ω = H ω₀`
off `D` and `L_ω H ω = L_{ω₀} H ω₀` on `D`. Write `G_D` for the killed inverse of `L_{ω₀}` on `D`
and `σ q = [ω q] - [ω₀ q]`. By the flip formula, `H ω = H ω₀ - ∑_q σ q (D_q H ω) G_D b_q`, and
pairing with a weight `φ` on a finite set `Q`, by the symmetry of `G_D`,

  `∑_{x ∈ Q} φ x (H ω x - H ω₀ x) = -∑_q σ q (D_q H ω) D_q G_D (φ 1_Q)`
  (`sum_mul_sub_eq_of_flip_dirichlet`).

The drops `D_q H ω` solve the drop system with the killed kernel `K^D i j = D_i G_D b_j`, which is
symmetric (`killedKernel_comm`). As in `RevealData.walk_phase`, with `K^D` in place of the mixed
kernel and the drops `U⁰ = D G_D (φ 1_Q)` in place of `D u`, the signed changed drops
`Z X b = σ_b [X b] D_b H(ω_X)` solve the walk system, and the pairing is
`∑_{x ∈ Q} φ x H(ω_X) x = ∑_{x ∈ Q} φ x H(ω₂) x - ∑_b U₂ b Z X b`
(`RevealData.walk_phase_dirichlet`).

The tangent solution satisfies these hypotheses with `D` the cluster sites of a Euclidean ball:
the completions share the infinite cluster of `ω₀`, hence this domain.

## Main statements

* `SandpileBall.killedKernel_comm`: the symmetry of the killed kernel.
* `SandpileBall.sum_mul_sub_eq_of_flip_dirichlet`: the change of a pairing with `H`.
* `SandpileBall.RevealData.walk_phase_dirichlet`: the walk system of the selected bits.
* `SandpileBall.RevealData.tangentSolution_completion_of_notMem`,
  `SandpileBall.RevealData.laplacian_tangentSolution_completion`: the tangent solution satisfies
  the hypotheses of `RevealData.walk_phase_dirichlet`.
-/

open Finset Function

namespace SandpileBall

variable {d : ℕ}

section Killed

variable {ω : Config d} {D : Finset (Site d)}

/-- Pairing with the dipole of a bond: if `u` vanishes off `D`, then
`∑_{x ∈ D} b_i x u x = D_i u`. -/
theorem sum_bondDipole_mul_of_notMem {u : Site d → ℝ} (hu : ∀ x, x ∉ D → u x = 0)
    (i : Bond d) : ∑ x ∈ D, bondDipole i x * u x = bondDiff u i := by
  have h : ∀ a, (if a ∈ D then u a else 0) = u a := fun a => by
    by_cases ha : a ∈ D
    · simp only [ha, ↓reduceIte]
    · simp only [ha, ↓reduceIte, hu a ha]
  simp only [bondDipole, dipole, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', h, bondDiff]

/-- **Symmetry of the killed kernel.** On a finite set `D` of sites of the infinite cluster,
`K^D i j = K^D j i`. -/
theorem killedKernel_comm (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (i j : Bond d) :
    killedKernel ω D i j = killedKernel ω D j i := by
  have hv : ∀ f : Site d → ℝ, ∀ x, x ∉ D → killedPotential ω D f x = 0 := fun f _ hx =>
    killedPotential_eq_zero_of_notMem f hx
  rw [killedKernel, killedKernel, ← sum_bondDipole_mul_of_notMem (hv (bondDipole j)) i,
    ← sum_bondDipole_mul_of_notMem (hv (bondDipole i)) j]
  exact sum_mul_killedPotential_comm hD _ _

/-- Pairing a killed dipole potential with a weight `φ` on a finite set `Q`:
`∑_{x ∈ Q} φ x G_D b_j x = D_j G_D (φ 1_Q)`. -/
theorem sum_mul_killedPotential_bondDipole (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (Q : Finset (Site d)) (φ : Site d → ℝ) (j : Bond d) :
    ∑ x ∈ Q, φ x * killedPotential ω D (bondDipole j) x =
      bondDiff (killedPotential ω D fun x => if x ∈ Q then φ x else 0) j := by
  set φQ : Site d → ℝ := fun x => if x ∈ Q then φ x else 0 with hφQ
  set u := killedPotential ω D (bondDipole j) with hu
  have h₁ : ∑ x ∈ Q ∩ D, φ x * u x = ∑ x ∈ Q, φ x * u x :=
    sum_subset inter_subset_left fun x hxQ hx => by
      rw [hu, killedPotential_eq_zero_of_notMem _ fun hxD => hx (mem_inter.2 ⟨hxQ, hxD⟩),
        mul_zero]
  have h₂ : ∑ x ∈ Q ∩ D, φQ x * u x = ∑ x ∈ D, φQ x * u x :=
    sum_subset inter_subset_right fun x hxD hx => by
      have hxQ : x ∉ Q := fun hxQ => hx (mem_inter.2 ⟨hxQ, hxD⟩)
      simp only [φQ, hxQ, ↓reduceIte, zero_mul]
  calc ∑ x ∈ Q, φ x * u x
      = ∑ x ∈ Q ∩ D, φQ x * u x := h₁.symm.trans (sum_congr rfl fun x hx => by
        simp only [φQ, (mem_inter.1 hx).1, ↓reduceIte])
    _ = ∑ x ∈ D, bondDipole j x * killedPotential ω D φQ x :=
        h₂.trans (sum_mul_killedPotential_comm hD _ _)
    _ = bondDiff (killedPotential ω D φQ) j :=
        sum_bondDipole_mul_of_notMem (fun _ hx => killedPotential_eq_zero_of_notMem _ hx) j

variable {ι : Type*} [Fintype ι] {e : ι → Bond d} {ω' : Config d}

/-- **The change of a pairing, Dirichlet version.** Let `D` be a finite set of sites of the
infinite cluster of `ω`, let `ω'` agree with `ω` off the range of the injective family `e`, and
let `H`, `H'` agree off `D` with `L_{ω'} H' = L_ω H` on `D`. Then for a weight `φ` on a finite
set `Q`, `∑_{x ∈ Q} φ x H' x - ∑_{x ∈ Q} φ x H x = -∑_q σ q (D_{e q} H') D_{e q} G_D (φ 1_Q)`,
where `σ q = [ω' (e q)] - [ω (e q)]`. -/
theorem sum_mul_sub_eq_of_flip_dirichlet (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (he : Injective e) (hJ : ∀ j ∉ Set.range e, ω' j = ω j) {H H' : Site d → ℝ}
    (hext : ∀ x, x ∉ D → H' x = H x) (hL : ∀ x ∈ D, laplacian ω' H' x = laplacian ω H x)
    (Q : Finset (Site d)) (φ : Site d → ℝ) :
    ∑ x ∈ Q, φ x * H' x - ∑ x ∈ Q, φ x * H x =
      -∑ q, flipSign ω ω' (e q) * bondDiff H' (e q) *
        bondDiff (killedPotential ω D fun x => if x ∈ Q then φ x else 0) (e q) := by
  have hflip : ∀ x, H' x - H x = -∑ q, flipSign ω ω' (e q) * bondDiff H' (e q) *
      killedPotential ω D (bondDipole (e q)) x := fun x => by
    rw [flip_formula_dirichlet hD (forall_notMem_image_univ hJ) hext hL x,
      sum_image fun p _ q _ h => he h]
    ring
  calc ∑ x ∈ Q, φ x * H' x - ∑ x ∈ Q, φ x * H x
      = ∑ x ∈ Q, φ x * (H' x - H x) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by ring
    _ = -∑ q, flipSign ω ω' (e q) * bondDiff H' (e q) *
          ∑ x ∈ Q, φ x * killedPotential ω D (bondDipole (e q)) x := by
        simp only [hflip, mul_neg, sum_neg_distrib, mul_sum]
        rw [sum_comm]
        exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    _ = _ := by simp only [sum_mul_killedPotential_bondDipole hD]

end Killed

/-! ### The walk system -/

/-- **The walk system of the selected bits, Dirichlet version.** Let `D` be a finite set of sites
of the infinite cluster of the reference, and let `H ω` agree with `H ω₀` off `D` and satisfy
`L_ω H ω = L_{ω₀} H ω₀` on `D` for every completion `ω`. Let `K` be the killed kernel of the
reference on the unrevealed positions, `s₂` the changes of the second reference, and suppose
`I + K diag s₂` invertible. With `K₂ = dropSolve K s₂ K`, `U₂ = dropSolve K s₂ U⁰` for the drops
`U⁰ = D G_D (φ 1_Q)` of the killed potential of a weight `φ` on `Q`, and `σ_b = ±1` the change
of the selected bit `b` if flipped, suppose `1 + σ_b K₂ b b ≠ 0`. Then the signed changed drops
`Z X b = σ_b [X b] D_b H(ω_X)` satisfy `Z X b = t b [X b] (D_b H(ω₂) - ∑_{b' ≠ b} K₂ b b' Z X b')`
with `t b = σ_b / (1 + σ_b K₂ b b)`, and
`∑_{x ∈ Q} φ x H(ω_X) x = ∑_{x ∈ Q} φ x H(ω₂) x + ∑_b (-U₂ b) Z X b`. -/
theorem RevealData.walk_phase_dirichlet (rd : RevealData d) {J k : ℕ} {κ : Type*}
    (τ : rd.unrevealed ≃ (Fin J × Fin k) ⊕ κ) (y : κ → Bool)
    {Dc : Finset (Site d)} (hD : (Dc : Set (Site d)) ⊆ infiniteCluster rd.ω₀)
    {H : Config d → Site d → ℝ}
    (hext : ∀ x : rd.unrevealed → Bool, ∀ z, z ∉ Dc → H (rd.completion x) z = H rd.ω₀ z)
    (hL : ∀ x : rd.unrevealed → Bool, ∀ z ∈ Dc,
      laplacian (rd.completion x) (H (rd.completion x)) z = laplacian rd.ω₀ (H rd.ω₀) z)
    (Q : Finset (Site d)) (φ : Site d → ℝ)
    (hA : IsUnit (dropMatrix (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)).det)
    (ht : ∀ i, 1 + (if rd.ω₀ (rd.selected τ i) then -1 else 1) *
      dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => killedKernel rd.ω₀ Dc q (rd.selected τ i)) (rd.selected τ i) ≠ 0) :
    let K : rd.unrevealed → rd.unrevealed → ℝ := fun q q' => killedKernel rd.ω₀ Dc q q'
    let s₂ : rd.unrevealed → ℝ :=
      fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q
    let K₂ : rd.unrevealed → rd.unrevealed → ℝ := fun q q' => dropSolve K s₂ (fun j => K j q') q
    let U₂ : rd.unrevealed → ℝ := dropSolve K s₂ fun q =>
      bondDiff (killedPotential rd.ω₀ Dc fun x => if x ∈ Q then φ x else 0) q
    let σ : Fin J × Fin k → ℝ := fun i => if rd.ω₀ (rd.selected τ i) then -1 else 1
    let Z : (Fin J → Fin k → Bool) → Fin J × Fin k → ℝ := fun X i =>
      σ i * bitIndicator X i * bondDiff (H (rd.flipCompletion τ y X)) (rd.selected τ i)
    (∀ X i, Z X i = σ i / (1 + σ i * K₂ (rd.selected τ i) (rd.selected τ i)) *
        bitIndicator X i * (bondDiff (H (rd.flipCompletion τ y fun _ _ => false))
          (rd.selected τ i) -
          ∑ j ∈ univ.erase i, K₂ (rd.selected τ i) (rd.selected τ j) * Z X j)) ∧
    ∀ X, ∑ x ∈ Q, φ x * H (rd.flipCompletion τ y X) x =
      ∑ x ∈ Q, φ x * H (rd.flipCompletion τ y fun _ _ => false) x +
        ∑ i, -U₂ (rd.selected τ i) * Z X i := by
  intro K s₂ K₂ U₂ σ Z
  have hK : ∀ q q', K q q' = K q' q := fun q q' => killedKernel_comm hD q q'
  set U0 : rd.unrevealed → ℝ :=
    fun q => bondDiff (killedPotential rd.ω₀ Dc fun x => if x ∈ Q then φ x else 0) q with hU0
  have hJ : ∀ (x : rd.unrevealed → Bool) (j : Bond d),
      j ∉ Set.range (Subtype.val : rd.unrevealed → Bond d) → rd.completion x j = rd.ω₀ j :=
    fun x _ hj => rd.completion_apply_of_notMem x hj
  -- the drop systems of the completions
  have hsys : ∀ (X : Fin J → Fin k → Bool) (q' : rd.unrevealed),
      bondDiff (H (rd.flipCompletion τ y X)) q' +
      ∑ q : rd.unrevealed, K q' q * flipSign rd.ω₀ (rd.flipCompletion τ y X) q *
        bondDiff (H (rd.flipCompletion τ y X)) q = bondDiff (H rd.ω₀) q' := fun X q' =>
    dropSystem_dirichlet hD Subtype.val_injective (hJ (flipConfig τ (fun q => rd.ω₀ q) X y))
      (hext _) (hL _) q'
  -- the pairings of the completions
  have hphase : ∀ X : Fin J → Fin k → Bool,
      ∑ x ∈ Q, φ x * H (rd.flipCompletion τ y X) x - ∑ x ∈ Q, φ x * H rd.ω₀ x =
        -∑ q : rd.unrevealed, flipSign rd.ω₀ (rd.flipCompletion τ y X) q *
          bondDiff (H (rd.flipCompletion τ y X)) q * U0 q := fun X =>
    sum_mul_sub_eq_of_flip_dirichlet hD Subtype.val_injective
      (hJ (flipConfig τ (fun q => rd.ω₀ q) X y)) (hext _) (hL _) Q φ
  have hK₂ : ∀ i l, K₂ i l + ∑ j, K i j * s₂ j * K₂ j l = K i l := fun i l =>
    dropSolve_spec hA (fun j => K j l) i
  have hU₂ : ∀ i, U₂ i + ∑ j, K i j * s₂ j * U₂ j = U0 i := fun i => dropSolve_spec hA U0 i
  -- the changes of the selected and remaining bits
  have hs₂ : ∀ i, s₂ (rd.selected τ i) = 0 := fun i => by
    simp only [s₂, flipSign, rd.flipCompletion_selected, Bool.xor_false, sub_self]
  have hs : ∀ X q, q ∉ Set.range (rd.selected τ) →
      flipSign rd.ω₀ (rd.flipCompletion τ y X) q = s₂ q := fun X q hq => by
    simp only [s₂, flipSign, rd.flipCompletion_of_notMem_range τ y X (fun _ _ => false) hq]
  have hsx : ∀ X i, flipSign rd.ω₀ (rd.flipCompletion τ y X) (rd.selected τ i) =
      σ i * bitIndicator X i := fun X i => by
    simp only [flipSign, rd.flipCompletion_selected, σ, bitIndicator]
    exact flipSign_xor _ _
  have key := fun X => walk_system_of_dropSystem hA hK₂ hK (rd.selected_injective τ)
    (x := bitIndicator X) (hs₂) (hs X) (hsx X) (bitIndicator_eq_zero_or_one X) ht (hsys X)
    (hsys fun _ _ => false) hU₂
  refine ⟨fun X i => (key X).1 i, fun X => ?_⟩
  have h₁ := hphase X
  have h₂ := hphase fun _ _ => false
  have h₃ := (key X).2
  have e : ∑ i, -U₂ (rd.selected τ i) * Z X i =
      -∑ i, U₂ (rd.selected τ i) *
        (σ i * bitIndicator X i * bondDiff (H (rd.flipCompletion τ y X)) (rd.selected τ i)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp only [Z]; ring
  rw [e, ← h₃]
  have hs₂' : ∀ q : rd.unrevealed,
      flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q = s₂ q :=
    fun _ => rfl
  simp only [hs₂'] at h₂
  linear_combination h₁ - h₂

/-! ### The tangent solution on completions -/

/-- The cluster sites of a Euclidean ball are the same for all completions. -/
theorem RevealData.clusterBallAt_completion (rd : RevealData d) (x : rd.unrevealed → Bool)
    (c : Space d) (r : ℝ) : clusterBallAt (rd.completion x) c r = clusterBallAt rd.ω₀ c r :=
  Finset.ext fun _ => by rw [mem_clusterBallAt, mem_clusterBallAt, rd.infiniteCluster_completion]

/-- Off its domain, the tangent solution of a completion is that of the reference. -/
theorem RevealData.tangentSolution_completion_of_notMem (rd : RevealData d)
    {X₀ : Space d} {ρ : ℝ} {P : Space d → ℝ} {t R : ℝ} (x : rd.unrevealed → Bool) {z : Site d}
    (hz : z ∉ clusterBallAt rd.ω₀ (R • X₀) (R * ρ)) :
    tangentSolution (rd.completion x) X₀ ρ P t R z = tangentSolution rd.ω₀ X₀ ρ P t R z := by
  unfold tangentSolution
  rw [rd.clusterBallAt_completion, dirichletSolution_of_notMem _ _ hz,
    dirichletSolution_of_notMem _ _ hz]

/-- On its domain, the Laplacian of the tangent solution of a completion is that of the
reference. -/
theorem RevealData.laplacian_tangentSolution_completion (rd : RevealData d)
    {X₀ : Space d} {ρ : ℝ} {P : Space d → ℝ} {t R : ℝ} (x : rd.unrevealed → Bool) {z : Site d}
    (hz : z ∈ clusterBallAt rd.ω₀ (R • X₀) (R * ρ)) :
    laplacian (rd.completion x) (tangentSolution (rd.completion x) X₀ ρ P t R) z =
      laplacian rd.ω₀ (tangentSolution rd.ω₀ X₀ ρ P t R) z := by
  have hz' : z ∈ clusterBallAt (rd.completion x) (R • X₀) (R * ρ) := by
    rwa [rd.clusterBallAt_completion]
  unfold tangentSolution
  rw [laplacian_dirichletSolution (clusterBallAt_subset _ _ _) _ _ hz',
    laplacian_dirichletSolution (clusterBallAt_subset _ _ _) _ _ hz]

end SandpileBall
