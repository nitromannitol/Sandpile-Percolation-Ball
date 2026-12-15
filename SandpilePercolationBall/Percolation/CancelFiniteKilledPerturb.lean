import SandpilePercolationBall.Percolation.CancelPerturb
import SandpilePercolationBall.LocalDensity.Props

/-!
# The system for the drops with the kernel of a finite set

A form of Lemma 8.7(a) for the kernel of the Green function of a finite set. Fix `RevealData` with
reference `ω₀` and a finite set `D` of sites, and let `K^D i j = D_i G_D b_j` be the kernel of the
Green function of `D` for `ω₀` with zero values on `∂D` (`killedKernel`). With `d₀ = ⌈D^{0.04}⌉`,
`Diam = 2 √d D²`, `ρ = meshBound d d₀ Diam`, `a = 1 / (1 + B)` and the mesh kernel `C`:

* if `|K^D p q| ≤ P C p q` off the diagonal, `a ≤ 1 + K^D q q σ q` for every change `σ`, and
  `2 P ρ ≤ a`, then the system for the drops of every configuration `ω'` relative to `ω₀` on the
  bonds that may be changed satisfies `IsDropSystemBound` (`RevealData.isDropSystemBound_killed`);
* for a splitting `τ` of these bonds into selected and remaining bonds and a state `y` of the
  remaining bonds, the configuration `ω₂` does not change the selected bonds, so its kernel
  `K₂ = (I + K^D diag s₂)⁻¹ K^D` satisfies `|K₂ i j - K^D i j| ≤ 2 P² ρ (1 + B)² C i j` between
  selected bonds, the solutions of its system for the drops are close to the data at the selected
  bonds, and `1 / (1 + B) - δ ≤ 1 - K₂ i i ≤ 1 + δ` at an open selected bond, with
  `δ = 2 P² ρ (1 + B)² d₀^{-d}`.

Finally, for the cluster ball `D = V ∩ B_r(c)` with `|x_q - c| + B + 1 < r`, the endpoints of a
bond `q` that may be changed and its path of at most `B` bonds lie in `D`, so `K^D q q ≥ 0` and
`1 / (1 + B) ≤ 1 + K^D q q σ q` hold at `q` (`RevealData.killedKernel_bounds_clusterBallAt`).
-/

open Finset Function

namespace SandpileBall

variable {d : ℕ}

/-- Every site of an open walk from a site `x` of the infinite cluster lies in the infinite
cluster, at Euclidean distance at most the length of the walk from `x`. -/
private lemma mem_infiniteCluster_and_dist_le_of_mem_support {ω : Config d} {x z w : Site d}
    (hx : x ∈ infiniteCluster ω) (p : (openGraph ω).Walk x z) (hw : w ∈ p.support) :
    w ∈ infiniteCluster ω ∧ dist (toEuclidean w) (toEuclidean x) ≤ p.length := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨hx, by rw [dist_self, SimpleGraph.Walk.length_nil, Nat.cast_zero]⟩
  | @cons u v _ h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨hx, by rw [dist_self]; positivity⟩
    · obtain ⟨h₁, h₂⟩ := ih (mem_infiniteCluster_of_openAdj hx h) hw
      refine ⟨h₁, ?_⟩
      have h₃ : dist (toEuclidean v) (toEuclidean u) = 1 := h.symm.dist_toEuclidean
      have h₄ := dist_triangle (toEuclidean w) (toEuclidean v) (toEuclidean u)
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      linarith

namespace RevealData

variable (rd : RevealData d)

/-- **The diagonal of the kernel in a cluster ball.** If the lower endpoint of a bond `q` that may
be changed satisfies `|x_q - c| + B + 1 < r`, then the kernel `K` of the Green function of
`V ∩ B_r(c)` satisfies `K q q ≥ 0` and `1 / (1 + B) ≤ 1 + K q q σ q` for every change `σ`. -/
theorem killedKernel_bounds_clusterBallAt (q : rd.unrevealed) {c : Space d} {r : ℝ}
    (hq : dist (toEuclidean (q : Bond d).1) c + (rd.B : ℝ) + 1 < r) :
    0 ≤ killedKernel rd.ω₀ (clusterBallAt rd.ω₀ c r) q q ∧
    ∀ ω' : Config d, 1 / (1 + (rd.B : ℝ)) ≤
      1 + killedKernel rd.ω₀ (clusterBallAt rd.ω₀ c r) q q * flipSign rd.ω₀ ω' q := by
  obtain ⟨h₁, h₂⟩ := rd.mem_infiniteCluster_of_mem_unrevealed q
  have hB : (0 : ℝ) ≤ rd.B := Nat.cast_nonneg _
  have hD := clusterBallAt_subset rd.ω₀ c r
  have hq₁ : (q : Bond d).1 ∈ clusterBallAt rd.ω₀ c r :=
    mem_clusterBallAt.2 ⟨by linarith, h₁⟩
  have hq₂ : (q : Bond d).1 + unitVec (q : Bond d).2 ∈ clusterBallAt rd.ω₀ c r := by
    refine mem_clusterBallAt.2 ⟨?_, h₂⟩
    have h := dist_triangle (toEuclidean ((q : Bond d).1 + unitVec (q : Bond d).2))
      (toEuclidean (q : Bond d).1) c
    rw [dist_toEuclidean_add_unitVec] at h
    linarith
  refine ⟨killedPotential_dipole_sub_nonneg hD hq₁ hq₂, fun ω' => ?_⟩
  refine one_div_le_one_add_killedKernel_mul_flipSign hD hq₁ hq₂ hB fun _ _ => ?_
  obtain ⟨p, hpj, hpB⟩ := rd.exists_bypass_of_mem_unrevealed q.2
  refine ⟨p, hpj, fun z hz => ?_, hpB⟩
  obtain ⟨hzV, hzd⟩ := mem_infiniteCluster_and_dist_le_of_mem_support h₁ p hz
  refine mem_clusterBallAt.2 ⟨?_, hzV⟩
  have h := dist_triangle (toEuclidean z) (toEuclidean (q : Bond d).1) c
  linarith

/-- **The system for the drops with the kernel of a finite set.** If the kernel `K` of the Green
function of a finite set for the reference satisfies `|K p q| ≤ P (d₀ ∨ |x_p - x_q|)^{-d}` for
distinct bonds that may be changed, `1 / (1 + B) ≤ 1 + K q q σ q` for every change `σ`,
`d₀ = ⌈D^{0.04}⌉ > 0`, `d₀ ≤ Diam = 2 √d D²` and `2 P ρ ≤ 1 / (1 + B)` with
`ρ = meshBound d d₀ Diam`, then for every configuration `ω'` the system for the drops of the
changes from `ω₀` to `ω'` satisfies `IsDropSystemBound` with the mesh kernel. -/
theorem isDropSystemBound_killed {Dc : Finset (Site d)} {P : ℝ}
    (hd₀ : 0 < (meshSpacing rd.D : ℝ))
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) (hP : 0 ≤ P)
    (hoff : ∀ p q : rd.unrevealed, p ≠ q → |killedKernel rd.ω₀ Dc p q| ≤
      P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
    (hdiag : ∀ (ω' : Config d) (q : rd.unrevealed),
      1 / (1 + (rd.B : ℝ)) ≤ 1 + killedKernel rd.ω₀ Dc q q * flipSign rd.ω₀ ω' q)
    (hsmall : 2 * P * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ≤
      1 / (1 + (rd.B : ℝ))) (ω' : Config d) :
    IsDropSystemBound (fun p q : rd.unrevealed => killedKernel rd.ω₀ Dc p q)
      (fun q : rd.unrevealed => flipSign rd.ω₀ ω' q)
      (meshKernel rd.unrevealedPos (meshSpacing rd.D) d) (1 / (1 + (rd.B : ℝ))) P
      (meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2)) :=
  isDropSystemBound_of_mesh (e := Subtype.val) hd₀
    (fun p q hpq => rd.meshSpacing_le_dist p.2 q.2 fun h => hpq (Subtype.ext h))
    (fun p q => rd.dist_le_of_mem_unrevealed p.2 q.2) hd₀D hP (Nat.cast_nonneg _) hoff
    (hdiag ω') hsmall

section Second

variable {J k : ℕ} {κ : Type*} (τ : rd.unrevealed ≃ (Fin J × Fin k) ⊕ κ) (y : κ → Bool)
  {Dc : Finset (Site d)} {P : ℝ} (hd₀ : 0 < (meshSpacing rd.D : ℝ))
  (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) (hP : 0 ≤ P)
  (hoff : ∀ p q : rd.unrevealed, p ≠ q → |killedKernel rd.ω₀ Dc p q| ≤
    P * meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q)
  (hdiag : ∀ (ω' : Config d) (q : rd.unrevealed),
    1 / (1 + (rd.B : ℝ)) ≤ 1 + killedKernel rd.ω₀ Dc q q * flipSign rd.ω₀ ω' q)
  (hsmall : 2 * P * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ≤
    1 / (1 + (rd.B : ℝ)))
include hd₀ hd₀D hP hoff hdiag hsmall

/-- The system for the drops of `ω₂` with the kernel of a finite set is invertible. -/
theorem isUnit_det_second_killed :
    IsUnit (dropMatrix (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)).det :=
  (rd.isDropSystemBound_killed hd₀ hd₀D hP hoff hdiag hsmall _).isUnit_det

/-- **The kernel of `ω₂` for a finite set, between selected bonds.** -/
theorem abs_killedKernel_second_sub_le (i j : Fin J × Fin k) :
    |dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => killedKernel rd.ω₀ Dc q (rd.selected τ j)) (rd.selected τ i) -
      killedKernel rd.ω₀ Dc (rd.selected τ i) (rd.selected τ j)| ≤
    2 * P ^ 2 * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) *
      (1 + (rd.B : ℝ)) ^ 2 *
      meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i) (rd.selected τ j) := by
  have h := rd.isDropSystemBound_killed hd₀ hd₀D hP hoff hdiag hsmall
    (rd.flipCompletion τ y fun _ _ => false)
  have key := h.abs_kernel_sub_le
    (K' := fun p q => dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
      (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
      (fun l => killedKernel rd.ω₀ Dc l q) p)
    (fun p q => dropSolve_spec h.isUnit_det (fun l => killedKernel rd.ω₀ Dc l q) p)
    (rd.flipSign_flipCompletion_zero_selected τ y i)
    (rd.flipSign_flipCompletion_zero_selected τ y j)
  rwa [div_one_div_add_sq] at key

/-- **Drops of `ω₂` at the selected bonds, kernel of a finite set.** -/
theorem abs_drop_second_sub_le_killed {z w : rd.unrevealed → ℝ}
    (hzw : ∀ q' : rd.unrevealed, z q' + ∑ q : rd.unrevealed, killedKernel rd.ω₀ Dc q' q *
      flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q * z q = w q')
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ q, |w q| ≤ M) (i : Fin J × Fin k) :
    |z (rd.selected τ i) - w (rd.selected τ i)| ≤
      2 * P * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) *
        (1 + (rd.B : ℝ)) ^ 2 * M := by
  have h := rd.isDropSystemBound_killed hd₀ hd₀D hP hoff hdiag hsmall
    (rd.flipCompletion τ y fun _ _ => false)
  have key := h.abs_drop_sub_le hzw hM₀ (fun q _ => hM q)
    (rd.flipSign_flipCompletion_zero_selected τ y i)
  rw [div_one_div_add_sq] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-- **The diagonal of the kernel of `ω₂` at an open selected bond.** If `K i i ≥ 0`, then with
`δ = 2 P² ρ (1 + B)² d₀^{-d}`: `1 / (1 + B) - δ ≤ 1 - K₂ i i ≤ 1 + δ`. -/
theorem one_sub_killedKernel_second_bounds (i : Fin J × Fin k)
    (hopen : rd.ω₀ (rd.selected τ i) = true)
    (hnn : 0 ≤ killedKernel rd.ω₀ Dc (rd.selected τ i) (rd.selected τ i)) :
    1 / (1 + (rd.B : ℝ)) -
        2 * P ^ 2 * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) *
          (1 + (rd.B : ℝ)) ^ 2 * ((meshSpacing rd.D : ℝ) ^ d)⁻¹ ≤
      1 - dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => killedKernel rd.ω₀ Dc q (rd.selected τ i)) (rd.selected τ i) ∧
    1 - dropSolve (fun q q' : rd.unrevealed => killedKernel rd.ω₀ Dc q q')
        (fun q => flipSign rd.ω₀ (rd.flipCompletion τ y fun _ _ => false) q)
        (fun q => killedKernel rd.ω₀ Dc q (rd.selected τ i)) (rd.selected τ i) ≤
      1 + 2 * P ^ 2 * meshBound d (meshSpacing rd.D) (2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) *
          (1 + (rd.B : ℝ)) ^ 2 * ((meshSpacing rd.D : ℝ) ^ d)⁻¹ := by
  have h := rd.abs_killedKernel_second_sub_le τ y hd₀ hd₀D hP hoff hdiag hsmall i i
  have hC : meshKernel rd.unrevealedPos (meshSpacing rd.D) d (rd.selected τ i)
      (rd.selected τ i) = ((meshSpacing rd.D : ℝ) ^ d)⁻¹ := by
    simp only [meshKernel, dist_self, max_eq_left hd₀.le]
  rw [hC] at h
  have hup := hdiag (Function.update rd.ω₀ (rd.selected τ i) false) (rd.selected τ i)
  have hσ : flipSign rd.ω₀ (Function.update rd.ω₀ (rd.selected τ i) false)
      (rd.selected τ i) = -1 := by
    simp only [flipSign, Function.update_self, hopen, Bool.false_eq_true, ↓reduceIte]
    norm_num
  rw [hσ] at hup
  obtain ⟨h₂, h₃⟩ := abs_le.1 h
  constructor <;> linarith

end Second

end RevealData

end SandpileBall
