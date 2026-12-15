import SandpilePercolationBall.Percolation.CancelSelect
import SandpilePercolationBall.Percolation.Uniqueness

/-!
# Elementary geometry for the cancellation estimate

Coordinates of sites and points are controlled by Euclidean distances: if a site `z` lies within
Euclidean distance `R` of a site `x ∈ Q_N(o')`, then `z ∈ Q_{N'}(o')` as soon as `R + N ≤ N'`;
the same holds for points of `ℝ^d`. The first two vectors of the standard basis are orthonormal.
The file also contains elementary facts on the supply data, and the selection of the selected
bonds near the points `slotPoint` about a bond with a large drop
(`RevealData.exists_slot_selection`).
-/

open Finset Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- A site within Euclidean distance `R` of a site of `Q_N(o')` lies in `Q_{N'}(o')` when
`R + N ≤ N'`. -/
lemma mem_latticeCube_of_dist_le_add {o' x z : Site d} {N N' : ℕ} {R : ℝ}
    (hx : x ∈ latticeCube o' N) (hz : dist (toEuclidean z) (toEuclidean x) ≤ R)
    (hR : R + N ≤ N') : z ∈ latticeCube o' N' := by
  intro i
  have h1 := abs_sub_apply_le_dist z x i
  have h2 : |(x i : ℝ) - o' i| ≤ N := by
    have := hx i
    exact_mod_cast this
  have h3 : |(z i : ℝ) - o' i| ≤ N' := by
    calc |(z i : ℝ) - o' i| ≤ |(z i : ℝ) - x i| + |(x i : ℝ) - o' i| := abs_sub_le _ _ _
      _ ≤ R + N := add_le_add (h1.trans hz) h2
      _ ≤ N' := hR
  exact_mod_cast h3

/-- A point within distance `R` of a site of `Q_N(o')` has coordinates within `R + N` of `o'`. -/
lemma abs_sub_le_of_norm_sub_le {o' x : Site d} {N : ℕ} {R : ℝ} {q : Space d}
    (hx : x ∈ latticeCube o' N) (hq : ‖q - toEuclidean x‖ ≤ R) (i : Fin d) :
    |q i - o' i| ≤ R + N := by
  have h1 : |q i - x i| ≤ R := by
    have := PiLp.dist_apply_le q (toEuclidean x) i
    rw [Real.dist_eq, toEuclidean_apply, dist_eq_norm] at this
    exact this.trans hq
  have h2 : |(x i : ℝ) - o' i| ≤ N := by
    have := hx i
    exact_mod_cast this
  calc |q i - o' i| ≤ |q i - x i| + |(x i : ℝ) - o' i| := abs_sub_le _ _ _
    _ ≤ R + N := add_le_add h1 h2

/-- A site within Euclidean distance `R` of `x` lies in `Q_{⌈R⌉}(x)`. -/
lemma mem_latticeCube_ceil_of_dist_le {x z : Site d} {R : ℝ}
    (hz : dist (toEuclidean z) (toEuclidean x) ≤ R) : z ∈ latticeCube x ⌈R⌉₊ := fun i => by
  have h3 : |(z i : ℝ) - x i| ≤ (⌈R⌉₊ : ℝ) :=
    ((abs_sub_apply_le_dist z x i).trans hz).trans (Nat.le_ceil _)
  exact_mod_cast h3

/-- `D^{0.84} ≤ 3 D` and `D^{41/50} ≤ D^{0.84}`, `D^{37/50} ≤ D^{0.84}` for `D ≥ 1`. -/
lemma rpow_bounds_of_one_le {D : ℝ} (hD : 1 ≤ D) :
    D ^ (0.84 : ℝ) ≤ 3 * D ∧ D ^ (37 / 50 : ℝ) ≤ D ^ (0.84 : ℝ) ∧
      D ^ (41 / 50 : ℝ) ≤ D ^ (0.84 : ℝ) ∧ D ^ (37 / 50 : ℝ) / 2 ≤ D ^ 2 := by
  have h2 : D ^ (0.84 : ℝ) ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have h2' : D ^ (37 / 50 : ℝ) ≤ D ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  rw [Real.rpow_two] at h2'
  rw [Real.rpow_one] at h2
  have h0 : 0 ≤ D ^ (37 / 50 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hsq : 0 ≤ D ^ 2 := sq_nonneg D
  refine ⟨by linarith, Real.rpow_le_rpow_of_exponent_le hD (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hD (by norm_num), by linarith⟩

/-- A site within distance `D^{0.84}` of a site of `A' ⊆ Q_{D²}(o')` lies in
`Q_{D² + 3 D}(o')`. -/
lemma RevealData.mem_cube_of_dist_le (rd : RevealData d) {x z : Site d} (hx : x ∈ rd.A')
    (hD : 1 ≤ (rd.D : ℝ))
    (hz : dist (toEuclidean z) (toEuclidean x) ≤ (rd.D : ℝ) ^ (0.84 : ℝ)) :
    z ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D) :=
  mem_latticeCube_of_dist_le_add (rd.subset_cube x hx) (hz.trans (rpow_bounds_of_one_le hD).1)
    (by push_cast; linarith)

/-- The sites of the bonds that may be changed lie in `Q_{D² + 3 D}(o')`. -/
lemma RevealData.mem_box_of_mem_unrevealed (rd : RevealData d) (q : rd.unrevealed) :
    (q : Bond d).1 ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D) := by
  have hA := (rd.dir_eq_and_mem_meshSites_of_mem_unrevealed q.2).2.1
  intro i
  have := rd.subset_cube _ hA i
  push_cast at this ⊢
  have h0 : (0 : ℤ) ≤ 3 * (rd.D : ℤ) := by positivity
  linarith

namespace SupplyData

variable (sd : SupplyData d)

/-- The vectors of a neighborhood `U_a` have norm at most `∑_b (|ζ_b| + |r_b|)`. -/
lemma norm_le_of_mem_ball (aa : Fin sd.N) {ζ : Space d} (hζ : ζ ∈ ball (sd.ζ aa) (sd.r aa)) :
    ‖ζ‖ ≤ ∑ b, (‖sd.ζ b‖ + |sd.r b|) := by
  have h1 := mem_ball.1 hζ
  rw [dist_eq_norm] at h1
  have h2 := norm_le_insert' ζ (sd.ζ aa)
  have h3 : ‖sd.ζ aa‖ + |sd.r aa| ≤ ∑ b, (‖sd.ζ b‖ + |sd.r b|) :=
    single_le_sum (f := fun b => ‖sd.ζ b‖ + |sd.r b|) (fun b _ => by positivity) (mem_univ aa)
  linarith [le_abs_self (sd.r aa)]

/-- The pair form is at least `c` on `U_a` for unit normals within `c / 2` of `n₀`. -/
lemma le_form (aa : Fin sd.N) {ζ ζ' w : Space d} (hζ : ζ ∈ ball (sd.ζ aa) (sd.r aa))
    (hζ' : ζ' ∈ ball (sd.ζ aa) (sd.r aa)) (hw : ‖w - sd.n₀ aa‖ ≤ sd.c / 2) :
    sd.c ≤ ⟪ζ, ζ'⟫ - d * ⟪ζ, w⟫ * ⟪ζ', w⟫ := by
  have hc := sd.c_pos
  have h := sd.pairForm_gt aa ζ hζ ζ' hζ' w (Or.inl (by rw [dist_eq_norm]; linarith))
  rw [pairForm] at h
  exact h.le

/-- A sign condition `c ≤ ⟪v, ·⟫` or `⟪v, ·⟫ ≤ -c` on `U_a`, with the arguments swapped. -/
lemma sign_comm (aa : Fin sd.N) {v : Space d}
    (h : (∀ ξ ∈ ball (sd.ζ aa) (sd.r aa), sd.c ≤ ⟪v, ξ⟫) ∨
      ∀ ξ ∈ ball (sd.ζ aa) (sd.r aa), ⟪v, ξ⟫ ≤ -sd.c) :
    (∀ ζ ∈ ball (sd.ζ aa) (sd.r aa), sd.c ≤ ⟪ζ, v⟫) ∨
      ∀ ζ ∈ ball (sd.ζ aa) (sd.r aa), ⟪ζ, v⟫ ≤ -sd.c :=
  h.imp (fun h ζ hζ => by rw [real_inner_comm]; exact h ζ hζ)
    (fun h ζ hζ => by rw [real_inner_comm]; exact h ζ hζ)

end SupplyData

/-- In dimension `d ≥ 2`, the first two vectors of the standard basis are orthonormal. -/
lemma exists_orthonormal_pair (hd : 2 ≤ d) :
    ∃ e₁ e₂ : Space d, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  have hon := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal
  refine ⟨_, _, hon.1 ⟨0, by omega⟩, hon.1 ⟨1, by omega⟩, hon.2 ?_⟩
  simp [Fin.ext_iff]

/-- **Selected bonds near a bond with a large drop.** Let `x_* ∈ A'` with
`B_{D^{37/50}/2}(x_*) ⊆ A'`, and let the target points `slotPoint x_* e₁ e₂ n₀ σ l N b m`
(`σ = D^{0.52}`, `ρ = √d D^{0.16}`, `k = n + 1`) satisfy `2 σ N + (k - 1) l + ρ < D^{37/50} / 2`,
`2 ((k - 1) l + 2 ρ) ≤ σ` and `8 ρ ≤ l`. If the supply condition holds and `B + 1 < d₀`, the
bonds that may be changed split into `N² × k` selected bonds, open in `ω₀`, at distance at most
`ρ` from the target points, inside `B_{D^{37/50}/2}(x_*)`, with drops in `U_a`, and the remaining
bonds. -/
theorem RevealData.exists_slot_selection (rd : RevealData d) (sd : SupplyData d)
    (hsupply : ∀ (b : Fin sd.N) (p : Space d), (∀ i, |p i - rd.o' i| ≤ 2 * (rd.D : ℝ) ^ 2) →
      ∃ x : Site d, (∀ i, |(x i : ℝ) - p i| ≤ (rd.D : ℝ) ^ (0.16 : ℝ)) ∧
        (∀ i, (meshSpacing rd.D : ℤ) ∣ x i) ∧ rd.ω₀ (x, rd.dir) = true ∧
        x ∈ infiniteCluster rd.ω₀ ∧ HasBypass rd.ω₀ (x, rd.dir) rd.B ∧
        liftDrop rd.ω₀ (x, rd.dir) ∈ ball (sd.ζ b) (sd.r b))
    (aa : Fin sd.N) {xs : Site d} (hxs : xs ∈ rd.A')
    (hcube : ∀ z : Site d,
      dist (toEuclidean z) (toEuclidean xs) < (rd.D : ℝ) ^ (37 / 50 : ℝ) / 2 → z ∈ rd.A')
    (hD : 1 ≤ (rd.D : ℝ)) (hB : rd.B + 1 < meshSpacing rd.D)
    (hU : CoordinateLiftsUnique rd.ω₀) {z : Site d} {Φ₀ : Site d → Space d}
    (hΦ₀ : IsCoordinateLift rd.ω₀ z Φ₀) {e₁ e₂ : Space d} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he : ⟪e₁, e₂⟫ = 0) {N n : ℕ} {l : ℝ} (hl : 0 < l) (hn : 1 ≤ n)
    (hsum : 2 * (rd.D : ℝ) ^ (0.52 : ℝ) * N + ((n : ℝ) + 1 - 1) * l +
      √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ) < (rd.D : ℝ) ^ (37 / 50 : ℝ) / 2)
    (h2kl : 2 * (((n : ℝ) + 1 - 1) * l + 2 * (√(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ))) ≤
      (rd.D : ℝ) ^ (0.52 : ℝ))
    (h8ρ : 8 * (√(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ)) ≤ l) :
    ∃ (κ : Type) (τ : rd.unrevealed ≃ (Fin (N * N) × Fin (n + 1)) ⊕ κ),
      (∀ i, rd.ω₀ (rd.selected τ i) = true) ∧
      (∀ i, ‖rd.unrevealedPos (rd.selected τ i) - slotPoint (toEuclidean xs) e₁ e₂ (sd.n₀ aa)
        ((rd.D : ℝ) ^ (0.52 : ℝ)) l N i.1 i.2‖ ≤ √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ)) ∧
      (∀ i, bondIncr Φ₀ (rd.selected τ i) ∈ ball (sd.ζ aa) (sd.r aa)) ∧
      ∀ i, dist (rd.unrevealedPos (rd.selected τ i)) (toEuclidean xs) <
        (rd.D : ℝ) ^ (37 / 50 : ℝ) / 2 := by
  set sp : Fin (N * N) × Fin (n + 1) → Space d := fun i =>
    slotPoint (toEuclidean xs) e₁ e₂ (sd.n₀ aa) ((rd.D : ℝ) ^ (0.52 : ℝ)) l N i.1 i.2 with hsp
  have hσ0 : 0 ≤ (rd.D : ℝ) ^ (0.52 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hρ0 : 0 ≤ √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ) := by positivity
  have hn₀ := sd.norm_n₀ aa
  have hspxs : ∀ i, ‖sp i - toEuclidean xs‖ + √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ) <
      (rd.D : ℝ) ^ (37 / 50 : ℝ) / 2 := fun i => by
    have : ‖sp i - toEuclidean xs‖ ≤
        2 * (rd.D : ℝ) ^ (0.52 : ℝ) * N + (((n + 1 : ℕ) : ℝ) - 1) * l :=
      norm_slotPoint_sub_le (x₀ := toEuclidean xs) he₁ he₂ hn₀ hσ0 hl.le le_rfl i
    push_cast at this
    linarith
  have hnear : ∀ i, ∀ x : Site d,
      ‖toEuclidean x - sp i‖ ≤ √(d : ℝ) * (rd.D : ℝ) ^ (0.16 : ℝ) →
      dist (toEuclidean x) (toEuclidean xs) < (rd.D : ℝ) ^ (37 / 50 : ℝ) / 2 := fun i x hx => by
    rw [dist_eq_norm]
    calc ‖toEuclidean x - toEuclidean xs‖ ≤ ‖toEuclidean x - sp i‖ + ‖sp i - toEuclidean xs‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < _ := by linarith [hspxs i]
  have hnl : 0 < ((n : ℝ) + 1 - 1) * l := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by linarith) hl
  obtain ⟨κ, τ, hopen, hpos, hξ⟩ := rd.exists_selection sd hsupply aa sp
    (fun i j => by
      have := abs_sub_le_of_norm_sub_le (rd.subset_cube xs hxs) (q := sp i)
        (R := (rd.D : ℝ) ^ (37 / 50 : ℝ) / 2) (by linarith [hspxs i]) j
      push_cast at this
      linarith [(rpow_bounds_of_one_le hD).2.2.2])
    (fun i x hx => hcube x (hnear i x hx)) hB
    (fun y hy => slot_injective he₁ he₂ he hn₀ hσ0 hl h8ρ (by push_cast; linarith) hy) hU hΦ₀
  exact ⟨κ, τ, hopen, hpos, hξ, fun i => hnear i _ (hpos i)⟩

end SandpileBall
