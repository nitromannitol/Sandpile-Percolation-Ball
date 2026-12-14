import SandpilePercolationBall.Percolation.RegularTileTest
import SandpilePercolationBall.Sandpile.Torsion

/-!
# Harmonic comparison on lattice cubes

Tools for comparing Green functions of two configurations that agree near a lattice cube.

* The Laplacian at a site `x` of the cube `Q_r(c)` only involves the bonds at `x`, whose base
  points lie in `Q_{r+1}(c)`. So two configurations with the same bonds of `bondsNear c (r + 1)`
  have the same Laplacian and the same open neighbours at the sites of `Q_r(c)`.
* *Maximum principle on a cube.* A function harmonic at the sites of the infinite cluster in
  `Q_r(c)` is bounded there by its bound at their open neighbours outside `Q_r(c)`; these lie in
  the infinite cluster and in `Q_{r+1}(c)`.
* *Telescoping.* If `D_k = D_{k+1} + E_k` with `|E_k| ≤ e_k`, `0 ≤ 2 e_{k+1} ≤ e_k`, and
  `|D_n| ≤ e_n` for one large `n`, then `|D_j| ≤ 2 e_j`.
* Scalar facts on the scales: `(2S)^μ ≤ S^B` for `S ≥ 2` and `2μ ≤ B`, and
  `(2^B R)^{3/2 - d} ≤ R^{3/2 - d} / 2` for `B, d ≥ 2`.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### Bonds at the sites of a cube -/

/-- An open neighbour of a site of the cube of size `r` lies in the cube of size `r + 1`. -/
lemma OpenAdj.mem_latticeCube_succ {ω : Config d} {c x z : Site d} {r : ℕ} (h : OpenAdj ω x z)
    (hx : x ∈ latticeCube c r) : z ∈ latticeCube c (r + 1) := by
  intro i
  have h₁ := h.abs_sub_apply_le i
  have h₂ := hx i
  rw [abs_le] at h₁ h₂ ⊢
  push_cast
  constructor <;> linarith

/-- The two bonds of direction `i` at a site of the cube of size `r` have their base points in
the cube of size `r + 1`. -/
lemma mem_bondsNear_of_mem_latticeCube {c x : Site d} {r : ℕ} (hx : x ∈ latticeCube c r)
    (i : Fin d) : (x, i) ∈ bondsNear c ((r + 1 : ℕ) : ℝ) ∧
      (x - unitVec i, i) ∈ bondsNear c ((r + 1 : ℕ) : ℝ) := by
  refine ⟨mem_bondsNear_natCast_iff.2 (latticeCube_mono (Nat.le_succ r) hx),
    mem_bondsNear_natCast_iff.2 fun k => ?_⟩
  have h₁ := abs_unitVec_apply_le i k
  have h₂ := hx k
  rw [abs_le] at h₁ h₂ ⊢
  simp only [Pi.sub_apply]
  push_cast
  constructor <;> linarith

/-- **Locality of the Laplacian.** Two configurations with the same bonds of
`bondsNear c (r + 1)` have the same Laplacian at the sites of the cube of size `r`. -/
theorem laplacian_eq_of_forall_bondsNear {ω ω' : Config d} {c x : Site d} {r : ℕ}
    (hx : x ∈ latticeCube c r) (h : ∀ b ∈ bondsNear c ((r + 1 : ℕ) : ℝ), ω' b = ω b)
    (f : Site d → ℝ) : laplacian ω' f x = laplacian ω f x := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h _ (mem_bondsNear_of_mem_latticeCube hx i).1, h _ (mem_bondsNear_of_mem_latticeCube hx i).2]

/-- Two configurations with the same bonds of `bondsNear c (r + 1)` have the same open neighbours
at the sites of the cube of size `r`. -/
theorem openAdj_of_forall_bondsNear {ω ω' : Config d} {c x z : Site d} {r : ℕ}
    (hx : x ∈ latticeCube c r) (h : ∀ b ∈ bondsNear c ((r + 1 : ℕ) : ℝ), ω' b = ω b)
    (hxz : OpenAdj ω x z) : OpenAdj ω' x z := by
  obtain ⟨i, ⟨hz, hb⟩ | ⟨hxe, hb⟩⟩ := hxz
  · exact ⟨i, Or.inl ⟨hz, by rw [h _ (mem_bondsNear_of_mem_latticeCube hx i).1]; exact hb⟩⟩
  · have hz : z = x - unitVec i := by rw [hxe, add_sub_cancel_right]
    subst hz
    exact ⟨i, Or.inr ⟨hxe, by rw [h _ (mem_bondsNear_of_mem_latticeCube hx i).2]; exact hb⟩⟩

/-! ### Maximum principle on a cube -/

/-- **Maximum principle.** A function harmonic on a finite set `A` of sites of the infinite
cluster is bounded in absolute value on `A` by its bound at the open neighbours of `A` outside
`A`. -/
theorem abs_le_of_laplacian_eq_zero {ω : Config d} {A : Finset (Site d)}
    (hA : (A : Set (Site d)) ⊆ infiniteCluster ω) {h : Site d → ℝ} {K : ℝ}
    (hL : ∀ x ∈ A, laplacian ω h x = 0)
    (hbd : ∀ x ∈ A, ∀ y, OpenAdj ω x y → y ∉ A → |h y| ≤ K) {x : Site d} (hx : x ∈ A) :
    |h x| ≤ K := by
  have h₁ := le_of_laplacian_nonpos hA (f := h) (M := K) (fun z hz => (hL z hz).le)
    (fun w hw z hwz hz => (abs_le.1 (hbd w hw z hwz hz)).2) hx
  have h₂ := le_of_laplacian_nonpos hA (f := fun w => -h w) (M := K)
    (fun z hz => by rw [laplacian_neg_apply, hL z hz, neg_zero])
    (fun w hw z hwz hz => by linarith [(abs_le.1 (hbd w hw z hwz hz)).1]) hx
  exact abs_le.2 ⟨by linarith, h₁⟩

/-- **Maximum principle on a cube.** Let `h` be harmonic at the sites of the infinite cluster in
the cube of center `c` and size `r`. If `|h| ≤ K` at every open neighbour outside the cube of such
a site, then `|h| ≤ K` at the sites of the infinite cluster in the cube. -/
theorem abs_le_of_laplacian_eq_zero_latticeCube {ω : Config d} {c : Site d} {r : ℕ}
    {h : Site d → ℝ} {K : ℝ}
    (hL : ∀ x ∈ latticeCube c r, x ∈ infiniteCluster ω → laplacian ω h x = 0)
    (hbd : ∀ x ∈ latticeCube c r, x ∈ infiniteCluster ω → ∀ z, OpenAdj ω x z →
      z ∉ latticeCube c r → |h z| ≤ K)
    {x : Site d} (hx : x ∈ latticeCube c r) (hxV : x ∈ infiniteCluster ω) : |h x| ≤ K := by
  set A : Finset (Site d) :=
    ((finite_latticeCube c r).inter_of_left (infiniteCluster ω)).toFinset with hAdef
  have hmem : ∀ z, z ∈ A ↔ z ∈ latticeCube c r ∧ z ∈ infiniteCluster ω := fun z => by
    rw [hAdef, Set.Finite.mem_toFinset, Set.mem_inter_iff]
  refine abs_le_of_laplacian_eq_zero (A := A) (fun z hz => ((hmem z).1 hz).2)
    (fun z hz => hL z ((hmem z).1 hz).1 ((hmem z).1 hz).2) (fun w hw z hwz hz => ?_)
    ((hmem x).2 ⟨hx, hxV⟩)
  have hw' := (hmem w).1 hw
  exact hbd w hw'.1 hw'.2 z hwz fun hzQ =>
    hz ((hmem z).2 ⟨hzQ, mem_infiniteCluster_of_openAdj hw'.2 hwz⟩)

/-! ### Telescoping -/

/-- **Telescoping.** Let `D_k = D_{k+1} + E_k` with `|E_k| ≤ e_k` for `k ≥ j`, where
`0 ≤ 2 e_{k+1} ≤ e_k`. If `|D_{j+n}| ≤ e_{j+n}` for some `n`, then `|D_j| ≤ 2 e_j`. -/
lemma abs_le_two_mul_of_telescope {D E e : ℕ → ℝ} {j : ℕ}
    (hDE : ∀ k, j ≤ k → D k = D (k + 1) + E k) (hE : ∀ k, j ≤ k → |E k| ≤ e k)
    (he : ∀ k, 0 ≤ e k) (he₂ : ∀ k, 2 * e (k + 1) ≤ e k) {n : ℕ}
    (hn : |D (j + n)| ≤ e (j + n)) : |D j| ≤ 2 * e j := by
  have key : ∀ m, |D j| ≤ |D (j + m)| + 2 * e j - 2 * e (j + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h₁ : |D (j + m)| ≤ |D (j + m + 1)| + |E (j + m)| := by
        rw [hDE (j + m) (by omega)]
        exact abs_add_le _ _
      have h₂ := hE (j + m) (by omega)
      have h₃ := he₂ (j + m)
      change |D j| ≤ |D (j + m + 1)| + 2 * e j - 2 * e (j + m + 1)
      linarith
  linarith [key n, he (j + n)]

/-! ### Scalar facts on the scales -/

/-- `(2 S)^μ ≤ S^B` for `S ≥ 2`, `μ ≥ 0` and `2 μ ≤ B`. -/
lemma two_mul_rpow_le_pow {S μ : ℝ} {B : ℕ} (hS : 2 ≤ S) (hμ : 0 ≤ μ) (hμB : 2 * μ ≤ B) :
    (2 * S) ^ μ ≤ S ^ B := by
  have hS₁ : 1 ≤ S := by linarith
  have h₂ : 2 * S ≤ S ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_right hS (by linarith)
  calc (2 * S) ^ μ ≤ (S ^ (2 : ℝ)) ^ μ := Real.rpow_le_rpow (by positivity) h₂ hμ
    _ = S ^ (2 * μ) := (Real.rpow_mul (by positivity) _ _).symm
    _ ≤ S ^ (B : ℝ) := Real.rpow_le_rpow_of_exponent_le hS₁ hμB
    _ = S ^ B := Real.rpow_natCast S B

/-- `S^μ ≤ S^B` for `S ≥ 2`, `μ ≥ 0` and `2 μ ≤ B`. -/
lemma rpow_le_pow_of_two_le {S μ : ℝ} {B : ℕ} (hS : 2 ≤ S) (hμ : 0 ≤ μ) (hμB : 2 * μ ≤ B) :
    S ^ μ ≤ S ^ B :=
  (Real.rpow_le_rpow (by linarith) (by linarith) hμ).trans (two_mul_rpow_le_pow hS hμ hμB)

/-- `(2^B R)^{3/2 - d} ≤ R^{3/2 - d} / 2` for `R > 0` and `B, d ≥ 2`. -/
lemma rpow_two_pow_mul_le_half (hd : 2 ≤ d) {B : ℕ} (hB : 2 ≤ B) {R : ℝ} (hR : 0 < R) :
    ((2 : ℝ) ^ B * R) ^ (2 - (d : ℝ) - 1 / 2) ≤ R ^ (2 - (d : ℝ) - 1 / 2) / 2 := by
  have hexp : (B : ℝ) * (2 - (d : ℝ) - 1 / 2) ≤ -1 := by
    have h₁ : (2 : ℝ) ≤ B := by exact_mod_cast hB
    have h₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h₃ : 2 - (d : ℝ) - 1 / 2 ≤ -1 / 2 := by linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by linarith : (0 : ℝ) ≤ B)
    linarith
  have h2 : ((2 : ℝ) ^ B) ^ (2 - (d : ℝ) - 1 / 2) ≤ 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ ((B : ℝ) * (2 - (d : ℝ) - 1 / 2)) ≤ 2 ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  rw [Real.mul_rpow (by positivity) hR.le]
  have h₀ := Real.rpow_nonneg hR.le (2 - (d : ℝ) - 1 / 2)
  calc ((2 : ℝ) ^ B) ^ (2 - (d : ℝ) - 1 / 2) * R ^ (2 - (d : ℝ) - 1 / 2)
      ≤ 1 / 2 * R ^ (2 - (d : ℝ) - 1 / 2) := mul_le_mul_of_nonneg_right h2 h₀
    _ = R ^ (2 - (d : ℝ) - 1 / 2) / 2 := by ring

end SandpileBall
