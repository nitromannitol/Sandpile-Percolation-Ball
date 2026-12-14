import SandpilePercolationBall.Lifts.Energy

/-!
# A harmonic cutoff and the Caccioppoli inequality on the infinite cluster

Let `r₁ ≤ r₂`. The *harmonic cutoff* `harmonicCutoff ω z r₁ r₂` is the function equal to `1` on
the ball `clusterBall ω z r₁` of the infinite cluster, `0` off `clusterBall ω z r₂`, and harmonic
on the annulus `clusterBall ω z r₂ \ clusterBall ω z r₁`. It takes values in `[0, 1]` by the
maximum principle, and its Laplacian is nonnegative where it equals `1` and nonpositive where it
equals `0`. Summation by parts and the neutrality of its Laplacian then identify the total
variation of its Laplacian with twice its energy. By the Dirichlet principle, its energy is at
most that of the piecewise linear cutoff in the distance to `z`, whose increments along open
bonds are at most `1 / (r₂ - r₁)`.

The *Caccioppoli inequality* bounds the energy of a function harmonic on `clusterBall ω z s`, and
bounded by `M` there, on the smaller ball `clusterBall ω z (4 s / 5)`: if `ψ` is a cutoff with
increments of size `O(1 / s)`, then along each open bond
`(ψ_x h_x - ψ_y h_y)^2 = (ψ_x^2 h_x - ψ_y^2 h_y) (h_x - h_y) + h_x h_y (ψ_x - ψ_y)^2`, and the
first terms sum to zero by summation by parts.

## Main definitions

* `harmonicCutoff ω z r₁ r₂`: the harmonic cutoff between `clusterBall ω z r₁` and
  `clusterBall ω z r₂`.

## Main results

* `harmonicCutoff_of_mem`, `harmonicCutoff_of_notMem`, `laplacian_harmonicCutoff`,
  `harmonicCutoff_nonneg`, `harmonicCutoff_le_one`: the defining properties.
* `sum_abs_laplacian_harmonicCutoff`: the total variation of the Laplacian of the harmonic cutoff
  is twice its energy.
* `energy_harmonicCutoff_le`, `energy_harmonicCutoff_half_le`: energy bounds for the harmonic
  cutoff.
* `energy_le_of_laplacian_eq_zero_of_abs_le`: the Caccioppoli inequality.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

/-! ### A Lipschitz cutoff in the distance to a site -/

/-- The piecewise linear profile equal to `1` on `(-∞, a]`, to `0` on `[b, ∞)`, and linear on
`[a, b]`. -/
private noncomputable def ramp (a b t : ℝ) : ℝ := max (min ((b - t) / (b - a)) 1) 0

private theorem ramp_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ramp a b t = 1 := by
  have h : 1 ≤ (b - t) / (b - a) := by
    rw [le_div_iff₀ (sub_pos.2 hab)]
    linarith
  rw [ramp, min_eq_right h, max_eq_left zero_le_one]

private theorem ramp_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 0 := by
  have h : (b - t) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [ramp, min_eq_left (h.trans zero_le_one), max_eq_right h]

private theorem abs_ramp_sub_ramp_le {a b t t' : ℝ} (hab : a < b) :
    |ramp a b t - ramp a b t'| ≤ |t - t'| / (b - a) := by
  unfold ramp
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div,
    abs_of_pos (sub_pos.2 hab), sub_sub_sub_cancel_left, abs_sub_comm]

open Classical in
/-- The Lipschitz cutoff on the infinite cluster: the profile `ramp a b` of the distance to `z`
on the infinite cluster, and `0` off it. -/
private noncomputable def clusterRamp (ω : Config d) (z : Site d) (a b : ℝ) (x : Site d) : ℝ :=
  if x ∈ infiniteCluster ω then ramp a b (dist (toEuclidean x) (toEuclidean z)) else 0

private theorem clusterRamp_of_mem {z x : Site d} {r a b : ℝ} (hab : a < b)
    (hx : x ∈ clusterBall ω z r) (hr : r ≤ a) : clusterRamp ω z a b x = 1 := by
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  simp only [clusterRamp, hxV, ↓reduceIte]
  exact ramp_of_le hab (by linarith)

private theorem clusterRamp_of_notMem {z x : Site d} {a b : ℝ} (hab : a < b)
    (hx : x ∉ clusterBall ω z b) : clusterRamp ω z a b x = 0 := by
  by_cases hxV : x ∈ infiniteCluster ω
  · simp only [clusterRamp, hxV, ↓reduceIte]
    exact ramp_of_ge hab (not_lt.1 fun h => hx (mem_clusterBall.2 ⟨hxV, h⟩))
  · simp only [clusterRamp, hxV, ↓reduceIte]

private theorem mem_clusterBall_of_clusterRamp_ne_zero {z x : Site d} {a b : ℝ} (hab : a < b)
    (h : clusterRamp ω z a b x ≠ 0) : x ∈ clusterBall ω z b :=
  by_contra fun hx => h (clusterRamp_of_notMem hab hx)

private theorem abs_clusterRamp_sub_le {z x y : Site d} {a b : ℝ} (hab : a < b)
    (hx : x ∈ infiniteCluster ω) (hxy : OpenAdj ω x y) :
    |clusterRamp ω z a b x - clusterRamp ω z a b y| ≤ 1 / (b - a) := by
  have hy := mem_infiniteCluster_of_openAdj hx hxy
  simp only [clusterRamp, hx, hy, ↓reduceIte]
  refine (abs_ramp_sub_ramp_le hab).trans ?_
  have h₁ := abs_dist_sub_le (toEuclidean x) (toEuclidean y) (toEuclidean z)
  rw [hxy.dist_toEuclidean] at h₁
  exact div_le_div_of_nonneg_right h₁ (sub_pos.2 hab).le

/-- A scalar inequality: `(2 s + 3)^d ≤ 5^d s^(d - 2) s^2` for `s ≥ 1` and `d ≥ 2`. -/
private theorem two_mul_add_three_pow_le {s : ℝ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    (2 * s + 3) ^ d ≤ 5 ^ d * s ^ (d - 2) * s ^ 2 := by
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd, ← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) d

/-! ### The harmonic cutoff -/

/-- The harmonic cutoff between the balls `clusterBall ω z r₁` and `clusterBall ω z r₂` of the
infinite cluster: it equals `1` on `clusterBall ω z r₁`, is harmonic on the annulus
`clusterBall ω z r₂ \ clusterBall ω z r₁`, and vanishes elsewhere. It is the sum of the indicator
function of `clusterBall ω z r₁` and of the solution, vanishing off the annulus, of the Dirichlet
problem on the annulus whose Laplacian is minus the Laplacian of this indicator function. -/
noncomputable def harmonicCutoff (ω : Config d) (z : Site d) (r₁ r₂ : ℝ) : Site d → ℝ :=
  fun x => (if x ∈ clusterBall ω z r₁ then 1 else 0) +
    (exists_laplacian_eq (D := clusterBall ω z r₂ \ clusterBall ω z r₁)
      (fun _ hy => coe_clusterBall_subset z r₂ (mem_sdiff.1 hy).1)
      fun y => -laplacian ω (fun x => if x ∈ clusterBall ω z r₁ then (1 : ℝ) else 0) y).choose x

/-- The harmonic cutoff is the indicator function of the inner ball plus a correction vanishing
off the annulus, whose Laplacian on the annulus cancels that of the indicator function. -/
private theorem exists_harmonicCutoff_eq (ω : Config d) (z : Site d) (r₁ r₂ : ℝ) :
    ∃ w : Site d → ℝ, (∀ x, x ∉ clusterBall ω z r₂ \ clusterBall ω z r₁ → w x = 0) ∧
      (∀ x ∈ clusterBall ω z r₂ \ clusterBall ω z r₁, laplacian ω w x =
        -laplacian ω (fun y => if y ∈ clusterBall ω z r₁ then (1 : ℝ) else 0) x) ∧
      ∀ x, harmonicCutoff ω z r₁ r₂ x = (if x ∈ clusterBall ω z r₁ then 1 else 0) + w x := by
  have h := exists_laplacian_eq (D := clusterBall ω z r₂ \ clusterBall ω z r₁)
    (fun _ hy => coe_clusterBall_subset z r₂ (mem_sdiff.1 hy).1)
    fun y => -laplacian ω (fun x => if x ∈ clusterBall ω z r₁ then (1 : ℝ) else 0) y
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, fun _ => rfl⟩

variable {z x : Site d} {r₁ r₂ R s M : ℝ}

/-- Off the annulus, the harmonic cutoff is the indicator function of the inner ball. -/
private theorem harmonicCutoff_of_notMem_sdiff
    (hx : x ∉ clusterBall ω z r₂ \ clusterBall ω z r₁) :
    harmonicCutoff ω z r₁ r₂ x = if x ∈ clusterBall ω z r₁ then 1 else 0 := by
  obtain ⟨w, hw, -, heq⟩ := exists_harmonicCutoff_eq ω z r₁ r₂
  rw [heq, hw x hx, add_zero]

/-- The harmonic cutoff equals `1` on the inner ball. -/
theorem harmonicCutoff_of_mem (hx : x ∈ clusterBall ω z r₁) : harmonicCutoff ω z r₁ r₂ x = 1 := by
  rw [harmonicCutoff_of_notMem_sdiff fun h => (mem_sdiff.1 h).2 hx]
  simp only [hx, ↓reduceIte]

/-- The harmonic cutoff vanishes off the outer ball. -/
theorem harmonicCutoff_of_notMem (hr : r₁ ≤ r₂) (hx : x ∉ clusterBall ω z r₂) :
    harmonicCutoff ω z r₁ r₂ x = 0 := by
  have hx₁ : x ∉ clusterBall ω z r₁ := fun h => hx (clusterBall_mono z hr h)
  rw [harmonicCutoff_of_notMem_sdiff fun h => hx (mem_sdiff.1 h).1]
  simp only [hx₁, ↓reduceIte]

/-- The harmonic cutoff is harmonic on the annulus between the two balls. -/
theorem laplacian_harmonicCutoff (hx : x ∈ clusterBall ω z r₂) (hx' : x ∉ clusterBall ω z r₁) :
    laplacian ω (harmonicCutoff ω z r₁ r₂) x = 0 := by
  obtain ⟨w, -, hL, heq⟩ := exists_harmonicCutoff_eq ω z r₁ r₂
  rw [show harmonicCutoff ω z r₁ r₂ =
      fun y => (if y ∈ clusterBall ω z r₁ then (1 : ℝ) else 0) + w y from funext heq,
    laplacian_add_apply, hL x (mem_sdiff.2 ⟨hx, hx'⟩), add_neg_cancel]

/-- Off the annulus, the harmonic cutoff takes values in `[0, 1]`. -/
private theorem harmonicCutoff_mem_Icc_of_notMem_sdiff
    (hx : x ∉ clusterBall ω z r₂ \ clusterBall ω z r₁) :
    0 ≤ harmonicCutoff ω z r₁ r₂ x ∧ harmonicCutoff ω z r₁ r₂ x ≤ 1 := by
  rw [harmonicCutoff_of_notMem_sdiff hx]
  split_ifs <;> norm_num

private theorem coe_sdiff_clusterBall_subset (ω : Config d) (z : Site d) (r₁ r₂ : ℝ) :
    ((clusterBall ω z r₂ \ clusterBall ω z r₁ : Finset (Site d)) : Set (Site d)) ⊆
      infiniteCluster ω :=
  fun _ hy => coe_clusterBall_subset z r₂ (mem_sdiff.1 hy).1

/-- The harmonic cutoff is nonnegative. -/
theorem harmonicCutoff_nonneg (x : Site d) : 0 ≤ harmonicCutoff ω z r₁ r₂ x := by
  by_cases hx : x ∈ clusterBall ω z r₂ \ clusterBall ω z r₁
  · refine neg_nonpos.1 (le_of_laplacian_nonpos (coe_sdiff_clusterBall_subset ω z r₁ r₂)
      (f := fun y => -harmonicCutoff ω z r₁ r₂ y) (M := 0) (fun y hy => ?_)
      (fun y _ y' _ hy' => neg_nonpos.2 (harmonicCutoff_mem_Icc_of_notMem_sdiff hy').1) hx)
    rw [laplacian_neg_apply, laplacian_harmonicCutoff (mem_sdiff.1 hy).1 (mem_sdiff.1 hy).2,
      neg_zero]
  · exact (harmonicCutoff_mem_Icc_of_notMem_sdiff hx).1

/-- The harmonic cutoff is at most `1`. -/
theorem harmonicCutoff_le_one (x : Site d) : harmonicCutoff ω z r₁ r₂ x ≤ 1 := by
  by_cases hx : x ∈ clusterBall ω z r₂ \ clusterBall ω z r₁
  · refine le_of_laplacian_nonpos (coe_sdiff_clusterBall_subset ω z r₁ r₂)
      (f := harmonicCutoff ω z r₁ r₂) (M := 1) (fun y hy => ?_)
      (fun y _ y' _ hy' => (harmonicCutoff_mem_Icc_of_notMem_sdiff hy').2) hx
    rw [laplacian_harmonicCutoff (mem_sdiff.1 hy).1 (mem_sdiff.1 hy).2]
  · exact (harmonicCutoff_mem_Icc_of_notMem_sdiff hx).2

/-- The total variation of the Laplacian of the harmonic cutoff over a ball containing the outer
ball and its open neighbours is twice its energy. -/
theorem sum_abs_laplacian_harmonicCutoff (hr : r₁ ≤ r₂) (hR : r₂ + 1 ≤ R) :
    ∑ x ∈ clusterBall ω z R, |laplacian ω (harmonicCutoff ω z r₁ r₂) x| =
      2 * energy ω (clusterBall ω z R) (harmonicCutoff ω z r₁ r₂) := by
  set χ := harmonicCutoff ω z r₁ r₂ with hχ
  set A := clusterBall ω z R with hA
  have h₂A : clusterBall ω z r₂ ⊆ A := clusterBall_mono z (by linarith)
  have h₂A' : ∀ y ∈ clusterBall ω z r₂, ∀ y', OpenAdj ω y y' → y' ∈ A := fun y hy y' hyy' =>
    clusterBall_mono z hR (mem_clusterBall_of_openAdj hy hyy')
  have hχ₂ : ∀ y ∉ clusterBall ω z r₂, χ y = 0 := fun y hy => harmonicCutoff_of_notMem hr hy
  -- Summation by parts.
  have hparts : ∑ x ∈ A, χ x * laplacian ω χ x = energy ω A χ :=
    sum_mul_laplacian_eq_bondForm (fun y hy => hχ₂ y fun h => hy (h₂A h))
      (fun y i hω hy => h₂A' _ (by_contra fun h => hy (hχ₂ _ h)) y
        (openAdj_add_unitVec hω).symm) χ
  -- Neutrality of the Laplacian.
  have hneutral : ∑ x ∈ A, laplacian ω χ x = 0 := sum_laplacian_eq_zero_of_subset hχ₂ h₂A h₂A'
  -- The sign of the Laplacian: `|Δχ| = (2 χ - 1) Δχ`.
  have hpt : ∀ x, |laplacian ω χ x| = 2 * (χ x * laplacian ω χ x) - laplacian ω χ x := by
    intro x
    by_cases h₁ : x ∈ clusterBall ω z r₁
    · have h1 : χ x = 1 := harmonicCutoff_of_mem h₁
      have hL : 0 ≤ laplacian ω χ x := laplacian_apply_nonneg_of_le fun y _ =>
        (harmonicCutoff_le_one y).trans_eq h1.symm
      rw [abs_of_nonneg hL, h1]
      ring
    · by_cases h₂ : x ∈ clusterBall ω z r₂
      · rw [laplacian_harmonicCutoff h₂ h₁]
        simp
      · have h0 : χ x = 0 := hχ₂ x h₂
        have hL : laplacian ω χ x ≤ 0 := laplacian_apply_nonpos_of_le fun y _ =>
          h0.trans_le (harmonicCutoff_nonneg y)
        rw [abs_of_nonpos hL, h0]
        ring
  rw [sum_congr rfl fun x _ => hpt x, sum_sub_distrib, ← mul_sum, hparts, hneutral, sub_zero]

/-- **Energy of the harmonic cutoff.** Over a ball containing the outer ball and its open
neighbours, the energy of the harmonic cutoff is at most `d |B| / (r₂ - r₁)^2`, with `|B|` the
number of sites of the ball. -/
theorem energy_harmonicCutoff_le (hr : r₁ < r₂) (hR : r₂ + 1 ≤ R) :
    energy ω (clusterBall ω z R) (harmonicCutoff ω z r₁ r₂) ≤
      d * (clusterBall ω z R).card / (r₂ - r₁) ^ 2 := by
  -- The Dirichlet principle, against the Lipschitz cutoff.
  have hle : energy ω (clusterBall ω z R) (harmonicCutoff ω z r₁ r₂) ≤
      energy ω (clusterBall ω z R) (clusterRamp ω z r₁ r₂) := by
    refine energy_le_of_laplacian_eq_zero (D := clusterBall ω z r₂ \ clusterBall ω z r₁)
      (sdiff_subset.trans (clusterBall_mono z (by linarith)))
      (fun x i hω hx => clusterBall_mono z hR
        (mem_clusterBall_of_openAdj (mem_sdiff.1 hx).1 (openAdj_add_unitVec hω).symm))
      (fun x hx => laplacian_harmonicCutoff (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2)
      (fun x hx => ?_)
    by_cases h₁ : x ∈ clusterBall ω z r₁
    · rw [harmonicCutoff_of_mem h₁, clusterRamp_of_mem hr h₁ le_rfl]
    · have h₂ : x ∉ clusterBall ω z r₂ := fun h => hx (mem_sdiff.2 ⟨h, h₁⟩)
      rw [harmonicCutoff_of_notMem hr.le h₂, clusterRamp_of_notMem hr h₂]
  refine hle.trans ((energy_le_of_abs_sub_le (L := 1 / (r₂ - r₁)) fun x hx i hω =>
    abs_clusterRamp_sub_le hr (mem_clusterBall.1 hx).1 (openAdj_add_unitVec hω)).trans_eq ?_)
  rw [div_pow, one_pow, mul_one_div]

/-- **Energy of the harmonic cutoff between half and three quarters of a ball.** For `d ≥ 2`
and `s ≥ 4`, the harmonic cutoff between `clusterBall ω z (s / 2)` and
`clusterBall ω z (3 s / 4)` has energy at most `16 d 5^d s^(d - 2)` over `clusterBall ω z s`. -/
theorem energy_harmonicCutoff_half_le (hd : 2 ≤ d) (hs : 4 ≤ s) :
    energy ω (clusterBall ω z s) (harmonicCutoff ω z (s / 2) (3 * s / 4)) ≤
      16 * d * 5 ^ d * s ^ (d - 2) := by
  have hs0 : 0 < s := by linarith
  have hcard := (card_clusterBall_le (ω := ω) z hs0.le).trans
    (two_mul_add_three_pow_le hd (by linarith))
  calc energy ω (clusterBall ω z s) (harmonicCutoff ω z (s / 2) (3 * s / 4))
      ≤ d * (clusterBall ω z s).card / (3 * s / 4 - s / 2) ^ 2 :=
        energy_harmonicCutoff_le (by linarith) (by linarith)
    _ ≤ d * (5 ^ d * s ^ (d - 2) * s ^ 2) / (3 * s / 4 - s / 2) ^ 2 := by gcongr
    _ = 16 * d * 5 ^ d * s ^ (d - 2) := by
      field_simp
      ring

/-! ### The Caccioppoli inequality -/

/-- **Caccioppoli inequality**, with general radii: let `r + 1 ≤ a < b` and `b + 1 ≤ s`. A
function harmonic on `clusterBall ω z s` and bounded by `M` there has energy at most
`d |B| M^2 / (b - a)^2` over `clusterBall ω z r`, with `|B|` the number of sites of
`clusterBall ω z s`. -/
private theorem energy_le_of_laplacian_eq_zero_of_abs_le_aux {r a b : ℝ} (hra : r + 1 ≤ a)
    (hab : a < b) (hbs : b + 1 ≤ s) {h : Site d → ℝ}
    (hL : ∀ x ∈ clusterBall ω z s, laplacian ω h x = 0)
    (hM : ∀ x ∈ clusterBall ω z s, |h x| ≤ M) :
    energy ω (clusterBall ω z r) h ≤
      d * (clusterBall ω z s).card * (M ^ 2 * (1 / (b - a)) ^ 2) := by
  set B := clusterBall ω z s with hB
  set ψ := clusterRamp ω z a b with hψ
  have hBψ : ∀ y, ψ y ≠ 0 → y ∈ clusterBall ω z b := fun y hy =>
    mem_clusterBall_of_clusterRamp_ne_zero hab hy
  -- On the bonds with lower endpoint in `clusterBall ω z r`, the cutoff `ψ` equals `1`.
  have h₁ : energy ω (clusterBall ω z r) h ≤ energy ω B (fun x => ψ x * h x) := by
    refine le_trans (le_of_eq ?_)
      (energy_mono (A := clusterBall ω z r) (clusterBall_mono z (by linarith)) _)
    unfold energy bondForm
    refine sum_congr rfl fun x hx => sum_congr rfl fun i _ => ?_
    split_ifs with hω
    · have hx1 : ψ x = 1 := clusterRamp_of_mem hab hx (by linarith)
      have hy1 : ψ (x + unitVec i) = 1 :=
        clusterRamp_of_mem hab (mem_clusterBall_of_openAdj hx (openAdj_add_unitVec hω)) hra
      simp only [hx1, hy1, one_mul]
    · rfl
  -- The bondwise identity
  -- `(ψ_x h_x - ψ_y h_y)^2 = (ψ_x^2 h_x - ψ_y^2 h_y) (h_x - h_y) + h_x h_y (ψ_x - ψ_y)^2`.
  have h₂ : energy ω B (fun x => ψ x * h x) =
      bondForm ω B (fun x => ψ x ^ 2 * h x) h + ∑ x ∈ B, ∑ i : Fin d,
        (if ω (x, i) then h x * h (x + unitVec i) * (ψ x - ψ (x + unitVec i)) ^ 2 else 0) := by
    unfold energy bondForm
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  -- Summation by parts, since `h` is harmonic on `B`.
  have h₃ : bondForm ω B (fun x => ψ x ^ 2 * h x) h = 0 := by
    rw [← sum_mul_laplacian_eq_bondForm]
    · exact sum_eq_zero fun x hx => by rw [hL x hx, mul_zero]
    · intro x hx
      have h0 : ψ x = 0 := by_contra fun hne => hx (clusterBall_mono z (by linarith) (hBψ x hne))
      simp only [h0]
      ring
    · intro x i hω hx
      have hne : ψ (x + unitVec i) ≠ 0 := fun h0 => hx (by simp only [h0]; ring)
      exact clusterBall_mono z hbs
        (mem_clusterBall_of_openAdj (hBψ _ hne) (openAdj_add_unitVec hω).symm)
  -- The remaining terms are bounded on each bond.
  have h₄ : ∀ x ∈ B, ∀ i : Fin d,
      (if ω (x, i) then h x * h (x + unitVec i) * (ψ x - ψ (x + unitVec i)) ^ 2 else 0) ≤
        M ^ 2 * (1 / (b - a)) ^ 2 := by
    intro x hx i
    split_ifs with hω
    · by_cases heq : ψ x = ψ (x + unitVec i)
      · rw [heq, sub_self]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        positivity
      · have hy : x + unitVec i ∈ B := by
          by_cases h0 : ψ x = 0
          · have hne : ψ (x + unitVec i) ≠ 0 := fun h' => heq (h0.trans h'.symm)
            exact clusterBall_mono z (by linarith) (hBψ _ hne)
          · exact clusterBall_mono z hbs
              (mem_clusterBall_of_openAdj (hBψ x h0) (openAdj_add_unitVec hω))
        have hhx := hM x hx
        have hhy := hM _ hy
        have hM0 : 0 ≤ M := (abs_nonneg _).trans hhx
        have hψx := abs_clusterRamp_sub_le (z := z) hab (mem_clusterBall.1 hx).1
          (openAdj_add_unitVec hω)
        calc h x * h (x + unitVec i) * (ψ x - ψ (x + unitVec i)) ^ 2
            ≤ |h x * h (x + unitVec i)| * (ψ x - ψ (x + unitVec i)) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          _ = |h x| * |h (x + unitVec i)| * |ψ x - ψ (x + unitVec i)| ^ 2 := by
              rw [abs_mul, sq_abs]
          _ ≤ M * M * (1 / (b - a)) ^ 2 := by
              gcongr
          _ = M ^ 2 * (1 / (b - a)) ^ 2 := by ring
    · positivity
  calc energy ω (clusterBall ω z r) h ≤ energy ω B (fun x => ψ x * h x) := h₁
    _ = ∑ x ∈ B, ∑ i : Fin d,
        (if ω (x, i) then h x * h (x + unitVec i) * (ψ x - ψ (x + unitVec i)) ^ 2 else 0) := by
      rw [h₂, h₃, zero_add]
    _ ≤ ∑ x ∈ B, ∑ _i : Fin d, M ^ 2 * (1 / (b - a)) ^ 2 :=
      sum_le_sum fun x hx => sum_le_sum fun i _ => h₄ x hx i
    _ = d * B.card * (M ^ 2 * (1 / (b - a)) ^ 2) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- **Caccioppoli inequality.** Let `d ≥ 2` and `s ≥ 40`. A function harmonic on
`clusterBall ω z s` and bounded by `M` there has energy at most `400 d 5^d M^2 s^(d - 2)` over
`clusterBall ω z (4 s / 5)`. -/
theorem energy_le_of_laplacian_eq_zero_of_abs_le (hd : 2 ≤ d) (hs : 40 ≤ s) {h : Site d → ℝ}
    (hL : ∀ x ∈ clusterBall ω z s, laplacian ω h x = 0)
    (hM : ∀ x ∈ clusterBall ω z s, |h x| ≤ M) :
    energy ω (clusterBall ω z (4 * s / 5)) h ≤ 400 * d * 5 ^ d * M ^ 2 * s ^ (d - 2) := by
  have hs0 : 0 < s := by linarith
  have key := energy_le_of_laplacian_eq_zero_of_abs_le_aux (a := 4 * s / 5 + 1)
    (b := 9 * s / 10 - 1) le_rfl (by linarith) (by linarith) hL hM
  have hcard := (card_clusterBall_le (ω := ω) z hs0.le).trans
    (two_mul_add_three_pow_le hd (by linarith))
  have hgap : 0 < 9 * s / 10 - 1 - (4 * s / 5 + 1) := by linarith
  have hL₀ : 0 ≤ 1 / (9 * s / 10 - 1 - (4 * s / 5 + 1)) := by positivity
  have hL₁ : 1 / (9 * s / 10 - 1 - (4 * s / 5 + 1)) ≤ 20 / s := by
    rw [div_le_div_iff₀ hgap hs0]
    linarith
  calc energy ω (clusterBall ω z (4 * s / 5)) h
      ≤ d * (clusterBall ω z s).card *
          (M ^ 2 * (1 / (9 * s / 10 - 1 - (4 * s / 5 + 1))) ^ 2) := key
    _ ≤ d * (5 ^ d * s ^ (d - 2) * s ^ 2) * (M ^ 2 * (20 / s) ^ 2) := by
      gcongr
    _ = 400 * d * 5 ^ d * M ^ 2 * s ^ (d - 2) := by
      field_simp
      ring

end SandpileBall
