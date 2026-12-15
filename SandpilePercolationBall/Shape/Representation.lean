import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Sandpile.OneStep
import SandpilePercolationBall.LocalDensity.Statement

/-!
# The Green representation of the odometer function

Let `u` be the odometer function of the sandpile with `n` grains at `o ∈ V`, and let
`η = n δ_o + Δ u` be its stabilization (`heights ω o n u`). This file proves the facts on `u` used
in Section 4.

* Only vertices of `V` topple, so `u` and `Δ u` vanish off `V`. If `o ∈ V`, then so does `η`.
  Off `o`, we have `-Δ(-u) = η`.
* The representation (4.1) (`IsOdometer.natCast_eq`): since `u` has finite support and
  `n δ_o - η = -Δ u` is a neutral charge on a finite subset of `V`, for every Green function `g`
  normalized at infinity by `Γ` and every `x ∈ V`,
  `u(x) = n g_R(x, o) - ∑_y g_R(x, y) η(y)`, where `g_R = shiftedGreen d a R g`. The shift cancels
  since `∑_y η(y) = n`.
* The scaled form of (4.1) (`IsOdometer.natCast_div_sq_eq`): for `l > 0`,
  `l^{-2} u(x) = (n / l^d) l^{d-2} g_l(x, o) - l^{-d} ∑_y l^{d-2} g_l(x, y) η(y)`. For
  `l = R = n^{1/d}` and `n ≥ 1`, the factor `n / l^d` is one
  (`IsOdometer.natCast_div_scale_sq_eq`).
* The scale `R = n^{1/d}`: `R^d = n` (`scale_pow`), and `|X_x| = |x - o| / R`
  (`norm_scaledPosition`).
* The hypotheses of Theorem 3.3 for `v = -u` (`IsOdometer.isStableOn_laplacian_neg`,
  `IsOdometer.isBurnable_laplacian_neg`): on every set `D` of vertices other than `o` that topple,
  `-Δ v = η` is stable and has no forbidden subconfiguration (`IsBurnable`).
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Forbidden subconfigurations depend only on the values on the set -/

section Burnable

variable {ω : Config d} {η η' : Site d → ℤ} {F : Set (Site d)}

/-- If `η` has no forbidden subconfiguration in `F` and `η' = η` on `F`, then neither has `η'`. -/
theorem IsBurnable.congr (h : IsBurnable ω η F) (h' : Set.EqOn η η' F) : IsBurnable ω η' F := by
  intro E hE hEF
  obtain ⟨x, hx, hle⟩ := h E hE hEF
  exact ⟨x, hx, (h' (hEF hx)) ▸ hle⟩

/-- Having no forbidden subconfiguration in `F` depends only on the values on `F`. -/
theorem isBurnable_congr (h : Set.EqOn η η' F) : IsBurnable ω η F ↔ IsBurnable ω η' F :=
  ⟨fun hη => hη.congr h, fun hη' => hη'.congr h.symm⟩

end Burnable

/-! ### The Laplacian of integer functions as real functions -/

/-- The Laplacian commutes with the cast from `ℤ` to `ℝ`. -/
theorem laplacian_intCast_apply (ω : Config d) (f : Site d → ℤ) (x : Site d) :
    laplacian ω (fun y => (f y : ℝ)) x = ((laplacian ω f x : ℤ) : ℝ) := by
  unfold laplacian
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-! ### The scale `R = n^{1/d}` -/

section Scale

/-- The scale is nonnegative. -/
theorem scale_nonneg (d n : ℕ) : 0 ≤ scale d n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- The scale is positive as soon as there is a grain. -/
theorem scale_pos (d : ℕ) {n : ℕ} (hn : 0 < n) : 0 < scale d n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _

/-- `R^d = n` for `R = n^{1/d}`, in dimension `d ≥ 1`. -/
theorem scale_pow (hd : d ≠ 0) (n : ℕ) : scale d n ^ d = n := by
  rw [scale, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hd]

/-- `R^d = n` for `R = n^{1/d}`, with a real exponent, in dimension `d ≥ 1`. -/
theorem scale_rpow (hd : d ≠ 0) (n : ℕ) : scale d n ^ (d : ℝ) = n := by
  rw [Real.rpow_natCast, scale_pow hd]

/-- With no grain the scale vanishes, in dimension `d ≥ 1`. -/
theorem scale_zero (hd : d ≠ 0) : scale d 0 = 0 := by
  have h := scale_pow hd 0
  rw [Nat.cast_zero] at h
  exact pow_eq_zero_iff hd |>.1 h

/-- The scale tends to infinity with the number of grains, in dimension `d ≥ 1`. -/
theorem tendsto_scale_atTop (hd : d ≠ 0) : Tendsto (fun n : ℕ => scale d n) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / d)).comp tendsto_natCast_atTop_atTop

/-- The norm of the scaled position is the distance to the source divided by the scale. -/
theorem norm_scaledPosition (o : Site d) (n : ℕ) (x : Site d) :
    ‖scaledPosition d o n x‖ = dist (toEuclidean x) (toEuclidean o) / scale d n := by
  rw [scaledPosition, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (scale_nonneg d n),
    ← dist_eq_norm, inv_mul_eq_div]

/-- For `d ≥ 2`, the real power `R^{d-2}` is the natural power `R^{d-2}`. -/
theorem rpow_natCast_sub_two (hd : 2 ≤ d) (R : ℝ) : R ^ ((d : ℝ) - 2) = R ^ (d - 2) := by
  rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_two]

/-- For `l > 0`, `l^{-2} = l^{-d} l^{d-2}`. -/
theorem inv_sq_eq_inv_pow_mul_rpow {l : ℝ} (hl : 0 < l) :
    (l ^ 2)⁻¹ = (l ^ d)⁻¹ * l ^ ((d : ℝ) - 2) := by
  rw [Real.rpow_sub hl, Real.rpow_natCast, Real.rpow_two]
  field_simp

end Scale

/-! ### Support of the odometer function and of the stabilization -/

section Support

variable {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ}

/-- The odometer function vanishes off `V`: only vertices of `V` topple. -/
theorem IsOdometer.eq_zero_of_notMem_infiniteCluster (hu : IsOdometer ω o n u) {x : Site d}
    (hx : x ∉ infiniteCluster ω) : u x = 0 :=
  Nat.eq_zero_of_not_pos fun h => hx (hu.mem_infiniteCluster_of_pos h)

/-- `Δ u` vanishes off `V`, since `V` is closed under open neighbors. -/
theorem IsOdometer.laplacian_eq_zero_of_notMem (hu : IsOdometer ω o n u) {x : Site d}
    (hx : x ∉ infiniteCluster ω) : laplacian ω (fun y => (u y : ℤ)) x = 0 := by
  refine laplacian_apply_eq_zero ?_ fun y hxy => ?_
  · rw [hu.eq_zero_of_notMem_infiniteCluster hx, Nat.cast_zero]
  · rw [hu.eq_zero_of_notMem_infiniteCluster fun hy =>
      hx (mem_infiniteCluster_of_openAdj hy hxy.symm), Nat.cast_zero]

/-- If `o ∈ V`, the stabilization vanishes off `V`. -/
theorem IsOdometer.heights_eq_zero_of_notMem (hu : IsOdometer ω o n u)
    (ho : o ∈ infiniteCluster ω) {x : Site d} (hx : x ∉ infiniteCluster ω) :
    heights ω o n u x = 0 := by
  rw [heights, Pi.sub_apply, pointMass_apply_of_ne fun (h : x = o) => hx (h ▸ ho),
    hu.laplacian_eq_zero_of_notMem hx, sub_zero]

/-- If `o ∈ V`, the vertices with nonzero stabilization lie in `V`. -/
theorem IsOdometer.mem_infiniteCluster_of_heights_ne_zero (hu : IsOdometer ω o n u)
    (ho : o ∈ infiniteCluster ω) {x : Site d} (hx : heights ω o n u x ≠ 0) :
    x ∈ infiniteCluster ω := by
  by_contra h
  exact hx (hu.heights_eq_zero_of_notMem ho h)

/-- Off the source, `-Δ(-u) = η`. -/
theorem laplacian_neg_eq_heights (ω : Config d) (o : Site d) (n : ℕ) (u : Site d → ℕ)
    {x : Site d} (hxo : x ≠ o) :
    laplacian ω (fun y => -(u y : ℤ)) x = heights ω o n u x := by
  rw [laplacian_neg_apply, heights, Pi.sub_apply, pointMass_apply_of_ne hxo, zero_sub]

/-- `-Δ u = n δ_o - η`. -/
theorem laplacian_eq_pointMass_sub_heights (ω : Config d) (o : Site d) (n : ℕ)
    (u : Site d → ℕ) (x : Site d) :
    laplacian ω (fun y => (u y : ℤ)) x = pointMass o n x - heights ω o n u x := by
  rw [heights, Pi.sub_apply, sub_sub_cancel]

/-- The stabilization adds up to `n` over every finite set outside of which it vanishes. -/
theorem IsOdometer.sum_heights (hu : IsOdometer ω o n u) {S : Finset (Site d)}
    (hS : ∀ y ∉ S, heights ω o n u y = 0) : ∑ y ∈ S, heights ω o n u y = n := by
  rw [← hu.finsum_heights, finsum_eq_sum_of_support_subset _ fun y hy => ?_]
  by_contra h
  exact hy (hS y h)

end Support

/-! ### The Green representation -/

section Representation

variable {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ} {a : ℝ}
  {g : Site d → Site d → ℝ}

/-- **The representation (4.1), finite form.** Let `S ⊆ V` be finite with `o ∈ S`, and let `η`
vanish off `S`. Then `u(x) = n g(x, o) - ∑_{y ∈ S} g(x, y) η(y)` for every `x ∈ V`. -/
theorem IsOdometer.natCast_eq_sum (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hu : IsOdometer ω o n u) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) (hoS : o ∈ S)
    (hsS : ∀ y ∉ S, heights ω o n u y = 0) {x : Site d} (hx : x ∈ infiniteCluster ω) :
    (u x : ℝ) = n * g x o - ∑ y ∈ S, g x y * heights ω o n u y := by
  have hfin : {y | y ∈ infiniteCluster ω ∧ (u y : ℝ) ≠ 0}.Finite :=
    hu.finite_support.subset fun y hy => by exact_mod_cast hy.2
  -- `-Δ u = n δ_o - η`
  have hL : ∀ y, laplacian ω (fun z => (u z : ℝ)) y =
      (pointMass o n y : ℝ) - heights ω o n u y := fun y => by
    rw [show (fun z => (u z : ℝ)) = fun z => (((u z : ℤ)) : ℝ) from rfl,
      laplacian_intCast_apply, laplacian_eq_pointMass_sub_heights, Int.cast_sub]
  have hLS : ∀ y ∈ infiniteCluster ω, y ∉ S → laplacian ω (fun z => (u z : ℝ)) y = 0 := by
    intro y _ hyS
    rw [hL, pointMass_apply_of_ne fun (h : y = o) => hyS (h ▸ hoS), hsS y hyS]
    simp
  rw [hg.eq_sum_mul_laplacian hd hfin hS hLS hx]
  simp only [hL, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single o (fun y _ hyo => by rw [pointMass_apply_of_ne hyo]; simp)
    (fun h => absurd hoS h), pointMass, ite_eq_left rfl]
  push_cast
  ring

/-- If `o ∈ V`, the stabilization vanishes off a finite subset of `V` containing `o`. -/
theorem IsOdometer.exists_finset_heights (hu : IsOdometer ω o n u)
    (ho : o ∈ infiniteCluster ω) :
    ∃ S : Finset (Site d), (S : Set (Site d)) ⊆ infiniteCluster ω ∧ o ∈ S ∧
      ∀ y ∉ S, heights ω o n u y = 0 := by
  classical
  refine ⟨insert o hu.finite_support_heights.toFinset, fun y hy => ?_,
    Finset.mem_insert_self _ _, fun y hy => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ho
    · exact hu.mem_infiniteCluster_of_heights_ne_zero ho
        ((Set.Finite.mem_toFinset _).1 hy)
  · by_contra h
    exact hy (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 h))

/-- A finite sum against `η` over a set outside of which `η` vanishes is the sum over all
vertices. -/
theorem finsum_mul_heights_eq_sum {o : Site d} {n : ℕ} {u : Site d → ℕ} (f : Site d → ℝ)
    {S : Finset (Site d)} (hsS : ∀ y ∉ S, heights ω o n u y = 0) :
    ∑ᶠ y, f y * heights ω o n u y = ∑ y ∈ S, f y * heights ω o n u y := by
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  by_contra h
  exact hy (by simp [hsS y h])

/-- If `o ∈ V`, sums against `η` over `V` are sums over all vertices. -/
theorem IsOdometer.finsum_mem_infiniteCluster_heights_mul (hu : IsOdometer ω o n u)
    (ho : o ∈ infiniteCluster ω) (f : Site d → ℝ) :
    ∑ᶠ y ∈ infiniteCluster ω, (heights ω o n u y : ℝ) * f y =
      ∑ᶠ y, (heights ω o n u y : ℝ) * f y := by
  rw [finsum_mem_def]
  refine finsum_congr fun y => ?_
  by_cases hy : y ∈ infiniteCluster ω
  · exact Set.indicator_of_mem hy _
  · rw [Set.indicator_of_notMem hy, hu.heights_eq_zero_of_notMem ho hy, Int.cast_zero, zero_mul]

/-- **The representation (4.1).** For a Green function `g` normalized at infinity by `Γ`, `o ∈ V`,
`x ∈ V` and every scale `R`, `u(x) = n g_R(x, o) - ∑_y g_R(x, y) η(y)`, where
`g_R = shiftedGreen d a R g`. The shift cancels since `∑_y η(y) = n`. -/
theorem IsOdometer.natCast_eq (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω) (R : ℝ) {x : Site d}
    (hx : x ∈ infiniteCluster ω) :
    (u x : ℝ) = n * shiftedGreen d a R g x o -
      ∑ᶠ y, shiftedGreen d a R g x y * heights ω o n u y := by
  obtain ⟨S, hS, hoS, hsS⟩ := hu.exists_finset_heights ho
  have hsum : ∑ y ∈ S, (heights ω o n u y : ℝ) = n := by
    rw [← Int.cast_sum, hu.sum_heights hsS, Int.cast_natCast]
  rw [finsum_mul_heights_eq_sum _ hsS, hu.natCast_eq_sum hd hg hS hoS hsS hx]
  simp only [shiftedGreen, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  ring

/-- **The scaled form of (4.1).** For `o ∈ V`, `l > 0` and `x ∈ V`,
`l^{-2} u(x) = (n / l^d) l^{d-2} g_l(x, o) - l^{-d} ∑_y l^{d-2} g_l(x, y) η(y)`. -/
theorem IsOdometer.natCast_div_sq_eq (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω) {l : ℝ} (hl : 0 < l) {x : Site d}
    (hx : x ∈ infiniteCluster ω) :
    (u x : ℝ) / l ^ 2 = n / l ^ d * (l ^ ((d : ℝ) - 2) * shiftedGreen d a l g x o) -
      (l ^ d)⁻¹ * ∑ᶠ y, l ^ ((d : ℝ) - 2) * shiftedGreen d a l g x y * heights ω o n u y := by
  simp_rw [mul_assoc (l ^ ((d : ℝ) - 2))]
  rw [← mul_finsum, div_eq_mul_inv, inv_sq_eq_inv_pow_mul_rpow (d := d) hl,
    hu.natCast_eq hd hg ho l hx]
  ring

/-- **The scaled form of (4.1) at `R = n^{1/d}`.** For `n ≥ 1`, `o ∈ V` and `x ∈ V`,
`R^{-2} u(x) = R^{d-2} g_R(x, o) - n⁻¹ ∑_y R^{d-2} g_R(x, y) η(y)`. -/
theorem IsOdometer.natCast_div_scale_sq_eq (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω) (hn : 0 < n) {x : Site d}
    (hx : x ∈ infiniteCluster ω) :
    (u x : ℝ) / scale d n ^ 2 =
      scale d n ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d n) g x o -
        (n : ℝ)⁻¹ * ∑ᶠ y, scale d n ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d n) g x y *
          heights ω o n u y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [hu.natCast_div_sq_eq hd hg ho (scale_pos d hn) hx, scale_pow (by omega), div_self hn',
    one_mul]

end Representation

/-! ### The hypotheses of Theorem 3.3 for `-u` -/

section LocalDensity

variable {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ} {D : Set (Site d)}

/-- On a set of vertices of `V` avoiding `o`, `-Δ(-u) = η` is stable. -/
theorem IsOdometer.isStableOn_laplacian_neg (hu : IsOdometer ω o n u)
    (hD : D ⊆ infiniteCluster ω) (hDo : o ∉ D) :
    IsStableOn ω (laplacian ω fun x => -(u x : ℤ)) D := by
  intro x hx
  rw [laplacian_neg_eq_heights ω o n u fun (h : x = o) => hDo (h ▸ hx)]
  exact ⟨hu.heights_nonneg x, hu.heights_lt_degree (hD hx)⟩

/-- On a set of vertices that topple and avoid `o`, `-Δ(-u) = η` has no forbidden
subconfiguration. -/
theorem IsOdometer.isBurnable_laplacian_neg (hu : IsOdometer ω o n u)
    (hD : D ⊆ {x | 0 < u x}) (hDo : o ∉ D) :
    IsBurnable ω (laplacian ω fun x => -(u x : ℤ)) D :=
  (hu.isBurnable.mono hD).congr fun x hx =>
    (laplacian_neg_eq_heights ω o n u fun (h : x = o) => hDo (h ▸ hx)).symm

/-- **Theorem 3.3 applies to `-u`.** On every set `D` of vertices that topple and avoid `o`,
`-Δ(-u)` is stable and has no forbidden subconfiguration. -/
theorem IsOdometer.isStableOn_and_isBurnable_laplacian_neg (hu : IsOdometer ω o n u)
    (hD : D ⊆ {x | 0 < u x}) (hDo : o ∉ D) :
    IsStableOn ω (laplacian ω fun x => -(u x : ℤ)) D ∧
      IsBurnable ω (laplacian ω fun x => -(u x : ℤ)) D :=
  ⟨hu.isStableOn_laplacian_neg (fun _ hx => hu.mem_infiniteCluster_of_pos (hD hx)) hDo,
    hu.isBurnable_laplacian_neg hD hDo⟩

end LocalDensity

end SandpileBall
