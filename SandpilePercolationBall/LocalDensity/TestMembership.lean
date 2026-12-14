import SandpilePercolationBall.LocalDensity.PhaseShift
import SandpilePercolationBall.Sandpile.HarmonicMeasureBall

/-!
# Membership of the actual phases in the test events

Fix a centre `z` of the infinite cluster `V`, an integer `m`, the cluster ball
`D = D_m(z) = V ∩ B_m(z)` and its stencil `∂D`. The phase potential `v_D(r)` of a phase `r` is
compared with real functions of the form
```
  v' = v - H - ⟪b_z, Φ⟫ + t T,
```
where `v` is an integer function whose Laplacian is stable and burnable on `D`, `H` has
Laplacian `t` on `D`, the coordinate lift `Φ : Site d → ℝ^d` is harmonic on `D`, and `T` has
Laplacian `1` on `D` (a torsion function of a larger ball). Then `L v' = L v` on `D`, and if `v` is
integer valued, the phase of `v'` on `D` and its stencil is `r_z = {-H - ⟪b_z, Φ⟫ + t T}`. All
these objects, as well as the slopes, are parameters here; the statements are deterministic.

* **Stencil estimate.** Let `ε = ±1`. If `z` maximizes `ε (v - H) - ⟪b, Φ⟫` against the stencil,
  `‖b - ε b_z‖ ≤ √d ζ m`, `‖Φ y - Φ z‖ ≤ K m` on the stencil, and `T` is within `χ m²` of the
  parabola `(ρ² - |y - z|²) / (2 d κ)` at `z` and on the stencil, then on the stencil
  ```
    ε (v'(y) - v'(z)) ≤ -ε t m² / (2 d κ) + C ((χ + ζ) m² + m),
    C = √d K + 2 |t| + 3 |t| / (2 d κ).
  ```
  The stencil of `D` lies in the shell `m ≤ |y - z| < m + 1`.
* **Comparison.** By the comparison principle `(mp)` with exterior representatives in `[0, 1)`,
  `ε v_D(r)(z) ≥ -max_{∂D} ε (v' - v'(z)) - 1` for every `v'` with phase `r` whose Laplacian is
  an integer, stable and burnable function on `D`.
* **Test membership.** If moreover `|τ_D(z) - m² / (2 d κ)| ≤ χ m²` and `ε (t - λ) = β`, then
  ```
    ε (v_D(r_z)(z) - λ τ_D(z)) ≥ β m² / (2 d κ) - (C + |λ| + 1) ((χ + ζ) m² + m + 1),
  ```
  so for `(C + |λ| + 1) (χ + ζ) ≤ β / (8 d κ)` and `8 d κ (C + |λ| + 1) < β m`, the phase `r_z`
  lies in the test event `B_z(η)` with `η = β / (8 d κ)`.

## Main statements

* `coe_exitSet_eq_stencil`, `le_dist_of_mem_stencil_clusterBall`,
  `dist_lt_of_mem_stencil_clusterBall`: the stencil of `D_m(z)` lies in the shell
  `m ≤ |y - z| < m + 1`.
* `mul_sub_le_of_support`: the stencil estimate at one site, with explicit error.
* `stencil_bound`: the stencil estimate on the stencil of `D_m(z)`.
* `le_mul_phasePotential_of_forall_stencil`: the comparison step.
* `laplacian_sub_sub_inner_add_mul`, `coe_sub_sub_inner_add_mul_eq_extendPhase`: the Laplacian
  and the phase of `v'`.
* `le_mul_phasePotential_sub_mul_torsion`,
  `le_mul_phasePotential_sub_mul_torsion_of_stencil_bound`: the lower bound at the centre.
* `mem_testEvent_of_stencil_bound`: membership in the test event.
* `mem_testEvent_of_support`: membership of `r_z` in the test event, from the support
  inequality, the rounding of the slope, the lift bound and the two torsion tests.
-/

open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Stencils of cluster balls -/

section Stencil

variable {D : Finset (Site d)} {y z : Site d} {r : ℝ}

/-- The stencil of a finite set is its exit set. -/
theorem mem_exitSet_iff_mem_stencil : y ∈ exitSet ω D ↔ y ∈ stencil ω D :=
  mem_exitSet

/-- The stencil of a finite set is its exit set. -/
theorem coe_exitSet_eq_stencil (ω : Config d) (D : Finset (Site d)) :
    (exitSet ω D : Set (Site d)) = stencil ω D :=
  Set.ext fun _ => mem_exitSet

/-- A site of the infinite cluster lies in its cluster balls of positive radius. -/
theorem self_mem_clusterBall (hz : z ∈ infiniteCluster ω) (hr : 0 < r) :
    z ∈ clusterBall ω z r :=
  mem_clusterBall.2 ⟨hz, by rwa [dist_self]⟩

/-- The stencil of `clusterBall ω z r` lies at Euclidean distance at least `r` from `z`. -/
theorem le_dist_of_mem_stencil_clusterBall (hy : y ∈ stencil ω (clusterBall ω z r)) :
    r ≤ dist (toEuclidean y) (toEuclidean z) :=
  le_dist_of_mem_exitSet_clusterBall (mem_exitSet.2 hy)

/-- The stencil of `clusterBall ω z r` lies at Euclidean distance less than `r + 1` from `z`. -/
theorem dist_lt_of_mem_stencil_clusterBall (hy : y ∈ stencil ω (clusterBall ω z r)) :
    dist (toEuclidean y) (toEuclidean z) < r + 1 :=
  dist_lt_of_mem_exitSet_clusterBall (mem_exitSet.2 hy)

/-- A cluster ball with a nonempty stencil has positive radius. -/
theorem pos_of_mem_stencil_clusterBall (hy : y ∈ stencil ω (clusterBall ω z r)) : 0 < r := by
  obtain ⟨-, x, hx, -⟩ := hy
  exact dist_nonneg.trans_lt (mem_clusterBall.1 hx).2

/-- A finite set with a nonempty stencil lives in a lattice of positive dimension. -/
theorem pos_of_mem_stencil (hy : y ∈ stencil ω D) : 0 < d := by
  obtain ⟨-, x, -, i, -⟩ := hy
  exact i.pos

end Stencil

/-! ### The stencil estimate -/

section StencilBound

variable {v H T : Site d → ℝ} {Φ : Site d → Space d} {b bz : Space d}
  {ε t κ χ ζ K ρ : ℝ} {m : ℕ} {y z : Site d}

/-- **Stencil estimate at one site.** Let `ε = ±1` and `v' = v - H - ⟪b_z, Φ⟫ + t T`. Suppose
that the support inequality `ε (v - H)(y) - ⟪b, Φ y⟫ ≤ ε (v - H)(z) - ⟪b, Φ z⟫` holds, that
`‖b - ε b_z‖ ≤ √d ζ m` and `‖Φ y - Φ z‖ ≤ K m`, that `T` is within `χ m²` of the parabola
`(ρ² - |· - z|²) / (2 d κ)` at `y` and at `z`, and that `m ≤ |y - z| ≤ m + 1`. Then
`ε (v'(y) - v'(z)) ≤ -ε t m² / (2 d κ) + (√d K ζ + 2 |t| χ) m² + |t| (2 m + 1) / (2 d κ)`. -/
theorem mul_sub_le_of_support (hε : |ε| = 1) (hκ : 0 ≤ κ)
    (hsupp : ε * (v y - H y) - ⟪b, Φ y⟫ ≤ ε * (v z - H z) - ⟪b, Φ z⟫)
    (hb : ‖b - ε • bz‖ ≤ √d * ζ * m) (hΦ : ‖Φ y - Φ z‖ ≤ K * m)
    (hTy : |T y - (ρ ^ 2 - dist (toEuclidean y) (toEuclidean z) ^ 2) / (2 * d * κ)| ≤
      χ * m ^ 2)
    (hTz : |T z - ρ ^ 2 / (2 * d * κ)| ≤ χ * m ^ 2)
    (hm : (m : ℝ) ≤ dist (toEuclidean y) (toEuclidean z))
    (hm' : dist (toEuclidean y) (toEuclidean z) ≤ m + 1) :
    ε * ((v y - H y - ⟪bz, Φ y⟫ + t * T y) - (v z - H z - ⟪bz, Φ z⟫ + t * T z)) ≤
      -(ε * t) * m ^ 2 / (2 * d * κ) + (√d * K * ζ + 2 * |t| * χ) * m ^ 2 +
        |t| * (2 * m + 1) / (2 * d * κ) := by
  have hc0 : (0 : ℝ) ≤ 2 * d * κ := by positivity
  set δ := dist (toEuclidean y) (toEuclidean z) with hδ
  set c : ℝ := 2 * d * κ with hc
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- The slope part: the support inequality and the rounding of the slope.
  have hslope : ε * (v y - H y - ⟪bz, Φ y⟫) - ε * (v z - H z - ⟪bz, Φ z⟫) ≤
      √d * K * ζ * m ^ 2 := by
    have h₁ : ε * (v y - H y - ⟪bz, Φ y⟫) - ε * (v z - H z - ⟪bz, Φ z⟫) ≤
        ⟪b - ε • bz, Φ y - Φ z⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_left]
      linarith
    have h₂ : ⟪b - ε • bz, Φ y - Φ z⟫ ≤ √d * ζ * m * (K * m) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul hb hΦ (norm_nonneg _) ((norm_nonneg _).trans hb))
    calc _ ≤ _ := h₁
      _ ≤ _ := h₂
      _ = √d * K * ζ * m ^ 2 := by ring
  -- The torsion part: the two torsion tests and `m ≤ |y - z| ≤ m + 1`.
  have htors : |T y - T z + m ^ 2 / c| ≤ 2 * χ * m ^ 2 + (2 * m + 1) / c := by
    have e₁ : T y - T z + δ ^ 2 / c = (T y - (ρ ^ 2 - δ ^ 2) / c) - (T z - ρ ^ 2 / c) := by
      ring
    have h₁ : |T y - T z + δ ^ 2 / c| ≤ 2 * χ * m ^ 2 := by
      rw [e₁]
      exact (abs_sub _ _).trans (by linarith)
    have hδ₁ : (m : ℝ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hm0 hm 2
    have hδ₂ : δ ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (hm0.trans hm) hm' 2
    have h₂ : 0 ≤ (δ ^ 2 - m ^ 2) / c := div_nonneg (sub_nonneg.2 hδ₁) hc0
    have h₃ : (δ ^ 2 - m ^ 2) / c ≤ (2 * m + 1) / c :=
      div_le_div_of_nonneg_right (by nlinarith) hc0
    have e₂ : T y - T z + m ^ 2 / c = (T y - T z + δ ^ 2 / c) - (δ ^ 2 - m ^ 2) / c := by
      ring
    rw [e₂]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h₂]
    linarith
  have htors' : ε * (t * T y) - ε * (t * T z) ≤
      -(ε * t) * m ^ 2 / c + |t| * (2 * χ * m ^ 2 + (2 * m + 1) / c) := by
    have h₁ : ε * t * (T y - T z + m ^ 2 / c) ≤ |t| * (2 * χ * m ^ 2 + (2 * m + 1) / c) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, hε, one_mul]
      exact mul_le_mul_of_nonneg_left htors (abs_nonneg t)
    have e : ε * (t * T y) - ε * (t * T z) =
        ε * t * (T y - T z + m ^ 2 / c) + -(ε * t) * m ^ 2 / c := by
      ring
    rw [e]
    linarith
  have e : ε * ((v y - H y - ⟪bz, Φ y⟫ + t * T y) - (v z - H z - ⟪bz, Φ z⟫ + t * T z)) =
      (ε * (v y - H y - ⟪bz, Φ y⟫) - ε * (v z - H z - ⟪bz, Φ z⟫)) +
        (ε * (t * T y) - ε * (t * T z)) := by
    ring
  have e' : -(ε * t) * m ^ 2 / c + (√d * K * ζ + 2 * |t| * χ) * m ^ 2 +
      |t| * (2 * m + 1) / c = √d * K * ζ * m ^ 2 +
        (-(ε * t) * m ^ 2 / c + |t| * (2 * χ * m ^ 2 + (2 * m + 1) / c)) := by
    ring
  rw [e, e']
  exact add_le_add hslope htors'

/-- **Stencil estimate.** Let `ε = ±1`, `D = D_m(z)` the cluster ball and
`v' = v - H - ⟪b_z, Φ⟫ + t T`. Suppose that `z` maximizes `ε (v - H) - ⟪b, Φ⟫` against the
stencil of `D`, that `‖b - ε b_z‖ ≤ √d ζ m`, that `‖Φ y - Φ z‖ ≤ K m` on the stencil, and that `T`
is within `χ m²` of the parabola `(ρ² - |· - z|²) / (2 d κ)` at `z` and on the stencil. Then on
the stencil
`ε (v'(y) - v'(z)) ≤ -ε t m² / (2 d κ) + C ((χ + ζ) m² + m)`, with
`C = √d K + 2 |t| + 3 |t| / (2 d κ)`. -/
theorem stencil_bound (hε : |ε| = 1) (hκ : 0 ≤ κ)
    (hsupp : ∀ y ∈ stencil ω (clusterBall ω z m),
      ε * (v y - H y) - ⟪b, Φ y⟫ ≤ ε * (v z - H z) - ⟪b, Φ z⟫)
    (hb : ‖b - ε • bz‖ ≤ √d * ζ * m)
    (hΦ : ∀ y ∈ stencil ω (clusterBall ω z m), ‖Φ y - Φ z‖ ≤ K * m)
    (hT : ∀ y ∈ stencil ω (clusterBall ω z m),
      |T y - (ρ ^ 2 - dist (toEuclidean y) (toEuclidean z) ^ 2) / (2 * d * κ)| ≤ χ * m ^ 2)
    (hTz : |T z - ρ ^ 2 / (2 * d * κ)| ≤ χ * m ^ 2) :
    ∀ y ∈ stencil ω (clusterBall ω z m),
      ε * ((v y - H y - ⟪bz, Φ y⟫ + t * T y) - (v z - H z - ⟪bz, Φ z⟫ + t * T z)) ≤
        -(ε * t) * m ^ 2 / (2 * d * κ) +
          (√d * K + 2 * |t| + 3 * |t| / (2 * d * κ)) * ((χ + ζ) * m ^ 2 + m) := by
  intro y hy
  have key := mul_sub_le_of_support (t := t) hε hκ (hsupp y hy) hb (hΦ y hy) (hT y hy) hTz
    (le_dist_of_mem_stencil_clusterBall hy) (dist_lt_of_mem_stencil_clusterBall hy).le
  refine key.trans ?_
  -- Signs of the constants, from the nonempty stencil.
  have hmpos : (0 : ℝ) < m := pos_of_mem_stencil_clusterBall hy
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.cast_pos.1 hmpos)
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (pos_of_mem_stencil hy))
  have hK : 0 ≤ K := by
    by_contra h
    nlinarith [norm_nonneg (Φ y - Φ z), hΦ y hy]
  have hχ : 0 ≤ χ := by
    by_contra h
    nlinarith [abs_nonneg (T z - ρ ^ 2 / (2 * d * κ))]
  have hζ : 0 ≤ ζ := by
    by_contra h
    nlinarith [norm_nonneg (b - ε • bz), mul_pos hsd hmpos]
  obtain ⟨q, hq⟩ : ∃ q, q = |t| / (2 * d * κ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ div_nonneg (abs_nonneg t) (by positivity)
  have e₁ : |t| * (2 * m + 1) / (2 * d * κ) = q * (2 * m + 1) := by
    rw [hq]
    ring
  have e₂ : 3 * |t| / (2 * d * κ) = 3 * q := by
    rw [hq]
    ring
  rw [e₁, e₂]
  have h₁ : 0 ≤ √d * K := mul_nonneg hsd.le hK
  have ht := abs_nonneg t
  nlinarith [mul_nonneg h₁ (mul_nonneg hχ hm2.le), mul_nonneg h₁ hmpos.le,
    mul_nonneg ht (mul_nonneg hζ hm2.le), mul_nonneg ht hmpos.le,
    mul_nonneg hq0 (mul_nonneg (add_nonneg hχ hζ) hm2.le), mul_nonneg hq0 (sub_nonneg.2 hm1)]

end StencilBound

/-! ### Comparison and membership in the test events -/

section Comparison

/-- **Comparison step.** Let `ε = ±1`, `D` a finite set of sites of the infinite cluster, and
`w` a real function with phase `r` on `D` and its stencil whose Laplacian is an integer, stable
and burnable function on `D`. If `ε (w - c) ≤ -A` on the stencil, then
`A - 1 + ε (w - c) ≤ ε v_D(r)` on `D`. With `c = w(z)` this reads
`ε v_D(r)(z) ≥ -max_{∂D} ε (w - w(z)) - 1`: the exterior values of `v_D(r)` lie in `[0, 1)`. -/
theorem le_mul_phasePotential_of_forall_stencil {D : Finset (Site d)}
    {r : Site d → UnitAddCircle} {w : Site d → ℝ} {s : Site d → ℤ} {ε c A : ℝ} (hε : |ε| = 1)
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hw : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (w y : UnitAddCircle) = r y)
    (hs : ∀ x ∈ D, laplacian ω w x = s x) (hst : IsStableOn ω s D) (hbu : IsBurnable ω s D)
    (hA : ∀ y ∈ stencil ω D, ε * (w y - c) ≤ -A) :
    ∀ x ∈ D, A - 1 + ε * (w x - c) ≤ ε * phasePotential ω D r x := by
  intro x hx
  rcases (abs_eq zero_le_one).1 hε with rfl | rfl
  · have h := le_phasePotential_sub hD hw hs hst (M := A - c) (fun y hy => by
      linarith [hA y hy, fracRep_nonneg (r y)]) x hx
    linarith
  · have h := phasePotential_sub_le hD hw hs hbu (M := 1 - A - c) (fun y hy => by
      linarith [hA y hy, fracRep_lt_one (r y)]) x hx
    linarith

variable {v H T : Site d → ℝ} {Φ : Site d → Space d} {bz : Space d} {t : ℝ}

/-- If `L H = t`, `L Φ = 0` and `L T = 1` at `x`, then `v' = v - H - ⟪b_z, Φ⟫ + t T` has the same
Laplacian as `v` at `x`. -/
theorem laplacian_sub_sub_inner_add_mul {x : Site d} (hH : laplacian ω H x = t)
    (hΦ : laplacian ω Φ x = 0) (hT : laplacian ω T x = 1) :
    laplacian ω (fun y => v y - H y - ⟪bz, Φ y⟫ + t * T y) x = laplacian ω v x := by
  have hinner : laplacian ω (fun y => ⟪bz, Φ y⟫) x = ⟪bz, laplacian ω Φ x⟫ :=
    (map_laplacian (innerₛₗ ℝ bz).toAddMonoidHom ω Φ x).symm
  rw [laplacian_add_apply, laplacian_sub_apply, laplacian_sub_apply, laplacian_const_mul_apply,
    hinner, hΦ, hH, hT, inner_zero_right]
  ring

/-- If `v` is an integer on `D_m(z)` and its stencil, then `v' = v - H - ⟪b_z, Φ⟫ + t T` has phase
`r_z = {-H - ⟪b_z, Φ⟫ + t T}` (restricted to `S_z = V ∩ Q_{m+1}(z)`) there. -/
theorem coe_sub_sub_inner_add_mul_eq_extendPhase {z y : Site d} {m : ℕ}
    (hy : y ∈ clusterBall ω z m ∨ y ∈ stencil ω (clusterBall ω z m)) (hv : ∃ k : ℤ, v y = k) :
    ((v y - H y - ⟪bz, Φ y⟫ + t * T y : ℝ) : UnitAddCircle) =
      extendPhase (fun x : cubeSites ω z (m + 1) =>
        ((-H x - ⟪bz, Φ x⟫ + t * T x : ℝ) : UnitAddCircle)) y := by
  have hyS : y ∈ cubeSites ω z (m + 1) :=
    hy.elim (fun h => clusterBall_subset_cubeSites ω z m h)
      fun h => stencil_clusterBall_subset_cubeSites ω z m h
  rw [extendPhase_of_mem _ hyS]
  obtain ⟨k, hk⟩ := hv
  refine coe_eq_coe_iff_exists_int.2 ⟨k, ?_⟩
  change v y - H y - ⟪bz, Φ y⟫ + t * T y - (-H y - ⟪bz, Φ y⟫ + t * T y) = k
  rw [hk]
  ring

variable {z : Site d} {m : ℕ} {w : Site d → ℝ} {s : Site d → ℤ} {ε lam β κ χ ζ C E : ℝ}

/-- **Lower bound at the centre.** Let `ε = ±1` with `ε (t - λ) = β`, `D = D_m(z)` with `z ∈ D`,
and `w` a real function with phase `r` on `D` and its stencil whose Laplacian is an integer,
stable and burnable function on `D`. If `ε (w(y) - w(z)) ≤ -ε t m² / (2 d κ) + E` on the stencil
and `|τ_D(z) - m² / (2 d κ)| ≤ χ m²`, then
`ε (v_D(r)(z) - λ τ_D(z)) ≥ β m² / (2 d κ) - (E + 1 + |λ| χ m²)`. -/
theorem le_mul_phasePotential_sub_mul_torsion {r : Site d → UnitAddCircle} (hε : |ε| = 1)
    (hβ : ε * (t - lam) = β) (hz : z ∈ clusterBall ω z m)
    (hw : ∀ y, (y ∈ clusterBall ω z m ∨ y ∈ stencil ω (clusterBall ω z m)) →
      (w y : UnitAddCircle) = r y)
    (hs : ∀ x ∈ clusterBall ω z m, laplacian ω w x = s x)
    (hst : IsStableOn ω s (clusterBall ω z m)) (hbu : IsBurnable ω s (clusterBall ω z m))
    (hstencil : ∀ y ∈ stencil ω (clusterBall ω z m),
      ε * (w y - w z) ≤ -(ε * t) * m ^ 2 / (2 * d * κ) + E)
    (hτ : |torsion ω (clusterBall ω z m) z - m ^ 2 / (2 * d * κ)| ≤ χ * m ^ 2) :
    β * m ^ 2 / (2 * d * κ) - (E + 1 + |lam| * χ * m ^ 2) ≤
      ε * (phasePotential ω (clusterBall ω z m) r z - lam * torsion ω (clusterBall ω z m) z) := by
  have hmp := le_mul_phasePotential_of_forall_stencil (c := w z)
    (A := -(-(ε * t) * m ^ 2 / (2 * d * κ) + E)) hε (coe_clusterBall_subset z m) hw hs hst hbu
    (fun y hy => (hstencil y hy).trans_eq (neg_neg _).symm) z hz
  simp only [mul_div_assoc] at hmp hτ ⊢
  set q : ℝ := (m : ℝ) ^ 2 / (2 * d * κ)
  set τ := torsion ω (clusterBall ω z m) z
  have h₁ : ε * lam * (τ - q) ≤ |lam| * (χ * m ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, hε, one_mul]
    exact mul_le_mul_of_nonneg_left hτ (abs_nonneg lam)
  have h₂ : ε * t * q - ε * lam * q = β * q := by
    rw [← hβ]
    ring
  linarith

/-- **Lower bound at the centre, constant form.** Under the hypotheses of
`le_mul_phasePotential_sub_mul_torsion` with error `E = C ((χ + ζ) m² + m)`, `C, ζ ≥ 0`:
`ε (v_D(r)(z) - λ τ_D(z)) ≥ β m² / (2 d κ) - (C + |λ| + 1) ((χ + ζ) m² + m + 1)`. -/
theorem le_mul_phasePotential_sub_mul_torsion_of_stencil_bound {r : Site d → UnitAddCircle}
    (hε : |ε| = 1) (hβ : ε * (t - lam) = β) (hC : 0 ≤ C) (hζ : 0 ≤ ζ)
    (hz : z ∈ clusterBall ω z m)
    (hw : ∀ y, (y ∈ clusterBall ω z m ∨ y ∈ stencil ω (clusterBall ω z m)) →
      (w y : UnitAddCircle) = r y)
    (hs : ∀ x ∈ clusterBall ω z m, laplacian ω w x = s x)
    (hst : IsStableOn ω s (clusterBall ω z m)) (hbu : IsBurnable ω s (clusterBall ω z m))
    (hstencil : ∀ y ∈ stencil ω (clusterBall ω z m),
      ε * (w y - w z) ≤ -(ε * t) * m ^ 2 / (2 * d * κ) + C * ((χ + ζ) * m ^ 2 + m))
    (hτ : |torsion ω (clusterBall ω z m) z - m ^ 2 / (2 * d * κ)| ≤ χ * m ^ 2) :
    β * m ^ 2 / (2 * d * κ) - (C + |lam| + 1) * ((χ + ζ) * m ^ 2 + m + 1) ≤
      ε * (phasePotential ω (clusterBall ω z m) r z - lam * torsion ω (clusterBall ω z m) z) := by
  have key := le_mul_phasePotential_sub_mul_torsion hε hβ hz hw hs hst hbu hstencil hτ
  refine le_trans ?_ key
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by
      have h := (mem_clusterBall.1 hz).2
      rw [dist_self] at h
      exact h
    positivity
  have hχ : 0 ≤ χ := by
    by_contra h
    nlinarith [abs_nonneg (torsion ω (clusterBall ω z m) z - m ^ 2 / (2 * d * κ))]
  have hl := abs_nonneg lam
  nlinarith [mul_nonneg hl (mul_nonneg hζ hm2.le), mul_nonneg hl hm0,
    mul_nonneg (add_nonneg hχ hζ) hm2.le]

/-- A lower bound `η m² < ε (v_D(r)(z) - λ τ_D(z))` at the centre, with `ε = ±1`, places the phase
`r` in the test event `B_z(η)`. -/
theorem mem_testEvent_of_lt_mul {r : cubeSites ω z (m + 1) → UnitAddCircle} {η : ℝ}
    (hε : |ε| = 1) (hz : z ∈ clusterBall ω z m)
    (h : η * m ^ 2 < ε * (phasePotential ω (clusterBall ω z m) (extendPhase r) z -
      lam * torsion ω (clusterBall ω z m) z)) :
    r ∈ testEvent ω z m lam η := by
  refine ⟨z, hz, h.trans_le ?_⟩
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul, hε, one_mul]

/-- **Membership in the test event.** Let `ε = ±1` with `ε (t - λ) = β`, `z` a site of the
infinite cluster, `D = D_m(z)`, and `w` a real function with phase `r` on `D` and its stencil
whose Laplacian is an integer, stable and burnable function on `D`. Suppose that on the stencil
`ε (w(y) - w(z)) ≤ -ε t m² / (2 d κ) + C ((χ + ζ) m² + m)`, with `C, ζ ≥ 0`, and that
`|τ_D(z) - m² / (2 d κ)| ≤ χ m²`. If `(C + |λ| + 1) (χ + ζ) ≤ β / (8 d κ)` and
`8 d κ (C + |λ| + 1) < β m`, then `r ∈ B_z(η)` with `η = β / (8 d κ)`. -/
theorem mem_testEvent_of_stencil_bound {r : cubeSites ω z (m + 1) → UnitAddCircle}
    (hε : |ε| = 1) (hβ : ε * (t - lam) = β) (hd : 0 < d) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hζ : 0 ≤ ζ) (hz : z ∈ infiniteCluster ω)
    (hw : ∀ y, (y ∈ clusterBall ω z m ∨ y ∈ stencil ω (clusterBall ω z m)) →
      (w y : UnitAddCircle) = extendPhase r y)
    (hs : ∀ x ∈ clusterBall ω z m, laplacian ω w x = s x)
    (hst : IsStableOn ω s (clusterBall ω z m)) (hbu : IsBurnable ω s (clusterBall ω z m))
    (hstencil : ∀ y ∈ stencil ω (clusterBall ω z m),
      ε * (w y - w z) ≤ -(ε * t) * m ^ 2 / (2 * d * κ) + C * ((χ + ζ) * m ^ 2 + m))
    (hτ : |torsion ω (clusterBall ω z m) z - m ^ 2 / (2 * d * κ)| ≤ χ * m ^ 2)
    (hsmall : (C + |lam| + 1) * (χ + ζ) ≤ β / (8 * d * κ))
    (hlarge : 8 * d * κ * (C + |lam| + 1) < β * m) :
    r ∈ testEvent ω z m lam (β / (8 * d * κ)) := by
  have hdκ : (0 : ℝ) < 8 * d * κ := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 hd
    positivity
  have hC' : 0 < C + |lam| + 1 := by positivity
  have hβm : 0 < β * m := (mul_pos hdκ hC').trans hlarge
  have hmpos : (0 : ℝ) < m := by
    rcases lt_or_ge β 0 with hβ0 | hβ0
    · nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · exact pos_of_mul_pos_right hβm hβ0
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.cast_pos.1 hmpos)
  have hz' : z ∈ clusterBall ω z m := self_mem_clusterBall hz hmpos
  refine mem_testEvent_of_lt_mul hε hz' (lt_of_lt_of_le ?_
    (le_mul_phasePotential_sub_mul_torsion_of_stencil_bound hε hβ hC hζ hz' hw hs hst hbu
      hstencil hτ))
  -- Arithmetic, with `e = β / (8 d κ)`.
  obtain ⟨e, he⟩ : ∃ e, e = β / (8 * d * κ) := ⟨_, rfl⟩
  rw [← he] at hsmall ⊢
  have h4 : β * m ^ 2 / (2 * d * κ) = 4 * e * m ^ 2 := by
    rw [he]
    field_simp
    ring
  have hlarge' : C + |lam| + 1 < e * m := by
    rw [he, div_mul_eq_mul_div, lt_div_iff₀ hdκ]
    linarith
  rw [h4]
  set C' := C + |lam| + 1
  have hχζ : 0 ≤ χ + ζ := by
    by_contra h
    have hχ : χ < -ζ := by linarith
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    nlinarith [abs_nonneg (torsion ω (clusterBall ω z m) z - m ^ 2 / (2 * d * κ))]
  nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg (m : ℝ)),
    mul_lt_mul_of_pos_right hlarge' hmpos, mul_nonneg hC'.le (sub_nonneg.2 hm1)]

end Comparison

/-! ### Membership of the actual phases -/

section Actual

variable {v H T : Site d → ℝ} {Φ : Site d → Space d} {b bz : Space d} {s : Site d → ℤ}
  {ε t lam β κ χ ζ K ρ : ℝ} {m : ℕ} {z : Site d}

/-- **Membership of the actual phase in the test event.** Let `ε = ±1` with `ε (t - λ) = β`,
`z` a site of the infinite cluster and `D = D_m(z)`. Let `v` be an integer function on `D` and
its stencil whose Laplacian is a stable and burnable function `s` on `D`, and let `L H = t`,
`L Φ = 0`, `L T = 1` on `D`. Suppose that `z` maximizes `ε (v - H) - ⟪b, Φ⟫` against the stencil,
that `‖b - ε b_z‖ ≤ √d ζ m`, that `‖Φ y - Φ z‖ ≤ K m` on the stencil (`K ≥ 0`), that `T` is
within `χ m²` of the parabola `(ρ² - |· - z|²) / (2 d κ)` on `D` and its stencil, and that
`|τ_D(z) - m² / (2 d κ)| ≤ χ m²`. Put `C = √d K + 2 |t| + 3 |t| / (2 d κ)`. If
`(C + |λ| + 1) (χ + ζ) ≤ β / (8 d κ)` and `8 d κ (C + |λ| + 1) < β m`, then the phase
`r_z = {-H - ⟪b_z, Φ⟫ + t T}` on `S_z = V ∩ Q_{m+1}(z)` lies in the test event `B_z(η)` with
`η = β / (8 d κ)`. -/
theorem mem_testEvent_of_support (hε : |ε| = 1) (hβ : ε * (t - lam) = β) (hd : 0 < d)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hz : z ∈ infiniteCluster ω)
    (hv : ∀ y, (y ∈ clusterBall ω z m ∨ y ∈ stencil ω (clusterBall ω z m)) → ∃ k : ℤ, v y = k)
    (hs : ∀ x ∈ clusterBall ω z m, laplacian ω v x = s x)
    (hst : IsStableOn ω s (clusterBall ω z m)) (hbu : IsBurnable ω s (clusterBall ω z m))
    (hH : ∀ x ∈ clusterBall ω z m, laplacian ω H x = t)
    (hΦL : ∀ x ∈ clusterBall ω z m, laplacian ω Φ x = 0)
    (hTL : ∀ x ∈ clusterBall ω z m, laplacian ω T x = 1)
    (hsupp : ∀ y ∈ stencil ω (clusterBall ω z m),
      ε * (v y - H y) - ⟪b, Φ y⟫ ≤ ε * (v z - H z) - ⟪b, Φ z⟫)
    (hb : ‖b - ε • bz‖ ≤ √d * ζ * m)
    (hΦ : ∀ y ∈ stencil ω (clusterBall ω z m), ‖Φ y - Φ z‖ ≤ K * m)
    (hT : ∀ y, (y ∈ clusterBall ω z m ∨ y ∈ stencil ω (clusterBall ω z m)) →
      |T y - (ρ ^ 2 - dist (toEuclidean y) (toEuclidean z) ^ 2) / (2 * d * κ)| ≤ χ * m ^ 2)
    (hτ : |torsion ω (clusterBall ω z m) z - m ^ 2 / (2 * d * κ)| ≤ χ * m ^ 2)
    (hsmall : (√d * K + 2 * |t| + 3 * |t| / (2 * d * κ) + |lam| + 1) * (χ + ζ) ≤
      β / (8 * d * κ))
    (hlarge : 8 * d * κ * (√d * K + 2 * |t| + 3 * |t| / (2 * d * κ) + |lam| + 1) < β * m) :
    (fun x : cubeSites ω z (m + 1) => ((-H x - ⟪bz, Φ x⟫ + t * T x : ℝ) : UnitAddCircle)) ∈
      testEvent ω z m lam (β / (8 * d * κ)) := by
  have hdκ : (0 : ℝ) < 8 * d * κ := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 hd
    positivity
  have hC : 0 ≤ √d * K + 2 * |t| + 3 * |t| / (2 * d * κ) := by positivity
  have hC' : 0 < √d * K + 2 * |t| + 3 * |t| / (2 * d * κ) + |lam| + 1 := by positivity
  have hβm : 0 < β * m := (mul_pos hdκ hC').trans hlarge
  have hmpos : (0 : ℝ) < m := by
    rcases lt_or_ge β 0 with hβ0 | hβ0
    · nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · exact pos_of_mul_pos_right hβm hβ0
  have hz' : z ∈ clusterBall ω z m := self_mem_clusterBall hz hmpos
  have hζ : 0 ≤ ζ := by
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
    by_contra h
    nlinarith [norm_nonneg (b - ε • bz), mul_pos hsd hmpos]
  have hTz : |T z - ρ ^ 2 / (2 * d * κ)| ≤ χ * m ^ 2 := by
    simpa [dist_self] using hT z (Or.inl hz')
  refine mem_testEvent_of_stencil_bound (w := fun y => v y - H y - ⟪bz, Φ y⟫ + t * T y)
    hε hβ hd hκ hC hζ hz (fun y hy => coe_sub_sub_inner_add_mul_eq_extendPhase hy (hv y hy))
    (fun x hx => (laplacian_sub_sub_inner_add_mul (hH x hx) (hΦL x hx) (hTL x hx)).trans
      (hs x hx)) hst hbu
    (stencil_bound hε hκ.le hsupp hb hΦ (fun y hy => hT y (Or.inr hy)) hTz) hτ hsmall hlarge

end Actual

end SandpileBall
