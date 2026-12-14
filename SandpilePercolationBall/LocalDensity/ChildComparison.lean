import SandpilePercolationBall.LocalDensity.PhaseShift
import SandpilePercolationBall.LocalDensity.TestMembership
import SandpilePercolationBall.LocalDensity.Anchor

/-!
# Comparison on a small ball inside a large ball

Let `v = v_D(r)` be the function of Lemma 3.1 on a finite set `D` of vertices of the infinite
cluster `V`, where `Δ r = 0` in `𝕋` on `D`, and let `D' ⊆ D`. If `J` is harmonic on `D'`, then `v -
J` has fractional parts `r - J` and `Δ(v - J) = Δv` on `D'`. Hence, if `v - J` is within `M` of a
constant `c` on the boundary of `D'`, then `v_{D'}(r - J) - (v - J - c)` is at most `M + 1` in
absolute value on `D'`. This is the estimate (3.3).

`abs_phasePotential_child_div_sub_le` makes the errors explicit. Let `D = V ∩ B_l(0)` and
`D' = V ∩ B_m(z)` with `|z| + m + 1 ≤ l`, and let `X₀` be a point with `|z - l X₀| ≤ a`. Assume at
the vertices `x` of `D'` and of its boundary, with `X = x / l`, that
1. `|Ṽ(X) - v(x) / l²| ≤ e₁`, the interpolation error, required on all of `D`,
2. `|Ṽ(X) - W(X)| ≤ e₂`,
3. `|W(X) - (c + H(X) - d_C |X - X₀|²)| ≤ e₃`,
4. `|J(x) - l² H(X)| ≤ e₄`, with `J` harmonic on `D'`.

Then at every vertex `y` of `D'` with `|y - z| ≤ ρ`,
```
  |v_{D'}(r - J)(y) / m² - d_C|
    ≤ (2 (l² (e₁ + e₂ + e₃) + e₄) + |d_C| ((ρ + a)² + (1 + a)(2 m + 1 + a)) + 1) / m².
```
Indeed `v - J - l² c + d_C |· - l X₀|²` is at most `l² (e₁ + e₂ + e₃) + e₄` in absolute value at
these vertices, and on the boundary `m ≤ |x - z| < m + 1`, so
`|x - l X₀|² = m² + O((1 + a) m)`.
-/

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Comparison on a smaller domain -/

/-- **The estimate (3.3) for a smaller domain.** Let `D` be a finite set of vertices of the infinite
cluster, `Δ r = 0` on `D`, `D' ⊆ D` and `J` harmonic on `D'`. If `|v_D(r) - J - c| ≤ M` on the
boundary of `D'`, then `|v_{D'}(r - J) - (v_D(r) - J - c)| ≤ M + 1` on `D'`. -/
theorem abs_phasePotential_child_sub_le {D D' : Finset (Site d)} {r : Site d → UnitAddCircle}
    {J : Site d → ℝ} (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (hD' : D' ⊆ D)
    (hr : ∀ x ∈ D, laplacian ω r x = 0) (hJ : ∀ x ∈ D', laplacian ω J x = 0) {c M : ℝ}
    (hM : ∀ y ∈ stencil ω D', |phasePotential ω D r y - J y - c| ≤ M) :
    ∀ x ∈ D', |phasePotential ω D' (fun y => r y - (J y : UnitAddCircle)) x -
      (phasePotential ω D r x - J x - c)| ≤ M + 1 := by
  obtain ⟨s, hs, hst, hb⟩ := exists_laplacian_phasePotential hD hr
  have hD'V : (D' : Set (Site d)) ⊆ infiniteCluster ω := fun x hx => hD (hD' hx)
  have hs' : ∀ x ∈ D', laplacian ω (fun y => phasePotential ω D r y - J y) x = s x := by
    intro x hx
    rw [show (fun y => phasePotential ω D r y - J y) = phasePotential ω D r - J from rfl,
      laplacian_sub, Pi.sub_apply, hJ x hx, sub_zero, hs x (hD' hx)]
  exact abs_phasePotential_sub_le_of_abs_sub_le (v := fun y => phasePotential ω D r y - J y)
    hD'V (fun y _ => coe_phasePotential_sub ω D r J y) hs' (fun x hx => hst x (hD' hx))
    (hb.mono (Finset.coe_subset.2 hD')) hM

/-! ### The boundary of a ball in the cluster -/

section Stencil

variable {z x : Site d} {m : ℝ}

/-- The vertices of `V ∩ B_m(z)` and of its boundary lie in `V` at distance less than `m + 1`
from `z`. -/
theorem mem_infiniteCluster_and_dist_lt_of_mem_or_mem_stencil
    (hx : x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m)) :
    x ∈ infiniteCluster ω ∧ dist (toEuclidean x) (toEuclidean z) < m + 1 := by
  rcases hx with hx | hx
  · obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
    exact ⟨hxV, by linarith⟩
  · refine ⟨?_, dist_lt_of_mem_stencil_clusterBall hx⟩
    obtain ⟨-, y, hy, hyx⟩ := hx
    exact mem_infiniteCluster_of_openAdj (mem_clusterBall.1 hy).1 hyx

/-- If `|z| + m + 1 ≤ l`, the vertices of `V ∩ B_m(z)` and of its boundary lie in
`V ∩ B_l(0)`. -/
theorem mem_clusterBall_zero_of_mem_or_mem_stencil {l : ℝ}
    (hz : ‖toEuclidean z‖ + m + 1 ≤ l)
    (hx : x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m)) :
    x ∈ clusterBall ω 0 l := by
  obtain ⟨hxV, hxz⟩ := mem_infiniteCluster_and_dist_lt_of_mem_or_mem_stencil hx
  refine mem_clusterBall.2 ⟨hxV, ?_⟩
  rw [toEuclidean_zero, dist_zero_right]
  have h := norm_le_norm_add_norm_sub' (toEuclidean x) (toEuclidean z)
  rw [← dist_eq_norm] at h
  linarith

end Stencil

/-! ### Scalar inequalities -/

section Scalar

/-- If `m ≤ t < m + 1` and `|s - t| ≤ a` with `0 ≤ m`, then
`|s² - m²| ≤ (1 + a)(2 m + 1 + a)`. -/
theorem abs_sq_sub_sq_le {s t m a : ℝ} (hm : 0 ≤ m) (htm : m ≤ t)
    (htm' : t < m + 1) (hst : |s - t| ≤ a) : |s ^ 2 - m ^ 2| ≤ (1 + a) * (2 * m + 1 + a) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hst
  have e : s ^ 2 - m ^ 2 = (s - m) * (s + m) := by ring
  have hsm : |s - m| ≤ 1 + a := abs_le.2 ⟨by linarith, by linarith⟩
  have hsm' : |s + m| ≤ 2 * m + 1 + a := abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, abs_mul]
  exact mul_le_mul hsm hsm' (abs_nonneg _) (by linarith [abs_nonneg (s - m)])

/-- `|toEuclidean x - l X₀|² = l² |x / l - X₀|²` for `l > 0`. -/
theorem norm_sub_smul_sq_eq {l : ℝ} (hl : 0 < l) (Y X₀ : Space d) :
    ‖Y - l • X₀‖ ^ 2 = l ^ 2 * ‖l⁻¹ • Y - X₀‖ ^ 2 := by
  have e : Y - l • X₀ = l • (l⁻¹ • Y - X₀) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_pow]

/-- **Pointwise model error.** At a vertex `x` with scaled position `X = x / l`, the four errors
`|Ṽ(X) - v(x) / l²| ≤ e₁`, `|Ṽ(X) - W(X)| ≤ e₂`, `|W(X) - (c + H(X) - d_C |X - X₀|²)| ≤ e₃` and
`|J(x) - l² H(X)| ≤ e₄` give `|v(x) - J(x) - l² c + d_C |x - l X₀|²| ≤ l² (e₁ + e₂ + e₃) + e₄`. -/
theorem abs_model_sub_le {l : ℝ} (hl : 0 < l) {Vt W H : Space d → ℝ} {X₀ Y : Space d}
    {v J c dC e₁ e₂ e₃ e₄ : ℝ} (h₁ : |Vt (l⁻¹ • Y) - v / l ^ 2| ≤ e₁)
    (h₂ : |Vt (l⁻¹ • Y) - W (l⁻¹ • Y)| ≤ e₂)
    (h₃ : |W (l⁻¹ • Y) - (c + H (l⁻¹ • Y) - dC * ‖l⁻¹ • Y - X₀‖ ^ 2)| ≤ e₃)
    (h₄ : |J - l ^ 2 * H (l⁻¹ • Y)| ≤ e₄) :
    |v - J - l ^ 2 * c + dC * ‖Y - l • X₀‖ ^ 2| ≤ l ^ 2 * (e₁ + e₂ + e₃) + e₄ := by
  rw [norm_sub_smul_sq_eq hl]
  generalize l⁻¹ • Y = X at h₁ h₂ h₃ h₄ ⊢
  have hl2 : 0 < l ^ 2 := by positivity
  have e : v - J - l ^ 2 * c + dC * (l ^ 2 * ‖X - X₀‖ ^ 2) =
      -(l ^ 2 * (Vt X - v / l ^ 2)) + l ^ 2 * (Vt X - W X) +
        l ^ 2 * (W X - (c + H X - dC * ‖X - X₀‖ ^ 2)) - (J - l ^ 2 * H X) := by
    field_simp
    ring
  rw [e]
  have k₁ : |-(l ^ 2 * (Vt X - v / l ^ 2))| ≤ l ^ 2 * e₁ := by
    rw [abs_neg, abs_mul, abs_of_pos hl2]
    exact mul_le_mul_of_nonneg_left h₁ hl2.le
  have k₂ : |l ^ 2 * (Vt X - W X)| ≤ l ^ 2 * e₂ := by
    rw [abs_mul, abs_of_pos hl2]
    exact mul_le_mul_of_nonneg_left h₂ hl2.le
  have k₃ : |l ^ 2 * (W X - (c + H X - dC * ‖X - X₀‖ ^ 2))| ≤ l ^ 2 * e₃ := by
    rw [abs_mul, abs_of_pos hl2]
    exact mul_le_mul_of_nonneg_left h₃ hl2.le
  calc |-(l ^ 2 * (Vt X - v / l ^ 2)) + l ^ 2 * (Vt X - W X) +
        l ^ 2 * (W X - (c + H X - dC * ‖X - X₀‖ ^ 2)) - (J - l ^ 2 * H X)|
      ≤ |-(l ^ 2 * (Vt X - v / l ^ 2))| + |l ^ 2 * (Vt X - W X)| +
        |l ^ 2 * (W X - (c + H X - dC * ‖X - X₀‖ ^ 2))| + |J - l ^ 2 * H X| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ l ^ 2 * e₁ + l ^ 2 * e₂ + l ^ 2 * e₃ + e₄ := by gcongr
    _ = l ^ 2 * (e₁ + e₂ + e₃) + e₄ := by ring

end Scalar

/-! ### The comparison with explicit errors -/

section Child

variable {l m : ℕ} {r : Site d → UnitAddCircle} {z y : Site d} {Vt W H : Space d → ℝ}
  {J : Site d → ℝ} {X₀ : Space d} {c dC e₁ e₂ e₃ e₄ a ρ : ℝ}

/-- **The small ball comparison, unnormalized.** Under the four error bounds of the module
docstring, at every vertex `y` of `D' = V ∩ B_m(z)` with `|y - z| ≤ ρ`, `|v_{D'}(r - J)(y) - d_C
m²|` is at most `2 (l² (e₁ + e₂ + e₃) + e₄) + |d_C| ((ρ + a)² + (1 + a)(2 m + 1 + a)) + 1`. -/
theorem abs_phasePotential_child_sub_le_of_model
    (hr : ∀ x ∈ clusterBall ω 0 l, laplacian ω r x = 0) (hz : ‖toEuclidean z‖ + m + 1 ≤ l)
    (hJ : ∀ x ∈ clusterBall ω z m, laplacian ω J x = 0)
    (ha : dist (toEuclidean z) ((l : ℝ) • X₀) ≤ a)
    (hy : y ∈ clusterBall ω z m) (hρ : dist (toEuclidean y) (toEuclidean z) ≤ ρ)
    (h₁ : ∀ x ∈ clusterBall ω 0 l, |Vt ((l : ℝ)⁻¹ • toEuclidean x) -
      phasePotential ω (clusterBall ω 0 l) r x / (l : ℝ) ^ 2| ≤ e₁)
    (h₂ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |Vt ((l : ℝ)⁻¹ • toEuclidean x) - W ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₂)
    (h₃ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |W ((l : ℝ)⁻¹ • toEuclidean x) - (c + H ((l : ℝ)⁻¹ • toEuclidean x) -
        dC * ‖(l : ℝ)⁻¹ • toEuclidean x - X₀‖ ^ 2)| ≤ e₃)
    (h₄ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |J x - (l : ℝ) ^ 2 * H ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₄) :
    |phasePotential ω (clusterBall ω z m) (fun x => r x - (J x : UnitAddCircle)) y -
        dC * (m : ℝ) ^ 2| ≤
      2 * ((l : ℝ) ^ 2 * (e₁ + e₂ + e₃) + e₄) +
        |dC| * ((ρ + a) ^ 2 + (1 + a) * (2 * m + 1 + a)) + 1 := by
  set v := phasePotential ω (clusterBall ω 0 l) r
  set B := (l : ℝ) ^ 2 * (e₁ + e₂ + e₃) + e₄
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl : (0 : ℝ) < l := by linarith [norm_nonneg (toEuclidean z)]
  have hsub : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      x ∈ clusterBall ω 0 l := fun x hx => mem_clusterBall_zero_of_mem_or_mem_stencil hz hx
  have hE : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |v x - J x - (l : ℝ) ^ 2 * c + dC * ‖toEuclidean x - (l : ℝ) • X₀‖ ^ 2| ≤ B :=
    fun x hx => abs_model_sub_le hl (h₁ x (hsub x hx)) (h₂ x hx) (h₃ x hx) (h₄ x hx)
  -- on the boundary, `v - J` is close to the constant `l² c - d_C m²`
  have hst : ∀ x ∈ stencil ω (clusterBall ω z m),
      |v x - J x - ((l : ℝ) ^ 2 * c - dC * (m : ℝ) ^ 2)| ≤
        B + |dC| * ((1 + a) * (2 * m + 1 + a)) := by
    intro x hx
    have hEx := hE x (Or.inr hx)
    have hd : |dist (toEuclidean x) ((l : ℝ) • X₀) - dist (toEuclidean x) (toEuclidean z)| ≤
        dist (toEuclidean z) ((l : ℝ) • X₀) := by
      have h := abs_dist_sub_le ((l : ℝ) • X₀) (toEuclidean z) (toEuclidean x)
      rwa [dist_comm ((l : ℝ) • X₀) (toEuclidean x), dist_comm (toEuclidean z) (toEuclidean x),
        dist_comm ((l : ℝ) • X₀) (toEuclidean z)] at h
    have hsq : |‖toEuclidean x - (l : ℝ) • X₀‖ ^ 2 - (m : ℝ) ^ 2| ≤
        (1 + a) * (2 * m + 1 + a) := by
      rw [← dist_eq_norm]
      exact abs_sq_sub_sq_le hm0 (le_dist_of_mem_stencil_clusterBall hx)
        (dist_lt_of_mem_stencil_clusterBall hx) (hd.trans ha)
    have e : v x - J x - ((l : ℝ) ^ 2 * c - dC * (m : ℝ) ^ 2) =
        (v x - J x - (l : ℝ) ^ 2 * c + dC * ‖toEuclidean x - (l : ℝ) • X₀‖ ^ 2) -
          dC * (‖toEuclidean x - (l : ℝ) • X₀‖ ^ 2 - (m : ℝ) ^ 2) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add hEx ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  -- the comparison principle
  have hc := abs_phasePotential_child_sub_le (coe_clusterBall_subset 0 _)
    (fun x hx => hsub x (Or.inl hx)) hr hJ hst y hy
  -- the value at `y`
  have hEy := hE y (Or.inl hy)
  have hny : ‖toEuclidean y - (l : ℝ) • X₀‖ ≤ ρ + a := by
    rw [← dist_eq_norm]
    exact (dist_triangle _ (toEuclidean z) _).trans (add_le_add hρ ha)
  have hny2 : |dC * ‖toEuclidean y - (l : ℝ) • X₀‖ ^ 2| ≤ |dC| * (ρ + a) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg (toEuclidean y - (l : ℝ) • X₀)) 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hny 2) (abs_nonneg _)
  set v' := phasePotential ω (clusterBall ω z m) (fun x => r x - (J x : UnitAddCircle)) y
  have e : v' - dC * (m : ℝ) ^ 2 =
      (v' - (v y - J y - ((l : ℝ) ^ 2 * c - dC * (m : ℝ) ^ 2))) +
        (v y - J y - (l : ℝ) ^ 2 * c + dC * ‖toEuclidean y - (l : ℝ) • X₀‖ ^ 2) -
          dC * ‖toEuclidean y - (l : ℝ) • X₀‖ ^ 2 := by ring
  rw [e]
  calc |(v' - (v y - J y - ((l : ℝ) ^ 2 * c - dC * (m : ℝ) ^ 2))) +
        (v y - J y - (l : ℝ) ^ 2 * c + dC * ‖toEuclidean y - (l : ℝ) • X₀‖ ^ 2) -
          dC * ‖toEuclidean y - (l : ℝ) • X₀‖ ^ 2|
      ≤ |v' - (v y - J y - ((l : ℝ) ^ 2 * c - dC * (m : ℝ) ^ 2))| +
        |v y - J y - (l : ℝ) ^ 2 * c + dC * ‖toEuclidean y - (l : ℝ) • X₀‖ ^ 2| +
          |dC * ‖toEuclidean y - (l : ℝ) • X₀‖ ^ 2| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (B + |dC| * ((1 + a) * (2 * m + 1 + a)) + 1) + B + |dC| * (ρ + a) ^ 2 := by gcongr
    _ = 2 * B + |dC| * ((ρ + a) ^ 2 + (1 + a) * (2 * m + 1 + a)) + 1 := by ring

/-- **The small ball comparison, normalized.** Under the hypotheses of
`abs_phasePotential_child_sub_le_of_model`, with `m > 0`,
`|v_{D'}(r - J)(y) / m² - d_C|` is at most
`(2 (l² (e₁ + e₂ + e₃) + e₄) + |d_C| ((ρ + a)² + (1 + a)(2 m + 1 + a)) + 1) / m²`. -/
theorem abs_phasePotential_child_div_sub_le (hm : 0 < m)
    (hr : ∀ x ∈ clusterBall ω 0 l, laplacian ω r x = 0) (hz : ‖toEuclidean z‖ + m + 1 ≤ l)
    (hJ : ∀ x ∈ clusterBall ω z m, laplacian ω J x = 0)
    (ha : dist (toEuclidean z) ((l : ℝ) • X₀) ≤ a)
    (hy : y ∈ clusterBall ω z m) (hρ : dist (toEuclidean y) (toEuclidean z) ≤ ρ)
    (h₁ : ∀ x ∈ clusterBall ω 0 l, |Vt ((l : ℝ)⁻¹ • toEuclidean x) -
      phasePotential ω (clusterBall ω 0 l) r x / (l : ℝ) ^ 2| ≤ e₁)
    (h₂ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |Vt ((l : ℝ)⁻¹ • toEuclidean x) - W ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₂)
    (h₃ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |W ((l : ℝ)⁻¹ • toEuclidean x) - (c + H ((l : ℝ)⁻¹ • toEuclidean x) -
        dC * ‖(l : ℝ)⁻¹ • toEuclidean x - X₀‖ ^ 2)| ≤ e₃)
    (h₄ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |J x - (l : ℝ) ^ 2 * H ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₄) :
    |phasePotential ω (clusterBall ω z m) (fun x => r x - (J x : UnitAddCircle)) y /
        (m : ℝ) ^ 2 - dC| ≤
      (2 * ((l : ℝ) ^ 2 * (e₁ + e₂ + e₃) + e₄) +
        |dC| * ((ρ + a) ^ 2 + (1 + a) * (2 * m + 1 + a)) + 1) / (m : ℝ) ^ 2 := by
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h := abs_phasePotential_child_sub_le_of_model hr hz hJ ha hy hρ h₁ h₂ h₃ h₄
  rw [show phasePotential ω (clusterBall ω z m) (fun x => r x - (J x : UnitAddCircle)) y /
      (m : ℝ) ^ 2 - dC = (phasePotential ω (clusterBall ω z m)
        (fun x => r x - (J x : UnitAddCircle)) y - dC * (m : ℝ) ^ 2) / (m : ℝ) ^ 2 by
      field_simp, abs_div, abs_of_pos hm2]
  exact div_le_div_of_nonneg_right h hm2.le

/-- **The comparison at the center of the small ball.** If some vertex `y₀` of the infinite cluster
lies within `ρ < m` of `z`, then at the vertex of `D' = V ∩ B_m(z)` nearest to `z` the function
`v_{D'}(r - J) / m²` satisfies the same bound. -/
theorem abs_anchorValue_child_div_sub_le (hm : 0 < m)
    (hr : ∀ x ∈ clusterBall ω 0 l, laplacian ω r x = 0) (hz : ‖toEuclidean z‖ + m + 1 ≤ l)
    (hJ : ∀ x ∈ clusterBall ω z m, laplacian ω J x = 0)
    (ha : dist (toEuclidean z) ((l : ℝ) • X₀) ≤ a) {y₀ : Site d}
    (hy₀ : y₀ ∈ infiniteCluster ω) (hρ : dist (toEuclidean y₀) (toEuclidean z) ≤ ρ)
    (hρm : ρ < m)
    (h₁ : ∀ x ∈ clusterBall ω 0 l, |Vt ((l : ℝ)⁻¹ • toEuclidean x) -
      phasePotential ω (clusterBall ω 0 l) r x / (l : ℝ) ^ 2| ≤ e₁)
    (h₂ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |Vt ((l : ℝ)⁻¹ • toEuclidean x) - W ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₂)
    (h₃ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |W ((l : ℝ)⁻¹ • toEuclidean x) - (c + H ((l : ℝ)⁻¹ • toEuclidean x) -
        dC * ‖(l : ℝ)⁻¹ • toEuclidean x - X₀‖ ^ 2)| ≤ e₃)
    (h₄ : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |J x - (l : ℝ) ^ 2 * H ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₄) :
    |anchorValue ω z m (phasePotential ω (clusterBall ω z m)
        (fun x => r x - (J x : UnitAddCircle))) / (m : ℝ) ^ 2 - dC| ≤
      (2 * ((l : ℝ) ^ 2 * (e₁ + e₂ + e₃) + e₄) +
        |dC| * ((ρ + a) ^ 2 + (1 + a) * (2 * m + 1 + a)) + 1) / (m : ℝ) ^ 2 := by
  obtain ⟨y, hy, hyz⟩ := exists_nearestSite_eq_some hy₀ (hρ.trans_lt hρm)
  rw [anchorValue_of_nearestSite_eq_some hy]
  exact abs_phasePotential_child_div_sub_le hm hr hz hJ ha
    (mem_clusterBall_of_nearestSite_eq_some hy) (hyz.trans hρ) h₁ h₂ h₃ h₄

end Child

end SandpileBall
