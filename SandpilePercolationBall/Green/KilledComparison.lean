import SandpilePercolationBall.Green.MixedKernelGradient
import SandpilePercolationBall.Continuum.NewtonRadial

/-!
# Potentials and their killed versions on a large ball

Let `g` be a Green function of the infinite cluster `V` normalized at infinity by `Γ`, with the
bound `(dg)` beyond the thresholds `T`, and let `D = V ∩ B_R(o)`. For a neutral charge `f`
carried by a finite set `S ⊆ V` within distance `L` of a center `o'`, with
`|o' - o| + L + m ≤ R` for a margin `m > 0` and thresholds `T ≤ m` on `S`, compare the potential
`u = ∑_{y ∈ S} g(·, y) f(y)` with the killed potential `u^D = G_D f` (`killedPotential`).

*Harmonic comparison.* The difference `u - u^D` is harmonic on `D` and equals `u` on the exit
set of `D`. On the exit set, neutrality gives
`u(z) = ∑_y f(y) (g(z, y) - Γ(|z - o'|))`, and each term is at most the error
`|Cg| m^{2 - d - 1/2}` of `(dg)` plus the variation `L / (d ω_d a m^{d-1})` of `Γ` across the
sources, since the sources are at distance at least `m` from the exit set. By the maximum
principle `|u - u^D| ≤ ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))` on `D`
(`HasGreenAsymptotics.abs_sum_mul_sub_killedPotential_le`).

*Drops.* For a bond `i` whose initial site has good scales from `T₀` and lies at distance at most
`R - s` from `o`, `s ≥ T₀`, the difference across `i` of the harmonic function `u - u^D` costs a
further factor `C T₀ / s` (`exists_abs_bondDiff_sum_mul_sub_killedPotential_le`).

*Unit current.* Along each open bond at a site of `V`, `g(·, y)` changes by at most one
(`IsNormalizedGreenFunction.abs_sub_le_one`). Hence if the endpoints of a bond `i` are joined by
an open walk of length at most `B`, then `|D_i g(·, y)| ≤ B`, and for charges `f_z`,
`∑_z |D_i G f_z| ≤ B ∑_z ‖f_z‖₁`; for an open bond `B = 1`.

## Main results

* `exists_abs_bondDiff_le_of_harmonic`: differences across a bond with good scales of functions
  harmonic and bounded on a ball.
* `HasGreenAsymptotics.abs_sum_mul_le_of_mem_exitSet`: neutral potentials on the exit set.
* `HasGreenAsymptotics.abs_sum_mul_sub_killedPotential_le`: the harmonic comparison.
* `exists_abs_bondDiff_sum_mul_sub_killedPotential_le`: the comparison of drops.
* `IsNormalizedGreenFunction.sum_abs_bondDiff_sum_mul_le`,
  `IsNormalizedGreenFunction.sum_abs_bondDiff_sum_mul_le_of_open`: the unit current bound.
-/

namespace SandpileBall

variable {d : ℕ}

/-- A ball of the infinite cluster lies in a ball containing its Euclidean ball. -/
theorem clusterBall_subset_clusterBall {ω : Config d} {x o : Site d} {s R : ℝ}
    (h : dist (toEuclidean x) (toEuclidean o) + s ≤ R) : clusterBall ω x s ⊆ clusterBall ω o R := by
  intro w hw
  obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
  refine mem_clusterBall.2 ⟨hwV, ?_⟩
  have := dist_triangle (toEuclidean w) (toEuclidean x) (toEuclidean o)
  linarith

/-- **Harmonic differences at a bond with good scales.** There are `C` and `T₁ ≥ 2`, depending
only on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be the normalized
Green function with `(dg)` beyond the thresholds `T`, and let `i` be a bond with both endpoints in
the infinite cluster, such that all scales `s ≥ T₀` are good at its initial site `x`, with
`T₀ ≥ T₁`. If `h` is harmonic on `V ∩ B_s(x)` and `|h| ≤ N` there, `s ≥ T₀`, then
`|D_i h| ≤ C (T₀ / s) N`. -/
theorem exists_abs_bondDiff_le_of_harmonic {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (i : Bond d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      ∀ (s N : ℝ) (h : Site d → ℝ), T₀ ≤ s → 0 ≤ N →
      (∀ w ∈ clusterBall ω i.1 s, laplacian ω h w = 0) →
      (∀ w ∈ clusterBall ω i.1 s, |h w| ≤ N) → |bondDiff h i| ≤ C * (T₀ / s) * N := by
  obtain ⟨C, T₁, hC, hT₁, hL⟩ := exists_isLift_one hd ha hθ C₀ Cg
  refine ⟨C ^ 2 * (1 + 2 * C) + 2 * C, T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG i T₀ hT₀ hgood hx hx' s N h hs hN hh hbd
  obtain ⟨L, hL⟩ := hL ω g T hg hG i.1 T₀ hT₀ hgood
  have hT₀0 : 0 ≤ T₀ := by linarith
  have hs0 : 0 < s := by linarith
  have h₁ := hL.abs_sub_le_mul_ballSup (by linarith) hx hs hh hx'
    (dist_toEuclidean_add_unitVec i.1 i.2).le
  exact h₁.trans (mul_le_mul_of_nonneg_left (ballSup_le hN hbd) (by positivity))

/-! ### Harmonic comparison -/

section Comparison

variable {a Cg : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **Neutral potentials on the exit set.** Let `f` be a neutral charge on a finite set `S` of
sites of the infinite cluster within distance `L ≥ 0` of `o'`, with `|o' - o| + L + m ≤ R`,
`m > 0`, and thresholds `T(y) ≤ m` on `S`. At every site `z` of the exit set of `V ∩ B_R(o)`,
`|∑_y g(z, y) f(y)| ≤ ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))`: subtract
`Γ(|z - o'|) ∑_y f(y) = 0`, and bound `g(z, y) - Γ(|z - y|)` by `(dg)` and
`Γ(|z - y|) - Γ(|z - o'|)` by the Lipschitz bound of `Γ` beyond `m`. -/
theorem HasGreenAsymptotics.abs_sum_mul_le_of_mem_exitSet (hd : 2 ≤ d) (ha : 0 < a)
    (hG : HasGreenAsymptotics d a Cg ω g T) {o o' : Site d} {R L m : ℝ} {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ} (hneutral : ∑ y ∈ S, f y = 0)
    (hSL : ∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L) (hL : 0 ≤ L)
    (hR : dist (toEuclidean o') (toEuclidean o) + L + m ≤ R) (hm : 0 < m)
    (hT : ∀ y ∈ S, T y ≤ m) {z : Site d} (hz : z ∈ exitSet ω (clusterBall ω o R)) :
    |∑ y ∈ S, g z y * f y| ≤ (∑ y ∈ S, |f y|) * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
      L / (d * unitBallVolume d * a * m ^ (d - 1))) := by
  set Z := toEuclidean z
  set c := fundamentalSolution d a (dist Z (toEuclidean o'))
  have hzV := coe_exitSet_subset_infiniteCluster (coe_clusterBall_subset o R) hz
  have hzo := le_dist_of_mem_exitSet_clusterBall hz
  have hsum : ∑ y ∈ S, g z y * f y = ∑ y ∈ S, (g z y - c) * f y := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hneutral, mul_zero, sub_zero]
  rw [hsum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hyo : dist (toEuclidean y) (toEuclidean o) + m ≤ R := by
    have := dist_triangle (toEuclidean y) (toEuclidean o') (toEuclidean o)
    linarith [hSL y hy]
  have hzy : m ≤ dist Z (toEuclidean y) := by
    have := dist_triangle Z (toEuclidean y) (toEuclidean o)
    linarith
  have hzo' : m ≤ dist Z (toEuclidean o') := by
    have := dist_triangle Z (toEuclidean o') (toEuclidean o)
    linarith
  have hne : z ≠ y := by
    rintro rfl
    rw [dist_self] at hzy
    linarith
  have hp : (2 - (d : ℝ) - 1 / 2) ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- the error of `(dg)`
  have h₁ : |g z y - fundamentalSolution d a (dist Z (toEuclidean y))| ≤
      |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) := by
    refine (hG y (hS hy) z hzV hne ((hT y hy).trans hzy)).trans ?_
    calc Cg * dist Z (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2)
        ≤ |Cg| * dist Z (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cg) (Real.rpow_nonneg dist_nonneg _)
      _ ≤ |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hzy hp) (abs_nonneg Cg)
  -- the variation of `Γ` across the sources
  have h₂ : |fundamentalSolution d a (dist Z (toEuclidean y)) - c| ≤
      L / (d * unitBallVolume d * a * m ^ (d - 1)) := by
    have hdist : |dist Z (toEuclidean y) - dist Z (toEuclidean o')| ≤ L := by
      rw [dist_comm Z, dist_comm Z]
      exact (abs_dist_sub_le _ _ _).trans (hSL y hy)
    have hω := unitBallVolume_pos d
    refine (abs_fundamentalSolution_sub_le hd ha hm hzy hzo').trans ?_
    exact div_le_div_of_nonneg_right hdist (by positivity)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- The difference `u - G_D f` of the potential `u = ∑_{y ∈ S} g(·, y) f(y)` of a charge `f`
vanishing off `S` and its killed potential on a finite set `D ⊆ V` is harmonic on `D`. -/
theorem IsNormalizedGreenFunction.laplacian_sum_mul_sub_killedPotential
    (hg : IsNormalizedGreenFunction d a ω g) {D S : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (hS : (S : Set (Site d)) ⊆ infiniteCluster ω)
    {f : Site d → ℝ} (hf : ∀ y, y ∉ S → f y = 0) {x : Site d} (hx : x ∈ D) :
    laplacian ω (fun z => ∑ y ∈ S, g z y * f y - killedPotential ω D f z) x = 0 := by
  rw [laplacian_sub_apply, hg.laplacian_sum_mul hS f (hD hx), laplacian_killedPotential hD f hx]
  split_ifs with h
  · exact sub_self _
  · rw [hf x h, sub_self]

/-- **Harmonic comparison.** Under the hypotheses of
`HasGreenAsymptotics.abs_sum_mul_le_of_mem_exitSet`, and if `f` vanishes off `S`, the potential
`u = ∑_y g(·, y) f(y)` and the killed potential `u^D = G_D f` on `D = V ∩ B_R(o)` satisfy, on `D`,
`|u - u^D| ≤ ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))`. -/
theorem HasGreenAsymptotics.abs_sum_mul_sub_killedPotential_le (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {o o' : Site d} {R L m : ℝ} {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ} (hf : ∀ y, y ∉ S → f y = 0)
    (hneutral : ∑ y ∈ S, f y = 0) (hSL : ∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L)
    (hL : 0 ≤ L) (hR : dist (toEuclidean o') (toEuclidean o) + L + m ≤ R) (hm : 0 < m)
    (hT : ∀ y ∈ S, T y ≤ m) {x : Site d} (hx : x ∈ clusterBall ω o R) :
    |∑ y ∈ S, g x y * f y - killedPotential ω (clusterBall ω o R) f x| ≤
      (∑ y ∈ S, |f y|) * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
        L / (d * unitBallVolume d * a * m ^ (d - 1))) := by
  refine abs_sub_killedPotential_le (F := fun x => ∑ y ∈ S, g x y * f y)
    (coe_clusterBall_subset o R) (fun z hz => ?_)
    (fun z hz => hG.abs_sum_mul_le_of_mem_exitSet hd ha hS hneutral hSL hL hR hm hT hz) hx
  rw [hg.laplacian_sum_mul hS f (coe_clusterBall_subset o R hz)]
  split_ifs with h
  · rfl
  · exact (hf z h).symm

end Comparison

/-! ### Drops -/

/-- **Drops of potentials and of their killed versions.** There are `C` and `T₁ ≥ 2`, depending
only on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be the normalized
Green function with `(dg)` beyond the thresholds `T`, and let `i` be a bond with both endpoints in
the infinite cluster, such that all scales `s ≥ T₀` are good at its initial site `x`, with
`T₀ ≥ T₁`. Let `f` be a neutral charge vanishing off a finite set `S ⊆ V` within distance
`L ≥ 0` of `o'`, with `|o' - o| + L + m ≤ R`, `m > 0`, and thresholds `T(y) ≤ m` on `S`, and let
`T₀ ≤ s` with `|x - o| + s ≤ R`. Then the potential `u = ∑_y g(·, y) f(y)` and the killed
potential `u^D` on `D = V ∩ B_R(o)` satisfy
`|D_i u - D_i u^D| ≤ C (T₀ / s) ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))`. -/
theorem exists_abs_bondDiff_sum_mul_sub_killedPotential_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (i : Bond d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      ∀ (o o' : Site d) (R L m s : ℝ) (S : Finset (Site d)) (f : Site d → ℝ),
      (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ y, y ∉ S → f y = 0) → ∑ y ∈ S, f y = 0 →
      (∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L) → 0 ≤ L →
      dist (toEuclidean o') (toEuclidean o) + L + m ≤ R → 0 < m → (∀ y ∈ S, T y ≤ m) →
      T₀ ≤ s → dist (toEuclidean i.1) (toEuclidean o) + s ≤ R →
      |bondDiff (fun x => ∑ y ∈ S, g x y * f y) i -
          bondDiff (killedPotential ω (clusterBall ω o R) f) i| ≤
        C * (T₀ / s) * ((∑ y ∈ S, |f y|) * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
          L / (d * unitBallVolume d * a * m ^ (d - 1)))) := by
  obtain ⟨C, T₁, hC, hT₁, hdrop⟩ := exists_abs_bondDiff_le_of_harmonic hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG i T₀ hT₀ hgood hx hx' o o' R L m s S f hS hf hneutral hSL hL hR hm hT hs hsR
  have hD := coe_clusterBall_subset (ω := ω) o R
  have hball := clusterBall_subset_clusterBall (ω := ω) hsR
  have hE : 0 ≤ (∑ y ∈ S, |f y|) * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
      L / (d * unitBallVolume d * a * m ^ (d - 1))) := by
    have := unitBallVolume_pos d
    have : 0 ≤ ∑ y ∈ S, |f y| := Finset.sum_nonneg fun y _ => abs_nonneg _
    positivity
  have key := hdrop ω g T hg hG i T₀ hT₀ hgood hx hx' s _
    (fun x => ∑ y ∈ S, g x y * f y - killedPotential ω (clusterBall ω o R) f x) hs hE
    (fun w hw => hg.laplacian_sum_mul_sub_killedPotential hD hS hf (hball hw))
    (fun w hw => hG.abs_sum_mul_sub_killedPotential_le hd ha hg hS hf hneutral hSL hL hR hm hT
      (hball hw))
  refine le_of_eq_of_le ?_ key
  simp only [bondDiff]
  ring_nf

/-! ### The unit current bound -/

section Current

variable {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}

/-- **Drops of the Green function across a bond with a bypass.** For `d ≥ 2` and `a > 0`, if the
endpoints of a bond `i` are joined by an open walk from a site of the infinite cluster, then
`|D_i g(·, y)|` is at most the length of the walk, for every pole `y ∈ V`: along each open bond
`g(·, y)` changes by at most one. -/
theorem IsNormalizedGreenFunction.abs_bondDiff_le_length (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) {i : Bond d}
    (p : (openGraph ω).Walk i.1 (i.1 + unitVec i.2)) (hi : i.1 ∈ infiniteCluster ω) {y : Site d}
    (hy : y ∈ infiniteCluster ω) : |bondDiff (fun x => g x y) i| ≤ p.length :=
  abs_sub_le_length (f := fun x => g x y) (fun _ hu _ huv => hg.abs_sub_le_one hd ha hy hu huv)
    p hi

/-- **The unit current bound.** For `d ≥ 2` and `a > 0`, let the endpoints of a bond `i` be
joined by an open walk of length at most `B` from a site of the infinite cluster. For charges
`f_z` vanishing off finite sets `S_z ⊆ V`, `z ∈ Z`, with potentials `G f_z = ∑_y g(·, y) f_z(y)`,
`∑_z |D_i G f_z| ≤ B ∑_z ‖f_z‖₁`. -/
theorem IsNormalizedGreenFunction.sum_abs_bondDiff_sum_mul_le (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) {i : Bond d}
    (p : (openGraph ω).Walk i.1 (i.1 + unitVec i.2)) (hi : i.1 ∈ infiniteCluster ω) {B : ℝ}
    (hB : (p.length : ℝ) ≤ B) {ι : Type*} (Z : Finset ι) (S : ι → Finset (Site d))
    (hS : ∀ z ∈ Z, (S z : Set (Site d)) ⊆ infiniteCluster ω) (f : ι → Site d → ℝ) :
    ∑ z ∈ Z, |bondDiff (fun x => ∑ y ∈ S z, g x y * f z y) i| ≤
      B * ∑ z ∈ Z, ∑ y ∈ S z, |f z y| := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have e : bondDiff (fun x => ∑ y ∈ S z, g x y * f z y) i =
      ∑ y ∈ S z, bondDiff (fun x => g x y) i * f z y := by
    simp only [bondDiff, ← Finset.sum_sub_distrib, sub_mul]
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hg.abs_bondDiff_le_length hd ha p hi (hS z hz hy)).trans hB)
    (abs_nonneg _)

/-- **The unit current bound at an open bond.** For `d ≥ 2`, `a > 0` and an open bond `i` at a
site of the infinite cluster, `∑_z |D_i G f_z| ≤ ∑_z ‖f_z‖₁`. -/
theorem IsNormalizedGreenFunction.sum_abs_bondDiff_sum_mul_le_of_open (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) {i : Bond d} (hω : ω i = true)
    (hi : i.1 ∈ infiniteCluster ω) {ι : Type*} (Z : Finset ι) (S : ι → Finset (Site d))
    (hS : ∀ z ∈ Z, (S z : Set (Site d)) ⊆ infiniteCluster ω) (f : ι → Site d → ℝ) :
    ∑ z ∈ Z, |bondDiff (fun x => ∑ y ∈ S z, g x y * f z y) i| ≤
      ∑ z ∈ Z, ∑ y ∈ S z, |f z y| := by
  have hadj : (openGraph ω).Adj i.1 (i.1 + unitVec i.2) := openAdj_add_unitVec hω
  have key := hg.sum_abs_bondDiff_sum_mul_le hd ha hadj.toWalk hi (B := 1) (by simp) Z S hS f
  rwa [one_mul] at key

end Current

end SandpileBall
