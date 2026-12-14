import SandpilePercolationBall.Green.KilledComparison
import SandpilePercolationBall.Green.MultiFlip
import SandpilePercolationBall.LocalDensity.Props

/-!
# Killed potentials on a ball with any centre

Let `g` be a Green function of the infinite cluster `V` normalized at infinity by `Γ`, with the
bound `(dg)` beyond the thresholds `T`, and let `D = V ∩ B_R(c)` (`clusterBallAt`) for a point
`c ∈ ℝ^d`. This file transfers the comparison of potentials with their killed versions from the
balls `V ∩ B_R(o)` centred at sites to the balls centred at any point.

*Killed kernel.* The killed potential is linear in the charge, so the killed kernel
`K^D_ij = D_i G_D b_j` is the double difference `D_j D_i G_D` of the killed Green function
(`killedKernel_eq_bondDiff_bondDiff_killedGreen`).

*Exit set.* The exit set of `D` lies in the shell `R ≤ |z - c| < R + 1`.

*One pole.* For a pole `y ∈ V` with `|y - c| + m ≤ R` and `T(y) ≤ m`, the function
`g(·, y) - Γ(R) - G_D(·, y)` is harmonic on `D` and equals `g(·, y) - Γ(R)` on the exit set,
where `|z - y| ∈ [m, 2R + 1)`; hence it is at most
`|Cg| m^{2 - d - 1/2} + (R + 1) / (d ω_d a m^{d-1})` on `D`
(`HasGreenAsymptotics.abs_green_sub_sub_killedGreen_clusterBallAt_le`).

*Neutral charges.* For a neutral charge `f` on a finite set `S ⊆ V` within distance `L` of `o'`,
with `|o' - c| + L + m ≤ R`, the potential `u = ∑_y g(·, y) f(y)` and the killed potential
`u^D = G_D f` satisfy `|u - u^D| ≤ ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))` on `D`
(`HasGreenAsymptotics.abs_sum_mul_sub_killedPotential_clusterBallAt_le`), and across a bond `i`
whose initial site has good scales from `T₀ ≤ s` and lies at distance at most `R - s` from `c`,
`|D_i u - D_i u^D| ≤ C (T₀ / s) ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))`
(`exists_abs_bondDiff_sum_mul_sub_killedPotential_clusterBallAt_le`). The harmonic balls about
the bond are the balls `V ∩ B_s(x_i)` centred at its initial site, which lie in `D`
(`clusterBall_subset_clusterBallAt`).
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### The killed kernel -/

/-- **Linearity of the killed potential.** On a finite set `D` of sites of the infinite cluster,
`G_D (f - h) = G_D f - G_D h`. -/
theorem killedPotential_sub_apply {ω : Config d} {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (f h : Site d → ℝ) (x : Site d) :
    killedPotential ω D (fun z => f z - h z) x =
      killedPotential ω D f x - killedPotential ω D h x := by
  have key := eq_killedPotential hD (f := fun z => f z - h z)
    (u := fun x => killedPotential ω D f x - killedPotential ω D h x)
    (fun z hz => by
      rw [killedPotential_eq_zero_of_notMem f hz, killedPotential_eq_zero_of_notMem h hz,
        sub_zero])
    (fun z hz => by
      rw [laplacian_sub_apply, laplacian_killedPotential hD f hz,
        laplacian_killedPotential hD h hz])
  exact (congrFun key x).symm

/-- The killed potential of the dipole of the bond `j = (x_j, l)` is
`G_D b_j = G_D(·, x_j) - G_D(·, x_j + e_l)`. -/
theorem killedPotential_bondDipole_eq {ω : Config d} {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (j : Bond d) (x : Site d) :
    killedPotential ω D (bondDipole j) x =
      killedGreen ω D x j.1 - killedGreen ω D x (j.1 + unitVec j.2) :=
  killedPotential_sub_apply hD (fun z => if z = j.1 then 1 else 0)
    (fun z => if z = j.1 + unitVec j.2 then 1 else 0) x

/-- **The killed kernel as a double difference.** On a finite set `D` of sites of the infinite
cluster, the killed kernel `K^D_ij = D_i G_D b_j` is the double difference `D_j D_i G_D` of the
killed Green function. -/
theorem killedKernel_eq_bondDiff_bondDiff_killedGreen {ω : Config d} {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (i j : Bond d) :
    killedKernel ω D i j = bondDiff (fun y => bondDiff (fun x => killedGreen ω D x y) i) j := by
  simp only [killedKernel, bondDiff, killedPotential_bondDipole_eq hD]
  ring

/-! ### Balls with any centre -/

/-- The exit set of `V ∩ B_r(c)` lies at Euclidean distance at least `r` from `c`. -/
theorem le_dist_of_mem_exitSet_clusterBallAt {ω : Config d} {c : Space d} {r : ℝ} {z : Site d}
    (hz : z ∈ exitSet ω (clusterBallAt ω c r)) : r ≤ dist (toEuclidean z) c := by
  have hzV := coe_exitSet_subset_infiniteCluster (clusterBallAt_subset ω c r) hz
  by_contra h
  exact notMem_of_mem_exitSet hz (mem_clusterBallAt.2 ⟨not_le.1 h, hzV⟩)

/-- The exit set of `V ∩ B_r(c)` lies at Euclidean distance less than `r + 1` from `c`. -/
private theorem dist_lt_add_one_of_mem_exitSet_clusterBallAt {ω : Config d} {c : Space d}
    {r : ℝ} {z : Site d} (hz : z ∈ exitSet ω (clusterBallAt ω c r)) :
    dist (toEuclidean z) c < r + 1 := by
  obtain ⟨-, w, hw, hwz⟩ := mem_exitSet.1 hz
  calc dist (toEuclidean z) c ≤ dist (toEuclidean z) (toEuclidean w) + dist (toEuclidean w) c :=
        dist_triangle _ _ _
    _ < 1 + r := by
        rw [hwz.symm.dist_toEuclidean]
        exact add_lt_add_right (mem_clusterBallAt.1 hw).1 1
    _ = r + 1 := add_comm 1 r

/-- A ball of the infinite cluster centred at a site lies in a ball with any centre containing
its Euclidean ball. -/
theorem clusterBall_subset_clusterBallAt {ω : Config d} {x : Site d} {c : Space d} {s R : ℝ}
    (h : dist (toEuclidean x) c + s ≤ R) : clusterBall ω x s ⊆ clusterBallAt ω c R := by
  intro w hw
  obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
  refine mem_clusterBallAt.2 ⟨?_, hwV⟩
  have := dist_triangle (toEuclidean w) (toEuclidean x) c
  linarith

/-! ### One pole -/

section Comparison

variable {a Cg : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **The Green function on the exit set of a ball with any centre.** For a pole `y ∈ V` with
`|y - c| + m ≤ R`, `m > 0`, and `T(y) ≤ m`, and every site `z` of the exit set of
`V ∩ B_R(c)`, `|g(z, y) - Γ(R)| ≤ |Cg| m^{2 - d - 1/2} + (R + 1) / (d ω_d a m^{d-1})`. -/
theorem HasGreenAsymptotics.abs_green_sub_le_of_mem_exitSet_clusterBallAt (hd : 2 ≤ d)
    (ha : 0 < a) (hG : HasGreenAsymptotics d a Cg ω g T) {c : Space d} {y z : Site d}
    {R m : ℝ} (hm : 0 < m) (hy : y ∈ infiniteCluster ω) (hyc : dist (toEuclidean y) c + m ≤ R)
    (hT : T y ≤ m) (hz : z ∈ exitSet ω (clusterBallAt ω c R)) :
    |g z y - fundamentalSolution d a R| ≤
      |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + (R + 1) / (d * unitBallVolume d * a * m ^ (d - 1)) := by
  set Z := toEuclidean z
  have hzV := coe_exitSet_subset_infiniteCluster (clusterBallAt_subset ω c R) hz
  have hzc := le_dist_of_mem_exitSet_clusterBallAt hz
  have hzc₁ := dist_lt_add_one_of_mem_exitSet_clusterBallAt hz
  have hy0 := dist_nonneg (x := toEuclidean y) (y := c)
  have hzy : m ≤ dist Z (toEuclidean y) := by
    have := dist_triangle Z (toEuclidean y) c
    linarith
  have hzy₁ : dist Z (toEuclidean y) ≤ 2 * R + 1 := by
    have := dist_triangle Z c (toEuclidean y)
    rw [dist_comm c] at this
    linarith
  have hne : z ≠ y := by
    rintro rfl
    rw [dist_self] at hzy
    linarith
  have hp : (2 - (d : ℝ) - 1 / 2) ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h₁ : |g z y - fundamentalSolution d a (dist Z (toEuclidean y))| ≤
      |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) := by
    refine (hG y hy z hzV hne (hT.trans hzy)).trans ?_
    calc Cg * dist Z (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2)
        ≤ |Cg| * dist Z (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cg) (Real.rpow_nonneg dist_nonneg _)
      _ ≤ |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hzy hp) (abs_nonneg Cg)
  have h₂ : |fundamentalSolution d a (dist Z (toEuclidean y)) - fundamentalSolution d a R| ≤
      (R + 1) / (d * unitBallVolume d * a * m ^ (d - 1)) := by
    have hω := unitBallVolume_pos d
    refine (abs_fundamentalSolution_sub_le hd ha hm hzy (by linarith)).trans ?_
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- **The killed Green function on a ball with any centre.** For a pole `y ∈ V` with
`|y - c| + m ≤ R`, `m > 0`, and `T(y) ≤ m`, and every site `x` of `D = V ∩ B_R(c)`,
`|g(x, y) - Γ(R) - G_D(x, y)| ≤ |Cg| m^{2 - d - 1/2} + (R + 1) / (d ω_d a m^{d-1})`: the left
side is harmonic in `x` on `D` and equals `g(·, y) - Γ(R)` on the exit set. -/
theorem HasGreenAsymptotics.abs_green_sub_sub_killedGreen_clusterBallAt_le (hd : 2 ≤ d)
    (ha : 0 < a) (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {c : Space d} {y x : Site d} {R m : ℝ} (hm : 0 < m) (hy : y ∈ infiniteCluster ω)
    (hyc : dist (toEuclidean y) c + m ≤ R) (hT : T y ≤ m) (hx : x ∈ clusterBallAt ω c R) :
    |g x y - fundamentalSolution d a R - killedGreen ω (clusterBallAt ω c R) x y| ≤
      |Cg| * m ^ (2 - (d : ℝ) - 1 / 2) + (R + 1) / (d * unitBallVolume d * a * m ^ (d - 1)) := by
  refine abs_sub_killedPotential_le (F := fun x => g x y - fundamentalSolution d a R)
    (clusterBallAt_subset ω c R) (fun w hw => ?_)
    (fun z hz => hG.abs_green_sub_le_of_mem_exitSet_clusterBallAt hd ha hm hy hyc hT hz) hx
  rw [laplacian_sub_apply ω (fun x => g x y), laplacian_const, sub_zero,
    (hg y hy).1 w (clusterBallAt_subset ω c R hw)]

/-! ### Neutral charges -/

/-- **Neutral potentials on the exit set of a ball with any centre.** Let `f` be a neutral charge
on a finite set `S` of sites of the infinite cluster within distance `L ≥ 0` of `o'`, with
`|o' - c| + L + m ≤ R`, `m > 0`, and thresholds `T(y) ≤ m` on `S`. At every site `z` of the exit
set of `V ∩ B_R(c)`, `|∑_y g(z, y) f(y)| ≤ ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))`. -/
theorem HasGreenAsymptotics.abs_sum_mul_le_of_mem_exitSet_clusterBallAt (hd : 2 ≤ d)
    (ha : 0 < a) (hG : HasGreenAsymptotics d a Cg ω g T) {c : Space d} {o' : Site d}
    {R L m : ℝ} {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω)
    {f : Site d → ℝ} (hneutral : ∑ y ∈ S, f y = 0)
    (hSL : ∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L) (hL : 0 ≤ L)
    (hR : dist (toEuclidean o') c + L + m ≤ R) (hm : 0 < m)
    (hT : ∀ y ∈ S, T y ≤ m) {z : Site d} (hz : z ∈ exitSet ω (clusterBallAt ω c R)) :
    |∑ y ∈ S, g z y * f y| ≤ (∑ y ∈ S, |f y|) * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
      L / (d * unitBallVolume d * a * m ^ (d - 1))) := by
  set Z := toEuclidean z
  set φ := fundamentalSolution d a (dist Z (toEuclidean o'))
  have hzV := coe_exitSet_subset_infiniteCluster (clusterBallAt_subset ω c R) hz
  have hzc := le_dist_of_mem_exitSet_clusterBallAt hz
  have hsum : ∑ y ∈ S, g z y * f y = ∑ y ∈ S, (g z y - φ) * f y := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hneutral, mul_zero, sub_zero]
  rw [hsum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hyc : dist (toEuclidean y) c + m ≤ R := by
    have := dist_triangle (toEuclidean y) (toEuclidean o') c
    linarith [hSL y hy]
  have hzy : m ≤ dist Z (toEuclidean y) := by
    have := dist_triangle Z (toEuclidean y) c
    linarith
  have hzo' : m ≤ dist Z (toEuclidean o') := by
    have := dist_triangle Z (toEuclidean o') c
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
  have h₂ : |fundamentalSolution d a (dist Z (toEuclidean y)) - φ| ≤
      L / (d * unitBallVolume d * a * m ^ (d - 1)) := by
    have hdist : |dist Z (toEuclidean y) - dist Z (toEuclidean o')| ≤ L := by
      rw [dist_comm Z, dist_comm Z]
      exact (abs_dist_sub_le _ _ _).trans (hSL y hy)
    have hω := unitBallVolume_pos d
    refine (abs_fundamentalSolution_sub_le hd ha hm hzy hzo').trans ?_
    exact div_le_div_of_nonneg_right hdist (by positivity)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- **Harmonic comparison on a ball with any centre.** Under the hypotheses of
`HasGreenAsymptotics.abs_sum_mul_le_of_mem_exitSet_clusterBallAt`, and if `f` vanishes off `S`,
the potential `u = ∑_y g(·, y) f(y)` and the killed potential `u^D = G_D f` on `D = V ∩ B_R(c)`
satisfy, on `D`, `|u - u^D| ≤ ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))`. -/
theorem HasGreenAsymptotics.abs_sum_mul_sub_killedPotential_clusterBallAt_le (hd : 2 ≤ d)
    (ha : 0 < a) (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {c : Space d} {o' : Site d} {R L m : ℝ} {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ} (hf : ∀ y, y ∉ S → f y = 0)
    (hneutral : ∑ y ∈ S, f y = 0) (hSL : ∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L)
    (hL : 0 ≤ L) (hR : dist (toEuclidean o') c + L + m ≤ R) (hm : 0 < m)
    (hT : ∀ y ∈ S, T y ≤ m) {x : Site d} (hx : x ∈ clusterBallAt ω c R) :
    |∑ y ∈ S, g x y * f y - killedPotential ω (clusterBallAt ω c R) f x| ≤
      (∑ y ∈ S, |f y|) * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
        L / (d * unitBallVolume d * a * m ^ (d - 1))) := by
  refine abs_sub_killedPotential_le (F := fun x => ∑ y ∈ S, g x y * f y)
    (clusterBallAt_subset ω c R) (fun z hz => ?_)
    (fun z hz => hG.abs_sum_mul_le_of_mem_exitSet_clusterBallAt hd ha hS hneutral hSL hL hR hm
      hT hz) hx
  rw [hg.laplacian_sum_mul hS f (clusterBallAt_subset ω c R hz)]
  split_ifs with h
  · rfl
  · exact (hf z h).symm

end Comparison

/-! ### Drops -/

/-- **Drops of potentials and of their killed versions on a ball with any centre.** There are
`C` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property.
Let `g` be the normalized Green function with `(dg)` beyond the thresholds `T`, and let `i` be a
bond with both endpoints in the infinite cluster, such that all scales `s ≥ T₀` are good at its
initial site `x`, with `T₀ ≥ T₁`. Let `f` be a neutral charge vanishing off a finite set `S ⊆ V`
within distance `L ≥ 0` of `o'`, with `|o' - c| + L + m ≤ R`, `m > 0`, and thresholds `T(y) ≤ m`
on `S`, and let `T₀ ≤ s` with `|x - c| + s ≤ R`. Then the potential `u = ∑_y g(·, y) f(y)` and
the killed potential `u^D` on `D = V ∩ B_R(c)` satisfy
`|D_i u - D_i u^D| ≤ C (T₀ / s) ‖f‖₁ (|Cg| m^{2 - d - 1/2} + L / (d ω_d a m^{d-1}))`. -/
theorem exists_abs_bondDiff_sum_mul_sub_killedPotential_clusterBallAt_le {a θ : ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (i : Bond d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      ∀ (c : Space d) (o' : Site d) (R L m s : ℝ) (S : Finset (Site d)) (f : Site d → ℝ),
      (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ y, y ∉ S → f y = 0) → ∑ y ∈ S, f y = 0 →
      (∀ y ∈ S, dist (toEuclidean y) (toEuclidean o') ≤ L) → 0 ≤ L →
      dist (toEuclidean o') c + L + m ≤ R → 0 < m → (∀ y ∈ S, T y ≤ m) →
      T₀ ≤ s → dist (toEuclidean i.1) c + s ≤ R →
      |bondDiff (fun x => ∑ y ∈ S, g x y * f y) i -
          bondDiff (killedPotential ω (clusterBallAt ω c R) f) i| ≤
        C * (T₀ / s) * ((∑ y ∈ S, |f y|) * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
          L / (d * unitBallVolume d * a * m ^ (d - 1)))) := by
  obtain ⟨C, T₁, hC, hT₁, hdrop⟩ := exists_abs_bondDiff_le_of_harmonic hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG i T₀ hT₀ hgood hx hx' c o' R L m s S f hS hf hneutral hSL hL hR hm hT hs hsR
  have hD := clusterBallAt_subset ω c R
  have hball := clusterBall_subset_clusterBallAt (ω := ω) hsR
  have hE : 0 ≤ (∑ y ∈ S, |f y|) * (|Cg| * m ^ (2 - (d : ℝ) - 1 / 2) +
      L / (d * unitBallVolume d * a * m ^ (d - 1))) := by
    have := unitBallVolume_pos d
    have : 0 ≤ ∑ y ∈ S, |f y| := Finset.sum_nonneg fun y _ => abs_nonneg _
    positivity
  have key := hdrop ω g T hg hG i T₀ hT₀ hgood hx hx' s _
    (fun x => ∑ y ∈ S, g x y * f y - killedPotential ω (clusterBallAt ω c R) f x) hs hE
    (fun w hw => hg.laplacian_sum_mul_sub_killedPotential hD hS hf (hball hw))
    (fun w hw => hG.abs_sum_mul_sub_killedPotential_clusterBallAt_le hd ha hg hS hf hneutral hSL
      hL hR hm hT (hball hw))
  refine le_of_eq_of_le ?_ key
  simp only [bondDiff]
  ring_nf

end SandpileBall
