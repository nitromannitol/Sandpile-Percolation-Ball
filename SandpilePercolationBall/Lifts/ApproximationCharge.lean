import SandpilePercolationBall.Lifts.EnergyCutoff
import SandpilePercolationBall.Lifts.ApproximationScale
import SandpilePercolationBall.Green.PotentialLimitContinuum
import SandpilePercolationBall.Green.NearSource
import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Green.Asymptotics
import SandpilePercolationBall.Continuum.Weyl

/-!
# Harmonic functions on the cluster are close to continuum harmonic functions

First half of the paragraph "Approximation in both directions" of Section 2.1 (harmonic
polynomials from the Green estimate). Let `h` be harmonic on `V ∩ B_s(z)`, where `V` is the
infinite cluster, with `|h| ≤ M` there. Cut `h` off with the discrete harmonic cutoff
`χ = harmonicCutoff ω z (s / 2) (3 s / 4)`, which is one on `B_{s/2}(z)`, vanishes off
`B_{3s/4}(z)` and is harmonic in between. The finitely supported function `χ h` is the Green
potential of its Laplacian, the charge `f = L(χ h)` (`cutoffCharge`).

* The charge is carried by the annulus `s / 2 - 1 ≤ |y - z| < 3 s / 4 + 1`
  (`cutoffCharge_ne_zero`) and is neutral (`sum_cutoffCharge`).
* `‖f‖₁ ≤ 192 d 5^d M s^{d-2}` (`sum_abs_cutoffCharge_le`). By the product rule
  `L(χ h) = h Lχ - ∑ (∇χ)(∇h)` on `B_s(z)`; here `‖Lχ‖₁ = 2 E(χ) = O(s^{d-2})` since the positive
  and negative charges of `Lχ` sit where `χ` takes the values one and zero, and the interaction
  term is bounded by Cauchy–Schwarz and the Caccioppoli inequality for `h`.
* On `B_{s/2}(z)`, `h = ∑_y g(·, y) f(y)` (`eq_sum_mul_cutoffCharge`).
* The continuum potential `H(X) = ∑_y Γ(|X - y|) f(y)` (`cutoffPotential`) is harmonic on the
  ball of radius `s / 2 - 1` about `z` (`harmonicOnNhd_cutoffPotential`), bounded by `C M` on
  `B_{s/4}(z)` by neutrality and the gradient bound of `Γ` (`abs_cutoffPotential_le`), and, when
  the Green thresholds are at most `s / 10` in `B_{10 s}(z)` (`GreenScaleAt`), it is within
  `C M s^{-1/2}` of `h` on `V ∩ B_{s/4}(z)` by `(dg)` (`abs_sub_cutoffPotential_le`).

No density input is needed. The constants depend only on `d`, `a` and the constant of `(dg)`.

## Main definitions

* `cutoffCharge ω z s h`: the charge `L(χ h)`.
* `cutoffPotential d a ω z s h`: its continuum potential `∑_y Γ(|· - y|) f(y)` on `ℝ^d`.

## Main results

* `exists_cutoffCharge_approximation`: all of the above, with one constant chosen before the
  center, the scale and the function.
-/

namespace SandpileBall

open Finset Metric MeasureTheory Laplacian InnerProductSpace

variable {d : ℕ} {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
  {z : Site d} {s M : ℝ} {h : Site d → ℝ}

/-! ### Lattice geometry -/

/-- Distances change by at most one along an open bond. -/
lemma dist_le_of_openAdj {x y : Site d} (hxy : OpenAdj ω x y) (w : Site d) :
    dist (toEuclidean y) (toEuclidean w) ≤ dist (toEuclidean x) (toEuclidean w) + 1 := by
  calc dist (toEuclidean y) (toEuclidean w)
      ≤ dist (toEuclidean y) (toEuclidean x) + dist (toEuclidean x) (toEuclidean w) :=
        dist_triangle _ _ _
    _ = dist (toEuclidean x) (toEuclidean w) + 1 := by
        rw [dist_comm, dist_toEuclidean_eq_one_of_openAdj hxy, add_comm]

/-- A function vanishing at a site and at its open neighbours has vanishing Laplacian there. -/
lemma laplacian_eq_zero_of_forall_openAdj {u : Site d → ℝ} {x : Site d} (hx : u x = 0)
    (hu : ∀ y, OpenAdj ω x y → u y = 0) : laplacian ω u x = 0 := by
  rw [laplacian_congr (g := fun _ => (0 : ℝ)) hx hu, laplacian_const]

/-! ### The cut-off harmonic function and its charge -/

/-- The charge `f = L(χ h)` of a function `h` cut off by the harmonic cutoff
`χ = harmonicCutoff ω z (s / 2) (3 s / 4)`, which is one on `B_{s/2}(z)`, vanishes off
`B_{3s/4}(z)` and is harmonic in between. -/
noncomputable def cutoffCharge (ω : Config d) (z : Site d) (s : ℝ) (h : Site d → ℝ) :
    Site d → ℝ :=
  laplacian ω fun x => harmonicCutoff ω z (s / 2) (3 * s / 4) x * h x

/-- The continuum potential `H(X) = ∑_y Γ(|X - y|) f(y)` of the charge `f = cutoffCharge ω z s h`,
a function on `ℝ^d` (sites are placed in `ℝ^d` by `toEuclidean`). -/
noncomputable def cutoffPotential (d : ℕ) (a : ℝ) (ω : Config d) (z : Site d) (s : ℝ)
    (h : Site d → ℝ) (X : Space d) : ℝ :=
  ∑ y ∈ clusterBall ω z s, fundamentalSolution d a ‖X - toEuclidean y‖ * cutoffCharge ω z s h y

/-- The harmonic cutoff of radii `s / 2` and `3 s / 4` vanishes off the infinite cluster and at
distance at least `3 s / 4` from the center. -/
lemma harmonicCutoff_half_eq_zero (hs : 0 ≤ s) {w : Site d}
    (hw : w ∉ infiniteCluster ω ∨ 3 * s / 4 ≤ dist (toEuclidean w) (toEuclidean z)) :
    harmonicCutoff ω z (s / 2) (3 * s / 4) w = 0 := by
  refine harmonicCutoff_of_notMem (by linarith) fun hmem => ?_
  rw [mem_clusterBall] at hmem
  rcases hw with hw | hw
  · exact hw hmem.1
  · linarith [hmem.2]

/-- Where the harmonic cutoff of radii `s / 2` and `3 s / 4` does not vanish, the site lies in the
infinite cluster at distance less than `3 s / 4` from the center. -/
lemma mem_of_harmonicCutoff_half_ne_zero (hs : 0 ≤ s) {w : Site d}
    (hw : harmonicCutoff ω z (s / 2) (3 * s / 4) w ≠ 0) :
    w ∈ infiniteCluster ω ∧ dist (toEuclidean w) (toEuclidean z) < 3 * s / 4 := by
  by_contra hc
  refine hw (harmonicCutoff_half_eq_zero hs ?_)
  by_cases hwV : w ∈ infiniteCluster ω
  · exact Or.inr (not_lt.1 fun h' => hc ⟨hwV, h'⟩)
  · exact Or.inl hwV

/-- **Support of the charge.** If `h` is harmonic on `B_s(z)`, the charge `L(χ h)` is carried by
the sites of the infinite cluster in the annulus `s / 2 - 1 ≤ |y - z| < 3 s / 4 + 1`. -/
theorem cutoffCharge_ne_zero (hs : 0 ≤ s) (hL : ∀ x ∈ clusterBall ω z s, laplacian ω h x = 0)
    {y : Site d} (hy : cutoffCharge ω z s h y ≠ 0) :
    y ∈ infiniteCluster ω ∧ s / 2 - 1 ≤ dist (toEuclidean y) (toEuclidean z) ∧
      dist (toEuclidean y) (toEuclidean z) < 3 * s / 4 + 1 := by
  by_contra hcon
  apply hy
  unfold cutoffCharge
  by_cases hyV : y ∈ infiniteCluster ω
  · by_cases hin : dist (toEuclidean y) (toEuclidean z) < s / 2 - 1
    · -- `χ = 1` at `y` and at its open neighbours, so `L(χ h)(y) = L h(y) = 0`.
      rw [← hL y (mem_clusterBall.2 ⟨hyV, by linarith⟩)]
      refine laplacian_congr ?_ fun w hw => ?_
      · rw [harmonicCutoff_of_mem (mem_clusterBall.2 ⟨hyV, by linarith⟩), one_mul]
      · rw [harmonicCutoff_of_mem (mem_clusterBall.2 ⟨mem_infiniteCluster_of_openAdj hyV hw,
          by linarith [dist_le_of_openAdj hw z]⟩), one_mul]
    · -- `χ = 0` at `y` and at its open neighbours.
      have hout : 3 * s / 4 + 1 ≤ dist (toEuclidean y) (toEuclidean z) :=
        not_lt.1 fun h' => hcon ⟨hyV, not_lt.1 hin, h'⟩
      refine laplacian_eq_zero_of_forall_openAdj ?_ fun w hw => ?_
      · rw [harmonicCutoff_half_eq_zero hs (Or.inr (by linarith)), zero_mul]
      · rw [harmonicCutoff_half_eq_zero hs
          (Or.inr (by linarith [dist_le_of_openAdj hw.symm z])), zero_mul]
  · refine laplacian_eq_zero_of_forall_openAdj ?_ fun w hw => ?_
    · rw [harmonicCutoff_half_eq_zero hs (Or.inl hyV), zero_mul]
    · rw [harmonicCutoff_half_eq_zero hs
        (Or.inl fun hwV => hyV (mem_infiniteCluster_of_openAdj hwV hw.symm)), zero_mul]

/-- **Neutrality.** The charge `L(χ h)` sums to zero over `B_s(z)`. -/
theorem sum_cutoffCharge (hs : 4 ≤ s) : ∑ y ∈ clusterBall ω z s, cutoffCharge ω z s h y = 0 := by
  refine sum_laplacian_eq_zero_of_subset (A := clusterBall ω z (3 * s / 4)) (fun w hw => ?_)
    (clusterBall_mono z (by linarith)) fun w hw w' hww' => ?_
  · rw [harmonicCutoff_of_notMem (by linarith) hw, zero_mul]
  · rw [mem_clusterBall] at hw ⊢
    exact ⟨mem_infiniteCluster_of_openAdj hw.1 hww', by linarith [dist_le_of_openAdj hww' z]⟩

/-- Algebraic core of the bound on the interaction term: if `E₁ ≤ 16 K t` and
`E₂ ≤ 400 K M² t`, then `√E₁ √E₂ ≤ 80 K M t`. -/
private lemma sqrt_mul_sqrt_le_of_le {E₁ E₂ K M t : ℝ} (hE₁ : 0 ≤ E₁) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (h₁ : E₁ ≤ 16 * K * t) (h₂ : E₂ ≤ 400 * K * M ^ 2 * t) :
    √E₁ * √E₂ ≤ 80 * K * M * t := by
  rw [← Real.sqrt_mul hE₁]
  have hprod : E₁ * E₂ ≤ (80 * K * M * t) ^ 2 := by
    rcases le_or_gt 0 E₂ with hE₂ | hE₂
    · calc E₁ * E₂ ≤ (16 * K * t) * (400 * K * M ^ 2 * t) :=
            mul_le_mul h₁ h₂ hE₂ (by positivity)
        _ = (80 * K * M * t) ^ 2 := by ring
    · exact (mul_nonpos_of_nonneg_of_nonpos hE₁ hE₂.le).trans (sq_nonneg _)
  calc √(E₁ * E₂) ≤ √((80 * K * M * t) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = 80 * K * M * t := Real.sqrt_sq (by positivity)

/-- **Size of the charge.** If `h` is harmonic on `B_s(z)` with `|h| ≤ M` there, then
`‖L(χ h)‖₁ ≤ 192 d 5^d M s^{d-2}`. By the product rule `L(χ h) = h Lχ - ∑ (∇χ)(∇h)` on
`B_s(z)`, where `‖Lχ‖₁ = 2 E(χ) = O(s^{d-2})`, and by Cauchy–Schwarz the interaction term is at
most `2 √E(χ) √E(h)` with both energies on `B_{4s/5}(z)` of order `s^{d-2}` (Caccioppoli). -/
theorem sum_abs_cutoffCharge_le (hd : 2 ≤ d) (hs : 40 ≤ s) (hM0 : 0 ≤ M)
    (hL : ∀ x ∈ clusterBall ω z s, laplacian ω h x = 0)
    (hM : ∀ x ∈ clusterBall ω z s, |h x| ≤ M) :
    ∑ y ∈ clusterBall ω z s, |cutoffCharge ω z s h y| ≤ 192 * d * 5 ^ d * M * s ^ (d - 2) := by
  set χ := harmonicCutoff ω z (s / 2) (3 * s / 4) with hχ
  set A := clusterBall ω z (4 * s / 5) with hA
  set B := clusterBall ω z s with hB
  have hAB : A ⊆ B := clusterBall_mono z (by linarith)
  have hK : (0 : ℝ) ≤ d * 5 ^ d := by positivity
  have ht : (0 : ℝ) ≤ s ^ (d - 2) := by positivity
  -- The charge is carried by `A`.
  have hsum : ∑ y ∈ B, |cutoffCharge ω z s h y| = ∑ y ∈ A, |cutoffCharge ω z s h y| := by
    refine (Finset.sum_subset hAB fun y _ hyA => ?_).symm
    by_contra hne
    have := cutoffCharge_ne_zero (by linarith) hL (abs_ne_zero.1 hne)
    exact hyA (mem_clusterBall.2 ⟨this.1, by linarith [this.2.2]⟩)
  -- Pointwise bound from the product rule.
  have hpt : ∀ y ∈ A,
      |cutoffCharge ω z s h y| ≤ M * |laplacian ω χ y| + |bondProduct ω χ h y| := by
    intro y hy
    have hyB := hAB hy
    rw [cutoffCharge, laplacian_mul_apply, hL y hyB, mul_zero, zero_add]
    calc |h y * laplacian ω χ y - bondProduct ω χ h y|
        ≤ |h y * laplacian ω χ y| + |bondProduct ω χ h y| := abs_sub _ _
      _ ≤ M * |laplacian ω χ y| + |bondProduct ω χ h y| := by
        rw [abs_mul]
        gcongr
        exact hM y hyB
  have hEχ : energy ω B χ ≤ 16 * d * 5 ^ d * s ^ (d - 2) :=
    energy_harmonicCutoff_half_le hd (by linarith)
  have hLχ : ∑ y ∈ A, |laplacian ω χ y| ≤ 32 * d * 5 ^ d * s ^ (d - 2) := by
    calc ∑ y ∈ A, |laplacian ω χ y| ≤ ∑ y ∈ B, |laplacian ω χ y| :=
          Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ => abs_nonneg _
      _ = 2 * energy ω B χ := sum_abs_laplacian_harmonicCutoff (by linarith) (by linarith)
      _ ≤ 32 * d * 5 ^ d * s ^ (d - 2) := by linarith
  -- The interaction term.
  have hsupp : ∀ x i, ω (x, i) = true → χ x ≠ χ (x + unitVec i) →
      x ∈ A ∧ x + unitVec i ∈ A := by
    intro x i hω hne
    have hadj : OpenAdj ω x (x + unitVec i) := openAdj_add_unitVec hω
    rcases eq_or_ne (χ x) 0 with h0 | h0
    · have h1 : χ (x + unitVec i) ≠ 0 := fun h1 => hne (h0.trans h1.symm)
      obtain ⟨hV, hdist⟩ := mem_of_harmonicCutoff_half_ne_zero (by linarith) h1
      have hxV := mem_infiniteCluster_of_openAdj hV hadj.symm
      have := dist_le_of_openAdj hadj.symm z
      exact ⟨mem_clusterBall.2 ⟨hxV, by linarith⟩, mem_clusterBall.2 ⟨hV, by linarith⟩⟩
    · obtain ⟨hV, hdist⟩ := mem_of_harmonicCutoff_half_ne_zero (by linarith) h0
      have hyV := mem_infiniteCluster_of_openAdj hV hadj
      have := dist_le_of_openAdj hadj z
      exact ⟨mem_clusterBall.2 ⟨hV, by linarith⟩, mem_clusterBall.2 ⟨hyV, by linarith⟩⟩
  have hbond : ∑ y ∈ A, |bondProduct ω χ h y| ≤ 160 * d * 5 ^ d * M * s ^ (d - 2) := by
    calc ∑ y ∈ A, |bondProduct ω χ h y|
        ≤ 2 * ∑ x ∈ A, ∑ i : Fin d, (if ω (x, i) then
            |χ x - χ (x + unitVec i)| * |h x - h (x + unitVec i)| else 0) :=
          sum_abs_bondProduct_le hsupp
      _ ≤ 2 * (√(energy ω A χ) * √(energy ω A h)) := by
          gcongr
          exact sum_abs_mul_abs_le_sqrt_mul_sqrt A χ h
      _ ≤ 2 * (80 * (d * 5 ^ d) * M * s ^ (d - 2)) := by
          refine mul_le_mul_of_nonneg_left
            (sqrt_mul_sqrt_le_of_le (energy_nonneg A χ) hK hM0 ht ?_ ?_) (by norm_num)
          · linarith [energy_mono (ω := ω) hAB χ]
          · linarith [energy_le_of_laplacian_eq_zero_of_abs_le hd hs hL hM]
      _ = 160 * d * 5 ^ d * M * s ^ (d - 2) := by ring
  rw [hsum]
  calc ∑ y ∈ A, |cutoffCharge ω z s h y|
      ≤ ∑ y ∈ A, (M * |laplacian ω χ y| + |bondProduct ω χ h y|) := sum_le_sum hpt
    _ = M * ∑ y ∈ A, |laplacian ω χ y| + ∑ y ∈ A, |bondProduct ω χ h y| := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ M * (32 * d * 5 ^ d * s ^ (d - 2)) + 160 * d * 5 ^ d * M * s ^ (d - 2) := by
        gcongr
    _ = 192 * d * 5 ^ d * M * s ^ (d - 2) := by ring

/-- **Green representation.** If `h` is harmonic on `B_s(z)`, then on `B_{s/2}(z)` it is the
potential `∑_y g(·, y) f(y)` of the charge `f = L(χ h)`. -/
theorem eq_sum_mul_cutoffCharge (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hs : 4 ≤ s) (hL : ∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) {x : Site d}
    (hx : x ∈ clusterBall ω z (s / 2)) :
    h x = ∑ y ∈ clusterBall ω z s, g x y * cutoffCharge ω z s h y := by
  have hrep := hg.eq_sum_mul_laplacian hd
    (u := fun w => harmonicCutoff ω z (s / 2) (3 * s / 4) w * h w) ?_
    (coe_clusterBall_subset z s) ?_ (mem_clusterBall.1 hx).1
  · rw [harmonicCutoff_of_mem hx, one_mul] at hrep
    exact hrep
  · refine (clusterBall ω z (3 * s / 4)).finite_toSet.subset fun w hw => ?_
    by_contra hwA
    exact hw.2 (by rw [harmonicCutoff_of_notMem (by linarith) hwA, zero_mul])
  · intro y hyV hyS
    by_contra hne
    have := cutoffCharge_ne_zero (by linarith) hL hne
    exact hyS (mem_clusterBall.2 ⟨hyV, by linarith [this.2.2]⟩)

/-! ### Comparison with the continuum potential -/

/-- `(s / 5)^{2 - d - 1/2} s^{d - 2} = 5^{d - 3/2} s^{-1/2}` for `s > 0` and `d ≥ 2`. -/
private lemma div_five_rpow_mul_pow_eq (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    (s / 5) ^ (2 - (d : ℝ) - 1 / 2) * s ^ (d - 2) =
      5 ^ ((d : ℝ) - 3 / 2) * s ^ (-(1 / 2 : ℝ)) := by
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub hd]
    norm_num
  rw [Real.div_rpow hs.le (by norm_num), ← Real.rpow_natCast s (d - 2), hcast,
    div_mul_eq_mul_div, ← Real.rpow_add hs, div_eq_iff (by positivity),
    show (5 : ℝ) ^ ((d : ℝ) - 3 / 2) = (5 ^ (2 - (d : ℝ) - 1 / 2))⁻¹ by
      rw [← Real.rpow_neg (by norm_num)]
      ring_nf]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  ring_nf

/-- **Comparison with the continuum potential.** Let `h` be harmonic on `B_s(z)` with `|h| ≤ M`
there, and suppose the Green thresholds are at most `s / 10` in `B_{10 s}(z)`. On `B_{s/4}(z)`,
`h` differs from the continuum potential `H = ∑_y Γ(|· - y|) f(y)` of its charge by
`O(M s^{-1/2})`: the charges are at distance at least `s / 5`, where `(dg)` applies. -/
theorem abs_sub_cutoffPotential_le (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    {Cg : ℝ} (hG : HasGreenAsymptotics d a Cg ω g T) (hs : 40 ≤ s) (hT : GreenScaleAt ω T z s)
    (hM0 : 0 ≤ M) (hL : ∀ x ∈ clusterBall ω z s, laplacian ω h x = 0)
    (hM : ∀ x ∈ clusterBall ω z s, |h x| ≤ M) {x : Site d} (hx : x ∈ clusterBall ω z (s / 4)) :
    |h x - cutoffPotential d a ω z s h (toEuclidean x)| ≤
      192 * d * 5 ^ d * |Cg| * 5 ^ ((d : ℝ) - 3 / 2) * M * s ^ (-(1 / 2 : ℝ)) := by
  have hs0 : 0 < s := by linarith
  have he : 2 - (d : ℝ) - 1 / 2 ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  rw [eq_sum_mul_cutoffCharge hd hg (by linarith) hL
    (clusterBall_mono z (by linarith) hx), cutoffPotential, ← sum_sub_distrib]
  have hterm : ∀ y ∈ clusterBall ω z s,
      |g x y * cutoffCharge ω z s h y -
          fundamentalSolution d a ‖toEuclidean x - toEuclidean y‖ * cutoffCharge ω z s h y| ≤
        |Cg| * (s / 5) ^ (2 - (d : ℝ) - 1 / 2) * |cutoffCharge ω z s h y| := by
    intro y _
    rw [← sub_mul, abs_mul]
    rcases eq_or_ne (cutoffCharge ω z s h y) 0 with h0 | h0
    · rw [h0, abs_zero, mul_zero, mul_zero]
    obtain ⟨hyV, hy₁, hy₂⟩ := cutoffCharge_ne_zero hs0.le hL h0
    have hxy : s / 5 ≤ dist (toEuclidean x) (toEuclidean y) := by
      have := dist_triangle (toEuclidean y) (toEuclidean x) (toEuclidean z)
      rw [dist_comm (toEuclidean y) (toEuclidean x)] at this
      linarith
    have hne : x ≠ y := by
      rintro rfl
      rw [dist_self] at hxy
      linarith
    have hTy : T y ≤ dist (toEuclidean x) (toEuclidean y) :=
      (hT y hyV (by linarith)).trans (by linarith)
    have h₁ := hG y hyV x hxV hne hTy
    rw [← dist_eq_norm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |g x y - fundamentalSolution d a (dist (toEuclidean x) (toEuclidean y))|
        ≤ Cg * dist (toEuclidean x) (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2) := h₁
      _ ≤ |Cg| * dist (toEuclidean x) (toEuclidean y) ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cg| * (s / 5) ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hxy he)
            (abs_nonneg _)
  calc |∑ y ∈ clusterBall ω z s, (g x y * cutoffCharge ω z s h y -
          fundamentalSolution d a ‖toEuclidean x - toEuclidean y‖ * cutoffCharge ω z s h y)|
      ≤ ∑ y ∈ clusterBall ω z s, |g x y * cutoffCharge ω z s h y -
          fundamentalSolution d a ‖toEuclidean x - toEuclidean y‖ * cutoffCharge ω z s h y| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ clusterBall ω z s,
          |Cg| * (s / 5) ^ (2 - (d : ℝ) - 1 / 2) * |cutoffCharge ω z s h y| := sum_le_sum hterm
    _ = |Cg| * (s / 5) ^ (2 - (d : ℝ) - 1 / 2) *
          ∑ y ∈ clusterBall ω z s, |cutoffCharge ω z s h y| := by rw [mul_sum]
    _ ≤ |Cg| * (s / 5) ^ (2 - (d : ℝ) - 1 / 2) * (192 * d * 5 ^ d * M * s ^ (d - 2)) :=
        mul_le_mul_of_nonneg_left (sum_abs_cutoffCharge_le hd hs hM0 hL hM) (by positivity)
    _ = 192 * d * 5 ^ d * |Cg| * M * ((s / 5) ^ (2 - (d : ℝ) - 1 / 2) * s ^ (d - 2)) := by ring
    _ = 192 * d * 5 ^ d * |Cg| * 5 ^ ((d : ℝ) - 3 / 2) * M * s ^ (-(1 / 2 : ℝ)) := by
        rw [div_five_rpow_mul_pow_eq hd hs0]
        ring

/-- `s / (d ω_d a (s/5)^{d-1}) · (K M s^{d-2}) = K 5^{d-1} / (d ω_d a) · M` for `d ≥ 2`. -/
private lemma div_mul_pow_eq (hd : 2 ≤ d) {s K M c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    s / (c * (s / 5) ^ (d - 1)) * (K * M * s ^ (d - 2)) = K * 5 ^ (d - 1) / c * M := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, div_pow, pow_succ s n]
  field_simp

/-- **Bound on the continuum potential.** Let `h` be harmonic on `B_s(z)` with `|h| ≤ M` there.
On `B_{s/4}(z)` the continuum potential `H = ∑_y Γ(|· - y|) f(y)` of its charge is bounded by a
constant times `M`. By neutrality `H(X) = ∑_y (Γ(|X - y|) - Γ(s/2)) f(y)`, and on the charged
annulus `Γ` changes by `O(s^{2-d})` while `‖f‖₁ = O(M s^{d-2})`. -/
theorem abs_cutoffPotential_le (hd : 2 ≤ d) (ha : 0 < a) (hs : 40 ≤ s) (hM0 : 0 ≤ M)
    (hL : ∀ x ∈ clusterBall ω z s, laplacian ω h x = 0)
    (hM : ∀ x ∈ clusterBall ω z s, |h x| ≤ M) {X : Space d}
    (hX : X ∈ ball (toEuclidean z) (s / 4)) :
    |cutoffPotential d a ω z s h X| ≤
      192 * d * 5 ^ d * 5 ^ (d - 1) / (d * unitBallVolume d * a) * M := by
  have hs0 : 0 < s := by linarith
  have hω := unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc : 0 < (d : ℝ) * unitBallVolume d * a := by positivity
  set m := s / 5 with hm
  have hm0 : 0 < m := by positivity
  have hX' : dist X (toEuclidean z) < s / 4 := mem_ball.1 hX
  -- By neutrality, subtract `Γ(s/2)` from every kernel value.
  have hH : cutoffPotential d a ω z s h X = ∑ y ∈ clusterBall ω z s,
      (fundamentalSolution d a ‖X - toEuclidean y‖ - fundamentalSolution d a (s / 2)) *
        cutoffCharge ω z s h y := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_cutoffCharge (by linarith : 4 ≤ s),
      mul_zero, sub_zero, cutoffPotential]
  have hterm : ∀ y ∈ clusterBall ω z s,
      |(fundamentalSolution d a ‖X - toEuclidean y‖ - fundamentalSolution d a (s / 2)) *
          cutoffCharge ω z s h y| ≤
        s / (d * unitBallVolume d * a * m ^ (d - 1)) * |cutoffCharge ω z s h y| := by
    intro y _
    rw [abs_mul]
    rcases eq_or_ne (cutoffCharge ω z s h y) 0 with h0 | h0
    · rw [h0, abs_zero, mul_zero, mul_zero]
    obtain ⟨hyV, hy₁, hy₂⟩ := cutoffCharge_ne_zero hs0.le hL h0
    have hlow : m ≤ ‖X - toEuclidean y‖ := by
      rw [← dist_eq_norm]
      have := dist_triangle (toEuclidean y) X (toEuclidean z)
      rw [dist_comm (toEuclidean y) X] at this
      linarith
    have hup : ‖X - toEuclidean y‖ ≤ s + 1 := by
      rw [← dist_eq_norm]
      have := dist_triangle X (toEuclidean z) (toEuclidean y)
      rw [dist_comm (toEuclidean z) (toEuclidean y)] at this
      linarith
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |fundamentalSolution d a ‖X - toEuclidean y‖ - fundamentalSolution d a (s / 2)|
        ≤ |‖X - toEuclidean y‖ - s / 2| / (d * unitBallVolume d * a * m ^ (d - 1)) :=
          abs_fundamentalSolution_sub_le hd ha hm0 hlow (by linarith)
      _ ≤ s / (d * unitBallVolume d * a * m ^ (d - 1)) := by
          gcongr
          exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [hH]
  calc |∑ y ∈ clusterBall ω z s,
        (fundamentalSolution d a ‖X - toEuclidean y‖ - fundamentalSolution d a (s / 2)) *
          cutoffCharge ω z s h y|
      ≤ ∑ y ∈ clusterBall ω z s,
          s / (d * unitBallVolume d * a * m ^ (d - 1)) * |cutoffCharge ω z s h y| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = s / (d * unitBallVolume d * a * m ^ (d - 1)) *
          ∑ y ∈ clusterBall ω z s, |cutoffCharge ω z s h y| := by rw [mul_sum]
    _ ≤ s / (d * unitBallVolume d * a * m ^ (d - 1)) * (192 * d * 5 ^ d * M * s ^ (d - 2)) :=
        mul_le_mul_of_nonneg_left (sum_abs_cutoffCharge_le hd hs hM0 hL hM) (by positivity)
    _ = 192 * d * 5 ^ d * 5 ^ (d - 1) / (d * unitBallVolume d * a) * M := by
        rw [hm, div_mul_pow_eq hd hs0 hc]

/-- **Harmonicity of the continuum potential.** If `h` is harmonic on `B_s(z)`, the continuum
potential `H = ∑_y Γ(|· - y|) f(y)` of its charge is harmonic on the ball of radius `s / 2 - 1`
about `z` in `ℝ^d`, which contains no charge. -/
theorem harmonicOnNhd_cutoffPotential (hd : 2 ≤ d) (ha : 0 < a) (hs : 0 ≤ s)
    (hL : ∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) :
    HarmonicOnNhd (cutoffPotential d a ω z s h) (ball (toEuclidean z) (s / 2 - 1)) := by
  have hout : ∀ y, cutoffCharge ω z s h y ≠ 0 → toEuclidean y ∉ ball (toEuclidean z) (s / 2 - 1) :=
    fun y hy hmem => by
      have := (cutoffCharge_ne_zero hs hL hy).2.1
      rw [mem_ball] at hmem
      linarith
  refine IsWeakHarmonicOn.harmonicOnNhd (μ := volume) isOpen_ball ?_ ?_
  · refine continuousOn_finsetSum _ fun y _ => ?_
    rcases eq_or_ne (cutoffCharge ω z s h y) 0 with h0 | h0
    · simp only [h0, mul_zero]
      exact continuousOn_const
    · intro X hX
      have hXy : ‖X - toEuclidean y‖ ≠ 0 := by
        rw [norm_ne_zero_iff, sub_ne_zero]
        rintro rfl
        exact hout y h0 hX
      have h₁ : ContinuousAt (fun X : Space d => ‖X - toEuclidean y‖) X := by fun_prop
      have h₂ : ContinuousAt (fundamentalSolution d a) ‖X - toEuclidean y‖ :=
        (contDiffAt_fundamentalSolution (n := 0) hXy).continuousAt
      exact ((ContinuousAt.comp (g := fundamentalSolution d a)
        (f := fun X : Space d => ‖X - toEuclidean y‖) h₂ h₁).mul
        continuousAt_const).continuousWithinAt
  · intro φ hφ hφc hφs
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hΔ : Continuous (Δ φ) := continuous_laplacian hφ2
    have hΔc : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
    obtain ⟨C, hC⟩ := hΔ.bounded_above_of_compact_support hΔc
    have hint : ∀ y ∈ clusterBall ω z s, Integrable (fun X =>
        fundamentalSolution d a ‖X - toEuclidean y‖ * cutoffCharge ω z s h y * Δ φ X) := by
      intro y _
      have := integrable_fundamentalSolution_mul (a := a) hd hΔ.measurable
        ⟨C, fun Y => by simpa only [Real.norm_eq_abs] using hC Y⟩ hΔc (toEuclidean y)
      refine (this.const_mul (cutoffCharge ω z s h y)).congr
        (Filter.Eventually.of_forall fun X => ?_)
      simp only
      rw [norm_sub_rev]
      ring
    simp only [cutoffPotential, sum_mul]
    rw [integral_finsetSum _ hint]
    refine sum_eq_zero fun y _ => ?_
    rcases eq_or_ne (cutoffCharge ω z s h y) 0 with h0 | h0
    · simp [h0]
    have key := integral_fundamentalSolution_sub_mul_laplacian_of_finrank_eq hd
      finrank_euclideanSpace_fin rfl ha hφ2 hφc (toEuclidean y)
    have hφy : φ (toEuclidean y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hy => hout y h0 (hφs hy)
    calc ∫ X, fundamentalSolution d a ‖X - toEuclidean y‖ * cutoffCharge ω z s h y * Δ φ X
        = ∫ X, cutoffCharge ω z s h y / a *
            (fundamentalSolution d a ‖X - toEuclidean y‖ * (a * Δ φ X)) := by
          congr 1
          ext X
          field_simp
      _ = 0 := by rw [integral_const_mul, key, hφy, neg_zero, mul_zero]

/-! ### Summary -/

/-- **Discrete harmonic functions are close to continuum harmonic functions.** There is a
constant `C`, depending only on `d`, `a` and the constant `Cg` of `(dg)`, with the following
property. Let `g` be the normalized Green function with `(dg)` beyond the thresholds `T`, let
`s ≥ 40`, suppose the thresholds are at most `s / 10` in `B_{10 s}(z)`, and let `h` be harmonic on
`V ∩ B_s(z)` with `|h| ≤ M` there. Then the charge `f = L(χ h)` is carried by the annulus
`s / 2 - 1 ≤ |y - z| < 3 s / 4 + 1` of `V`, is neutral, has `‖f‖₁ ≤ C M s^{d-2}`, represents `h` on
`B_{s/2}(z)`, and its continuum potential `H` is harmonic on the ball of radius `s / 2 - 1` about
`z`, bounded by `C M` on `B_{s/4}(z)`, and within `C M s^{-1/2}` of `h` on `V ∩ B_{s/4}(z)`. -/
theorem exists_cutoffCharge_approximation (hd : 2 ≤ d) (ha : 0 < a) (Cg : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z : Site d) (s M : ℝ) (h : Site d → ℝ), 40 ≤ s → 0 ≤ M → GreenScaleAt ω T z s →
      (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
      (∀ x ∈ clusterBall ω z s, |h x| ≤ M) →
      (∀ y, cutoffCharge ω z s h y ≠ 0 → y ∈ infiniteCluster ω ∧
        s / 2 - 1 ≤ dist (toEuclidean y) (toEuclidean z) ∧
        dist (toEuclidean y) (toEuclidean z) < 3 * s / 4 + 1) ∧
      ∑ y ∈ clusterBall ω z s, cutoffCharge ω z s h y = 0 ∧
      ∑ y ∈ clusterBall ω z s, |cutoffCharge ω z s h y| ≤ C * M * s ^ (d - 2) ∧
      (∀ x ∈ clusterBall ω z (s / 2),
        h x = ∑ y ∈ clusterBall ω z s, g x y * cutoffCharge ω z s h y) ∧
      HarmonicOnNhd (cutoffPotential d a ω z s h) (ball (toEuclidean z) (s / 2 - 1)) ∧
      (∀ X ∈ ball (toEuclidean z) (s / 4), |cutoffPotential d a ω z s h X| ≤ C * M) ∧
      ∀ x ∈ clusterBall ω z (s / 4),
        |h x - cutoffPotential d a ω z s h (toEuclidean x)| ≤ C * M * s ^ (-(1 / 2 : ℝ)) := by
  have hω := unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set C₁ : ℝ := 192 * d * 5 ^ d with hC₁
  set C₂ : ℝ := 192 * d * 5 ^ d * |Cg| * 5 ^ ((d : ℝ) - 3 / 2) with hC₂
  set C₃ : ℝ := 192 * d * 5 ^ d * 5 ^ (d - 1) / (d * unitBallVolume d * a) with hC₃
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, fun ω g T hg hG z s M h hs hM0 hT hL hM => ?_⟩
  have hs0 : 0 ≤ s := by linarith
  refine ⟨fun y hy => cutoffCharge_ne_zero hs0 hL hy, sum_cutoffCharge (by linarith), ?_,
    fun x hx => eq_sum_mul_cutoffCharge hd hg (by linarith) hL hx,
    harmonicOnNhd_cutoffPotential hd ha hs0 hL, fun X hX => ?_, fun x hx => ?_⟩
  · refine (sum_abs_cutoffCharge_le hd hs hM0 hL hM).trans ?_
    rw [← hC₁]
    gcongr
    linarith
  · refine (abs_cutoffPotential_le hd ha hs hM0 hL hM hX).trans ?_
    rw [← hC₃]
    gcongr
    linarith
  · refine (abs_sub_cutoffPotential_le hd hg hG hs hT hM0 hL hM hx).trans ?_
    have h₂ : 192 * d * 5 ^ d * |Cg| * 5 ^ ((d : ℝ) - 3 / 2) * M * s ^ (-(1 / 2 : ℝ)) =
        C₂ * M * s ^ (-(1 / 2 : ℝ)) := by rw [hC₂]
    rw [h₂]
    gcongr
    linarith

end SandpileBall
