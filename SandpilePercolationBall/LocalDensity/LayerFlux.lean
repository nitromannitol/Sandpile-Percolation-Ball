import SandpilePercolationBall.Green.Shells
import SandpilePercolationBall.Green.Symmetry
import SandpilePercolationBall.LocalDensity.Interface

/-!
# A failing layer has small exterior flux

Let `V = infiniteCluster ω`, `L = laplacian ω`, and let `u` satisfy `L u = f` on `V` and tend to
zero at infinity along `V`, for a charge `f` vanishing on `V` outside the cube `Q_r(z)`. Write
`M(t) = sup_{V ∖ Q_t(z)} |u|` (`exteriorSup`). For radii `r < b`, the layer between them *fails*
when `M(b) < δ M(r)`, with `0 ≤ δ ≤ 1/2` (in the application `δ = D^{-J}`).

Let `w` be the killed solution on `V ∩ Q_b(z)`: `w` vanishes off `V ∩ Q_b(z)` and `L w = f` on
`V ∩ Q_b(z)` (`killedPotential ω (cubeSites ω z b) f`). Solving `L w = f` with zero exterior
values on all sites of `Q_b(z)` connected to its exterior gives `w` on `V` and zero on the other
components, since `f` is carried by `V`; on the whole lattice it is the function considered here.
Put `A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|` (`annulusMax`). The exterior Laplacian of `w` is its
Laplacian at the sites outside `Q_b(z)`; it vanishes outside the exit set of `V ∩ Q_b(z)`.

* `|w - u| ≤ M(b)` on `V`: on `V ∩ Q_b(z)` the difference is harmonic with exterior values those
  of `-u`, which are at most `M(b)` in absolute value, and on `V ∖ Q_b(z)` it equals `-u`.
* Hence `|L w| = |L (w - u)| ≤ 4 d M(b)` at the sites of `V` outside `Q_b(z)`, where `L u = 0`.
* `M(r)` is attained on the shell `S_{r+1}(z)`, which lies in the annulus, so
  `A ≥ M(r) - M(b) > 0`.
* From `M(b) < δ M(r) ≤ δ (A + M(b))` and `δ ≤ 1/2`, `M(b) ≤ 2 δ A`, so the exterior Laplacian
  of `w` is at most `8 d δ A`.

## Main definitions

* `annulusSites ω z r b`: the sites of `V` in `Q_b(z) ∖ Q_r(z)`.
* `annulusMax ω z r b w`: `A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|`.

## Main statements

* `abs_laplacian_apply_le`: `|L φ x| ≤ 2 d K` when `φ` varies by at most `K` along the open bonds
  at `x`.
* `abs_killedPotential_cubeSites_sub_le`: `|w - u| ≤ M(b)` on `V`.
* `abs_laplacian_killedPotential_cubeSites_le`: `|L w| ≤ 4 d M(b)` outside `Q_b(z)`.
* `flux_small_of_fail`, `flux_small_of_fail_pow`: a failing layer gives `A ≥ M(r) - M(b) > 0`
  and `|L w| ≤ 8 d δ A` outside `Q_b(z)`, for `δ ≤ 1/2` and for `δ = D^{-J}`.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-- If `φ` varies by at most `K` along the open bonds at `x`, then `|L φ x| ≤ 2 d K`. -/
theorem abs_laplacian_apply_le {φ : Site d → ℝ} {x : Site d} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y, OpenAdj ω x y → |φ x - φ y| ≤ K) : |laplacian ω φ x| ≤ 2 * d * K := by
  have hterm : ∀ i : Fin d, |(if ω (x, i) then φ x - φ (x + unitVec i) else 0) +
      (if ω (x - unitVec i, i) then φ x - φ (x - unitVec i) else 0)| ≤ 2 * K := by
    intro i
    refine (abs_add_le _ _).trans ?_
    have h₁ : |(if ω (x, i) then φ x - φ (x + unitVec i) else 0)| ≤ K := by
      split_ifs with hb
      · exact h _ (openAdj_add_unitVec hb)
      · simpa using hK
    have h₂ : |(if ω (x - unitVec i, i) then φ x - φ (x - unitVec i) else 0)| ≤ K := by
      split_ifs with hb
      · exact h _ (openAdj_sub_unitVec hb)
      · simpa using hK
    linarith
  unfold laplacian
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-! ### Annuli -/

section Annulus

variable {x z : Site d} {r b : ℕ}

open Classical in
/-- The sites of the infinite cluster in the annulus `Q_b(z) ∖ Q_r(z)`. -/
noncomputable def annulusSites (ω : Config d) (z : Site d) (r b : ℕ) : Finset (Site d) :=
  (cubeSites ω z b).filter fun x => x ∉ latticeCube z r

theorem mem_annulusSites :
    x ∈ annulusSites ω z r b ↔ x ∈ cubeSites ω z b ∧ x ∉ latticeCube z r := by
  classical
  simp only [annulusSites, Finset.mem_filter]

/-- `A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|`, the maximum of `|w|` over the sites of the infinite
cluster in the annulus `Q_b(z) ∖ Q_r(z)`, and `0` if there is no such site. -/
noncomputable def annulusMax (ω : Config d) (z : Site d) (r b : ℕ) (w : Site d → ℝ) : ℝ :=
  ⨆ x : annulusSites ω z r b, |w x|

theorem abs_le_annulusMax {w : Site d → ℝ} (hx : x ∈ annulusSites ω z r b) :
    |w x| ≤ annulusMax ω z r b w :=
  le_ciSup (f := fun x : annulusSites ω z r b => |w x|) (Set.finite_range _).bddAbove ⟨x, hx⟩

/-- For `r < b`, the shell `S_{r+1}(z)` lies in the annulus `Q_b(z) ∖ Q_r(z)`. -/
theorem mem_annulusSites_of_mem_shellSites_succ (hrb : r < b)
    (hx : x ∈ shellSites ω z (r + 1)) : x ∈ annulusSites ω z r b :=
  mem_annulusSites.2 ⟨mem_cubeSites.2 ⟨latticeCube_mono hrb (mem_latticeCube_of_mem_shellSites hx),
    coe_shellSites_subset ω z (r + 1) hx⟩, notMem_latticeCube_of_mem_shellSites_succ hx⟩

end Annulus

/-! ### The killed solution on a cube -/

section Killed

variable {f u : Site d → ℝ} {z : Site d} {b : ℕ}

/-- **Comparison with the killed solution.** Let `L u = f` on `V ∩ Q_b(z)`, with `u → 0` at
infinity along the infinite cluster, and let `w` be the killed solution of `L w = f` on
`V ∩ Q_b(z)`. Then `|w - u| ≤ M(b)` on the infinite cluster. -/
theorem abs_killedPotential_cubeSites_sub_le (hu : ∀ x ∈ cubeSites ω z b, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {x : Site d}
    (hx : x ∈ infiniteCluster ω) :
    |killedPotential ω (cubeSites ω z b) f x - u x| ≤ exteriorSup ω z b u := by
  have hD := coe_cubeSites_subset ω z b
  -- A site of the infinite cluster off `V ∩ Q_b(z)` lies outside `Q_b(z)`.
  have hout : ∀ y ∈ infiniteCluster ω, y ∉ cubeSites ω z b → y ∉ latticeCube z b :=
    fun y hy hyD hyt => hyD (mem_cubeSites.2 ⟨hyt, hy⟩)
  by_cases hxD : x ∈ cubeSites ω z b
  · rw [abs_sub_comm]
    refine abs_sub_killedPotential_le hD hu (fun y hy => ?_) hxD
    have hyV := coe_exitSet_subset_infiniteCluster hD hy
    exact abs_le_exteriorSup hu0 hyV (hout y hyV (notMem_of_mem_exitSet hy))
  · rw [killedPotential_eq_zero_of_notMem f hxD, zero_sub, abs_neg]
    exact abs_le_exteriorSup hu0 hx (hout x hx hxD)

/-- **The exterior Laplacian of the killed solution.** Let `L u = f` on the infinite cluster,
with `u → 0` at infinity along it and `f` vanishing on the infinite cluster outside `Q_b(z)`, and
let `w` be the killed solution of `L w = f` on `V ∩ Q_b(z)`. Then `|L w| ≤ 4 d M(b)` at every
site outside `Q_b(z)`. -/
theorem abs_laplacian_killedPotential_cubeSites_le
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z b → f x = 0) {x : Site d}
    (hxt : x ∉ latticeCube z b) :
    |laplacian ω (killedPotential ω (cubeSites ω z b) f) x| ≤ 4 * d * exteriorSup ω z b u := by
  set w := killedPotential ω (cubeSites ω z b) f with hw
  have hM0 := exteriorSup_nonneg ω z b u
  by_cases hxV : x ∈ infiniteCluster ω
  · have hclose : ∀ y ∈ infiniteCluster ω, |w y - u y| ≤ exteriorSup ω z b u :=
      fun y hy => abs_killedPotential_cubeSites_sub_le (fun y hy => hu y (mem_cubeSites.1 hy).2)
        hu0 hy
    have hsplit : laplacian ω w x = laplacian ω (fun y => w y - u y) x := by
      rw [laplacian_sub_apply, hu x hxV, hf x hxV hxt, sub_zero]
    rw [hsplit]
    have := abs_laplacian_apply_le (ω := ω) (φ := fun y => w y - u y) (x := x)
      (by linarith : 0 ≤ 2 * exteriorSup ω z b u) fun y hxy => by
        refine (abs_sub _ _).trans ?_
        linarith [hclose x hxV, hclose y (mem_infiniteCluster_of_openAdj hxV hxy)]
    linarith
  · -- Off the infinite cluster, `w` vanishes at `x` and at its open neighbours.
    have hD := coe_cubeSites_subset ω z b
    have hzero : ∀ y ∉ infiniteCluster ω, w y = 0 := fun y hy =>
      killedPotential_eq_zero_of_notMem f fun hyD => hy (hD hyD)
    rw [laplacian_congr (g := fun _ => (0 : ℝ)) (hzero x hxV) fun y hxy =>
      hzero y fun hyV => hxV (mem_infiniteCluster_of_openAdj hyV hxy.symm), laplacian_const,
      abs_zero]
    positivity

end Killed

/-! ### A failing layer -/

/-- **A failing layer gives small exterior flux.** Let `L u = f` on the infinite cluster, with
`u → 0` at infinity along it and `f` vanishing on the infinite cluster outside `Q_r(z)`. Let
`r < b`, `0 ≤ δ ≤ 1/2`, and assume that the layer fails: `M(b) < δ M(r)`, where
`M(t) = sup_{V ∖ Q_t(z)} |u|`. Let `w` be the killed solution of `L w = f` on `V ∩ Q_b(z)` and
`A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|`. Then
* `|w - u| ≤ M(b)` on the infinite cluster;
* `A ≥ M(r) - M(b)` and `A > 0`;
* the exterior Laplacian of `w` is small: `|L w| ≤ 8 d δ A` at every site outside `Q_b(z)`. -/
theorem flux_small_of_fail {f u : Site d → ℝ} {z : Site d} {r b : ℕ} {δ : ℝ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z r → f x = 0) (hrb : r < b)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hfail : exteriorSup ω z b u < δ * exteriorSup ω z r u) :
    (∀ x ∈ infiniteCluster ω,
        |killedPotential ω (cubeSites ω z b) f x - u x| ≤ exteriorSup ω z b u) ∧
      exteriorSup ω z r u - exteriorSup ω z b u ≤
        annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) ∧
      0 < annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) ∧
      ∀ x, x ∉ latticeCube z b →
        |laplacian ω (killedPotential ω (cubeSites ω z b) f) x| ≤
          8 * d * δ * annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) := by
  set w := killedPotential ω (cubeSites ω z b) f with hw
  set Mb := exteriorSup ω z b u with hMb
  set Mr := exteriorSup ω z r u with hMr
  set A := annulusMax ω z r b w with hA
  have hMb0 : 0 ≤ Mb := exteriorSup_nonneg ω z b u
  have hMrpos : 0 < Mr := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ₀ h]
  have hclose : ∀ x ∈ infiniteCluster ω, |w x - u x| ≤ Mb :=
    fun x hx => abs_killedPotential_cubeSites_sub_le (fun y hy => hu y (mem_cubeSites.1 hy).2)
      hu0 hx
  -- `M(r)` is attained on the shell `S_{r+1}(z)`, inside the annulus.
  have hharm : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z (r + 1) → laplacian ω u x = 0 :=
    fun x hx hxt => by
      rw [hu x hx, hf x hx fun hxr => hxt (latticeCube_mono (Nat.le_succ r) hxr)]
  obtain ⟨x₀, hx₀, hMx₀⟩ := exists_mem_shellSites_succ_exteriorSup_le hharm hu0 hMrpos
  have hx₀A := mem_annulusSites_of_mem_shellSites_succ hrb hx₀
  have hwx₀ : Mr - Mb ≤ |w x₀| := by
    have h₁ := abs_sub_abs_le_abs_sub (u x₀) (w x₀)
    rw [abs_sub_comm] at h₁
    linarith [hclose x₀ (coe_shellSites_subset ω z (r + 1) hx₀)]
  have hAx₀ : |w x₀| ≤ A := abs_le_annulusMax hx₀A
  have hδMr : δ * Mr ≤ 1 / 2 * Mr := mul_le_mul_of_nonneg_right hδ hMrpos.le
  have hApos : 0 < A := by linarith
  -- `M(b) ≤ 2 δ A`.
  have hMbA : Mb ≤ 2 * δ * A := by
    have h₁ : δ * Mr ≤ δ * (A + Mb) := mul_le_mul_of_nonneg_left (by linarith) hδ₀
    have h₂ : δ * Mb ≤ 1 / 2 * Mb := mul_le_mul_of_nonneg_right hδ hMb0
    rw [mul_add] at h₁
    linarith
  refine ⟨hclose, by linarith, hApos, fun x hxt => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have := abs_laplacian_killedPotential_cubeSites_le hu hu0
    (fun x hx hxb => hf x hx fun hxr => hxb (latticeCube_mono hrb.le hxr)) hxt
  have h4 : 4 * (d : ℝ) * Mb ≤ 4 * d * (2 * δ * A) :=
    mul_le_mul_of_nonneg_left hMbA (by positivity)
  linarith

/-- **A failing layer gives small exterior flux, at scale `D`.** The case `δ = D^{-J}` of
`flux_small_of_fail`, for `D ≥ 2` and `J ≥ 1`: if `M(b) < D^{-J} M(r)`, then `|w - u| ≤ M(b)` on
the infinite cluster, `A ≥ M(r) - M(b)`, `A > 0`, and `|L w| ≤ 8 d D^{-J} A` outside `Q_b(z)`. -/
theorem flux_small_of_fail_pow {f u : Site d → ℝ} {z : Site d} {r b : ℕ} {D : ℝ} {J : ℕ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z r → f x = 0) (hrb : r < b) (hD : 2 ≤ D)
    (hJ : 1 ≤ J) (hfail : exteriorSup ω z b u < (D ^ J)⁻¹ * exteriorSup ω z r u) :
    (∀ x ∈ infiniteCluster ω,
        |killedPotential ω (cubeSites ω z b) f x - u x| ≤ exteriorSup ω z b u) ∧
      exteriorSup ω z r u - exteriorSup ω z b u ≤
        annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) ∧
      0 < annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) ∧
      ∀ x, x ∉ latticeCube z b →
        |laplacian ω (killedPotential ω (cubeSites ω z b) f) x| ≤
          8 * d * (D ^ J)⁻¹ * annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) := by
  have hDJ : 2 ≤ D ^ J := hD.trans (le_self_pow₀ (by linarith) (by omega))
  refine flux_small_of_fail hu hu0 hf hrb (inv_nonneg.2 (by positivity)) ?_ hfail
  rw [one_div]
  exact inv_anti₀ (by norm_num) hDJ

end SandpileBall
