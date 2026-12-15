import SandpilePercolationBall.Percolation.CancelFiniteKilledBallRegime
import SandpilePercolationBall.Percolation.CancelGeom

/-!
# The Green function of a cluster ball on the bonds that may be changed

Fix `RevealData` with reference `ω₀`, center `o'` and scale `D`, a symmetric Green function `g` of
`ω₀` normalized at infinity, with the asymptotics of Lemma 2.3 beyond the minimal scales `T`, and
assume that all scales `s ≥ T₀` are good at every site of the infinite cluster `V` in the box
`Q_{D² + 3 D}(o')`. Write `L = √d (D² + 3 D)`, so that the box lies in the Euclidean ball of
radius `L` about `o'`.

* For a neutral charge `f` on `S ⊆ V ∩ Q_{D²}(o')`, a point `c` and radii with
  `|o' - c| + L + 2 m ≤ r`, `r ≤ P m`, `P ≤ r^{1/10}`, and `‖f‖₁`, `L`, `T₀ ≤ P`, on
  `D_r = V ∩ B_r(c)` and for all bonds `p`, `q` that may be changed:
  `|D_p G_{D_r} f - D_p G f| + |K^{D_r}_pq - K_pq| ≤ r^{-1/3}` for `r ≥ R₀`
  (`RevealData.exists_killed_bounds`). The minimal scales `T(y)`, `y ∈ S`, are at most `T₀ / 10`.
* At a bond `q` that may be changed, whose endpoints are joined by an open path of at most `B`
  bonds avoiding it, `|D_q G f| ≤ B ‖f‖₁` (`RevealData.abs_bondDiff_sum_mul_le_of_unrevealed`).
* The lower endpoints of the bonds that may be changed lie at mutual distance at most
  `Diam = 2 √d D²`, so the mesh kernel `(d₀ ∨ |x_p - x_q|)^{-d}` is at least `Diam^{-d}` as soon as
  `d₀ ≤ Diam` (`RevealData.inv_pow_le_meshKernel`).
-/

namespace SandpileBall

variable {d : ℕ}

/-- **Drops and kernels of the Green function of a cluster ball.** There are `R₀ ≥ 1` and `T₁ ≥ 2`,
depending only on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be a
symmetric Green function of the reference, normalized at infinity, with the asymptotics of
Lemma 2.3 beyond the minimal scales `T`, such that all scales `s ≥ T₀ ≥ T₁` are good at every site
of `V ∩ Q_{D² + 3 D}(o')`. Let `f` be a neutral charge vanishing off `S ⊆ V ∩ Q_{D²}(o')`, and let
`L = √d (D² + 3 D)`. If `|o' - c| + L + 2 m ≤ r`, `r ≥ R₀`, `P ≤ r^{1/10}`, `r ≤ P m` and `‖f‖₁`,
`L`, `T₀ ≤ P`, then for all bonds `p`, `q` that may be changed, on `D_r = V ∩ B_r(c)`:
`|D_p G_{D_r} f - D_p ∑_y g(·, y) f(y)| + |K^{D_r}_pq - K_pq| ≤ r^{-1/3}`. -/
theorem RevealData.exists_killed_bounds (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ R₀ T₁ : ℝ, 1 ≤ R₀ ∧ 2 ≤ T₁ ∧ ∀ (rd : RevealData d) (g : Site d → Site d → ℝ)
      (Tg : Site d → ℝ) (T₀ : ℝ),
      IsNormalizedGreenFunction d a rd.ω₀ g → HasGreenAsymptotics d a Cg rd.ω₀ g Tg →
      (∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x) →
      T₁ ≤ T₀ →
      (∀ z ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D), z ∈ infiniteCluster rd.ω₀ →
        ∀ s ≥ T₀, IsGoodScale rd.ω₀ θ C₀ Tg z s) →
      ∀ (c : Space d) (r m P : ℝ) (S : Finset (Site d)) (f : Site d → ℝ),
      (∀ y ∈ S, y ∈ infiniteCluster rd.ω₀ ∧ y ∈ latticeCube rd.o' (rd.D ^ 2)) →
      (∀ y, y ∉ S → f y = 0) → ∑ y ∈ S, f y = 0 →
      dist (toEuclidean rd.o') c + √(d : ℝ) * ((rd.D : ℝ) ^ 2 + 3 * rd.D) + 2 * m ≤ r →
      R₀ ≤ r → P ≤ r ^ ((1 : ℝ) / 10) → r ≤ P * m →
      ∑ y ∈ S, |f y| ≤ P → √(d : ℝ) * ((rd.D : ℝ) ^ 2 + 3 * rd.D) ≤ P → T₀ ≤ P →
      ∀ p q : rd.unrevealed,
      |bondDiff (killedPotential rd.ω₀ (clusterBallAt rd.ω₀ c r) f) p -
          bondDiff (fun x => ∑ y ∈ S, g x y * f y) p| +
        |killedKernel rd.ω₀ (clusterBallAt rd.ω₀ c r) p q - mixedKernel g p q| ≤
          r ^ (-(1 : ℝ) / 3) := by
  obtain ⟨R₀, T₁, hR₀, hT₁, key⟩ := exists_abs_killedAt_sub_add_le_rpow hd ha hθ C₀ Cg
  refine ⟨R₀, T₁, hR₀, hT₁, ?_⟩
  intro rd g Tg T₀ hg hG hsymm hT₀ hgood c r m P S f hS hf hneutral hr hR₀r hP hrm hfP hLP hTP
    p q
  set L := √(d : ℝ) * ((rd.D : ℝ) ^ 2 + 3 * rd.D) with hL_def
  have hL : 0 ≤ L := by positivity
  have hbox : ∀ z ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D),
      dist (toEuclidean z) (toEuclidean rd.o') ≤ L := by
    intro z hz
    refine (dist_toEuclidean_le_of_mem_latticeCube hz).trans_eq ?_
    rw [hL_def]
    push_cast
    ring
  have hT₀0 : 0 < T₀ := by linarith
  have hm0 : 0 ≤ m := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ P) h.le
    linarith
  have hbond : ∀ b : rd.unrevealed, dist (toEuclidean (b : Bond d).1) c + 2 * m ≤ r := by
    intro b
    have h₁ := hbox _ (rd.mem_box_of_mem_unrevealed b)
    have h₂ := dist_triangle (toEuclidean (b : Bond d).1) (toEuclidean rd.o') c
    linarith
  have hSbox : ∀ y ∈ S, y ∈ latticeCube rd.o' (rd.D ^ 2 + 3 * rd.D) := fun y hy =>
    latticeCube_mono (by omega) (hS y hy).2
  obtain ⟨hp₁, hp₂⟩ := rd.mem_infiniteCluster_of_mem_unrevealed p
  obtain ⟨hq₁, hq₂⟩ := rd.mem_infiniteCluster_of_mem_unrevealed q
  refine key rd.ω₀ g Tg hg hG hsymm p q T₀ hT₀
    (hgood _ (rd.mem_box_of_mem_unrevealed p) hp₁) (hgood _ (rd.mem_box_of_mem_unrevealed q) hq₁)
    hp₁ hp₂ hq₁ hq₂ c rd.o' r L m P S f (fun y hy => (hS y hy).1) hf hneutral
    (fun y hy => hbox y (hSbox y hy)) hL (by linarith) (hbond p) (hbond q) hR₀r hP hrm hfP hLP
    hTP (fun y hy => ?_)
  have h := threshold_le_of_forall_isGoodScale (hgood y (hSbox y hy) (hS y hy).1) (hS y hy).1
  rw [dist_self, max_eq_left hT₀0.le] at h
  linarith

/-- **A bound on the drops at a bond that may be changed.** For `d ≥ 2`, `a > 0`, a charge `f` and
a finite set `S ⊆ V`, at every bond `q` that may be changed:
`|D_q ∑_{y ∈ S} g(·, y) f(y)| ≤ B ∑_{y ∈ S} |f y|`, where `B` bounds the length of the path around
`q`. -/
theorem RevealData.abs_bondDiff_sum_mul_le_of_unrevealed (rd : RevealData d) (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a rd.ω₀ g) {S : Finset (Site d)}
    (hS : ∀ y ∈ S, y ∈ infiniteCluster rd.ω₀) (f : Site d → ℝ) (q : rd.unrevealed) :
    |bondDiff (fun x => ∑ y ∈ S, g x y * f y) q| ≤ (rd.B : ℝ) * ∑ y ∈ S, |f y| := by
  obtain ⟨w, -, hw⟩ := rd.exists_bypass_of_mem_unrevealed q.2
  have key := hg.sum_abs_bondDiff_sum_mul_le hd ha w (rd.mem_infiniteCluster_of_mem_unrevealed q).1
    hw {()} (fun _ => S) (fun _ _ y hy => hS y hy) (fun _ => f)
  simpa only [Finset.sum_singleton] using key

/-- **The mesh kernel from below.** If `d₀ = ⌈D^{0.04}⌉` is at most `Diam = 2 √d D²`, then
`(d₀ ∨ |x_p - x_q|)^{-d} ≥ Diam^{-d}` for all bonds `p`, `q` that may be changed. -/
theorem RevealData.inv_pow_le_meshKernel (rd : RevealData d)
    (hd₀D : (meshSpacing rd.D : ℝ) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) (p q : rd.unrevealed) :
    ((2 * √(d : ℝ) * (rd.D : ℝ) ^ 2) ^ d)⁻¹ ≤
      meshKernel rd.unrevealedPos (meshSpacing rd.D) d p q := by
  rcases Nat.eq_zero_or_pos rd.D with hD | hD
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · simp only [meshKernel, hd, pow_zero, le_refl]
    · have h0 : 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2 = 0 := by
        rw [hD, Nat.cast_zero]
        ring
      rw [h0, zero_pow hd.ne', inv_zero]
      exact meshKernel_nonneg (Nat.cast_nonneg _) p q
  · have hd₀ : (0 : ℝ) < meshSpacing rd.D :=
      Nat.cast_pos.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hD) _))
    have hM : 0 < max (meshSpacing rd.D : ℝ) (dist (rd.unrevealedPos p) (rd.unrevealedPos q)) :=
      lt_max_of_lt_left hd₀
    have hle : max (meshSpacing rd.D : ℝ) (dist (rd.unrevealedPos p) (rd.unrevealedPos q)) ≤
        2 * √(d : ℝ) * (rd.D : ℝ) ^ 2 :=
      max_le hd₀D (rd.dist_le_of_mem_unrevealed p.2 q.2)
    exact inv_anti₀ (pow_pos hM d) (pow_le_pow_left₀ hM.le hle d)

end SandpileBall
