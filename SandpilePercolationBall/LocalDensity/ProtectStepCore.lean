import SandpilePercolationBall.LocalDensity.ProtectStepWalk
import SandpilePercolationBall.LocalDensity.CutIdentityPoly
import SandpilePercolationBall.LocalDensity.MassMomentProofNumeric
import SandpilePercolationBall.LocalDensity.ProtectMoment
import SandpilePercolationBall.Percolation.CancelRegularEvent

/-!
# The conditional bound of the induction step of (protect)

Section 6, the induction step of (protect), the deterministic part. Fix `D` large, a centre `o'`
and a configuration `ω` in the regularity event `cancelReg` at scale `D` about `o'`, with the
normalized Green function `g` set to zero off the infinite cluster `V`. Let `f` be a neutral
integer charge carried by a finite set `S ⊆ V`, which agrees on `Q_{2D}(o')` with a neutral
charge `f_in` carried by `S ∩ Q_{D/4}(o')`, whose moment `β(f_in) = ∑ f_in(y) Φ(y)_i` against the
chosen coordinate lift `Φ` has absolute value at least `L > 0`. Then:

* the cut identity at radius `D` about `o'` (with the polylogarithmic lift drops and the band
  connectivity of the regularity) gives an open bond of `V` in the band of sup radii
  `D ± ⌊D / 8⌋` about `o'` across which the potential `u = ∑_{y ∈ S} g(·, y) f(y)` drops by at
  least `L / D^{2d+1}`;
* the doubling search, with `∑ |f| ≤ M` and `M D^{2d+1} ≤ 2^K L`, stops at a site `w` within
  `D / 8` of the band, and the reveal of `Q_{D^{0.84}}(w)` carries the display `(signal)` at a
  level `W > L / (2 D^{2d+1})` (the charge vanishes near `w`, which is at distance at least
  `D / 2` from `Q_{D/4}(o')` and inside `Q_{2D}(o')`);
* `(sinc)` with `b ≤ (log D)^{1.9}` and `θ' · 4 D^{2d+1} e^b ≤ L` bounds the conditional
  probability given the reveal about `w` that `|β(f)| ≤ θ'` by
  `(π² / 2) (D^{100 d} e^{-b} + e^{-D^{0.1}})`.

## Main statements

* `eventually_exists_protect_revealAverage_le`: the conditional bound for some position `w`.
-/

open Filter Real

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- For `D > 0`, a site within sup distance `⌊D / 8⌋` of the band of sup radii `D ± ⌊D / 8⌋`
about `o'` lies outside `Q_{D/4}(o')`. -/
theorem notMem_latticeCube_of_mem_cutBand {o' x z : Site d} {D R : ℕ} (hD : 0 < D)
    (hx : x ∈ cutBand o' D (D / 8)) (hR : R ≤ D / 8) (hz : z ∈ latticeCube x R) :
    z ∉ latticeCube o' (D / 4) := by
  intro h
  obtain ⟨-, i, hi⟩ := hx
  have h₁ := h i
  have h₂ := hz i
  have hR' : (R : ℤ) ≤ ((D / 8 : ℕ) : ℤ) := by exact_mod_cast hR
  rw [abs_le] at h₁ h₂
  rw [le_abs] at hi
  omega

/-- A site within sup distance `2 ⌊D / 8⌋` of the band of sup radii `D ± ⌊D / 8⌋` about `o'` lies
in `Q_{2D}(o')`. -/
theorem mem_latticeCube_two_mul_of_mem_cutBand {o' x z : Site d} {D R : ℕ}
    (hx : x ∈ cutBand o' D (D / 8)) (hR : R ≤ 2 * (D / 8)) (hz : z ∈ latticeCube x R) :
    z ∈ latticeCube o' (2 * D) :=
  latticeCube_mono (by omega) (latticeCube_subset_latticeCube_add hx.1 hz)

/-- The comparison of the levels: if `θ' · 4 X e^b ≤ L` and `L / X < 2 W` with `X, e^b > 0`, then
`θ' ≤ W / (2 e^b)`. -/
theorem le_div_two_mul_of_mul_le {θ' L W X E : ℝ} (hX : 0 < X) (hE : 0 < E)
    (h₁ : θ' * (4 * X * E) ≤ L) (h₂ : L / X < 2 * W) : θ' ≤ W / (2 * E) := by
  rw [le_div_iff₀ (by positivity)]
  rw [div_lt_iff₀ hX] at h₂
  have h₃ : θ' * (2 * E) * (2 * X) < W * (2 * X) := by nlinarith
  exact (lt_of_mul_lt_mul_right h₃ (by positivity)).le

/-- **The conditional bound of the induction step of (protect).** Let `d ≥ 2`, `0 < p < 1`,
`a > 0`, `θ(p) > 0`, `K ≥ 1`, and let the regularity events `cancelReg` of the cancellation
estimate (first coordinate direction, exponent `K`, bypass length `B`) satisfy the regularity
input. For all large `D` the following holds. Let `ω` lie in the regularity event at scale `D`
about `o'`, have a coordinate lift at the origin, and let every configuration obtained by
overwriting finitely many bonds of `ω` have one. Let `f` be a neutral integer charge carried by
`S ⊆ V`, agreeing on `Q_{2D}(o')` with a neutral charge `f_in` carried by `S ∩ Q_{D/4}(o')`, with
`∑_{y ∈ S} |f y| ≤ M`. Let `L > 0`, `b ≤ (log D)^{1.9}`, `θ' · 4 D^{2d+1} e^b ≤ L`,
`M D^{2d+1} ≤ 2^K' L` and `(⌈D^{0.84}⌉ + B + 1)(K' + 1) ≤ D / 8`, and assume that the moment
of `f_in` against the chosen coordinate lift has absolute value at least `L`. If `T` is a set of
configurations on which the moment of `f` against the chosen coordinate lift has absolute value at
most `θ'`, then for some site `w ∈ Q_{2D}(o')` the conditional probability of `T` given the
reveal of `Q_{⌈D^{0.84}⌉}(w)` is at most `(π² / 2) (D^{100 d} e^{-b} + e^{-D^{0.1}})`. -/
theorem eventually_exists_protect_revealAverage_le (hd : 2 ≤ d) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {a Cg : ℝ} (ha : 0 < a)
    (hθ : 0 < percolationProbability d p) {M : Site d → Config d → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (sd : SupplyData d) (B : ℕ)
    (hReg : RegularityInput d p (cancelReg p a Cg M K sd ⟨0, zero_lt_two.trans_le hd⟩ B))
    (i : Fin d) :
    ∀ᶠ D : ℕ in atTop, ∀ (o' : Site d) (ω : Config d),
      ω ∈ cancelReg p a Cg M K sd ⟨0, zero_lt_two.trans_le hd⟩ B D o' →
      (∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) →
      (∀ (S' : Finset (Bond d)) (x : S' → Bool),
        ∃ Φ : Site d → Space d, IsCoordinateLift (overwrite ω S' x) 0 Φ) →
      ∀ (S : Finset (Site d)) (f f_in : Site d → ℤ), (S : Set (Site d)) ⊆ infiniteCluster ω →
      (∀ x, x ∉ S → f x = 0) → ∑ x ∈ S, f x = 0 →
      (∀ x, x ∉ S → f_in x = 0) → ∑ x ∈ S, f_in x = 0 →
      (∀ x, x ∉ latticeCube o' (D / 4) → f_in x = 0) →
      (∀ x ∈ latticeCube o' (2 * D), f x = f_in x) →
      ∀ (L θ' b Mx : ℝ) (K' : ℕ), 0 < L →
      θ' * (4 * (D : ℝ) ^ (2 * d + 1) * Real.exp b) ≤ L → b ≤ Real.log D ^ (1.9 : ℝ) →
      ∑ x ∈ S, |(f x : ℝ)| ≤ Mx → Mx * (D : ℝ) ^ (2 * d + 1) ≤ 2 ^ K' * L →
      (⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1) * (K' + 1) ≤ D / 8 →
      L ≤ |∑ x ∈ S, (f_in x : ℝ) * chosenLift ω x i| →
      ∀ T : Set (Config d), (∀ ω' ∈ T, |∑ y ∈ S, (f y : ℝ) * chosenLift ω' y i| ≤ θ') →
      ∃ w ∈ siteCubeAt o' (2 * D),
        revealAverage p (revealBits (siteCubeAt w ⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊) D B ω)
            (T.indicator 1) ω ≤
          π ^ 2 / 2 * ((D : ℝ) ^ (100 * d) * Real.exp (-b) +
            Real.exp (-(D : ℝ) ^ (0.1 : ℝ))) := by
  have hd0 : 0 < d := zero_lt_two.trans_le hd
  have hd1 : 1 ≤ d := hd0
  have hCP : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨D₀, hsinc⟩ := sinc_bound hd hp₀ hp₁ ha hθ hCP sd B
  obtain ⟨C, k, hdrop⟩ := hReg.lift_drop
  obtain ⟨D₂, hcut⟩ := exists_div_pow_le_abs_sub_cubeSites (d := d) C k
  filter_upwards [eventually_ge_atTop D₀, eventually_ge_atTop D₂, hdrop, hReg.band,
    eventually_massMoment_numeric d (B + 1) hd0 hCP] with D hD₀ hD₂ hdropD hbandD hnum
  intro o' ω hω hlift₀ hlift S f f_in hSV hfS hfsum hinS hinsum hin hff L θ' b Mx K' hL hθL hb
    hMx hMK hroom hmom T hT
  obtain ⟨hD2, -, hPB, -⟩ := hnum
  have hPD : 4 * ((B : ℝ) + 1) ≤ polylogThreshold K D := by
    have := hPB
    push_cast at this
    exact this
  set ρ' := ⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ with hρ'
  set R := (ρ' + B + 1) * (K' + 1) with hR_def
  have hρR : ρ' ≤ R := le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos K'))
  -- the Green function vanishing off the infinite cluster and the chosen lift
  obtain ⟨g₀, hg₀⟩ := ((isCancelRegular_of_mem_cancelReg hω).band fun _ => 1).green.1
  set g := clusterGreen ω g₀ with hg_def
  have hg : IsNormalizedGreenFunction d a ω g := hg₀.clusterGreen
  have hg0 : ∀ x y, x ∉ infiniteCluster ω → g x y = 0 :=
    fun x y hx => clusterGreen_of_notMem g₀ hx y
  have hΦ := isCoordinateLift_chosenLift hlift₀
  -- the cut identity at radius `D` about `o'`
  set Q := cutBand o' D (D / 8) with hQ_def
  set F : Site d → ℝ := fun x => (f x : ℝ) with hF_def
  set u : Site d → ℝ := fun z => ∑ y ∈ S, g z y * F y with hu_def
  have hQ : Q ⊆ latticeCube o' (2 * D) := fun x hx => latticeCube_mono (by omega) hx.1
  obtain ⟨x₀, hx₀V, hx₀Q, hreach⟩ :=
    hbandD o' ω hω o' (center_mem_latticeCube o' _) D le_rfl (by omega)
  have hlap : ∀ x ∈ cubeSites ω o' D, laplacian ω u x = F x := fun x hx => by
    rw [hg.laplacian_sum_mul hSV F (mem_cubeSites.1 hx).2]
    split_ifs with hxS
    · rfl
    · simp only [hF_def, hfS x hxS, Int.cast_zero]
  have hφ : ∀ x ∈ cubeSites ω o' D, laplacian ω (fun y => chosenLift ω y i) x = 0 :=
    fun x hx => by
      rw [← laplacian_apply_coord, hΦ.laplacian_eq_zero x (mem_cubeSites.1 hx).2]
      rfl
  have hsumeq : ∀ G : Site d → ℝ,
      ∑ x ∈ cubeSites ω o' D, F x * G x = ∑ x ∈ S, (f_in x : ℝ) * G x := by
    intro G
    have h₁ : ∑ x ∈ cubeSites ω o' D, F x * G x =
        ∑ x ∈ cubeSites ω o' D, (f_in x : ℝ) * G x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      change ((f x : ℤ) : ℝ) * G x = (f_in x : ℝ) * G x
      rw [hff x (latticeCube_mono (by omega) (mem_cubeSites.1 hx).1)]
    rw [h₁]
    refine sum_eq_sum_of_eq_zero_of_notMem (fun x hx => ?_) (fun x hx => ?_)
    · by_cases hxS : x ∈ S
      · have hxD : x ∉ latticeCube o' (D / 4) := fun h =>
          hx (mem_cubeSites.2 ⟨latticeCube_mono (Nat.div_le_self D 4) h, hSV hxS⟩)
        rw [hin x hxD, Int.cast_zero, zero_mul]
      · rw [hinS x hxS, Int.cast_zero, zero_mul]
    · rw [hinS x hx, Int.cast_zero, zero_mul]
  have hFsum : ∑ x ∈ cubeSites ω o' D, F x = 0 := by
    have := hsumeq fun _ => 1
    simp only [mul_one] at this
    rw [this, ← Int.cast_sum, hinsum, Int.cast_zero]
  have hmom' : L ≤ |∑ x ∈ cubeSites ω o' D, F x * chosenLift ω x i| := by
    rw [hsumeq]
    exact hmom
  have hlip : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q →
      |chosenLift ω x i - chosenLift ω y i| ≤ C * Real.log D ^ k := fun x y hxy hx hxQ => by
    refine le_trans ?_ (hdropD o' ω hω (chosenLift ω) hΦ o' (center_mem_latticeCube o' _) D
      le_rfl (by omega) x y hxy hx hxQ)
    have h := PiLp.norm_apply_le (chosenLift ω x - chosenLift ω y) i
    rwa [PiLp.sub_apply, Real.norm_eq_abs] at h
  obtain ⟨x₁, y₁, hxy₁, hx₁V, hx₁Q, hdrop₁⟩ := hcut D hD₂ ω o' Q F u
    (fun y => chosenLift ω y i) x₀ L (C * Real.log D ^ k) hQ hlap hφ hFsum hL hmom' hx₀V hx₀Q
    hreach hlip le_rfl
  -- the doubling search and the display `(signal)`
  have hDpos : (0 : ℝ) < (D : ℝ) ^ (2 * d + 1) := by
    have : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    positivity
  have hFneutral : ∑ y ∈ S, F y = 0 := by rw [← Int.cast_sum, hfsum, Int.cast_zero]
  have hMK' : Mx ≤ 2 ^ K' * (L / (D : ℝ) ^ (2 * d + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ hDpos]
    exact hMK
  have hpole : ∀ z ∈ latticeCube x₁ R, z ∈ S → F z = 0 := fun z hz _ => by
    have h₁ := notMem_latticeCube_of_mem_cutBand (by omega) hx₁Q hroom hz
    have h₂ := mem_latticeCube_two_mul_of_mem_cutBand hx₁Q (by omega) hz
    rw [hF_def]
    simp only [hff z h₂, hin z h₁, Int.cast_zero]
  obtain ⟨w, hw, W, hAW, hsigall⟩ := exists_signalWitness_of_drop hd ha hg hg0 hSV hFneutral hMx
    (div_pos hL hDpos) hMK' hxy₁ hx₁V hdrop₁ hpole hPD
  have hw' : w ∈ latticeCube x₁ R := hw
  have hwcube : ∀ z ∈ latticeCube w ρ', z ∈ latticeCube o' (2 * D) := fun z hz =>
    mem_latticeCube_two_mul_of_mem_cutBand hx₁Q (by omega)
      (latticeCube_subset_latticeCube_add hw' hz)
  have hsub : ∀ z ∈ siteCubeAt w ρ', z ∈ latticeCube o' (D ^ 2) := fun z hz =>
    latticeCube_mono (by rw [sq]; exact Nat.mul_le_mul_right D hD2)
      (hwcube z (mem_siteCubeAt_iff_mem_latticeCube.1 hz))
  set rd := RevealData.ofFirst hd1 D o' (siteCubeAt w ρ') hsub B ω with hrd
  have hsig := hsigall rd rfl rfl rfl fun z => mem_siteCubeAt_iff_mem_latticeCube
  have hreg := regular_of_mem_cancelReg hω rd rfl rfl rfl rfl rfl hg
  have hb' := hsinc rd hD₀ rfl g hreg S F W w hsig b hb chosenLift
    (fun x => isCoordinateLift_chosenLift (hlift _ x)) i
  rw [RevealData.unrevealed_ofFirst] at hb'
  refine ⟨w, mem_siteCubeAt_iff_mem_latticeCube.2 (hwcube w (center_mem_latticeCube w _)),
    le_trans (revealAverage_indicator_mono hp₀.le hp₁.le _ (fun ω' hω' => ?_) ω) hb'⟩
  exact (hT ω' hω').trans (le_div_two_mul_of_mul_le hDpos (Real.exp_pos b) hθL hAW)

end SandpileBall
