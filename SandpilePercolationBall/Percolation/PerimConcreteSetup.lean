import SandpilePercolationBall.Percolation.PerimConcreteGeom
import SandpilePercolationBall.Percolation.PerimConcreteGreen

/-!
# A concrete setup for the perimeter bound

Fix tile parameters `P`, the percolation parameter `p`, a base `k ≥ 1`, a spacing `K₀` and a
bound `thr` on drops. The tile side is `l = k^{expL d}` and the class modulus is `m = k^{expM d}`.
The structure `setup` is the `PerimSetup` with the following data.

* The candidate bonds, zones and observed sites are those of `PerimConcreteGeom`. Tiles are
  separated by `K₀ + 16`.
* A candidate bond `b` must have a drop of the harmonic coordinates with `|liftDrop ω b| ≥ thr`.
  This is stated through a measurable version `dropMk p b` of `liftDrop`.
* A tile `o` is regular when `IsRegularTile P l (l • o) ω` holds: the tile tests at the scales
  `2^j l` pass.
* The Green function is the chosen normalized Green function `normalizedGreen`, on the set
  `envSet P p` of configurations where the required estimates hold.
* The observation at `o` is the vector of the restriction to the sites of the infinite cluster at
  distance less than `l / 10` from the center, taken orthogonally to `A_{d+3}`.
* The tile `o` is placed at the point `((K₀ + 16) l)⁻¹ ctr l o`.

With `θ = P.θ`, `C₀ = P.C₀`, `Cg = tileGreenConstant d P.Cg`, `R = 7d`, `κ₁ = 1/5`, `K₁ = 10`,
`μ = P.μ`, initial scale `T₀ = 10 l^μ` and spacing `K = K₀ + 16`, this setup is compatible
with the observations (`visibleSetup`) for `l` large and `thr ≥ l^{-α/4}`. It is adapted to the
tile tests (`isAdapted`), and its candidate bonds of one class are separated as soon as
`l^α ≤ m` (`lettersSeparated`).
-/

namespace SandpileBall

namespace PerimConcrete

open MeasureTheory

variable {d : ℕ}

/-- The tile side `l = k^{expL d}`. -/
def side (d k : ℕ) : ℕ := k ^ expL d

/-- The class modulus `m = k^{expM d}`. -/
def modulus (d k : ℕ) : ℕ := k ^ expM d

theorem side_pos {k : ℕ} (hk : 0 < k) : 0 < side d k := pow_pos hk _

theorem modulus_pos {k : ℕ} (hk : 0 < k) : 0 < modulus d k := pow_pos hk _

theorem modulus_dvd_side (hd : 1 ≤ d) (k : ℕ) : modulus d k ∣ side d k := by
  refine pow_dvd_pow k ?_
  unfold expL
  nlinarith [Nat.zero_le (expM d)]

/-- **The concrete setup.** -/
noncomputable def setup (P : TileParams d) (p : unitInterval) (k K₀ : ℕ) (hk : 0 < k)
    (thr : ℝ) : PerimSetup d where
  l := side d k
  L := Fintype.card (ClassIdx d (modulus d k))
  q := Fintype.card (LetterIdx d (side d k / modulus d k))
  K₀ := K₀ + 16
  bsz := (2 * ⌈(side d k : ℝ) / 10⌉₊ + 1) ^ d
  letter o κ j := letterOf (side d k) (modulus d k) o ((Fintype.equivFin _).symm κ)
    ((Fintype.equivFin _).symm j)
  zone o := zone (side d k) o
  letter_mem_zone _ _ _ := letterOf_mem_zone _ _ _ _ _
  letter_injective _ _ _ _ h :=
    (Fintype.equivFin _).symm.injective (letterOf_inj (side_pos hk) h).2
  disjoint_zone _ _ h := disjoint_zone (side_pos hk) (by omega) h
  extra ω _ b := thr ≤ ‖dropMk p b ω‖
  measurable_extra _ b :=
    measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_dropMk p b).norm)
  reg o ω := IsRegularTile P (side d k) (side d k • o) ω
  measurable_reg o := Measurable.forall fun _ => measurableSet_setOfPred.1
    (measurableSet_tileTest P _ _)
  a := P.a
  green := normalizedGreen P.a
  greenSet := envSet P p
  measurableSet_greenSet := measurableSet_envSet P p
  isGreen _ h := isNormalizedGreenFunction_normalizedGreen (goodEnv_of_mem_envSet h).1
  obsSites o := obsSites (side d k) o
  tileIndex_of_mem_obsSites _ _ hx := tileIndex_of_mem_obsSites (side_pos hk) hx
  obs ω o := obsVec (ctr (side d k) o) ⌈(side d k : ℝ) / 10⌉₊
    (clusterBall ω (ctr (side d k) o) ((side d k : ℝ) / 10))
    (harmonicGrowth ω (ctr (side d k) o) (d + 3))
  obs_eq_zero ω o h hh := by
    have h0 : obsRestrict (clusterBall ω (ctr (side d k) o) ((side d k : ℝ) / 10)) h = 0 := by
      ext x
      rw [obsRestrict_apply, PiLp.zero_apply]
      exact hh x (mem_obsSites_of_mem_clusterBall x.2) (mem_clusterBall.1 x.2).1
    funext j
    rw [obsVec_apply]
    split_ifs
    · rw [observe_apply, h0, map_zero, PiLp.zero_apply]
      rfl
    · rfl
  pos o := ((((K₀ + 16 : ℕ) : ℝ) * side d k)⁻¹ : ℝ) • toEuclidean (ctr (side d k) o)
  one_le_dist_pos o o' h := by
    have hl : (0 : ℝ) < side d k := by exact_mod_cast side_pos hk
    have hK : (0 : ℝ) < ((K₀ + 16 : ℕ) : ℝ) := by positivity
    have h₁ := le_dist_ctr (l := side d k) h
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos hK hl)),
      le_inv_mul_iff₀ (mul_pos hK hl), mul_one]
    nlinarith

variable {P : TileParams d} {p : unitInterval} {k K₀ : ℕ} {hk : 0 < k} {thr : ℝ}

/-- The sites within distance `7 d l` of the center of `o` lie in `Q_{8dl}(l o)`. -/
theorem mem_latticeCube_of_dist_ctr_le (hd : 1 ≤ d) {l : ℕ} {o x : Site d}
    (h : dist (toEuclidean x) (toEuclidean (ctr l o)) ≤ 7 * d * l) :
    x ∈ latticeCube (l • o) (8 * d * l) := by
  intro c
  have h₁ := (abs_sub_apply_le_dist x (ctr l o) c).trans h
  have h₂ : ((l / 2 : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.div_le_self l 2
  have h₃ : (d : ℝ) * l ≥ l := le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h₄ : |((x c - (l • o) c : ℤ) : ℝ)| ≤ ((8 * d * l : ℕ) : ℝ) := by
    simp only [ctr, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h₁
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [abs_le] at h₁ ⊢
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (l / 2)]
  exact_mod_cast h₄

/-- **Regular tiles.** If `ω ∈ envSet P p` and the tile `o` of side `l ≥ 400` is regular, with
`16 d l ≤ l^B`, then the chosen Green function satisfies (2.4) with the constant
`tileGreenConstant d P.Cg` beyond some minimal scale `T`, and all scales `s ≥ 10 l^μ` satisfy
`IsGoodScale` for `T` at the sites within distance `7 d l` of the center. -/
theorem exists_hasGreenAsymptotics_of_reg (hd : 2 ≤ d) (hl : 400 ≤ side d k) (hB : 2 ≤ P.B)
    (hμ : 0 ≤ P.μ) (hμB : 2 * P.μ ≤ P.B) (hCg : 0 ≤ P.Cg)
    (hN : 2 * (8 * d * side d k) ≤ side d k ^ P.B) {ω : Config d} (hω : ω ∈ envSet P p)
    {o : Site d} (hreg : IsRegularTile P (side d k) (side d k • o) ω) :
    ∃ T : Site d → ℝ, HasGreenAsymptotics d P.a (tileGreenConstant d P.Cg) ω
      (normalizedGreen P.a ω) T ∧
      ∀ x : Site d, dist (toEuclidean x) (toEuclidean (ctr (side d k) o)) ≤
        7 * d * side d k → ∀ s ≥ 10 * (side d k : ℝ) ^ P.μ, IsGoodScale ω P.θ P.C₀ T x s := by
  have hE := goodEnv_of_mem_envSet hω
  have hg := isNormalizedGreenFunction_normalizedGreen hE.1
  obtain ⟨h₁, h₂⟩ := IsRegularTile.hasGreenAsymptotics_and_isGoodScale hd hreg hl hB hμ hμB
    hCg hg (hE.2.1 _ hg) hN (U := {x | dist (toEuclidean x) (toEuclidean (ctr (side d k) o))
      ≤ 7 * d * side d k}) fun x hx => mem_latticeCube_of_dist_ctr_le (by omega) hx
  exact ⟨_, h₁, fun x hx s hs => h₂ x hx s hs⟩

/-- **The concrete setup is compatible with the observations**, with the constants listed in the
module docstring, for `l ≥ 400` with `16 d l ≤ l^B`, `100 l^{2μ} ≤ l/5` and `thr ≥ l^{-α/4}`. -/
noncomputable def visibleSetup (hd : 2 ≤ d) (P : TileParams d) (p : unitInterval) (k K₀ : ℕ)
    (hk : 0 < k) (thr α : ℝ) (hl : 400 ≤ side d k) (hB : 2 ≤ P.B) (hμ : 0 ≤ P.μ)
    (hμB : 2 * P.μ ≤ P.B) (hCg : 0 ≤ P.Cg) (hN : 2 * (8 * d * side d k) ≤ side d k ^ P.B)
    (hsq : (10 * (side d k : ℝ) ^ P.μ) ^ 2 ≤ 1 / 5 * side d k)
    (hthr : (side d k : ℝ) ^ (-(α / 4)) ≤ thr) :
    (setup P p k K₀ hk thr).VisibleSetup P.θ P.C₀ (tileGreenConstant d P.Cg) (7 * d) (1 / 5)
      10 P.μ α where
  ctr := ctr (side d k)
  K := ((K₀ + 16 : ℕ) : ℝ)
  T₀ := 10 * (side d k : ℝ) ^ P.μ
  ν := (√(((side d k : ℝ) / 10) ^ (-(d : ℝ))))⁻¹
  ν_pos := inv_pos.2 (Real.sqrt_pos.2 (Real.rpow_pos_of_pos
    (div_pos (by exact_mod_cast side_pos hk) (by norm_num)) _))
  vecNorm_obs ω _ o h := by
    have hpos : 0 < √(((side d k : ℝ) / 10) ^ (-(d : ℝ))) := Real.sqrt_pos.2
      (Real.rpow_pos_of_pos (div_pos (by exact_mod_cast side_pos hk) (by norm_num)) _)
    rw [obsNorm_eq_sqrt_sum_obsVec (coe_clusterBall_subset_latticeCube ω _ _) h, ← mul_assoc]
    change vecNorm _ = (√(((side d k : ℝ) / 10) ^ (-(d : ℝ))))⁻¹ *
      √(((side d k : ℝ) / 10) ^ (-(d : ℝ))) * _
    rw [inv_mul_cancel₀ hpos.ne', one_mul]
    rfl
  green_symm ω hω x hx y hy := (goodEnv_of_mem_envSet hω).2.2.1 _
    (isNormalizedGreenFunction_normalizedGreen (goodEnv_of_mem_envSet hω).1) x hx y hy
  reg_good _ hω _ hreg := exists_hasGreenAsymptotics_of_reg hd hl hB hμ hμB hCg hN hω hreg
  letter_dist o κ j := by
    refine ⟨le_trans ?_ (le_dist_letterBase_ctr (side_pos hk) o
      ((Fintype.equivFin _).symm j).1.2 _ _), dist_letterBase_ctr_le _ _ _ _ _ _⟩
    have : (0 : ℝ) ≤ side d k := Nat.cast_nonneg _
    change (1 / 10 + 1 / 5 / 2) * (side d k : ℝ) ≤ (side d k : ℝ) / 2
    linarith
  pos_eq _ := rfl
  sq_le := hsq
  le_rpow := le_rfl
  drop ω hω u o b hb z Φ hΦ := by
    have hE := goodEnv_of_mem_envSet hω
    obtain ⟨hopen, -, hV, -, hextra⟩ := hb
    have hV' : b.1 + unitVec b.2 ∈ infiniteCluster ω :=
      mem_infiniteCluster_of_openAdj hV ⟨b.2, Or.inl ⟨rfl, hopen⟩⟩
    calc (side d k : ℝ) ^ (-(α / 4)) ≤ thr := hthr
      _ ≤ ‖dropMk p b ω‖ := hextra
      _ = ‖liftDiff Φ b‖ := by rw [hE.2.2.2.2.2.2 b, liftDrop_eq hE.2.2.2.1 hΦ hV hV']; rfl

/-- **The concrete setup is adapted to the failures of the tile tests**, with `Z = 9`. -/
theorem isAdapted (hd : 1 ≤ d) :
    (setup P p k K₀ hk thr).IsAdapted (fun l j τ => {ω | ¬ tileTest P (2 ^ j * l) (l • τ) ω})
      9 where
  L_pos := Fintype.card_pos_iff.2 ⟨(⟨0, hd⟩, fun _ => ⟨0, modulus_pos hk⟩)⟩
  reg_of_forall_notMem _ _ h j := by
    by_contra hc
    exact h j hc
  abs_tileIndex_zone_le _ _ hb i := abs_tileIndex_sub_le_of_mem_zone (side_pos hk) hb i

/-- **Candidate bonds of one class are separated** when `l^α ≤ m`. -/
theorem lettersSeparated (hd : 1 ≤ d) {α : ℝ} (hα : (side d k : ℝ) ^ α ≤ modulus d k) :
    (setup P p k K₀ hk thr).LettersSeparated α := by
  intro o κ j j' hne
  set e := Fintype.equivFin (LetterIdx d (side d k / modulus d k))
  have hne' : ((e.symm j).1.1, (e.symm j).2) ≠ ((e.symm j').1.1, (e.symm j').2) := by
    intro h
    exact hne (e.symm.injective (Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2))
  obtain ⟨c, hc⟩ := exists_le_abs_sub_letterBase (side_pos hk) (modulus_dvd_side hd k) o
    ((Fintype.equivFin _).symm κ).2 hne'
  have h₁ := abs_sub_apply_le_dist (letterBase (side d k) (modulus d k) o (e.symm j).1.1
    ((Fintype.equivFin _).symm κ).2 (e.symm j).2) (letterBase (side d k) (modulus d k) o
    (e.symm j').1.1 ((Fintype.equivFin _).symm κ).2 (e.symm j').2) c
  have h₂ : ((modulus d k : ℤ) : ℝ) ≤ ((|letterBase (side d k) (modulus d k) o (e.symm j).1.1
      ((Fintype.equivFin _).symm κ).2 (e.symm j).2 c - letterBase (side d k) (modulus d k) o
      (e.symm j').1.1 ((Fintype.equivFin _).symm κ).2 (e.symm j').2 c| : ℤ) : ℝ) := by
    exact_mod_cast hc
  push_cast at h₂
  have h₃ : 0 ≤ dist (toEuclidean (letterBase (side d k) (modulus d k) o (e.symm j).1.1
      ((Fintype.equivFin _).symm κ).2 (e.symm j).2)) (toEuclidean (letterBase (side d k)
      (modulus d k) o (e.symm j').1.1 ((Fintype.equivFin _).symm κ).2 (e.symm j').2)) :=
    dist_nonneg
  change (side d k : ℝ) ^ α ≤ 2 * dist (toEuclidean (letterBase (side d k) (modulus d k) o
    (e.symm j).1.1 ((Fintype.equivFin _).symm κ).2 (e.symm j).2)) (toEuclidean (letterBase
    (side d k) (modulus d k) o (e.symm j').1.1 ((Fintype.equivFin _).symm κ).2 (e.symm j').2))
  linarith

end PerimConcrete

end SandpileBall
