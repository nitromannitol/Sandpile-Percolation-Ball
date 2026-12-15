import SandpilePercolationBall.Percolation.PerimConcreteSetup
import SandpilePercolationBall.Percolation.PerimConcreteReg
import SandpilePercolationBall.LocalDensity.PassRegularLift
import SandpilePercolationBall.LocalDensity.NoTwoOriginalsSetup

/-!
# Closed candidate bonds lie in the infinite cluster

A form of Lemma 6.9(c). Let `ω₁, ω₂ ∈ envSet P p` agree off the candidate bonds of a separated set
`P` of tiles and classes, and be regular at the tiles of `P`. Let `b₂` be a candidate bond of
`ω₂` of drop at least `thr` at the tile `o` of `π ∈ P`, closed in `ω₁`. Let `n + 1 < m` and
`40 l^μ ≤ n`. Then both endpoints of `b₂` lie in the infinite cluster of `ω₁`, and the drop of
every harmonic coordinate of `ω₁` across `b₂` is at least `l^{-α/4}` once
`thr ≥ d (l^{-α/4} + 2E)`, where `E = K T₀ n^{-1/8}` and `T₀ = 10 l^μ`.

The proof has three parts.

* The configurations `ω₁` and `ω₂` with `b₂` closed agree on the bonds with base point in
  `Q_{n+1}` about the base point `x` of `b₂`. The other candidate bonds of the class of `b₂` at
  `o` are at sup distance at least `m > n + 1`, and the candidate bonds at the other tiles of `P`
  lie in zones disjoint from the zone of `o`.
* Since an open path in the zone of `b₂` joins its endpoints and avoids `b₂`, closing `b₂` does
  not change the infinite cluster of `ω₂`. Both endpoints therefore have a local label at their
  cubes of size `n` for `ω₂` with `b₂` closed, hence for `ω₁`. The tile of `o` is regular for
  `ω₁`, so both endpoints lie in the infinite cluster of `ω₁`.
* The cube `Q_n(x)` is pre-good for `ω₂` with `b₂` closed, which gives an open path inside
  `Q_n(x)` that joins the endpoints of `b₂` and avoids it. Closing `b₂` does not decrease the
  increments of `localExtension` (`abs_bondDiff_localExtension_le`). On the regular tile the drops
  of the harmonic coordinates are within `E` of these increments. Let `η` be the drop of `ω₂` and
  let `j` be a coordinate with `|η| ≤ d |η_j|`. Then the drop of every harmonic coordinate of `ω₁`
  across `b₂` is at least `thr / d - 2E ≥ l^{-α/4}`.
-/

namespace SandpileBall

namespace PerimConcrete

variable {d : ℕ} {P : TileParams d} {p : unitInterval} {k K₀ : ℕ} {hk : 0 < k} {thr : ℝ}

/-- A candidate bond of the class of a candidate bond `b` whose base point is within sup distance
`n + 1 < m` of the base point of `b` is `b`. -/
theorem eq_of_letter_mem_bondsNear (hd : 1 ≤ d) {n : ℕ} (hn : n + 1 < modulus d k)
    {o : Site d} {κ : Fin (setup P p k K₀ hk thr).L} {j j' : Fin (setup P p k K₀ hk thr).q}
    (h : (setup P p k K₀ hk thr).letter o κ j' ∈
      bondsNear ((setup P p k K₀ hk thr).letter o κ j).1 ((n + 1 : ℕ) : ℝ)) : j' = j := by
  by_contra hne
  set e := Fintype.equivFin (LetterIdx d (side d k / modulus d k))
  have hne' : ((e.symm j').1.1, (e.symm j').2) ≠ ((e.symm j).1.1, (e.symm j).2) := by
    intro h'
    exact hne (e.symm.injective (Prod.ext (Subtype.ext (Prod.ext_iff.1 h').1)
      (Prod.ext_iff.1 h').2))
  obtain ⟨c, hc⟩ := exists_le_abs_sub_letterBase (side_pos hk) (modulus_dvd_side hd k) o
    ((Fintype.equivFin _).symm κ).2 hne'
  have h₁ := mem_bondsNear_natCast_iff.1 h c
  have h₂ : |letterBase (side d k) (modulus d k) o (e.symm j').1.1
      ((Fintype.equivFin _).symm κ).2 (e.symm j').2 c - letterBase (side d k) (modulus d k) o
      (e.symm j).1.1 ((Fintype.equivFin _).symm κ).2 (e.symm j).2 c| ≤ ((n + 1 : ℕ) : ℤ) := h₁
  push_cast at h₂
  omega

/-- The base point of a bond of the zone: a cube of size `7 l + n + 1` about `l o` lies in
`Q_{8 l}(l o)` when `n + 1 ≤ l`. -/
private lemma mem_zone_of_mem_bondsNear {l n : ℕ} (hn : n + 1 ≤ l) {o : Site d} {b e : Bond d}
    (he : e.1 ∈ latticeCube (l • o) (7 * l)) (hb : b ∈ bondsNear e.1 ((n + 1 : ℕ) : ℝ)) :
    b ∈ zone l o := by
  rw [mem_zone]
  intro i
  have h₁ := mem_bondsNear_natCast_iff.1 hb i
  have h₂ := he i
  rw [abs_le] at h₁ h₂ ⊢
  push_cast at h₁ h₂ ⊢
  have : ((n : ℤ) + 1) ≤ l := by exact_mod_cast hn
  constructor <;> linarith

/-- If `ω₁` and `ω₂` agree off the candidate bonds of `P'` and the candidate bond `b` of `ω₂` is
closed in `ω₁`, then `ω₁` agrees with `ω₂` with `b` closed on the bonds near `b`. -/
theorem agree_closeBond_of_letters (hd : 1 ≤ d) {n : ℕ} (hn : n + 1 < modulus d k)
    {ω₁ ω₂ : Config d} {P' : Finset (Site d × Fin (setup P p k K₀ hk thr).L)}
    {π : Site d × Fin (setup P p k K₀ hk thr).L} {k₂ : Fin (setup P p k K₀ hk thr).q}
    (hsep : ∀ π ∈ P', ∀ π' ∈ P', π ≠ π' → SupSeparated (K₀ + 16) π.1 π'.1) (hπ : π ∈ P')
    (hagree : ∀ c, (∀ π' ∈ P', ∀ j, c ≠ (setup P p k K₀ hk thr).letter π'.1 π'.2 j) →
      ω₁ c = ω₂ c)
    (hclosed : ω₁ ((setup P p k K₀ hk thr).letter π.1 π.2 k₂) = false) :
    ∀ b ∈ bondsNear ((setup P p k K₀ hk thr).letter π.1 π.2 k₂).1 ((n + 1 : ℕ) : ℝ),
      ω₁ b = closeBond ((setup P p k K₀ hk thr).letter π.1 π.2 k₂) ω₂ b := by
  intro b hb
  have hml : modulus d k ≤ side d k := Nat.le_of_dvd (side_pos hk) (modulus_dvd_side hd k)
  have hee : ((setup P p k K₀ hk thr).letter π.1 π.2 k₂).1 ∈
      latticeCube (side d k • π.1) (7 * side d k) := letterBase_mem_latticeCube _ _ _ _ _ _
  by_cases hbk : b = (setup P p k K₀ hk thr).letter π.1 π.2 k₂
  · subst hbk
    rw [hclosed]
    simp [closeBond]
  rw [closeBond_apply_of_ne hbk]
  refine hagree b fun π' hπ' j hbj => ?_
  by_cases hππ : π' = π
  · subst hππ
    rw [hbj] at hb
    exact hbk (hbj.trans (by rw [eq_of_letter_mem_bondsNear hd hn hb]))
  · have h₁ : b ∈ zone (side d k) π.1 :=
      mem_zone_of_mem_bondsNear (by omega) hee hb
    have h₂ : b ∈ zone (side d k) π'.1 := hbj ▸ letterOf_mem_zone _ _ _ _ _
    exact Finset.disjoint_left.1 (disjoint_zone (side_pos hk) (by omega : 16 ≤ K₀ + 16)
      (hsep π' hπ' π hπ hππ)) h₂ h₁

/-- The drop of the harmonic coordinates across a bond is close to the increment of
`localExtension`. -/
private abbrev ExtBound (d : ℕ) (a θ C₀ Cg Kx Tx : ℝ) : Prop :=
  ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
    IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
    ∀ (x : Site d) (T₀ : ℝ), Tx ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
    x ∈ infiniteCluster ω → ∀ n : ℕ, 4 * T₀ ≤ n →
    (∀ y ∈ infiniteCluster ω, y ∈ latticeCube x (n / 4) → y ∈ reachSites ω x n {x}) →
    ∀ (z' : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z' Φ →
    ∀ i : Fin d, x + unitVec i ∈ infiniteCluster ω → ∀ l : Fin d,
      |(Φ x - Φ (x + unitVec i)) l - bondDiff (localExtension ω x n l) (x, i)| ≤
        Kx * T₀ * (n : ℝ) ^ (-(1 / 8 : ℝ))

/-- The drop of the harmonic coordinates across a bond at the center of a pre-good cube of a
regular tile is within `K T₀ n^{-1/8}` of the increment of `localExtension`. -/
private lemma abs_sub_bondDiff_le (hd : 2 ≤ d) {Kx Tx : ℝ}
    (hext : ExtBound d P.a P.θ P.C₀ (tileGreenConstant d P.Cg) Kx Tx)
    (hl : 400 ≤ side d k) (hB : 2 ≤ P.B) (hμ : 0 ≤ P.μ) (hμB : 2 * P.μ ≤ P.B) (hCg : 0 ≤ P.Cg)
    (hN : 2 * (8 * d * side d k) ≤ side d k ^ P.B) (hTx : Tx ≤ 10 * (side d k : ℝ) ^ P.μ)
    {n : ℕ} (hn : 4 * (10 * (side d k : ℝ) ^ P.μ) ≤ n) {ω : Config d} (hω : ω ∈ envSet P p)
    {o x : Site d} (hreg : IsRegularTile P (side d k) (side d k • o) ω)
    (hxd : dist (toEuclidean x) (toEuclidean (ctr (side d k) o)) ≤ 7 * d * side d k)
    (hpg : IsPreGoodCube ω x n) (hx : x ∈ infiniteCluster ω) {z : Site d}
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω z Φ) (i : Fin d)
    (hxi : x + unitVec i ∈ infiniteCluster ω) (j : Fin d) :
    |(Φ x - Φ (x + unitVec i)) j - bondDiff (localExtension ω x n j) (x, i)| ≤
      Kx * (10 * (side d k : ℝ) ^ P.μ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨T, hG, hgs⟩ := exists_hasGreenAsymptotics_of_reg (p := p) hd hl hB hμ hμB hCg hN hω hreg
  exact hext ω _ T (isNormalizedGreenFunction_normalizedGreen (goodEnv_of_mem_envSet hω).1) hG x
    _ hTx (fun s hs => hgs x hxd s hs) hx n hn
    (fun y hy hyc => hpg.mem_reachSites hx hy hyc) z Φ hΦ i hxi j

/-- The cube of size `n` about a site within distance one of a site of `Q_{7 l}(c)` lies in
`Q_{2 l^B}(c)`. -/
private lemma cube_subset {l B n : ℕ} {c e y : Site d} (hd : 1 ≤ d) (hn : n + 1 ≤ l)
    (he : e ∈ latticeCube c (7 * l)) (hy : y ∈ latticeCube e 1) (hN : 2 * (8 * d * l) ≤ l ^ B) :
    latticeCube y n ⊆ latticeCube c (2 * l ^ B) := by
  intro z hz i
  have h₁ := hz i
  have h₂ := hy i
  have h₃ := he i
  have h₄ : 8 * l ≤ 8 * d * l := Nat.mul_le_mul_right l (Nat.le_mul_of_pos_right 8 hd)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  push_cast at h₁ h₂ h₃ ⊢
  have h₅ : (8 : ℤ) * l ≤ 8 * d * l := by exact_mod_cast h₄
  have h₆ : (2 * (8 * d * l) : ℤ) ≤ l ^ B := by exact_mod_cast hN
  have h₇ : ((n : ℤ) + 1) ≤ l := by exact_mod_cast hn
  have h₈ : (0 : ℤ) ≤ l ^ B := by positivity
  constructor <;> linarith

/-- Bonds near a site `y` within distance one of `x` are near `x`, with radius one larger. -/
private lemma bondsNear_subset {x y : Site d} {n : ℕ} (hy : y ∈ latticeCube x 1) :
    bondsNear y (n : ℝ) ⊆ bondsNear x ((n + 1 : ℕ) : ℝ) := by
  intro b hb i
  have h₁ := hb i
  have h₂ : |((y i : ℤ) : ℝ) - x i| ≤ 1 := by
    have := hy i
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast this
  rw [abs_le] at h₁ h₂ ⊢
  push_cast
  constructor <;> linarith

/-- The restriction of a configuration to `Z \ {e}` is open only at bonds open in `ω` and
different from `e`. -/
private lemma restrictConfig_erase {ω : Config d} {Z : Finset (Bond d)} {e b : Bond d}
    (h : restrictConfig ω (Z.erase e) b = true) : ω b = true ∧ b ≠ e := by
  simp only [restrictConfig, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_erase] at h
  exact ⟨h.1, h.2.1⟩

/-- If `thr ≤ N₂ ≤ dd |u₂|`, the numbers `u₂` and `u₁` are within `E` of `a` and `b` with
`|a| ≤ |b|`, and `dd (L + 2E) ≤ thr`, then `L ≤ |u₁|`. -/
private lemma drop_core {dd thr L E u₁ u₂ a b N₂ : ℝ} (hdd : 0 < dd) (hN : thr ≤ N₂)
    (hu : N₂ ≤ dd * |u₂|) (h₂ : |u₂ - a| ≤ E) (h₁ : |u₁ - b| ≤ E) (hab : |a| ≤ |b|)
    (hthr : dd * (L + 2 * E) ≤ thr) : L ≤ |u₁| := by
  have h₃ := abs_sub_abs_le_abs_sub u₂ a
  have h₄ := abs_sub_abs_le_abs_sub b u₁
  rw [abs_sub_comm b u₁] at h₄
  have h₅ : |u₂| ≤ |u₁| + 2 * E := by linarith
  have h₆ : dd * (L + 2 * E) ≤ dd * (|u₁| + 2 * E) :=
    hthr.trans (hN.trans (hu.trans (mul_le_mul_of_nonneg_left h₅ hdd.le)))
  linarith [le_of_mul_le_mul_left h₆ hdd]

/-- A form of Lemma 6.9(c) in the concrete setup, for `n + 1 < m`, `T₀ = 10 l^μ`, `4 T₀ ≤ n` and
`thr ≥ d (l^{-α/4} + 2 K T₀ n^{-1/8})`. -/
theorem exists_closedLetterInCluster (hd : 2 ≤ d) (P : TileParams d) (ha : 0 < P.a)
    (hθ : 0 < P.θ) :
    ∃ Kx Tx : ℝ, 0 ≤ Kx ∧ ∀ (p : unitInterval) (k K₀ : ℕ) (hk : 0 < k) (thr α : ℝ) (n : ℕ),
      400 ≤ side d k → 2 ≤ P.B → 0 ≤ P.μ → 2 * P.μ ≤ P.B → 0 ≤ P.Cg →
      2 * (8 * d * side d k) ≤ side d k ^ P.B →
      Tx ≤ 10 * (side d k : ℝ) ^ P.μ → 4 * (10 * (side d k : ℝ) ^ P.μ) ≤ n →
      n + 1 < modulus d k →
      d * ((side d k : ℝ) ^ (-(α / 4)) +
        2 * (Kx * (10 * (side d k : ℝ) ^ P.μ) * (n : ℝ) ^ (-(1 / 8 : ℝ)))) ≤ thr →
      (setup P p k K₀ hk thr).ClosedLetterInCluster α := by
  obtain ⟨Kx, Tx, hKx, -, hext⟩ := exists_abs_liftDrop_sub_bondDiff_localExtension_le hd ha hθ
    P.C₀ (tileGreenConstant d P.Cg)
  refine ⟨Kx, Tx, hKx, fun p k K₀ hk thr α n hl hB hμ hμB hCg hN hTx h4T hnm hthr => ?_⟩
  intro ω₁ ω₂ Pf u₂ π k₁ k₂ hω₁ hω₂ hsep hreg₁ hreg₂ hπ _ hagree hgood hclosed
  have hd1 : 1 ≤ d := by omega
  have hl0 : 0 < side d k := side_pos hk
  have hml : modulus d k ≤ side d k := Nat.le_of_dvd hl0 (modulus_dvd_side hd1 k)
  have hnl : n + 1 ≤ side d k := by omega
  have hB0 : 0 < P.B := by omega
  have hl1 : (1 : ℝ) ≤ side d k := by exact_mod_cast hl0
  have hμ1 : (1 : ℝ) ≤ (side d k : ℝ) ^ P.μ := Real.one_le_rpow hl1 hμ
  have hn40 : 40 ≤ n := by
    have : (40 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hNμ : (side d k : ℝ) ^ P.μ ≤ n := by linarith
  have hagr := agree_closeBond_of_letters hd1 hnm hsep hπ hagree hclosed
  have hω₁' : ω₁ ∈ envSet P p := hω₁
  have hω₂' : ω₂ ∈ envSet P p := hω₂
  have hr₁ : IsRegularTile P (side d k) (side d k • π.1) ω₁ := hreg₁ π hπ
  have hr₂ : IsRegularTile P (side d k) (side d k • π.1) ω₂ := hreg₂ π hπ
  set e := (setup P p k K₀ hk thr).letter π.1 π.2 k₂ with he_def
  have hee : e.1 ∈ latticeCube (side d k • π.1) (7 * side d k) :=
    letterBase_mem_latticeCube _ _ _ _ _ _
  have hxd : dist (toEuclidean e.1) (toEuclidean (ctr (side d k) π.1)) ≤ 7 * d * side d k :=
    dist_letterBase_ctr_le _ _ _ _ _ _
  obtain ⟨he2, -, hxc, hpath, hextra⟩ := hgood
  have hclEq : infiniteCluster (closeBond e ω₂) = infiniteCluster ω₂ :=
    infiniteCluster_eq_of_bypass
      (ω₀ := restrictConfig ω₂ (((setup P p k K₀ hk thr).zone π.1).erase e))
      (ω₁ := closeBond e ω₂) (ω₂ := ω₂) (S := {e})
      (fun b hb => by
        obtain ⟨h₁, h₂⟩ := restrictConfig_erase hb
        rw [closeBond_apply_of_ne h₂]
        exact h₁)
      (fun b hb => (restrictConfig_erase hb).1)
      (fun b hb => closeBond_apply_of_ne (by simpa using hb) ω₂)
      (fun b hb => by rw [Set.mem_singleton_iff.1 hb]; exact hpath)
  have hx2 : e.1 + unitVec e.2 ∈ infiniteCluster ω₂ :=
    mem_infiniteCluster_of_openAdj hxc ⟨e.2, Or.inl ⟨rfl, he2⟩⟩
  have hc1 : e.1 ∈ infiniteCluster (closeBond e ω₂) := by rw [hclEq]; exact hxc
  have hc2 : e.1 + unitVec e.2 ∈ infiniteCluster (closeBond e ω₂) := by rw [hclEq]; exact hx2
  have hsub : ∀ y ∈ latticeCube e.1 1,
      latticeCube y n ⊆ latticeCube (side d k • π.1) (2 * side d k ^ P.B) :=
    fun y hy => cube_subset hd1 hnl hee hy hN
  have h0 : e.1 ∈ latticeCube e.1 1 := center_mem_latticeCube _ 1
  have h1 : e.1 + unitVec e.2 ∈ latticeCube e.1 1 :=
    add_unitVec_mem_latticeCube (center_mem_latticeCube e.1 0) e.2
  have hpg₂ : IsPreGoodCube (closeBond e ω₂) e.1 n :=
    isPreGoodCube_closeBond_of_isRegularTile hr₂ e hNμ (hsub _ h0)
  have hbyp := reachable_of_mem_infiniteCluster_of_isPreGoodCube hpg₂ hc1 hc2
    (fun k => by rw [sub_self, abs_zero, mul_zero]; positivity)
    (fun k => by
      have h := abs_unitVec_apply_le e.2 k
      simp only [Pi.add_apply, add_sub_cancel_left]
      omega)
  have hmem : ∀ y ∈ latticeCube e.1 1, y ∈ infiniteCluster (closeBond e ω₂) →
      y ∈ infiniteCluster ω₁ := by
    intro y hy hyc
    have hlab : localLabel (closeBond e ω₂) y n y := localLabel_of_mem_infiniteCluster hyc
    have hlab₁ : localLabel ω₁ y n y :=
      (localLabel_congr (c := y) (R := n) (fun b hb => hagr b (bondsNear_subset hy hb)) y).2 hlab
    exact mem_infiniteCluster_of_localLabel_of_isRegularTile hd1 hr₁ hl0 hB0 (by omega) hNμ
      (hsub y hy) hlab₁
  have hx₁ : e.1 ∈ infiniteCluster ω₁ := hmem _ h0 hc1
  refine ⟨hx₁, hmem _ h1 hc2, fun z Φ hΦ => ?_⟩
  have hE₂ := goodEnv_of_mem_envSet hω₂'
  obtain ⟨Φ₂, hΦ₂⟩ := hE₂.2.2.2.2.1
  have hη₂ : thr ≤ ‖liftDiff Φ₂ e‖ := by
    have h : thr ≤ ‖dropMk p e ω₂‖ := hextra
    rwa [hE₂.2.2.2.2.2.2 e, liftDrop_eq hE₂.2.2.2.1 hΦ₂ hxc hx2] at h
  obtain ⟨j, hj⟩ := exists_norm_le_mul_abs_apply hd1 (liftDiff Φ₂ e)
  have hb₂ := abs_sub_bondDiff_le hd hext hl hB hμ hμB hCg hN hTx h4T hω₂' hr₂ hxd
    (isPreGoodCube_of_isRegularTile hr₂ hNμ (hsub _ h0)) hxc hΦ₂ e.2 hx2 j
  have hb₁ := abs_sub_bondDiff_le hd hext hl hB hμ hμB hCg hN hTx h4T hω₁' hr₁ hxd
    (isPreGoodCube_of_isRegularTile hr₁ hNμ (hsub _ h0)) hx₁ hΦ e.2
    (hmem _ h1 hc2) j
  have hcmp := abs_bondDiff_localExtension_le (ω := ω₂) (ω' := ω₁) hxc he2 (by omega) hbyp hx₁
    hagr j
  have hnorm := PiLp.norm_apply_le (liftDiff Φ e) j
  rw [Real.norm_eq_abs] at hnorm
  exact (drop_core (u₂ := liftDiff Φ₂ e j) (u₁ := liftDiff Φ e j)
    (by exact_mod_cast hd1) hη₂ hj hb₂ hb₁ hcmp hthr).trans hnorm

end PerimConcrete

end SandpileBall
