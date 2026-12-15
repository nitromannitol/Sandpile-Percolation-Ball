import SandpilePercolationBall.Percolation.PerimConcreteEdgeCount
import SandpilePercolationBall.Percolation.PerimConcreteEdgePath
import SandpilePercolationBall.Percolation.PerimConcreteEdgeSource
import SandpilePercolationBall.LocalDensity.PassRegularLift

/-!
# Good candidate bonds at far regular boundary bonds

Let `ω ∈ envSet P p`, let `w` and `A` satisfy `IsAllowedRat`, let `C` be the component of `τ` and
`u` its potential. Let `b` be a boundary bond of `F(C)` whose inner endpoint has only regular
tiles within sup distance one and lies at sup distance more than `10` from the tiles of `A` in
`C`, and let `o` be its outer endpoint, a regular tile. The argument follows Step 4 in the proof
of Lemma 6.17.

1. `u` vanishes on the tile `o`, and some site `y₀` of the infinite cluster with `u(y₀) ≠ 0` lies
   in a tile within sup distance `2` of `o` (`exists_witnessPot_ne_zero`), hence in `Q_{3l}(l o)`.
2. The tile `o` contains a site `x₀` of the infinite cluster in the cube `Q_{l/4}` about its
   center, since the tile is regular and `l^μ ≤ l/4`.
3. The cube `Q_{4l}(l o)` is pre-good, so `x₀` and `y₀` are joined inside it, and some open bond
   `(a, a')` inside it carries different values of `u`. We order it so that `u(a') < u(a)`.
4. `u` is harmonic on `Q_{5l}(l o)` (`laplacian_witnessPot_eq_zero`), and the sites outside are at
   distance at least `l` from `a`. On the regular tile, the harmonic coordinates `Φ` satisfy
   `|Φ(y) - Φ(x) - (y - x)| ≤ |y - x| / 4 + K T₀` for the sites of the infinite cluster within
   distance `7 d l` of the center (`exists_norm_lift_sub_le`), and `K T₀ ≤ t/8`. This gives at
   least `⌊l / (t + 1)⌋` steps of a monotone path of `u`, in the open cluster of `a` and in
   `Q_{5l+1}(l o)`, along each of which `Φ` moves by at least `t / (2 (2t + 3)^d) ≥ thr`
   (`exists_steps_of_harmonic`).
5. At most two of these steps touch the tile `o`, where `u = 0`. The others are carried by
   distinct open bonds based in tiles at sup distance between `1` and `6` from `o`, which are
   candidate bonds at `o` (`exists_letter_eq`). Their drops are those of `Φ`, at least `thr`, so
   they are good (`isGoodLetter_of_drop`).

Hence at least `⌊l / (t + 1)⌋ - 2` candidate bonds at `o` are good, which is the condition
`EdgeLetters` with proximity `10`.
-/

namespace SandpileBall

namespace PerimConcrete

variable {d : ℕ}

section Aux

variable {ω : Config d} {l : ℕ} {w : Site d →₀ ℚ} {A : Finset (Site d)} {τ : Site d}
  {b : Bond d}

private lemma nsmul_site_apply (l : ℕ) (o : Site d) (c : Fin d) :
    (l • o) c = (l : ℤ) * o c := by
  rw [Pi.smul_apply, nsmul_eq_mul]

/-- A site within `m l` of `l a` lies in a tile within `m` of `a`. -/
private lemma abs_ediv_sub_le_of_le (hl : 0 < l) {x a m : ℤ} (h : |x - l * a| ≤ m * l) :
    |x / l - a| ≤ m := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have e := Int.mul_ediv_add_emod x l
  have s1 := Int.emod_nonneg x hl'.ne'
  have s2 := Int.emod_lt_of_pos x hl'
  rw [abs_le] at h ⊢
  constructor
  · by_contra hcon
    have := mul_le_mul_of_nonneg_left (show x / l ≤ a - m - 1 by omega) hl'.le
    linarith
  · by_contra hcon
    have := mul_le_mul_of_nonneg_left (show a + m + 1 ≤ x / l by omega) hl'.le
    linarith

/-- A site in a tile within `m` of `a` lies within `(m + 1) l` of `l a`. -/
private lemma abs_sub_mul_le_of_ediv (hl : 0 < l) {x a m : ℤ} (h : |x / l - a| ≤ m) :
    |x - l * a| ≤ (m + 1) * l := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have e := Int.mul_ediv_add_emod x l
  have s1 := Int.emod_nonneg x hl'.ne'
  have s2 := Int.emod_lt_of_pos x hl'
  rw [abs_le] at h ⊢
  have h1 := mul_le_mul_of_nonneg_left h.1 hl'.le
  have h2 := mul_le_mul_of_nonneg_left h.2 hl'.le
  constructor <;> linarith

/-- The sites of `Q_{m l}(l o)` lie in tiles within sup distance `m` of `o`. -/
private lemma abs_tileIndex_sub_le_of_mem (hl : 0 < l) {o x : Site d} {m : ℕ}
    (hx : x ∈ latticeCube (l • o) (m * l)) (c : Fin d) : |tileIndex l x c - o c| ≤ m := by
  have h := hx c
  rw [nsmul_site_apply] at h
  rw [tileIndex_apply]
  exact abs_ediv_sub_le_of_le hl (by exact_mod_cast h)

/-- A cube `Q_N(z)` with `|z - c|_∞ + N ≤ M` lies in `Q_M(c)`. -/
private lemma latticeCube_subset_of_le {c z : Site d} {N M : ℕ}
    (h : ∀ i, |z i - c i| + N ≤ M) : latticeCube z N ⊆ latticeCube c M := by
  intro x hx i
  have h1 := hx i
  have h2 := h i
  have h3 := abs_sub_le (x i) (z i) (c i)
  linarith

/-- An open bond in `Q_{4l}(l o)`, based in the infinite cluster, across which the potential
decreases. -/
private lemma exists_openAdj_lt {P : TileParams d} (hd : 1 ≤ d) (hl : 4 ≤ l) (hB : 0 < P.B)
    (hμ : (l : ℝ) ^ P.μ ≤ l / 40) (hM : 4 * l ≤ 2 * l ^ P.B)
    (hreg : IsRegularTile P l (l • outerEnd (witnessFill l w A τ) b) ω)
    (hw : IsAllowedRat ω l w A) (hb : b ∈ edgeBoundary (witnessFill l w A τ))
    (hsep : ∀ a ∈ witnessComp l w A τ, a ∈ A →
      SupSeparated 10 (innerEnd (witnessFill l w A τ) b) a) :
    ∃ a a', a ∈ latticeCube (l • outerEnd (witnessFill l w A τ) b) (4 * l) ∧
      OpenAdj ω a a' ∧ witnessPot l w A τ a' < witnessPot l w A τ a ∧
      a ∈ infiniteCluster ω := by
  set o := outerEnd (witnessFill l w A τ) b with ho
  set u := witnessPot l w A τ with hu
  have hl0 : 0 < l := by omega
  have hl0' : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlZ : (0 : ℤ) ≤ l := Int.natCast_nonneg l
  have hsub : latticeCube (l • o) (4 * l) ⊆ latticeCube (l • o) (2 * l ^ P.B) :=
    latticeCube_mono hM
  have hl4 : (l : ℝ) / 40 ≤ ((l / 4 : ℕ) : ℝ) := by
    have h : l ≤ 4 * (l / 4) + 3 := by omega
    have h' : (l : ℝ) ≤ 4 * ((l / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h
    have : (4 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hctr : ∀ i, ctr l o i = (l : ℤ) * o i + ((l / 2 : ℕ) : ℤ) := fun _ => rfl
  have hcube : latticeCube (ctr l o) (l / 4) ⊆ latticeCube (l • o) (4 * l) := by
    refine latticeCube_subset_of_le fun i => ?_
    rw [nsmul_site_apply, hctr, add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  obtain ⟨x₀, hx₀Q, hx₀⟩ := exists_mem_infiniteCluster_of_isRegularTile hd hreg hl0 hB
    (z := ctr l o) (N := l / 4) (by omega) (hμ.trans hl4) (hcube.trans hsub)
  have hx₀t : tileIndex l x₀ = o := by
    rw [tileIndex_eq_iff hl0]
    intro i
    have h := abs_le.1 (hx₀Q i)
    rw [hctr] at h
    omega
  have hu₀ : u x₀ = 0 := witnessPot_eq_zero_of_tileIndex_eq hb hx₀t
  obtain ⟨y₀, hy₀u, hy₀, hy₀t⟩ := exists_witnessPot_ne_zero hw hb (by norm_num) hsep
  have hpre : IsPreGoodCube ω (l • o) (4 * l) :=
    isPreGoodCube_of_isRegularTile hreg (by push_cast; linarith) hsub
  have hx₀c : ∀ i, 10 * |x₀ i - (l • o) i| ≤ 9 * ((4 * l : ℕ) : ℤ) := by
    intro i
    have h := abs_le.1 (hx₀Q i)
    rw [hctr] at h
    have h' : |x₀ i - (l • o) i| ≤ l := by
      rw [nsmul_site_apply, abs_le]
      omega
    push_cast
    linarith
  have hy₀c : ∀ i, 10 * |y₀ i - (l • o) i| ≤ 9 * ((4 * l : ℕ) : ℤ) := by
    intro i
    have h := abs_sub_mul_le_of_ediv hl0 (hy₀t i)
    rw [nsmul_site_apply]
    push_cast
    linarith
  have hreach := reachable_of_mem_infiniteCluster_of_isPreGoodCube hpre hx₀ hy₀ hx₀c hy₀c
  obtain ⟨a, a', haa', haQ, ha'Q, hxa, hne⟩ := exists_openAdj_ne_of_reachable (f := u) hreach
    (by rw [hu₀]; exact hy₀u.symm)
  have ha : a ∈ infiniteCluster ω := mem_infiniteCluster_of_reachable hxa.symm hx₀
  have ha' : a' ∈ infiniteCluster ω := mem_infiniteCluster_of_openAdj ha haa'
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a', a, ha'Q, haa'.symm, h, ha'⟩
  · exact ⟨a, a', haQ, haa', h, ha⟩

/-- Steps of large drop along a monotone path of the potential near the outer endpoint. -/
private lemma exists_steps (hl : 0 < l) (hw : IsAllowedRat ω l w A)
    (hsep : ∀ a ∈ witnessComp l w A τ, a ∈ A →
      SupSeparated 10 (innerEnd (witnessFill l w A τ) b) a)
    {a a' : Site d} (ha : a ∈ latticeCube (l • outerEnd (witnessFill l w A τ) b) (4 * l))
    (haa' : OpenAdj ω a a') (hlt : witnessPot l w A τ a' < witnessPot l w A τ a)
    (hai : a ∈ infiniteCluster ω) {Φ : Site d → Space d} {E t : ℝ} (ht : 0 < t)
    (hE : E ≤ t / 8)
    (hΦ : ∀ x ∈ latticeCube (l • outerEnd (witnessFill l w A τ) b) (6 * l),
      x ∈ infiniteCluster ω → ∀ y ∈ infiniteCluster ω,
        ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤
          1 / 4 * ‖toEuclidean y - toEuclidean x‖ + E) :
    ∃ L : List (Site d × Site d), ⌊(l : ℝ) / (t + 1)⌋₊ ≤ L.length ∧ L.Nodup ∧
      (∀ s ∈ L, ∀ s' ∈ L, witnessPot l w A τ s.1 = witnessPot l w A τ s'.1 → s = s') ∧
      (∀ s ∈ L, ∀ s' ∈ L, witnessPot l w A τ s.2 = witnessPot l w A τ s'.2 → s = s') ∧
      ∀ s ∈ L, OpenAdj ω s.1 s.2 ∧ witnessPot l w A τ s.2 < witnessPot l w A τ s.1 ∧
        s.1 ∈ infiniteCluster ω ∧ s.2 ∈ infiniteCluster ω ∧
        s.1 ∈ latticeCube (l • outerEnd (witnessFill l w A τ) b) (5 * l + 1) ∧
        s.2 ∈ latticeCube (l • outerEnd (witnessFill l w A τ) b) (5 * l + 1) ∧
        t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ s.1 - Φ s.2‖ := by
  set o := outerEnd (witnessFill l w A τ) b with ho
  have hU : ∀ z ∈ siteCubeAt (l • o) (5 * l), laplacian ω (witnessPot l w A τ) z = 0 := by
    intro z hz
    refine laplacian_witnessPot_eq_zero hw hsep fun i => ?_
    have h := abs_tileIndex_sub_le_of_mem hl (m := 5) (fun c => mem_siteCubeAt.1 hz c) i
    push_cast at h ⊢
    linarith
  have hD : ∀ z, z ∉ latticeCube (l • o) (5 * l) →
      (l : ℝ) ≤ ‖toEuclidean z - toEuclidean a‖ := by
    intro z hz
    obtain ⟨i, hi⟩ : ∃ i, ¬ |z i - (l • o) i| ≤ ((5 * l : ℕ) : ℤ) := not_forall.1 hz
    have h1 := ha i
    have h3 := abs_sub_le (z i) (a i) ((l • o) i)
    have h2 : (l : ℤ) ≤ |z i - a i| := by
      push_cast at hi h1
      linarith
    rw [← dist_eq_norm]
    refine le_trans ?_ (abs_sub_apply_le_dist z a i)
    exact_mod_cast h2
  have hΦ' : ∀ x y, (openGraph ω).Reachable a x → (openGraph ω).Reachable a y →
      x ∈ latticeCube (l • o) (5 * l + 1) → y ∈ latticeCube (l • o) (5 * l + 1) →
      ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤
        1 / 4 * ‖toEuclidean y - toEuclidean x‖ + E := fun x y hx hy hxQ _ =>
    hΦ x (latticeCube_mono (by omega) hxQ) (mem_infiniteCluster_of_reachable hx.symm hai) y
      (mem_infiniteCluster_of_reachable hy.symm hai)
  obtain ⟨L, hlen, hnd, h1, h2, hL⟩ := exists_steps_of_harmonic hU
    (latticeCube_mono (by omega) ha) haa' hlt hD ht hE hΦ'
  refine ⟨L, hlen, hnd, h1, h2, fun s hs => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hL s hs
  exact ⟨g1, g2, mem_infiniteCluster_of_reachable g3.symm hai,
    mem_infiniteCluster_of_reachable g4.symm hai, g5, g6, g7⟩

/-- A bond carrying a step inherits the properties of both endpoints of the step. -/
private lemma bond_props {S : Site d → Prop} {u : Site d → ℝ} {Φ : Site d → Space d}
    {e : Bond d} {s : Site d × Site d}
    (h : (e.1 = s.1 ∧ e.1 + unitVec e.2 = s.2) ∨ (e.1 = s.2 ∧ e.1 + unitVec e.2 = s.1))
    (h₁ : S s.1) (h₂ : S s.2) (hlt : u s.2 < u s.1) :
    S e.1 ∧ S (e.1 + unitVec e.2) ∧ bondDiff u e ≠ 0 ∧
      ‖Φ e.1 - Φ (e.1 + unitVec e.2)‖ = ‖Φ s.1 - Φ s.2‖ := by
  unfold bondDiff
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [hb, ha]
  · exact ⟨h₁, h₂, sub_ne_zero.2 hlt.ne', rfl⟩
  · exact ⟨h₂, h₁, sub_ne_zero.2 hlt.ne, norm_sub_rev _ _⟩

/-- Distinct open bonds that carry steps of large drop and lie off the tile of the outer
endpoint. -/
private lemma exists_bonds (hl : 0 < l) (hw : IsAllowedRat ω l w A)
    (hb : b ∈ edgeBoundary (witnessFill l w A τ))
    (hsep : ∀ a ∈ witnessComp l w A τ, a ∈ A →
      SupSeparated 10 (innerEnd (witnessFill l w A τ) b) a)
    {a a' : Site d} (ha : a ∈ latticeCube (l • outerEnd (witnessFill l w A τ) b) (4 * l))
    (haa' : OpenAdj ω a a') (hlt : witnessPot l w A τ a' < witnessPot l w A τ a)
    (hai : a ∈ infiniteCluster ω) {Φ : Site d → Space d} {E t : ℝ} (ht : 0 < t)
    (hE : E ≤ t / 8)
    (hΦ : ∀ x ∈ latticeCube (l • outerEnd (witnessFill l w A τ) b) (6 * l),
      x ∈ infiniteCluster ω → ∀ y ∈ infiniteCluster ω,
        ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤
          1 / 4 * ‖toEuclidean y - toEuclidean x‖ + E) :
    ∃ B : Finset (Bond d), ⌊(l : ℝ) / (t + 1)⌋₊ - 2 ≤ B.card ∧ ∀ e ∈ B, ω e = true ∧
      e.1 ∈ infiniteCluster ω ∧ e.1 + unitVec e.2 ∈ infiniteCluster ω ∧
      bondDiff (witnessPot l w A τ) e ≠ 0 ∧
      e.1 ∈ latticeCube (l • outerEnd (witnessFill l w A τ) b) (5 * l + 1) ∧
      tileIndex l e.1 ≠ outerEnd (witnessFill l w A τ) b ∧
      t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ e.1 - Φ (e.1 + unitVec e.2)‖ := by
  set o := outerEnd (witnessFill l w A τ) b with ho
  obtain ⟨L, hlen, hnd, h1, h2, hL⟩ := exists_steps hl hw hsep ha haa' hlt hai ht hE hΦ
  obtain ⟨B, hB, hBe⟩ := exists_finset_bonds_of_steps (ω := ω) (Z := {x | tileIndex l x = o})
    (fun z hz => witnessPot_eq_zero_of_tileIndex_eq hb hz) hnd h1 h2
    fun s hs => ⟨(hL s hs).1, (hL s hs).2.1⟩
  refine ⟨B, by omega, fun e he => ?_⟩
  obtain ⟨s, hs, hs1, hs2, hωe, hes⟩ := hBe e he
  obtain ⟨-, hlt', hi1, hi2, hQ1, hQ2, hdrop⟩ := hL s hs
  obtain ⟨⟨k1, k2, k3⟩, ⟨k2', -, -⟩, hdiff, hnorm⟩ := bond_props (Φ := Φ)
    (S := fun x => x ∈ infiniteCluster ω ∧ x ∈ latticeCube (l • o) (5 * l + 1) ∧
      tileIndex l x ≠ o) hes ⟨hi1, hQ1, hs1⟩ ⟨hi2, hQ2, hs2⟩ hlt'
  exact ⟨hωe, k1, k2', hdiff, k2, k3, hnorm ▸ hdrop⟩

end Aux

/-- **Good candidate bonds at far regular boundary bonds** in the concrete setup, with proximity
`10` and `⌊l / (t + 1)⌋ - 2` candidate bonds, for `40 l^μ ≤ n ≤ l`, `K T₀ ≤ t / 8` and
`0 < thr ≤ t / (2 (2t + 3)^d)`. -/
theorem exists_edgeLetters (hd : 2 ≤ d) (P : TileParams d) (ha : 0 < P.a) (hθ : 0 < P.θ) :
    ∃ KΦ TΦ : ℝ, 0 ≤ KΦ ∧ ∀ (p : unitInterval) (k K₀ : ℕ) (hk : 0 < k) (thr t : ℝ) (n : ℕ),
      400 ≤ side d k → 2 ≤ P.B → 0 ≤ P.μ → 2 * P.μ ≤ P.B → 0 ≤ P.Cg →
      2 * (8 * d * side d k) ≤ side d k ^ P.B →
      TΦ ≤ 10 * (side d k : ℝ) ^ P.μ → 40 * (side d k : ℝ) ^ P.μ ≤ n → n ≤ side d k →
      0 < t → KΦ * (10 * (side d k : ℝ) ^ P.μ) ≤ t / 8 →
      0 < thr → thr ≤ t / (2 * (2 * t + 3) ^ d) →
      (setup P p k K₀ hk thr).EdgeLetters 10 (⌊(side d k : ℝ) / (t + 1)⌋₊ - 2) := by
  obtain ⟨KΦ, TΦ, hKΦ, -, hlift⟩ := exists_norm_lift_sub_le hd ha hθ P.C₀
    (tileGreenConstant d P.Cg)
  refine ⟨KΦ, TΦ, hKΦ, ?_⟩
  intro p k K₀ hk thr t n hl hB hμ hμB hCg hN hTΦ hnμ hnl ht hKt hthr0 hthr ω w A τ b hω hw hb
    hreg hsep
  have hE := goodEnv_of_mem_envSet hω
  have hd1 : 1 ≤ d := by omega
  have hB0 : 0 < P.B := by omega
  have hl0 : 0 < side d k := side_pos hk
  have hreg' : IsRegularTile P (side d k)
      (side d k • outerEnd (witnessFill (side d k) w A τ) b) ω :=
    hreg (outerEnd (witnessFill (side d k) w A τ) b) fun i => by
      rw [abs_sub_comm]
      exact (latticeAdj_innerEnd_outerEnd _ b).abs_sub_le_one i
  have hlR : (400 : ℝ) ≤ side d k := by exact_mod_cast hl
  have hμ1 : (1 : ℝ) ≤ (side d k : ℝ) ^ P.μ := Real.one_le_rpow (by linarith) hμ
  have hnR : (n : ℝ) ≤ side d k := by exact_mod_cast hnl
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have h8 : 8 * side d k ≤ 8 * d * side d k := by
    gcongr
    omega
  have hM : 8 * side d k ≤ 2 * side d k ^ P.B := by omega
  obtain ⟨a, a', haQ, haa', hlt, hai⟩ := exists_openAdj_lt hd1 (by omega) hB0
    (by linarith) (by omega) hreg' hw hb hsep
  obtain ⟨T, hT, hgood⟩ := exists_hasGreenAsymptotics_of_reg hd hl hB hμ hμB hCg hN hω hreg'
  obtain ⟨Φ, hΦ⟩ := hE.2.2.2.2.1
  have hg := isNormalizedGreenFunction_normalizedGreen hE.1
  obtain ⟨B, hBcard, hBe⟩ := exists_bonds hl0 hw hb hsep haQ haa' hlt hai ht hKt
    fun x hx hxi y hy => hlift ω _ T hg hT x _ hTΦ
      (hgood x (dist_ctr_le_of_mem_latticeCube hx)) hxi 0 Φ hΦ y hy
  refine hBcard.trans (card_le_card_filter_isGoodLetter fun e he => ?_)
  obtain ⟨hωe, he1, he2, hdiff, hQ, hne, hdrop⟩ := hBe e he
  refine ⟨isGoodLetter_of_drop hn2 (by linarith) hnl hM hω hreg' hωe he1 hdiff
    (latticeCube_mono (by omega) hQ) hthr0 ?_, exists_letter_eq hd1 e.2 (fun c => ?_) hne⟩
  · rw [liftDrop_eq hE.2.2.2.1 hΦ he1 he2]
    linarith
  · exact_mod_cast abs_tileIndex_sub_le_of_mem hl0 (m := 6) (latticeCube_mono (by omega) hQ) c

end PerimConcrete

end SandpileBall
