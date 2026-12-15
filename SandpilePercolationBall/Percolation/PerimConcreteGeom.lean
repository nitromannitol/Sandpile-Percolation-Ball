import SandpilePercolationBall.Percolation.PerimInputsVisible

/-!
# Candidate bonds around a tile

The tile of index `o` is `l o + [0, l)^d`, with center `ctr l o = l o + ⌊l/2⌋ (1, …, 1)`. Let
`m ∣ l`. Bonds are grouped into classes as at the end of Section 6.3, with modulus `m`: a class is a
pair `(i, r)` of a direction `i` and a residue `r ∈ [0, m)^d` (`ClassIdx d m`, `d m^d` classes).

* The candidate bonds of class `(i, r)` at `o` (`letterOf`) are the bonds `(y, i)` whose base
  point `y` lies in one of the tiles `o + δ`, `δ ∈ [-6, 6]^d \ {0}`, with `y ≡ l o + r` modulo
  `m` coordinatewise. Such a bond is indexed by `δ` (encoded in `[0, 12]^d` as `δ + 6`) and
  `j ∈ [0, l/m)^d`, its base point being `l (o + δ) + r + m j` (`letterBase`).
* The zone of `o` is the set of bonds with base point in the cube `Q_{8l}(l o)`.
* The observed sites of `o` are the sites at Euclidean distance less than `l / 10` from the
  center.

Candidate bonds of one class at `o` have base points congruent modulo `m`, hence at sup distance
at least `m`. Every candidate bond lies in the zone, at Euclidean distance between `l / 2` and
`7 d l` from the center. The zones of tiles at sup distance more than `16` are disjoint.
-/

namespace SandpileBall

namespace PerimConcrete

open Finset

variable {d : ℕ}

/-- The exponent of the class modulus `m = k^{expM d}`. -/
def expM (d : ℕ) : ℕ := 4 * (4 * d + 1)

/-- The exponent of the tile side `l = k^{expL d}`. -/
def expL (d : ℕ) : ℕ := 8 * d * expM d

/-- The classes of candidate bonds: a direction and a residue modulo `m`. -/
abbrev ClassIdx (d m : ℕ) := Fin d × (Fin d → Fin m)

/-- The candidate bonds of a class: a tile offset `δ - 6 ∈ [-6, 6]^d \ {0}` and a point
`j ∈ [0, r)^d`. -/
abbrev LetterIdx (d r : ℕ) := {δ : Fin d → Fin 13 // δ ≠ fun _ => 6} × (Fin d → Fin r)

/-- The base point `l (o + δ - 6) + r + m j` of a candidate bond. -/
def letterBase (l m : ℕ) (o : Site d) (δ : Fin d → Fin 13) (r : Fin d → Fin m)
    (j : Fin d → Fin (l / m)) : Site d :=
  fun c => (l : ℤ) * (o c + (δ c : ℤ) - 6) + (r c : ℤ) + (m : ℤ) * (j c : ℤ)

/-- The observation center `l o + ⌊l/2⌋ (1, …, 1)` of the tile `o`. -/
def ctr (l : ℕ) (o : Site d) : Site d := fun c => (l : ℤ) * o c + ((l / 2 : ℕ) : ℤ)

/-- The candidate bond of class `κ` and index `k` at the tile `o`. -/
def letterOf (l m : ℕ) (o : Site d) (κ : ClassIdx d m) (k : LetterIdx d (l / m)) : Bond d :=
  (letterBase l m o k.1.1 κ.2 k.2, κ.1)

/-- The zone of the tile `o`: the bonds with base point in `Q_{8l}(l o)`. -/
def zone (l : ℕ) (o : Site d) : Finset (Bond d) := siteCubeAt (l • o) (8 * l) ×ˢ univ

open Classical in
/-- The observed sites of the tile `o`: the sites at distance less than `l / 10` from the
center. -/
noncomputable def obsSites (l : ℕ) (o : Site d) : Finset (Site d) :=
  (siteCubeAt (ctr l o) ⌈(l : ℝ) / 10⌉₊).filter
    fun x => dist (toEuclidean x) (toEuclidean (ctr l o)) < (l : ℝ) / 10

private lemma smul_apply_site (l : ℕ) (o : Site d) (c : Fin d) : (l • o) c = (l : ℤ) * o c := by
  simp

private lemma res_bound {l m : ℕ} (r : Fin m) (j : Fin (l / m)) :
    0 ≤ (r : ℤ) + m * j ∧ (r : ℤ) + m * j < l := by
  have h1 : (r : ℕ) < m := r.2
  have h2 : (j : ℕ) + 1 ≤ l / m := j.2
  have h3 : m * (l / m) ≤ l := Nat.mul_div_le l m
  have h4 : m * ((j : ℕ) + 1) ≤ m * (l / m) := Nat.mul_le_mul_left m h2
  have h5 : m * ((j : ℕ) + 1) = m * j + m := by ring
  refine ⟨by positivity, ?_⟩
  have : (r : ℕ) + m * j < l := by linarith
  exact_mod_cast this

private lemma letterBase_sub (l m : ℕ) (o : Site d) (δ : Fin d → Fin 13) (r : Fin d → Fin m)
    (j : Fin d → Fin (l / m)) (c : Fin d) :
    letterBase l m o δ r j c - (l • o) c =
      (l : ℤ) * ((δ c : ℤ) - 6) + ((r c : ℤ) + m * j c) := by
  simp only [letterBase, smul_apply_site]
  ring

private lemma letterBase_sub_bounds (l m : ℕ) (o : Site d) (δ : Fin d → Fin 13)
    (r : Fin d → Fin m) (j : Fin d → Fin (l / m)) (c : Fin d) :
    -(6 * (l : ℤ)) ≤ letterBase l m o δ r j c - (l • o) c ∧
      letterBase l m o δ r j c - (l • o) c < 7 * l := by
  have h := letterBase_sub l m o δ r j c
  have hr := res_bound (r c) (j c)
  have hδ := (δ c).2
  have h1 : (l : ℤ) * ((δ c : ℤ) - 6) ≤ l * 6 :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h2 : (l : ℤ) * (-6) ≤ l * ((δ c : ℤ) - 6) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  constructor <;> linarith

private lemma ctr_apply (l : ℕ) (o : Site d) (c : Fin d) :
    ctr l o c = (l • o) c + ((l / 2 : ℕ) : ℤ) := by
  simp [ctr]

private lemma cast_abs_le_dist (x y : Site d) (c : Fin d) :
    ((|x c - y c| : ℤ) : ℝ) ≤ dist (toEuclidean x) (toEuclidean y) := by
  simpa [Int.cast_abs] using abs_sub_apply_le_dist x y c

theorem mem_zone {l : ℕ} {o : Site d} {b : Bond d} :
    b ∈ zone l o ↔ b.1 ∈ latticeCube (l • o) (8 * l) := by
  simp only [zone, mem_product, mem_siteCubeAt, mem_univ, and_true, latticeCube,
    Set.mem_ofPred_eq]

theorem letterBase_mem_latticeCube (l m : ℕ) (o : Site d) (δ : Fin d → Fin 13)
    (r : Fin d → Fin m) (j : Fin d → Fin (l / m)) :
    letterBase l m o δ r j ∈ latticeCube (l • o) (7 * l) := by
  intro c
  have h := letterBase_sub_bounds l m o δ r j c
  rw [abs_le]
  push_cast
  constructor <;> linarith

theorem letterOf_mem_zone (l m : ℕ) (o : Site d) (κ : ClassIdx d m) (k : LetterIdx d (l / m)) :
    letterOf l m o κ k ∈ zone l o := by
  rw [mem_zone]
  intro c
  have h := letterBase_sub_bounds l m o k.1.1 κ.2 k.2 c
  change |letterBase l m o k.1.1 κ.2 k.2 c - (l • o) c| ≤ ((8 * l : ℕ) : ℤ)
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-- The base point of a candidate bond lies in the tile `o + δ - 6`. -/
theorem tileIndex_letterBase {l m : ℕ} (hl : 0 < l) (o : Site d) (δ : Fin d → Fin 13)
    (r : Fin d → Fin m) (j : Fin d → Fin (l / m)) :
    tileIndex l (letterBase l m o δ r j) = fun c => o c + (δ c : ℤ) - 6 := by
  rw [tileIndex_eq_iff hl]
  intro c
  have hr := res_bound (r c) (j c)
  simp only [letterBase]
  constructor <;> linarith

/-- A candidate bond determines its class and its index. -/
theorem letterOf_inj {l m : ℕ} (hl : 0 < l) {o : Site d} {κ κ' : ClassIdx d m}
    {k k' : LetterIdx d (l / m)} (h : letterOf l m o κ k = letterOf l m o κ' k') :
    κ = κ' ∧ k = k' := by
  have hb : letterBase l m o k.1.1 κ.2 k.2 = letterBase l m o k'.1.1 κ'.2 k'.2 :=
    congrArg Prod.fst h
  have hi : κ.1 = κ'.1 := congrArg Prod.snd h
  have ht := tileIndex_letterBase hl o k.1.1 κ.2 k.2
  have ht' := tileIndex_letterBase hl o k'.1.1 κ'.2 k'.2
  rw [hb] at ht
  have hδ : k.1.1 = k'.1.1 := by
    funext c
    have h2 : o c + (k.1.1 c : ℤ) - 6 = o c + (k'.1.1 c : ℤ) - 6 :=
      congrFun (ht.symm.trans ht') c
    apply Fin.ext
    omega
  rw [hδ] at hb
  have key : ∀ c, (κ.2 c : ℕ) = κ'.2 c ∧ (k.2 c : ℕ) = k'.2 c := by
    intro c
    have hbc := congrFun hb c
    simp only [letterBase] at hbc
    have hz : (κ.2 c : ℤ) + m * (k.2 c : ℤ) = κ'.2 c + m * (k'.2 c : ℤ) := by linarith
    have hn : (κ.2 c : ℕ) + m * (k.2 c : ℕ) = κ'.2 c + m * (k'.2 c : ℕ) := by exact_mod_cast hz
    have e1 : ((κ.2 c : ℕ) + m * (k.2 c : ℕ)) % m = κ.2 c := by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (κ.2 c).2
    have e2 : ((κ'.2 c : ℕ) + m * (k'.2 c : ℕ)) % m = κ'.2 c := by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (κ'.2 c).2
    rw [hn, e2] at e1
    refine ⟨e1.symm, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left (Fin.pos (κ.2 c)) (by rw [← e1] at hn; linarith)
  exact ⟨Prod.ext hi (funext fun c => Fin.ext (key c).1),
    Prod.ext (Subtype.ext hδ) (funext fun c => Fin.ext (key c).2)⟩

/-- Every bond whose base point lies in a tile at sup distance between `1` and `6` from `o` is a
candidate bond at `o`. -/
theorem exists_letterOf_eq {l m : ℕ} (hl : 0 < l) (hm : 0 < m) (hml : m ∣ l) (o y : Site d)
    (i : Fin d) (hy : ∀ c, |tileIndex l y c - o c| ≤ 6) (hne : tileIndex l y ≠ o) :
    ∃ κ k, letterOf l m o κ k = (y, i) := by
  have hlpos : (0 : ℤ) < l := by exact_mod_cast hl
  have hs : ∀ c, 0 ≤ y c % (l : ℤ) ∧ y c % (l : ℤ) < l := fun c =>
    ⟨Int.emod_nonneg _ hlpos.ne', Int.emod_lt_of_pos _ hlpos⟩
  have hsn : ∀ c, (y c % (l : ℤ)).toNat < l := fun c => by have := hs c; omega
  have hj : ∀ c, (y c % (l : ℤ)).toNat / m < l / m := fun c =>
    Nat.div_lt_div_of_lt_of_dvd hml (hsn c)
  have hδ6 : ∀ c, (tileIndex l y c - o c + 6).toNat < 13 := fun c => by
    have := hy c
    rw [abs_le] at this
    omega
  have hδne : (fun c => (⟨(tileIndex l y c - o c + 6).toNat, hδ6 c⟩ : Fin 13)) ≠ fun _ => 6 := by
    intro h
    apply hne
    funext c
    have h2 : (tileIndex l y c - o c + 6).toNat = 6 := by
      simpa using congrArg Fin.val (congrFun h c)
    omega
  refine ⟨(i, fun c => ⟨(y c % (l : ℤ)).toNat % m, Nat.mod_lt _ hm⟩),
    (⟨fun c => ⟨(tileIndex l y c - o c + 6).toNat, hδ6 c⟩, hδne⟩,
      fun c => ⟨(y c % (l : ℤ)).toNat / m, hj c⟩), ?_⟩
  refine Prod.ext (funext fun c => ?_) rfl
  have hy' := hy c
  rw [abs_le] at hy'
  have e1 := Int.mul_ediv_add_emod (y c) l
  have e2 : (((y c % (l : ℤ)).toNat % m : ℕ) : ℤ) + m * (((y c % (l : ℤ)).toNat / m : ℕ) : ℤ) =
      y c % (l : ℤ) := by
    have := Nat.mod_add_div (y c % (l : ℤ)).toNat m
    have h3 : (((y c % (l : ℤ)).toNat : ℕ) : ℤ) = y c % (l : ℤ) := Int.toNat_of_nonneg (hs c).1
    rw [← h3]
    exact_mod_cast this
  have e3 : (((tileIndex l y c - o c + 6).toNat : ℕ) : ℤ) = tileIndex l y c - o c + 6 :=
    Int.toNat_of_nonneg (by omega)
  have e4 : tileIndex l y c = y c / (l : ℤ) := rfl
  change (l : ℤ) * (o c + (((tileIndex l y c - o c + 6).toNat : ℕ) : ℤ) - 6) +
    (((y c % (l : ℤ)).toNat % m : ℕ) : ℤ) + m * (((y c % (l : ℤ)).toNat / m : ℕ) : ℤ) = y c
  rw [e3, e4]
  rw [e4] at e3
  linarith

/-- Distinct candidate bonds of one class have base points at sup distance at least `m`. -/
theorem exists_le_abs_sub_letterBase {l m : ℕ} (hl : 0 < l) (hml : m ∣ l) (o : Site d)
    {δ δ' : Fin d → Fin 13} (r : Fin d → Fin m) {j j' : Fin d → Fin (l / m)}
    (hne : (δ, j) ≠ (δ', j')) :
    ∃ c, (m : ℤ) ≤ |letterBase l m o δ r j c - letterBase l m o δ' r j' c| := by
  by_contra hcon
  push Not at hcon
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hml hl
  obtain ⟨q, hq⟩ := hml
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  have hlm : l / m = q := by rw [hq, Nat.mul_div_cancel_left _ hm]
  have hlq : (l : ℤ) = m * q := by exact_mod_cast hq
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hq' : (0 : ℤ) < q := by exact_mod_cast hqpos
  have key : ∀ c, δ c = δ' c ∧ (j c : ℕ) = j' c := by
    intro c
    have hjc : (j c : ℕ) < q := lt_of_lt_of_eq (j c).2 hlm
    have hjc' : (j' c : ℕ) < q := lt_of_lt_of_eq (j' c).2 hlm
    have hd : letterBase l m o δ r j c - letterBase l m o δ' r j' c =
        m * (q * ((δ c : ℤ) - δ' c) + ((j c : ℤ) - j' c)) := by
      simp only [letterBase, hlq]
      ring
    have h0 : letterBase l m o δ r j c - letterBase l m o δ' r j' c = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨_, hd⟩ (hcon c)
    rw [hd] at h0
    have h1 : q * ((δ c : ℤ) - δ' c) + ((j c : ℤ) - j' c) = 0 :=
      (mul_eq_zero.1 h0).resolve_left hm'.ne'
    have h2 : ((j c : ℤ) - j' c) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := q) ⟨-((δ c : ℤ) - δ' c), by linarith⟩ ?_
      rw [abs_lt]
      constructor <;> omega
    have h3 : q * ((δ c : ℤ) - δ' c) = 0 := by linarith
    have h4 : (δ c : ℤ) - δ' c = 0 := (mul_eq_zero.1 h3).resolve_left hq'.ne'
    exact ⟨Fin.ext (by omega), by omega⟩
  exact hne (Prod.ext (funext fun c => (key c).1) (funext fun c => Fin.ext (key c).2))

/-- Candidate bonds lie at distance at least `l / 2` from the center. -/
theorem le_dist_letterBase_ctr {l m : ℕ} (hl : 0 < l) (o : Site d) {δ : Fin d → Fin 13}
    (hδ : δ ≠ fun _ => 6) (r : Fin d → Fin m) (j : Fin d → Fin (l / m)) :
    (l : ℝ) / 2 ≤ dist (toEuclidean (letterBase l m o δ r j)) (toEuclidean (ctr l o)) := by
  obtain ⟨c, hc⟩ : ∃ c, δ c ≠ 6 := by
    by_contra hcon
    push Not at hcon
    exact hδ (funext hcon)
  have hc' : (δ c : ℕ) ≠ 6 := fun h => hc (Fin.ext h)
  have h := letterBase_sub l m o δ r j c
  have hr := res_bound (r c) (j c)
  have hcc := ctr_apply l o c
  have hz : (l : ℤ) ≤ 2 * |letterBase l m o δ r j c - ctr l o c| := by
    have hlt := le_abs_self (letterBase l m o δ r j c - ctr l o c)
    have hnl := neg_le_abs (letterBase l m o δ r j c - ctr l o c)
    rcases lt_or_gt_of_ne hc' with h6 | h6
    · have h1 : (l : ℤ) * ((δ c : ℤ) - 6) ≤ l * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · have h1 : (l : ℤ) * 1 ≤ l * ((δ c : ℤ) - 6) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
  have h1 := cast_abs_le_dist (letterBase l m o δ r j) (ctr l o) c
  have h2 : ((l : ℤ) : ℝ) ≤ ((2 * |letterBase l m o δ r j c - ctr l o c| : ℤ) : ℝ) :=
    Int.cast_le.2 hz
  push_cast at h2 h1
  linarith

/-- Candidate bonds lie at distance at most `7 d l` from the center. -/
theorem dist_letterBase_ctr_le (l m : ℕ) (o : Site d) (δ : Fin d → Fin 13)
    (r : Fin d → Fin m) (j : Fin d → Fin (l / m)) :
    dist (toEuclidean (letterBase l m o δ r j)) (toEuclidean (ctr l o)) ≤ 7 * d * l := by
  have hmem : letterBase l m o δ r j ∈ latticeCube (ctr l o) (7 * l) := by
    intro c
    have h := letterBase_sub_bounds l m o δ r j c
    have hcc := ctr_apply l o c
    rw [abs_le]
    push_cast
    constructor <;> omega
  have h1 := dist_toEuclidean_le_of_mem_latticeCube hmem
  have h2 : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
    have : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
    exact_mod_cast this
  have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  push_cast at h1
  calc _ ≤ Real.sqrt d * (7 * l) := h1
    _ ≤ d * (7 * l) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 7 * d * l := by ring

theorem tileIndex_of_mem_obsSites {l : ℕ} (hl : 0 < l) {o x : Site d}
    (hx : x ∈ obsSites l o) : tileIndex l x = o := by
  simp only [obsSites, mem_filter, mem_siteCubeAt] at hx
  obtain ⟨-, hd⟩ := hx
  rw [tileIndex_eq_iff hl]
  intro c
  have h2 : ((|x c - ctr l o c| : ℤ) : ℝ) < l / 10 := (cast_abs_le_dist x (ctr l o) c).trans_lt hd
  have h3 : 10 * |x c - ctr l o c| < (l : ℤ) := by
    have : (10 : ℝ) * ((|x c - ctr l o c| : ℤ) : ℝ) < l := by linarith
    exact_mod_cast this
  have h4 := le_abs_self (x c - ctr l o c)
  have h5 := neg_le_abs (x c - ctr l o c)
  have hc : ctr l o c = (l : ℤ) * o c + ((l / 2 : ℕ) : ℤ) := rfl
  omega

theorem mem_obsSites_of_mem_clusterBall {l : ℕ} {o x : Site d} {ω : Config d}
    (hx : x ∈ clusterBall ω (ctr l o) ((l : ℝ) / 10)) : x ∈ obsSites l o := by
  obtain ⟨-, hd⟩ := mem_clusterBall.1 hx
  simp only [obsSites, mem_filter, mem_siteCubeAt]
  refine ⟨fun c => ?_, hd⟩
  have h2 : ((|x c - ctr l o c| : ℤ) : ℝ) ≤ ((⌈(l : ℝ) / 10⌉₊ : ℕ) : ℝ) :=
    (cast_abs_le_dist x (ctr l o) c).trans (hd.le.trans (Nat.le_ceil _))
  exact_mod_cast h2

theorem disjoint_zone {l K₀ : ℕ} (hl : 0 < l) (hK : 16 ≤ K₀) {o o' : Site d}
    (h : SupSeparated K₀ o o') : Disjoint (zone l o) (zone l o') := by
  rw [Finset.disjoint_left]
  intro b hb hb'
  obtain ⟨c, hc⟩ := h
  rw [mem_zone] at hb hb'
  have h1 := abs_le.1 (hb c)
  have h2 := abs_le.1 (hb' c)
  simp only [smul_apply_site] at h1 h2
  push_cast at h1 h2
  have hlz : (0 : ℤ) ≤ l := by positivity
  have hK' : (16 : ℤ) ≤ K₀ := by exact_mod_cast hK
  have hl1 : (1 : ℤ) ≤ l := by exact_mod_cast hl
  rcases lt_abs.1 hc with h3 | h3
  · have := mul_le_mul_of_nonneg_left (show (K₀ : ℤ) + 1 ≤ o c - o' c by omega) hlz
    nlinarith
  · have := mul_le_mul_of_nonneg_left (show (K₀ : ℤ) + 1 ≤ -(o c - o' c) by omega) hlz
    nlinarith

theorem le_dist_ctr {l K : ℕ} {o o' : Site d} (h : SupSeparated K o o') :
    ((K : ℝ) + 1) * l ≤ dist (toEuclidean (ctr l o)) (toEuclidean (ctr l o')) := by
  obtain ⟨c, hc⟩ := h
  have h1 := cast_abs_le_dist (ctr l o) (ctr l o') c
  have hd : ctr l o c - ctr l o' c = (l : ℤ) * (o c - o' c) := by
    simp only [ctr]
    ring
  have hl : (0 : ℤ) ≤ l := by positivity
  have h2 : ((K : ℤ) + 1) * l ≤ |ctr l o c - ctr l o' c| := by
    rw [hd, abs_mul, abs_of_nonneg hl]
    have := mul_le_mul_of_nonneg_left (show (K : ℤ) + 1 ≤ |o c - o' c| by omega) hl
    linarith
  have h3 : ((((K : ℤ) + 1) * l : ℤ) : ℝ) ≤ ((|ctr l o c - ctr l o' c| : ℤ) : ℝ) :=
    Int.cast_le.2 h2
  push_cast at h3 h1
  linarith

private lemma abs_ediv_sub_le {l : ℕ} (hl : 0 < l) {x a : ℤ} (h : |x - l * a| ≤ 9 * l) :
    |x / l - a| ≤ 9 := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have e := Int.mul_ediv_add_emod x l
  have s1 := Int.emod_nonneg x hl'.ne'
  have s2 := Int.emod_lt_of_pos x hl'
  rw [abs_le] at h ⊢
  constructor
  · by_contra hcon
    have := mul_le_mul_of_nonneg_left (show x / l ≤ a - 10 by omega) hl'.le
    linarith
  · by_contra hcon
    have := mul_le_mul_of_nonneg_left (show a + 10 ≤ x / l by omega) hl'.le
    linarith

theorem abs_tileIndex_sub_le_of_mem_zone {l : ℕ} (hl : 0 < l) {o : Site d} {b : Bond d}
    (hb : b ∈ zone l o) (i : Fin d) :
    |tileIndex l b.1 i - o i| ≤ 9 ∧ |tileIndex l (b.1 + unitVec b.2) i - o i| ≤ 9 := by
  rw [mem_zone] at hb
  have h1 := abs_le.1 (hb i)
  simp only [smul_apply_site] at h1
  push_cast at h1
  have hl1 : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have hu := abs_le.1 (abs_unitVec_apply_le b.2 i)
  constructor
  · exact abs_ediv_sub_le hl (by rw [abs_le]; constructor <;> linarith)
  · refine abs_ediv_sub_le hl (x := (b.1 + unitVec b.2) i) ?_
    rw [abs_le, Pi.add_apply]
    constructor <;> linarith

end PerimConcrete

end SandpileBall
