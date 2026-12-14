import SandpilePercolationBall.Percolation.PerimBound
import SandpilePercolationBall.Combinatorics.ThinExtensionGeometry

/-!
# The pole family of the perimeter bound

For a set `E` of `N` bonds (in the application, the boundary of a filled thickening) we list the
possible pairs `(T, R)` of pole sites and reduction sites of a certificate (`perimPoles`):

* (first line of (perim)) `T` the sites of a set of tiles within sup distance five of the base
  points of `E`, and `R = ∅`;
* (second line of (perim)) for cubes of radius `M ≤ N` about centres `Y` on the row of a bond
  `b ∈ E`, at most `N` steps from its base point, `T` the sites of the tiles of the outer layers
  of the cubes and `R` the sites of the tiles of the cubes of radius `M - 1` (`cubePoles`).

There are at most `3 Λ_T ^ N` such pairs, with `Λ_T = 16 · 2 ^ (11 ^ d)` (`card_perimPoles_le`).
We also count the sites of tiles (`card_tileSites_le`) and the layers of boxes
(`card_boxFinsetAt_sdiff_le`).
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Tiles as sets of sites -/

/-- The sites of the tile of side `l` with index `o`: the box `l • o + [0, l)^d`. -/
def tileBox (l : ℕ) (o : Site d) : Finset (Site d) :=
  Fintype.piFinset fun i => Ico ((l : ℤ) * o i) (l * o i + l)

theorem mem_tileBox {l : ℕ} (hl : 0 < l) {o x : Site d} : x ∈ tileBox l o ↔ tileIndex l x = o := by
  rw [tileIndex_eq_iff hl]
  simp only [tileBox, Fintype.mem_piFinset, mem_Ico]

theorem card_tileBox (l : ℕ) (o : Site d) : #(tileBox l o) = l ^ d := by
  rw [tileBox, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => l) fun i _ => by rw [Int.card_Ico]; omega]
  simp

/-- The sites of the tiles of side `l` with indices in `X`. -/
def tileSites (l : ℕ) (X : Finset (Site d)) : Finset (Site d) := X.biUnion (tileBox l)

theorem mem_tileSites {l : ℕ} (hl : 0 < l) {X : Finset (Site d)} {x : Site d} :
    x ∈ tileSites l X ↔ tileIndex l x ∈ X := by
  simp only [tileSites, mem_biUnion, mem_tileBox hl, exists_eq_right']

theorem card_tileSites_le (l : ℕ) (X : Finset (Site d)) : #(tileSites l X) ≤ l ^ d * #X := by
  refine card_biUnion_le.trans ?_
  rw [mul_comm]
  exact (sum_le_card_nsmul _ _ (l ^ d) fun o _ => (card_tileBox l o).le).trans (by simp)

/-! ### Layers of boxes -/

/-- `(a + h)^d ≤ a^d + d h (a + h)^(d - 1)`. -/
theorem pow_add_le_pow_add_mul (a h d : ℕ) : (a + h) ^ d ≤ a ^ d + d * h * (a + h) ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ e ih =>
    rcases e with _ | e
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 : (a + h) ^ (e + 1) * a ≤ (a ^ (e + 1) + (e + 1) * h * (a + h) ^ e) * a :=
        Nat.mul_le_mul_right a ih
      have h2 : (a + h) ^ e * a ≤ (a + h) ^ (e + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_add_right a h)
      have h3 : (e + 1) * h * ((a + h) ^ e * a) ≤ (e + 1) * h * (a + h) ^ (e + 1) :=
        Nat.mul_le_mul_left _ h2
      calc (a + h) ^ (e + 1 + 1) = (a + h) ^ (e + 1) * a + (a + h) ^ (e + 1) * h := by ring
        _ ≤ a ^ (e + 1 + 1) + (e + 1) * h * (a + h) ^ (e + 1) + (a + h) ^ (e + 1) * h := by
          have : (a ^ (e + 1) + (e + 1) * h * (a + h) ^ e) * a
              = a ^ (e + 1 + 1) + (e + 1) * h * ((a + h) ^ e * a) := by ring
          omega
        _ = a ^ (e + 1 + 1) + (e + 1 + 1) * h * (a + h) ^ (e + 1) := by ring

private theorem card_boxFinsetAt_perim (z : Site d) (r : ℕ) :
    #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- The layer between the boxes of radii `r` and `r + h` about `y` has at most
`d (2h) (2(r + h) + 1)^(d - 1)` sites. -/
theorem card_boxFinsetAt_sdiff_le (y : Site d) (r h : ℕ) :
    #(boxFinsetAt y (r + h) \ boxFinsetAt y r) ≤ d * (2 * h) * (2 * (r + h) + 1) ^ (d - 1) := by
  have hsub : boxFinsetAt y r ⊆ boxFinsetAt y (r + h) := by
    intro x hx
    rw [mem_boxFinsetAt] at hx ⊢
    intro i
    have := hx i
    push_cast
    linarith
  have h1 := card_sdiff_add_card_eq_card hsub
  rw [card_boxFinsetAt_perim, card_boxFinsetAt_perim] at h1
  have h2 := pow_add_le_pow_add_mul (2 * r + 1) (2 * h) d
  have h3 : 2 * r + 1 + 2 * h = 2 * (r + h) + 1 := by ring
  rw [h3] at h2
  rw [mul_assoc] at h2 ⊢
  omega

/-! ### The pole family -/

/-- The tiles within sup distance five of the base point of a bond of `E`. -/
def nearTiles (E : Finset (Bond d)) : Finset (Site d) :=
  (E.image Prod.fst).biUnion fun x => boxFinsetAt x 5

theorem card_nearTiles_le (E : Finset (Bond d)) : #(nearTiles E) ≤ 11 ^ d * #E := by
  refine card_biUnion_le.trans ?_
  have h1 : ∀ x ∈ E.image Prod.fst, #(boxFinsetAt x 5) ≤ 11 ^ d := fun x _ => by
    rw [card_boxFinsetAt_perim]
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ card_image_le

/-- The sites on the line through the base point of the bond `b` in its direction, at distance at
most `N` from the base point. -/
def rowCands (b : Bond d) (N : ℕ) : Finset (Site d) :=
  (Icc (-(N : ℤ)) N).image fun k => b.1 + k • unitVec b.2

theorem card_rowCands_le (b : Bond d) (N : ℕ) : #(rowCands b N) ≤ 2 * N + 1 := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

/-- The pole sites and reduction sites of the cubes of radius `M` about the centres `Y`: the sites
of the tiles of the outer layers of the cubes, and the sites of the tiles of the cubes of radius
`M - 1`. -/
def cubePoles (l M : ℕ) (Y : Finset (Site d)) : Finset (Site d) × Finset (Site d) :=
  (tileSites l (Y.biUnion fun y => boxFinsetAt y M \ boxFinsetAt y (M - 1)),
    tileSites l (Y.biUnion fun y => boxFinsetAt y (M - 1)))

/-- **The pole family** of a set `E` of `N` bonds: the sites of a set of tiles within sup
distance five of the base points of `E`, without reduction sites; and the pole and reduction
sites of the cubes of radius `M ≤ N` about centres on the row of a bond of `E`, at most `N` steps
from its base point. -/
def perimPoles (l : ℕ) (E : Finset (Bond d)) : Finset (Finset (Site d) × Finset (Site d)) :=
  (nearTiles E).powerset.image (fun X => (tileSites l X, ∅)) ∪
    E.biUnion fun b => (range (#E + 1)).biUnion fun M =>
      (rowCands b #E).powerset.image fun Y => cubePoles l M Y

/-- The growth rate of the number of pole choices. -/
def perimΛT (d : ℕ) : ℕ := 16 * 2 ^ 11 ^ d

theorem one_le_perimΛT (d : ℕ) : 1 ≤ perimΛT d := by
  unfold perimΛT
  have : 0 < 2 ^ 11 ^ d := by positivity
  omega

/-- **Counting the poles.** A set of `N` bonds has at most `3 Λ_T ^ N` pole choices. -/
theorem card_perimPoles_le (l : ℕ) (E : Finset (Bond d)) :
    #(perimPoles l E) ≤ 3 * perimΛT d ^ #E := by
  set N := #E with hN
  have hP : 1 ≤ 2 ^ 11 ^ d := Nat.one_le_two_pow
  have hA : #((nearTiles E).powerset.image (fun X => (tileSites l X, (∅ : Finset (Site d)))))
      ≤ (2 ^ 11 ^ d) ^ N := by
    refine card_image_le.trans ?_
    rw [card_powerset, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (card_nearTiles_le E)
  have hrow : ∀ b ∈ E, ∀ M ∈ range (N + 1),
      #((rowCands b N).powerset.image fun Y => cubePoles l M Y) ≤ 2 ^ (2 * N + 1) := by
    intro b _ M _
    refine card_image_le.trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) (card_rowCands_le b N)
  have hB : #(E.biUnion fun b => (range (N + 1)).biUnion fun M =>
      (rowCands b N).powerset.image fun Y => cubePoles l M Y) ≤
        N * ((N + 1) * 2 ^ (2 * N + 1)) := by
    refine card_biUnion_le.trans ?_
    have : ∀ b ∈ E, #((range (N + 1)).biUnion fun M =>
        (rowCands b N).powerset.image fun Y => cubePoles l M Y) ≤ (N + 1) * 2 ^ (2 * N + 1) :=
      fun b hb => card_biUnion_le.trans <| by
        refine (sum_le_card_nsmul _ _ _ (hrow b hb)).trans ?_
        simp
    exact (sum_le_card_nsmul _ _ _ this).trans (by simp [hN])
  have hN2 : N * (N + 1) ≤ 2 ^ N * 2 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    exact Nat.mul_le_mul h1.le h1
  have hB2 : N * ((N + 1) * 2 ^ (2 * N + 1)) ≤ 2 * 16 ^ N := by
    have e : 2 ^ N * 2 ^ N * 2 ^ (2 * N + 1) = 2 * 16 ^ N := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_succ']
      congr 1
      ring
    calc N * ((N + 1) * 2 ^ (2 * N + 1)) = N * (N + 1) * 2 ^ (2 * N + 1) := by ring
      _ ≤ 2 ^ N * 2 ^ N * 2 ^ (2 * N + 1) := Nat.mul_le_mul_right _ hN2
      _ = 2 * 16 ^ N := e
  have hpow : ∀ c : ℕ, c ≤ 16 → c ^ N ≤ (16 * 2 ^ 11 ^ d) ^ N := fun c hc =>
    Nat.pow_le_pow_left (hc.trans (Nat.le_mul_of_pos_right _ hP)) N
  have hpow2 : (2 ^ 11 ^ d) ^ N ≤ (16 * 2 ^ 11 ^ d) ^ N :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by norm_num)) N
  have hU := card_union_le ((nearTiles E).powerset.image (fun X => (tileSites l X, ∅)))
    (E.biUnion fun b => (range (N + 1)).biUnion fun M =>
      (rowCands b N).powerset.image fun Y => cubePoles l M Y)
  have h16 := hpow 16 le_rfl
  unfold perimΛT
  unfold perimPoles
  rw [← hN]
  omega

end SandpileBall
