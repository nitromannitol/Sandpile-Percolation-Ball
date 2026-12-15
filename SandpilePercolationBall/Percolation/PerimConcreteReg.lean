import SandpilePercolationBall.Percolation.PerimInputsVisible
import SandpilePercolationBall.LocalDensity.PassRegularCube

/-!
# Local properties of regular tiles

Let the tile of center `c` be regular (`IsRegularTile P l c ω`). The tile test at the scale `l`
gives a configuration `ω'` with `GoodCompletion P l c ω'` that agrees with `ω`, and with every
configuration obtained from `ω` by closing a single bond, on the bonds of `bondsNear c (4 l^B)`.
Its connectivity thresholds (`connThreshold`) are at most `l^μ` on the cube `Q_{2 l^B}(c)`, and
all its large cubes are pre-good. Compare the set `Ω_{s,x}(ω)` of Definition 6.7. Hence, for
`N ≥ l^μ` and `Q_N(y) ⊆ Q_{2 l^B}(c)`:

* the cube `Q_N(y)` satisfies `IsPreGoodCube` for `ω`, and for `ω` with any single bond closed;
* if `l, B > 0`, a site of `Q_N(z)` joined inside `Q_N(z)` to a site at distance at least `N / 10`
  lies in the infinite cluster of `ω`, since `ω'` and `ω` have the same infinite cluster on
  `Q_{2 l^B}(c)`. In particular a site `y` with a local label at `Q_N(y)` lies in the infinite
  cluster, and every such cube `Q_N(z)` contains a site of it.

Finally an open path of `ω` with a bond `e` closed, inside a set `Q` of base points of bonds of a
finite set `Z`, is an open path of `ω` restricted to `Z \ {e}`.
-/

namespace SandpileBall

namespace PerimConcrete

variable {d : ℕ} {P : TileParams d} {l : ℕ} {c : Site d} {ω : Config d}

/-- A configuration in `GoodCompletion` that agrees with `ω₀` near `c` has pre-good cubes
`Q_{N'}(y)` for `N' ≥ N` and agrees with `ω₀` on the bonds based in `Q_N(y)`, for `N ≥ l^μ` and
`Q_N(y) ⊆ Q_{2 l^B}(c)`. -/
private lemma goodCompletion_props {ω' ω₀ : Config d} (hG : GoodCompletion P l c ω')
    (hag : ∀ b ∈ bondsNear c ((4 * l ^ P.B : ℕ) : ℝ), ω' b = ω₀ b) {y : Site d} {N : ℕ}
    (hN : (l : ℝ) ^ P.μ ≤ N) (hy : latticeCube y N ⊆ latticeCube c (2 * l ^ P.B)) :
    (∀ N' ≥ N, IsPreGoodCube ω' y N') ∧ ∀ x ∈ latticeCube y N, ∀ i, ω' (x, i) = ω₀ (x, i) := by
  refine ⟨fun N' hN' => ?_, fun x hx i => hag _ (mem_bondsNear_natCast_iff.2 ?_)⟩
  · have hth := (hG.2.2.2 y (hy (center_mem_latticeCube y N))).2.1
    refine isPreGoodCube_of_connThreshold_le (hG.2.2.1 y) ?_
    have h1 : (connThreshold ω' y : ℝ) ≤ N' := hth.trans (hN.trans (by exact_mod_cast hN'))
    exact_mod_cast h1
  · exact latticeCube_mono (by omega) (hy hx)

/-- Cubes in a regular tile are pre-good. -/
theorem isPreGoodCube_of_isRegularTile (hreg : IsRegularTile P l c ω) {y : Site d} {N : ℕ}
    (hN : (l : ℝ) ^ P.μ ≤ N) (hy : latticeCube y N ⊆ latticeCube c (2 * l ^ P.B)) :
    IsPreGoodCube ω y N := by
  have h0 : tileTest P l c ω := by simpa only [pow_zero, one_mul] using hreg 0
  obtain ⟨ω', hG, hag, -⟩ := h0.1.1
  obtain ⟨h1, h2⟩ := goodCompletion_props hG hag hN hy
  exact (isPreGoodCube_congr h2).1 (h1 N le_rfl)

/-- Cubes in a regular tile are pre-good after closing a bond. -/
theorem isPreGoodCube_closeBond_of_isRegularTile (hreg : IsRegularTile P l c ω) (b : Bond d)
    {y : Site d} {N : ℕ} (hN : (l : ℝ) ^ P.μ ≤ N)
    (hy : latticeCube y N ⊆ latticeCube c (2 * l ^ P.B)) : IsPreGoodCube (closeBond b ω) y N := by
  have h0 : tileTest P l c ω := by simpa only [pow_zero, one_mul] using hreg 0
  obtain ⟨ω', hG, hag, -⟩ := h0.1.2 b
  obtain ⟨h1, h2⟩ := goodCompletion_props hG hag hN hy
  exact (isPreGoodCube_congr h2).1 (h1 N le_rfl)

/-- In a regular tile, a site of `Q_N(z)` joined inside `Q_N(z)` to a site at distance at least
`N / 10` lies in the infinite cluster. -/
theorem mem_infiniteCluster_of_isRegularTile (hd : 1 ≤ d) (hreg : IsRegularTile P l c ω)
    (hl : 0 < l) (hB : 0 < P.B) {z x w : Site d} {N : ℕ} (hN1 : 1 ≤ N)
    (hN : (l : ℝ) ^ P.μ ≤ N) (hz : latticeCube z N ⊆ latticeCube c (2 * l ^ P.B))
    (hx : x ∈ latticeCube z N) (hxw : (openGraphIn ω (latticeCube z N)).Reachable x w)
    (hdist : (N : ℝ) / 10 ≤ dist (toEuclidean x) (toEuclidean w)) :
    x ∈ infiniteCluster ω := by
  obtain ⟨ω', hG, hag, hcl⟩ := hreg.exists_goodCompletion hl hB 0
  simp only [pow_zero, one_mul] at hG hag hcl
  obtain ⟨h1, h2⟩ := goodCompletion_props hG (fun b hb => (hag b hb)) hN hz
  have hxω' : x ∈ infiniteCluster ω' :=
    mem_infiniteCluster_of_le_dist hd hN1 h1 hx
      (by rwa [openGraphIn_congr (fun x hx i => (h2 x hx i).symm)] at hxw) hdist
  exact (hcl x (hz hx)).1 hxω'

/-- In a regular tile, a site `y` with a local label at `Q_N(y)` lies in the infinite cluster.
The label says that `y` is joined inside `Q_N(y)` to the boundary of `Q_N(y)`. -/
theorem mem_infiniteCluster_of_localLabel_of_isRegularTile (hd : 1 ≤ d)
    (hreg : IsRegularTile P l c ω) (hl : 0 < l) (hB : 0 < P.B) {y : Site d} {N : ℕ}
    (hN1 : 1 ≤ N) (hN : (l : ℝ) ^ P.μ ≤ N) (hy : latticeCube y N ⊆ latticeCube c (2 * l ^ P.B))
    (hlab : localLabel ω y N y) : y ∈ infiniteCluster ω := by
  obtain ⟨w, hw, i, hi⟩ := hlab
  refine mem_infiniteCluster_of_isRegularTile hd hreg hl hB hN1 hN hy
    (center_mem_latticeCube y N) hw ?_
  have h1 : (N : ℝ) ≤ |(y i : ℝ) - w i| := by
    rw [abs_sub_comm]
    exact_mod_cast hi
  have h2 := abs_sub_apply_le_dist y w i
  have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- In a regular tile, every cube `Q_N(z)` contains a site of the infinite cluster. -/
theorem exists_mem_infiniteCluster_of_isRegularTile (hd : 1 ≤ d) (hreg : IsRegularTile P l c ω)
    (hl : 0 < l) (hB : 0 < P.B) {z : Site d} {N : ℕ} (hN1 : 1 ≤ N) (hN : (l : ℝ) ^ P.μ ≤ N)
    (hz : latticeCube z N ⊆ latticeCube c (2 * l ^ P.B)) :
    ∃ x ∈ latticeCube z N, x ∈ infiniteCluster ω := by
  obtain ⟨c', hc', hcr, -⟩ := isPreGoodCube_of_isRegularTile hreg hN hz
  obtain ⟨yp, hyp, hrp, hpi⟩ := hcr ⟨0, hd⟩ 1 (Or.inl rfl)
  obtain ⟨ym, hym, hrm, hmi⟩ := hcr ⟨0, hd⟩ (-1) (Or.inr rfl)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : ∀ w, (openGraphIn ω (latticeCube z N)).Reachable c' w → (N : ℝ) ≤
      |(c' ⟨0, hd⟩ : ℝ) - w ⟨0, hd⟩| →
      ∃ x ∈ latticeCube z N, x ∈ infiniteCluster ω := fun w hw hge =>
    ⟨c', hc', mem_infiniteCluster_of_isRegularTile hd hreg hl hB hN1 hN hz hc' hw
      ((by linarith : (N : ℝ) / 10 ≤ N).trans (hge.trans (abs_sub_apply_le_dist _ _ _)))⟩
  have hp : (yp ⟨0, hd⟩ : ℝ) = z ⟨0, hd⟩ + N := by exact_mod_cast (by simpa using hpi)
  have hm : (ym ⟨0, hd⟩ : ℝ) = z ⟨0, hd⟩ - N := by
    exact_mod_cast (by simpa [sub_eq_add_neg] using hmi)
  by_cases hcase : (N : ℝ) ≤ |(c' ⟨0, hd⟩ : ℝ) - yp ⟨0, hd⟩|
  · exact key yp hrp hcase
  · refine key ym hrm ?_
    rw [not_le] at hcase
    have := abs_lt.1 hcase
    rw [le_abs]
    left
    linarith

/-- An open path with the bond `e` closed inside a set `Q` of base points of bonds of `Z` is an
open path of `ω` restricted to `Z \ {e}`. -/
theorem reachable_restrictConfig_of_openGraphIn {Q : Set (Site d)} {Z : Finset (Bond d)}
    {e : Bond d} (hQ : ∀ y ∈ Q, ∀ i, (y, i) ∈ Z) {a b : Site d}
    (h : (openGraphIn (closeBond e ω) Q).Reachable a b) :
    (openGraph (restrictConfig ω (Z.erase e))).Reachable a b := by
  have key : ∀ (x : Site d) (i : Fin d), x ∈ Q → closeBond e ω (x, i) = true →
      restrictConfig ω (Z.erase e) (x, i) = true := by
    intro x i hx hb
    have hne : (x, i) ≠ e := fun h => by
      rw [h] at hb
      simp [closeBond] at hb
    rw [closeBond_apply_of_ne hne] at hb
    simp [restrictConfig, hb, hne, hQ x hx i]
  refine h.mono fun x y hxy => ?_
  obtain ⟨⟨i, ⟨hy, hb⟩ | ⟨hx', hb⟩⟩, hxQ, hyQ⟩ := hxy
  · exact ⟨i, Or.inl ⟨hy, key x i hxQ hb⟩⟩
  · exact ⟨i, Or.inr ⟨hx', key y i hyQ hb⟩⟩

end PerimConcrete

end SandpileBall
