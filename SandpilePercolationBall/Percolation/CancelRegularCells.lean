import SandpilePercolationBall.Percolation.SparseFailuresIndep

/-!
# Independent trials in a cell

Fix a mesh width `d₀ > 0` and a side length `m`. The cell of a site `q` is the block of
`m^d` mesh sites `d₀ (⌊q / d₀⌋ + t)`, indexed by `t ∈ {0, …, m - 1}^d`. Every mesh site of the
cell is a multiple of `d₀` in each coordinate and lies within sup-distance `d₀ m` of `q`, and two
distinct mesh sites of the cell differ by at least `d₀` in some coordinate.

Consequently, if `E x` is a family of events, each depending only on the bonds within
sup-distance `R` of the site `x`, with `2 R < d₀`, then the events attached to the mesh sites of
a cell are independent under bond percolation. If moreover each `E x` has probability at least
`c`, the probability that none of the `m^d` events of a cell occurs is at most `(1 - c)^{m^d}`.

## Main definitions

* `cellSite d₀ q t`: the mesh site of index `t` in the cell of `q`.

## Main statements

* `dvd_cellSite`, `abs_cellSite_sub_le`, `le_abs_cellSite_sub`: the geometry of the mesh sites
  of a cell.
* `measureReal_iInter_compl_cellSite_le`: the probability that all `m^d` independent trials of
  a cell fail is at most `(1 - c)^{m^d}`.
-/

open MeasureTheory ProbabilityTheory

namespace SandpileBall

variable {d : ℕ}

/-- The mesh site of index `t` in the cell of `q`: its coordinates are `d₀ (⌊q_k / d₀⌋ + t_k)`. -/
def cellSite {m : ℕ} (d₀ : ℕ) (q : Site d) (t : Fin d → Fin m) : Site d :=
  fun k => (d₀ : ℤ) * (q k / (d₀ : ℤ) + ((t k : ℕ) : ℤ))

/-- Every coordinate of a mesh site of a cell is a multiple of the mesh width. -/
theorem dvd_cellSite {m : ℕ} (d₀ : ℕ) (q : Site d) (t : Fin d → Fin m) (k : Fin d) :
    (d₀ : ℤ) ∣ cellSite d₀ q t k :=
  Dvd.intro _ rfl

/-- Every mesh site of the cell of `q` lies within sup-distance `d₀ m` of `q`. -/
theorem abs_cellSite_sub_le {m d₀ : ℕ} (hd₀ : 0 < d₀) (q : Site d) (t : Fin d → Fin m)
    (k : Fin d) : |cellSite d₀ q t k - q k| ≤ (d₀ : ℤ) * m := by
  have hd : (0 : ℤ) < d₀ := by exact_mod_cast hd₀
  have hdiv := Int.ediv_mul_add_emod (q k) (d₀ : ℤ)
  have hr₀ := Int.emod_nonneg (q k) hd.ne'
  have hr₁ := Int.emod_lt_of_pos (q k) hd
  have ht : ((t k : ℕ) : ℤ) + 1 ≤ m := by exact_mod_cast (t k).isLt
  have ht₀ : (0 : ℤ) ≤ ((t k : ℕ) : ℤ) := Int.natCast_nonneg _
  have hmul : (d₀ : ℤ) * (((t k : ℕ) : ℤ) + 1) ≤ (d₀ : ℤ) * m :=
    mul_le_mul_of_nonneg_left ht hd.le
  have hpos : (0 : ℤ) ≤ (d₀ : ℤ) * ((t k : ℕ) : ℤ) := mul_nonneg hd.le ht₀
  simp only [cellSite]
  rw [abs_le]
  constructor <;> nlinarith

/-- Two mesh sites of a cell whose indices differ in the coordinate `k` are at distance at least
the mesh width in that coordinate. -/
theorem le_abs_cellSite_sub {m d₀ : ℕ} (q : Site d) {t t' : Fin d → Fin m} {k : Fin d}
    (h : t k ≠ t' k) : (d₀ : ℤ) ≤ |cellSite d₀ q t k - cellSite d₀ q t' k| := by
  have hne : ((t k : ℕ) : ℤ) ≠ ((t' k : ℕ) : ℤ) := by
    intro he
    exact h (Fin.ext (by exact_mod_cast he))
  have h₁ : 1 ≤ |((t k : ℕ) : ℤ) - ((t' k : ℕ) : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.2 hne)
  have heq : cellSite d₀ q t k - cellSite d₀ q t' k
      = (d₀ : ℤ) * (((t k : ℕ) : ℤ) - ((t' k : ℕ) : ℤ)) := by
    simp only [cellSite]
    ring
  rw [heq, abs_mul, Nat.abs_cast]
  nlinarith [Int.natCast_nonneg d₀]

/-- The bonds near two distinct mesh sites of a cell are disjoint, as soon as the radius is
less than half the mesh width. -/
private theorem disjoint_bondsNear_cellSite_of_ne {m d₀ : ℕ} {R : ℝ} (hd₀ : 2 * R < d₀)
    (q : Site d) {t t' : Fin d → Fin m} (h : t ≠ t') :
    Disjoint (bondsNear (cellSite d₀ q t) R) (bondsNear (cellSite d₀ q t') R) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  have hle := le_abs_cellSite_sub (d₀ := d₀) q hk
  have hle' : (d₀ : ℝ) ≤ |((cellSite d₀ q t k : ℤ) : ℝ) - cellSite d₀ q t' k| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast hle
  exact disjoint_bondsNear (i := k) (hd₀.trans_le hle')

/-- **Independent trials in a cell.** If each event `E x` depends only on the bonds within
sup-distance `R` of `x`, has probability at least `c`, and `2 R < d₀`, then the probability that
none of the `m^d` events attached to the mesh sites of a cell occurs is at most
`(1 - c)^{m^d}`. -/
theorem measureReal_iInter_compl_cellSite_le (p : unitInterval) {E : Site d → Set (Config d)}
    {R : ℝ} (hE : ∀ x, MeasurableSet (E x)) (hdep : ∀ x, DependsOn (· ∈ E x) (bondsNear x R))
    {d₀ m : ℕ} (hd₀ : 2 * R < d₀) {c : ℝ} (hc : ∀ x, c ≤ (percolation d p).real (E x))
    (q : Site d) :
    (percolation d p).real (⋂ t : Fin d → Fin m, (E (cellSite d₀ q t))ᶜ) ≤ (1 - c) ^ (m ^ d) := by
  have hdepc : ∀ t ∈ (Finset.univ : Finset (Fin d → Fin m)),
      DependsOn (· ∈ (E (cellSite d₀ q t))ᶜ) (bondsNear (cellSite d₀ q t) R) :=
    fun t _ _ _ h => congrArg Not (hdep (cellSite d₀ q t) h)
  have hdisj : ((Finset.univ : Finset (Fin d → Fin m)) : Set (Fin d → Fin m)).PairwiseDisjoint
      fun t => bondsNear (cellSite d₀ q t) R :=
    fun t _ t' _ h => disjoint_bondsNear_cellSite_of_ne hd₀ q h
  have hprod := measure_biInter_eq_prod_of_dependsOn p Finset.univ
    (fun t _ => (hE (cellSite d₀ q t)).compl) hdepc hdisj
  simp only [Finset.mem_univ, Set.iInter_true] at hprod
  rw [measureReal_def, hprod, ENNReal.toReal_prod]
  calc ∏ t : Fin d → Fin m, ((percolation d p) (E (cellSite d₀ q t))ᶜ).toReal
      = ∏ t : Fin d → Fin m, (percolation d p).real (E (cellSite d₀ q t))ᶜ := rfl
    _ ≤ ∏ _t : Fin d → Fin m, (1 - c) := by
        refine Finset.prod_le_prod₀ (fun t _ => measureReal_nonneg) fun t _ => ?_
        rw [probReal_compl_eq_one_sub (hE _)]
        linarith [hc (cellSite d₀ q t)]
    _ = (1 - c) ^ (m ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]

end SandpileBall
