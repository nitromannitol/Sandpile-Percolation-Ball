/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/Lattice.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Basic
import RandomSandpile.Periodic.Coordinates
import RandomSandpile.Periodic.Gamma
import RandomSandpile.Periodic.MainTheorem


open SandpileBall

/-!
# The lattice `ℤ^d` as a periodic digraph

The example of §8 (first paragraph) of the note on periodic digraphs: `ℤ^d` has one type `()` and
`2 d` arrow labels `(l, true)` (shift `+e_l`) and `(l, false)` (shift `-e_l`), degrees `2 d`,
threshold `K = 2 d - 1`, harmonic coordinate map `h(k) = k` (offset `c = 0`, `D_* = 1`), and
`B = I`. It satisfies (H1)–(H3), so Theorems 1.1 and 1.2 apply for every `d ≥ 2`. On `ℤ^d`,
Theorem 1.1 is the theorem of Pegden and Smart (2013, Theorem 4.2, with the characterization of
their Remark 4.3).

## Main definitions

* `PeriodicGraph.lattice`: the lattice `ℤ^d` as a `PeriodicGraph d Unit (Fin d × Bool)`.

## Main results

* `PeriodicGraph.lattice_outDeg`, `PeriodicGraph.lattice_inDeg`,
  `PeriodicGraph.lattice_threshold`, `PeriodicGraph.lattice_totalThreshold`,
  `PeriodicGraph.lattice_laplacian`: degrees, threshold `K = 2 d - 1`, and discrete Laplacian.
* `PeriodicGraph.lattice_isConnected`, `PeriodicGraph.lattice_isBalanced`,
  `PeriodicGraph.lattice_hasZeroDrift`: hypotheses (H1)–(H3).
* `PeriodicGraph.lattice_isHarmonicOffset_zero`, `PeriodicGraph.lattice_bMatrix_zero`:
  harmonic offset `0` (`h(k) = k`) and `B = I`.
* `PeriodicGraph.lattice_periodicSandpileStatement`,
  `PeriodicGraph.lattice_periodicSandpileAEStatement`: Theorems 1.1 and 1.2 for `ℤ^d` (`d ≥ 2`).
-/

namespace RandomSandpile

namespace PeriodicGraph

/-- The lattice `ℤ^d` as a `ℤ^d`-periodic directed graph: one type `()` and `2 d` arrow
labels `(l, true)` with shift `e_l` and `(l, false)` with shift `-e_l` (§8 of the note on periodic
digraphs). -/
def lattice (d : ℕ) : PeriodicGraph d Unit (Fin d × Bool) where
  src _ := ()
  tgt _ := ()
  shift a := if a.2 then Pi.single a.1 1 else Pi.single a.1 (-1)

@[simp]
theorem lattice_src (d : ℕ) (a : Fin d × Bool) : (lattice d).src a = () := rfl

@[simp]
theorem lattice_tgt (d : ℕ) (a : Fin d × Bool) : (lattice d).tgt a = () := rfl

@[simp]
theorem lattice_shift_true (d : ℕ) (l : Fin d) :
    (lattice d).shift (l, true) = Pi.single l 1 := rfl

@[simp]
theorem lattice_shift_false (d : ℕ) (l : Fin d) :
    (lattice d).shift (l, false) = Pi.single l (-1) := rfl

@[simp]
theorem lattice_outDeg (d : ℕ) : (lattice d).outDeg () = 2 * d := by
  simp [outDeg, mul_comm]

@[simp]
theorem lattice_inDeg (d : ℕ) : (lattice d).inDeg () = 2 * d := by
  simp [inDeg, mul_comm]

@[simp]
theorem lattice_threshold (d : ℕ) : (lattice d).threshold () = 2 * (d : ℤ) - 1 := by
  simp [threshold]

@[simp]
theorem lattice_totalThreshold (d : ℕ) : (lattice d).totalThreshold = 2 * (d : ℤ) - 1 := by
  simp [totalThreshold]

theorem lattice_laplacian {d : ℕ} {M : Type*} [AddCommGroup M]
    (q : Site d × Unit → M) (k : Site d) :
    (lattice d).laplacian q (k, ()) =
      ∑ l : Fin d, (q (k + Pi.single l 1, ()) + q (k - Pi.single l 1, ()) - 2 • q (k, ())) := by
  unfold laplacian
  rw [Finset.filter_true_of_mem (fun _ _ => rfl)]
  simp only [lattice_src, Fintype.sum_prod_type, Fintype.sum_bool,
    lattice_shift_true, lattice_shift_false]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hneg : k - Pi.single l (-1 : ℤ) = k + Pi.single l (1 : ℤ) := by
    rw [Pi.single_neg, sub_neg_eq_add]
  rw [hneg, two_nsmul]
  abel

private theorem lattice_undirected_adj_add_single (d : ℕ) (k : Site d) (l : Fin d) :
    (lattice d).undirected.Adj (k, ()) (k + Pi.single l 1, ()) := by
  rw [undirected, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨(l, true), rfl, rfl, rfl⟩⟩
  intro h
  have h' := congrFun (congrArg Prod.fst h) l
  simp at h'

private theorem lattice_undirected_adj_sub_single (d : ℕ) (k : Site d) (l : Fin d) :
    (lattice d).undirected.Adj (k, ()) (k - Pi.single l 1, ()) := by
  rw [undirected, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨(l, false), rfl, rfl, ?_⟩⟩
  · intro h
    have h' := congrFun (congrArg Prod.fst h) l
    simp at h'
    omega
  · rw [lattice_shift_false, Pi.single_neg, sub_eq_add_neg]

private theorem lattice_reachable_add_single (d : ℕ) (k : Site d) (l : Fin d) (z : ℤ) :
    (lattice d).undirected.Reachable (k, ()) (k + Pi.single l z, ()) := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp
  · intro n ih
    have hstep : k + Pi.single l ((n : ℤ) + 1) = (k + Pi.single l (n : ℤ)) + Pi.single l 1 := by
      rw [Pi.single_add, add_assoc]
    rw [hstep]
    exact ih.trans (lattice_undirected_adj_add_single d _ l).reachable
  · intro n ih
    have hstep : k + Pi.single l (-(n : ℤ) - 1) = (k + Pi.single l (-(n : ℤ))) - Pi.single l 1 := by
      rw [Pi.single_sub, ← add_sub_assoc]
    rw [hstep]
    exact ih.trans (lattice_undirected_adj_sub_single d _ l).reachable

/-- Hypothesis (H1): the lattice `ℤ^d` is connected when directions are forgotten. -/
theorem lattice_isConnected (d : ℕ) : (lattice d).IsConnected := by
  have hzero : ∀ k : Site d, (lattice d).undirected.Reachable (0, ()) (k, ()) := by
    intro k
    have hsum : ∀ s : Finset (Fin d),
        (lattice d).undirected.Reachable (0, ()) (∑ l ∈ s, Pi.single l (k l), ()) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert l s hls ih =>
        rw [Finset.sum_insert hls, add_comm]
        exact ih.trans (lattice_reachable_add_single d _ l (k l))
    have hk : ∑ l : Fin d, Pi.single l (k l) = k := by
      funext j
      simp [Pi.single_apply]
    simpa [hk] using hsum Finset.univ
  refine ⟨fun x y => ?_⟩
  cases x with | mk kx ux =>
  cases y with | mk ky uy =>
  cases ux
  cases uy
  exact (hzero kx).symm.trans (hzero ky)

/-- Hypothesis (H2): the lattice `ℤ^d` is balanced. -/
theorem lattice_isBalanced (d : ℕ) : (lattice d).IsBalanced := by
  intro ()
  rw [lattice_inDeg, lattice_outDeg]

/-- Hypothesis (H3): the lattice `ℤ^d` has zero drift. -/
theorem lattice_hasZeroDrift (d : ℕ) : (lattice d).HasZeroDrift := by
  unfold HasZeroDrift
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, lattice_shift_true, lattice_shift_false]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]

@[simp]
theorem lattice_harmonicMap_zero (d : ℕ) (k : Site d) :
    harmonicMap (0 : Unit → Fin d → ℝ) (k, ()) = fun j => (k j : ℝ) := by
  funext j
  simp [harmonicMap]

/-- With offset `0`, the harmonic coordinate map is `h(k) = k` (§8 of the note on periodic
digraphs). -/
theorem lattice_isHarmonicOffset_zero (d : ℕ) : (lattice d).IsHarmonicOffset 0 := by
  rw [isHarmonicOffset_iff]
  intro ()
  rw [Finset.filter_true_of_mem (fun _ _ => rfl)]
  funext j
  have h : ∑ a : Fin d × Bool, (lattice d).shift a j = 0 := by
    simpa [Finset.sum_apply] using congrFun (lattice_hasZeroDrift d) j
  simp only [Finset.sum_apply, arrowVec, Pi.zero_apply, add_zero, sub_zero]
  exact_mod_cast h

/-- For the lattice `ℤ^d` with harmonic offset `0`, the matrix is `B = I`
(§8 of the note on periodic digraphs). -/
theorem lattice_bMatrix_zero (d : ℕ) : (lattice d).bMatrix 0 = 1 := by
  ext i j
  simp only [bMatrix, Matrix.of_apply, Matrix.one_apply, arrowVec, Pi.zero_apply,
    add_zero, sub_zero, Fintype.sum_prod_type, Fintype.sum_bool,
    lattice_shift_true, lattice_shift_false]
  have hterm : ∀ l : Fin d,
      (((Pi.single l 1 : Site d) i : ℤ) : ℝ) * (((Pi.single l 1 : Site d) j : ℤ) : ℝ) +
      (((Pi.single l (-1) : Site d) i : ℤ) : ℝ) * (((Pi.single l (-1) : Site d) j : ℤ) : ℝ) =
      if i = l ∧ j = l then 2 else 0 := by
    intro l
    by_cases hi : i = l <;> by_cases hj : j = l <;> simp [hi, hj]
    norm_num
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp
  · have hzero : ∀ l : Fin d, (if i = l ∧ j = l then (2 : ℝ) else 0) = 0 := by
      intro l
      simp only [ite_eq_right_iff, and_imp]
      intro hi hj
      exact absurd (hi.trans hj.symm) hij
    simp [hij, hzero]

/-- **The theorem of Pegden and Smart on `ℤ^d`**: Theorem 1.1 of the note for the lattice `ℤ^d`,
`d ≥ 2`. As §8 of the note explains, this is Theorem 4.2 of Pegden and Smart (2013), with the
characterization of their Remark 4.3. -/
theorem lattice_periodicSandpileStatement {d : ℕ} (hd : 2 ≤ d) :
    (lattice d).PeriodicSandpileStatement () :=
  (lattice d).periodicSandpileStatement hd (lattice_isConnected d) (lattice_isBalanced d)
    (lattice_hasZeroDrift d) ()

/-- Theorem 1.2 of the note for the lattice `ℤ^d`, `d ≥ 2`. -/
theorem lattice_periodicSandpileAEStatement {d : ℕ} (hd : 2 ≤ d) :
    (lattice d).PeriodicSandpileAEStatement :=
  (lattice d).periodicSandpileAEStatement hd (lattice_isConnected d) (lattice_isBalanced d)
    (lattice_hasZeroDrift d)

end PeriodicGraph

end RandomSandpile
