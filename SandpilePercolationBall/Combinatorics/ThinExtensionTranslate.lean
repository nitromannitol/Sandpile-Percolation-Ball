import SandpilePercolationBall.Combinatorics.FilledThickening
import SandpilePercolationBall.Combinatorics.Components
import SandpilePercolationBall.Combinatorics.Isoperimetry

/-!
# Translation covariance of components, thickenings and edge boundaries

The constructions on finite sets of sites of `ℤ^d` used for thin extensions commute with
translations `x ↦ x + k`.

## Main statements

* `SandpileBall.supAdj_add_add_iff`: sup-distance adjacency is translation invariant.
* `SandpileBall.componentFor_supAdj_image_add`: the component of `τ + k` in `M + k` is the
  translate of the component of `τ` in `M`.
* `SandpileBall.thicken_image_add`: the thickening of `C + k` is the translate of the thickening
  of `C`.
* `SandpileBall.filledThickening_image_add`: for `d ≥ 2`, the filled thickening of `C + k` is
  the translate of the filled thickening of `C`.
* `SandpileBall.mem_edgeBoundary_image_add`, `SandpileBall.card_edgeBoundary_image_add`: the
  edge boundary of `F + k` is the translate of the edge boundary of `F`; in particular both have
  the same number of bonds.

## Proof

For the filled thickening, a site `x` is exterior to `C + k` exactly when `x - k` is exterior to
`C`: a nearest-neighbour path avoiding the thickening of `C` translates to a path avoiding the
thickening of `C + k`, and a site outside a box `[-R - K, R + K]^d` stays outside `[-R, R]^d`
after a translation by a vector with coordinates bounded by `K`. Since the exterior does not
depend on the box containing the thickening (`SandpileBall.isExterior_iff_of_fillRadius_le`),
one common box serves for `C` and `C + k`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Translates of finite sets -/

section Translate

private theorem mem_image_add_iff_translate {M : Finset (Site d)} {k x : Site d} :
    x ∈ M.image (· + k) ↔ x - k ∈ M := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    simpa using hy
  · intro h
    exact mem_image.2 ⟨x - k, h, sub_add_cancel x k⟩

private theorem add_mem_image_add_iff_translate {M : Finset (Site d)} {k x : Site d} :
    x + k ∈ M.image (· + k) ↔ x ∈ M := by
  rw [mem_image_add_iff_translate, add_sub_cancel_right]

private theorem image_add_image_neg_translate (M : Finset (Site d)) (k : Site d) :
    (M.image (· + k)).image (· + -k) = M := by
  rw [image_image]
  simp [Function.comp_def]

/-- Sup-distance adjacency is translation invariant. -/
theorem supAdj_add_add_iff {n : ℕ} {x y k : Site d} :
    supAdj n (x + k) (y + k) ↔ supAdj n x y := by
  simp only [supAdj, ne_eq, add_left_inj, Pi.add_apply, add_sub_add_right_eq_sub]

private theorem supAdj_sub_sub_translate {n : ℕ} {x y k : Site d} (h : supAdj n x y) :
    supAdj n (x - k) (y - k) := by
  rw [← supAdj_add_add_iff (k := k), sub_add_cancel, sub_add_cancel]
  exact h

/-- **Components are translation covariant.** The component of `τ + k` in `M + k` for
sup-distance adjacency is the translate by `k` of the component of `τ` in `M`. -/
theorem componentFor_supAdj_image_add (n : ℕ) (M : Finset (Site d)) (τ k : Site d) :
    componentFor (supAdj n) (M.image (· + k)) (τ + k) =
      (componentFor (supAdj n) M τ).image (· + k) := by
  ext x
  rw [mem_image_add_iff_translate, mem_componentFor, mem_componentFor,
    mem_image_add_iff_translate]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h' : Relation.ReflTransGen (fun u v => u ∈ M ∧ v ∈ M ∧ supAdj n u v) (τ + k - k)
        (x - k) := Relation.ReflTransGen.lift (· - k) (fun u v huv =>
          ⟨mem_image_add_iff_translate.1 huv.1, mem_image_add_iff_translate.1 huv.2.1,
            supAdj_sub_sub_translate huv.2.2⟩) _ _ h
    rwa [add_sub_cancel_right] at h'
  · have h' : Relation.ReflTransGen (fun u v => u ∈ M.image (· + k) ∧ v ∈ M.image (· + k) ∧
        supAdj n u v) (τ + k) (x - k + k) := Relation.ReflTransGen.lift (· + k) (fun u v huv =>
          ⟨add_mem_image_add_iff_translate.2 huv.1, add_mem_image_add_iff_translate.2 huv.2.1,
            supAdj_add_add_iff.2 huv.2.2⟩) _ _ h
    rwa [sub_add_cancel] at h'

/-- **Thickenings are translation covariant.** -/
theorem thicken_image_add (C : Finset (Site d)) (k : Site d) :
    thicken (C.image (· + k)) = (thicken C).image (· + k) := by
  ext x
  rw [mem_image_add_iff_translate, mem_thicken, mem_thicken]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c - k, mem_image_add_iff_translate.1 hc, fun i => ?_⟩
    have := h i
    simp only [Pi.sub_apply] at this ⊢
    rwa [sub_sub_sub_cancel_right]
  · rintro ⟨c, hc, h⟩
    refine ⟨c + k, add_mem_image_add_iff_translate.2 hc, fun i => ?_⟩
    have := h i
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    rwa [sub_add_eq_sub_sub, sub_right_comm]

end Translate

/-! ### Filled thickenings -/

section Filled

private theorem LatticeAdj.add_translate {u v : Site d} (h : LatticeAdj u v) (k : Site d) :
    LatticeAdj (u + k) (v + k) := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact ⟨i, .inl (add_right_comm _ _ _)⟩
  · exact ⟨i, .inr (add_right_comm _ _ _)⟩

/-- A site outside the box `[-R - K, R + K]^d`, translated by a vector with coordinates bounded
by `K`, lies outside the box `[-R, R]^d`. -/
private theorem add_notMem_boxFinset_translate {R K : ℕ} {y k : Site d}
    (hk : ∀ i, |k i| ≤ K) (hy : y ∉ boxFinset (R + K)) : y + k ∉ boxFinset R := by
  intro h
  refine hy (mem_boxFinset.2 fun i => ?_)
  have h₁ := abs_le.1 (mem_boxFinset.1 h i)
  have h₂ := abs_le.1 (hk i)
  simp only [Pi.add_apply] at h₁
  rw [abs_le]
  push_cast
  constructor <;> omega

/-- Exterior sites of `C` translate to exterior sites of `C + k`. -/
private theorem IsExterior.add_translate (hd : 2 ≤ d) {C : Finset (Site d)} {x : Site d}
    (k : Site d) (h : IsExterior C x) : IsExterior (C.image (· + k)) (x + k) := by
  set R := fillRadius C + fillRadius (C.image (· + k))
  have hk : ∀ i, |k i| ≤ (l1Norm k : ℤ) := fun i => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast natAbs_le_l1Norm k i
  obtain ⟨y, hy, hxy⟩ := (isExterior_iff_of_fillRadius_le hd
    (show fillRadius C ≤ R + l1Norm k by omega)).1 h
  have hT : ∀ a, a ∉ thicken C → a + k ∉ thicken (C.image (· + k)) := fun a ha h' => ha (by
    rwa [thicken_image_add, add_mem_image_add_iff_translate] at h')
  refine (isExterior_iff_of_fillRadius_le hd (show fillRadius (C.image (· + k)) ≤ R by omega)).2
    ⟨y + k, add_notMem_boxFinset_translate hk hy, ?_⟩
  exact hxy.lift (· + k) fun a b hab => ⟨hT a hab.1, hT b hab.2.1, hab.2.2.add_translate k⟩

/-- **Filled thickenings are translation covariant** (for `d ≥ 2`): the filled thickening of
`C + k` is the translate by `k` of the filled thickening of `C`. -/
theorem filledThickening_image_add (hd : 2 ≤ d) (C : Finset (Site d)) (k : Site d) :
    filledThickening (C.image (· + k)) = (filledThickening C).image (· + k) := by
  ext x
  rw [mem_image_add_iff_translate, mem_filledThickening, mem_filledThickening, not_iff_not]
  constructor
  · intro h
    have h' := h.add_translate hd (-k)
    rwa [image_add_image_neg_translate, ← sub_eq_add_neg] at h'
  · intro h
    simpa using h.add_translate hd k

end Filled

/-! ### Edge boundaries -/

section EdgeBoundary

/-- **Edge boundaries are translation covariant.** A bond `(x, i)` lies in the edge boundary
of `F + k` exactly when `(x - k, i)` lies in the edge boundary of `F`. -/
theorem mem_edgeBoundary_image_add {F : Finset (Site d)} {k : Site d} {b : Bond d} :
    b ∈ edgeBoundary (F.image (· + k)) ↔ (b.1 - k, b.2) ∈ edgeBoundary F := by
  simp only [mem_edgeBoundary, mem_image_add_iff_translate, add_sub_right_comm]

/-- A set and its translate have edge boundaries of the same size. -/
theorem card_edgeBoundary_image_add (F : Finset (Site d)) (k : Site d) :
    #(edgeBoundary (F.image (· + k))) = #(edgeBoundary F) := by
  refine card_nbij' (fun b => (b.1 - k, b.2)) (fun b => (b.1 + k, b.2))
    (fun b hb => mem_edgeBoundary_image_add.1 hb) (fun b hb => ?_) (fun b _ => by simp)
    (fun b _ => by simp)
  rw [mem_coe, mem_edgeBoundary_image_add]
  simpa using hb

end EdgeBoundary

end SandpileBall
