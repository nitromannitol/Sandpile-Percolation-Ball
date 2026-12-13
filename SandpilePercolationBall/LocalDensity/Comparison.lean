import SandpilePercolationBall.LocalDensity.Statement

/-!
# The integer comparison principle

Let `D` be a finite set of sites. Suppose `s'` is burnable on `D`, and `s' + L h` is stable on `D`
for an integer function `h`. Then `h` attains its maximum over `D` and its open neighbours at an
open neighbour of `D` outside `D`:
```
  max_D h ≤ max_{∂D} h.
```
Indeed, suppose the maximum `m` of `h` over `D` exceeds every value of `h` on the exterior
neighbours, and let `P ⊆ D` be the plateau where `h = m`. At `x ∈ P`, every open bond leaving
`P` contributes at least one to `L h(x)`, by integrality. Burnability of `s'` on `P` gives some
`x ∈ P` with `s'(x)` at least the number of open bonds from `x` into `P`. Then
`s'(x) + L h(x) ≥ deg(x)`, contradicting stability.

Applied to two real potentials `v, v'` whose difference is an integer on `D` and its open
neighbours, with `L v` stable and `L v'` burnable on `D`, this gives
`max_D (v - v') ≤ max_{∂D} (v - v')`. Exchanging the two, the bound holds on both sides when both
Laplacians are stable and burnable (display `(mp)` of the manuscript).

## Main statements

* `le_of_isStableOn_of_isBurnableOn`: the integer form.
* `sub_le_of_isStableOn_of_isBurnableOn`: the form for real potentials.
* `eq_of_isStableOn_of_isBurnableOn`: two such potentials with the same values off `D` agree.
-/

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-- The number of open bonds joining `x` to a site of `E`, counted bond by bond. -/
noncomputable def openDegreeIn (ω : Config d) (E : Set (Site d)) (x : Site d) : ℕ := by
  classical
  exact ∑ i : Fin d,
    ((if ω (x, i) = true ∧ x + unitVec i ∈ E then 1 else 0) +
      (if ω (x - unitVec i, i) = true ∧ x - unitVec i ∈ E then 1 else 0))

/-- Counting open bonds from `x` into `E` is the same as counting open neighbours of `x` in `E`:
the `2d` lattice neighbours `x ± eᵢ` are distinct. -/
theorem openDegreeIn_eq_degreeIn (ω : Config d) (E : Finset (Site d)) (x : Site d) :
    openDegreeIn ω E x = degreeIn ω E x := by
  classical
  let f : Fin d ⊕ Fin d → Site d := fun k => Sum.elim (fun i => x + unitVec i)
    (fun i => x - unitVec i) k
  have hf : Function.Injective f := by
    have hsingle : ∀ i j : Fin d, unitVec (d := d) i j = if j = i then 1 else 0 := by
      intro i j
      simp [unitVec, Pi.single_apply]
    rintro (i | i) (j | j) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · have h' := congrFun (add_left_cancel h) i
      rw [hsingle, hsingle] at h'
      split_ifs at h' with hji <;> simp_all
    · have h' := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, hsingle, ↓reduceIte] at h'
      split_ifs at h' <;> omega
    · have h' := congrFun h j
      simp only [Pi.add_apply, Pi.sub_apply, hsingle, ↓reduceIte] at h'
      split_ifs at h' <;> omega
    · have h' := congrFun (sub_right_injective h) i
      rw [hsingle, hsingle] at h'
      split_ifs at h' with hji <;> simp_all
  let q : Fin d ⊕ Fin d → Prop := fun k => Sum.elim
    (fun i => ω (x, i) = true ∧ x + unitVec i ∈ E)
    (fun i => ω (x - unitVec i, i) = true ∧ x - unitVec i ∈ E) k
  have hset : E.filter (OpenAdj ω x) = (Finset.univ.filter q).map ⟨f, hf⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hyE, i, ⟨rfl, hb⟩ | ⟨hxy, hb⟩⟩
      · exact ⟨Sum.inl i, ⟨hb, hyE⟩, rfl⟩
      · have hy : y = x - unitVec i := by rw [hxy]; abel
        subst hy
        exact ⟨Sum.inr i, ⟨hb, hyE⟩, rfl⟩
    · rintro ⟨(i | i), hq, rfl⟩
      · exact ⟨hq.2, i, Or.inl ⟨rfl, hq.1⟩⟩
      · exact ⟨hq.2, i, Or.inr ⟨by simp [f], hq.1⟩⟩
  rw [degreeIn_eq_card_filter, hset, Finset.card_map, Finset.card_filter,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  unfold openDegreeIn
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1 <;> split_ifs with h1 h2 <;> simp_all [q]

/-- Burnability, stated with open bonds instead of open neighbours. -/
lemma IsBurnable.exists_openDegreeIn_le {s : Site d → ℤ} {D : Set (Site d)}
    (h : IsBurnable ω s D) {E : Finset (Site d)} (hED : (E : Set (Site d)) ⊆ D)
    (hE : E.Nonempty) : ∃ x ∈ E, (openDegreeIn ω E x : ℤ) ≤ s x := by
  obtain ⟨x, hx, hle⟩ := h E hE hED
  exact ⟨x, hx, by rw [openDegreeIn_eq_degreeIn]; exact hle⟩

/-- At a site where `h` is maximal among `h x` and the values at the open neighbours, and where
every open neighbour outside `P` has a strictly smaller value, each open bond leaving `P`
contributes at least one to the Laplacian. -/
lemma degree_sub_openDegreeIn_le_laplacian {h : Site d → ℤ} {P : Set (Site d)} {x : Site d}
    (hx : ∀ y, OpenAdj ω x y → y ∈ P → h y = h x)
    (hout : ∀ y, OpenAdj ω x y → y ∉ P → h y + 1 ≤ h x) :
    (degree ω x : ℤ) - openDegreeIn ω P x ≤ laplacian ω h x := by
  classical
  unfold degree openDegreeIn laplacian
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ((bondIndicator ω (x, i) : ℕ) : ℤ) -
      ((if ω (x, i) = true ∧ x + unitVec i ∈ P then 1 else 0 : ℕ) : ℤ) ≤
      (if ω (x, i) then h x - h (x + unitVec i) else 0) := by
    unfold bondIndicator
    by_cases hb : ω (x, i) = true
    · have hadj : OpenAdj ω x (x + unitVec i) := ⟨i, Or.inl ⟨rfl, hb⟩⟩
      by_cases hP : x + unitVec i ∈ P
      · simp only [hb, hP, and_self, ↓reduceIte, Nat.cast_one, sub_self]
        rw [hx _ hadj hP, sub_self]
      · simp only [hb, hP, and_false, ↓reduceIte, Nat.cast_one, Nat.cast_zero, sub_zero]
        linarith [hout _ hadj hP]
    · simp [hb]
  have h2 : ((bondIndicator ω (x - unitVec i, i) : ℕ) : ℤ) -
      ((if ω (x - unitVec i, i) = true ∧ x - unitVec i ∈ P then 1 else 0 : ℕ) : ℤ) ≤
      (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0) := by
    unfold bondIndicator
    by_cases hb : ω (x - unitVec i, i) = true
    · have hadj : OpenAdj ω x (x - unitVec i) := ⟨i, Or.inr ⟨by abel, hb⟩⟩
      by_cases hP : x - unitVec i ∈ P
      · simp only [hb, hP, and_self, ↓reduceIte, Nat.cast_one, sub_self]
        rw [hx _ hadj hP, sub_self]
      · simp only [hb, hP, and_false, ↓reduceIte, Nat.cast_one, Nat.cast_zero, sub_zero]
        linarith [hout _ hadj hP]
    · simp [hb]
  push_cast at h1 h2 ⊢
  linarith

/-- **Integer comparison principle.** If `s'` is burnable on the finite set `D` and `s' + L h`
is stable on `D`, then `h ≤ M` on `D` as soon as `h ≤ M` at every open neighbour of `D` outside
`D`. -/
theorem le_of_isStableOn_of_isBurnableOn {D : Finset (Site d)} {h s' : Site d → ℤ} {M : ℤ}
    (hstab : IsStableOn ω (fun x => s' x + laplacian ω h x) D)
    (hburn : IsBurnable ω s' D)
    (hbd : ∀ x ∈ D, ∀ y, OpenAdj ω x y → y ∉ D → h y ≤ M) :
    ∀ x ∈ D, h x ≤ M := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀D, hx₀M⟩ := hcon
  -- The maximum of `h` over `D` and the plateau where it is attained.
  obtain ⟨xm, hxmD, hxm⟩ := D.exists_max_image h ⟨x₀, hx₀D⟩
  set m := h xm with hm
  have hmM : M < m := lt_of_lt_of_le hx₀M (hxm x₀ hx₀D)
  set P : Finset (Site d) := D.filter (fun x => h x = m) with hPdef
  have hPD : (P : Set (Site d)) ⊆ D := fun x hx => (Finset.mem_filter.1 hx).1
  have hPne : P.Nonempty := ⟨xm, Finset.mem_filter.2 ⟨hxmD, rfl⟩⟩
  obtain ⟨x, hxP, hxburn⟩ := hburn.exists_openDegreeIn_le hPD hPne
  obtain ⟨hxD, hxm'⟩ := Finset.mem_filter.1 hxP
  have hlap := degree_sub_openDegreeIn_le_laplacian (ω := ω) (h := h) (P := (P : Set (Site d)))
    (x := x) (fun y _ hyP => by
      rw [hxm']
      exact (Finset.mem_filter.1 hyP).2) (fun y hxy hyP => by
      rw [hxm']
      by_cases hyD : y ∈ D
      · have hle := hxm y hyD
        have hne : h y ≠ m := fun he => hyP (Finset.mem_filter.2 ⟨hyD, he⟩)
        omega
      · have := hbd x hxD y hxy hyD
        omega)
  have hst := (hstab x hxD).2
  simp only at hst
  linarith

/-- **Comparison principle for real potentials** (display `(mp)`). Let `v, v'` be real functions
whose difference is an integer on the finite set `D` and at its open neighbours, with `L v` stable
and `L v'` burnable on `D`. Then `v - v' ≤ M` on `D` as soon as this holds at every open
neighbour of `D` outside `D`. -/
theorem sub_le_of_isStableOn_of_isBurnableOn {D : Finset (Site d)} {v v' : Site d → ℝ}
    {s s' k : Site d → ℤ} {M : ℝ}
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hs' : ∀ x ∈ D, laplacian ω v' x = s' x)
    (hstab : IsStableOn ω s D) (hburn : IsBurnable ω s' D)
    (hk : ∀ x, (x ∈ D ∨ ∃ z ∈ D, OpenAdj ω z x) → v x - v' x = k x)
    (hbd : ∀ x ∈ D, ∀ y, OpenAdj ω x y → y ∉ D → v y - v' y ≤ M) :
    ∀ x ∈ D, v x - v' x ≤ M := by
  -- The integer Laplacian of `k` on `D` is the difference of the two Laplacians.
  have hlap : ∀ x ∈ D, ((laplacian ω k x : ℤ) : ℝ) = laplacian ω v x - laplacian ω v' x := by
    intro x hx
    have hcast : ((laplacian ω k x : ℤ) : ℝ) = laplacian ω (fun y => (k y : ℝ)) x := by
      unfold laplacian
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hcast]
    have hsub : laplacian ω v x - laplacian ω v' x = laplacian ω (fun y => v y - v' y) x := by
      unfold laplacian
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsub]
    unfold laplacian
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxk : (k x : ℝ) = v x - v' x := (hk x (Or.inl hx)).symm
    have h1 : ∀ y, OpenAdj ω x y → (k y : ℝ) = v y - v' y := fun y hxy =>
      (hk y (Or.inr ⟨x, hx, hxy⟩)).symm
    congr 1
    · split_ifs with hb
      · simp only [hxk, h1 _ ⟨i, Or.inl ⟨rfl, hb⟩⟩]
      · rfl
    · split_ifs with hb
      · simp only [hxk, h1 _ ⟨i, Or.inr ⟨by abel, hb⟩⟩]
      · rfl
  have hstab' : IsStableOn ω (fun x => s' x + laplacian ω k x) D := by
    intro x hx
    have heq : s' x + laplacian ω k x = s x := by
      have h1 := hlap x hx
      rw [hs x hx, hs' x hx] at h1
      have : ((s' x + laplacian ω k x : ℤ) : ℝ) = (s x : ℝ) := by push_cast; linarith
      exact_mod_cast this
    simp only [heq]
    exact hstab x hx
  have hkM := le_of_isStableOn_of_isBurnableOn (M := ⌊M⌋) hstab' hburn (fun x hx y hxy hyD => by
    have := hbd x hx y hxy hyD
    rw [hk y (Or.inr ⟨x, hx, hxy⟩)] at this
    exact Int.le_floor.2 this)
  intro x hx
  rw [hk x (Or.inl hx)]
  exact (Int.cast_le.2 (hkM x hx)).trans (Int.floor_le M)

/-- Two real potentials whose Laplacians are both stable and burnable on the finite set `D`,
whose difference is an integer on `D` and its open neighbours, and which agree at the open
neighbours of `D` outside `D`, agree on `D`. -/
theorem eq_of_isStableOn_of_isBurnableOn {D : Finset (Site d)} {v v' : Site d → ℝ}
    {s s' k : Site d → ℤ}
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hs' : ∀ x ∈ D, laplacian ω v' x = s' x)
    (hstab : IsStableOn ω s D) (hburn : IsBurnable ω s D)
    (hstab' : IsStableOn ω s' D) (hburn' : IsBurnable ω s' D)
    (hk : ∀ x, (x ∈ D ∨ ∃ z ∈ D, OpenAdj ω z x) → v x - v' x = k x)
    (hbd : ∀ x ∈ D, ∀ y, OpenAdj ω x y → y ∉ D → v y = v' y) :
    ∀ x ∈ D, v x = v' x := by
  intro x hx
  have h1 := sub_le_of_isStableOn_of_isBurnableOn (M := 0) hs hs' hstab hburn' hk
    (fun x hx y hxy hyD => by rw [hbd x hx y hxy hyD, sub_self]) x hx
  have h2 := sub_le_of_isStableOn_of_isBurnableOn (M := 0) (k := fun y => -k y) hs' hs hstab'
    hburn (fun y hy => by have := hk y hy; push_cast; linarith)
    (fun x hx y hxy hyD => by rw [hbd x hx y hxy hyD, sub_self]) x hx
  linarith

end SandpileBall
