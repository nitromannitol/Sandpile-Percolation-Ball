import SandpilePercolationBall.LocalDensity.Interface

/-!
# Comparison of phase potentials and shifts of the phase

Let `D` be a finite set of sites of the infinite cluster and `r` a phase with `L r = 0` in `𝕋` on
`D`. The phase potential `v_D(r)` is compared with other potentials through the comparison
principle `(mp)`: two real functions with the same phase on `D` and its stencil, whose Laplacians
are integer, stable and burnable on `D`, satisfy
```
  min_{∂D} (v - v') ≤ v - v' ≤ max_{∂D} (v - v')   on D,
```
where `∂D` is the stencil. Here this is stated with bounds rather than extrema.

* Any real `v` with phase `r` on `D` and its stencil, and with integer, stable and burnable
  Laplacian on `D`, is compared with `v_D(r)` through `fracRep ∘ r - v` on the stencil. If `v` is
  within `M` of a constant `c` on the stencil, then `v_D(r)` is within `M + 1` of `v - c` on `D`.
* **Harmonic shifts.** If `u` is harmonic on `D`, then `v_D(r) - u` has phase `r - u` and the
  same Laplacian on `D` as `v_D(r)`. Hence `v_D(r - u) - (v_D(r) - u)` is an integer function; on
  `D` it lies between `⌊a⌋` and `⌈b⌉` when `a ≤ u ≤ b` on the stencil.
* **Small translations.** Translating the phase by a constant `c ∈ [0, 1]` changes `v_D(r)` by
  `c` plus an integer in `[-1, 0]`. Translating it by a phase with real representatives `h`,
  `|h| < 1 / (4 d)`, and integer Laplacian `L h` on `D` changes `v_D(r)` by `h` up to at most one:
  `L h` has absolute value `< 1`, hence vanishes. These two statements need no hypothesis on `D`
  or `r`, and only read the translated phase on `D` and its stencil.

## Main statements

* `sub_le_of_coe_eq_of_isStableOn_of_isBurnableOn`: `(mp)` for two potentials with the same phase.
* `phasePotential_sub_le`, `le_phasePotential_sub`, `abs_phasePotential_sub_sub_le`,
  `abs_phasePotential_sub_le_of_abs_sub_le`: comparison of a potential with `v_D(r)`.
* `phasePotential_sub_harmonic`, `abs_phasePotential_sub_harmonic_sub_le`: harmonic shifts.
* `phasePotential_add_harmonic`: translation by a harmonic function, with no hypothesis on `D`.
* `phasePotential_add_const_close`, `phasePotential_add_small_close`: small translations.
* `laplacian_eq_zero_of_abs_lt`: integer Laplacians of small functions vanish;
  `exists_int_laplacian_of_coe_eq` provides the integrality from `L g = 0` in `𝕋`.
-/

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {D : Finset (Site d)}

/-! ### Representatives of translated phases -/

section FracRep

/-- Translating a point `a` of `𝕋` by a real `t` changes its representative in `[0, 1)` by `t`
plus an integer. -/
theorem exists_int_fracRep_add_sub (a : UnitAddCircle) (t : ℝ) :
    ∃ k : ℤ, fracRep (a + t) - fracRep a - t = k := by
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_exists_int.1
    (show ((fracRep (a + t) : ℝ) : UnitAddCircle) = ((fracRep a + t : ℝ) : UnitAddCircle) by
      rw [AddCircle.coe_add, coe_fracRep, coe_fracRep])
  exact ⟨k, by rw [← hk]; ring⟩

/-- Two representatives in `[0, 1)` differ by less than one. -/
theorem abs_fracRep_sub_fracRep_lt_one (a b : UnitAddCircle) : |fracRep a - fracRep b| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [fracRep_nonneg a, fracRep_lt_one a, fracRep_nonneg b,
    fracRep_lt_one b]

end FracRep

/-! ### The comparison principle for potentials with the same phase -/

section Comparison

/-- **Comparison principle for potentials with the same phase** (display `(mp)`). Let `v, v'` be
real functions with the same phase on the finite set `D` and its stencil, with `L v` stable and
`L v'` burnable on `D`. Then `v - v' ≤ M` on `D` as soon as this holds on the stencil. -/
theorem sub_le_of_coe_eq_of_isStableOn_of_isBurnableOn {v v' : Site d → ℝ} {s s' : Site d → ℤ}
    {M : ℝ} (hs : ∀ x ∈ D, laplacian ω v x = s x) (hs' : ∀ x ∈ D, laplacian ω v' x = s' x)
    (hstab : IsStableOn ω s D) (hburn : IsBurnable ω s' D)
    (hvv' : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (v y : UnitAddCircle) = v' y)
    (hbd : ∀ y ∈ stencil ω D, v y - v' y ≤ M) :
    ∀ x ∈ D, v x - v' x ≤ M := by
  have hk : ∀ y, ∃ k : ℤ, (y ∈ D ∨ ∃ z ∈ D, OpenAdj ω z y) → v y - v' y = k := by
    intro y
    by_cases hy : y ∈ D ∨ y ∈ stencil ω D
    · obtain ⟨k, hk⟩ := coe_eq_coe_iff_exists_int.1 (hvv' y hy)
      exact ⟨k, fun _ => hk⟩
    · refine ⟨0, fun hy' => absurd ?_ hy⟩
      rcases hy' with hy' | ⟨z, hz, hzy⟩
      · exact Or.inl hy'
      · exact mem_or_mem_stencil_of_openAdj hz hzy
  choose k hk using hk
  exact sub_le_of_isStableOn_of_isBurnableOn hs hs' hstab hburn hk
    fun x hx y hxy hyD => hbd y ⟨hyD, x, hx, hxy⟩

variable {r : Site d → UnitAddCircle} {v : Site d → ℝ} {s : Site d → ℤ}

/-- **Upper comparison with the phase potential.** Let `D` be a finite set of sites of the
infinite cluster and `v` a real function with phase `r` on `D` and its stencil, whose Laplacian is
an integer burnable function on `D`. Then `v_D(r) - v ≤ M` on `D` as soon as
`fracRep ∘ r - v ≤ M` on the stencil. -/
theorem phasePotential_sub_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hv : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (v y : UnitAddCircle) = r y)
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hb : IsBurnable ω s D) {M : ℝ}
    (hM : ∀ y ∈ stencil ω D, fracRep (r y) - v y ≤ M) :
    ∀ x ∈ D, phasePotential ω D r x - v x ≤ M := by
  obtain ⟨s', hs', hst', -⟩ :=
    exists_laplacian_phasePotential hD (laplacian_eq_zero_of_coe_eq hv hs)
  refine sub_le_of_coe_eq_of_isStableOn_of_isBurnableOn hs' hs hst' hb
    (fun y hy => by rw [coe_phasePotential, hv y hy]) fun y hy => ?_
  rw [phasePotential_of_notMem hy.1]
  exact hM y hy

/-- **Lower comparison with the phase potential.** Let `D` be a finite set of sites of the
infinite cluster and `v` a real function with phase `r` on `D` and its stencil, whose Laplacian is
an integer stable function on `D`. Then `M ≤ v_D(r) - v` on `D` as soon as
`M ≤ fracRep ∘ r - v` on the stencil. -/
theorem le_phasePotential_sub (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hv : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (v y : UnitAddCircle) = r y)
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hst : IsStableOn ω s D) {M : ℝ}
    (hM : ∀ y ∈ stencil ω D, M ≤ fracRep (r y) - v y) :
    ∀ x ∈ D, M ≤ phasePotential ω D r x - v x := by
  obtain ⟨s', hs', -, hb'⟩ :=
    exists_laplacian_phasePotential hD (laplacian_eq_zero_of_coe_eq hv hs)
  have h := sub_le_of_coe_eq_of_isStableOn_of_isBurnableOn (M := -M) hs hs' hst hb'
    (fun y hy => by rw [coe_phasePotential, hv y hy]) fun y hy => by
      rw [phasePotential_of_notMem hy.1]
      linarith [hM y hy]
  intro x hx
  linarith [h x hx]

/-- **Two-sided comparison with the phase potential.** Let `D` be a finite set of sites of the
infinite cluster and `v` a real function with phase `r` on `D` and its stencil, whose Laplacian is
an integer, stable and burnable function on `D`. If `|fracRep ∘ r - v - c| ≤ M` on the stencil,
the same bound holds for `v_D(r) - v - c` on `D`. -/
theorem abs_phasePotential_sub_sub_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hv : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (v y : UnitAddCircle) = r y)
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hst : IsStableOn ω s D) (hb : IsBurnable ω s D)
    {c M : ℝ} (hM : ∀ y ∈ stencil ω D, |fracRep (r y) - v y - c| ≤ M) :
    ∀ x ∈ D, |phasePotential ω D r x - v x - c| ≤ M := by
  intro x hx
  have h₁ := phasePotential_sub_le hD hv hs hb (M := c + M)
    (fun y hy => by linarith [(abs_le.1 (hM y hy)).2]) x hx
  have h₂ := le_phasePotential_sub hD hv hs hst (M := c - M)
    (fun y hy => by linarith [(abs_le.1 (hM y hy)).1]) x hx
  rw [abs_le]
  constructor <;> linarith

/-- **Comparison with exterior values close to a constant.** Let `D` be a finite set of sites of
the infinite cluster and `v` a real function with phase `r` on `D` and its stencil, whose
Laplacian is an integer, stable and burnable function on `D`. If `|v - c| ≤ M` on the stencil,
then `|v_D(r) - (v - c)| ≤ M + 1` on `D`. -/
theorem abs_phasePotential_sub_le_of_abs_sub_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hv : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (v y : UnitAddCircle) = r y)
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hst : IsStableOn ω s D) (hb : IsBurnable ω s D)
    {c M : ℝ} (hM : ∀ y ∈ stencil ω D, |v y - c| ≤ M) :
    ∀ x ∈ D, |phasePotential ω D r x - (v x - c)| ≤ M + 1 := by
  intro x hx
  have h₁ := phasePotential_sub_le hD hv hs hb (M := 1 + M - c) (fun y hy => by
    linarith [(abs_le.1 (hM y hy)).1, fracRep_lt_one (r y)]) x hx
  have h₂ := le_phasePotential_sub hD hv hs hst (M := -M - c) (fun y hy => by
    linarith [(abs_le.1 (hM y hy)).2, fracRep_nonneg (r y)]) x hx
  rw [abs_le]
  constructor <;> linarith

end Comparison

/-! ### Harmonic shifts -/

section Harmonic

variable {r : Site d → UnitAddCircle} {u : Site d → ℝ}

/-- Shifting a phase by a function harmonic at `x` keeps its Laplacian at `x`. -/
theorem laplacian_sub_coe_of_laplacian_eq_zero {x : Site d} (hu : laplacian ω u x = 0) :
    laplacian ω (fun y => r y - (u y : UnitAddCircle)) x = laplacian ω r x := by
  have h := congrFun (laplacian_sub (ω := ω) r fun y => (u y : UnitAddCircle)) x
  simp only [Pi.sub_apply] at h
  rw [show (fun y => r y - (u y : UnitAddCircle)) = r - fun y => (u y : UnitAddCircle) from rfl,
    h, ← coe_laplacian, hu, AddCircle.coe_zero, sub_zero]

/-- The phase potential minus `u` has phase `r - u`. -/
theorem coe_phasePotential_sub (ω : Config d) (D : Finset (Site d)) (r : Site d → UnitAddCircle)
    (u : Site d → ℝ) (x : Site d) :
    ((phasePotential ω D r x - u x : ℝ) : UnitAddCircle) = r x - u x := by
  rw [AddCircle.coe_sub, coe_phasePotential]

/-- Subtracting a function harmonic on `D` does not change the Laplacian on `D`. -/
theorem laplacian_phasePotential_sub (hu : ∀ x ∈ D, laplacian ω u x = 0) :
    ∀ x ∈ D, laplacian ω (fun y => phasePotential ω D r y - u y) x =
      laplacian ω (phasePotential ω D r) x := by
  intro x hx
  rw [show (fun y => phasePotential ω D r y - u y) = phasePotential ω D r - u from rfl,
    laplacian_sub, Pi.sub_apply, hu x hx, sub_zero]

/-- `v_D(r - u)` and `v_D(r) - u` have the same phase, so they differ by an integer. -/
theorem exists_int_phasePotential_sub_sub (ω : Config d) (D : Finset (Site d))
    (r : Site d → UnitAddCircle) (u : Site d → ℝ) (x : Site d) :
    ∃ k : ℤ, phasePotential ω D (fun y => r y - (u y : UnitAddCircle)) x -
      (phasePotential ω D r x - u x) = k :=
  coe_eq_coe_iff_exists_int.1 (by rw [coe_phasePotential, coe_phasePotential_sub])

/-- **Harmonic shifts.** Let `D` be a finite set of sites of the infinite cluster, `r` a phase
with `L r = 0` on `D`, and `u` a real function harmonic on `D`. Then `v_D(r) - u` has phase
`r - u` and the same stable, burnable Laplacian on `D` as `v_D(r)`, so `(mp)` compares it with
`v_D(r - u)`: if `a ≤ u ≤ b` on the stencil, the integer `v_D(r - u) - (v_D(r) - u)` lies between
`⌊a⌋` and `⌈b⌉` on `D`. -/
theorem phasePotential_sub_harmonic (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hr : ∀ x ∈ D, laplacian ω r x = 0) (hu : ∀ x ∈ D, laplacian ω u x = 0) {a b : ℝ}
    (hab : ∀ y ∈ stencil ω D, a ≤ u y ∧ u y ≤ b) :
    ∀ x ∈ D, (⌊a⌋ : ℝ) ≤ phasePotential ω D (fun y => r y - (u y : UnitAddCircle)) x -
        (phasePotential ω D r x - u x) ∧
      phasePotential ω D (fun y => r y - (u y : UnitAddCircle)) x -
        (phasePotential ω D r x - u x) ≤ ⌈b⌉ := by
  intro x hx
  obtain ⟨s, hs, hst, hb⟩ := exists_laplacian_phasePotential hD hr
  have hv : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) →
      ((phasePotential ω D r y - u y : ℝ) : UnitAddCircle) = r y - u y :=
    fun y _ => coe_phasePotential_sub ω D r u y
  have hs' : ∀ x ∈ D, laplacian ω (fun y => phasePotential ω D r y - u y) x = s x :=
    fun x hx => (laplacian_phasePotential_sub hu x hx).trans (hs x hx)
  -- On the stencil the difference is an integer within one of `u`.
  have hq : ∀ y ∈ stencil ω D, ∃ k : ℤ,
      fracRep (r y - (u y : UnitAddCircle)) - (phasePotential ω D r y - u y) = k ∧
        |(k : ℝ) - u y| < 1 := by
    intro y hy
    obtain ⟨k, hk⟩ := exists_int_fracRep_add_sub (r y) (-u y)
    refine ⟨k, ?_, ?_⟩
    · rw [phasePotential_of_notMem hy.1, ← hk, AddCircle.coe_neg, ← sub_eq_add_neg]
      ring
    · rw [← hk, AddCircle.coe_neg, ← sub_eq_add_neg]
      convert abs_fracRep_sub_fracRep_lt_one (r y - (u y : UnitAddCircle)) (r y) using 2
      ring
  constructor
  · refine le_phasePotential_sub hD hv hs' hst (fun y hy => ?_) x hx
    obtain ⟨k, hk, hku⟩ := hq y hy
    rw [hk]
    have h1 : (⌊a⌋ : ℝ) < k + 1 := by
      linarith [Int.floor_le a, (hab y hy).1, (abs_lt.1 hku).1]
    exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast h1)
  · refine phasePotential_sub_le hD hv hs' hb (fun y hy => ?_) x hx
    obtain ⟨k, hk, hku⟩ := hq y hy
    rw [hk]
    have h1 : (k : ℝ) < ⌈b⌉ + 1 := by
      linarith [Int.le_ceil b, (hab y hy).2, (abs_lt.1 hku).2]
    exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast h1)

/-- **Harmonic shifts, absolute form.** If `u` is harmonic on `D` and `|u - c| ≤ M` on the
stencil, then `|v_D(r - u) - (v_D(r) - u) - c| ≤ M + 1` on `D`. -/
theorem abs_phasePotential_sub_harmonic_sub_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hr : ∀ x ∈ D, laplacian ω r x = 0) (hu : ∀ x ∈ D, laplacian ω u x = 0) {c M : ℝ}
    (hM : ∀ y ∈ stencil ω D, |u y - c| ≤ M) :
    ∀ x ∈ D, |phasePotential ω D (fun y => r y - (u y : UnitAddCircle)) x -
      (phasePotential ω D r x - u x) - c| ≤ M + 1 := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := phasePotential_sub_harmonic hD hr hu (a := c - M) (b := c + M)
    (fun y hy => ⟨by linarith [(abs_le.1 (hM y hy)).1], by linarith [(abs_le.1 (hM y hy)).2]⟩)
    x hx
  rw [abs_le]
  constructor
  · linarith [Int.sub_one_lt_floor (c - M)]
  · linarith [Int.ceil_lt_add_one (c + M)]

end Harmonic

/-! ### Small translations of the phase -/

section Translation

variable {r r' : Site d → UnitAddCircle} {h : Site d → ℝ}

/-- If `r'` agrees with `r + h` at `x` and its open neighbours, and `h` is harmonic at `x`, then
`L r' = L r` at `x`. -/
theorem laplacian_eq_of_eq_add_coe {x : Site d} (hh : laplacian ω h x = 0)
    (hr' : ∀ y, (y = x ∨ OpenAdj ω x y) → r' y = r y + h y) :
    laplacian ω r' x = laplacian ω r x := by
  rw [laplacian_congr (hr' x (Or.inl rfl)) fun y hxy => hr' y (Or.inr hxy)]
  have h₁ := congrFun (laplacian_add (ω := ω) r fun y => (h y : UnitAddCircle)) x
  simp only [Pi.add_apply] at h₁
  rw [show (fun y => r y + (h y : UnitAddCircle)) = r + fun y => (h y : UnitAddCircle) from rfl,
    h₁, ← coe_laplacian, hh, AddCircle.coe_zero, add_zero]

/-- **Translation by a harmonic function.** Let `h` be harmonic on the finite set `D` and let the
phase `r'` agree with `r + h` on `D` and its stencil. If
`a ≤ fracRep ∘ r' - fracRep ∘ r - h ≤ b` on `D` and its stencil, then
`a ≤ v_D(r') - v_D(r) - h ≤ b` on `D`. No hypothesis on `D` or `r` is needed: outside the
hypotheses of `phasePotential`, both potentials are the representatives in `[0, 1)`. -/
theorem phasePotential_add_harmonic {a b : ℝ} (hh : ∀ x ∈ D, laplacian ω h x = 0)
    (hr' : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → r' y = r y + h y)
    (hab : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) →
      a ≤ fracRep (r' y) - fracRep (r y) - h y ∧ fracRep (r' y) - fracRep (r y) - h y ≤ b) :
    ∀ x ∈ D, a ≤ phasePotential ω D r' x - phasePotential ω D r x - h x ∧
      phasePotential ω D r' x - phasePotential ω D r x - h x ≤ b := by
  have hL : ∀ x ∈ D, laplacian ω r' x = laplacian ω r x := fun x hx =>
    laplacian_eq_of_eq_add_coe (hh x hx) fun y hy => hr' y (by
      rcases hy with rfl | hxy
      · exact Or.inl hx
      · exact mem_or_mem_stencil_of_openAdj hx hxy)
  by_cases hyp : (D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ x ∈ D, laplacian ω r x = 0
  · obtain ⟨hD, hr⟩ := hyp
    obtain ⟨s, hs, hst, hb⟩ := exists_laplacian_phasePotential hD hr
    have hv : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) →
        ((phasePotential ω D r y + h y : ℝ) : UnitAddCircle) = r' y := fun y hy => by
      rw [AddCircle.coe_add, coe_phasePotential, hr' y hy]
    have hs' : ∀ x ∈ D, laplacian ω (fun y => phasePotential ω D r y + h y) x = s x := by
      intro x hx
      rw [show (fun y => phasePotential ω D r y + h y) = phasePotential ω D r + h from rfl,
        laplacian_add, Pi.add_apply, hh x hx, add_zero, hs x hx]
    intro x hx
    have h₁ := le_phasePotential_sub hD hv hs' hst (M := a) (fun y hy => by
      rw [phasePotential_of_notMem hy.1, ← sub_sub]
      exact (hab y (Or.inr hy)).1) x hx
    have h₂ := phasePotential_sub_le hD hv hs' hb (M := b) (fun y hy => by
      rw [phasePotential_of_notMem hy.1, ← sub_sub]
      exact (hab y (Or.inr hy)).2) x hx
    rw [← sub_sub] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · have hyp' : ¬((D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ x ∈ D, laplacian ω r' x = 0) :=
      fun ⟨hD, hr'0⟩ => hyp ⟨hD, fun x hx => (hL x hx).symm.trans (hr'0 x hx)⟩
    intro x hx
    rw [phasePotential_of_not hyp, phasePotential_of_not hyp']
    exact hab x (Or.inl hx)

/-- **Translation by a constant.** Translating the phase by a constant `c ∈ [0, 1]` changes the
phase potential by `c` plus an integer in `[-1, 0]`: if `r' = r + c` on `D` and its stencil, then
`-1 ≤ v_D(r') - v_D(r) - c ≤ 0` on `D`. -/
theorem phasePotential_add_const_close {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hr' : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → r' y = r y + c) :
    ∀ x ∈ D, -1 ≤ phasePotential ω D r' x - phasePotential ω D r x - c ∧
      phasePotential ω D r' x - phasePotential ω D r x - c ≤ 0 := by
  refine phasePotential_add_harmonic (h := fun _ => c) (fun x _ => laplacian_const ω c x) hr'
    fun y hy => ?_
  obtain ⟨k, hk⟩ := exists_int_fracRep_add_sub (r y) c
  have hlt := abs_fracRep_sub_fracRep_lt_one (r y + c) (r y)
  rw [← hr' y hy] at hk hlt
  rw [hk]
  have hk₁ : (-2 : ℝ) < k := by linarith [(abs_lt.1 hlt).1]
  have hk₂ : (k : ℝ) < 1 := by linarith [(abs_lt.1 hlt).2]
  have hk₁' : (-2 : ℤ) < k := by exact_mod_cast hk₁
  have hk₂' : k < (1 : ℤ) := by exact_mod_cast hk₂
  constructor
  · exact_mod_cast (by omega : (-1 : ℤ) ≤ k)
  · exact_mod_cast (by omega : k ≤ (0 : ℤ))

/-- If the real function `h` represents, on `D` and its stencil, a phase `g` with `L g = 0` in `𝕋`
on `D`, then `L h` is an integer on `D`. -/
theorem exists_int_laplacian_of_coe_eq {g : Site d → UnitAddCircle}
    (hg : ∀ x ∈ D, laplacian ω g x = 0)
    (hhg : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → (h y : UnitAddCircle) = g y) :
    ∀ x ∈ D, ∃ k : ℤ, laplacian ω h x = k := by
  intro x hx
  have hcoe : ((laplacian ω h x : ℝ) : UnitAddCircle) = 0 := by
    rw [coe_laplacian, ← hg x hx]
    exact laplacian_congr (hhg x (Or.inl hx)) fun y hxy =>
      hhg y (mem_or_mem_stencil_of_openAdj hx hxy)
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 hcoe
  exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩

/-- **Integer Laplacians of small functions vanish.** If `h` has an integer Laplacian on `D` and
`|h| < 1 / (4 d)` on `D` and its stencil, then `L h = 0` on `D`: at a site of `D`, each of the
`2 d` bonds contributes less than `1 / (2 d)` in absolute value. -/
theorem laplacian_eq_zero_of_abs_lt (hh : ∀ x ∈ D, ∃ k : ℤ, laplacian ω h x = k)
    (hsmall : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → |h y| < 1 / (4 * d)) :
    ∀ x ∈ D, laplacian ω h x = 0 := by
  intro x hx
  obtain ⟨k, hk⟩ := hh x hx
  set ε : ℝ := 1 / (4 * d) with hε
  have hεpos : 0 < ε := (abs_nonneg _).trans_lt (hsmall x (Or.inl hx))
  have hd : (0 : ℝ) < d := by
    by_contra hd
    have : (d : ℝ) = 0 := le_antisymm (not_lt.1 hd) (Nat.cast_nonneg d)
    rw [hε, this, mul_zero, div_zero] at hεpos
    exact lt_irrefl 0 hεpos
  have hdpos : 0 < d := by exact_mod_cast hd
  have hdε : (d : ℝ) * (4 * ε) = 1 := by
    rw [hε]
    field_simp
  have hx' := hsmall x (Or.inl hx)
  have hterm : ∀ y, OpenAdj ω x y → |h x - h y| < 2 * ε := fun y hxy => by
    have hy := hsmall y (mem_or_mem_stencil_of_openAdj hx hxy)
    linarith [abs_sub (h x) (h y)]
  have hlt : |laplacian ω h x| < 1 := by
    unfold laplacian
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ i : Fin d, |(if ω (x, i) then h x - h (x + unitVec i) else 0) +
          (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0)|
        < ∑ _i : Fin d, (2 * ε + 2 * ε) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hdpos⟩, Finset.mem_univ _⟩ fun i _ => ?_
          refine (abs_add_le _ _).trans_lt (add_lt_add ?_ ?_)
          · split_ifs with hb
            · exact hterm _ ⟨i, Or.inl ⟨rfl, hb⟩⟩
            · rw [abs_zero]
              linarith
          · split_ifs with hb
            · exact hterm _ ⟨i, Or.inr ⟨(sub_add_cancel x _).symm, hb⟩⟩
            · rw [abs_zero]
              linarith
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
  rw [hk] at hlt ⊢
  have : |k| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at this
  exact_mod_cast (by omega : k = 0)

/-- **Translation by a small phase.** Let `h` be real with integer Laplacian on `D` and
`|h| < 1 / (4 d)` on `D` and its stencil, and let `r' = r + h` on `D` and its stencil. Then
`|v_D(r') - v_D(r) - h| ≤ 1` on `D`. In particular `v_D(r')` and `v_D(r)` differ by less than
two. -/
theorem phasePotential_add_small_close (hh : ∀ x ∈ D, ∃ k : ℤ, laplacian ω h x = k)
    (hsmall : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → |h y| < 1 / (4 * d))
    (hr' : ∀ y, (y ∈ D ∨ y ∈ stencil ω D) → r' y = r y + h y) :
    ∀ x ∈ D, |phasePotential ω D r' x - phasePotential ω D r x - h x| ≤ 1 := by
  intro x hx
  have key := phasePotential_add_harmonic (a := -1) (b := 1)
    (laplacian_eq_zero_of_abs_lt hh hsmall) hr' (fun y hy => ?_) x hx
  · exact abs_le.2 key
  obtain ⟨k, hk⟩ := exists_int_fracRep_add_sub (r y) (h y)
  have hlt := abs_fracRep_sub_fracRep_lt_one (r y + h y) (r y)
  rw [← hr' y hy] at hk hlt
  rw [hk]
  -- `|h y| < 1 / (4 d) ≤ 1 / 4`.
  have hy := hsmall y hy
  have hεpos : (0 : ℝ) < 1 / (4 * d) := (abs_nonneg _).trans_lt hy
  have hd : (1 : ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [hd, Nat.cast_zero, mul_zero, div_zero] at hεpos
      exact absurd hεpos (lt_irrefl 0)
    · exact_mod_cast hd
  have hy1 : |h y| < 1 := by
    refine hy.trans_le ?_
    rw [div_le_one (by positivity)]
    linarith
  have hk₁ : (-2 : ℝ) < k := by linarith [(abs_lt.1 hlt).1, (abs_lt.1 hy1).2]
  have hk₂ : (k : ℝ) < 2 := by linarith [(abs_lt.1 hlt).2, (abs_lt.1 hy1).1]
  have hk₁' : (-2 : ℤ) < k := by exact_mod_cast hk₁
  have hk₂' : k < (2 : ℤ) := by exact_mod_cast hk₂
  constructor
  · exact_mod_cast (by omega : (-1 : ℤ) ≤ k)
  · exact_mod_cast (by omega : k ≤ (1 : ℤ))

end Translation

end SandpileBall
