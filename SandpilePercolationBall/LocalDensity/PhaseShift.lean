import SandpilePercolationBall.LocalDensity.Interface

/-!
# Comparison and shifts of the functions `v_D(r)`

Let `D` be a finite set of sites of the infinite cluster and `r` a function with values in `𝕋`,
harmonic on `D`. We compare the function `v_D(r)` of Lemma 3.1 (`phasePotential`) with other
functions by the comparison principle, Lemma 3.1: two real functions with the same fractional
parts on `D ∪ ∂D`, whose `-Δ` are stable sandpiles on `D` with no forbidden subconfiguration,
differ on `D` by at most their difference on `∂D`. In the code `∂D` is `stencil`.

* A function with fractional part `r` which is within `M` of a constant `c` on `∂D` gives
  `|v_D(r) - (v - c)| ≤ M + 1` on `D`.
* If `u` is harmonic on `D`, then `v_D(r - u) - (v_D(r) - u)` is an integer function, controlled by
  `u` on `∂D`.
* Translating `r` by a constant in `[0, 1]`, or by a small harmonic function, changes `v_D(r)` by
  the translation up to at most one.

## Main statements

* `sub_le_of_coe_eq_of_isStableOn_of_isBurnableOn`: the comparison principle.
* `phasePotential_sub_harmonic`: harmonic shifts.
* `phasePotential_add_const_close`, `phasePotential_add_small_close`: small translations.
-/

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {D : Finset (Site d)}

/-! ### Representatives in `[0, 1)` -/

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

/-! ### The comparison principle -/

section Comparison

/-- **The comparison principle**, Lemma 3.1. Let `v, v'` have the same fractional parts on `D ∪ ∂D`,
with `-Δ v` stable on `D` and `-Δ v'` without forbidden subconfiguration on `D`. Then `v - v' ≤ M`
on `D` as soon as this holds on `∂D`. -/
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

/-- **Upper comparison with `v_D(r)`.** Let `{v} = r` on `D ∪ ∂D` and let `-Δ v` be integer valued
on
`D` with no forbidden subconfiguration. Then `v_D(r) - v ≤ M` on `D` as soon as
`fracRep ∘ r - v ≤ M` on `∂D`. -/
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

/-- **Lower comparison with `v_D(r)`.** Let `{v} = r` on `D ∪ ∂D` and let `-Δ v` be a stable
sandpile
on `D`. Then `M ≤ v_D(r) - v` on `D` as soon as `M ≤ fracRep ∘ r - v` on `∂D`. -/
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

/-- **Two-sided comparison with `v_D(r)`.** Let `{v} = r` on `D ∪ ∂D` and let `-Δ v` be a stable
sandpile on `D` with no forbidden subconfiguration. If `|fracRep ∘ r - v - c| ≤ M` on `∂D`, then
`|v_D(r) - v - c| ≤ M` on `D`. -/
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

/-- **Comparison with boundary values close to a constant.** Let `{v} = r` on `D ∪ ∂D` and let
`-Δ v` be a stable sandpile on `D` with no forbidden subconfiguration. If `|v - c| ≤ M` on `∂D`,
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

/-- Subtracting from `r` a function harmonic at `x` keeps `Δ r` at `x`. -/
theorem laplacian_sub_coe_of_laplacian_eq_zero {x : Site d} (hu : laplacian ω u x = 0) :
    laplacian ω (fun y => r y - (u y : UnitAddCircle)) x = laplacian ω r x := by
  have h := congrFun (laplacian_sub (ω := ω) r fun y => (u y : UnitAddCircle)) x
  simp only [Pi.sub_apply] at h
  rw [show (fun y => r y - (u y : UnitAddCircle)) = r - fun y => (u y : UnitAddCircle) from rfl,
    h, ← coe_laplacian, hu, AddCircle.coe_zero, sub_zero]

/-- `v_D(r) - u` has fractional part `r - u`. -/
theorem coe_phasePotential_sub (ω : Config d) (D : Finset (Site d)) (r : Site d → UnitAddCircle)
    (u : Site d → ℝ) (x : Site d) :
    ((phasePotential ω D r x - u x : ℝ) : UnitAddCircle) = r x - u x := by
  rw [AddCircle.coe_sub, coe_phasePotential]

/-- Subtracting a function harmonic on `D` does not change `Δ` on `D`. -/
theorem laplacian_phasePotential_sub (hu : ∀ x ∈ D, laplacian ω u x = 0) :
    ∀ x ∈ D, laplacian ω (fun y => phasePotential ω D r y - u y) x =
      laplacian ω (phasePotential ω D r) x := by
  intro x hx
  rw [show (fun y => phasePotential ω D r y - u y) = phasePotential ω D r - u from rfl,
    laplacian_sub, Pi.sub_apply, hu x hx, sub_zero]

/-- `v_D(r - u)` and `v_D(r) - u` differ by an integer. -/
theorem exists_int_phasePotential_sub_sub (ω : Config d) (D : Finset (Site d))
    (r : Site d → UnitAddCircle) (u : Site d → ℝ) (x : Site d) :
    ∃ k : ℤ, phasePotential ω D (fun y => r y - (u y : UnitAddCircle)) x -
      (phasePotential ω D r x - u x) = k :=
  coe_eq_coe_iff_exists_int.1 (by rw [coe_phasePotential, coe_phasePotential_sub])

/-- **Harmonic shifts.** Let `r` and `u` be harmonic on `D`. If `a ≤ u ≤ b` on `∂D`, then the
integer `v_D(r - u) - (v_D(r) - u)` lies between `⌊a⌋` and `⌈b⌉` on `D`. -/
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
  -- On `∂D` the difference is an integer within one of `u`.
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

/-- **Harmonic shifts, absolute form.** If `u` is harmonic on `D` and `|u - c| ≤ M` on `∂D`, then
`|v_D(r - u) - (v_D(r) - u) - c| ≤ M + 1` on `D`. -/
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

/-! ### Small translations of `r` -/

section Translation

variable {r r' : Site d → UnitAddCircle} {h : Site d → ℝ}

/-- If `r'` agrees with `r + h` at `x` and its open neighbors, and `h` is harmonic at `x`, then
`Δ r' = Δ r` at `x`. -/
theorem laplacian_eq_of_eq_add_coe {x : Site d} (hh : laplacian ω h x = 0)
    (hr' : ∀ y, (y = x ∨ OpenAdj ω x y) → r' y = r y + h y) :
    laplacian ω r' x = laplacian ω r x := by
  rw [laplacian_congr (hr' x (Or.inl rfl)) fun y hxy => hr' y (Or.inr hxy)]
  have h₁ := congrFun (laplacian_add (ω := ω) r fun y => (h y : UnitAddCircle)) x
  simp only [Pi.add_apply] at h₁
  rw [show (fun y => r y + (h y : UnitAddCircle)) = r + fun y => (h y : UnitAddCircle) from rfl,
    h₁, ← coe_laplacian, hh, AddCircle.coe_zero, add_zero]

/-- **Translation by a harmonic function.** Let `h` be harmonic on `D` and `r' = r + h` on `D ∪ ∂D`.
If `a ≤ fracRep ∘ r' - fracRep ∘ r - h ≤ b` on `D ∪ ∂D`, then `a ≤ v_D(r') - v_D(r) - h ≤ b`
on `D`. -/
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

/-- **Translation by a constant.** If `c ∈ [0, 1]` and `r' = r + c` on `D ∪ ∂D`, then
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

/-- If the real function `h` represents on `D ∪ ∂D` a function `g` with values in `𝕋`, harmonic on
`D`, then `Δ h` is integer valued on `D`. -/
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

/-- **Small functions with integer Laplacian are harmonic.** If `Δ h` is integer valued on `D` and
`|h| < 1 / (4 d)` on `D ∪ ∂D`, then `Δ h = 0` on `D`. -/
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

/-- **Translation by a small function.** Let `Δ h` be integer valued on `D`, `|h| < 1 / (4 d)` on
`D ∪ ∂D` and `r' = r + h` there. Then `|v_D(r') - v_D(r) - h| ≤ 1` on `D`. -/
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
