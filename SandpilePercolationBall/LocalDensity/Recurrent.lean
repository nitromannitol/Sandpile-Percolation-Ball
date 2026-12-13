import SandpilePercolationBall.LocalDensity.Comparison
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Recurrent representatives on a finite set

Let `D` be a finite set of sites of the infinite cluster `V`, and let `L_D` be the Laplacian with
zero exterior values: `L_D f = (laplacian ω f)|_D` for `f` vanishing off `D`. Two height
functions `s, s'` lie in the same class on `D` (`SameClassOn ω D s s'`) when `s' = s + L_D f` on
`D` for an integer function `f` vanishing off `D`. Each class contains exactly one height function
that is stable and burnable on `D`.

* Uniqueness is the integer comparison principle (`le_of_isStableOn_of_isBurnableOn`).
* Existence. Every nonempty finite subset of `V` is left by an open bond, so the maximum principle
  holds on `D`, and `L_D` is injective. Its matrix therefore has a nonzero determinant `δ`, and
  the adjugate formula produces an integer function `f₀` vanishing off `D` with `L_D f₀ = δ²` on
  `D`; by the minimum principle `f₀ ≥ 0`. Adding a large multiple of `L f₀` to `s` makes every
  height on `D` at least the degree, and such a configuration is burnable on `D`. Firing unstable
  sites of `D` one at a time keeps the configuration burnable on `D` and in the class (grains
  leaving `D` are lost). This terminates: if `η - L v` is stable on `D` for some `v ≥ 0`, then a
  legal firing at `x` forces `v x ≥ 1`, and `fire x η - L (v - δ_x) = η - L v`, so the budget
  `∑_{x ∈ D} v x` drops by one at each firing (least action).

The same statement for real potentials: if `r` is real with `L r` integer on `D`, there is a
unique `v` with `v - r` integer on `D`, `v = r` off `D`, and `L v` stable and burnable on `D`.

## Main statements

* `nonpos_of_laplacian_nonpos`, `nonneg_of_laplacian_nonneg`: maximum and minimum principles.
* `eq_zero_of_laplacian_eq_zero`: `L_D` is injective.
* `exists_laplacian_ge_one`: an integer `f₀ ≥ 0` vanishing off `D` with `L f₀ ≥ 1` on `D`.
* `existsUnique_recurrent`: each class has exactly one stable burnable representative.
* `existsUnique_recurrent_zero`: the recurrent identity.
* `existsUnique_phasePotential`, `eq_of_phasePotential`: the form for real potentials.
-/

namespace SandpileBall

open Finset Matrix

variable {d : ℕ} {ω : Config d} {D : Finset (Site d)}

/-! ### Complements on the Laplacian -/

section Laplacian

variable {G : Type*} [AddCommGroup G]

/-- The Laplacian commutes with negation. -/
theorem laplacian_neg (f : Site d → G) : laplacian ω (-f) = -laplacian ω f := by
  have h := laplacian_sub (ω := ω) 0 f
  rwa [zero_sub, laplacian_zero, zero_sub] at h

/-- The Laplacian commutes with integer multiples. -/
theorem laplacian_zsmul (c : ℤ) (f : Site d → G) : laplacian ω (c • f) = c • laplacian ω f := by
  funext x
  simp only [laplacian, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [smul_add, smul_sub]

end Laplacian

/-- The Laplacian commutes with the cast from integers to reals. -/
theorem laplacian_intCast (f : Site d → ℤ) (x : Site d) :
    laplacian ω (fun y => (f y : ℝ)) x = ((laplacian ω f x : ℤ) : ℝ) := by
  unfold laplacian
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- A site has at most `degree ω x` open neighbours in any finite set. -/
theorem degreeIn_le_degree (E : Finset (Site d)) (x : Site d) : degreeIn ω E x ≤ degree ω x := by
  classical
  rw [← openDegreeIn_eq_degreeIn]
  unfold openDegreeIn degree bondIndicator
  refine Finset.sum_le_sum fun i _ => ?_
  refine Nat.add_le_add ?_ ?_ <;> split_ifs <;> simp_all

/-! ### Maximum principle -/

section MaximumPrinciple

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- At a site `x` where `f` is at least its values at the open neighbours, the Laplacian is
positive as soon as some open neighbour carries a strictly smaller value. -/
theorem laplacian_apply_pos {f : Site d → G} {x y : Site d}
    (hmax : ∀ z, OpenAdj ω x z → f z ≤ f x) (hxy : OpenAdj ω x y) (hlt : f y < f x) :
    0 < laplacian ω f x := by
  have h₁ : ∀ i, 0 ≤ (if ω (x, i) then f x - f (x + unitVec i) else 0) := fun i => by
    split_ifs with hω
    · exact sub_nonneg.2 (hmax _ ⟨i, Or.inl ⟨rfl, hω⟩⟩)
    · exact le_rfl
  have h₂ : ∀ i, 0 ≤ (if ω (x - unitVec i, i) then f x - f (x - unitVec i) else 0) := fun i => by
    split_ifs with hω
    · exact sub_nonneg.2 (hmax _ ⟨i, Or.inr ⟨(sub_add_cancel x _).symm, hω⟩⟩)
    · exact le_rfl
  obtain ⟨i, hi⟩ := hxy
  refine Finset.sum_pos' (fun j _ => add_nonneg (h₁ j) (h₂ j)) ⟨i, Finset.mem_univ i, ?_⟩
  rcases hi with ⟨rfl, hω⟩ | ⟨rfl, hω⟩
  · refine add_pos_of_pos_of_nonneg ?_ (h₂ i)
    rw [ite_eq_left hω]
    exact sub_pos.2 hlt
  · refine add_pos_of_nonneg_of_pos (h₁ i) ?_
    rw [add_sub_cancel_right, ite_eq_left hω]
    exact sub_pos.2 hlt

/-- **Maximum principle.** Let `D` be a finite set of sites of the infinite cluster. If `f ≤ 0`
off `D` and `laplacian ω f ≤ 0` on `D`, then `f ≤ 0` everywhere. -/
theorem nonpos_of_laplacian_nonpos (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {f : Site d → G} (hf : ∀ x, x ∉ D → f x ≤ 0) (hL : ∀ x ∈ D, laplacian ω f x ≤ 0)
    (x : Site d) : f x ≤ 0 := by
  classical
  by_contra hx
  rw [not_le] at hx
  have hxD : x ∈ D := by
    by_contra hxD
    exact absurd (hf x hxD) (not_le.2 hx)
  -- The maximum `f m > 0` of `f` over `D` and the plateau `P` where it is attained.
  obtain ⟨m, hmD, hm⟩ := D.exists_max_image f ⟨x, hxD⟩
  have hpos : 0 < f m := hx.trans_le (hm x hxD)
  have hle : ∀ z, f z ≤ f m := fun z => by
    by_cases hz : z ∈ D
    · exact hm z hz
    · exact (hf z hz).trans hpos.le
  set P : Finset (Site d) := D.filter (fun y => f y = f m)
  obtain ⟨a, haP, b, hbP, hab⟩ :=
    exists_openAdj_mem_notMem (S := P) (mem_filter.2 ⟨hmD, rfl⟩) (hD hmD)
  obtain ⟨haD, ha⟩ := mem_filter.1 haP
  have hlt : f b < f a := by
    rw [ha]
    refine lt_of_le_of_ne (hle b) fun hb => ?_
    by_cases hbD : b ∈ D
    · exact hbP (mem_filter.2 ⟨hbD, hb⟩)
    · exact absurd (hb ▸ hf b hbD) (not_le.2 hpos)
  exact absurd (hL a haD) (not_le.2 (laplacian_apply_pos (fun z _ => ha ▸ hle z) hab hlt))

/-- **Minimum principle.** Let `D` be a finite set of sites of the infinite cluster. If `f ≥ 0`
off `D` and `laplacian ω f ≥ 0` on `D`, then `f ≥ 0` everywhere. -/
theorem nonneg_of_laplacian_nonneg (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {f : Site d → G} (hf : ∀ x, x ∉ D → 0 ≤ f x) (hL : ∀ x ∈ D, 0 ≤ laplacian ω f x)
    (x : Site d) : 0 ≤ f x := by
  have h := nonpos_of_laplacian_nonpos hD (f := -f) (fun y hy => neg_nonpos.2 (hf y hy))
    (fun y hy => by
      rw [laplacian_neg, Pi.neg_apply]
      exact neg_nonpos.2 (hL y hy)) x
  exact neg_nonpos.1 h

/-- **Invertibility of the zero-exterior Laplacian.** Let `D` be a finite set of sites of the
infinite cluster. A function vanishing off `D` whose Laplacian vanishes on `D` is zero. -/
theorem eq_zero_of_laplacian_eq_zero (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {f : Site d → G} (hf : ∀ x, x ∉ D → f x = 0) (hL : ∀ x ∈ D, laplacian ω f x = 0) :
    f = 0 :=
  funext fun x => le_antisymm
    (nonpos_of_laplacian_nonpos hD (fun y hy => (hf y hy).le) (fun y hy => (hL y hy).le) x)
    (nonneg_of_laplacian_nonneg hD (fun y hy => (hf y hy).ge) (fun y hy => (hL y hy).ge) x)

end MaximumPrinciple

/-- Every nonempty finite set of sites of the infinite cluster is left by an open bond. -/
theorem exists_openAdj_mem_notMem_of_nonempty {S : Finset (Site d)} (hS : S.Nonempty)
    (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω) : ∃ a ∈ S, ∃ b ∉ S, OpenAdj ω a b := by
  obtain ⟨x, hx⟩ := hS
  exact exists_openAdj_mem_notMem hx (hSV hx)

/-! ### A positive integer potential -/

section Potential

/-- The extension by zero of a function on `D`. -/
def extendByZero (D : Finset (Site d)) (g : D → ℤ) : Site d → ℤ :=
  fun x => if h : x ∈ D then g ⟨x, h⟩ else 0

/-- On `D`, the extension by zero is the function itself. -/
theorem extendByZero_of_mem (g : D → ℤ) {x : Site d} (hx : x ∈ D) :
    extendByZero D g x = g ⟨x, hx⟩ := by
  simp [extendByZero, hx]

/-- Off `D`, the extension by zero vanishes. -/
theorem extendByZero_of_notMem (g : D → ℤ) {x : Site d} (hx : x ∉ D) :
    extendByZero D g x = 0 := by
  simp [extendByZero, hx]

/-- The zero-exterior Laplacian on `D`, as a `ℤ`-linear map on functions on `D`. -/
def dirichletLaplacian (ω : Config d) (D : Finset (Site d)) : (D → ℤ) →ₗ[ℤ] D → ℤ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun g x => laplacian ω (extendByZero D g) x
      map_zero' := by
        have : extendByZero D (0 : D → ℤ) = 0 := by
          funext x
          unfold extendByZero
          split_ifs <;> rfl
        rw [this, laplacian_zero]
        rfl
      map_add' := fun g g' => by
        have : extendByZero D (g + g') = extendByZero D g + extendByZero D g' := by
          funext x
          simp only [extendByZero, Pi.add_apply]
          split_ifs <;> simp
        rw [this, laplacian_add]
        rfl }

/-- The zero-exterior Laplacian is the Laplacian of the extension by zero, restricted to `D`. -/
theorem dirichletLaplacian_apply (g : D → ℤ) (x : D) :
    dirichletLaplacian ω D g x = laplacian ω (extendByZero D g) x := rfl

/-- Let `D` be a finite set of sites of the infinite cluster. Some integer function `f₀ ≥ 0`
vanishing off `D` has `laplacian ω f₀ ≥ 1` on `D`. It is obtained from the adjugate of the matrix
of the zero-exterior Laplacian, whose determinant `δ` is nonzero: `L_D f₀ = δ²` on `D`. -/
theorem exists_laplacian_ge_one (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) :
    ∃ f₀ : Site d → ℤ, (∀ x, x ∉ D → f₀ x = 0) ∧ (∀ x, 0 ≤ f₀ x) ∧
      ∀ x ∈ D, 1 ≤ laplacian ω f₀ x := by
  classical
  set A := LinearMap.toMatrix' (dirichletLaplacian ω D)
  have hA : ∀ g, A *ᵥ g = dirichletLaplacian ω D g := LinearMap.toMatrix'_mulVec _
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨g, hg, hAg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hz := eq_zero_of_laplacian_eq_zero hD (f := extendByZero D g)
      (fun x hx => extendByZero_of_notMem g hx) (fun x hx => by
        have := congrFun hAg ⟨x, hx⟩
        rwa [hA, dirichletLaplacian_apply] at this)
    refine hg (funext fun y => ?_)
    have := congrFun hz y
    rwa [extendByZero_of_mem g y.2] at this
  set g : D → ℤ := A.adjugate *ᵥ fun _ => A.det
  have hAg : A *ᵥ g = fun _ => A.det * A.det := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hL : ∀ x ∈ D, laplacian ω (extendByZero D g) x = A.det * A.det := fun x hx => by
    have := congrFun hAg ⟨x, hx⟩
    rwa [hA, dirichletLaplacian_apply] at this
  have hL₁ : ∀ x ∈ D, 1 ≤ laplacian ω (extendByZero D g) x := fun x hx => by
    rw [hL x hx]
    have := mul_self_pos.2 hdet
    omega
  refine ⟨extendByZero D g, fun x hx => extendByZero_of_notMem g hx, fun x => ?_, hL₁⟩
  exact nonneg_of_laplacian_nonneg hD (fun y hy => (extendByZero_of_notMem g hy).ge)
    (fun y hy => zero_le_one.trans (hL₁ y hy)) x

end Potential

/-! ### Stabilization inside `D` -/

section Stabilization

/-- An integer function is bounded above on a finite set by a nonnegative constant. -/
theorem exists_nonneg_forall_le (D : Finset (Site d)) (g : Site d → ℤ) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ x ∈ D, g x ≤ c :=
  ⟨∑ y ∈ D, |g y|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ hx =>
    (le_abs_self _).trans (Finset.single_le_sum (fun y _ => abs_nonneg (g y)) hx)⟩

/-- If `η - laplacian ω v` is stable at `x` for some `v ≥ 0`, and `x` can fire in `η`, then
`v x ≥ 1`. -/
theorem one_le_of_degree_le {η v : Site d → ℤ} {x : Site d} (hv : ∀ y, 0 ≤ v y)
    (hηv : η x - laplacian ω v x < degree ω x) (hx : (degree ω x : ℤ) ≤ η x) : 1 ≤ v x := by
  by_contra h
  have hle : laplacian ω v x ≤ 0 := laplacian_apply_nonpos hv (by have := hv x; omega)
  omega

/-- **Stabilization inside `D`.** Let `D` be a finite set of sites of the infinite cluster. If
`η - laplacian ω v` is stable on `D` for some `v ≥ 0` with `∑_{x ∈ D} v x ≤ n`, then firing
unstable sites of `D` stabilizes `η` on `D`. -/
theorem exists_isLegalSequence_lt_degree (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (n : ℕ) :
    ∀ η v : Site d → ℤ, (∀ x, 0 ≤ v x) → ∑ x ∈ D, v x ≤ n →
      (∀ x ∈ D, η x - laplacian ω v x < degree ω x) →
      ∃ xs : List (Site d), IsLegalSequence ω η xs ∧ (∀ x ∈ xs, x ∈ D) ∧
        ∀ x ∈ D, finalConfig ω η xs x < degree ω x := by
  induction n with
  | zero =>
    intro η v hv hsum hηv
    refine ⟨[], trivial, by simp, fun x hx => ?_⟩
    rw [finalConfig_nil]
    by_contra hle
    have h₁ := one_le_of_degree_le hv (hηv x hx) (not_lt.1 hle)
    have h₂ := Finset.single_le_sum (fun y _ => hv y) hx
    push_cast at hsum
    omega
  | succ n ih =>
    intro η v hv hsum hηv
    by_cases hst : ∀ x ∈ D, η x < degree ω x
    · exact ⟨[], trivial, by simp, by simpa using hst⟩
    push Not at hst
    obtain ⟨x, hxD, hx⟩ := hst
    have hvx := one_le_of_degree_le hv (hηv x hxD) hx
    -- Fire `x` and remove one firing of `x` from the budget `v`.
    obtain ⟨xs, hxs, hxsD, hfin⟩ := ih (fire ω x η) (v - fun y => if y = x then 1 else 0)
      (fun y => by
        by_cases hy : y = x
        · simp [hy, hvx]
        · simp [hy, hv y])
      (by
        simp only [Pi.sub_apply]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hxD]
        push_cast at hsum ⊢
        omega)
      (fun y hy => by
        have := hηv y hy
        simp only [laplacian_sub, fire, Pi.sub_apply]
        linarith)
    refine ⟨x :: xs, ⟨⟨hD hxD, hx⟩, hxs⟩, fun y hy => ?_, by rwa [finalConfig_cons]⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hxD
    · exact hxsD y hy

end Stabilization

/-! ### The class relation -/

section SameClass

/-- `s` and `s'` lie in the same class on `D`: `s' = s + laplacian ω f` on `D` for an integer
function `f` vanishing off `D`. -/
def SameClassOn (ω : Config d) (D : Finset (Site d)) (s s' : Site d → ℤ) : Prop :=
  ∃ f : Site d → ℤ, (∀ x, x ∉ D → f x = 0) ∧ ∀ x ∈ D, s' x = s x + laplacian ω f x

variable {s s' s'' : Site d → ℤ}

/-- The class relation is reflexive. -/
theorem SameClassOn.refl (s : Site d → ℤ) : SameClassOn ω D s s :=
  ⟨0, fun _ _ => rfl, fun x _ => by simp⟩

/-- The class relation is symmetric. -/
theorem SameClassOn.symm (h : SameClassOn ω D s s') : SameClassOn ω D s' s := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨-f, fun x hx => by simp [hf x hx], fun x hx => ?_⟩
  rw [laplacian_neg, Pi.neg_apply, hs x hx]
  ring

/-- The class relation is transitive. -/
theorem SameClassOn.trans (h : SameClassOn ω D s s') (h' : SameClassOn ω D s' s'') :
    SameClassOn ω D s s'' := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨f', hf', hs'⟩ := h'
  refine ⟨f + f', fun x hx => by simp [hf x hx, hf' x hx], fun x hx => ?_⟩
  rw [laplacian_add, Pi.add_apply, hs' x hx, hs x hx, add_assoc]

/-- The configuration produced by a legal sequence of firings inside `D` lies in the class of the
initial configuration. -/
theorem sameClassOn_finalConfig {η : Site d → ℤ} {xs : List (Site d)} (hxs : ∀ x ∈ xs, x ∈ D) :
    SameClassOn ω D η (finalConfig ω η xs) := by
  refine ⟨-fun y => (firingCount xs y : ℤ), fun y hy => ?_, fun y _ => ?_⟩
  · have : firingCount xs y = 0 := firingCount_eq_zero_iff.2 fun h => hy (hxs y h)
    simp [this]
  · rw [laplacian_neg, finalConfig, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg]

/-- **Uniqueness of the recurrent representative.** Two height functions in the same class on `D`
that are both stable and burnable on `D` agree on `D`. -/
theorem SameClassOn.eq_of_isStableOn_of_isBurnable (h : SameClassOn ω D s s')
    (hst : IsStableOn ω s D) (hb : IsBurnable ω s D)
    (hst' : IsStableOn ω s' D) (hb' : IsBurnable ω s' D) : ∀ x ∈ D, s' x = s x := by
  obtain ⟨f, hf, hs'⟩ := h
  have h₁ : ∀ x ∈ D, f x ≤ 0 := le_of_isStableOn_of_isBurnableOn (M := 0)
    (fun x hx => by
      simp only [← hs' x hx]
      exact hst' x hx) hb (fun _ _ y _ hy => (hf y hy).le)
  have h₂ : ∀ x ∈ D, (-f) x ≤ 0 := le_of_isStableOn_of_isBurnableOn (M := 0)
    (fun x hx => by
      simp only [laplacian_neg, Pi.neg_apply, hs' x hx, add_neg_cancel_right]
      exact hst x hx) hb' (fun _ _ y _ hy => by simp [hf y hy])
  have hf₀ : f = 0 := funext fun x => by
    by_cases hx : x ∈ D
    · have := h₂ x hx
      rw [Pi.neg_apply] at this
      exact le_antisymm (h₁ x hx) (by simpa using this)
    · exact hf x hx
  intro x hx
  rw [hs' x hx, hf₀, laplacian_zero, Pi.zero_apply, add_zero]

/-- **Existence of the recurrent representative.** Let `D` be a finite set of sites of the
infinite cluster. Every class on `D` contains a height function stable and burnable on `D`. -/
theorem exists_sameClassOn_isStableOn_isBurnable (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (s : Site d → ℤ) : ∃ s', SameClassOn ω D s s' ∧ IsStableOn ω s' D ∧ IsBurnable ω s' D := by
  obtain ⟨f₀, hf₀D, hf₀, hLf₀⟩ := exists_laplacian_ge_one hD
  -- Lift the heights on `D` above the degree.
  obtain ⟨c, hc₀, hc⟩ := exists_nonneg_forall_le D fun x => (degree ω x : ℤ) - s x
  set s₁ := s + laplacian ω (c • f₀)
  have hs₁ : ∀ x ∈ D, (degree ω x : ℤ) ≤ s₁ x := by
    intro x hx
    have h₁ := hc x hx
    have h₂ := hLf₀ x hx
    simp only [s₁, Pi.add_apply, laplacian_zsmul, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hclass₁ : SameClassOn ω D s s₁ :=
    ⟨c • f₀, fun x hx => by simp [hf₀D x hx], fun x _ => rfl⟩
  have hburn₁ : IsBurnable ω s₁ D := fun E hE hED => by
    obtain ⟨x, hx⟩ := hE
    exact ⟨x, hx, (Int.ofNat_le.2 (degreeIn_le_degree E x)).trans (hs₁ x (hED hx))⟩
  -- Stabilize inside `D`.
  obtain ⟨c', hc'₀, hc'⟩ := exists_nonneg_forall_le D fun x => s₁ x - degree ω x
  obtain ⟨xs, hxs, hxsD, hlt⟩ := exists_isLegalSequence_lt_degree hD
    (∑ x ∈ D, ((c' + 1) • f₀) x).toNat s₁ ((c' + 1) • f₀)
    (fun x => by simpa using mul_nonneg (by omega : (0 : ℤ) ≤ c' + 1) (hf₀ x))
    (Int.self_le_toNat _)
    (fun x hx => by
      have h₁ := hc' x hx
      have h₂ := hLf₀ x hx
      rw [laplacian_zsmul, Pi.smul_apply, smul_eq_mul]
      nlinarith)
  refine ⟨finalConfig ω s₁ xs, hclass₁.trans (sameClassOn_finalConfig hxsD),
    fun x hx => ⟨?_, hlt x hx⟩, ?_⟩
  · -- Legal firings keep the heights on `D` nonnegative.
    have := hxs.invariant (P := fun η _ => ∀ y ∈ D, 0 ≤ η y)
      (fun η _ z hη hz y hy => by
        by_cases hyz : y = z
        · subst hyz
          rw [fire_apply_self]
          linarith [hz.2]
        · exact (hη y hy).trans (le_fire_apply η hyz))
      (F := ∅) (fun y hy => (Int.natCast_nonneg _).trans (hs₁ y hy))
    exact this x hx
  · -- Legal firings keep the configuration burnable on `D`.
    have := hxs.invariant (P := fun η F => IsBurnable ω η ((D : Set (Site d)) ∪ F))
      (fun η F z hη hz => by
        rw [Finset.coe_insert, Set.union_insert]
        exact hη.fire hz)
      (F := ∅) (by rwa [Finset.coe_empty, Set.union_empty])
    exact this.mono Set.subset_union_left

/-- **Recurrent representatives.** Let `D` be a finite set of sites of the infinite cluster. Each
class of integer height functions on `D` modulo the zero-exterior Laplacian contains exactly one
height function that is stable and burnable on `D`. -/
theorem existsUnique_recurrent (ω : Config d) {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (s : Site d → ℤ) :
    ∃ s' : Site d → ℤ, SameClassOn ω D s s' ∧ IsStableOn ω s' D ∧ IsBurnable ω s' D ∧
      ∀ s'' : Site d → ℤ, SameClassOn ω D s s'' → IsStableOn ω s'' D → IsBurnable ω s'' D →
        ∀ x ∈ D, s'' x = s' x := by
  obtain ⟨s', hclass, hst, hb⟩ := exists_sameClassOn_isStableOn_isBurnable hD s
  exact ⟨s', hclass, hst, hb, fun s'' h'' hst'' hb'' =>
    (hclass.symm.trans h'').eq_of_isStableOn_of_isBurnable hst hb hst'' hb''⟩

/-- **The recurrent identity.** Let `D` be a finite set of sites of the infinite cluster. Exactly
one height function stable and burnable on `D` is the Laplacian, on `D`, of an integer function
vanishing off `D`. -/
theorem existsUnique_recurrent_zero (ω : Config d) {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) :
    ∃ e : Site d → ℤ, (∃ f : Site d → ℤ, (∀ x, x ∉ D → f x = 0) ∧
      ∀ x ∈ D, e x = laplacian ω f x) ∧ IsStableOn ω e D ∧ IsBurnable ω e D ∧
      ∀ e' : Site d → ℤ, (∃ f : Site d → ℤ, (∀ x, x ∉ D → f x = 0) ∧
        ∀ x ∈ D, e' x = laplacian ω f x) → IsStableOn ω e' D → IsBurnable ω e' D →
        ∀ x ∈ D, e' x = e x := by
  have hzero : ∀ e : Site d → ℤ, SameClassOn ω D 0 e ↔ ∃ f : Site d → ℤ,
      (∀ x, x ∉ D → f x = 0) ∧ ∀ x ∈ D, e x = laplacian ω f x := fun e => by
    simp only [SameClassOn, Pi.zero_apply, zero_add]
  obtain ⟨e, he, hst, hb, huniq⟩ := existsUnique_recurrent ω hD 0
  exact ⟨e, (hzero e).1 he, hst, hb, fun e' he' => huniq e' ((hzero e').2 he')⟩

end SameClass

/-! ### Phase potentials -/

section Phase

/-- **Phase potentials.** Let `D` be a finite set of sites of the infinite cluster and `r` a real
function whose Laplacian is an integer on `D`. Some `v` with `v - r` integer on `D` and `v = r`
off `D` has a Laplacian that is integer, stable, and burnable on `D`. It is unique by
`eq_of_phasePotential`. -/
theorem existsUnique_phasePotential (ω : Config d) {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (r : Site d → ℝ)
    (hr : ∀ x ∈ D, ∃ k : ℤ, laplacian ω r x = k) :
    ∃ v : Site d → ℝ, (∀ x ∈ D, ∃ k : ℤ, v x - r x = k) ∧ (∀ x, x ∉ D → v x = r x) ∧
      ∃ s : Site d → ℤ, (∀ x ∈ D, laplacian ω v x = s x) ∧ IsStableOn ω s D ∧
        IsBurnable ω s D := by
  choose! k hk using hr
  obtain ⟨s, ⟨f, hf, hs⟩, hst, hb⟩ := exists_sameClassOn_isStableOn_isBurnable hD k
  refine ⟨r + fun x => (f x : ℝ), fun x _ => ⟨f x, by simp⟩, fun x hx => by simp [hf x hx],
    s, fun x hx => ?_, hst, hb⟩
  rw [laplacian_add, Pi.add_apply, hk x hx, laplacian_intCast, hs x hx]
  push_cast
  ring

/-- **Uniqueness of phase potentials.** Let `v, v'` be real functions with `v - r` and `v' - r`
integer on the finite set `D`, `v = v' = r` off `D`, and Laplacians integer, stable, and burnable
on `D`. Then `v = v'`. -/
theorem eq_of_phasePotential {r v v' : Site d → ℝ} {s s' : Site d → ℤ}
    (hv : ∀ x ∈ D, ∃ k : ℤ, v x - r x = k) (hvr : ∀ x, x ∉ D → v x = r x)
    (hs : ∀ x ∈ D, laplacian ω v x = s x) (hst : IsStableOn ω s D) (hb : IsBurnable ω s D)
    (hv' : ∀ x ∈ D, ∃ k : ℤ, v' x - r x = k) (hv'r : ∀ x, x ∉ D → v' x = r x)
    (hs' : ∀ x ∈ D, laplacian ω v' x = s' x) (hst' : IsStableOn ω s' D)
    (hb' : IsBurnable ω s' D) : v = v' := by
  classical
  choose! k hk using hv
  choose! k' hk' using hv'
  funext x
  by_cases hx : x ∈ D
  · refine eq_of_isStableOn_of_isBurnableOn (k := fun y => if y ∈ D then k y - k' y else 0)
      hs hs' hst hb hst' hb' (fun y _ => ?_) (fun _ _ z _ hz => by rw [hvr z hz, hv'r z hz]) x hx
    split_ifs with hy
    · push_cast
      linarith [hk y hy, hk' y hy]
    · rw [hvr y hy, hv'r y hy, sub_self, Int.cast_zero]
  · rw [hvr x hx, hv'r x hx]

end Phase

end SandpileBall
