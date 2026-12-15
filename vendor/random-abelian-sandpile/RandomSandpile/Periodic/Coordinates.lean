/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/Coordinates.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Connectivity
import RandomSandpile.Periodic.LeastAction
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


open SandpileBall

/-!
# Harmonic coordinates, integer slopes, the matrix `B` and the cell identity

Let `G` be a `ℤ^d`-periodic directed multigraph with finitely many types `F`, connected when
directions are forgotten, balanced at each type, with total shift zero.

Applying the incoming Laplacian `L` to a function of the type alone gives the operator `L₀` on
`F → K`. Its kernel is the constants (a maximum is propagated along incoming arrows, and the lift
is strongly connected), and its range is the subspace of functions with zero sum (balance shows the
range lies in it, and the dimensions agree by rank–nullity).

The map `h (k, i) = k + c i` is `L`-harmonic exactly when `c` solves `L₀ c = (net shift into i)`,
which is solvable because the shifts sum to zero; the solution can be taken rational with
`c i₀ = 0` at a chosen type. Hence for a suitable integer `D ≥ 1`, `x ↦ ⟪p, h x⟫` is an integer
valued `L`-harmonic function for `p ∈ D ℤ^d`.

The increment of `h` along the arrows with label `a` is `v a = shift a + c (tgt a) - c (src a)`, and
`B = ½ ∑_a v a (v a)ᵀ` is positive definite. For a symmetric matrix `A` and `Q_A X = Xᵀ A X / 2`,
the function `L (Q_A ∘ h)` depends only on the type, equal to `½ ∑_{tgt a = i} (v a)ᵀ A v a`, and
these constants sum to `tr (B A)`. Correcting by a function of the type gives a function whose
`L` is the constant `tr (B A) / card F`.

## Main results

* `PeriodicGraph.typeLaplacian_eq_zero_iff`: the kernel of `L₀` is the constants.
* `PeriodicGraph.exists_typeLaplacian_eq`: the range of `L₀` is the zero-sum functions.
* `PeriodicGraph.exists_harmonicOffset`: rational harmonic coordinates with `c i₀ = 0`.
* `PeriodicGraph.exists_integer_harmonic`: integer slopes.
* `PeriodicGraph.bMatrix_posDef`: `B` is positive definite.
* `PeriodicGraph.laplacian_quadForm_harmonicMap`: the cell identity.
* `PeriodicGraph.exists_typeCorrector`: the type corrector `ψ_A`.
-/

namespace RandomSandpile

namespace PeriodicGraph

open scoped Matrix

variable {d : ℕ} {F A : Type*} [DecidableEq F] [Fintype A] (G : PeriodicGraph d F A)

/-! ### Summing over the fibres of a label map -/

theorem sum_fiber [Fintype F] {M : Type*} [AddCommMonoid M] (g : A → F) (f : A → F → M) :
    ∑ i, ∑ a ∈ Finset.univ.filter (fun a => g a = i), f a i = ∑ a, f a (g a) := by
  calc ∑ i, ∑ a ∈ Finset.univ.filter (fun a => g a = i), f a i
      = ∑ i, ∑ a, if g a = i then f a i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ a, ∑ i, if g a = i then f a i else 0 := Finset.sum_comm
    _ = ∑ a, f a (g a) := Finset.sum_congr rfl fun a _ => by simp

/-! ### The operator `L₀` on functions of the type -/

/-- The incoming Laplacian applied to a function of the type alone:
`L₀ q i = ∑_{a : tgt a = i} (q (src a) - q i)`. -/
def typeLaplacian {M : Type*} [AddCommGroup M] (q : F → M) (i : F) : M :=
  ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), (q (G.src a) - q i)

/-- `L` applied to a function of `x.2` only is `L₀` of that function at `x.2`. -/
theorem laplacian_comp_snd {M : Type*} [AddCommGroup M] (q : F → M) (x : Site d × F) :
    G.laplacian (fun y => q y.2) x = G.typeLaplacian q x.2 := rfl

theorem typeLaplacian_add {M : Type*} [AddCommGroup M] (p q : F → M) :
    G.typeLaplacian (p + q) = G.typeLaplacian p + G.typeLaplacian q := by
  funext i
  simp only [typeLaplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by abel

theorem typeLaplacian_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r : R)
    (q : F → M) : G.typeLaplacian (r • q) = r • G.typeLaplacian q := by
  funext i
  simp only [typeLaplacian, Pi.smul_apply, Finset.smul_sum, smul_sub]

theorem typeLaplacian_const {M : Type*} [AddCommGroup M] (m : M) :
    G.typeLaplacian (fun _ => m) = 0 := by
  funext i
  simp [typeLaplacian]

theorem typeLaplacian_sub_const {M : Type*} [AddCommGroup M] (q : F → M) (m : M) :
    G.typeLaplacian (fun i => q i - m) = G.typeLaplacian q := by
  funext i
  simp [typeLaplacian]

/-- `L₀` as a linear map. -/
def typeLaplacianLin (R : Type*) [Ring R] : (F → R) →ₗ[R] (F → R) where
  toFun q := G.typeLaplacian q
  map_add' := G.typeLaplacian_add
  map_smul' r q := G.typeLaplacian_smul r q

/-- Rows and columns of `L₀` sum to zero: the sum of `L₀ q` over the types is zero, by balance. -/
theorem sum_typeLaplacian [Fintype F] {M : Type*} [AddCommGroup M] (hb : G.IsBalanced) (q : F → M) :
    ∑ i, G.typeLaplacian q i = 0 := by
  have h1 : ∑ i, G.typeLaplacian q i = ∑ a, (q (G.src a) - q (G.tgt a)) :=
    sum_fiber G.tgt (fun a i => q (G.src a) - q i)
  have h2 : ∑ a, q (G.src a) = ∑ a, q (G.tgt a) := by
    have e1 := sum_fiber G.src (fun _ i => q i)
    have e2 := sum_fiber G.tgt (fun _ i => q i)
    simp only [Finset.sum_const] at e1 e2
    rw [← e1, ← e2]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg (· • q i) (hb i)).symm
  rw [h1, Finset.sum_sub_distrib, h2, sub_self]

section Kernel

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Maximum principle: if `L₀ q = 0` and `q` is bounded by `M`, then at the end of an arrow where
`q` equals `M`, it equals `M` at the start of the arrow. -/
theorem eq_of_typeLaplacian_eq_zero_of_max {q : F → K} (h : G.typeLaplacian q = 0) {M : K}
    (hM : ∀ i, q i ≤ M) {a : A} (ha : q (G.tgt a) = M) : q (G.src a) = M := by
  have hz : ∑ b ∈ Finset.univ.filter (fun b => G.tgt b = G.tgt a),
      (q (G.src b) - q (G.tgt a)) = 0 := congrFun h (G.tgt a)
  have hnp : ∀ b ∈ Finset.univ.filter (fun b => G.tgt b = G.tgt a),
      q (G.src b) - q (G.tgt a) ≤ 0 := by
    intro b _
    rw [ha]
    linarith [hM (G.src b)]
  have := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hz a (by simp)
  linarith

/-- The kernel of `L₀` consists of the constants. -/
theorem typeLaplacian_eq_zero_iff [Finite F] [Nonempty F]
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift)
    {q : F → K} : G.typeLaplacian q = 0 ↔ ∃ t, q = fun _ => t := by
  constructor
  · intro h
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max q
    refine ⟨q i₀, funext fun i => ?_⟩
    have key : ∀ x y : Site d × F, Relation.ReflTransGen G.Arrow x y → q y.2 = q i₀ →
        q x.2 = q i₀ := by
      intro x y hxy
      induction hxy with
      | refl => exact id
      | @tail b c _ hbc ih =>
        intro hcM
        obtain ⟨a, h₁, h₂, -⟩ := hbc
        refine ih ?_
        rw [← h₁]
        refine G.eq_of_typeLaplacian_eq_zero_of_max h hi₀ ?_
        rw [h₂]
        exact hcM
    exact key (0, i) (0, i₀) (G.reflTransGen_arrow hc hb hd _ _) rfl
  · rintro ⟨t, rfl⟩
    exact G.typeLaplacian_const t

theorem ker_typeLaplacianLin [Finite F] [Nonempty F]
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift) :
    LinearMap.ker (G.typeLaplacianLin K) = K ∙ (fun _ => (1 : K)) := by
  ext q
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change G.typeLaplacian q = 0 ↔ _
  rw [G.typeLaplacian_eq_zero_iff hc hb hd]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by funext i; simp⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by funext i; simp⟩

/-- The functional sending a function on the types to its sum. -/
def sumFunctional [Fintype F] (K : Type*) [Field K] : (F → K) →ₗ[K] K where
  toFun q := ∑ i, q i
  map_add' p q := Finset.sum_add_distrib
  map_smul' r q := by simp [Finset.mul_sum]

theorem range_typeLaplacianLin [Fintype F] [Nonempty F]
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift) :
    LinearMap.range (G.typeLaplacianLin K) = LinearMap.ker (sumFunctional (F := F) K) := by
  have hle : LinearMap.range (G.typeLaplacianLin K) ≤
      LinearMap.ker (sumFunctional (F := F) K) := by
    rintro _ ⟨q, rfl⟩
    exact G.sum_typeLaplacian hb q
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hv : (fun _ => (1 : K)) ≠ (0 : F → K) := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary F))
  have h1 := LinearMap.finrank_range_add_finrank_ker (G.typeLaplacianLin K)
  rw [G.ker_typeLaplacianLin hc hb hd, finrank_span_singleton hv,
    Module.finrank_fintype_fun_eq_card] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (sumFunctional (F := F) K)
  have hsurj : LinearMap.range (sumFunctional (F := F) K) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t => ⟨Pi.single (Classical.arbitrary F) t, ?_⟩
    simp [sumFunctional]
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- The range of `L₀` consists of the functions with zero sum. -/
theorem exists_typeLaplacian_eq [Fintype F] [Nonempty F]
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift)
    {r : F → K} (hr : ∑ i, r i = 0) : ∃ q : F → K, G.typeLaplacian q = r := by
  have : r ∈ LinearMap.ker (sumFunctional (F := F) K) := hr
  rw [← G.range_typeLaplacianLin hc hb hd] at this
  obtain ⟨q, hq⟩ := this
  exact ⟨q, hq⟩

end Kernel

/-! ### Harmonic coordinates -/

/-- The map `h (k, i) = k + c i` from the lift to `ℝ^d`. -/
def harmonicMap (c : F → Fin d → ℝ) (x : Site d × F) : Fin d → ℝ :=
  fun j => (x.1 j : ℝ) + c x.2 j

/-- The increment `v a = shift a + c (tgt a) - c (src a)` of `h` along the arrows with label
`a`. -/
def arrowVec (c : F → Fin d → ℝ) (a : A) : Fin d → ℝ :=
  fun j => (G.shift a j : ℝ) + c (G.tgt a) j - c (G.src a) j

/-- The offsets `c` are harmonic when `h (k, i) = k + c i` satisfies `L h = 0`. -/
def IsHarmonicOffset (c : F → Fin d → ℝ) : Prop :=
  ∀ x, G.laplacian (harmonicMap c) x = 0

/-- The total shift of the arrows entering a vertex of type `i`. -/
def inShift (i : F) : Site d :=
  ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), G.shift a

omit [DecidableEq F] [Fintype A] in
/-- Along an arrow with label `a` the map `h` increases by `v a`. -/
theorem harmonicMap_arrow (c : F → Fin d → ℝ) {a : A} {x y : Site d × F} (h₁ : G.src a = x.2)
    (h₂ : G.tgt a = y.2) (h₃ : y.1 = x.1 + G.shift a) :
    harmonicMap c y = harmonicMap c x + G.arrowVec c a := by
  funext j
  simp only [harmonicMap, arrowVec, Pi.add_apply, h₁, h₂, h₃]
  push_cast
  ring

omit [DecidableEq F] [Fintype A] in
theorem harmonicMap_shift (c : F → Fin d → ℝ) {a : A} {x : Site d × F} (hx : G.tgt a = x.2) :
    harmonicMap c (x.1 - G.shift a, G.src a) = harmonicMap c x - G.arrowVec c a := by
  have := G.harmonicMap_arrow c (a := a) (x := (x.1 - G.shift a, G.src a)) (y := x) rfl hx
    (by simp)
  rw [this]
  abel

theorem laplacian_harmonicMap (c : F → Fin d → ℝ) (x : Site d × F) :
    G.laplacian (harmonicMap c) x =
      -∑ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2), G.arrowVec c a := by
  rw [← Finset.sum_neg_distrib]
  unfold laplacian
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [G.harmonicMap_shift c (Finset.mem_filter.1 ha).2]
  abel

theorem isHarmonicOffset_iff (c : F → Fin d → ℝ) :
    G.IsHarmonicOffset c ↔
      ∀ i, ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), G.arrowVec c a = 0 := by
  constructor
  · intro h i
    have := h (0, i)
    rw [G.laplacian_harmonicMap] at this
    exact neg_eq_zero.1 this
  · intro h x
    rw [G.laplacian_harmonicMap, h, neg_zero]

theorem sum_arrowVec_apply (c : F → Fin d → ℝ) (i : F) (j : Fin d) :
    (∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), G.arrowVec c a) j =
      (G.inShift i j : ℝ) - G.typeLaplacian (fun i => c i j) i := by
  simp only [Finset.sum_apply, inShift, typeLaplacian, arrowVec]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.1 ha).2]
  ring

/-- Under `HasZeroDrift` there are rational offsets `c`, with `c i₀ = 0` at a chosen type, such
that `h (k, i) = k + c i` is `L`-harmonic: `L₀ c = -L k` is solvable because the shifts sum to
zero. -/
theorem exists_harmonicOffset [Finite F] [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (i₀ : F) :
    ∃ c : F → Fin d → ℚ, c i₀ = 0 ∧ G.IsHarmonicOffset (fun i j => (c i j : ℝ)) := by
  have := Fintype.ofFinite F
  have hr : ∀ j : Fin d, ∑ i, ((G.inShift i j : ℤ) : ℚ) = 0 := by
    intro j
    have h1 : ∑ i, G.inShift i = ∑ a, G.shift a := sum_fiber G.tgt (fun a _ => G.shift a)
    have hd' : ∑ a, G.shift a = 0 := hd
    have h2 : ∑ i, G.inShift i j = 0 := by
      have := congrFun h1 j
      rw [hd'] at this
      simpa [Finset.sum_apply] using this
    exact_mod_cast h2
  choose q hq using fun j => G.exists_typeLaplacian_eq hc hb hd (hr j)
  have e : ∀ j i, G.typeLaplacian (fun i => ((q j i - q j i₀ : ℚ) : ℝ)) i =
      ((G.inShift i j : ℤ) : ℝ) := by
    intro j i
    have h1 : G.typeLaplacian (fun i => ((q j i - q j i₀ : ℚ) : ℝ)) i =
        ((G.typeLaplacian (fun i => q j i - q j i₀) i : ℚ) : ℝ) := by
      simp [typeLaplacian]
    rw [h1, G.typeLaplacian_sub_const (q j) (q j i₀), hq j]
    simp
  refine ⟨fun i j => q j i - q j i₀, by funext j; simp, ?_⟩
  rw [isHarmonicOffset_iff]
  intro i
  funext j
  have h1 := G.sum_arrowVec_apply (fun i j => ((q j i - q j i₀ : ℚ) : ℝ)) i j
  rw [h1]
  change (G.inShift i j : ℝ) - G.typeLaplacian (fun i => ((q j i - q j i₀ : ℚ) : ℝ)) i = 0
  rw [e j i]
  ring

omit [DecidableEq F] in
/-- A positive integer `D` with `D c i` integral for all `i`. -/
theorem exists_nat_mul_integral [Finite F] (c : F → Fin d → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i j, ∃ z : ℤ, (D : ℚ) * c i j = z := by
  have := Fintype.ofFinite F
  refine ⟨∏ i, ∏ j, (c i j).den,
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _, ?_⟩
  intro i j
  have hdvd : (c i j).den ∣ ∏ i, ∏ j, (c i j).den :=
    (Finset.dvd_prod_of_mem (fun j => (c i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (c i j).den) (Finset.mem_univ i))
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨(m : ℤ) * (c i j).num, ?_⟩
  have h := Rat.mul_den_eq_num (c i j)
  rw [hm]
  push_cast
  rw [← h]
  ring

theorem laplacian_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N)
    (q : Site d × F → M) (x : Site d × F) :
    G.laplacian (fun y => φ (q y)) x = φ (G.laplacian q x) := by
  simp [laplacian, map_sum, map_sub]

theorem laplacian_intCast (q : Site d × F → ℤ) (x : Site d × F) :
    ((G.laplacian q x : ℤ) : ℝ) = G.laplacian (fun y => (q y : ℝ)) x := by
  simp [laplacian]

/-- The harmonic function `x ↦ ⟪p, h x⟫` has zero Laplacian. -/
theorem laplacian_dotProduct_harmonicMap {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    (p : Fin d → ℝ) (x : Site d × F) :
    G.laplacian (fun y => ∑ j, p j * harmonicMap c y j) x = 0 := by
  have := G.laplacian_map
    (AddMonoidHom.mk' (fun v : Fin d → ℝ => ∑ j, p j * v j)
      (by intro a b; simp [mul_add, Finset.sum_add_distrib]))
    (harmonicMap c) x
  simpa [hh x] using this

/-- Integer slopes: if `D c i` is integral, then for every `m ∈ ℤ^d`, the function
`x ↦ ⟪D m, h x⟫` is the real value of an integer valued `L`-harmonic function. -/
theorem exists_integer_harmonic (c : F → Fin d → ℚ)
    (hh : G.IsHarmonicOffset (fun i j => (c i j : ℝ))) {D : ℕ}
    (hD : ∀ i j, ∃ z : ℤ, (D : ℚ) * c i j = z) (m : Site d) :
    ∃ q : Site d × F → ℤ, G.laplacian q = 0 ∧ ∀ x,
      (q x : ℝ) = ∑ j, ((D : ℝ) * m j) * harmonicMap (fun i j => (c i j : ℝ)) x j := by
  choose z hz using hD
  have hq : ∀ x : Site d × F, (((∑ j, m j * ((D : ℤ) * x.1 j + z x.2 j) : ℤ)) : ℝ) =
      ∑ j, ((D : ℝ) * m j) * harmonicMap (fun i j => (c i j : ℝ)) x j := by
    intro x
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (D : ℝ) * c x.2 j = z x.2 j := by exact_mod_cast hz x.2 j
    simp only [harmonicMap]
    rw [← h]
    ring
  refine ⟨fun x => ∑ j, m j * ((D : ℤ) * x.1 j + z x.2 j), ?_, hq⟩
  funext x
  apply Int.cast_injective (α := ℝ)
  rw [laplacian_intCast]
  have hfun : (fun y : Site d × F => (((∑ j, m j * ((D : ℤ) * y.1 j + z y.2 j) : ℤ)) : ℝ)) =
      fun y => ∑ j, ((D : ℝ) * m j) * harmonicMap (fun i j => (c i j : ℝ)) y j := funext hq
  rw [hfun, G.laplacian_dotProduct_harmonicMap hh]
  simp

/-! ### The matrix `B` -/

/-- The matrix `B = ½ ∑_a v a (v a)ᵀ`, where `v a` is the increment of `h` along the arrows with
label `a`. -/
noncomputable def bMatrix (c : F → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (1 / 2) * ∑ a, G.arrowVec c a i * G.arrowVec c a j

omit [DecidableEq F] in
theorem bMatrix_isSymm (c : F → Fin d → ℝ) : (G.bMatrix c).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [bMatrix, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit [DecidableEq F] in
theorem dotProduct_bMatrix_mulVec (c : F → Fin d → ℝ) (X Y : Fin d → ℝ) :
    X ⬝ᵥ G.bMatrix c *ᵥ Y =
      (1 / 2) * ∑ a, (X ⬝ᵥ G.arrowVec c a) * (Y ⬝ᵥ G.arrowVec c a) := by
  have h : ∀ i, X i * (G.bMatrix c *ᵥ Y) i =
      (1 / 2) * ∑ a, (X i * G.arrowVec c a i) * (Y ⬝ᵥ G.arrowVec c a) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, bMatrix, Matrix.of_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  calc X ⬝ᵥ G.bMatrix c *ᵥ Y = ∑ i, X i * (G.bMatrix c *ᵥ Y) i := rfl
    _ = ∑ i, (1 / 2) * ∑ a, (X i * G.arrowVec c a i) * (Y ⬝ᵥ G.arrowVec c a) :=
        Finset.sum_congr rfl fun i _ => h i
    _ = (1 / 2) * ∑ a, ∑ i, (X i * G.arrowVec c a i) * (Y ⬝ᵥ G.arrowVec c a) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (1 / 2) * ∑ a, (X ⬝ᵥ G.arrowVec c a) * (Y ⬝ᵥ G.arrowVec c a) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul]
        rfl

omit [DecidableEq F] [Fintype A] in
theorem harmonicMap_add_unit (c : F → Fin d → ℝ) (x : Site d × F) (j : Fin d) :
    harmonicMap c (x.1 + unitVec j, x.2) = harmonicMap c x + Pi.single j 1 := by
  funext k
  simp only [harmonicMap, unitVec, Pi.add_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

omit [DecidableEq F] [Fintype A] in
/-- If `ξ · v a = 0` for every label, then `ξ · h` is constant on a connected lift. -/
theorem dotProduct_harmonicMap_eq_of_connected (hc : G.IsConnected) (c : F → Fin d → ℝ)
    {ξ : Fin d → ℝ} (hξ : ∀ a, ξ ⬝ᵥ G.arrowVec c a = 0) (x y : Site d × F) :
    ξ ⬝ᵥ harmonicMap c x = ξ ⬝ᵥ harmonicMap c y := by
  have hr := (hc : G.undirected.Connected).preconnected x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail u v _ huv ih =>
    refine ih.trans ?_
    simp only [undirected, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with ⟨a, h₁, h₂, h₃⟩ | ⟨a, h₁, h₂, h₃⟩
    · rw [G.harmonicMap_arrow c h₁ h₂ h₃, dotProduct_add, hξ, add_zero]
    · rw [G.harmonicMap_arrow c h₁ h₂ h₃, dotProduct_add, hξ, add_zero]

omit [DecidableEq F] in
/-- `B` is positive definite: if `ξᵀ B ξ = 0`, then `ξ · h` is constant along arrows, hence
everywhere, and translation gives `ξ = 0`. -/
theorem bMatrix_posDef (hc : G.IsConnected) (c : F → Fin d → ℝ) : (G.bMatrix c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial]
    exact (G.bMatrix_isSymm c).apply i j
  · intro ξ hξ
    have hstar : star ξ = ξ := by
      ext i
      simp
    rw [hstar, G.dotProduct_bMatrix_mulVec]
    have hnn : ∀ a, 0 ≤ (ξ ⬝ᵥ G.arrowVec c a) * (ξ ⬝ᵥ G.arrowVec c a) :=
      fun a => mul_self_nonneg _
    have hsum_nn : 0 ≤ ∑ a, (ξ ⬝ᵥ G.arrowVec c a) * (ξ ⬝ᵥ G.arrowVec c a) :=
      Finset.sum_nonneg fun a _ => hnn a
    by_contra hneg
    have h0 : ∑ a, (ξ ⬝ᵥ G.arrowVec c a) * (ξ ⬝ᵥ G.arrowVec c a) = 0 := by
      have := not_lt.1 hneg
      linarith
    have hz : ∀ a, ξ ⬝ᵥ G.arrowVec c a = 0 := fun a =>
      mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => hnn a).1 h0 a (Finset.mem_univ a))
    apply hξ
    obtain ⟨x₀⟩ := (hc : G.undirected.Connected).nonempty
    funext j
    have h1 := G.dotProduct_harmonicMap_eq_of_connected hc c hz x₀ (x₀.1 + unitVec j, x₀.2)
    rw [harmonicMap_add_unit, dotProduct_add, dotProduct_single, mul_one] at h1
    simpa using h1

/-! ### The cell identity -/

omit [DecidableEq F] [Fintype A] in
/-- The quadratic form `Q_S X = Xᵀ S X / 2`. -/
noncomputable def quadForm (S : Matrix (Fin d) (Fin d) ℝ) (X : Fin d → ℝ) : ℝ := X ⬝ᵥ S *ᵥ X / 2

/-- The cell constant `C_i(S) = ∑_{a : tgt a = i} Q_S (v a) = ½ ∑_{a : tgt a = i} (v a)ᵀ S v a`. -/
noncomputable def cellConstant (c : F → Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (i : F) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), quadForm S (G.arrowVec c a)

theorem dotProduct_mulVec_comm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (X Y : Fin d → ℝ) :
    X ⬝ᵥ S *ᵥ Y = Y ⬝ᵥ S *ᵥ X := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hS.apply i j]
  ring

theorem quadForm_sub {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (X v : Fin d → ℝ) :
    quadForm S (X - v) = quadForm S X - X ⬝ᵥ S *ᵥ v + quadForm S v := by
  have h := dotProduct_mulVec_comm hS v X
  simp only [quadForm, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  linarith

/-- The cell identity: for a symmetric matrix `S`, `L (Q_S ∘ h) (k, i)` does not depend on `k`; it
is `C_i(S) = ½ ∑_{a : tgt a = i} (v a)ᵀ S v a`. -/
theorem laplacian_quadForm_harmonicMap {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (x : Site d × F) :
    G.laplacian (fun y => quadForm S (harmonicMap c y)) x = G.cellConstant c S x.2 := by
  have hs := (G.isHarmonicOffset_iff c).1 hh x.2
  have hterm : ∀ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
      quadForm S (harmonicMap c (x.1 - G.shift a, G.src a)) - quadForm S (harmonicMap c x) =
        quadForm S (G.arrowVec c a) - harmonicMap c x ⬝ᵥ S *ᵥ G.arrowVec c a := by
    intro a ha
    rw [G.harmonicMap_shift c (Finset.mem_filter.1 ha).2, quadForm_sub hS]
    ring
  simp only [laplacian, cellConstant]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← dotProduct_sum, ← Matrix.mulVec_sum,
    hs]
  simp

/-- The cell constants sum to the sum of `Q_S (v a)` over the labels. -/
theorem sum_cellConstant [Fintype F] (c : F → Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, G.cellConstant c S i = ∑ a, quadForm S (G.arrowVec c a) :=
  sum_fiber G.tgt (fun a _ => quadForm S (G.arrowVec c a))

omit [DecidableEq F] [Fintype A] in
theorem quadForm_eq_sum (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm S v = ∑ i, ∑ j, (1 / 2) * (S i j * v j * v i) := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq F] in
/-- `tr (B S) = ∑_a Q_S (v a)`, i.e. `B : S = ½ ∑_a (v a)ᵀ S v a`. -/
theorem trace_bMatrix_mul (c : F → Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (G.bMatrix c * S) = ∑ a, quadForm S (G.arrowVec c a) := by
  have comm3 : ∀ T : Fin d → Fin d → A → ℝ,
      ∑ i, ∑ j, ∑ a, T i j a = ∑ a, ∑ i, ∑ j, T i j a := by
    intro T
    calc ∑ i, ∑ j, ∑ a, T i j a = ∑ i, ∑ a, ∑ j, T i j a :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, T i j a := Finset.sum_comm
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, bMatrix, Matrix.of_apply,
    quadForm_eq_sum, Finset.mul_sum]
  refine (comm3 _).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Type correctors: for a symmetric matrix `S` there is `ψ : F → ℝ` with
`L (Q_S ∘ h + ψ) = tr (B S) / card F` everywhere. -/
theorem exists_typeCorrector [Fintype F] [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    ∃ ψ : F → ℝ, ∀ x : Site d × F,
      G.laplacian (fun y => quadForm S (harmonicMap c y) + ψ y.2) x =
        Matrix.trace (G.bMatrix c * S) / (Fintype.card F : ℝ) := by
  have hm : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∑ i, (Matrix.trace (G.bMatrix c * S) / (Fintype.card F : ℝ) -
      G.cellConstant c S i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      G.sum_cellConstant, ← G.trace_bMatrix_mul]
    field_simp
    ring
  obtain ⟨ψ, hψ⟩ := G.exists_typeLaplacian_eq hc hb hd hsum
  refine ⟨ψ, fun x => ?_⟩
  have e : G.laplacian (fun y => quadForm S (harmonicMap c y) + ψ y.2) x =
      G.laplacian (fun y => quadForm S (harmonicMap c y)) x + G.laplacian (fun y => ψ y.2) x :=
    congrFun (G.laplacian_add (fun y => quadForm S (harmonicMap c y)) (fun y => ψ y.2)) x
  rw [e, G.laplacian_quadForm_harmonicMap hh hS, laplacian_comp_snd, hψ]
  ring

/-! ### The choice of offsets does not matter -/

theorem typeLaplacian_eq_inShift {c : F → Fin d → ℝ} (h : G.IsHarmonicOffset c) (i : F)
    (j : Fin d) : G.typeLaplacian (fun i => c i j) i = (G.inShift i j : ℝ) := by
  have := G.sum_arrowVec_apply c i j
  rw [(G.isHarmonicOffset_iff c).1 h i, Pi.zero_apply] at this
  linarith

/-- Two harmonic offsets differ by a constant, so the increments `v a` do not depend on the
choice. -/
theorem arrowVec_eq_of_isHarmonicOffset [Finite F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c c' : F → Fin d → ℝ} (h : G.IsHarmonicOffset c)
    (h' : G.IsHarmonicOffset c') : G.arrowVec c' = G.arrowVec c := by
  have key : ∀ j, ∃ t : ℝ, ∀ i, c' i j = c i j + t := by
    intro j
    have h0 : G.typeLaplacian (fun i => c' i j - c i j) = 0 := by
      funext i
      have e1 := G.typeLaplacian_eq_inShift h' i j
      have e2 := G.typeLaplacian_eq_inShift h i j
      have e3 : G.typeLaplacian (fun i => c' i j - c i j) i =
          G.typeLaplacian (fun i => c' i j) i - G.typeLaplacian (fun i => c i j) i := by
        simp only [typeLaplacian, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e3, e1, e2]
      simp
    obtain ⟨t, ht⟩ := (G.typeLaplacian_eq_zero_iff hc hb hd).1 h0
    refine ⟨t, fun i => ?_⟩
    have := congrFun ht i
    linarith
  funext a j
  obtain ⟨t, ht⟩ := key j
  simp only [arrowVec, ht]
  ring

/-- The matrix `B` does not depend on the choice of the harmonic offsets. -/
theorem bMatrix_eq_of_isHarmonicOffset [Finite F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c c' : F → Fin d → ℝ} (h : G.IsHarmonicOffset c)
    (h' : G.IsHarmonicOffset c') : G.bMatrix c' = G.bMatrix c := by
  unfold bMatrix
  rw [G.arrowVec_eq_of_isHarmonicOffset hc hb hd h h']

end PeriodicGraph

end RandomSandpile
