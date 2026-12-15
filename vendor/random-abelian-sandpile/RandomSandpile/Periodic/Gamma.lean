/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/Gamma.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Liouville
import Mathlib.Topology.Instances.Matrix


open SandpileBall

/-!
# The matrix set `Γ_L` and the contact lemma

Let `G` be a `ℤ^d`-periodic directed multigraph with finitely many types `F`, connected when
directions are forgotten, balanced at each type, with total shift zero, and let `c : F → Fin d → ℝ`
be a harmonic offset (`h (k, i) = k + c i` satisfies `L h = 0`).

The threshold at type `i` is `K_i = D_i - 1 = outDeg i - 1`, and the total threshold per cell is
`K = ∑ i, K_i`. The matrix set `Γ_G` (`PeriodicGraph.gammaSet`) consists of all real symmetric
`d × d` matrices `S` admitting an integer function `q : ℤ^d × F → ℤ` and a real affine function `ℓ`
such that `L q ≤ K_•` and `q ≥ Q_S ∘ h + ℓ ∘ h` everywhere on `ℤ^d × F`.

## Main definitions

* `PeriodicGraph.threshold`: the threshold `K_i = D_i - 1` at type `i`.
* `PeriodicGraph.totalThreshold`: the total threshold `K = ∑ i, K_i` per cell.
* `PeriodicGraph.quadPoly`: the quadratic polynomial `X ↦ Q_S(X) + v · X + a`.
* `PeriodicGraph.gammaSet`: the matrix set `Γ_G`.

## Main results

* `PeriodicGraph.gammaSet_eq_of_isHarmonicOffset`: `Γ_G` does not depend on the choice of harmonic
  offset `c`.
* `PeriodicGraph.mem_gammaSet_of_posSemidef_sub`: `Γ_G` is downward closed in the positive
  semidefinite order (Proposition 6.2).
* `PeriodicGraph.mem_gammaSet_of_neg_posSemidef`: `Γ_G` contains every negative semidefinite
  matrix (Proposition 6.2).
* `PeriodicGraph.trace_bMatrix_mul_le_of_mem_gammaSet`: `tr (B S) ≤ K` for every `S ∈ Γ_G`
  (Proposition 6.2).
* `PeriodicGraph.mem_gammaSet_of_min_contact`: the contact lemma by diagonal extraction
  (Lemma 6.1).
* `PeriodicGraph.isClosed_gammaSet`: `Γ_G` is closed (Proposition 6.2).
* `PeriodicGraph.mem_gammaSet_iff_forall_pos`: the `ε`-characterization of `Γ_G` without affine
  terms (Proposition 6.2).
-/

namespace RandomSandpile

namespace PeriodicGraph

open Filter Topology
open scoped Matrix

variable {d : ℕ} {F A : Type*} [DecidableEq F] [Fintype A] (G : PeriodicGraph d F A)

/-! ### Thresholds and quadratic polynomials -/

/-- The threshold `K_i = D_i - 1` at type `i`, as an integer. -/
def threshold (i : F) : ℤ := (G.outDeg i : ℤ) - 1

/-- The total threshold `K = ∑ i, K_i` per cell, as an integer. -/
def totalThreshold [Fintype F] : ℤ := ∑ i, G.threshold i

omit [DecidableEq F] [Fintype A] in
/-- The real quadratic polynomial `P(X) = Q_S(X) + v · X + a`. -/
noncomputable def quadPoly (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (a : ℝ)
    (X : Fin d → ℝ) : ℝ :=
  quadForm S X + v ⬝ᵥ X + a

section QuadFormAlgebra

omit [DecidableEq F] [Fintype A]

theorem quadForm_add_matrix (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (X : Fin d → ℝ) :
    quadForm (S₁ + S₂) X = quadForm S₁ X + quadForm S₂ X := by
  simp only [quadForm, Matrix.add_mulVec, dotProduct_add, add_div]

theorem quadForm_sub_matrix (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (X : Fin d → ℝ) :
    quadForm (S₁ - S₂) X = quadForm S₁ X - quadForm S₂ X := by
  simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub, sub_div]

theorem quadForm_smul_matrix (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (X : Fin d → ℝ) :
    quadForm (r • S) X = r * quadForm S X := by
  simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]

theorem quadForm_neg_matrix (S : Matrix (Fin d) (Fin d) ℝ) (X : Fin d → ℝ) :
    quadForm (-S) X = -quadForm S X := by
  simp only [quadForm, Matrix.neg_mulVec, dotProduct_neg, neg_div]

theorem quadForm_one (X : Fin d → ℝ) :
    quadForm (1 : Matrix (Fin d) (Fin d) ℝ) X = (∑ j, (X j) ^ 2) / 2 := by
  simp only [quadForm, Matrix.one_mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (sq (X j)).symm

theorem quadForm_smul_one (ε : ℝ) (X : Fin d → ℝ) :
    quadForm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) X = (ε / 2) * ∑ j, (X j) ^ 2 := by
  rw [quadForm_smul_matrix, quadForm_one]
  ring

theorem quadForm_add {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (X Y : Fin d → ℝ) :
    quadForm S (X + Y) = quadForm S X + (S *ᵥ X) ⬝ᵥ Y + quadForm S Y := by
  have h1 := dotProduct_mulVec_comm hS X Y
  have h2 : (S *ᵥ X) ⬝ᵥ Y = Y ⬝ᵥ S *ᵥ X := dotProduct_comm _ _
  simp only [quadForm, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  linarith

theorem quadPoly_add {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (v : Fin d → ℝ) (a : ℝ)
    (X Z : Fin d → ℝ) :
    quadPoly S v a (X + Z) - quadPoly S v a X =
      quadForm S Z + (S *ᵥ X + v) ⬝ᵥ Z := by
  simp only [quadPoly, quadForm_add hS, dotProduct_add, add_dotProduct]
  ring

theorem isSymm_of_posSemidef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) : S.IsSymm :=
  Matrix.isHermitian_iff_isSymm.1 hS.isHermitian

theorem quadForm_nonneg_of_posSemidef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (X : Fin d → ℝ) : 0 ≤ quadForm S X := by
  have h := hS.dotProduct_mulVec_nonneg X
  simp only [star_trivial] at h
  unfold quadForm
  linarith

end QuadFormAlgebra

/-! ### The matrix set `Γ_G` -/

/-- The matrix set `Γ_G`: symmetric `d × d` real matrices `S` admitting an integer function
`q : ℤ^d × F → ℤ` with `L q ≤ K_•` and a real affine function `X ↦ b · X + r` such that
`q x ≥ Q_S (h x) + b · h x + r` for every vertex `x`. -/
def gammaSet (c : F → Fin d → ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {S | S.IsSymm ∧ ∃ (q : Site d × F → ℤ) (b : Fin d → ℝ) (r : ℝ),
    (∀ x, G.laplacian q x ≤ G.threshold x.2) ∧
    (∀ x, quadForm S (harmonicMap c x) + b ⬝ᵥ harmonicMap c x + r ≤ (q x : ℝ))}

theorem isSymm_of_mem_gammaSet {c : F → Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S ∈ G.gammaSet c) : S.IsSymm :=
  hS.1

/-- Two harmonic offsets on a connected, balanced, zero-drift graph differ by a constant vector. -/
theorem exists_const_add_of_isHarmonicOffset [Finite F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c c' : F → Fin d → ℝ}
    (h : G.IsHarmonicOffset c) (h' : G.IsHarmonicOffset c') :
    ∃ t : Fin d → ℝ, ∀ i, c' i = c i + t := by
  have key : ∀ j : Fin d, ∃ t : ℝ, ∀ i : F, c' i j = c i j + t := by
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
  choose t ht using key
  exact ⟨t, fun i => funext fun j => ht j i⟩

/-- The set `Γ_G` does not depend on the choice of harmonic offsets `c`. -/
theorem gammaSet_eq_of_isHarmonicOffset [Finite F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c c' : F → Fin d → ℝ}
    (h : G.IsHarmonicOffset c) (h' : G.IsHarmonicOffset c') :
    G.gammaSet c' = G.gammaSet c := by
  have hsub : ∀ {c₁ c₂ : F → Fin d → ℝ}, G.IsHarmonicOffset c₁ → G.IsHarmonicOffset c₂ →
      G.gammaSet c₁ ⊆ G.gammaSet c₂ := by
    intro c₁ c₂ h₁ h₂ S ⟨hS, q, b, r, hL, hq⟩
    obtain ⟨t, ht⟩ := G.exists_const_add_of_isHarmonicOffset hc hb hd h₂ h₁
    have hmap : ∀ x : Site d × F, harmonicMap c₁ x = harmonicMap c₂ x + t := by
      intro x
      funext j
      simp only [harmonicMap, Pi.add_apply, ht x.2]
      ring
    refine ⟨hS, q, b + S *ᵥ t, r + quadForm S t + b ⬝ᵥ t, hL, fun x => ?_⟩
    have hx := hq x
    rw [hmap x, quadForm_add hS, dotProduct_add] at hx
    have hsym : (S *ᵥ harmonicMap c₂ x) ⬝ᵥ t = (S *ᵥ t) ⬝ᵥ harmonicMap c₂ x := by
      rw [dotProduct_comm, dotProduct_mulVec_comm hS, dotProduct_comm]
    rw [add_dotProduct]
    linarith
  exact Set.Subset.antisymm (hsub h' h) (hsub h h')

/-! ### Coercivity and existence of global minima -/

section Coercivity

omit [DecidableEq F] [Fintype A]

/-- Completing the square for `Q_{ε I}(X) + b · X`: for `ε > 0`,
`(ε / 2) ∑ X_j^2 + b · X ≥ (ε / 4) ∑ X_j^2 - ∑ b_j^2 / ε`. -/
theorem quadForm_smul_one_add_dotProduct_ge {ε : ℝ} (hε : 0 < ε) (b X : Fin d → ℝ) :
    (ε / 4) * ∑ j, (X j) ^ 2 - ∑ j, (b j) ^ 2 / ε ≤
      quadForm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) X + b ⬝ᵥ X := by
  rw [quadForm_smul_one, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsq : 0 ≤ (ε / 4) * (X j + 2 * b j / ε) ^ 2 := by positivity
  have hid : (ε / 2) * (X j) ^ 2 + b j * X j - ((ε / 4) * (X j) ^ 2 - (b j) ^ 2 / ε) =
      (ε / 4) * (X j + 2 * b j / ε) ^ 2 := by
    field_simp
    ring
  linarith

/-- A coercive function on `ℤ^d × F` (bounded below by `Q_{ε I}(h) + b · h + C` with `ε > 0`)
has finite sublevel sets. -/
theorem finite_sublevel_of_coercive [Finite F] (c : F → Fin d → ℝ) {f : Site d × F → ℝ}
    {ε : ℝ} (hε : 0 < ε) (b : Fin d → ℝ) (C : ℝ)
    (hf : ∀ x, quadForm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (harmonicMap c x) +
      b ⬝ᵥ harmonicMap c x + C ≤ f x) (M : ℝ) :
    {x : Site d × F | f x ≤ M}.Finite := by
  have := Fintype.ofFinite F
  have hcb : ∃ R : ℝ, 0 ≤ R ∧ ∀ i j, |c i j| ≤ R := by
    refine ⟨∑ i : F, ∑ j : Fin d, |c i j|,
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _, fun i j => ?_⟩
    have h1 : |c i j| ≤ ∑ j' : Fin d, |c i j'| :=
      Finset.single_le_sum (f := fun j' => |c i j'|) (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, |c i j'| ≤ ∑ i' : F, ∑ j' : Fin d, |c i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, |c i' j'|)
        (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  obtain ⟨R, -, hR⟩ := hcb
  set B₀ : ℝ := max 0 (4 * (M - C + ∑ j, (b j) ^ 2 / ε) / ε)
  set N : ℕ := Nat.ceil (1 + B₀ + R)
  let box : Finset (Site d × F) :=
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ
  refine box.finite_toSet.subset fun x hx => ?_
  change f x ≤ M at hx
  rw [Finset.mem_coe, Finset.mem_product]
  refine ⟨Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_, Finset.mem_univ _⟩
  have h1 := quadForm_smul_one_add_dotProduct_ge hε b (harmonicMap c x)
  have h2 : (ε / 4) * ∑ k, (harmonicMap c x k) ^ 2 ≤ M - C + ∑ k, (b k) ^ 2 / ε := by
    linarith [hf x]
  have h3 : (harmonicMap c x j) ^ 2 ≤ ∑ k, (harmonicMap c x k) ^ 2 :=
    Finset.single_le_sum (f := fun k => (harmonicMap c x k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have h4 : (harmonicMap c x j) ^ 2 ≤ B₀ := by
    have hdiv : ∑ k, (harmonicMap c x k) ^ 2 ≤ 4 * (M - C + ∑ k, (b k) ^ 2 / ε) / ε := by
      rw [le_div_iff₀ hε]
      linarith
    exact h3.trans (hdiv.trans (le_max_right _ _))
  have h5 : |harmonicMap c x j| ≤ 1 + (harmonicMap c x j) ^ 2 := by
    nlinarith [sq_nonneg (|harmonicMap c x j| - 1), sq_abs (harmonicMap c x j)]
  have h6 : |(x.1 j : ℝ)| ≤ (N : ℝ) := by
    have hsub : (x.1 j : ℝ) = harmonicMap c x j - c x.2 j := by
      simp [harmonicMap]
    calc |(x.1 j : ℝ)| = |harmonicMap c x j - c x.2 j| := by rw [hsub]
      _ ≤ |harmonicMap c x j| + |c x.2 j| := abs_sub _ _
      _ ≤ (1 + B₀) + R := add_le_add (h5.trans (by linarith)) (hR x.2 j)
      _ ≤ (N : ℝ) := Nat.le_ceil _
  rw [abs_le] at h6
  exact ⟨by exact_mod_cast h6.1, by exact_mod_cast h6.2⟩

/-- A coercive function on `ℤ^d × F` attains a global minimum. -/
theorem exists_global_min_of_coercive [Finite F] [Nonempty F] (c : F → Fin d → ℝ)
    {f : Site d × F → ℝ} {ε : ℝ} (hε : 0 < ε) (b : Fin d → ℝ) (C : ℝ)
    (hf : ∀ x, quadForm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (harmonicMap c x) +
      b ⬝ᵥ harmonicMap c x + C ≤ f x) :
    ∃ x₀ : Site d × F, ∀ x : Site d × F, f x₀ ≤ f x := by
  let x₁ : Site d × F := (0, Classical.arbitrary F)
  have hfin := finite_sublevel_of_coercive c hε b C hf (f x₁)
  have hne : hfin.toFinset.Nonempty := ⟨x₁, hfin.mem_toFinset.2 (show f x₁ ≤ f x₁ from le_rfl)⟩
  obtain ⟨x₀, hx₀S, hx₀Min⟩ := hfin.toFinset.exists_min_image f hne
  refine ⟨x₀, fun x => ?_⟩
  by_cases hx : f x ≤ f x₁
  · exact hx₀Min x (hfin.mem_toFinset.2 hx)
  · have hx₀le : f x₀ ≤ f x₁ := hfin.mem_toFinset.1 hx₀S
    linarith

end Coercivity

/-! ### Easy parts of Proposition 6.2 -/

/-- Downward closure of `Γ_G` in the positive semidefinite order (Proposition 6.2): if `S₂ ∈ Γ_G`
and `S₂ - S₁` is positive semidefinite, then `S₁ ∈ Γ_G`. -/
theorem mem_gammaSet_of_posSemidef_sub {c : F → Fin d → ℝ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₂ : S₂ ∈ G.gammaSet c) (hsub : (S₂ - S₁).PosSemidef) : S₁ ∈ G.gammaSet c := by
  obtain ⟨hS₂symm, q, b, r, hL, hq⟩ := hS₂
  have hS₁symm : S₁.IsSymm := by
    have hdiff : (S₂ - S₁).IsSymm := isSymm_of_posSemidef hsub
    have heq : S₁ = S₂ - (S₂ - S₁) := by abel
    rw [heq]
    exact hS₂symm.sub hdiff
  refine ⟨hS₁symm, q, b, r, hL, fun x => ?_⟩
  have hnn : 0 ≤ quadForm (S₂ - S₁) (harmonicMap c x) := quadForm_nonneg_of_posSemidef hsub _
  rw [quadForm_sub_matrix] at hnn
  linarith [hq x]

/-- When `d > 0`, a connected, balanced, zero-drift graph has at least one arrow leaving every
type. -/
theorem one_le_outDeg_of_pos [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) (i : F) : 1 ≤ G.outDeg i := by
  have hne : Nonempty A := by
    have hwalk : ∀ {u v : Site d × F}, G.undirected.Walk u v → u ≠ v → Nonempty A := by
      intro u v p hne
      cases p with
      | nil => exact absurd rfl hne
      | cons hadj _ =>
        simp only [undirected, SimpleGraph.fromRel_adj] at hadj
        rcases hadj.2 with ⟨a, -⟩ | ⟨a, -⟩ <;> exact ⟨a⟩
    have hneq : ((0 : Site d), i) ≠ (unitVec ⟨0, hpos⟩, i) := by
      intro h
      exact unitVec_ne_zero ⟨0, hpos⟩ (congrArg Prod.fst h).symm
    obtain ⟨p⟩ := (hc : G.undirected.Connected).preconnected (0, i) (unitVec ⟨0, hpos⟩, i)
    exact hwalk p hneq
  exact G.one_le_outDeg hc hb hd (0, i)

/-- Every negative semidefinite matrix belongs to `Γ_G`, witnessed by `q = 0` (Proposition 6.2),
provided every type has out-degree at least `1`. -/
theorem mem_gammaSet_of_neg_posSemidef (c : F → Fin d → ℝ) (hdeg : ∀ i, 1 ≤ G.outDeg i)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : (-S).PosSemidef) : S ∈ G.gammaSet c := by
  have hsymm : S.IsSymm := by
    have := isSymm_of_posSemidef hS
    simpa using this.neg
  refine ⟨hsymm, 0, 0, 0, fun x => ?_, fun x => ?_⟩
  · have hL : G.laplacian (0 : Site d × F → ℤ) x = 0 := G.laplacian_const 0 |> (congrFun · x)
    have h1 : (1 : ℤ) ≤ G.outDeg x.2 := by exact_mod_cast hdeg x.2
    rw [hL, threshold]
    omega
  · have hnn : 0 ≤ quadForm (-S) (harmonicMap c x) := quadForm_nonneg_of_posSemidef hS _
    rw [quadForm_neg_matrix] at hnn
    simp only [zero_dotProduct, add_zero, Pi.zero_apply, Int.cast_zero]
    linarith

/-- The zero matrix belongs to `Γ_G` when every type has out-degree at least `1`. -/
theorem zero_mem_gammaSet (c : F → Fin d → ℝ) (hdeg : ∀ i, 1 ≤ G.outDeg i) :
    (0 : Matrix (Fin d) (Fin d) ℝ) ∈ G.gammaSet c :=
  G.mem_gammaSet_of_neg_posSemidef c hdeg (by simp [Matrix.PosSemidef.zero])

/-- Type corrector shifted by the type thresholds: for symmetric `S` there is `ψ : F → ℝ` such that
`L (Q_S ∘ h + ψ) - K_•` is the constant `(tr (B S) - K) / card F`. -/
theorem exists_typeCorrector_threshold [Fintype F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    ∃ ψ : F → ℝ, ∀ x : Site d × F,
      G.laplacian (fun y => quadForm S (harmonicMap c y) + ψ y.2) x - (G.threshold x.2 : ℝ) =
        (Matrix.trace (G.bMatrix c * S) - (G.totalThreshold : ℝ)) / (Fintype.card F : ℝ) := by
  have hm : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∑ i : F, ((Matrix.trace (G.bMatrix c * S) - (G.totalThreshold : ℝ)) /
      (Fintype.card F : ℝ) + (G.threshold i : ℝ) - G.cellConstant c S i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, G.sum_cellConstant, ← G.trace_bMatrix_mul]
    have hK : ∑ i : F, (G.threshold i : ℝ) = (G.totalThreshold : ℝ) := by
      simp [totalThreshold]
    rw [hK]
    field_simp
    ring
  obtain ⟨ψ, hψ⟩ := G.exists_typeLaplacian_eq hc hb hd hsum
  refine ⟨ψ, fun x => ?_⟩
  have e : G.laplacian (fun y => quadForm S (harmonicMap c y) + ψ y.2) x =
      G.laplacian (fun y => quadForm S (harmonicMap c y)) x + G.laplacian (fun y => ψ y.2) x :=
    congrFun (G.laplacian_add (fun y => quadForm S (harmonicMap c y)) (fun y => ψ y.2)) x
  rw [e, G.laplacian_quadForm_harmonicMap hh hS, laplacian_comp_snd, hψ]
  ring

/-- Trace bound (Proposition 6.2): every matrix `S ∈ Γ_G` satisfies `tr (B S) ≤ K`. -/
theorem trace_bMatrix_mul_le_of_mem_gammaSet [Fintype F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S ∈ G.gammaSet c) :
    Matrix.trace (G.bMatrix c * S) ≤ (G.totalThreshold : ℝ) := by
  by_contra hgt
  push Not at hgt
  obtain ⟨hSsymm, q, b, r, hL, hq⟩ := hS
  set Δ : ℝ := Matrix.trace (G.bMatrix c * S) - (G.totalThreshold : ℝ)
  have hΔ : 0 < Δ := sub_pos.2 hgt
  set T : ℝ := |Matrix.trace (G.bMatrix c)| + 1
  have hT : 0 < T := by positivity
  set ε : ℝ := Δ / (2 * T)
  have hε : 0 < ε := by positivity
  set S' : Matrix (Fin d) (Fin d) ℝ := S - ε • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS'symm : S'.IsSymm := hSsymm.sub (Matrix.isSymm_one.smul ε)
  have htr' : (G.totalThreshold : ℝ) < Matrix.trace (G.bMatrix c * S') := by
    have hmul : G.bMatrix c * S' = G.bMatrix c * S - ε • G.bMatrix c := by
      simp [S', mul_sub]
    rw [hmul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have h1 : ε * Matrix.trace (G.bMatrix c) ≤ ε * |Matrix.trace (G.bMatrix c)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    have h2 : ε * |Matrix.trace (G.bMatrix c)| < Δ / 2 := by
      have : |Matrix.trace (G.bMatrix c)| < T := by linarith
      calc ε * |Matrix.trace (G.bMatrix c)| < ε * T := mul_lt_mul_of_pos_left this hε
        _ = Δ / 2 := by dsimp [ε]; field_simp
    linarith
  obtain ⟨ψ, hψ⟩ := G.exists_typeCorrector_threshold hc hb hd hh hS'symm
  -- The difference `g x = q x - (Q_{S'}(h x) + ψ(i(x)))` is coercive and attains a global minimum.
  let g : Site d × F → ℝ := fun x => (q x : ℝ) - (quadForm S' (harmonicMap c x) + ψ x.2)
  have hψb : ∃ Mψ : ℝ, ∀ i : F, ψ i ≤ Mψ := by
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max ψ
    exact ⟨ψ i₀, hi₀⟩
  obtain ⟨Mψ, hMψ⟩ := hψb
  have hcoerc : ∀ x, quadForm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (harmonicMap c x) +
      b ⬝ᵥ harmonicMap c x + (r - Mψ) ≤ g x := by
    intro x
    have hdiff : quadForm S (harmonicMap c x) - quadForm S' (harmonicMap c x) =
        quadForm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (harmonicMap c x) := by
      simp only [S', quadForm_sub_matrix]
      ring
    dsimp [g]
    linarith [hq x, hMψ x.2]
  obtain ⟨x₀, hx₀⟩ := exists_global_min_of_coercive c hε b (r - Mψ) hcoerc
  -- At the global minimum `x₀`, `L g x₀ ≥ 0`, while `L g x₀ ≤ -(tr (B S') - K) / card F < 0`.
  have hLg_nonneg : 0 ≤ G.laplacian g x₀ := by
    unfold laplacian
    exact Finset.sum_nonneg fun a _ => sub_nonneg.2 (hx₀ _)
  have hLg_neg : G.laplacian g x₀ < 0 := by
    have hsub : G.laplacian g x₀ = G.laplacian (fun y => (q y : ℝ)) x₀ -
        G.laplacian (fun y => quadForm S' (harmonicMap c y) + ψ y.2) x₀ :=
      congrFun (G.laplacian_sub (fun y => (q y : ℝ))
        (fun y => quadForm S' (harmonicMap c y) + ψ y.2)) x₀
    rw [hsub, ← G.laplacian_intCast]
    have hqx₀ : ((G.laplacian q x₀ : ℤ) : ℝ) ≤ (G.threshold x₀.2 : ℝ) := by
      exact_mod_cast hL x₀
    have hm : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hpos_rhs :
        0 < (Matrix.trace (G.bMatrix c * S') - (G.totalThreshold : ℝ)) / (Fintype.card F : ℝ) :=
      div_pos (sub_pos.2 htr') hm
    linarith [hψ x₀]
  linarith

/-! ### Diagonal extraction and the contact lemma (Lemma 6.1) -/

section ContactHelpers

omit [DecidableEq F] [Fintype A]

/-- Entrywise limit of symmetric matrices is symmetric. -/
theorem isSymm_of_tendsto {M : ℕ → Matrix (Fin d) (Fin d) ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hMsymm : ∀ n, (M n).IsSymm) (hMlim : Tendsto M atTop (𝓝 S)) : S.IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have h1 : Tendsto (fun n => M n i j) atTop (𝓝 (S i j)) :=
    (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hMlim) i)) j
  have h2 : Tendsto (fun n => M n j i) atTop (𝓝 (S j i)) :=
    (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hMlim) j)) i
  have heq : (fun n => M n j i) = fun n => M n i j := funext fun n => (hMsymm n).apply i j
  rw [heq] at h2
  exact tendsto_nhds_unique h2 h1

/-- `quadForm (M n) Z → quadForm S Z` when `M n → S`. -/
theorem tendsto_quadForm {M : ℕ → Matrix (Fin d) (Fin d) ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hMlim : Tendsto M atTop (𝓝 S)) (Z : Fin d → ℝ) :
    Tendsto (fun n => quadForm (M n) Z) atTop (𝓝 (quadForm S Z)) := by
  simp only [quadForm_eq_sum]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hij : Tendsto (fun n => M n i j) atTop (𝓝 (S i j)) :=
    (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hMlim) i)) j
  exact tendsto_const_nhds.mul ((hij.mul tendsto_const_nhds).mul tendsto_const_nhds)

/-- `b n · Z → b₀ · Z` when `b n → b₀`. -/
theorem tendsto_dotProduct_left {b : ℕ → Fin d → ℝ} {b₀ : Fin d → ℝ}
    (hb : Tendsto b atTop (𝓝 b₀)) (Z : Fin d → ℝ) :
    Tendsto (fun n => b n ⬝ᵥ Z) atTop (𝓝 (b₀ ⬝ᵥ Z)) := by
  simp only [dotProduct]
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (tendsto_pi_nhds.1 hb j).mul tendsto_const_nhds

/-- Every sequence in a finite type has a constant subsequence. -/
theorem exists_subseq_const_of_finite [Finite F] (f : ℕ → F) :
    ∃ (i : F) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, f (φ n) = i := by
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber f
  have hstep : ∀ k : ℕ, ∃ m, k < m ∧ f m = i := by
    intro k
    by_contra h
    push Not at h
    exact (Set.infinite_coe_iff.1 hi)
      ((Set.finite_le_nat k).subset fun m hm => not_lt.1 fun hlt => h m hlt hm)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) fun _ prev => Classical.choose (hstep prev)
  have hlt : ∀ n, φ n < φ (n + 1) := fun n => (Classical.choose_spec (hstep (φ n))).1
  have hval : ∀ n, f (φ n) = i := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ n => exact (Classical.choose_spec (hstep (φ n))).2
  exact ⟨i, φ, strictMono_nat_of_lt_succ hlt, hval⟩

/-- Diagonal extraction on a countable index set: a sequence of integer-valued functions that is
eventually bounded at every point has a subsequence that is eventually constant at every point. -/
theorem exists_subseq_eventually_eq_of_bounded {ι : Type*} [Countable ι] (H : ℕ → ι → ℤ)
    (hbdd : ∀ x : ι, ∃ (L U : ℤ) (N : ℕ), ∀ n ≥ N, L ≤ H n x ∧ H n x ≤ U) :
    ∃ (ψ : ℕ → ℕ) (q : ι → ℤ), StrictMono ψ ∧ ∀ x : ι, ∀ᶠ n in atTop, H (ψ n) x = q x := by
  choose L U N hN using hbdd
  let α : ι → Type := fun x => {z : ℤ // L x ≤ z ∧ z ≤ U x}
  have : ∀ x : ι, Finite (α x) := fun x => by
    refine Finite.of_injective (β := ↥(Finset.Icc (L x) (U x)))
      (fun z => ⟨z.1, Finset.mem_Icc.2 z.2⟩) ?_
    intro z₁ z₂ h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  have : ∀ x : ι, CompactSpace (α x) := fun _ => Finite.compactSpace
  let H' : ℕ → ∀ x : ι, α x := fun n x =>
    if h : N x ≤ n then ⟨H n x, hN x n h⟩ else ⟨H (N x) x, hN x (N x) le_rfl⟩
  obtain ⟨q', -, ψ, hψmono, hψlim⟩ :=
    isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (H' n))
  refine ⟨ψ, fun x => (q' x).1, hψmono, fun x => ?_⟩
  have hxlim : Tendsto (fun n => H' (ψ n) x) atTop (𝓝 (q' x)) :=
    (tendsto_pi_nhds.1 hψlim) x
  have hxeq : ∀ᶠ n in atTop, H' (ψ n) x = q' x := by
    rwa [nhds_discrete, tendsto_pure] at hxlim
  have hxN : ∀ᶠ n in atTop, N x ≤ ψ n :=
    hψmono.tendsto_atTop.eventually (eventually_ge_atTop (N x))
  filter_upwards [hxeq, hxN] with n heq hge
  have hval : (H' (ψ n) x).1 = (q' x).1 := congrArg Subtype.val heq
  simpa [H', hge] using hval

end ContactHelpers

/-- The incoming Laplacian commutes with translation in the cell index. -/
theorem laplacian_translate {M : Type*} [AddCommGroup M] (q : Site d × F → M)
    (k₀ : Site d) (y : Site d × F) :
    G.laplacian (fun z => q (z.1 + k₀, z.2)) y = G.laplacian q (y.1 + k₀, y.2) := by
  unfold laplacian
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  have h : y.1 - G.shift a + k₀ = y.1 + k₀ - G.shift a := by abel
  rw [h]

/-- If `L H y ≤ K_{y.2}` and `a` is an arrow label from `y'` to `y`, then `H y'` is bounded above
in terms of `H y`, `K_{y.2}`, and the values of `H` at the remaining incoming arrows into `y`. -/
theorem le_of_laplacian_le_of_arrow_label [DecidableEq A] {H : Site d × F → ℤ} {y' y : Site d × F}
    {a : A} (hL : G.laplacian H y ≤ G.threshold y.2)
    (hsrc : G.src a = y'.2) (htgt : G.tgt a = y.2) (hshift : y.1 = y'.1 + G.shift a) :
    H y' ≤ (G.inDeg y.2 : ℤ) * H y + G.threshold y.2 -
      ∑ b ∈ (Finset.univ.filter (fun b => G.tgt b = y.2)).erase a,
        H (y.1 - G.shift b, G.src b) := by
  have ha : a ∈ Finset.univ.filter (fun b => G.tgt b = y.2) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, htgt⟩
  have hsum : G.laplacian H y =
      (∑ b ∈ Finset.univ.filter (fun b => G.tgt b = y.2), H (y.1 - G.shift b, G.src b)) -
        (G.inDeg y.2 : ℤ) * H y := by
    unfold laplacian inDeg
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsplit := Finset.add_sum_erase (Finset.univ.filter (fun b => G.tgt b = y.2))
    (fun b => H (y.1 - G.shift b, G.src b)) ha
  have hpred : (y.1 - G.shift a, G.src a) = y' :=
    Prod.ext (by rw [hshift]; exact add_sub_cancel_right _ _) hsrc
  rw [hpred] at hsplit
  linarith

/-- **Contact lemma (Lemma 6.1).** Let `q n : ℤ^d × F → ℤ`, `U n ⊆ ℤ^d × F`, `x n : ℤ^d × F`, and
let `P n = quadPoly (M n) (v n) (a n)` be quadratic polynomials with symmetric Hessians `M n → S`.
Suppose `L (q n) ≤ K_•` on `U n`, `q n - P n ∘ h` is minimized over `U n` at `x n`, and for every
vertex `y`, `(y.1 + (x n).1, y.2) ∈ U n` for all sufficiently large `n`. Then `S ∈ Γ_G`. -/
theorem mem_gammaSet_of_min_contact [Fintype F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {q : ℕ → Site d × F → ℤ} {U : ℕ → Set (Site d × F)} {x : ℕ → Site d × F}
    {M : ℕ → Matrix (Fin d) (Fin d) ℝ} {v : ℕ → Fin d → ℝ} {a : ℕ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ}
    (hMsymm : ∀ n, (M n).IsSymm)
    (hMlim : Tendsto M atTop (𝓝 S))
    (hL : ∀ n, ∀ y ∈ U n, G.laplacian (q n) y ≤ G.threshold y.2)
    (hmin : ∀ n, ∀ y ∈ U n,
      (q n (x n) : ℝ) - quadPoly (M n) (v n) (a n) (harmonicMap c (x n)) ≤
        (q n y : ℝ) - quadPoly (M n) (v n) (a n) (harmonicMap c y))
    (hexh : ∀ y : Site d × F, ∀ᶠ n in atTop, (y.1 + (x n).1, y.2) ∈ U n) :
    S ∈ G.gammaSet c := by
  classical
  have hSsymm : S.IsSymm := isSymm_of_tendsto hMsymm hMlim
  -- Step 1: Pass to a subsequence where `x n` has a fixed type `i`.
  obtain ⟨i, φ₁, hφ₁mono, hφ₁type⟩ := exists_subseq_const_of_finite (fun n => (x n).2)
  -- Choose a rational harmonic offset `c₀` and an integer `D > 0` with `D c₀` integral.
  obtain ⟨c₀, -, hc₀⟩ := G.exists_harmonicOffset hc hb hd i
  let c₀R : F → Fin d → ℝ := fun j r => (c₀ j r : ℝ)
  obtain ⟨t, ht⟩ := G.exists_const_add_of_isHarmonicOffset hc hb hd hc₀ hh
  obtain ⟨D, hDpos, hD⟩ := exists_nat_mul_integral c₀
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hDpos
  -- Step 2: Round `∇ P_{φ₁ n}(h(x_{φ₁ n}))` to `D ℤ^d` with bounded remainders `b n ∈ [0, D]^d`.
  let g : ℕ → Fin d → ℝ := fun n => M (φ₁ n) *ᵥ harmonicMap c (x (φ₁ n)) + v (φ₁ n)
  let m : ℕ → Site d := fun n r => ⌊g n r / (D : ℝ)⌋
  let p : ℕ → Fin d → ℝ := fun n r => (D : ℝ) * (m n r : ℝ)
  let b : ℕ → Fin d → ℝ := fun n => g n - p n
  have hb_mem : ∀ n, b n ∈ Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) (D : ℝ)) := by
    intro n r _
    simp only [b, p, m, Pi.sub_apply, Set.mem_Icc]
    have hfl : (⌊g n r / (D : ℝ)⌋ : ℝ) ≤ g n r / (D : ℝ) := Int.floor_le _
    have hlt : g n r / (D : ℝ) < (⌊g n r / (D : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (D : ℝ) * (⌊g n r / (D : ℝ)⌋ : ℝ) ≤ g n r := by
      have := mul_le_mul_of_nonneg_left hfl hDposR.le
      rwa [mul_div_cancel₀ _ hDposR.ne'] at this
    have h2 : g n r < (D : ℝ) * ((⌊g n r / (D : ℝ)⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hlt hDposR
      rwa [mul_div_cancel₀ _ hDposR.ne'] at this
    exact ⟨by linarith, by linarith⟩
  have hcomp : IsCompact (Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) (D : ℝ))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨b₀, -, φ₂, hφ₂mono, hb_lim⟩ := hcomp.tendsto_subseq hb_mem
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφmono : StrictMono φ := hφ₁mono.comp hφ₂mono
  have hMlim' : Tendsto (fun n => M (φ n)) atTop (𝓝 S) :=
    hMlim.comp hφmono.tendsto_atTop
  have hexh' : ∀ y : Site d × F, ∀ᶠ n in atTop, (y.1 + (x (φ n)).1, y.2) ∈ U (φ n) :=
    fun y => hφmono.tendsto_atTop.eventually (hexh y)
  -- Step 3: Build integer harmonic functions `w n` representing `p (φ₂ n) · h₀` and define `H n`.
  choose w hwL hwval using fun n => G.exists_integer_harmonic c₀ hc₀ hD (m (φ₂ n))
  let Z : Site d × F → Fin d → ℝ := fun y => harmonicMap c y - c i
  have hZ_eq : ∀ y : Site d × F, Z y = harmonicMap c₀R y - c₀R i := by
    intro y
    funext r
    simp only [Z, harmonicMap, c₀R, Pi.sub_apply, ht y.2, ht i, Pi.add_apply]
    ring
  have hshift_h : ∀ n (y : Site d × F),
      harmonicMap c (y.1 + (x (φ n)).1, y.2) = harmonicMap c (x (φ n)) + Z y := by
    intro n y
    funext r
    have htype : (x (φ n)).2 = i := hφ₁type (φ₂ n)
    simp only [Z, harmonicMap, Pi.add_apply, Pi.sub_apply, htype]
    push_cast
    ring
  have hw_diff : ∀ n (y : Site d × F),
      ((w n y - w n (0, i) : ℤ) : ℝ) = p (φ₂ n) ⬝ᵥ Z y := by
    intro n y
    have h0 : harmonicMap c₀R (0, i) = c₀R i := by
      funext r
      simp [harmonicMap]
    push_cast
    rw [hwval n y, hwval n (0, i), h0, hZ_eq y, dotProduct_sub]
    rfl
  let H : ℕ → Site d × F → ℤ := fun n y =>
    q (φ n) (y.1 + (x (φ n)).1, y.2) - q (φ n) (x (φ n)) - (w n y - w n (0, i))
  -- Basic properties of `H`: anchor vanishes, cutoff holds on translated sets, lower bound holds.
  have hH_zero : ∀ n, H n (0, i) = 0 := by
    intro n
    have hxeq : ((0 : Site d) + (x (φ n)).1, i) = x (φ n) :=
      Prod.ext (zero_add _) (hφ₁type (φ₂ n)).symm
    simp only [H, hxeq, sub_self]
  have hH_lap : ∀ n (y : Site d × F), (y.1 + (x (φ n)).1, y.2) ∈ U (φ n) →
      G.laplacian (H n) y ≤ G.threshold y.2 := by
    intro n y hy
    have hlin : G.laplacian (H n) y =
        G.laplacian (fun z => q (φ n) (z.1 + (x (φ n)).1, z.2)) y - G.laplacian (w n) y := by
      simp only [laplacian, H, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hw0 : G.laplacian (w n) y = 0 := congrFun (hwL n) y
    rw [hlin, G.laplacian_translate, hw0, sub_zero]
    exact hL (φ n) (y.1 + (x (φ n)).1, y.2) hy
  have hH_lower : ∀ n (y : Site d × F), (y.1 + (x (φ n)).1, y.2) ∈ U (φ n) →
      quadForm (M (φ n)) (Z y) + b (φ₂ n) ⬝ᵥ Z y ≤ (H n y : ℝ) := by
    intro n y hy
    have hmin_y := hmin (φ n) (y.1 + (x (φ n)).1, y.2) hy
    rw [hshift_h n y] at hmin_y
    have hpoly := quadPoly_add (hMsymm (φ n)) (v (φ n)) (a (φ n)) (harmonicMap c (x (φ n))) (Z y)
    have hgp : g (φ₂ n) = p (φ₂ n) + b (φ₂ n) := by
      simp [b]
    have hHcast : (H n y : ℝ) =
        (q (φ n) (y.1 + (x (φ n)).1, y.2) : ℝ) - (q (φ n) (x (φ n)) : ℝ) -
          p (φ₂ n) ⬝ᵥ Z y := by
      rw [← hw_diff n y]
      dsimp only [H]
      push_cast
      ring
    have hdot : (M (φ n) *ᵥ harmonicMap c (x (φ n)) + v (φ n)) ⬝ᵥ Z y =
        p (φ₂ n) ⬝ᵥ Z y + b (φ₂ n) ⬝ᵥ Z y := by
      change g (φ₂ n) ⬝ᵥ Z y = _
      rw [hgp, add_dotProduct]
    linarith
  -- Step 4: Eventual lower bounds at every vertex.
  have hlow_ev : ∀ y : Site d × F, ∃ L : ℤ, ∀ᶠ n in atTop, L ≤ H n y := by
    intro y
    set lim_y : ℝ := quadForm S (Z y) + b₀ ⬝ᵥ Z y
    have hlim : Tendsto (fun n => quadForm (M (φ n)) (Z y) + b (φ₂ n) ⬝ᵥ Z y)
        atTop (𝓝 lim_y) :=
      (tendsto_quadForm hMlim' (Z y)).add (tendsto_dotProduct_left hb_lim (Z y))
    have hlt : ∀ᶠ n in atTop, lim_y - 1 < quadForm (M (φ n)) (Z y) + b (φ₂ n) ⬝ᵥ Z y :=
      hlim.eventually (Ioi_mem_nhds (by linarith))
    refine ⟨⌊lim_y - 1⌋, ?_⟩
    filter_upwards [hlt, hexh' y] with n hn hy
    have h1 := hH_lower n y hy
    have h2 : (⌊lim_y - 1⌋ : ℝ) ≤ lim_y - 1 := Int.floor_le _
    exact_mod_cast (show (⌊lim_y - 1⌋ : ℝ) ≤ (H n y : ℝ) by linarith)
  choose L_bd hL_bd using hlow_ev
  -- Step 5: Propagate upper bounds backward from `(0, i)` using strong connectivity.
  have hup_ev : ∀ y : Site d × F, ∃ U_y : ℤ, ∀ᶠ n in atTop, H n y ≤ U_y := by
    intro y
    have hreach : Relation.ReflTransGen G.Arrow y (0, i) := G.reflTransGen_arrow hc hb hd y (0, i)
    refine Relation.ReflTransGen.head_induction_on hreach ?_ ?_
    · exact ⟨0, Eventually.of_forall fun n => by rw [hH_zero n]⟩
    · intro u z huz _ ih
      obtain ⟨U_z, hUz⟩ := ih
      obtain ⟨a₀, hsrc, htgt, hshift⟩ := huz
      let Fz := (Finset.univ.filter (fun b => G.tgt b = z.2)).erase a₀
      have hpred_low : ∀ᶠ n in atTop, ∀ e ∈ Fz,
          L_bd (z.1 - G.shift e, G.src e) ≤ H n (z.1 - G.shift e, G.src e) :=
        (Finset.eventually_all Fz).2 fun e _ => hL_bd (z.1 - G.shift e, G.src e)
      refine ⟨(G.inDeg z.2 : ℤ) * U_z + G.threshold z.2 -
        ∑ e ∈ Fz, L_bd (z.1 - G.shift e, G.src e), ?_⟩
      filter_upwards [hUz, hexh' z, hpred_low] with n hnz hzin hlows
      have hstep := G.le_of_laplacian_le_of_arrow_label (hH_lap n z hzin) hsrc htgt hshift
      have hdeg_nn : (0 : ℤ) ≤ (G.inDeg z.2 : ℤ) := Int.natCast_nonneg _
      have hmul : (G.inDeg z.2 : ℤ) * H n z ≤ (G.inDeg z.2 : ℤ) * U_z :=
        mul_le_mul_of_nonneg_left hnz hdeg_nn
      have hsum_le : ∑ e ∈ Fz, L_bd (z.1 - G.shift e, G.src e) ≤
          ∑ e ∈ Fz, H n (z.1 - G.shift e, G.src e) :=
        Finset.sum_le_sum fun e he => hlows e he
      dsimp only [Fz] at hsum_le ⊢
      linarith
  -- Step 6: Diagonal extraction on the countable vertex set `Site d × F`.
  have hbdd : ∀ y : Site d × F, ∃ (L U_y : ℤ) (N : ℕ), ∀ n ≥ N, L ≤ H n y ∧ H n y ≤ U_y := by
    intro y
    obtain ⟨U_y, hUy⟩ := hup_ev y
    have hboth : ∀ᶠ n in atTop, L_bd y ≤ H n y ∧ H n y ≤ U_y := (hL_bd y).and hUy
    obtain ⟨N, hN⟩ := eventually_atTop.1 hboth
    exact ⟨L_bd y, U_y, N, hN⟩
  obtain ⟨ψ, q_lim, hψmono, hq_lim⟩ := exists_subseq_eventually_eq_of_bounded H hbdd
  -- Step 7: Pass both inequalities to the limit `q_lim`.
  refine ⟨hSsymm, q_lim, b₀ - S *ᵥ c i, quadForm S (c i) - b₀ ⬝ᵥ c i, ?_, ?_⟩
  · intro y
    have hpreds : ∀ᶠ n in atTop, ∀ e ∈ Finset.univ.filter (fun e => G.tgt e = y.2),
        H (ψ n) (y.1 - G.shift e, G.src e) = q_lim (y.1 - G.shift e, G.src e) :=
      (Finset.eventually_all _).2 fun e _ => hq_lim (y.1 - G.shift e, G.src e)
    have hev : ∀ᶠ n in atTop,
        H (ψ n) y = q_lim y ∧
        (∀ e ∈ Finset.univ.filter (fun e => G.tgt e = y.2),
          H (ψ n) (y.1 - G.shift e, G.src e) = q_lim (y.1 - G.shift e, G.src e)) ∧
        ((y.1 + (x (φ (ψ n))).1, y.2) ∈ U (φ (ψ n))) :=
      (hq_lim y).and (hpreds.and (hψmono.tendsto_atTop.eventually (hexh' y)))
    obtain ⟨n, hy_eq, hpred_eq, hy_in⟩ := hev.exists
    have hlap_eq : G.laplacian q_lim y = G.laplacian (H (ψ n)) y := by
      unfold laplacian
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hpred_eq e he, hy_eq]
    rw [hlap_eq]
    exact hH_lap (ψ n) y hy_in
  · intro y
    have hlim : Tendsto (fun n => quadForm (M (φ (ψ n))) (Z y) + b (φ₂ (ψ n)) ⬝ᵥ Z y)
        atTop (𝓝 (quadForm S (Z y) + b₀ ⬝ᵥ Z y)) :=
      (tendsto_quadForm (hMlim'.comp hψmono.tendsto_atTop) (Z y)).add
        (tendsto_dotProduct_left (hb_lim.comp hψmono.tendsto_atTop) (Z y))
    have hle_ev : ∀ᶠ n in atTop,
        quadForm (M (φ (ψ n))) (Z y) + b (φ₂ (ψ n)) ⬝ᵥ Z y ≤ (q_lim y : ℝ) := by
      filter_upwards [hq_lim y, hψmono.tendsto_atTop.eventually (hexh' y)] with n hyeq hyin
      rw [← hyeq]
      exact hH_lower (ψ n) y hyin
    have hZ_le : quadForm S (Z y) + b₀ ⬝ᵥ Z y ≤ (q_lim y : ℝ) :=
      le_of_tendsto hlim hle_ev
    have hexpand : quadForm S (Z y) + b₀ ⬝ᵥ Z y =
        quadForm S (harmonicMap c y) + (b₀ - S *ᵥ c i) ⬝ᵥ harmonicMap c y +
          (quadForm S (c i) - b₀ ⬝ᵥ c i) := by
      dsimp only [Z]
      rw [quadForm_sub hSsymm, dotProduct_sub, sub_dotProduct,
        dotProduct_comm (S *ᵥ c i) (harmonicMap c y)]
      ring
    linarith

/-! ### Closedness and the `ε`-characterization of `Γ_G` (Proposition 6.2) -/

/-- **Closedness of `Γ_G` (Proposition 6.2).** The matrix set `Γ_G` is closed in
`Matrix (Fin d) (Fin d) ℝ`. -/
theorem isClosed_gammaSet [Fintype F] [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    IsClosed (G.gammaSet c) := by
  rw [← closure_subset_iff_isClosed]
  intro S hS
  have hex_seq : ∀ n : ℕ, ∃ M ∈ G.gammaSet c, ∀ i j : Fin d, |M i j - S i j| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    let V : Set (Matrix (Fin d) (Fin d) ℝ) :=
      ⋂ i : Fin d, ⋂ j : Fin d, (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) ⁻¹'
        Metric.ball (S i j) (1 / ((n : ℝ) + 1))
    have hVopen : IsOpen V :=
      isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        Metric.isOpen_ball.preimage ((continuous_apply j).comp (continuous_apply i))
    have hSV : S ∈ V := by
      simp only [V, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_self]
      intro i j
      exact hpos
    obtain ⟨M, hMV, hMG⟩ := mem_closure_iff.1 hS V hVopen hSV
    refine ⟨M, hMG, fun i j => ?_⟩
    have hij := Set.mem_iInter.1 (Set.mem_iInter.1 hMV i) j
    simpa [Metric.mem_ball, Real.dist_eq] using hij
  choose M hM hMdist using hex_seq
  have hlim : Tendsto M atTop (𝓝 S) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hMdist n i j).trans (hN n hn)
  have hMsymm : ∀ n, (M n).IsSymm := fun n => (hM n).1
  choose q b r hL hq using fun n => (hM n).2
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let M' : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => M n - ε n • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM'symm : ∀ n, (M' n).IsSymm := fun n => (hMsymm n).sub (Matrix.isSymm_one.smul (ε n))
  have hM'lim : Tendsto M' atTop (𝓝 S) := by
    have hsmul : Tendsto (fun n => ε n • (1 : Matrix (Fin d) (Fin d) ℝ)) atTop
        (𝓝 ((0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      hε_lim.smul tendsto_const_nhds
    simpa [M'] using hlim.sub hsmul
  have hex_min : ∀ n, ∃ x₀ : Site d × F, ∀ y : Site d × F,
      (q n x₀ : ℝ) - quadPoly (M' n) 0 0 (harmonicMap c x₀) ≤
        (q n y : ℝ) - quadPoly (M' n) 0 0 (harmonicMap c y) := by
    intro n
    refine exists_global_min_of_coercive c (hε_pos n) (b n) (r n) fun y => ?_
    have hsub : quadForm (M n) (harmonicMap c y) - quadForm (M' n) (harmonicMap c y) =
        quadForm (ε n • (1 : Matrix (Fin d) (Fin d) ℝ)) (harmonicMap c y) := by
      simp only [M', quadForm_sub_matrix]
      ring
    simp only [quadPoly, zero_dotProduct, add_zero]
    linarith [hq n y]
  choose x hx using hex_min
  exact G.mem_gammaSet_of_min_contact hc hb hd hh hM'symm hM'lim
    (U := fun _ => Set.univ) (x := x) (v := fun _ => 0) (a := fun _ => 0)
    (fun n y _ => hL n y) (fun n y _ => hx n y)
    (fun _ => Eventually.of_forall fun _ => Set.mem_univ _)

/-- **Characterization of `Γ_G` without affine terms (Proposition 6.2).** A symmetric matrix `S`
belongs to `Γ_G` if and only if for every `ε > 0` there is an integer function `q : ℤ^d × F → ℤ`
with `L q ≤ K_•` and `q ≥ Q_{S - ε I} ∘ h` everywhere. -/
theorem mem_gammaSet_iff_forall_pos [Fintype F] [Nonempty F] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    S ∈ G.gammaSet c ↔
      ∀ ε : ℝ, 0 < ε → ∃ q : Site d × F → ℤ,
        (∀ x, G.laplacian q x ≤ G.threshold x.2) ∧
        (∀ x, quadForm (S - ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (harmonicMap c x) ≤ (q x : ℝ)) := by
  constructor
  · rintro ⟨-, q, b, r, hL, hq⟩ ε hε
    set C : ℝ := (∑ j, (b j) ^ 2 / ε) - r
    set N : ℤ := ⌈C⌉
    refine ⟨fun x => q x + N, fun x => ?_, fun x => ?_⟩
    · have hadd : G.laplacian (fun y => q y + N) x =
          G.laplacian q x + G.laplacian (fun _ => N) x :=
        congrFun (G.laplacian_add q (fun _ => N)) x
      have hc0 : G.laplacian (fun _ => N) x = 0 := congrFun (G.laplacian_const N) x
      rw [hadd, hc0, add_zero]
      exact hL x
    · have hcs := quadForm_smul_one_add_dotProduct_ge hε b (harmonicMap c x)
      have hnn : 0 ≤ (ε / 4) * ∑ j, (harmonicMap c x j) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
      have hceil : C ≤ (N : ℝ) := Int.le_ceil C
      have hsub : quadForm (S - ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (harmonicMap c x) =
          quadForm S (harmonicMap c x) -
            quadForm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (harmonicMap c x) :=
        quadForm_sub_matrix _ _ _
      push_cast
      linarith [hq x]
  · intro h
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let M : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => S - ε n • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hMmem : ∀ n, M n ∈ G.gammaSet c := by
      intro n
      obtain ⟨q, hL, hq⟩ := h (ε n) (by positivity)
      refine ⟨hS.sub (Matrix.isSymm_one.smul (ε n)), q, 0, 0, hL, fun x => ?_⟩
      simpa using hq x
    have hMlim : Tendsto M atTop (𝓝 S) := by
      have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hsmul : Tendsto (fun n => ε n • (1 : Matrix (Fin d) (Fin d) ℝ)) atTop
          (𝓝 ((0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
        hε_lim.smul tendsto_const_nhds
      simpa [M] using tendsto_const_nhds.sub hsmul
    exact (G.isClosed_gammaSet hc hb hd hh).mem_of_tendsto hMlim (Eventually.of_forall hMmem)

end PeriodicGraph

end RandomSandpile
