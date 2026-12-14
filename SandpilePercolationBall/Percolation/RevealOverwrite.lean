import SandpilePercolationBall.Percolation.Basic

/-!
# Overwriting the states of finitely many bonds

For a configuration `ω`, a finite set of bonds `S` and values `x : S → Bool`, the configuration
`overwrite ω S x` has the state `x b` at the bonds `b ∈ S` and the state of `ω` elsewhere.

We also record when changing the states of some bonds does not change connectivity: if the
endpoints of each changed bond are joined by an open path made of bonds which are open in both
configurations, then the two configurations have the same open clusters. In particular they have
the same infinite cluster.

## Main definitions

* `overwrite ω S x`: the configuration `ω` with the states of the bonds of `S` replaced by `x`.

## Main statements

* `overwrite_overwrite`, `overwrite_restrict`, `overwrite_eq_of_eqOn`: the algebra of overwriting.
* `measurable_overwrite`: overwriting is measurable.
* `reachable_iff_of_bypass`, `cluster_eq_of_bypass`, `infiniteCluster_eq_of_bypass`: changing
  bonds whose endpoints are joined by an open path of bonds open in both configurations changes
  no connectivity.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Overwriting -/

/-- The configuration `ω` with the states of the bonds of `S` replaced by `x`. -/
def overwrite (ω : Config d) (S : Finset (Bond d)) (x : S → Bool) : Config d :=
  fun b => if h : b ∈ S then x ⟨b, h⟩ else ω b

section Overwrite

variable {ω ω' : Config d} {S : Finset (Bond d)}

lemma overwrite_apply (ω : Config d) (S : Finset (Bond d)) (x : S → Bool) (b : Bond d) :
    overwrite ω S x b = if h : b ∈ S then x ⟨b, h⟩ else ω b :=
  rfl

@[simp]
lemma overwrite_apply_of_mem (x : S → Bool) {b : Bond d} (hb : b ∈ S) :
    overwrite ω S x b = x ⟨b, hb⟩ := by
  simp only [overwrite, hb, ↓reduceDIte]

@[simp]
lemma overwrite_apply_of_notMem (x : S → Bool) {b : Bond d} (hb : b ∉ S) :
    overwrite ω S x b = ω b := by
  simp only [overwrite, hb, ↓reduceDIte]

@[simp]
lemma overwrite_apply_coe (x : S → Bool) (b : S) : overwrite ω S x b = x b :=
  overwrite_apply_of_mem x b.2

/-- Overwriting the bonds of `S` by their own states does not change the configuration. -/
@[simp]
lemma overwrite_restrict (ω : Config d) (S : Finset (Bond d)) :
    overwrite ω S (fun b => ω b) = ω := by
  funext b
  by_cases hb : b ∈ S <;> simp [hb]

@[simp]
lemma overwrite_overwrite (ω : Config d) (S : Finset (Bond d)) (x y : S → Bool) :
    overwrite (overwrite ω S x) S y = overwrite ω S y := by
  funext b
  by_cases hb : b ∈ S <;> simp [hb]

/-- A configuration agreeing with `ω` outside `S` is obtained from `ω` by overwriting the bonds
of `S` with its own states. -/
lemma overwrite_eq_of_eqOn (h : ∀ b ∉ S, ω' b = ω b) :
    overwrite ω S (fun b => ω' b) = ω' := by
  funext b
  by_cases hb : b ∈ S
  · simp [hb]
  · simp [hb, h b hb]

/-- Overwriting the bonds of `S` only depends on the configuration outside `S`. -/
lemma overwrite_congr (h : ∀ b ∉ S, ω b = ω' b) (x : S → Bool) :
    overwrite ω S x = overwrite ω' S x := by
  funext b
  by_cases hb : b ∈ S
  · simp [hb]
  · simp [hb, h b hb]

lemma overwrite_eq_iff {x : S → Bool} :
    overwrite ω S x = ω' ↔ (∀ b : S, ω' b = x b) ∧ ∀ b ∉ S, ω' b = ω b := by
  constructor
  · rintro rfl
    exact ⟨fun b => by simp, fun b hb => by simp [hb]⟩
  · rintro ⟨h₁, h₂⟩
    funext b
    by_cases hb : b ∈ S
    · simp [hb, h₁ ⟨b, hb⟩]
    · simp [hb, h₂ b hb]

/-- Overwriting is measurable. -/
@[fun_prop]
lemma measurable_overwrite (S : Finset (Bond d)) (x : S → Bool) :
    Measurable fun ω : Config d => overwrite ω S x := by
  refine Measurable.of_eval fun b => ?_
  by_cases hb : b ∈ S
  · simp only [overwrite_apply_of_mem x hb]
    exact measurable_const
  · simp only [overwrite_apply_of_notMem x hb]
    exact measurable_pi_apply b

end Overwrite

/-! ### Changing bonds with an open bypass -/

/-- More open bonds give more edges of the open graph. -/
lemma openGraph_mono {ω ω' : Config d} (h : ∀ b, ω b = true → ω' b = true) :
    openGraph ω ≤ openGraph ω' := by
  rintro x y ⟨i, ⟨hy, hi⟩ | ⟨hx, hi⟩⟩
  · exact ⟨i, Or.inl ⟨hy, h _ hi⟩⟩
  · exact ⟨i, Or.inr ⟨hx, h _ hi⟩⟩

section Bypass

variable {ω₀ ω₁ ω₂ : Config d} {S : Set (Bond d)}

lemma reachable_of_adj_of_bypass (h₂ : ∀ b, ω₀ b = true → ω₂ b = true)
    (h₁₂ : ∀ b ∉ S, ω₁ b = ω₂ b) (hS : ∀ b ∈ S, (openGraph ω₀).Reachable b.1 (b.1 + unitVec b.2))
    {x y : Site d} (h : (openGraph ω₁).Adj x y) : (openGraph ω₂).Reachable x y := by
  have key : ∀ (u : Site d) (i : Fin d), ω₁ (u, i) = true →
      (openGraph ω₂).Reachable u (u + unitVec i) := by
    intro u i hu
    by_cases hb : (u, i) ∈ S
    · exact (hS _ hb).mono (openGraph_mono h₂)
    · refine SimpleGraph.Adj.reachable (G := openGraph ω₂) ⟨i, Or.inl ⟨rfl, ?_⟩⟩
      rw [← h₁₂ _ hb]
      exact hu
  obtain ⟨i, ⟨rfl, hi⟩ | ⟨rfl, hi⟩⟩ := h
  · exact key x i hi
  · exact (key y i hi).symm

/-- Let `ω₁` and `ω₂` agree outside `S`, let the open bonds of `ω₀` be open in `ω₂`, and let the
endpoints of every bond of `S` be joined by an open path of `ω₀`. Then sites joined by an open
path of `ω₁` are joined by an open path of `ω₂`. -/
theorem reachable_of_bypass (h₂ : ∀ b, ω₀ b = true → ω₂ b = true)
    (h₁₂ : ∀ b ∉ S, ω₁ b = ω₂ b) (hS : ∀ b ∈ S, (openGraph ω₀).Reachable b.1 (b.1 + unitVec b.2))
    {x y : Site d} (h : (openGraph ω₁).Reachable x y) : (openGraph ω₂).Reachable x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (reachable_of_adj_of_bypass h₂ h₁₂ hS hadj).trans ih

/-- **Bonds with an open bypass do not matter for connectivity.** Let `ω₁` and `ω₂` agree
outside `S`, let the open bonds of `ω₀` be open in both, and let the endpoints of every bond of
`S` be joined by an open path of `ω₀`. Then two sites are joined by an open path of `ω₁` if
and only if they are joined by an open path of `ω₂`. -/
theorem reachable_iff_of_bypass (h₁ : ∀ b, ω₀ b = true → ω₁ b = true)
    (h₂ : ∀ b, ω₀ b = true → ω₂ b = true) (h₁₂ : ∀ b ∉ S, ω₁ b = ω₂ b)
    (hS : ∀ b ∈ S, (openGraph ω₀).Reachable b.1 (b.1 + unitVec b.2)) (x y : Site d) :
    (openGraph ω₁).Reachable x y ↔ (openGraph ω₂).Reachable x y :=
  ⟨reachable_of_bypass h₂ h₁₂ hS, reachable_of_bypass h₁ (fun b hb => (h₁₂ b hb).symm) hS⟩

/-- Under the hypotheses of `reachable_iff_of_bypass`, the open clusters agree. -/
theorem cluster_eq_of_bypass (h₁ : ∀ b, ω₀ b = true → ω₁ b = true)
    (h₂ : ∀ b, ω₀ b = true → ω₂ b = true) (h₁₂ : ∀ b ∉ S, ω₁ b = ω₂ b)
    (hS : ∀ b ∈ S, (openGraph ω₀).Reachable b.1 (b.1 + unitVec b.2)) (x : Site d) :
    cluster ω₁ x = cluster ω₂ x := by
  ext y
  exact reachable_iff_of_bypass h₁ h₂ h₁₂ hS x y

/-- Under the hypotheses of `reachable_iff_of_bypass`, the infinite clusters agree. -/
theorem infiniteCluster_eq_of_bypass (h₁ : ∀ b, ω₀ b = true → ω₁ b = true)
    (h₂ : ∀ b, ω₀ b = true → ω₂ b = true) (h₁₂ : ∀ b ∉ S, ω₁ b = ω₂ b)
    (hS : ∀ b ∈ S, (openGraph ω₀).Reachable b.1 (b.1 + unitVec b.2)) :
    infiniteCluster ω₁ = infiniteCluster ω₂ := by
  ext x
  change (cluster ω₁ x).Infinite ↔ (cluster ω₂ x).Infinite
  rw [cluster_eq_of_bypass h₁ h₂ h₁₂ hS x]

end Bypass

end SandpileBall
