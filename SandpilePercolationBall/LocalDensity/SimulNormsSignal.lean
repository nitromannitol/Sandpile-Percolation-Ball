import SandpilePercolationBall.LocalDensity.SimulNormsAnnuli
import SandpilePercolationBall.LocalDensity.SimulNorms
import SandpilePercolationBall.Green.LocalGradientChain

/-!
# The signal witness from the comparable scale

Let `A_i` be the unions of annuli about the starts `Z`, with radii `D + i L₀ ≤ |x - z|_∞ ≤
2 D - i L₀`, and `E_i` the finite set of open bonds of the infinite cluster `V` with an endpoint
within sup distance `K` of `A_i` (`annulusBonds`); for a finite set `S ⊆ V`, a Green function `g`
and `κ > 0`, let `N_i = N_{E_i}` be the norms `max (κ ‖f‖_∞) (max_{e ∈ E_i} |D_e G f|)`.

* *The comparable scale.* Since `E_{i+1} ⊆ E_i` and the bonds of `E_0` are open bonds of `V`,
  `(simul)` holds at some `i < I` for all charges of a space `𝒱` of dimension at most `r`
  carried by `S`, provided `r log₂ ((κ + #S) / κ) < I`.
* *The witness.* Let `N_i f ≤ c N_{i+1} f` and suppose the floor is dominated,
  `κ ‖f‖_∞ < N_I f`, with `i < I`. Then `W = N_{i+1} f ≥ N_I f > κ ‖f‖_∞ ≥ 0`, so `W` is attained
  by a bond `e₀ ∈ E_{i+1}`: `|D_{e₀} G f| = W`. Every open bond of `V` meeting the
  `K`-neighbourhood of `A_i` is in `E_i` and carries a drop `|D_e G f| ≤ N_i f ≤ c W`. If
  `ρ + K + 1 ≤ L₀`, the cube `Q_ρ` about the initial site `x₀` of `e₀` lies in `A_i`, since `x₀`
  is within `K + 1` of `A_{i+1}`.
* *Bypasses.* The `j`-th site of an open walk from `x` lies in `Q_j(x)`. Hence if `x ∈ A_i` and
  the walk has length at most `B ≤ K`, all its bonds meet the `K`-neighbourhood of `A_i`, and the
  potential changes along it by at most `B c W`.
* *Bonds off the cluster.* The potential `G f` is only meaningful on `V`. Its restriction
  `u = 1_V G f` has the same drops across open bonds of `V`, and zero drop across open bonds off
  `V` (both endpoints of an open bond are in `V` or both are not), so the bounds hold for all
  open bonds.
* *The form of `(signal)`.* With `c = 32 (r + 1)`, `1 ≤ B ≤ K` and `P = 32 B (r + 1)`: the
  witness drop is `W ≥ W / P`; every open bond with both endpoints at Euclidean distance less
  than `ρ' ≤ ρ` from `x₀` has drop at most `P W` (a site at Euclidean distance `< ρ'` lies in
  `Q_ρ(x₀)`); bypasses of length at most `B` from sites of `A_i` carry drops at most `P W`.

## Main statements

* `exists_simul_index_annulusBonds`: the comparable scale for the norms of the annuli.
* `bondDiff_indicator_infiniteCluster`, `abs_bondDiff_indicator_infiniteCluster_le`: drops of the
  restriction to the infinite cluster.
* `abs_sub_le_length_mul_of_walk_latticeCube`, `abs_sub_le_of_walk_of_mem_annulusUnion`: drops
  along short open walks.
* `exists_witness_of_simulNorm_le`: the witness bond and the drops near it.
* `exists_signal_of_simul`: the upper bound in `(signal)` and the witness drop, in the form used
  by `exists_abs_bondDiff_sub_inner_le_rpow`.
-/

open Module
open scoped NNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### Drops of the restriction to the infinite cluster -/

section Indicator

variable {ω : Config d} {u : Site d → ℝ} {e : Bond d}

/-- The endpoints of an open bond are both in the infinite cluster or both outside it. -/
theorem add_unitVec_mem_infiniteCluster_iff (he : ω e = true) :
    e.1 + unitVec e.2 ∈ infiniteCluster ω ↔ e.1 ∈ infiniteCluster ω := by
  have hadj : (openGraph ω).Adj e.1 (e.1 + unitVec e.2) := openAdj_add_unitVec he
  exact ⟨fun h => mem_infiniteCluster_of_reachable hadj.reachable h,
    fun h => mem_infiniteCluster_of_reachable hadj.reachable.symm h⟩

/-- Across an open bond of the infinite cluster, `1_V u` has the drop of `u`. -/
theorem bondDiff_indicator_infiniteCluster (he : ω e = true) (hV : e.1 ∈ infiniteCluster ω) :
    bondDiff ((infiniteCluster ω).indicator u) e = bondDiff u e := by
  have hV' := (add_unitVec_mem_infiniteCluster_iff he).2 hV
  simp only [bondDiff, Set.indicator_of_mem hV, Set.indicator_of_mem hV']

/-- Across an open bond, the drop of `1_V u` is at most `M ≥ 0` if the drop of `u` is at most `M`
whenever the bond belongs to the infinite cluster. -/
theorem abs_bondDiff_indicator_infiniteCluster_le {M : ℝ} (hM : 0 ≤ M) (he : ω e = true)
    (h : e.1 ∈ infiniteCluster ω → |bondDiff u e| ≤ M) :
    |bondDiff ((infiniteCluster ω).indicator u) e| ≤ M := by
  by_cases hV : e.1 ∈ infiniteCluster ω
  · rw [bondDiff_indicator_infiniteCluster he hV]
    exact h hV
  · have hV' : e.1 + unitVec e.2 ∉ infiniteCluster ω :=
      fun h' => hV ((add_unitVec_mem_infiniteCluster_iff he).1 h')
    simp only [bondDiff, Set.indicator_of_notMem hV, Set.indicator_of_notMem hV', sub_self,
      abs_zero]
    exact hM

end Indicator

/-! ### The comparable scale for the annuli -/

section Simul

variable {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {S : Finset (Site d)} {κ : ℝ≥0}
  {Z : Finset (Site d)} {D L₀ K : ℕ}

/-- **The comparable scale for the annuli.** Let `d ≥ 2`, `a > 0`, `g` the normalized Green
function, `S` a finite set of sites of the infinite cluster, `𝒱` a real vector space of charges
vanishing off `S` with `finrank 𝒱 ≤ r`, and `κ > 0`. Let `E_i` be the open bonds of the infinite
cluster meeting the `K`-neighbourhood of the annuli `A_i`. If `r log₂ ((κ + #S) / κ) < I`, then
some `i < I` satisfies `N_{E_i} f ≤ 32 (r + 1) N_{E_{i+1}} f` for every `f ∈ 𝒱`. -/
theorem exists_simul_index_annulusBonds (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hS : (S : Set (Site d)) ⊆ infiniteCluster ω)
    {𝒱 : Submodule ℝ (Site d → ℝ)} (h𝒱 : ∀ f ∈ 𝒱, ∀ y ∉ S, f y = 0) (hκ : 0 < κ) {I r : ℕ}
    (hr : finrank ℝ 𝒱 ≤ r) (hI : r * Real.logb 2 ((κ + S.card) / κ) < I) :
    ∃ i < I, ∀ f ∈ 𝒱, simulNorm S g κ (annulusBonds ω Z D L₀ K i) f ≤
      32 * (r + 1) * simulNorm S g κ (annulusBonds ω Z D L₀ K (i + 1)) f :=
  exists_simul_index_simulNorm hd ha hg hS h𝒱 hκ (fun i _ => annulusBonds_succ_subset i)
    (fun _ he => ⟨(mem_annulusBonds.1 he).1, (mem_annulusBonds.1 he).2.1⟩) hr hI

end Simul

/-! ### Drops along short walks -/

section Walks

variable {ω : Config d} {Z : Finset (Site d)} {D L₀ K : ℕ}

/-- If `u` changes by at most `M` across every open bond with a site `a ∈ Q_n(x₀)`, then along an
open walk starting in `Q_m(x₀)` with `m + length ≤ n + 1`, `u` changes by at most the length
times `M`: the `j`-th site of the walk lies in `Q_{m + j}(x₀)`. -/
theorem abs_sub_le_length_mul_of_walk_latticeCube {u : Site d → ℝ} {M : ℝ} {x₀ : Site d} {n : ℕ}
    (hu : ∀ a b, OpenAdj ω a b → a ∈ latticeCube x₀ n → |u a - u b| ≤ M) {x y : Site d}
    (p : (openGraph ω).Walk x y) {m : ℕ} (hx : x ∈ latticeCube x₀ m)
    (hm : m + p.length ≤ n + 1) : |u x - u y| ≤ p.length * M := by
  induction p generalizing m with
  | nil => simp
  | @cons x w y h p ih =>
    rw [SimpleGraph.Walk.length_cons] at hm
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have h₁ := hu x w h (latticeCube_mono (by omega) hx)
    have hw : w ∈ latticeCube x₀ (m + 1) := fun k => by
      have h₂ := (show OpenAdj ω x w from h).abs_sub_apply_le k
      have h₃ := hx k
      rw [abs_le] at h₂ h₃ ⊢
      push_cast
      constructor <;> linarith
    have h₂ := ih hw (by omega)
    calc |u x - u y| ≤ |u x - u w| + |u w - u y| := abs_sub_le _ _ _
      _ ≤ M + p.length * M := add_le_add h₁ h₂
      _ = (p.length + 1) * M := by ring

/-- **Bypasses inside the annuli.** Let `M ≥ 0` bound the drop of `u` across every open bond with
an endpoint within sup distance `K` of `A_i`. If `x ∈ A_i` is joined to `y` by an open walk of
length at most `B ≤ K`, then `|u x - u y| ≤ B M`. -/
theorem abs_sub_le_of_walk_of_mem_annulusUnion {i B : ℕ} {u : Site d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hBK : B ≤ K)
    (hu : ∀ e : Bond d, ω e = true →
      (e.1 ∈ annulusNbhd Z D L₀ K i ∨ e.1 + unitVec e.2 ∈ annulusNbhd Z D L₀ K i) →
        |bondDiff u e| ≤ M)
    {x y : Site d} (hx : x ∈ annulusUnion Z D L₀ i) (p : (openGraph ω).Walk x y)
    (hp : p.length ≤ B) : |u x - u y| ≤ B * M := by
  have hstep : ∀ a b, OpenAdj ω a b → a ∈ latticeCube x B → |u a - u b| ≤ M := by
    intro a b hab ha
    have ha' : a ∈ annulusNbhd Z D L₀ K i := ⟨x, hx, fun k => (ha k).trans (by exact_mod_cast hBK)⟩
    obtain ⟨k, ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩ := hab
    · exact hu (a, k) hk (Or.inl ha')
    · rw [abs_sub_comm]
      exact hu (b, k) hk (Or.inr ha')
  have h := abs_sub_le_length_mul_of_walk_latticeCube hstep p (center_mem_latticeCube x 0)
    (by omega)
  exact h.trans (by gcongr)

end Walks

/-! ### The witness -/

section Witness

variable {ω : Config d} {g : Site d → Site d → ℝ} {S : Finset (Site d)} {κ : ℝ≥0}
  {Z : Finset (Site d)} {D L₀ K : ℕ}

/-- The drops of `u = 1_V G f` across open bonds meeting the `K`-neighbourhood of `A_i` are at
most `N_{E_i} f`. -/
theorem abs_bondDiff_indicator_le_simulNorm {i : ℕ} {f : Site d → ℝ} {e : Bond d}
    (he : ω e = true)
    (hx : e.1 ∈ annulusNbhd Z D L₀ K i ∨ e.1 + unitVec e.2 ∈ annulusNbhd Z D L₀ K i) :
    |bondDiff ((infiniteCluster ω).indicator fun x => ∑ y ∈ S, g x y * f y) e| ≤
      simulNorm S g κ (annulusBonds ω Z D L₀ K i) f :=
  abs_bondDiff_indicator_infiniteCluster_le (apply_nonneg _ _) he fun heV =>
    abs_bondDiff_le_simulNorm (mem_annulusBonds.2 ⟨he, heV, hx⟩)

/-- **The witness bond.** Let `N_i = N_{E_i}` be the norms of the annuli, `i < I`, and `f` a
charge with `N_i f ≤ c N_{i+1} f` whose floor is dominated, `κ ‖f‖_∞ < N_I f`. Put
`W = N_{i+1} f` and `u = 1_V G f`. If `ρ + K + 1 ≤ L₀` and `B ≤ K`, there is a bond
`e₀ ∈ E_{i+1}` (open, with initial site `x₀` in `V`) such that
* `Q_ρ(x₀) ⊆ A_i`;
* `W > 0` and `|D_{e₀} u| = W`;
* every open bond with an endpoint within sup distance `K` of `A_i` has `|D_e u| ≤ c W`;
* in particular every open bond with an endpoint in `Q_ρ(x₀)` has `|D_e u| ≤ c W`;
* if `x ∈ A_i` is joined to `y` by an open walk of length at most `B`, then
  `|u x - u y| ≤ B c W`. -/
theorem exists_witness_of_simulNorm_le {i I ρ B : ℕ} {c W : ℝ} {f u : Site d → ℝ}
    (hiI : i < I) (hρ : ρ + K + 1 ≤ L₀) (hBK : B ≤ K)
    (hsimul : simulNorm S g κ (annulusBonds ω Z D L₀ K i) f ≤
      c * simulNorm S g κ (annulusBonds ω Z D L₀ K (i + 1)) f)
    (hfloor : κ * siteSupSeminorm S f < simulNorm S g κ (annulusBonds ω Z D L₀ K I) f)
    (hW : W = simulNorm S g κ (annulusBonds ω Z D L₀ K (i + 1)) f)
    (hu : u = (infiniteCluster ω).indicator fun x => ∑ y ∈ S, g x y * f y) :
    ∃ e₀ ∈ annulusBonds ω Z D L₀ K (i + 1),
      latticeCube e₀.1 ρ ⊆ annulusUnion Z D L₀ i ∧ 0 < W ∧ |bondDiff u e₀| = W ∧
      (∀ e : Bond d, ω e = true →
        (e.1 ∈ annulusNbhd Z D L₀ K i ∨ e.1 + unitVec e.2 ∈ annulusNbhd Z D L₀ K i) →
          |bondDiff u e| ≤ c * W) ∧
      (∀ e : Bond d, ω e = true →
        (e.1 ∈ latticeCube e₀.1 ρ ∨ e.1 + unitVec e.2 ∈ latticeCube e₀.1 ρ) →
          |bondDiff u e| ≤ c * W) ∧
      ∀ x ∈ annulusUnion Z D L₀ i, ∀ y : Site d, ∀ p : (openGraph ω).Walk x y, p.length ≤ B →
        |u x - u y| ≤ B * (c * W) := by
  have hsub : annulusBonds ω Z D L₀ K I ⊆ annulusBonds ω Z D L₀ K (i + 1) :=
    annulusBonds_anti (by omega : i + 1 ≤ I)
  have hfl : 0 ≤ (κ : ℝ) * siteSupSeminorm S f := by positivity
  have hlt : κ * siteSupSeminorm S f < W :=
    hW ▸ hfloor.trans_le (simulNorm_mono hsub f)
  have hW0 : 0 < W := hfl.trans_lt hlt
  obtain ⟨e₀, he₀, heq⟩ := exists_bond_abs_bondDiff_eq_simulNorm (hW ▸ hlt)
  obtain ⟨hω₀, hV₀, -⟩ := mem_annulusBonds.1 he₀
  have hc : 0 ≤ c := by
    by_contra hc
    push Not at hc
    have h₁ : 0 ≤ simulNorm S g κ (annulusBonds ω Z D L₀ K i) f := apply_nonneg _ _
    have h₂ : c * W < 0 := mul_neg_of_neg_of_pos hc hW0
    rw [hW] at h₂
    linarith
  have hcW : 0 ≤ c * W := mul_nonneg hc hW0.le
  have hall : ∀ e : Bond d, ω e = true →
      (e.1 ∈ annulusNbhd Z D L₀ K i ∨ e.1 + unitVec e.2 ∈ annulusNbhd Z D L₀ K i) →
        |bondDiff u e| ≤ c * W := fun e he hx => by
    rw [hu]
    exact (abs_bondDiff_indicator_le_simulNorm he hx).trans (hW ▸ hsimul)
  have hcube := latticeCube_subset_annulusUnion_of_mem_annulusBonds he₀ hρ
  refine ⟨e₀, he₀, hcube, hW0, ?_, hall, fun e he hx => hall e he ?_,
    fun x hx y p hp => abs_sub_le_of_walk_of_mem_annulusUnion hcW hBK hall hx p hp⟩
  · rw [hu, bondDiff_indicator_infiniteCluster hω₀ hV₀, heq, hW]
  · exact hx.imp (fun h => annulusUnion_subset_annulusNbhd i (hcube h))
      (fun h => annulusUnion_subset_annulusNbhd i (hcube h))

/-- A site at Euclidean distance less than `ρ' ≤ ρ` from `x₀` lies in the cube `Q_ρ(x₀)`. -/
theorem mem_latticeCube_of_dist_lt {x x₀ : Site d} {ρ : ℕ} {ρ' : ℝ} (hρ : ρ' ≤ ρ)
    (hx : dist (toEuclidean x) (toEuclidean x₀) < ρ') : x ∈ latticeCube x₀ ρ := fun k => by
  have h := (abs_sub_apply_le_dist x x₀ k).trans (hx.le.trans hρ)
  exact_mod_cast h

/-- **`(signal)` from the comparable scale.** Let `N_i = N_{E_i}` be the norms of the annuli,
`𝒱` a space of charges with `N_i f ≤ 32 (r + 1) N_{i+1} f` for all `f ∈ 𝒱`, `i < I`, and let
`f ∈ 𝒱` have its floor dominated, `κ ‖f‖_∞ < N_I f`. Put `W = N_{i+1} f`, `u = 1_V G f`, and
`P = 32 B (r + 1)` with `1 ≤ B ≤ K`. If `ρ + K + 1 ≤ L₀` and `ρ' ≤ ρ`, there is an open bond
`e₀` of `V` with initial site `x₀`, such that `Q_ρ(x₀) ⊆ A_i`, `W > 0`,
* the witness drop is `|D_{e₀} u| = W ≥ W / P`;
* every open bond with both endpoints at Euclidean distance less than `ρ'` from `x₀` has
  `|D_e u| ≤ P W`;
* if `x ∈ A_i` is joined to `y` by an open walk of length at most `B` (a bypass), then
  `|u x - u y| ≤ P W`. -/
theorem exists_signal_of_simul {𝒱 : Submodule ℝ (Site d → ℝ)} {i I r ρ B : ℕ} {ρ' W : ℝ}
    {f u : Site d → ℝ} (hiI : i < I) (hρ : ρ + K + 1 ≤ L₀) (hρ' : ρ' ≤ ρ) (hB : 1 ≤ B)
    (hBK : B ≤ K)
    (hsimul : ∀ f ∈ 𝒱, simulNorm S g κ (annulusBonds ω Z D L₀ K i) f ≤
      32 * (r + 1) * simulNorm S g κ (annulusBonds ω Z D L₀ K (i + 1)) f) (hf : f ∈ 𝒱)
    (hfloor : κ * siteSupSeminorm S f < simulNorm S g κ (annulusBonds ω Z D L₀ K I) f)
    (hW : W = simulNorm S g κ (annulusBonds ω Z D L₀ K (i + 1)) f)
    (hu : u = (infiniteCluster ω).indicator fun x => ∑ y ∈ S, g x y * f y) :
    ∃ e₀ : Bond d, ω e₀ = true ∧ e₀.1 ∈ infiniteCluster ω ∧
      e₀.1 + unitVec e₀.2 ∈ infiniteCluster ω ∧ latticeCube e₀.1 ρ ⊆ annulusUnion Z D L₀ i ∧
      0 < W ∧ |bondDiff u e₀| = W ∧ W / (32 * B * (r + 1)) ≤ |bondDiff u e₀| ∧
      (∀ e : Bond d, ω e = true → dist (toEuclidean e.1) (toEuclidean e₀.1) < ρ' →
        dist (toEuclidean (e.1 + unitVec e.2)) (toEuclidean e₀.1) < ρ' →
          |bondDiff u e| ≤ 32 * B * (r + 1) * W) ∧
      ∀ x ∈ annulusUnion Z D L₀ i, ∀ y : Site d, ∀ p : (openGraph ω).Walk x y, p.length ≤ B →
        |u x - u y| ≤ 32 * B * (r + 1) * W := by
  obtain ⟨e₀, he₀, hsub, hW0, heq, -, hnear, hwalk⟩ :=
    exists_witness_of_simulNorm_le hiI hρ hBK (hsimul f hf) hfloor hW hu
  obtain ⟨hω₀, hV₀, -⟩ := mem_annulusBonds.1 he₀
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hP : (1 : ℝ) ≤ 32 * B * (r + 1) := by
    have : (1 : ℝ) ≤ B * (r + 1) := one_le_mul_of_one_le_of_one_le hB' (by linarith)
    linarith
  refine ⟨e₀, hω₀, hV₀, (add_unitVec_mem_infiniteCluster_iff hω₀).2 hV₀, hsub, hW0, heq, ?_,
    fun e he h₁ _ => ?_, fun x hx y p hp => ?_⟩
  · rw [heq, div_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_right hW0.le hP
  · refine (hnear e he (Or.inl (mem_latticeCube_of_dist_lt hρ' h₁))).trans ?_
    have : 32 * (r + 1) * W ≤ B * (32 * (r + 1) * W) :=
      le_mul_of_one_le_left (by positivity) hB'
    linarith
  · refine (hwalk x hx y p hp).trans (le_of_eq ?_)
    ring

end Witness

end SandpileBall
