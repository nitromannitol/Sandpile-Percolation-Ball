import SandpilePercolationBall.LocalDensity.HeavyPath
import SandpilePercolationBall.Combinatorics.PathPieces

/-!
# Bands, exits and bonds along a path

For vertices `x, z` let `|x - z|_∞ = max_i |x i - z i|`, so that `x ∈ Q_N(z)` exactly when
`|x - z|_∞ ≤ N`. Along an open bond the sup distance to `z` changes by at most one. Hence a list
along which an integer function `g` changes by at most one, starting with `lo < g < hi` and reaching
`g ≤ lo` or `g ≥ hi`, has a prefix on which `lo ≤ g ≤ hi` that attains `lo` or `hi`.

Applied with `g = |· - z|_∞` to the part of a path after a vertex near the shell at radius
`n + ⌊(b - n) / 4⌋`, this gives a part of the path at sup distance in `(n + m, r - m]` from `z`,
where `m = ⌊(b - n) / 32⌋` and `r = ⌊(n + b) / 2⌋`. A step of a path of open bonds is carried by an
open bond, and a simple path crosses distinct bonds.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### The sup distance -/

section SupDist

/-- The sup distance `|x - z|_∞ = max_i |x i - z i|` between two vertices. -/
def supDist (x z : Site d) : ℕ := univ.sup fun i => (x i - z i).natAbs

theorem natAbs_sub_le_supDist (x z : Site d) (i : Fin d) : (x i - z i).natAbs ≤ supDist x z :=
  le_sup (f := fun i => (x i - z i).natAbs) (mem_univ i)

/-- `x ∈ Q_N(z)` exactly when `|x - z|_∞ ≤ N`. -/
theorem supDist_le_iff {x z : Site d} {N : ℕ} : supDist x z ≤ N ↔ x ∈ latticeCube z N := by
  rw [supDist, Finset.sup_le_iff]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have := h i (mem_univ i)
    rw [Int.abs_eq_natAbs]
    omega
  · have := h i
    rw [Int.abs_eq_natAbs] at this
    omega

/-- The sup distance to `z` is `1`-Lipschitz for the Euclidean distance. -/
theorem supDist_le_supDist_add_norm (u x z : Site d) :
    (supDist u z : ℝ) ≤ supDist x z + ‖toEuclidean u - toEuclidean x‖ := by
  set c := (supDist x z : ℝ) + ‖toEuclidean u - toEuclidean x‖
  have hc : 0 ≤ c := by positivity
  have h : supDist u z ≤ ⌊c⌋₊ := by
    refine Finset.sup_le fun i _ => Nat.le_floor ?_
    have h₁ : (u i - z i).natAbs ≤ (x i - z i).natAbs + (u i - x i).natAbs := by omega
    have h₂ : ((u i - x i).natAbs : ℝ) ≤ ‖toEuclidean u - toEuclidean x‖ := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, ← dist_eq_norm]
      exact abs_sub_apply_le_dist u x i
    have h₃ : ((x i - z i).natAbs : ℝ) ≤ supDist x z := by
      exact_mod_cast natAbs_sub_le_supDist x z i
    have h₄ : ((u i - z i).natAbs : ℝ) ≤ (x i - z i).natAbs + (u i - x i).natAbs := by
      exact_mod_cast h₁
    linarith
  calc (supDist u z : ℝ) ≤ ⌊c⌋₊ := by exact_mod_cast h
    _ ≤ c := Nat.floor_le hc

/-- **Sup distances and Euclidean distances.** `| |u - z|_∞ - |x - z|_∞ | ≤ |u - x|`. -/
theorem abs_supDist_sub_supDist_le (u x z : Site d) :
    |(supDist u z : ℝ) - supDist x z| ≤ ‖toEuclidean u - toEuclidean x‖ := by
  have h₁ := supDist_le_supDist_add_norm u x z
  have h₂ := supDist_le_supDist_add_norm x u z
  rw [norm_sub_rev] at h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Along an open bond the sup distance to `z` changes by at most one. -/
theorem abs_supDist_sub_supDist_le_one_of_openAdj {ω : Config d} {x y : Site d}
    (h : OpenAdj ω x y) (z : Site d) : |(supDist x z : ℤ) - supDist y z| ≤ 1 := by
  have h₁ := abs_supDist_sub_supDist_le x y z
  rw [norm_sub_rev, norm_toEuclidean_sub_eq_one_of_openAdj h] at h₁
  exact_mod_cast h₁

/-- A vertex within sup distance `K` of the lattice shell `{|y - z|_∞ = t}` has
`t - K ≤ |x - z|_∞ ≤ t + K`. -/
theorem supDist_mem_shellNeighbourhood {x z : Site d} {t K : ℕ}
    (hx : x ∈ shellNeighbourhood z t K) : t ≤ supDist x z + K ∧ supDist x z ≤ t + K := by
  refine ⟨?_, supDist_le_iff.2 (shellNeighbourhood_subset_latticeCube z t K hx)⟩
  obtain ⟨c, ⟨-, i, hi⟩, hxc⟩ := hx
  have h₁ := hxc i
  have h₂ := natAbs_sub_le_supDist x z i
  rw [Int.abs_eq_natAbs] at hi h₁
  omega

/-- **Vertices well inside a half-layer.** If `n + m < |v - z|_∞ ≤ r - m` with `m ≤ r`, then the
cube `Q_m(v)` lies in the half-layer `Q_r(z) ∖ Q_n(z)`: the vertex `v` is at sup distance more than
`m` from `Q_n(z)` and at least `m + 1` from the complement of `Q_r(z)`. -/
theorem latticeCube_subset_diff_of_mem_of_notMem {v z : Site d} {n r m : ℕ} (hmr : m ≤ r)
    (hv : v ∈ latticeCube z (r - m)) (hv' : v ∉ latticeCube z (n + m)) :
    latticeCube v m ⊆ latticeCube z r \ latticeCube z n := by
  intro w hw
  refine ⟨fun i => ?_, fun hwn => hv' fun i => ?_⟩
  · have h₁ := hw i
    have h₂ := hv i
    rw [Int.abs_eq_natAbs] at h₁ h₂ ⊢
    omega
  · have h₁ := hw i
    have h₂ := hwn i
    push_cast
    rw [Int.abs_eq_natAbs] at h₁ h₂ ⊢
    omega

end SupDist

/-! ### Leaving a band along a list -/

section Band

variable {α : Type*}

/-- **Leaving a band.** Let `g` change by at most one along the consecutive entries of `x :: l`,
with `lo < g x < hi`, and let some entry `e` of `x :: l` satisfy `g e ≤ lo` or `g e ≥ hi`. Then
some prefix `q` of `x :: l` containing `x` stays in `lo ≤ g ≤ hi` and contains an entry `u` with
`g u = lo` or `g u = hi`. -/
theorem exists_prefix_band (g : α → ℤ) {lo hi : ℤ} :
    ∀ (l : List α) (x : α), (x :: l).IsChain (fun a b => |g a - g b| ≤ 1) →
      lo < g x → g x < hi → (∃ e ∈ x :: l, g e ≤ lo ∨ hi ≤ g e) →
      ∃ q, q <+: x :: l ∧ x ∈ q ∧ (∀ v ∈ q, lo ≤ g v ∧ g v ≤ hi) ∧
        ∃ u ∈ q, g u = lo ∨ g u = hi := by
  intro l
  induction l with
  | nil =>
    rintro x - hlo hhi ⟨e, he, he'⟩
    rw [List.mem_singleton] at he
    subst he
    omega
  | cons y l ih =>
    intro x hc hlo hhi hex
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hxy, hc⟩ := hc
    rw [abs_le] at hxy
    by_cases hy : lo < g y ∧ g y < hi
    · have hex' : ∃ e ∈ y :: l, g e ≤ lo ∨ hi ≤ g e := by
        obtain ⟨e, he, he'⟩ := hex
        rcases List.mem_cons.1 he with rfl | he
        · omega
        · exact ⟨e, he, he'⟩
      obtain ⟨q, hq, -, hband, u, hu, hu'⟩ := ih y hc hy.1 hy.2 hex'
      refine ⟨x :: q, (List.prefix_cons_inj x).2 hq, List.mem_cons_self, fun v hv => ?_, u,
        List.mem_cons_of_mem _ hu, hu'⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · omega
      · exact hband v hv
    · refine ⟨[x, y], List.prefix_append [x, y] l, List.mem_cons_self, fun v hv => ?_, y,
        by simp, by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> omega

end Band

/-! ### Bonds along a path -/

section Bonds

/-- A step `(x, y)` of an open path is carried by an open bond `j = (v, i)` with
`{v, v + eᵢ} = {x, y}`. -/
theorem exists_bond_of_openAdj {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) :
    ∃ j : Bond d, ω j = true ∧
      ((j.1 = x ∧ j.1 + unitVec j.2 = y) ∨ (j.1 = y ∧ j.1 + unitVec j.2 = x)) := by
  obtain ⟨i, ⟨rfl, hω⟩ | ⟨rfl, hω⟩⟩ := h
  · exact ⟨(x, i), hω, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(y, i), hω, Or.inr ⟨rfl, rfl⟩⟩

/-- A path with pairwise distinct vertices crosses pairwise distinct unordered edges. -/
theorem nodup_map_sym2_pathArcs {α : Type*} {p : List α} (hp : p.Nodup) :
    ((pathArcs p).map fun e => s(e.1, e.2)).Nodup := by
  induction p with
  | nil => simp [pathArcs_nil]
  | cons x l ih =>
    cases l with
    | nil => simp [pathArcs_singleton]
    | cons y l =>
      rw [List.nodup_cons] at hp
      rw [pathArcs_cons_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hp.2⟩
      obtain ⟨⟨a, c⟩, hac, heq⟩ := List.mem_map.1 hmem
      have hmem' := List.of_mem_zip hac
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact hp.1 hmem'.1
      · exact hp.1 (List.mem_of_mem_tail hmem'.2)

end Bonds

end SandpileBall
