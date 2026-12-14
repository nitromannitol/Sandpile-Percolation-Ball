import SandpilePercolationBall.LocalDensity.SincBound
import SandpilePercolationBall.LocalDensity.SignalWitnessScale

/-!
# The reveal about a witness edge

Section 6 of the proof, estimate (massmoment): "reveal as in Section 5 with
`A' = Q_{2 D^{0.84}}(x_*)`". At scale `D`, about the centre `0`, with candidates in the first
coordinate direction and bypass length `B`, the reveal of the configuration `ω` with the set
`A' = Q_{⌈2 D^{0.84}⌉}(x) ∩ Q_{D²}(0)` is `momentReveal hd D B x ω`. Its unrevealed bonds are the
retained candidates in the infinite cluster for the candidates of `A'`, which do not depend on
`ω`.

The doubling search of a passing layer produces an open bond `(x_*, y_*)` of the infinite
cluster with drop `Δ = |u x_* - u y_*|` and a dyadic level `W`, with `W / P_D ≤ Δ < 2 W`, `u`
harmonic on the infinite cluster in `Q_ρ(x_*)`, drops at most `P_D W` on the open bonds of the
infinite cluster meeting `Q_ρ(x_*)`, and drops at most `2 B Δ` along open paths of length at most
`B` in `Q_ρ(x_*)`. If `⌈2 D^{0.84}⌉ + B + 1 ≤ ρ` and `4 B ≤ P_D`, this gives the display `(signal)`
for the reveal about `x_*`:

* the witness bond is `(x_*, i)` or `(y_*, i)`, according to the orientation of the open bond;
* the cube `Q_{⌈D^{0.84}⌉}` about it lies in `A'`, since `⌈D^{0.84}⌉ + 1 ≤ ⌈2 D^{0.84}⌉`;
* an unrevealed bond is a candidate of `A'` whose endpoints are joined by an open path of length
  at most `B`; this path stays in `Q_ρ(x_*)`, so the drop is at most `2 B Δ < 4 B W ≤ P_D W`;
* the open bonds off the infinite cluster carry no drop when the Green function `g(x, y)` is set
  to zero for `x` off the infinite cluster (`clusterGreen`), which keeps it normalized.

## Main definitions

* `momentReveal hd D B x ω`: the reveal about `x`.
* `clusterGreen ω g`: the Green function `g` set to zero off the infinite cluster.

## Main statements

* `IsNormalizedGreenFunction.clusterGreen`: `clusterGreen ω g` is normalized when `g` is.
* `exists_signalWitness_momentReveal`: the display `(signal)` for the reveal about a witness
  edge.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

open Classical in
/-- The reveal at scale `D` about the centre `0`, with the set
`A' = Q_{⌈2 D^{0.84}⌉}(x) ∩ Q_{D²}(0)`, candidates in the first coordinate direction, bypass length
`B` and reference configuration `ω`. -/
noncomputable def momentReveal (hd : 0 < d) (D B : ℕ) (x : Site d) (ω : Config d) :
    RevealData d where
  D := D
  o' := 0
  A' := (siteCubeAt x ⌈2 * (D : ℝ) ^ (0.84 : ℝ)⌉₊).filter (· ∈ latticeCube 0 (D ^ 2))
  subset_cube := fun _ hy => (Finset.mem_filter.1 hy).2
  dir := ⟨0, hd⟩
  B := B
  ω₀ := ω

/-- The unrevealed bonds of the reveal about `x` are the retained candidates in the infinite
cluster for candidates which do not depend on the configuration. -/
theorem momentReveal_unrevealed (hd : 0 < d) (D B : ℕ) (x : Site d) (ω ω' : Config d) :
    (momentReveal hd D B x ω).unrevealed =
      retainedBondsInCluster (momentReveal hd D B x ω').candidates B ω :=
  rfl

open Classical in
/-- The Green function `g` set to zero at the sites `x` off the infinite cluster:
`clusterGreen ω g x y = g x y` for `x ∈ V` and `0` otherwise. -/
noncomputable def clusterGreen (ω : Config d) (g : Site d → Site d → ℝ) :
    Site d → Site d → ℝ :=
  fun x y => if x ∈ infiniteCluster ω then g x y else 0

theorem clusterGreen_of_notMem {ω : Config d} (g : Site d → Site d → ℝ) {x : Site d}
    (hx : x ∉ infiniteCluster ω) (y : Site d) : clusterGreen ω g x y = 0 := by
  simp only [clusterGreen, hx, ↓reduceIte]

theorem clusterGreen_of_mem {ω : Config d} (g : Site d → Site d → ℝ) {x : Site d}
    (hx : x ∈ infiniteCluster ω) (y : Site d) : clusterGreen ω g x y = g x y := by
  simp only [clusterGreen, hx, ↓reduceIte]

/-- Setting a normalized Green function to zero off the infinite cluster keeps it normalized:
the Laplacian at a site of `V` only reads values on `V`. -/
theorem IsNormalizedGreenFunction.clusterGreen {a : ℝ} {ω : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) :
    IsNormalizedGreenFunction d a ω (SandpileBall.clusterGreen ω g) := by
  intro y hy
  obtain ⟨h₁, h₂⟩ := hg y hy
  refine ⟨fun x hx => ?_, h₂.congr fun x => by rw [clusterGreen_of_mem g x.2 y]⟩
  rw [← h₁ x hx]
  exact laplacian_congr (clusterGreen_of_mem g hx y) fun z hz =>
    clusterGreen_of_mem g (mem_infiniteCluster_of_openAdj hx hz) y

/-- For `t ≥ 1`, `⌈t⌉ + 1 ≤ ⌈2 t⌉`. -/
private lemma natCeil_add_one_le_natCeil_two_mul {t : ℝ} (ht : 1 ≤ t) :
    ⌈t⌉₊ + 1 ≤ ⌈2 * t⌉₊ := by
  have h₁ := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ t)
  have h₂ := Nat.le_ceil (2 * t)
  have h₃ : (⌈t⌉₊ : ℝ) < ⌈2 * t⌉₊ := by linarith
  exact Nat.succ_le_of_lt (by exact_mod_cast h₃)

/-- An open walk of length `n` started at `x` stays in the cube `Q_n(x)`. -/
private lemma mem_latticeCube_of_mem_support_momentWalk {ω : Config d} {x z w : Site d}
    (p : (openGraph ω).Walk x z) (hw : w ∈ p.support) : w ∈ latticeCube x p.length := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ center_mem_latticeCube _ _
  | cons h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact center_mem_latticeCube _ _
    · rw [SimpleGraph.Walk.length_cons, add_comm]
      exact latticeCube_subset_latticeCube_add (OpenAdj.mem_latticeCube_one h) (ih hw)

/-- Closing the bonds of `S` only removes open bonds. -/
private lemma openGraph_overwrite_false_le_openGraph (ω : Config d) (S : Finset (Bond d)) :
    openGraph (overwrite ω S fun _ => false) ≤ openGraph ω :=
  openGraph_mono fun b hb => by
    by_cases h : b ∈ S
    · rw [overwrite_apply_of_mem _ h] at hb
      exact absurd hb Bool.false_ne_true
    · rwa [overwrite_apply_of_notMem _ h] at hb

/-- **The display `(signal)` for the reveal about a witness edge.** Let `g` vanish at the sites
`x` off the infinite cluster `V`, let `f` be a neutral charge carried by `S ⊆ V`, and
`u = ∑_{y ∈ S} g(·, y) f(y)`. Let `(x_*, y_*)` be an open bond with `x_* ∈ V`, `W > 0`,
`P_D = (log D)^{C_P}` and `Δ = |u x_* - u y_*|`, and assume: `D^{0.84} ≥ 1`,
`⌈2 D^{0.84}⌉ + B + 1 ≤ ρ`, `Q_ρ(x_*) ⊆ Q_{D²}(0)`, `u` harmonic on `V ∩ Q_ρ(x_*)`,
`W / P_D ≤ Δ < 2 W`, drops at most `P_D W` on the open bonds of `V` meeting `Q_ρ(x_*)`, drops at
most `2 B Δ` along open paths of length at most `B` in `Q_ρ(x_*)` starting in `V`, and
`4 B ≤ P_D`. Then the reveal about `x_*` carries the display `(signal)` for `f` at level `W`. -/
theorem exists_signalWitness_momentReveal (hd : 0 < d) {D B : ℕ} {CP : ℝ} {ω : Config d}
    {g : Site d → Site d → ℝ} (hg0 : ∀ x y, x ∉ infiniteCluster ω → g x y = 0)
    {S : Finset (Site d)} {f : Site d → ℝ} (hS : ∀ y ∈ S, y ∈ infiniteCluster ω)
    (hneutral : ∑ y ∈ S, f y = 0) {u : Site d → ℝ}
    (hu : u = fun z => ∑ y ∈ S, g z y * f y) {xs ys : Site d} {W : ℝ} {ρ : ℕ}
    (hxy : OpenAdj ω xs ys) (hxs : xs ∈ infiniteCluster ω)
    (hD84 : 1 ≤ (D : ℝ) ^ (0.84 : ℝ)) (hρ : ⌈2 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1 ≤ ρ)
    (hcube : ∀ y ∈ latticeCube xs ρ, y ∈ latticeCube 0 (D ^ 2))
    (hharm : ∀ x ∈ infiniteCluster ω, x ∈ latticeCube xs ρ → laplacian ω u x = 0)
    (hW : 0 < W) (hlo : W / polylogThreshold CP D ≤ |u xs - u ys|)
    (hhi : |u xs - u ys| < 2 * W)
    (hnear : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω →
      (x ∈ latticeCube xs ρ ∨ y ∈ latticeCube xs ρ) → |u x - u y| ≤ polylogThreshold CP D * W)
    (hpath : ∀ (x y : Site d) (q : (openGraphIn ω (latticeCube xs ρ)).Walk x y),
      x ∈ infiniteCluster ω → q.length ≤ B → |u x - u y| ≤ 2 * B * |u xs - u ys|)
    (hPB : 4 * (B : ℝ) ≤ polylogThreshold CP D) :
    ∃ xs' : Site d, (momentReveal hd D B xs ω).SignalWitness CP g S f W xs' := by
  classical
  have hP : 0 ≤ polylogThreshold CP D := (by positivity : (0 : ℝ) ≤ 4 * B).trans hPB
  have hPW : 0 ≤ polylogThreshold CP D * W := mul_nonneg hP hW.le
  have hfin : 2 * (B : ℝ) * |u xs - u ys| ≤ polylogThreshold CP D * W := by
    have h₂ : 2 * (B : ℝ) * |u xs - u ys| ≤ 2 * B * (2 * W) :=
      mul_le_mul_of_nonneg_left hhi.le (by positivity)
    have h₃ : 4 * (B : ℝ) * W ≤ polylogThreshold CP D * W :=
      mul_le_mul_of_nonneg_right hPB hW.le
    linarith
  subst hu
  have hN := natCeil_add_one_le_natCeil_two_mul hD84
  suffices H : ∀ xs' ∈ latticeCube xs 1, xs' ∈ infiniteCluster ω →
      (∃ i : Fin d, ω (xs', i) = true ∧ xs' + unitVec i ∈ infiniteCluster ω ∧
        W / polylogThreshold CP D ≤ |bondDiff (fun z => ∑ y ∈ S, g z y * f y) (xs', i)|) →
      (momentReveal hd D B xs ω).SignalWitness CP g S f W xs' by
    obtain ⟨i, ⟨rfl, hi⟩ | ⟨rfl, hi⟩⟩ := id hxy
    · exact ⟨xs, H xs (center_mem_latticeCube _ _) hxs
        ⟨i, hi, mem_infiniteCluster_of_openAdj hxs hxy, hlo⟩⟩
    · exact ⟨ys, H ys hxy.mem_latticeCube_one (mem_infiniteCluster_of_openAdj hxs hxy)
        ⟨i, hi, hxs, hlo.trans_eq (abs_sub_comm _ _)⟩⟩
  intro xs' hxs' hmem hwit
  have hsub : latticeCube xs' ⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ ⊆
      latticeCube xs ⌈2 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ := fun z hz =>
    latticeCube_mono (by omega) (latticeCube_subset_latticeCube_add hxs' hz)
  have hρ' : latticeCube xs ⌈2 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ ⊆ latticeCube xs ρ :=
    latticeCube_mono (by omega)
  have hu0 : ∀ z ∉ infiniteCluster ω, ∑ y ∈ S, g z y * f y = 0 := fun z hz =>
    Finset.sum_eq_zero fun y _ => by rw [hg0 z y hz, zero_mul]
  refine
    { pos := hW
      subset := hS
      neutral := hneutral
      mem := hmem
      cube_subset := fun z hz =>
        Finset.mem_filter.2 ⟨mem_siteCubeAt.2 (hsub hz), hcube z (hρ' (hsub hz))⟩
      harmonic := fun z hz hzV => hharm z hzV (hρ' (hsub hz))
      witness := hwit
      drop_le_open := ?_
      drop_le_unrevealed := ?_ }
  · rintro ⟨a, i⟩ he ha -
    have hadj : OpenAdj ω a (a + unitVec i) := ⟨i, Or.inl ⟨rfl, he⟩⟩
    by_cases haV : a ∈ infiniteCluster ω
    · exact hnear a _ hadj haV (Or.inl (hρ' (hsub ha)))
    · have hbV : a + unitVec i ∉ infiniteCluster ω := fun h =>
        haV (mem_infiniteCluster_of_openAdj h hadj.symm)
      change |(∑ y ∈ S, g a y * f y) - ∑ y ∈ S, g (a + unitVec i) y * f y| ≤
        polylogThreshold CP D * W
      rw [hu0 a haV, hu0 _ hbV, sub_zero, abs_zero]
      exact hPW
  · intro e he
    have he' : e ∈ retainedBondsInCluster (momentReveal hd D B xs ω).candidates B ω := he
    obtain ⟨hr, -⟩ := mem_retainedBondsInCluster.1 he'
    obtain ⟨-, w, hw⟩ := mem_retainedBonds.1 hr
    have heV := (mem_infiniteCluster_of_mem_retainedBondsInCluster he').1
    have heA := ((momentReveal hd D B xs ω).dir_eq_and_mem_meshSites_of_mem_unrevealed he).2.1
    have he₁ : e.1 ∈ latticeCube xs ⌈2 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ :=
      mem_siteCubeAt.1 (Finset.mem_filter.1 heA).1
    have hQ : ∀ z ∈ w.support, z ∈ latticeCube xs ρ := fun z hz =>
      latticeCube_mono (by omega) (latticeCube_subset_latticeCube_add he₁
        (latticeCube_mono hw (mem_latticeCube_of_mem_support_momentWalk w hz)))
    have hle := openGraph_overwrite_false_le_openGraph ω (momentReveal hd D B xs ω).candidates
    have hq : ∃ q : (openGraphIn ω (latticeCube xs ρ)).Walk e.1 (e.1 + unitVec e.2),
        q.length ≤ B := by
      refine ⟨w.transfer _ fun s hs => ?_, by rwa [SimpleGraph.Walk.length_transfer]⟩
      induction s using Sym2.ind with
      | h a b =>
        exact ⟨hle (w.edges_subset_edgeSet hs), hQ a (w.fst_mem_support_of_mem_edges hs),
          hQ b (w.snd_mem_support_of_mem_edges hs)⟩
    obtain ⟨q, hq⟩ := hq
    exact (hpath _ _ q heV hq).trans hfin

end SandpileBall
