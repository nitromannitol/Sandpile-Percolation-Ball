import SandpilePercolationBall.LocalDensity.FluxChoicesBand
import SandpilePercolationBall.Percolation.PatternTestLocal
import SandpilePercolationBall.Green.Flip

/-!
# Choices along the heavy path of a failing layer

Let the layer `(n, b]` fail, with `r = ⌊(n + b) / 2⌋`, and let `p` be the heavy path of the
killed solution `w` given by `exists_heavy_path_killedPotential_of_fail_layer`: a simple open path
along which every bond carries a current `w v - w v' ≥ A / (8 d (2 b + 1)^{2d})`, through a site
`x` within sup distance `2 (P + 1) ≤ (b - n) / 8` of the shell at radius `n + ⌊(b - n) / 4⌋`,
and ending in `Q_n(z)` or outside `Q_b(z)`.

*A part of the path well inside the first half-layer.* Put `m = ⌊(b - n) / 32⌋`. The site `x`
has `n + m + ⌊(b - n) / 16⌋ < |x - z|_∞` and `|x - z|_∞ + ⌊(b - n) / 16⌋ ≤ r - m`, while the end
of the path has `|· - z|_∞ ≤ n` or `> b`. Following the path from `x` until the sup distance to
`z` first reaches `n + m + 1` or `r - m` (`exists_prefix_band`) gives a part `q` of the path, all
of whose sites lie in `Q_{r - m}(z) ∖ Q_{n + m}(z)`, and two of whose sites are at Euclidean
distance at least `S = ⌊(b - n) / 16⌋`.

*Selection by successive displacements.* Let `Φ` reproduce the displacements between sites of the
infinite cluster in the half-layer up to a relative error `ε ≤ 1/4` and an additive error
`E ≤ t/8`. Cutting `q` into pieces at displacement `t` (`exists_sublist_zip_tail_steps`) selects at
least `⌊S / (t + 1)⌋` steps of `q`, in the order of `q`, each moved by at least
`t / (2 (2t + 3)^d)` by `Φ`. Each step is carried by an open bond `j` whose endpoints are sites of
`q`; the bonds are distinct since `q` is simple. If every open bond of the infinite cluster with
initial site in the half-layer and lift drop at least `t / (2 (2t + 3)^d)` has, after closing it,
a bypass of length at most `ℓ_B` inside the cube `Q_{ρ_B}` about its initial site, so has every
selected bond. Bypasses are not asked of all open bonds: dead ends attached to the cluster have
positive density and no bypass.

## Remarks on the statement

* The sites used are at sup distance more than `m = ⌊(b - n) / 32⌋` from `Q_n(z)` and at least
  `m + 1` from the complement of `Q_r(z)`, so that `Q_m(v) ⊆ Q_r(z) ∖ Q_n(z)`
  (`latticeCube_subset_diff_of_mem_of_notMem`). The displacement is `S = ⌊(b - n) / 16⌋`. A
  displacement `(b - n) / 8` together with a margin `(b - n) / 8` is not available: the selected
  bond near the shell may lie at sup distance as small as `n + (b - n) / 8` from `z`, and both ends
  of the path may lie in `Q_n(z)`.
* The constants are those of the deterministic statement; in the source's parameters they give the
  bounds of (fluxchoices), see `FluxChoicesScale.lean`.

## Main statements

* `exists_fluxChoices`: the choices along the heavy path of a failing layer.
-/

open Filter Topology Finset
open scoped List

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

section Layer

variable {a C : ℝ} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **Choices along the heavy path of a failing layer.** Under the hypotheses of
`exists_heavy_path_killedPotential_of_fail_layer` for the layer `(n, b]`, with
`r = ⌊(n + b) / 2⌋`, `m = ⌊(b - n) / 32⌋`, `S = ⌊(b - n) / 16⌋`, the killed solution `w` and
`A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|`, let `t > 0` and assume:
* *lift accuracy*: `‖Φ y - Φ x - (y - x)‖ ≤ ε |y - x| + E` for all sites `x, y` of the infinite
  cluster in the half-layer `Q_r(z) ∖ Q_n(z)`, with `ε ≤ 1/4` and `E ≤ t/8`;
* *bypasses*: every open bond `j = (v, i)` with `v` in the infinite cluster and in the half-layer
  and with lift drop `‖Φ v - Φ (v + eᵢ)‖ ≥ t / (2 (2t + 3)^d)` has, after closing `j`, its
  endpoints `v, v + eᵢ` joined by an open path of length at most `ℓ_B` inside `Q_{ρ_B}(v)`.

Then there are a simple open path `q` (obtained as a part of the heavy path), whose sites lie in
the infinite cluster and in `Q_{r - m}(z) ∖ Q_{n + m}(z)`, two of which are at distance `≥ S`,
each bond `(v, v')` of which carries `w v - w v' ≥ A / (8 d (2 b + 1)^{2d})`, and a list `B` of at
least `⌊S / (t + 1)⌋` distinct bonds crossed by `q`, in the order of `q`, each of which
* is open, with both endpoints on `q`,
* carries a current `|w v - w (v + eᵢ)| ≥ A / (8 d (2 b + 1)^{2d})`,
* has a lift drop `‖Φ v - Φ (v + eᵢ)‖ ≥ t / (2 (2t + 3)^d)`,
* has a bypass as above. -/
theorem exists_fluxChoices (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d}
    {n b P : ℕ} (hSn : ∀ x ∈ S, x ∈ latticeCube z n) {y₀ : Site d}
    (hy₀ : y₀ ∈ infiniteCluster ω) (hy₀n : y₀ ∈ latticeCube z n) (hwidth : 16 * (P + 1) ≤ b - n)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 12)
    (hfail : exteriorSup ω z b u < δ * exteriorSup ω z ((n + b) / 2) u)
    (hT : ∀ c ∈ latticeShell z (n + (b - n) / 4),
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P)
    {Φ : Site d → Space d} {ε E t : ℝ} (ht : 0 < t) (hε : ε ≤ 1 / 4) (hE : E ≤ t / 8)
    (hΦ : ∀ x ∈ infiniteCluster ω ∩ (latticeCube z ((n + b) / 2) \ latticeCube z n),
      ∀ y ∈ infiniteCluster ω ∩ (latticeCube z ((n + b) / 2) \ latticeCube z n),
        ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤
          ε * ‖toEuclidean y - toEuclidean x‖ + E)
    {ρB ℓB : ℕ}
    (hbypass : ∀ j : Bond d, ω j = true →
      j.1 ∈ infiniteCluster ω ∩ (latticeCube z ((n + b) / 2) \ latticeCube z n) →
      t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ j.1 - Φ (j.1 + unitVec j.2)‖ →
      ∃ c : (openGraphIn (closeBond j ω) (latticeCube j.1 ρB)).Walk j.1 (j.1 + unitVec j.2),
        c.length ≤ ℓB) :
    ∃ (q : List (Site d)) (B : List (Bond d)),
      q.Nodup ∧ q.IsChain (OpenAdj ω) ∧
      (∀ v ∈ q, v ∈ infiniteCluster ω ∧ v ∈ latticeCube z ((n + b) / 2 - (b - n) / 32) ∧
        v ∉ latticeCube z (n + (b - n) / 32)) ∧
      (∃ x ∈ q, ∃ y ∈ q, (((b - n) / 16 : ℕ) : ℝ) ≤ ‖toEuclidean y - toEuclidean x‖) ∧
      (∀ v v', (v, v') ∈ pathArcs q →
        annulusMax ω z ((n + b) / 2) b (killedPotential ω (cubeSites ω z b) f) /
            (8 * d * (2 * b + 1) ^ (2 * d)) ≤
          killedPotential ω (cubeSites ω z b) f v - killedPotential ω (cubeSites ω z b) f v') ∧
      B.Nodup ∧ ⌊(((b - n) / 16 : ℕ) : ℝ) / (t + 1)⌋₊ ≤ B.length ∧
      B.map (fun j => s(j.1, j.1 + unitVec j.2)) <+ (pathArcs q).map (fun e => s(e.1, e.2)) ∧
      ∀ j ∈ B, ω j = true ∧ (j.1 ∈ q ∧ j.1 + unitVec j.2 ∈ q) ∧
        annulusMax ω z ((n + b) / 2) b (killedPotential ω (cubeSites ω z b) f) /
            (8 * d * (2 * b + 1) ^ (2 * d)) ≤
          |bondDiff (killedPotential ω (cubeSites ω z b) f) j| ∧
        t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ j.1 - Φ (j.1 + unitVec j.2)‖ ∧
        ∃ c : (openGraphIn (closeBond j ω) (latticeCube j.1 ρB)).Walk j.1 (j.1 + unitVec j.2),
          c.length ≤ ℓB := by
  set w := killedPotential ω (cubeSites ω z b) f with hw
  set A := annulusMax ω z ((n + b) / 2) b w with hA
  obtain ⟨x, y, p, -, e, -, hxQ, -, -, -, -, -, -, ⟨p₁, p₂, hsplit⟩, -, he, hnodup, hopen, -,
    hpV, -, -, -, heS, hcur⟩ :=
    exists_heavy_path_killedPotential_of_fail_layer hd ha hg hasym hS hf hneutral hu hu0 hSn hy₀
      hy₀n hwidth hδ₀ hδ hfail hT
  rw [← hw, ← hA] at hcur
  set r := (n + b) / 2 with hr
  set m := (b - n) / 32 with hm
  set S₀ := (b - n) / 16 with hS₀
  have hρx := supDist_mem_shellNeighbourhood hxQ
  -- The part `x :: y :: p₂` of the path from `x` on ends at `e`.
  have hsuf : x :: y :: p₂ <:+ p := hsplit ▸ List.suffix_append p₁ _
  have he' : e ∈ x :: y :: p₂ := by
    rw [hsplit, List.getLast?_append, List.getLast?_cons_cons,
      List.getLast?_eq_some_getLast (List.cons_ne_nil y p₂)] at he
    simp only [Option.some_or, Option.some.injEq] at he
    rw [← he]
    exact List.mem_cons_of_mem _ (List.getLast_mem _)
  have hchain : (x :: y :: p₂).IsChain
      (fun v v' => |(supDist v z : ℤ) - supDist v' z| ≤ 1) :=
    (hopen.infix hsuf.isInfix).imp fun v v' h => abs_supDist_sub_supDist_le_one_of_openAdj h z
  -- Follow the path from `x` until the sup distance to `z` reaches `n + m + 1` or `r - m`.
  obtain ⟨q, hq, hxq, hband, x', hx'q, hx'⟩ :=
    exists_prefix_band (fun v => (supDist v z : ℤ)) (lo := n + m + 1) (hi := (r : ℤ) - m)
      (y :: p₂) x hchain (by omega) (by omega) ⟨e, he', by
        rcases heS with h | h
        · have := supDist_le_iff.2 h
          omega
        · have := mt supDist_le_iff.1 h
          omega⟩
  have hqp : q <:+: p := hq.isInfix.trans hsuf.isInfix
  have hqnodup : q.Nodup := hnodup.sublist hqp.sublist
  have hqopen : q.IsChain (OpenAdj ω) := hopen.infix hqp
  have hsite : ∀ v ∈ q, v ∈ infiniteCluster ω ∧ v ∈ latticeCube z (r - m) ∧
      v ∉ latticeCube z (n + m) := fun v hv => by
    have := hband v hv
    refine ⟨hpV v (hqp.subset hv), supDist_le_iff.1 (by omega), fun h => ?_⟩
    have := supDist_le_iff.2 h
    omega
  have hhalf : ∀ v ∈ q, v ∈ infiniteCluster ω ∩ (latticeCube z r \ latticeCube z n) :=
    fun v hv => ⟨(hsite v hv).1, latticeCube_mono (Nat.sub_le r m) (hsite v hv).2.1,
      fun h => (hsite v hv).2.2 (latticeCube_mono (Nat.le_add_right n m) h)⟩
  -- The two ends of `q` are at Euclidean distance at least `S`.
  have hdisp : (S₀ : ℝ) ≤ ‖toEuclidean x' - toEuclidean x‖ := by
    have h₁ := abs_supDist_sub_supDist_le x' x z
    have h₂ : (S₀ : ℤ) ≤ |(supDist x' z : ℤ) - supDist x z| := by
      rw [le_abs]
      omega
    have h₃ : (S₀ : ℝ) ≤ |(supDist x' z : ℝ) - supDist x z| := by exact_mod_cast h₂
    linarith
  -- Selection by successive displacements along `q`.
  obtain ⟨L, hLlen, hLsub, -, hLΦ⟩ := exists_sublist_zip_tail_steps hqnodup
    (isChain_norm_sub_le_one_of_openAdj hqopen) ht hε hE
    (fun v hv v' hv' => hΦ v (hhalf v hv) v' (hhalf v' hv')) hxq hx'q hdisp
  have harc : ∀ e ∈ pathArcs q, e ∈ pathArcs p := fun e he => (zip_tail_infix hqp).subset he
  -- The bonds carrying the selected steps.
  have hbond : ∀ e : Site d × Site d, ∃ j : Bond d, OpenAdj ω e.1 e.2 → ω j = true ∧
      ((j.1 = e.1 ∧ j.1 + unitVec j.2 = e.2) ∨ (j.1 = e.2 ∧ j.1 + unitVec j.2 = e.1)) := by
    intro e
    by_cases h : OpenAdj ω e.1 e.2
    · obtain ⟨j, hj⟩ := exists_bond_of_openAdj h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨(0, ⟨0, by omega⟩), fun h' => absurd h' h⟩
  choose β hβ using hbond
  have hadj : ∀ e ∈ L, OpenAdj ω e.1 e.2 := fun e he =>
    isChain_iff_forall_mem_pathArcs.1 hqopen e.1 e.2 (hLsub.subset he)
  have hsym : (L.map β).map (fun j => s(j.1, j.1 + unitVec j.2)) =
      L.map (fun e => s(e.1, e.2)) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    rcases (hβ e (hadj e he)).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [Function.comp_apply]
      rw [h₂, h₁]
    · simp only [Function.comp_apply]
      rw [h₂, h₁, Sym2.eq_swap]
  have hsub : (L.map β).map (fun j => s(j.1, j.1 + unitVec j.2)) <+
      (pathArcs q).map (fun e => s(e.1, e.2)) := by
    rw [hsym]
    exact hLsub.map _
  refine ⟨q, L.map β, hqnodup, hqopen, hsite, ⟨x, hxq, x', hx'q, hdisp⟩,
    fun v v' hvv' => hcur v v' (harc _ hvv'),
    List.Nodup.of_map _ ((nodup_map_sym2_pathArcs hqnodup).sublist hsub),
    by rwa [List.length_map], hsub, fun j hj => ?_⟩
  obtain ⟨⟨v, v'⟩, he, rfl⟩ := List.mem_map.1 hj
  have he' : (v, v') ∈ pathArcs q := hLsub.subset he
  have hvv' := List.of_mem_zip he'
  have hvq : v ∈ q := hvv'.1
  have hv'q : v' ∈ q := List.mem_of_mem_tail hvv'.2
  have hcurv := hcur v v' (harc _ he')
  have hΦv := hLΦ (v, v') he
  obtain ⟨hωj, hj'⟩ := hβ (v, v') (hadj _ he)
  have key : (β (v, v')).1 ∈ q ∧ (β (v, v')).1 + unitVec (β (v, v')).2 ∈ q ∧
      A / (8 * d * (2 * b + 1) ^ (2 * d)) ≤ |bondDiff w (β (v, v'))| ∧
      t / (2 * (2 * t + 3) ^ d) ≤
        ‖Φ (β (v, v')).1 - Φ ((β (v, v')).1 + unitVec (β (v, v')).2)‖ := by
    rw [bondDiff]
    rcases hj' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂, h₁]
    · exact ⟨hvq, hv'q, hcurv.trans (le_abs_self _), hΦv⟩
    · refine ⟨hv'q, hvq, hcurv.trans ((le_abs_self _).trans (abs_sub_comm _ _).le), ?_⟩
      rw [norm_sub_rev]
      exact hΦv
  obtain ⟨hj1, hj2, hcurj, hΦj⟩ := key
  exact ⟨hωj, ⟨hj1, hj2⟩, hcurj, hΦj, hbypass _ hωj (hhalf _ hj1) hΦj⟩

end Layer

end SandpileBall
