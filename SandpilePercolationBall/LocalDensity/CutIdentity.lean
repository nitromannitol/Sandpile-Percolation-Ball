import SandpilePercolationBall.LocalDensity.MassMomentCut
import SandpilePercolationBall.LocalDensity.SignalWitnessLayer

/-!
# A large drop near the cut

Let `A` be a finite set of sites, `L u = f` and `L φ = 0` on `A`, with `f` neutral on `A`. By the
cut identity (`sum_mul_eq_sum_cutEdges`), for all constants `a` and `c`, `∑_{x ∈ A} f(x) φ(x)` is
the sum over the cut edges `(x, y)` of `A` (the open bonds with `x ∈ A` and `y ∉ A`) of
`(u(x) - u(y))(φ(x) - c) - (u(x) - a)(φ(x) - φ(y))`.

Let `x₀ ∈ Q` be a site of the infinite cluster `V` such that the initial site of every cut edge is
joined to `x₀` by an open path of length at most `ℓ` inside `Q`, and let `|φ(x) - φ(y)| ≤ P` and
`|u(x) - u(y)| ≤ m` across every open bond with `x ∈ V ∩ Q`. Take `a = u(x₀)` and `c = φ(x₀)`.
At the initial site `x` of a cut edge, `|u(x) - a| ≤ ℓ m` and `|φ(x) - c| ≤ ℓ P` by chaining along
the path, so the term of the edge is at most `m · ℓ P + ℓ m · P = 2 ℓ P m`. If the cut has at most
`N` edges, then `|∑_{x ∈ A} f(x) φ(x)| ≤ 2 N ℓ P m`.

Hence if `|∑_{x ∈ A} f(x) φ(x)| ≥ L > 0` and `Q` is finite, then some open bond `(x, y)` with
`x ∈ V ∩ Q` carries a drop `|u(x) - u(y)| ≥ L / (2 N ℓ P)`: take for `m` the largest drop across
these bonds. If the initial sites of the cut edges are only known to be joined to `x₀` inside `Q`,
then `ℓ = |Q|` will do, since a simple path in `Q` has fewer than `|Q|` steps.

## Main statements

* `abs_cutEdges_term_le`: the bound `2 ℓ P m` on one term of the cut identity.
* `abs_sum_mul_le_of_cutEdges`: `|∑_{x ∈ A} f(x) φ(x)| ≤ 2 N ℓ P m`.
* `exists_le_mul_abs_sub_of_cutEdges`, `exists_div_le_abs_sub_of_cutEdges`: a drop at least
  `L / (2 N ℓ P)` near the cut.
* `exists_walk_openGraphIn_length_lt_ncard`: a simple open path in a finite set `Q` has fewer than
  `|Q|` steps.
* `exists_le_mul_abs_sub_of_cutEdges_reachable`: a drop at least `L / (2 N |Q| P)` near the cut.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

section Drop

variable {A : Finset (Site d)} {Q : Set (Site d)} {f u φ : Site d → ℝ} {x₀ : Site d} {N ℓ : ℕ}
  {P m : ℝ}

/-- One term of the cut identity with the constants taken at `x₀`. If `|u(x) - u(y)| ≤ m`,
`|u(x) - u(x₀)| ≤ ℓ m`, `|φ(x) - φ(y)| ≤ P` and `|φ(x) - φ(x₀)| ≤ ℓ P`, then
`|(u(x) - u(y))(φ(x) - φ(x₀)) - (u(x) - u(x₀))(φ(x) - φ(y))| ≤ 2 ℓ P m`. -/
theorem abs_cutEdges_term_le {x y : Site d} {l : ℝ} (hl : 0 ≤ l) (hm₀ : 0 ≤ m)
    (hu₁ : |u x - u y| ≤ m) (hu₂ : |u x - u x₀| ≤ l * m) (hφ₁ : |φ x - φ y| ≤ P)
    (hφ₂ : |φ x - φ x₀| ≤ l * P) :
    |(u x - u y) * (φ x - φ x₀) - (u x - u x₀) * (φ x - φ y)| ≤ 2 * l * P * m := by
  calc |(u x - u y) * (φ x - φ x₀) - (u x - u x₀) * (φ x - φ y)|
      ≤ |(u x - u y) * (φ x - φ x₀)| + |(u x - u x₀) * (φ x - φ y)| := abs_sub _ _
    _ = |u x - u y| * |φ x - φ x₀| + |u x - u x₀| * |φ x - φ y| := by rw [abs_mul, abs_mul]
    _ ≤ m * (l * P) + l * m * P :=
        add_le_add (mul_le_mul hu₁ hφ₂ (abs_nonneg _) hm₀)
          (mul_le_mul hu₂ hφ₁ (abs_nonneg _) (mul_nonneg hl hm₀))
    _ = 2 * l * P * m := by ring

/-- The end of an open walk inside `Q` from a site `x₀ ∈ Q` of the infinite cluster lies in the
infinite cluster and in `Q`. -/
theorem mem_infiniteCluster_and_mem_of_walk (hx₀ : x₀ ∈ infiniteCluster ω) (hx₀Q : x₀ ∈ Q)
    {x : Site d} (p : (openGraphIn ω Q).Walk x₀ x) : x ∈ infiniteCluster ω ∧ x ∈ Q :=
  ⟨mem_infiniteCluster_of_reachable (p.reachable.mono (openGraphIn_le_openGraph ω Q)).symm hx₀,
    mem_of_mem_support_openGraphIn p hx₀Q x p.end_mem_support⟩

/-- **The cut terms are small when the drops are small.** Let `L u = f` and `L φ = 0` on a finite
set `A`, with `f` neutral on `A`, and let `A` have at most `N` cut edges. Let `x₀ ∈ Q` be a site of
the infinite cluster such that the initial site of every cut edge is joined to `x₀` by an open
path of length at most `ℓ` inside `Q`. Let `0 ≤ P`, `0 ≤ m`, and let `|φ(x) - φ(y)| ≤ P` and
`|u(x) - u(y)| ≤ m` across every open bond `(x, y)` with `x` in the infinite cluster and in `Q`.
Then `|∑_{x ∈ A} f(x) φ(x)| ≤ 2 N ℓ P m`. -/
theorem abs_sum_mul_le_of_cutEdges (hu : ∀ x ∈ A, laplacian ω u x = f x)
    (hφ : ∀ x ∈ A, laplacian ω φ x = 0) (hf : ∑ x ∈ A, f x = 0)
    (hN : (cutEdges ω A).card ≤ N) (hx₀ : x₀ ∈ infiniteCluster ω) (hx₀Q : x₀ ∈ Q)
    (hwalk : ∀ e ∈ cutEdges ω A, ∃ p : (openGraphIn ω Q).Walk x₀ e.1, p.length ≤ ℓ)
    (hP₀ : 0 ≤ P) (hm₀ : 0 ≤ m)
    (hP : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |φ x - φ y| ≤ P)
    (hm : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |u x - u y| ≤ m) :
    |∑ x ∈ A, f x * φ x| ≤ 2 * N * ℓ * P * m := by
  rw [sum_mul_eq_sum_cutEdges hu hφ hf (u x₀) (φ x₀)]
  have hterm : ∀ e ∈ cutEdges ω A,
      |(u e.1 - u e.2) * (φ e.1 - φ x₀) - (u e.1 - u x₀) * (φ e.1 - φ e.2)| ≤
        2 * ℓ * P * m := by
    intro e he
    obtain ⟨p, hp⟩ := hwalk e he
    obtain ⟨hV, hQ⟩ := mem_infiniteCluster_and_mem_of_walk hx₀ hx₀Q p
    have hadj := (mem_cutEdges.1 he).2.2
    have h₁ := abs_sub_le_of_walk hm₀ hm hx₀ p hp
    have h₂ := abs_sub_le_of_walk hP₀ hP hx₀ p hp
    rw [abs_sub_comm] at h₁ h₂
    exact abs_cutEdges_term_le (Nat.cast_nonneg ℓ) hm₀ (hm _ _ hadj hV hQ) h₁
      (hP _ _ hadj hV hQ) h₂
  calc |∑ e ∈ cutEdges ω A,
        ((u e.1 - u e.2) * (φ e.1 - φ x₀) - (u e.1 - u x₀) * (φ e.1 - φ e.2))|
      ≤ ∑ e ∈ cutEdges ω A,
        |(u e.1 - u e.2) * (φ e.1 - φ x₀) - (u e.1 - u x₀) * (φ e.1 - φ e.2)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ cutEdges ω A, 2 * (ℓ : ℝ) * P * m := sum_le_sum hterm
    _ = (cutEdges ω A).card * (2 * ℓ * P * m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (2 * ℓ * P * m) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
    _ = 2 * N * ℓ * P * m := by ring

/-- **A large drop near the cut.** Let `L u = f` and `L φ = 0` on a finite set `A`, with `f`
neutral on `A`, let `A` have at most `N` cut edges, and let `|∑_{x ∈ A} f(x) φ(x)| ≥ L > 0`. Let
`Q` be a finite set and `x₀ ∈ Q` a site of the infinite cluster such that the initial site of
every cut edge is joined to `x₀` by an open path of length at most `ℓ` inside `Q`, and let
`|φ(x) - φ(y)| ≤ P` across every open bond `(x, y)` with `x` in the infinite cluster and in `Q`.
Then some such bond carries a drop `L ≤ 2 N ℓ P |u(x) - u(y)|`. -/
theorem exists_le_mul_abs_sub_of_cutEdges (hQ : Q.Finite) (hu : ∀ x ∈ A, laplacian ω u x = f x)
    (hφ : ∀ x ∈ A, laplacian ω φ x = 0) (hf : ∑ x ∈ A, f x = 0) {L : ℝ} (hL : 0 < L)
    (hLS : L ≤ |∑ x ∈ A, f x * φ x|) (hN : (cutEdges ω A).card ≤ N)
    (hx₀ : x₀ ∈ infiniteCluster ω) (hx₀Q : x₀ ∈ Q)
    (hwalk : ∀ e ∈ cutEdges ω A, ∃ p : (openGraphIn ω Q).Walk x₀ e.1, p.length ≤ ℓ)
    (hP : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |φ x - φ y| ≤ P) :
    ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ x ∈ Q ∧
      L ≤ 2 * N * ℓ * P * |u x - u y| := by
  classical
  -- The cut is nonempty, since otherwise the sum vanishes.
  obtain ⟨e, he⟩ : (cutEdges ω A).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [sum_mul_eq_sum_cutEdges hu hφ hf 0 0, h, sum_empty, abs_zero] at hLS
    linarith
  obtain ⟨p, -⟩ := hwalk e he
  obtain ⟨heV, heQ⟩ := mem_infiniteCluster_and_mem_of_walk hx₀ hx₀Q p
  have hadj := (mem_cutEdges.1 he).2.2
  have hP₀ : 0 ≤ P := (abs_nonneg _).trans (hP _ _ hadj heV heQ)
  -- The open bonds at the sites of the infinite cluster in `Q`, as sites with a direction.
  set B := ((hQ.toFinset.filter (· ∈ infiniteCluster ω)) ×ˢ (univ : Finset (Fin d × Bool))).filter
    fun q => ω (neighbourBond q.1 q.2) = true with hB_def
  have hmemB : ∀ q, q ∈ B ↔ (q.1 ∈ Q ∧ q.1 ∈ infiniteCluster ω) ∧ ω (neighbourBond q.1 q.2) :=
    fun q => by simp [hB_def]
  have hB : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q →
      ∃ q ∈ B, q.1 = x ∧ neighbour q.1 q.2 = y := by
    intro x y hxy hxV hxQ
    obtain ⟨p, hp, rfl⟩ := exists_neighbour_of_openAdj hxy
    exact ⟨(x, p), (hmemB _).2 ⟨⟨hxQ, hxV⟩, hp⟩, rfl, rfl⟩
  obtain ⟨q₀, hq₀, -⟩ := hB _ _ hadj heV heQ
  obtain ⟨q, hqB, hqmax⟩ :=
    exists_max_image B (fun q => |u q.1 - u (neighbour q.1 q.2)|) ⟨q₀, hq₀⟩
  obtain ⟨⟨hqQ, hqV⟩, hqω⟩ := (hmemB q).1 hqB
  refine ⟨q.1, neighbour q.1 q.2, openAdj_neighbour hqω, hqV, hqQ, ?_⟩
  refine hLS.trans (abs_sum_mul_le_of_cutEdges hu hφ hf hN hx₀ hx₀Q hwalk hP₀ (abs_nonneg _) hP ?_)
  intro x y hxy hxV hxQ
  obtain ⟨q', hq'B, rfl, rfl⟩ := hB x y hxy hxV hxQ
  exact hqmax q' hq'B

/-- **A large drop near the cut**, divided form. Let `L u = f` and `L φ = 0` on a finite set `A`,
with `f` neutral on `A`, let `A` have at most `N` cut edges, and let
`|∑_{x ∈ A} f(x) φ(x)| ≥ L > 0`. Let `Q` be a finite set and `x₀ ∈ Q` a site of the infinite
cluster such that the initial site of every cut edge is joined to `x₀` by an open path of length
at most `ℓ` inside `Q`, and let `|φ(x) - φ(y)| ≤ P` across every open bond `(x, y)` with `x` in
the infinite cluster and in `Q`. Then some such bond carries a drop
`|u(x) - u(y)| ≥ L / (2 N ℓ P)`. -/
theorem exists_div_le_abs_sub_of_cutEdges (hQ : Q.Finite) (hu : ∀ x ∈ A, laplacian ω u x = f x)
    (hφ : ∀ x ∈ A, laplacian ω φ x = 0) (hf : ∑ x ∈ A, f x = 0) {L : ℝ} (hL : 0 < L)
    (hLS : L ≤ |∑ x ∈ A, f x * φ x|) (hN : (cutEdges ω A).card ≤ N)
    (hx₀ : x₀ ∈ infiniteCluster ω) (hx₀Q : x₀ ∈ Q)
    (hwalk : ∀ e ∈ cutEdges ω A, ∃ p : (openGraphIn ω Q).Walk x₀ e.1, p.length ≤ ℓ)
    (hP : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |φ x - φ y| ≤ P) :
    ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ x ∈ Q ∧
      L / (2 * N * ℓ * P) ≤ |u x - u y| := by
  obtain ⟨x, y, hxy, hxV, hxQ, h⟩ :=
    exists_le_mul_abs_sub_of_cutEdges hQ hu hφ hf hL hLS hN hx₀ hx₀Q hwalk hP
  refine ⟨x, y, hxy, hxV, hxQ, ?_⟩
  have hK : 0 < 2 * (N : ℝ) * ℓ * P := by
    by_contra hK
    push Not at hK
    have := mul_nonpos_of_nonpos_of_nonneg hK (abs_nonneg (u x - u y))
    linarith
  rw [div_le_iff₀ hK]
  linarith

/-- A site `x ∈ Q` is joined to every site `y` reachable from it by open bonds inside a finite set
`Q` by an open path inside `Q` with fewer than `|Q|` steps. -/
theorem exists_walk_openGraphIn_length_lt_ncard (hQ : Q.Finite) {x y : Site d} (hx : x ∈ Q)
    (h : (openGraphIn ω Q).Reachable x y) :
    ∃ p : (openGraphIn ω Q).Walk x y, p.length < Q.ncard := by
  classical
  obtain ⟨q⟩ := h
  refine ⟨q.bypass, ?_⟩
  rw [Nat.lt_iff_add_one_le, ← SimpleGraph.Walk.length_support,
    ← List.toFinset_card_of_nodup q.bypass_isPath.support_nodup, Set.ncard_eq_toFinset_card Q hQ]
  exact card_le_card fun v hv =>
    hQ.mem_toFinset.2 (mem_of_mem_support_openGraphIn _ hx v (List.mem_toFinset.1 hv))

/-- **A large drop near the cut**, with the cut linked inside a finite set. Let `L u = f` and
`L φ = 0` on a finite set `A`, with `f` neutral on `A`, let `A` have at most `N` cut edges, and let
`|∑_{x ∈ A} f(x) φ(x)| ≥ L > 0`. Let `Q` be a finite set and `x₀ ∈ Q` a site of the infinite
cluster such that the initial site of every cut edge is joined to `x₀` by open bonds inside `Q`,
and let `|φ(x) - φ(y)| ≤ P` across every open bond `(x, y)` with `x` in the infinite cluster and
in `Q`. Then some such bond carries a drop `L ≤ 2 N |Q| P |u(x) - u(y)|`. -/
theorem exists_le_mul_abs_sub_of_cutEdges_reachable (hQ : Q.Finite)
    (hu : ∀ x ∈ A, laplacian ω u x = f x) (hφ : ∀ x ∈ A, laplacian ω φ x = 0)
    (hf : ∑ x ∈ A, f x = 0) {L : ℝ} (hL : 0 < L) (hLS : L ≤ |∑ x ∈ A, f x * φ x|)
    (hN : (cutEdges ω A).card ≤ N) (hx₀ : x₀ ∈ infiniteCluster ω) (hx₀Q : x₀ ∈ Q)
    (hreach : ∀ e ∈ cutEdges ω A, (openGraphIn ω Q).Reachable x₀ e.1)
    (hP : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |φ x - φ y| ≤ P) :
    ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ x ∈ Q ∧
      L ≤ 2 * N * Q.ncard * P * |u x - u y| := by
  refine exists_le_mul_abs_sub_of_cutEdges hQ hu hφ hf hL hLS hN hx₀ hx₀Q (fun e he => ?_) hP
  obtain ⟨p, hp⟩ := exists_walk_openGraphIn_length_lt_ncard hQ hx₀Q (hreach e he)
  exact ⟨p, hp.le⟩

end Drop

end SandpileBall
