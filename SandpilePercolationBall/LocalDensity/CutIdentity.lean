import SandpilePercolationBall.LocalDensity.MassMomentCut
import SandpilePercolationBall.LocalDensity.SignalWitnessLayer

/-!
# A large drop near the boundary of a set

Let `-Δu = f` and `Δφ = 0` on a finite set `A` of vertices, with `f` neutral on `A`. By
`sum_mul_eq_sum_cutEdges`, for all constants `a` and `c`, `∑_{x ∈ A} f(x) φ(x)` is the sum over the
open bonds `(x, y)` with `x ∈ A` and `y ∉ A` of `(u(x) - u(y))(φ(x) - c) - (u(x) - a)(φ(x) - φ(y))`.

Let `x₀ ∈ Q` be a vertex of the infinite cluster `V` such that the initial vertex of each of these
bonds is joined to `x₀` by an open path of length at most `ℓ` inside `Q`, and let
`|φ(x) - φ(y)| ≤ P` and `|u(x) - u(y)| ≤ m` across every open bond with `x ∈ V ∩ Q`. With
`a = u(x₀)` and `c = φ(x₀)`, chaining along the path bounds each term by `2 ℓ P m`. If there are at
most `N` bonds leaving `A`, then `|∑_{x ∈ A} f(x) φ(x)| ≤ 2 N ℓ P m`. Hence if this sum is at least
`L > 0` in absolute value, some open bond with `x ∈ V ∩ Q` has a drop at least `L / (2 N ℓ P)`. If
the initial vertices are only known to be joined to `x₀` inside `Q`, then one can take `ℓ = |Q|`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

section Drop

variable {A : Finset (Site d)} {Q : Set (Site d)} {f u φ : Site d → ℝ} {x₀ : Site d} {N ℓ : ℕ}
  {P m : ℝ}

/-- One term of `sum_mul_eq_sum_cutEdges` with the constants taken at `x₀`. If `|u(x) - u(y)| ≤ m`,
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

/-- The end of an open walk inside `Q` from a vertex `x₀ ∈ Q` of the infinite cluster lies in the
infinite cluster and in `Q`. -/
theorem mem_infiniteCluster_and_mem_of_walk (hx₀ : x₀ ∈ infiniteCluster ω) (hx₀Q : x₀ ∈ Q)
    {x : Site d} (p : (openGraphIn ω Q).Walk x₀ x) : x ∈ infiniteCluster ω ∧ x ∈ Q :=
  ⟨mem_infiniteCluster_of_reachable (p.reachable.mono (openGraphIn_le_openGraph ω Q)).symm hx₀,
    mem_of_mem_support_openGraphIn p hx₀Q x p.end_mem_support⟩

/-- **The boundary terms are small when the drops are small.** If `A` has at most `N` cut edges,
each joined to `x₀` by an open path of length at most `ℓ` inside `Q`, and the drops of `φ` and `u`
near them are at most `P` and `m`, then `|∑_{x ∈ A} f(x) φ(x)| ≤ 2 N ℓ P m`. -/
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

/-- **A large drop near the boundary.** If in addition `|∑_{x ∈ A} f(x) φ(x)| ≥ L > 0`, then some
open bond `(x, y)` with `x` in `V ∩ Q` has `L ≤ 2 N ℓ P |u(x) - u(y)|`. -/
theorem exists_le_mul_abs_sub_of_cutEdges (hQ : Q.Finite) (hu : ∀ x ∈ A, laplacian ω u x = f x)
    (hφ : ∀ x ∈ A, laplacian ω φ x = 0) (hf : ∑ x ∈ A, f x = 0) {L : ℝ} (hL : 0 < L)
    (hLS : L ≤ |∑ x ∈ A, f x * φ x|) (hN : (cutEdges ω A).card ≤ N)
    (hx₀ : x₀ ∈ infiniteCluster ω) (hx₀Q : x₀ ∈ Q)
    (hwalk : ∀ e ∈ cutEdges ω A, ∃ p : (openGraphIn ω Q).Walk x₀ e.1, p.length ≤ ℓ)
    (hP : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |φ x - φ y| ≤ P) :
    ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ x ∈ Q ∧
      L ≤ 2 * N * ℓ * P * |u x - u y| := by
  classical
  -- There is a bond leaving `A`, since otherwise the sum vanishes.
  obtain ⟨e, he⟩ : (cutEdges ω A).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [sum_mul_eq_sum_cutEdges hu hφ hf 0 0, h, sum_empty, abs_zero] at hLS
    linarith
  obtain ⟨p, -⟩ := hwalk e he
  obtain ⟨heV, heQ⟩ := mem_infiniteCluster_and_mem_of_walk hx₀ hx₀Q p
  have hadj := (mem_cutEdges.1 he).2.2
  have hP₀ : 0 ≤ P := (abs_nonneg _).trans (hP _ _ hadj heV heQ)
  -- The open bonds at the vertices of `V ∩ Q`, as vertices with a direction.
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

/-- **A large drop near the boundary**, divided form: some such bond has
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

/-- A vertex `x ∈ Q` is joined to every vertex `y` reachable from it by open bonds inside a finite
set `Q` by an open path inside `Q` with fewer than `|Q|` steps. -/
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

/-- **A large drop near the boundary**, when the initial vertices of the cut edges are joined to
`x₀` by open bonds inside `Q`: then some bond has `L ≤ 2 N |Q| P |u(x) - u(y)|`. -/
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
