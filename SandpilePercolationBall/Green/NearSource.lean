import SandpilePercolationBall.Green.Asymptotics
import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Percolation.Uniqueness

/-!
# The Green function near its pole

Let `g` be the Green function of the infinite cluster `V` normalized at infinity by `Γ`, and
suppose that it satisfies `(dg)` beyond the thresholds `T` (`HasGreenAsymptotics`). Then
`|g(x, y)| ≤ C' (1 + T(y))^d` for all sites `x` of `V` in the threshold ball `|x - y| ≤ T(y)`,
with `C'` depending only on `d`, `a` and the constant `C` of `(dg)`. In particular the value
`g(y, y)` at the pole is bounded by a polynomial in the threshold.

The proof follows a simple open path from `x` until it first leaves the ball
`B = {z : |z - y| ≤ T(y)}`. The part of the path inside the ball visits distinct sites of `B`, so
the first exit happens after at most `|B| ≤ (2 T(y) + 3)^d` steps. Along each open bond `g(·, y)`
changes by at most one (`IsNormalizedGreenFunction.abs_sub_le_one`), so `g(x, y)` differs from
the value at the exit site `z` by at most `(2 T(y) + 3)^d`. The exit site satisfies
`T(y) < |z - y| ≤ T(y) + 1`, so `(dg)` applies at `z` and bounds `|g(z, y)|` by
`|Γ(|z - y|)| + |C|`, which is bounded for `d ≥ 3` and of order `log (1 + T(y))` for `d = 2`.
Following a path from every `x` of the ball avoids the maximum and minimum principles.

## Main statements

* `IsNormalizedGreenFunction.exists_abs_sub_le_pow`: for `x ∈ V` with `|x - y| ≤ R` there is
  `z ∈ V` with `R < |z - y| ≤ R + 1` and `|g(x, y) - g(z, y)| ≤ (2R + 3)^d`.
* `exists_abs_le_of_hasGreenAsymptotics`: the bound `|g(x, y)| ≤ C' (1 + T(y))^d` in the threshold
  ball.
-/

open Filter Topology Real

namespace SandpileBall

variable {d : ℕ}

/-! ### Lattice geometry -/

/-- Distinct sites are at Euclidean distance at least one. -/
lemma one_le_dist_toEuclidean {x y : Site d} (h : x ≠ y) :
    1 ≤ dist (toEuclidean x) (toEuclidean y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h₁ : (1 : ℤ) ≤ |x i - y i| := Int.one_le_abs (sub_ne_zero.2 hi)
  have h₂ : (1 : ℝ) ≤ |(x i : ℝ) - y i| := by exact_mod_cast h₁
  exact h₂.trans (abs_sub_apply_le_dist x y i)

/-- The point of `ℝ^d` of the unit vector `eᵢ` has norm one. -/
lemma norm_toEuclidean_unitVec (i : Fin d) : ‖toEuclidean (unitVec i)‖ = 1 := by
  have h : toEuclidean (unitVec i) = EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [toEuclidean_apply, unitVec, PiLp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [h]
  simp

/-- Sites joined by an open bond are at Euclidean distance one. -/
lemma dist_toEuclidean_eq_one_of_openAdj {ω : Config d} {x z : Site d} (h : OpenAdj ω x z) :
    dist (toEuclidean x) (toEuclidean z) = 1 := by
  obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · rw [dist_comm, dist_eq_norm, ← toEuclidean_sub, add_sub_cancel_left,
      norm_toEuclidean_unitVec]
  · rw [dist_eq_norm, ← toEuclidean_sub, add_sub_cancel_left, norm_toEuclidean_unitVec]

/-- The ball of radius `R ≥ 0` about a site contains at most `(2R + 3)^d` sites. -/
lemma ncard_setOf_dist_le_le (y : Site d) {R : ℝ} (hR : 0 ≤ R) :
    (({x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ R}.ncard : ℕ) : ℝ) ≤
      (2 * R + 3) ^ d := by
  set N := ⌈R⌉₊
  have hsub : {x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ R} ⊆
      (fun k => k + y) '' (indexBox (d := d) (N : ℤ) : Set (Site d)) := by
    intro x hx
    refine ⟨x - y, mem_indexBox.2 fun i => ?_, sub_add_cancel x y⟩
    have h₁ := abs_sub_apply_le_dist x y i
    have h₂ : |((x i - y i : ℤ) : ℝ)| ≤ N := by
      push_cast
      exact (h₁.trans hx.out).trans (Nat.le_ceil R)
    have h₃ : |x i - y i| ≤ (N : ℤ) := by exact_mod_cast h₂
    simpa using h₃
  have hcard : {x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ R}.ncard ≤
      (2 * N + 1) ^ d :=
    calc _ ≤ ((fun k => k + y) '' (indexBox (d := d) (N : ℤ) : Set (Site d))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (indexBox (d := d) (N : ℤ) : Set (Site d)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = (2 * N + 1) ^ d := by rw [Set.ncard_coe_finset, card_indexBox]
  have hN' : (N : ℝ) < R + 1 := Nat.ceil_lt_add_one hR
  calc (({x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ R}.ncard : ℕ) : ℝ)
      ≤ (((2 * N + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (2 * (N : ℝ) + 1) ^ d := by push_cast; ring
    _ ≤ (2 * R + 3) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d

/-! ### Open paths leaving a finite set -/

/-- Every site of a walk in the open graph of `Q` starting in `Q` lies in `Q`. -/
lemma mem_of_mem_support_openGraphIn {ω : Config d} {Q : Set (Site d)} {u v : Site d}
    (p : (openGraphIn ω Q).Walk u v) (hu : u ∈ Q) : ∀ z ∈ p.support, z ∈ Q := by
  induction p with
  | nil => simpa using hu
  | cons h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih h.2.2 z hz

/-- A site of the infinite cluster in a finite set `Q` is joined to a site `z ∉ Q` by an open
walk with at most `|Q|` steps, whose last bond `w ∼ z` starts at a site `w ∈ Q`. The walk is a
simple path inside `Q` followed by one bond. -/
lemma exists_walk_length_le_ncard {ω : Config d} {Q : Set (Site d)} (hQ : Q.Finite)
    {x : Site d} (hx : x ∈ infiniteCluster ω) (hxQ : x ∈ Q) :
    ∃ w ∈ Q, ∃ z ∉ Q, OpenAdj ω w z ∧
      ∃ p : (openGraph ω).Walk x z, p.length ≤ Q.ncard := by
  classical
  obtain ⟨u, hu, huQ⟩ := (Set.Infinite.sdiff hx hQ).nonempty
  obtain ⟨w, hwQ, ⟨q⟩, z, hzQ, hwz⟩ := exists_exit_of_reachable hxQ huQ hu
  have hpath := q.bypass_isPath
  have hlen : q.bypass.length + 1 ≤ Q.ncard := by
    rw [← SimpleGraph.Walk.length_support, ← List.toFinset_card_of_nodup hpath.support_nodup,
      Set.ncard_eq_toFinset_card Q hQ]
    exact Finset.card_le_card fun v hv =>
      hQ.mem_toFinset.2 (mem_of_mem_support_openGraphIn _ hxQ v (List.mem_toFinset.1 hv))
  refine ⟨w, hwQ, z, hzQ, hwz,
    (q.bypass.mapLe (openGraphIn_le_openGraph ω Q)).concat
      (show (openGraph ω).Adj w z from hwz), ?_⟩
  rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_mapLe]
  exact hlen

/-- A function changing by at most one along the open bonds at sites of the infinite cluster
changes by at most the length of an open walk from a site of the infinite cluster. -/
lemma abs_sub_le_length {ω : Config d} {f : Site d → ℝ}
    (hf : ∀ u ∈ infiniteCluster ω, ∀ v, OpenAdj ω u v → |f u - f v| ≤ 1) {u v : Site d}
    (p : (openGraph ω).Walk u v) (hu : u ∈ infiniteCluster ω) : |f u - f v| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have h₁ := hf u hu w h
    have h₂ := ih (mem_infiniteCluster_of_openAdj hu h)
    calc |f u - f v| ≤ |f u - f w| + |f w - f v| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

/-! ### The bound near the pole -/

/-- For a site `x` of the infinite cluster within distance `R` of the pole `y`, there is a site
`z` of the infinite cluster with `R < |z - y| ≤ R + 1` and `|g(x, y) - g(z, y)| ≤ (2R + 3)^d`:
follow a simple open path from `x` until it first leaves the ball of radius `R`. -/
theorem IsNormalizedGreenFunction.exists_abs_sub_le_pow (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {ω : Config d} {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g)
    {x y : Site d} (hy : y ∈ infiniteCluster ω) (hx : x ∈ infiniteCluster ω) {R : ℝ}
    (hxR : dist (toEuclidean x) (toEuclidean y) ≤ R) :
    ∃ z ∈ infiniteCluster ω, z ≠ y ∧ R < dist (toEuclidean z) (toEuclidean y) ∧
      dist (toEuclidean z) (toEuclidean y) ≤ R + 1 ∧ |g x y - g z y| ≤ (2 * R + 3) ^ d := by
  have hR : 0 ≤ R := dist_nonneg.trans hxR
  obtain ⟨w, hwQ, z, hzQ, hwz, p, hp⟩ :=
    exists_walk_length_le_ncard (finite_setOf_dist_le y R) hx hxR
  have hzV : z ∈ infiniteCluster ω :=
    mem_of_reachable_of_closed (fun _ hu _ huv => mem_infiniteCluster_of_openAdj hu huv) hx
      p.reachable
  have hRz : R < dist (toEuclidean z) (toEuclidean y) := not_le.1 hzQ
  refine ⟨z, hzV, ?_, hRz, ?_, ?_⟩
  · rintro rfl
    rw [dist_self] at hRz
    linarith
  · calc dist (toEuclidean z) (toEuclidean y)
        ≤ dist (toEuclidean z) (toEuclidean w) + dist (toEuclidean w) (toEuclidean y) :=
          dist_triangle _ _ _
      _ ≤ R + 1 := by
          rw [dist_comm, dist_toEuclidean_eq_one_of_openAdj hwz]
          linarith [hwQ.out]
  · have hwalk := abs_sub_le_length (f := fun u => g u y)
      (fun u hu v huv => hg.abs_sub_le_one hd ha hy hu huv) p hx
    have hcard := ncard_setOf_dist_le_le y hR
    have hp' : (p.length : ℝ) ≤
        (({z : Site d | dist (toEuclidean z) (toEuclidean y) ≤ R}.ncard : ℕ) : ℝ) := by
      exact_mod_cast hp
    linarith

/-- In dimension `d ≥ 2`, `|Γ(r)| ≤ K r` for `r ≥ 1`, with
`K = |1 / (2π a)| + |1 / (d (d - 2) ω_d a)|`. -/
lemma abs_fundamentalSolution_le (hd : 2 ≤ d) (a : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    |fundamentalSolution d a r| ≤
      (|1 / (2 * π * a)| + |1 / (d * (d - 2) * unitBallVolume d * a)|) * r := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hK₁ := abs_nonneg (1 / (2 * π * a))
  have hK₂ := abs_nonneg (1 / (d * (d - 2) * unitBallVolume d * a))
  rcases hd.eq_or_lt with rfl | hd₃
  · have hlog : log r ≤ r := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    simp only [fundamentalSolution, ↓reduceIte]
    rw [neg_div, abs_neg, div_eq_mul_one_div, abs_mul, abs_of_nonneg (log_nonneg hr)]
    have h₁ : log r * |1 / (2 * π * a)| ≤ r * |1 / (2 * π * a)| :=
      mul_le_mul_of_nonneg_right hlog hK₁
    have h₂ := mul_nonneg hK₂ hr₀
    linarith
  · have hd₂ : d ≠ 2 := by omega
    have hexp : (2 : ℝ) - d ≤ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd₃
      linarith
    have hpow : r ^ ((2 : ℝ) - d) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hr hexp
    simp only [fundamentalSolution, hd₂, ↓reduceIte]
    rw [div_eq_mul_one_div, abs_mul, abs_of_nonneg (rpow_nonneg hr₀ _)]
    have h₁ : r ^ ((2 : ℝ) - d) * |1 / (d * (d - 2) * unitBallVolume d * a)| ≤
        |1 / (d * (d - 2) * unitBallVolume d * a)| := mul_le_of_le_one_left hK₂ hpow
    have h₂ : |1 / (d * (d - 2) * unitBallVolume d * a)| ≤
        |1 / (d * (d - 2) * unitBallVolume d * a)| * r := le_mul_of_one_le_right hK₂ hr
    have h₃ := mul_nonneg hK₁ hr₀
    linarith

/-- Scalar core of `exists_abs_le_of_hasGreenAsymptotics`: with `t ≥ 0`, `1 ≤ d`, `K ≥ 0`,
`r ≤ t + 1` and `|G| ≤ (2t + 3)^d + |C| + K r`, we have `|G| ≤ (3^d + K + |C|) (1 + t)^d`. -/
private lemma near_source_aux {G C K r t : ℝ} (hd : 1 ≤ d) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hr : r ≤ t + 1) (hG : |G| ≤ (2 * t + 3) ^ d + |C| + K * r) :
    |G| ≤ (3 ^ d + K + |C|) * (1 + t) ^ d := by
  have h₁ : (1 : ℝ) ≤ 1 + t := by linarith
  have h₂ : (2 * t + 3) ^ d ≤ 3 ^ d * (1 + t) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h₃ : 1 + t ≤ (1 + t) ^ d := le_self_pow₀ h₁ (by omega)
  have h₄ : K * r ≤ K * (1 + t) ^ d :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have h₅ : |C| ≤ |C| * (1 + t) ^ d := le_mul_of_one_le_right (abs_nonneg C) (one_le_pow₀ h₁)
  linarith

/-- **The Green function near its pole.** In dimension `d ≥ 2` with `a > 0`, there is `C'`
depending only on `d`, `a` and `C` such that the following holds. If `g` is the normalized Green
function of the infinite cluster and satisfies `(dg)` with constant `C` beyond the thresholds
`T`, then `|g(x, y)| ≤ C' (1 + T(y))^d` for all `x, y` in the infinite cluster with
`|x - y| ≤ T(y)`. In particular `|g(y, y)| ≤ C' (1 + T(y))^d` when `T(y) ≥ 0`. -/
theorem exists_abs_le_of_hasGreenAsymptotics (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a C ω g T →
      ∀ y ∈ infiniteCluster ω, ∀ x ∈ infiniteCluster ω,
        dist (toEuclidean x) (toEuclidean y) ≤ T y → |g x y| ≤ C' * (1 + T y) ^ d := by
  set K := |1 / (2 * π * a)| + |1 / (d * (d - 2) * unitBallVolume d * a)|
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨3 ^ d + K + |C|, by positivity, fun ω g T hg h y hy x hx hxy => ?_⟩
  obtain ⟨z, hzV, hzy, hTz, hzT, hxz⟩ := hg.exists_abs_sub_le_pow hd ha hy hx hxy
  set r := dist (toEuclidean z) (toEuclidean y)
  have hr₁ : 1 ≤ r := one_le_dist_toEuclidean hzy
  have hasym := h y hy z hzV hzy hTz.le
  have hrem : C * r ^ (2 - (d : ℝ) - 1 / 2) ≤ |C| := by
    have hexp : 2 - (d : ℝ) - 1 / 2 ≤ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hpow₀ : 0 ≤ r ^ (2 - (d : ℝ) - 1 / 2) := rpow_nonneg (zero_le_one.trans hr₁) _
    have hpow₁ : r ^ (2 - (d : ℝ) - 1 / 2) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hr₁ hexp
    calc C * r ^ (2 - (d : ℝ) - 1 / 2) ≤ |C| * r ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hpow₀
      _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) hpow₁
  have hΓ := abs_fundamentalSolution_le hd a hr₁
  have hG : |g x y| ≤ (2 * T y + 3) ^ d + |C| + K * r := by
    have e : g x y = (g x y - g z y) + (g z y - fundamentalSolution d a r) +
        fundamentalSolution d a r := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (g x y - g z y) (g z y - fundamentalSolution d a r)
    linarith
  exact near_source_aux (by omega) (dist_nonneg.trans hxy) hK₀ hzT hG

end SandpileBall
