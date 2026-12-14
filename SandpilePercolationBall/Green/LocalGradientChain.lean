import SandpilePercolationBall.Green.NearSource
import SandpilePercolationBall.Percolation.ConnectivityThreshold

/-!
# Oscillation from bounded drops and local connectivity

Let `u` change by at most `M` across each open bond of a ball, and let `connThreshold` be at most
`P ≥ 1` there. Then the oscillation of `u` over the vertices of the infinite cluster in a smaller
ball of radius `ρ ≥ P` is at most `C_d P^{d - 1} ρ M` (`abs_sub_le_of_forall_connThreshold_le`).

The proof cuts the segment from `x` to `y` into pieces of length at most `P`, takes a vertex of
the infinite cluster near each point of the subdivision, and joins consecutive ones by an open
path in a ball of radius of order `P`.
-/

open Filter

namespace SandpileBall

variable {d : ℕ}

/-! ### Drops along open paths -/

/-- If a function changes by at most `M` across each open bond with both endpoints in `Q`, then it
changes by at most `M` times the length along each walk of open bonds of `Q`. -/
theorem abs_sub_le_length_mul_of_walk {ω : Config d} {Q : Set (Site d)} {u : Site d → ℝ} {M : ℝ}
    (hu : ∀ x y, OpenAdj ω x y → x ∈ Q → y ∈ Q → |u x - u y| ≤ M) {x y : Site d}
    (p : (openGraphIn ω Q).Walk x y) : |u x - u y| ≤ p.length * M := by
  induction p with
  | nil => simp
  | @cons x w y h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have h₁ := hu x w h.1 h.2.1 h.2.2
    calc |u x - u y| ≤ |u x - u w| + |u w - u y| := abs_sub_le _ _ _
      _ ≤ M + p.length * M := add_le_add h₁ ih
      _ = (p.length + 1) * M := by ring

/-- **Drops along open paths in a ball.** Let `Q` be a set of sites within distance `R ≥ 0` of a
site `w`, and let `u` change by at most `M ≥ 0` across each open bond with both endpoints in `Q`.
If `x ∈ Q` is joined to `y` by an open path in `Q`, then `|u x - u y| ≤ (2R + 3)^d M`: a simple
path visits at most `(2R + 3)^d` sites. -/
theorem abs_sub_le_of_reachable_openGraphIn {ω : Config d} {Q : Set (Site d)} {w : Site d}
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hQ : ∀ z ∈ Q, dist (toEuclidean z) (toEuclidean w) ≤ R) {u : Site d → ℝ}
    (hu : ∀ x y, OpenAdj ω x y → x ∈ Q → y ∈ Q → |u x - u y| ≤ M) {x y : Site d}
    (hx : x ∈ Q) (hxy : (openGraphIn ω Q).Reachable x y) :
    |u x - u y| ≤ (2 * R + 3) ^ d * M := by
  classical
  obtain ⟨q⟩ := hxy
  have hpath := q.bypass_isPath
  set S := {z : Site d | dist (toEuclidean z) (toEuclidean w) ≤ R} with hSdef
  have hS : S.Finite := finite_setOf_dist_le w R
  have hlen : q.bypass.length + 1 ≤ S.ncard := by
    rw [← SimpleGraph.Walk.length_support, ← List.toFinset_card_of_nodup hpath.support_nodup,
      Set.ncard_eq_toFinset_card S hS]
    exact Finset.card_le_card fun v hv =>
      hS.mem_toFinset.2 (hQ v (mem_of_mem_support_openGraphIn _ hx v (List.mem_toFinset.1 hv)))
  have hcard := ncard_setOf_dist_le_le w hR
  have hlen' : (q.bypass.length : ℝ) ≤ (2 * R + 3) ^ d := by
    have h₁ : ((q.bypass.length + 1 : ℕ) : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hlen
    push_cast at h₁
    linarith
  exact (abs_sub_le_length_mul_of_walk hu q.bypass).trans (mul_le_mul_of_nonneg_right hlen' hM)

/-- **Drops between nearby vertices of the infinite cluster.** Let `connThreshold ω w ≤ s`, and let
`u` change by at most `M` across each open bond within distance `3 √d s` of `w`. Then
`|u x - u y| ≤ (6 √d s + 3)^d M` for all `x, y` of the infinite cluster within distance `s` of
`w`. -/
theorem abs_sub_le_of_connThreshold_le (hd : 1 ≤ d) {ω : Config d} {w : Site d}
    (hfin : ∀ᶠ N in atTop, IsPreGoodCube ω w N) {s M : ℝ} (hs : (connThreshold ω w : ℝ) ≤ s)
    (hM : 0 ≤ M) {u : Site d → ℝ}
    (hu : ∀ x y, OpenAdj ω x y → dist (toEuclidean x) (toEuclidean w) ≤ 3 * Real.sqrt d * s →
      dist (toEuclidean y) (toEuclidean w) ≤ 3 * Real.sqrt d * s → |u x - u y| ≤ M)
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxs : dist (toEuclidean x) (toEuclidean w) ≤ s)
    (hys : dist (toEuclidean y) (toEuclidean w) ≤ s) :
    |u x - u y| ≤ (6 * Real.sqrt d * s + 3) ^ d * M := by
  have hs₁ : 1 ≤ s := le_trans (by exact_mod_cast one_le_connThreshold ω w) hs
  have hsq : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hR : s ≤ 3 * Real.sqrt d * s := by nlinarith
  have h := abs_sub_le_of_reachable_openGraphIn (w := w) (by positivity) hM (fun z hz => hz)
    (fun a b hab ha hb => hu a b hab ha hb) (hxs.trans hR)
    (reachable_of_dist_le_of_connThreshold_le hfin hs hx hy hxs hys)
  rwa [show 2 * (3 * Real.sqrt d * s) + 3 = 6 * Real.sqrt d * s + 3 by ring] at h

/-! ### Vertices of the infinite cluster near every point -/

/-- **The infinite cluster is dense.** If `connThreshold ω z ≤ P`, there is a vertex of the
infinite cluster within distance `√d (P + 1)` of `z`. -/
theorem exists_mem_infiniteCluster_dist_le (hd : 1 ≤ d) {ω : Config d} {z : Site d}
    (hfin : ∀ᶠ N in atTop, IsPreGoodCube ω z N) {P : ℝ} (hP : (connThreshold ω z : ℝ) ≤ P) :
    ∃ c ∈ infiniteCluster ω, dist (toEuclidean c) (toEuclidean z) ≤ Real.sqrt d * (P + 1) := by
  have hP₀ : 0 ≤ P := le_trans (by positivity) hP
  have hN : connThreshold ω z ≤ ⌈P⌉₊ := by
    have : (connThreshold ω z : ℝ) ≤ ⌈P⌉₊ := hP.trans (Nat.le_ceil P)
    exact_mod_cast this
  have hN₁ : 1 ≤ ⌈P⌉₊ := (one_le_connThreshold ω z).trans hN
  have hgood := forall_isPreGoodCube_of_connThreshold_le hfin hN
  obtain ⟨c, hc⟩ := isPreGoodCube_iff_exists_isCrossingWitness.1 (hgood _ le_rfl)
  refine ⟨c, hc.mem_infiniteCluster hd hN₁ hgood,
    (dist_toEuclidean_le_of_mem_latticeCube hc.1).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hP₀).le (Real.sqrt_nonneg _)

/-- Every point of `ℝ^d` is within distance `√d` of a point of `ℤ^d`. -/
private theorem exists_dist_toEuclidean_le_sqrt (X : Space d) :
    ∃ z : Site d, dist (toEuclidean z) X ≤ Real.sqrt d := by
  refine ⟨fun i => round (X i), ?_⟩
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, dist (toEuclidean (fun i => round (X i)) i) (X i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by
          rw [toEuclidean_apply, Real.dist_eq, abs_sub_comm, sq_le_one_iff_abs_le_one, abs_abs]
          linarith [abs_sub_round (X i)]
    _ = d := by simp

/-! ### The oscillation bound -/

/-- Points of a segment between two points of a closed ball lie in the ball. -/
private theorem dist_add_smul_sub_le {X Y X₀ : Space d} {ρ t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hX : dist X X₀ ≤ ρ) (hY : dist Y X₀ ≤ ρ) : dist (X + t • (Y - X)) X₀ ≤ ρ := by
  rw [dist_eq_norm] at hX hY ⊢
  have e : X + t • (Y - X) - X₀ = (1 - t) • (X - X₀) + t • (Y - X₀) := by module
  rw [e]
  calc ‖(1 - t) • (X - X₀) + t • (Y - X₀)‖ ≤ ‖(1 - t) • (X - X₀)‖ + ‖t • (Y - X₀)‖ :=
        norm_add_le _ _
    _ = (1 - t) * ‖X - X₀‖ + t * ‖Y - X₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht₀]
    _ ≤ (1 - t) * ρ + t * ρ := by gcongr
    _ = ρ := by ring

/-- The arithmetic of the chain: `n ≤ ℓ / P + 2`, `ℓ ≤ 2ρ` and `P ≤ ρ` give
`n K ≤ 4 (ρ / P) K`. -/
private theorem nat_mul_le_of_le_add_two {n ℓ ρ P L : ℝ} (hP : 0 < P) (hρ : P ≤ ρ) (hL : 0 ≤ L)
    (hn : n ≤ ℓ / P + 2) (hℓ : ℓ ≤ 2 * ρ) : n * L ≤ 4 * (ρ / P) * L := by
  have h₁ : 1 ≤ ρ / P := (one_le_div hP).2 hρ
  have h₂ : ℓ / P ≤ 2 * (ρ / P) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hℓ hP.le
  exact mul_le_mul_of_nonneg_right (by linarith) hL

/-- **The oscillation bound.** Let `1 ≤ P ≤ ρ` and `ρ + 24 d P < R`, let `connThreshold` be at most
`P` on the ball `|z - x₀| < R`, and let `u` change by at most `M` across every open bond of this
ball. Then `|u x - u y| ≤ 4 (45 d P)^d (ρ / P) M` for all vertices `x, y` of the infinite cluster
with `|x - x₀|, |y - x₀| ≤ ρ`. -/
theorem abs_sub_le_of_forall_connThreshold_le (hd : 1 ≤ d) {ω : Config d} {u : Site d → ℝ}
    {x₀ : Site d} {ρ R P M : ℝ} (hP : 1 ≤ P) (hρ : P ≤ ρ) (hM : 0 ≤ M)
    (hR : ρ + 24 * d * P < R)
    (hfin : ∀ z : Site d, dist (toEuclidean z) (toEuclidean x₀) < R →
      ∀ᶠ N in atTop, IsPreGoodCube ω z N)
    (hconn : ∀ z : Site d, dist (toEuclidean z) (toEuclidean x₀) < R →
      (connThreshold ω z : ℝ) ≤ P)
    (hdrop : ∀ x y, OpenAdj ω x y → dist (toEuclidean x) (toEuclidean x₀) < R →
      dist (toEuclidean y) (toEuclidean x₀) < R → |u x - u y| ≤ M)
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxρ : dist (toEuclidean x) (toEuclidean x₀) ≤ ρ)
    (hyρ : dist (toEuclidean y) (toEuclidean x₀) ≤ ρ) :
    |u x - u y| ≤ 4 * (45 * d * P) ^ d * (ρ / P) * M := by
  set X := toEuclidean x
  set Y := toEuclidean y
  set X₀ := toEuclidean x₀
  set q := Real.sqrt d with hq
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq₁ : 1 ≤ q := Real.one_le_sqrt.2 hd₁
  have hqq : q * q = d := Real.mul_self_sqrt (by positivity)
  have hqd : q ≤ d := by nlinarith
  have hP₀ : 0 < P := by linarith
  -- the subdivision of the segment
  set ℓ := dist X Y with hℓ
  set n : ℕ := ⌈ℓ / P⌉₊ + 1 with hn
  have hn₀ : (0 : ℝ) < n := by positivity
  set Z : ℕ → Space d := fun k => X + ((k : ℝ) / n) • (Y - X) with hZ
  have hZρ : ∀ k ≤ n, dist (Z k) X₀ ≤ ρ := fun k hk =>
    dist_add_smul_sub_le (by positivity)
      ((div_le_one hn₀).2 (by exact_mod_cast hk)) hxρ hyρ
  have hZstep : ∀ k, dist (Z (k + 1)) (Z k) ≤ P := by
    intro k
    have e : Z (k + 1) - Z k = (1 / (n : ℝ)) • (Y - X) := by
      simp only [hZ, Nat.cast_add, Nat.cast_one]
      module
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
      dist_comm, ← hℓ, one_div_mul_eq_div, div_le_iff₀ hn₀]
    have h₁ : ℓ / P ≤ ⌈ℓ / P⌉₊ := Nat.le_ceil _
    have h₂ : ℓ ≤ P * ⌈ℓ / P⌉₊ := by rwa [div_le_iff₀' hP₀] at h₁
    have h₃ : (n : ℝ) = ⌈ℓ / P⌉₊ + 1 := by rw [hn]; push_cast; ring
    rw [h₃]
    linarith
  -- vertices of the infinite cluster near the points of the subdivision
  have hden : ∀ V : Space d, ∃ c : Site d, dist V X₀ ≤ ρ →
      c ∈ infiniteCluster ω ∧ dist (toEuclidean c) V ≤ 3 * q * P := by
    intro V
    by_cases hV : dist V X₀ ≤ ρ
    · obtain ⟨z, hz⟩ := exists_dist_toEuclidean_le_sqrt V
      have hzR : dist (toEuclidean z) X₀ < R := by
        have := dist_triangle (toEuclidean z) V X₀
        have : q ≤ 24 * d * P := by nlinarith
        linarith
      obtain ⟨c, hc, hcz⟩ := exists_mem_infiniteCluster_dist_le hd (hfin z hzR) (hconn z hzR)
      refine ⟨c, fun _ => ⟨hc, ?_⟩⟩
      have := dist_triangle (toEuclidean c) (toEuclidean z) V
      nlinarith
    · exact ⟨0, fun h => absurd h hV⟩
  choose c hc using hden
  set w : ℕ → Site d := fun k => if k = 0 then x else if k = n then y else c (Z k) with hw
  have hn0 : n ≠ 0 := by omega
  have hw0 : w 0 = x := by simp [hw]
  have hwn : w n = y := by simp [hw, hn0]
  have hZ0 : Z 0 = X := by simp [hZ]
  have hZn : Z n = Y := by
    simp only [hZ, div_self hn₀.ne', one_smul]
    abel
  have hwk : ∀ k ≤ n, w k ∈ infiniteCluster ω ∧ dist (toEuclidean (w k)) (Z k) ≤ 3 * q * P := by
    intro k hk
    have h₀ : 0 ≤ 3 * q * P := by positivity
    by_cases hk0 : k = 0
    · subst hk0
      rw [hw0, hZ0, dist_self]
      exact ⟨hx, h₀⟩
    by_cases hkn : k = n
    · subst hkn
      rw [hwn, hZn, dist_self]
      exact ⟨hy, h₀⟩
    have e : w k = c (Z k) := by simp [hw, hk0, hkn]
    rw [e]
    exact hc _ (hZρ k hk)
  -- one link of the chain
  set L := (45 * d * P) ^ d * M with hL
  have hlink : ∀ k < n, |u (w k) - u (w (k + 1))| ≤ L := by
    intro k hk
    obtain ⟨hwV, hwZ⟩ := hwk k hk.le
    obtain ⟨hwV', hwZ'⟩ := hwk (k + 1) hk
    have hwX₀ : dist (toEuclidean (w k)) X₀ ≤ ρ + 3 * q * P := by
      have := dist_triangle (toEuclidean (w k)) (Z k) X₀
      linarith [hZρ k hk.le]
    have hwR : dist (toEuclidean (w k)) X₀ < R := by nlinarith
    have hs : (connThreshold ω (w k) : ℝ) ≤ 7 * q * P := (hconn _ hwR).trans (by nlinarith)
    have h₁ := abs_sub_le_of_connThreshold_le hd (hfin _ hwR) hs hM
      (fun a b hab ha hb => hdrop a b hab
        (by linarith [dist_triangle (toEuclidean a) (toEuclidean (w k)) X₀,
          show 3 * q * (7 * q * P) = 21 * d * P by rw [← hqq]; ring,
          show 3 * q * P ≤ 3 * d * P by nlinarith])
        (by linarith [dist_triangle (toEuclidean b) (toEuclidean (w k)) X₀,
          show 3 * q * (7 * q * P) = 21 * d * P by rw [← hqq]; ring,
          show 3 * q * P ≤ 3 * d * P by nlinarith]))
      hwV hwV' (by rw [dist_self]; positivity)
      (by
        have := dist_triangle (toEuclidean (w (k + 1))) (Z (k + 1)) (toEuclidean (w k))
        have := dist_triangle (Z (k + 1)) (Z k) (toEuclidean (w k))
        rw [dist_comm (Z k)] at this
        nlinarith [hZstep k])
    refine h₁.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d) hM)
    have : 6 * q * (7 * q * P) = 42 * d * P := by rw [← hqq]; ring
    nlinarith
  -- summing along the chain
  have hL₀ : 0 ≤ L := by positivity
  have htel : ∀ m ≤ n, |u x - u (w m)| ≤ m * L := by
    intro m hm
    induction m with
    | zero => simp [hw0]
    | succ m ih =>
      have h₁ := ih (by omega)
      have h₂ := hlink m (by omega)
      calc |u x - u (w (m + 1))| ≤ |u x - u (w m)| + |u (w m) - u (w (m + 1))| :=
            abs_sub_le _ _ _
        _ ≤ m * L + L := add_le_add h₁ h₂
        _ = ((m + 1 : ℕ) : ℝ) * L := by push_cast; ring
  have h₁ := htel n le_rfl
  rw [hwn] at h₁
  have hnℓ : (n : ℝ) ≤ ℓ / P + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ℓ / P by positivity)
    rw [hn]
    push_cast
    linarith
  have hℓρ : ℓ ≤ 2 * ρ := by
    have := dist_triangle X X₀ Y
    rw [dist_comm X₀ Y] at this
    linarith
  refine h₁.trans ((nat_mul_le_of_le_add_two hP₀ hρ hL₀ hnℓ hℓρ).trans (le_of_eq ?_))
  rw [hL]
  ring

end SandpileBall
