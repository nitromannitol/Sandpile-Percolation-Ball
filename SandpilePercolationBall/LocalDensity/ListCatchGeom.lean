import SandpilePercolationBall.LocalDensity.ListCatchScale
import SandpilePercolationBall.LocalDensity.ListCatchCount

/-!
# Geometry of the lists

The centres `o + p_t e₁` of a list are distinct, at the distances of their positions, and lie in
`Q_{D²/4}` to the right of the start `o`. Sites of the ball `B_{R ρ}(R X₀)` lie in the cube
`Q_{⌈(|X₀| + ρ) R⌉}(0)`. By the pigeonhole principle, some translate of the list hits at least
`α N / (2 τ)` sites of a set of at least `α R^d / 2` sites of that ball (`exists_listHits`).

## Main statements

* `listCentre_injOn`: distinct indices give distinct centres.
* `exists_listHits`: the pigeonhole principle for the lists.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-- The constant `τ = (2 (|X₀| + ρ + 1) + 3)^d`: there are at most `τ R^d` translations of the
lists. -/
noncomputable def listTransConst (Θ : ListData d) : ℝ := (2 * (‖Θ.X₀‖ + Θ.ρ + 1) + 3) ^ d

/-- The point `q e₁` of the first axis. -/
theorem axisPoint_eq_single (hd : 0 < d) (q : ℤ) :
    (axisPoint q : Site d) = Pi.single (⟨0, hd⟩ : Fin d) q := by
  funext i
  simp only [axisPoint, Pi.single_apply, Fin.ext_iff]

/-- The difference of two points of the first axis. -/
private theorem axisPoint_sub_axisPoint_eq (p q : ℤ) :
    (axisPoint p : Site d) - axisPoint q = axisPoint (p - q) := by
  funext i
  by_cases h : (i : ℕ) = 0 <;> simp [axisPoint, h]

/-- The Euclidean norm of a point of the first axis is the absolute value of its coordinate. -/
private theorem norm_toEuclidean_axisPoint (hd : 0 < d) (q : ℤ) :
    ‖toEuclidean (axisPoint q : Site d)‖ = |(q : ℝ)| := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp [axisPoint, Real.sqrt_sq_eq_abs]
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [axisPoint, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The distance between two centres of a list is the distance between their positions. -/
theorem dist_listCentre (hd : 0 < d) (Γ : ListEnv d) (Θ : ListData d) (n : ℕ) (o : Site d)
    (t t' : ℕ) :
    dist (toEuclidean (listCentre Γ Θ n o t)) (toEuclidean (listCentre Γ Θ n o t')) =
      |((listPosAt Γ Θ n t - listPosAt Γ Θ n t' : ℤ) : ℝ)| := by
  rw [dist_eq_norm, ← toEuclidean_sub]
  simp only [listCentre, add_sub_add_left_eq_sub, axisPoint_sub_axisPoint_eq]
  exact norm_toEuclidean_axisPoint hd _

/-- Distinct indices `t < N` give distinct centres. -/
theorem listCentre_injOn (hd : 0 < d) {Γ : ListEnv d} {Θ : ListData d} (hK : 1 ≤ Γ.K)
    (hΘ : Θ.IsValid Γ) (n : ℕ) (o : Site d) :
    Set.InjOn (listCentre Γ Θ n o) (Set.Iio (listN Θ n)) := by
  have hb : 1 ≤ Γ.K * Θ.m := by simpa using Nat.mul_le_mul hK hΘ.one_le_m
  have hcard := card_listPositionsOf hb hΘ.largeBase (scale d n)
  rw [listPositionsOf_eq_image] at hcard
  have hinj : Set.InjOn (listPosAt Γ Θ n) ↑(range (listN Θ n)) :=
    card_image_iff.1 (hcard.trans (card_range _).symm)
  intro a ha b hb' h
  have h1 : axisPoint (listPosAt Γ Θ n a) = (axisPoint (listPosAt Γ Θ n b) : Site d) :=
    add_left_cancel h
  have h2 := congrFun h1 (⟨0, hd⟩ : Fin d)
  simp only [axisPoint, ↓reduceIte] at h2
  exact hinj (by simpa using ha) (by simpa using hb') h2

/-- At a large scale, the positions `p_t`, `t < N`, satisfy `0 ≤ p_t` and `4 p_t ≤ D²`. -/
theorem listPosAt_bounds {Γ : ListEnv d} {Θ : ListData d} (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ)
    {n : ℕ} (hs : ListScaleGood Θ n) {t : ℕ} (ht : t < listN Θ n) :
    0 ≤ listPosAt Γ Θ n t ∧ 4 * listPosAt Γ Θ n t ≤ (listD Θ n : ℤ) ^ 2 := by
  have hb : 1 ≤ Γ.K * Θ.m := by simpa using Nat.mul_le_mul hK hΘ.one_le_m
  refine listPositionsOf_fit hb hΘ.largeBase hs.large (listPosAt Γ Θ n t) ?_
  rw [listPositionsOf_eq_image]
  exact mem_image_of_mem _ (mem_range.2 ht)

/-- A site of `Q_N(x)` is within Euclidean distance `d N` of `x`. -/
theorem norm_toEuclidean_sub_le_of_mem_siteCubeAt {x y : Site d} {N : ℕ}
    (h : y ∈ siteCubeAt x N) : ‖toEuclidean y - toEuclidean x‖ ≤ d * N := by
  rw [← toEuclidean_sub]
  exact norm_toLp_le_of_forall_abs_le (Nat.cast_nonneg N) fun i => by
    have := mem_siteCubeAt.1 h i
    simpa [toEuclidean, ← Int.cast_abs] using (by exact_mod_cast this : |((y i - x i : ℤ) : ℝ)| ≤ N)

/-- The coordinates of a site of the ball `B_{R ρ}(R X₀)` are at most `(|X₀| + ρ) R`. -/
private theorem abs_coord_le_of_dist_le {X₀ : Space d} {R ρ : ℝ} (hR : 0 ≤ R) {z : Site d}
    (h : dist (toEuclidean z) (R • X₀) ≤ R * ρ) (i : Fin d) :
    |(z i : ℝ)| ≤ (‖X₀‖ + ρ) * R := by
  have h1 : |(z i : ℝ)| ≤ ‖toEuclidean z‖ := by
    simpa using PiLp.norm_apply_le (toEuclidean z) i
  have h2 : ‖toEuclidean z‖ ≤ ‖R • X₀‖ + dist (toEuclidean z) (R • X₀) := by
    rw [dist_eq_norm]
    exact norm_le_norm_add_norm_sub' _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR] at h2
  linarith

/-- A site of the ball `B_{R ρ}(R X₀)` lies in the cube `Q_{⌈(|X₀| + ρ) R⌉}(0)`. -/
theorem mem_siteCubeAt_of_dist_le {X₀ : Space d} {R ρ : ℝ} (hR : 0 ≤ R) {z : Site d}
    (h : dist (toEuclidean z) (R • X₀) ≤ R * ρ) : z ∈ siteCubeAt 0 ⌈(‖X₀‖ + ρ) * R⌉₊ := by
  refine mem_siteCubeAt.2 fun i => ?_
  have := (abs_coord_le_of_dist_le hR h i).trans (Nat.le_ceil _)
  simp only [Pi.zero_apply, sub_zero]
  exact_mod_cast this

/-- **Pigeonhole for the lists.** At a large scale, if `F` has at least `α R^d / 2` sites, all in
the ball `B_{R ρ}(R X₀)`, then some translation `o` of the lists has a set `S` of indices
`t < N`, of size at least `α N / (2 τ)`, whose centres `o + p_t e₁` lie in `F`. -/
theorem exists_listHits (hd : 0 < d) {Γ : ListEnv d} {Θ : ListData d} (hK : 1 ≤ Γ.K)
    (hΘ : Θ.IsValid Γ) {α : ℝ} {n : ℕ} (hs : ListScaleGood Θ n)
    {F : Finset (Site d)} (hF : α / 2 * scale d n ^ d ≤ F.card)
    (hFball : ∀ z ∈ F, dist (toEuclidean z) (scale d n • Θ.X₀) ≤ scale d n * Θ.ρ) :
    ∃ o ∈ listTranslations Θ n, ∃ S : Finset (Fin (listN Θ n)),
      (∀ t ∈ S, listCentre Γ Θ n o t ∈ F) ∧ α / (2 * listTransConst Θ) * listN Θ n ≤ S.card := by
  classical
  have hb : 1 ≤ Γ.K * Θ.m := by simpa using Nat.mul_le_mul hK hΘ.one_le_m
  have hR1 : 1 ≤ scale d n := hs.one_le
  have hR0 : 0 ≤ scale d n := by linarith
  have hRd : 0 < scale d n ^ d := by positivity
  have hρ := hΘ.ρ_pos
  have hDR : (listD Θ n : ℝ) ^ 2 ≤ scale d n := by
    have h1 := hs.sq_le
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hmin : min Θ.δ 1 * scale d n ≤ scale d n :=
      mul_le_of_le_one_left hR0 (min_le_right _ _)
    have hD0 : 0 ≤ (listD Θ n : ℝ) ^ 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hd1) hD0]
  have hhit : ∀ x ∈ F, ∀ p ∈ listPositionsOf (scale d n) Θ.s₀ (Γ.K * Θ.m),
      x - Pi.single (⟨0, hd⟩ : Fin d) p ∈ listTranslations Θ n := by
    intro x hx p hp
    obtain ⟨hp0, hp4⟩ := listPositionsOf_fit hb hΘ.largeBase hs.large p hp
    have hpR : (p : ℝ) ≤ scale d n := by
      have h4 : (4 : ℝ) * p ≤ (listD Θ n : ℝ) ^ 2 := by exact_mod_cast hp4
      have : (0 : ℝ) ≤ p := by exact_mod_cast hp0
      linarith
    unfold listTranslations
    refine mem_siteCubeAt.2 fun i => ?_
    have hxi := abs_coord_le_of_dist_le hR0 (hFball x hx) i
    have hpi : |(((Pi.single (⟨0, hd⟩ : Fin d) p : Site d) i : ℤ) : ℝ)| ≤ scale d n := by
      by_cases hi : i = ⟨0, hd⟩
      · simp only [hi, Pi.single_eq_same]
        rw [abs_of_nonneg (by exact_mod_cast hp0)]
        exact hpR
      · simp only [Pi.single_eq_of_ne hi, Int.cast_zero, abs_zero]
        exact hR0
    have key : |(((x - Pi.single (⟨0, hd⟩ : Fin d) p : Site d) i : ℤ) : ℝ)| ≤
        (⌈(‖Θ.X₀‖ + Θ.ρ + 1) * scale d n⌉₊ : ℝ) := by
      calc _ ≤ |(x i : ℝ)| + |(((Pi.single (⟨0, hd⟩ : Fin d) p : Site d) i : ℤ) : ℝ)| := by
            simpa using abs_sub (x i : ℝ) ((Pi.single (⟨0, hd⟩ : Fin d) p : Site d) i : ℝ)
        _ ≤ (‖Θ.X₀‖ + Θ.ρ + 1) * scale d n := by linarith
        _ ≤ _ := Nat.le_ceil _
    simp only [Pi.zero_apply, sub_zero]
    exact_mod_cast key
  have hTne : (listTranslations Θ n).Nonempty := ⟨0, self_mem_siteCubeAt _ _⟩
  obtain ⟨o, ho, hmain⟩ := exists_translate_listPositionsOf_hits hd hb hΘ.largeBase
    (scale d n) (F := F) (T := listTranslations Θ n) (a := ⌈α / 2 * scale d n ^ d⌉₊)
    (τ := (listTranslations Θ n).card) (Nat.ceil_le.2 hF) le_rfl hhit hTne
  refine ⟨o, ho, univ.filter fun t : Fin (listN Θ n) => listCentre Γ Θ n o t ∈ F,
    fun t ht => (mem_filter.1 ht).2, ?_⟩
  set S := univ.filter fun t : Fin (listN Θ n) => listCentre Γ Θ n o t ∈ F with hS
  have hH : (F.filter fun x => x - o ∈ axisSites hd
      (listPositionsOf (scale d n) Θ.s₀ (Γ.K * Θ.m))).card ≤ S.card := by
    refine (card_le_card (t := S.image fun t : Fin (listN Θ n) => listCentre Γ Θ n o t)
      ?_).trans card_image_le
    intro x hx
    obtain ⟨hxF, hxo⟩ := mem_filter.1 hx
    obtain ⟨p, hp, hpx⟩ := mem_axisSites.1 hxo
    rw [listPositionsOf_eq_image, mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    have e : (axisPoint (listPosAt Γ Θ n t) : Site d) = x - o := by
      rw [axisPoint_eq_single hd]
      exact hpx
    have hx' : listCentre Γ Θ n o t = x := by
      unfold listCentre
      rw [e]
      abel
    refine mem_image.2 ⟨⟨t, mem_range.1 ht⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · change listCentre Γ Θ n o t ∈ F
      rw [hx']
      exact hxF
    · exact hx'
  have h1 : α / 2 * scale d n ^ d * (listN Θ n : ℝ) ≤
      ((listTranslations Θ n).card : ℝ) * (F.filter fun x => x - o ∈ axisSites hd
        (listPositionsOf (scale d n) Θ.s₀ (Γ.K * Θ.m))).card := by
    calc _ ≤ (⌈α / 2 * scale d n ^ d⌉₊ : ℝ) * (listN Θ n : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast hmain
  have hT := card_listTranslations_le hρ (rfl : scale d n = scale d n) hs.one_le
  have hτ : listTransConst Θ = (2 * (‖Θ.X₀‖ + Θ.ρ + 1) + 3) ^ d := rfl
  have hτpos : 0 < listTransConst Θ := by
    rw [hτ]
    positivity
  have h2 : ((listTranslations Θ n).card : ℝ) * (F.filter fun x => x - o ∈ axisSites hd
        (listPositionsOf (scale d n) Θ.s₀ (Γ.K * Θ.m))).card ≤
      listTransConst Θ * scale d n ^ d * S.card :=
    mul_le_mul (hτ ▸ hT) (by exact_mod_cast hH) (Nat.cast_nonneg _) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hRd
  linarith

end SandpileBall
