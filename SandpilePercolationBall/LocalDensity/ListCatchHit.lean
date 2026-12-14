import SandpilePercolationBall.LocalDensity.ListCatchGeom
import SandpilePercolationBall.LocalDensity.ListCatchPhase

/-!
# Catching a violation at one scale

Section 7 of the source (S2(a), (c), S3). At a large scale `n`, a violation of Proposition `test`
for a coordinate lift `Φ` lies in the list event of an admissible label, provided the
configuration satisfies the conditions `ListCatchConditions` at the scale `n`: uniqueness of
coordinate lifts (also on all finite modifications), a normalized Green function, regularity at
scale `D` about every translation of the lists, the tangent estimate at interior margin `δ / 2`,
at most `α R^d / 4` bad or marked sites and at most `α R^d / 4` sites in the shell of width `2δ`
in the cube `Q_{⌈(|X₀| + ρ) R⌉}(0)`, and the numeric conditions `ListScaleGood`.

The proof: discarding the bad and marked centres and those in the shell leaves at least
`α R^d / 2` good centres; by the pigeonhole principle some translate `o` of the list hits at least
`c₁ N` of them, `c₁ = α / (2 τ)` with `τ R^d` the number of translations; the hits, with the slope
labels `b_z / (ζ m)`, form a labelled list, and the index `i` comes from `(simul)`.

## Main definitions

* `ListCatchConditions`: the conditions at one scale.

## Main statements

* `exists_mem_listLabels_of_testViolation`: a violation lies in the list event of an admissible
  label.
-/

open MeasureTheory Filter Topology Finset
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

open Classical in
/-- **The conditions at one scale** on the configuration `ω`, for the density `α` of the
violations: uniqueness of coordinate lifts, also on all finite modifications; a normalized Green
function; regularity at scale `D` about every translation; the tangent estimate at interior
margin `δ / 2` for the chosen lift; at most `α R^d / 4` sites of `Q_{⌈(|X₀| + ρ) R⌉}(0)` failing
`E_m` or marked, and at most `α R^d / 4` of them in the shell `R (ρ - 2δ) < |z - R X₀| ≤ R ρ`;
and the numeric conditions. -/
structure ListCatchConditions (Γ : ListEnv d) (Θ : ListData d) (α : ℝ) (n : ℕ) (ω : Config d) :
    Prop where
  unique : CoordinateLiftsUnique ω
  lifts : ∀ (S : Finset (Bond d)) (x : S → Bool), CoordinateLiftsUnique (overwrite ω S x) ∧
    ∃ Ψ : Site d → Space d, IsCoordinateLift (overwrite ω S x) 0 Ψ
  green : ∃ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d Γ.a ω g
  regular : ∀ o ∈ listTranslations Θ n, ω ∈ Γ.Reg (listD Θ n) o
  tangent : ∀ e : Bond d, e.1 ∈ infiniteCluster ω → e.1 + unitVec e.2 ∈ infiniteCluster ω →
    dist (toEuclidean e.1) (scale d n • Θ.X₀) ≤ scale d n * (Θ.ρ - Θ.δ / 2) →
    |bondDiff (tangentSolution ω Θ.X₀ Θ.ρ Θ.P Θ.t (scale d n)) e -
      ⟪scale d n • gradient (paraboloid Γ.κ Θ.X₀ Θ.ρ Θ.P Θ.t) ((scale d n)⁻¹ • toEuclidean e.1),
        chosenLift ω e.1 - chosenLift ω (e.1 + unitVec e.2)⟫| ≤ Θ.Ctan * scale d n ^ (1 - Θ.γ)
  bad : (((siteCubeAt 0 ⌈(‖Θ.X₀‖ + Θ.ρ) * scale d n⌉₊).filter fun z =>
    shiftConfig z ω ∉ Γ.E Θ.m ∨
      IsMarkedSite (listProtectSetup Γ Θ.m) (liftMoment Γ.coord) Θ.s₀ ω z).card : ℝ) ≤
    α / 4 * scale d n ^ d
  shell : (((siteCubeAt 0 ⌈(‖Θ.X₀‖ + Θ.ρ) * scale d n⌉₊).filter fun z : Site d =>
    scale d n * (Θ.ρ - 2 * Θ.δ) < dist (toEuclidean z) (scale d n • Θ.X₀) ∧
      dist (toEuclidean z) (scale d n • Θ.X₀) ≤ scale d n * Θ.ρ).card : ℝ) ≤
    α / 4 * scale d n ^ d
  scale : ListScaleGood Θ n

/-- At a large scale, the centres of a list lie in `Q_{D²}` about its start. -/
theorem listCentre_mem_siteCubeAt {Γ : ListEnv d} {Θ : ListData d} (hK : 1 ≤ Γ.K)
    (hΘ : Θ.IsValid Γ) {n : ℕ} (hs : ListScaleGood Θ n) (o : Site d) {t : ℕ}
    (ht : t < listN Θ n) : listCentre Γ Θ n o t ∈ siteCubeAt o (listD Θ n ^ 2) := by
  obtain ⟨h0, h4⟩ := listPosAt_bounds hK hΘ hs ht
  refine mem_siteCubeAt.2 fun i => ?_
  simp only [listCentre, Pi.add_apply, add_sub_cancel_left, axisPoint]
  split_ifs
  · rw [abs_of_nonneg h0]
    push_cast
    linarith
  · simp

/-- At a large scale, a site of `Q_{D²}(o)` is within Euclidean distance `δ R / 4` of `o`. -/
theorem norm_sub_le_of_mem_siteCubeAt_sq {Θ : ListData d} {n : ℕ} (hs : ListScaleGood Θ n)
    {o y : Site d} (hy : y ∈ siteCubeAt o (listD Θ n ^ 2)) :
    ‖toEuclidean y - toEuclidean o‖ ≤ Θ.δ * scale d n / 4 := by
  have h := norm_toEuclidean_sub_le_of_mem_siteCubeAt hy
  have h2 := hs.sq_le
  have hR : 0 ≤ scale d n := by linarith [hs.one_le]
  have h3 : min Θ.δ 1 * scale d n ≤ Θ.δ * scale d n :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hR
  push_cast at h
  linarith

/-- **A violation lies in the list event of an admissible label.** Let `d ≥ 2`, `a > 0`, `K ≥ 1`,
valid data and `α > 0`. If the conditions `ListCatchConditions` hold at the scale `n` and the
family `Z` violates Proposition `test` for the coordinate lift `Φ`, then some admissible label
with at least `α N / (2 τ)` centres has `ω` in its list event. -/
theorem exists_mem_listLabels_of_testViolation (hd : 2 ≤ d) {Γ : ListEnv d} {Θ : ListData d}
    (ha : 0 < Γ.a) (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ) {α cstar : ℝ} (hα : 0 < α) {n : ℕ}
    {ω : Config d} {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω 0 Φ)
    (hc : ListCatchConditions Γ Θ α n ω)
    (hviol : TestViolation Γ.κ Γ.A Θ.X₀ Θ.ρ Θ.P Θ.t Θ.lam α Θ.ζ Θ.η Θ.C Θ.q Θ.m cstar ω Φ n) :
    ∃ ℓ ∈ listLabels Γ Θ cstar (α / (2 * listTransConst Θ)) n, ω ∈ listGood Γ Θ ℓ n := by
  classical
  have hd0 : 0 < d := by omega
  have hs := hc.scale
  have hR0 : 0 < scale d n := by linarith [hs.one_le]
  have hm1 : (1 : ℝ) ≤ Θ.m := by exact_mod_cast hΘ.one_le_m
  have hζm : 0 < Θ.ζ * Θ.m := mul_pos hΘ.ζ_pos (by linarith)
  have hζ0 : Θ.ζ ≠ 0 := hΘ.ζ_pos.ne'
  have hm0 : (Θ.m : ℝ) ≠ 0 := by positivity
  have hδR : 0 < Θ.δ * scale d n := mul_pos hΘ.δ_pos hR0
  obtain ⟨Z, b, hZcard, hZ⟩ := hviol
  have hZball : ∀ z ∈ Z, dist (toEuclidean z) (scale d n • Θ.X₀) ≤ scale d n * Θ.ρ := by
    intro z hz
    have h := (hZ z hz).2.1
    have : (0 : ℝ) ≤ (torsionRadius d Γ.A : ℝ) * Θ.m := by positivity
    linarith
  /- The good centres: `E_m` holds, unmarked, at interior margin `2δ`. -/
  set F := Z.filter fun z => (shiftConfig z ω ∈ Γ.E Θ.m ∧
    ¬ IsMarkedSite (listProtectSetup Γ Θ.m) (liftMoment Γ.coord) Θ.s₀ ω z) ∧
    dist (toEuclidean z) (scale d n • Θ.X₀) ≤ scale d n * (Θ.ρ - 2 * Θ.δ) with hF
  have hFcard : α / 2 * scale d n ^ d ≤ F.card := by
    set Q := siteCubeAt (0 : Site d) ⌈(‖Θ.X₀‖ + Θ.ρ) * scale d n⌉₊ with hQ
    set Bad := Q.filter fun z => shiftConfig z ω ∉ Γ.E Θ.m ∨
      IsMarkedSite (listProtectSetup Γ Θ.m) (liftMoment Γ.coord) Θ.s₀ ω z with hBad
    set Sh := Q.filter fun z : Site d =>
      scale d n * (Θ.ρ - 2 * Θ.δ) < dist (toEuclidean z) (scale d n • Θ.X₀) ∧
        dist (toEuclidean z) (scale d n • Θ.X₀) ≤ scale d n * Θ.ρ with hSh
    have hbad : (Bad.card : ℝ) ≤ α / 4 * scale d n ^ d := hc.bad
    have hsh : (Sh.card : ℝ) ≤ α / 4 * scale d n ^ d := hc.shell
    have hsub : Z ⊆ F ∪ Bad ∪ Sh := by
      intro z hz
      have hzQ : z ∈ Q := mem_siteCubeAt_of_dist_le hR0.le (hZball z hz)
      by_cases h1 : shiftConfig z ω ∈ Γ.E Θ.m ∧
          ¬ IsMarkedSite (listProtectSetup Γ Θ.m) (liftMoment Γ.coord) Θ.s₀ ω z
      · by_cases h2 : dist (toEuclidean z) (scale d n • Θ.X₀) ≤ scale d n * (Θ.ρ - 2 * Θ.δ)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hz, h1, h2⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hzQ, not_le.1 h2, hZball z hz⟩)
      · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hzQ, ?_⟩))
        tauto
    have h1 : Z.card ≤ F.card + Bad.card + Sh.card := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have h1' : (Z.card : ℝ) ≤ F.card + Bad.card + Sh.card := by exact_mod_cast h1
    linarith
  /- The pigeonhole principle gives a start `o` and the hits `S`. -/
  obtain ⟨o, ho, S, hSF, hScard⟩ := exists_listHits hd0 hK hΘ hs hFcard
    (fun z hz => hZball z (mem_filter.1 hz).1)
  let cen : Fin (listN Θ n) → Site d := fun t => listCentre Γ Θ n o t
  have hinj : Function.Injective cen := fun t t' h =>
    Fin.ext (listCentre_injOn hd0 hK hΘ n o t.2 t'.2 h)
  have hτ : 0 < listTransConst Θ := by
    unfold listTransConst
    apply pow_pos
    linarith [norm_nonneg Θ.X₀, hΘ.ρ_pos]
  have hSne : S.Nonempty := by
    rw [← card_pos]
    have hN1 : (1 : ℝ) ≤ listN Θ n := by exact_mod_cast hs.one_le_N
    have : 0 < α / (2 * listTransConst Θ) * listN Θ n := by positivity
    exact_mod_cast this.trans_le hScard
  have hSZ : ∀ t ∈ S, cen t ∈ Z := fun t ht => (mem_filter.1 (hSF t ht)).1
  /- The integer slope labels. -/
  let kv : Site d → Site d := fun z =>
    if h : ∃ k : Site d, b z = (Θ.ζ * Θ.m) • toEuclidean k then h.choose else 0
  have hkv : ∀ z ∈ Z, b z = (Θ.ζ * Θ.m) • toEuclidean (kv z) := by
    intro z hz
    have h := (hZ z hz).2.2.2.1
    simp only [kv, h, ↓reduceDIte]
    exact h.choose_spec
  have hcoord : ∀ (v : Site d) (l : Fin d), |((v l : ℤ) : ℝ)| ≤ ‖toEuclidean v‖ := fun v l => by
    simpa using PiLp.norm_apply_le (toEuclidean v) l
  have hnormk : ∀ z ∈ Z, ‖toEuclidean (kv z)‖ = ‖b z‖ / (Θ.ζ * Θ.m) := by
    intro z hz
    rw [hkv z hz, norm_smul, Real.norm_eq_abs, abs_of_pos hζm]
    field_simp
  have hsubk : ∀ z ∈ Z, ∀ y ∈ Z,
      ‖toEuclidean (kv z - kv y)‖ = ‖b z - b y‖ / (Θ.ζ * Θ.m) := by
    intro z hz y hy
    rw [hkv z hz, hkv y hy, ← smul_sub, toEuclidean_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hζm]
    field_simp
  let k : Fin (listN Θ n) → Fin d → ℤ := fun t => if t ∈ S then kv (cen t) else 0
  have hx : (o, S, k) ∈ labelledLists d (listTranslations Θ n) (listN Θ n) (listLabelBound Θ n)
      (listPosAt Γ Θ n) (Θ.C / Θ.ζ) Θ.m := by
    refine mem_labelledLists.2 ⟨ho, mem_slopeLabels.2 ⟨fun t => ?_, fun t ht => ?_,
      fun i hi j hj l => ?_⟩⟩
    · by_cases ht : t ∈ S
      · simp only [k, ht, ↓reduceIte]
        refine mem_labelBox.2 fun l => abs_le_floor_of_abs_le ?_
        have hz := hSZ t ht
        calc |((kv (cen t) l : ℤ) : ℝ)| ≤ ‖toEuclidean (kv (cen t))‖ := hcoord _ _
          _ = ‖b (cen t)‖ / (Θ.ζ * Θ.m) := hnormk _ hz
          _ ≤ Θ.C * scale d n / (Θ.ζ * Θ.m) := by
              gcongr
              exact (hZ _ hz).2.2.2.2.1
          _ ≤ Θ.C * scale d n / Θ.ζ := by
              apply div_le_div_of_nonneg_left (by positivity [hΘ.C_pos]) hΘ.ζ_pos
              exact le_mul_of_one_le_right hΘ.ζ_pos.le hm1
      · simp only [k, ht, ↓reduceIte]
        exact zero_mem_labelBox d _
    · simp only [k, ht, ↓reduceIte]
    · simp only [k, hi, hj, ↓reduceIte]
      have hzi := hSZ i hi
      have hzj := hSZ j hj
      have hdist := dist_listCentre hd0 Γ Θ n o i j
      calc |((kv (cen i) l - kv (cen j) l : ℤ) : ℝ)|
          = |(((kv (cen i) - kv (cen j)) l : ℤ) : ℝ)| := by simp
        _ ≤ ‖toEuclidean (kv (cen i) - kv (cen j))‖ := hcoord _ _
        _ = ‖b (cen i) - b (cen j)‖ / (Θ.ζ * Θ.m) := hsubk _ hzi _ hzj
        _ ≤ Θ.C * (dist (toEuclidean (cen i)) (toEuclidean (cen j)) + Θ.m) / (Θ.ζ * Θ.m) := by
            gcongr
            exact (hZ _ hzi).2.2.2.2.2.1 _ hzj
        _ = Θ.C / Θ.ζ * (|((listPosAt Γ Θ n i - listPosAt Γ Θ n j : ℤ) : ℝ)| + Θ.m) / Θ.m := by
            rw [hdist]
            field_simp
  /- The label. -/
  obtain ⟨g, hg⟩ := hc.green
  set H := S.image cen with hH
  have hHcard : H.card = S.card := card_image_of_injective _ hinj
  have hHN : H.card ≤ listN Θ n := hHcard ▸ (card_le_univ S).trans (by simp)
  obtain ⟨i, hi, hsim⟩ := exists_simul_index_poleSpace hd ha hg hs hHN o (Γ.B + 5)
  set ℓ := listLabelOf Γ Θ n (o, S, k) i with hℓ
  have hℓk : ∀ t ∈ S, ℓ.k (cen t) = kv (cen t) := by
    intro t ht
    change (if h : ∃ t' ∈ S, listCentre Γ Θ n o t' = cen t then k h.choose else 0) = _
    split_ifs with h
    · have heq : h.choose = t := hinj h.choose_spec.2
      rw [heq]
      simp only [k, ht, ↓reduceIte]
    · exact absurd ⟨t, ht, rfl⟩ h
  have hslope : ∀ z ∈ ℓ.Z, z ∈ F ∧ listSlope Θ ℓ z = b z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
    refine ⟨hSF t ht, ?_⟩
    rw [listSlope, hℓk t ht, hkv _ (hSZ t ht)]
  have hz₀ : ℓ.z₀ ∈ ℓ.Z := by
    change (if h : S.Nonempty then listCentre Γ Θ n o (S.min' h) else o) ∈ H
    simp only [hSne, ↓reduceDIte]
    exact mem_image_of_mem _ (S.min'_mem hSne)
  have hmargin : dist (toEuclidean o) (scale d n • Θ.X₀) ≤ scale d n * (Θ.ρ - Θ.δ) := by
    obtain ⟨t, ht⟩ := hSne
    have hz2 := (mem_filter.1 (hSF t ht)).2.2
    have h := norm_sub_le_of_mem_siteCubeAt_sq hs (listCentre_mem_siteCubeAt hK hΘ hs o t.2)
    calc dist (toEuclidean o) (scale d n • Θ.X₀)
        ≤ dist (toEuclidean o) (toEuclidean (cen t)) +
          dist (toEuclidean (cen t)) (scale d n • Θ.X₀) := dist_triangle _ _ _
      _ ≤ Θ.δ * scale d n / 4 + scale d n * (Θ.ρ - 2 * Θ.δ) := by
          gcongr
          rw [dist_comm, dist_eq_norm]
          exact h
      _ ≤ scale d n * (Θ.ρ - Θ.δ) := by linarith
  have hadm : IsAdmissibleLabel Γ Θ cstar (α / (2 * listTransConst Θ)) n ℓ := by
    refine ⟨?_, ?_, hz₀, hmargin, ?_, ?_, ?_, hi⟩
    · change _ ≤ ((H.card : ℕ) : ℝ)
      rw [hHcard]
      exact hScard
    · intro z hz
      obtain ⟨t, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem _ (mem_range.2 t.2)
    · intro z hz
      obtain ⟨hzF, hb⟩ := hslope z hz
      rw [hb]
      exact (hZ z (mem_filter.1 hzF).1).2.2.2.2.1
    · intro z hz y hy
      obtain ⟨hzF, hbz⟩ := hslope z hz
      obtain ⟨hyF, hby⟩ := hslope y hy
      rw [hbz, hby]
      exact (hZ z (mem_filter.1 hzF).1).2.2.2.2.2.1 y (mem_filter.1 hyF).1
    · intro z hz
      obtain ⟨hzF, hb⟩ := hslope z hz
      rw [hb]
      exact (hZ z (mem_filter.1 hzF).1).2.2.2.2.2.2.1
  refine ⟨ℓ, mem_filter.2 ⟨mem_image.2 ⟨((o, S, k), i), mem_product.2 ⟨hx, mem_range.2 hi⟩,
    rfl⟩, hadm⟩, ?_⟩
  /- The list event. -/
  obtain ⟨cΦ, hcΦ⟩ := hc.unique 0 0 Φ (chosenLift ω) hΦ (isCoordinateLift_chosenLift ⟨Φ, hΦ⟩)
  change ListGood Γ Θ ℓ n ω
  refine ⟨hc.regular o ho, fun x => ⟨(hc.lifts _ x).1, isCoordinateLift_chosenLift
    (hc.lifts _ x).2⟩, fun z hz => ?_, ⟨g, hg, hsim⟩, fun e he => ?_⟩
  · obtain ⟨hzF, hb⟩ := hslope z hz
    have hzZ := (mem_filter.1 hzF).1
    have hgood := (mem_filter.1 hzF).2
    refine ⟨(hZ z hzZ).1, hgood.1.1, hgood.1.2, (hZ z hzZ).2.2.1, ⟪listSlope Θ ℓ z, cΦ⟫, ?_⟩
    rw [testPhase_add_const hcΦ, hb]
    exact (hZ z hzZ).2.2.2.2.2.2.2
  · have hV := mem_infiniteCluster_of_mem_retainedBondsInCluster he
    have he' := retainedBondsInCluster_subset he
    have he1 : e.1 ∈ siteCubeAt o (listD Θ n ^ 2) :=
      (mem_filter.1 (mem_filter.1 (mem_product.1 he').1).1).1
    refine hc.tangent e hV.1 hV.2 ?_
    have h := norm_sub_le_of_mem_siteCubeAt_sq hs he1
    calc dist (toEuclidean e.1) (scale d n • Θ.X₀)
        ≤ dist (toEuclidean e.1) (toEuclidean o) + dist (toEuclidean o) (scale d n • Θ.X₀) :=
          dist_triangle _ _ _
      _ ≤ Θ.δ * scale d n / 4 + scale d n * (Θ.ρ - Θ.δ) := by
          gcongr
          rw [dist_eq_norm]
          exact h
      _ ≤ scale d n * (Θ.ρ - Θ.δ / 2) := by linarith

end SandpileBall
