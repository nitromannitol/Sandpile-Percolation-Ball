import SandpilePercolationBall.LocalDensity.MassMomentProofReveal
import SandpilePercolationBall.LocalDensity.SignalWitnessLayer

/-!
# The doubling search under the unit current bound, and the display `(signal)`

Let `V` be the infinite cluster, `g` a normalized Green function vanishing at the sites off `V`,
and `u = ∑_{y ∈ S} g(·, y) f(y)` the potential of a charge `f` carried by a finite set `S ⊆ V`.

* *Unit current.* Along an open bond at a site of `V`, `u` changes by at most `∑_{y ∈ S} |f y|`,
  since `g(·, y)` changes by at most one.
* *The doubling search.* Start from an open bond of `V` with drop at least `A > 0`, and assume
  that all drops across open bonds of `V` are at most `M ≤ 2^K A`. Move from the current bond to a
  bond of more than twice the drop whose initial site lies within sup distance `ρ + 1` whenever
  possible. After at most `K` moves the search stops at a bond `(w, w + eᵢ)` of drop
  `Δ = |u w - u (w + eᵢ)| ≥ A`, and every open bond of `V` whose initial site lies in `Q_ρ(w)`
  has drop at most `2 Δ`. The cube `Q_ρ(w)` lies within `(ρ + 1)(K + 1)` of the starting site.
* *Drops along walks.* If a walk of open bonds of length `ℓ` starts at a site `x ∈ V` and the
  drops across the open bonds of `V` starting in a set containing `Q_ℓ(x)` are at most `K`, then
  the drop between its endpoints is at most `ℓ K`.
* *The display `(signal)`.* For a reveal with `A' = Q_{D^{0.84}}(w)`, a pole-free cube, and drops
  at most `2 Δ` on the open bonds of `V` starting in `Q_{D^{0.84} + B}(w)`, the dyadic rounding
  `W` of `Δ` witnesses `(signal)` at `w` as soon as `P_D ≥ 4 (B + 1)`: the unrevealed bonds have
  bypasses of length at most `B` inside `Q_{D^{0.84} + B}(w)`.
* *The witness of `(signal)` from a large drop.* Combining the two, a drop at least `A` across an
  open bond `(x₀, y₀)` of `V`, with `∑ |f| ≤ M ≤ 2^K A` and no pole within
  `(D^{0.84} + B + 1)(K + 1)` of `x₀`, gives a site `w` within that distance of `x₀` and a level
  `W > A / 2` such that `(signal)` holds at `w` for the reveal of `Q_{D^{0.84}}(w)`.

## Main statements

* `abs_sub_le_of_walk_latticeCube`: drops along walks.
* `IsNormalizedGreenFunction.abs_sub_sum_mul_le`: the unit current bound.
* `exists_bond_doubling_stop`: the doubling search.
* `RevealData.signalWitness_of_drops`: the display `(signal)`.
* `exists_signalWitness_of_drop`: the witness of `(signal)` from a large drop.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

/-! ### Drops along walks -/

/-- **Drops along walks.** Let `G` be a graph whose edges are open bonds of `ω`, and let the drops
`|u x - u y|` across the open bonds `(x, y)` with `x` in the infinite cluster and in `Q` be at
most `K ≥ 0`. If a walk of `G` of length `ℓ` starts at a site `x` of the infinite cluster with
`Q_ℓ(x) ⊆ Q`, the drop between its endpoints is at most `ℓ K`. -/
theorem abs_sub_le_of_walk_latticeCube {G : SimpleGraph (Site d)}
    (hG : ∀ x y, G.Adj x y → OpenAdj ω x y) {Q : Set (Site d)} {u : Site d → ℝ} {K : ℝ}
    (hK : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |u x - u y| ≤ K) :
    ∀ {x y : Site d} (p : G.Walk x y), x ∈ infiniteCluster ω →
      latticeCube x p.length ⊆ Q → |u x - u y| ≤ p.length * K := by
  intro x y p
  induction p with
  | nil => intro _ _; simp
  | @cons x v y h p ih =>
    intro hx hQ
    have hxv := hG _ _ h
    have hv := mem_infiniteCluster_of_openAdj hx hxv
    have h₁ := hK x v hxv hx (hQ (center_mem_latticeCube x _))
    have hQ' : latticeCube v p.length ⊆ Q := fun z hz => hQ (by
      have := latticeCube_subset_latticeCube_add hxv.mem_latticeCube_one hz
      rwa [SimpleGraph.Walk.length_cons, add_comm])
    have h₂ := ih hv hQ'
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    calc |u x - u y| ≤ |u x - u v| + |u v - u y| := abs_sub_le _ _ _
      _ ≤ K + p.length * K := add_le_add h₁ h₂
      _ = (p.length + 1) * K := by ring

/-! ### The unit current bound -/

/-- **The unit current bound.** For `d ≥ 2` and `a > 0`, across an open bond `(x, y)` at a site
`x` of the infinite cluster, the potential `∑_{z ∈ S} g(·, z) f(z)` of a charge carried by a
finite set `S` of sites of the infinite cluster changes by at most `∑_{z ∈ S} |f z|`. -/
theorem IsNormalizedGreenFunction.abs_sub_sum_mul_le (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) (f : Site d → ℝ) {x y : Site d}
    (hxy : OpenAdj ω x y) (hx : x ∈ infiniteCluster ω) :
    |∑ z ∈ S, g x z * f z - ∑ z ∈ S, g y z * f z| ≤ ∑ z ∈ S, |f z| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg.abs_sub_le_one hd ha (hS hz) hx hxy)

/-! ### The doubling search -/

/-- An open bond `(x, y)` at a site of the infinite cluster is carried by a bond `(w, i)` with
`w ∈ {x, y}`, whose increment has the same absolute value. -/
theorem exists_bond_abs_bondDiff_eq {x y : Site d} (h : OpenAdj ω x y)
    (hx : x ∈ infiniteCluster ω) (u : Site d → ℝ) :
    ∃ (w : Site d) (i : Fin d), ω (w, i) = true ∧ w ∈ infiniteCluster ω ∧ w ∈ latticeCube x 1 ∧
      |bondDiff u (w, i)| = |u x - u y| := by
  obtain ⟨i, ⟨rfl, hω⟩ | ⟨rfl, hω⟩⟩ := h
  · exact ⟨x, i, hω, hx, center_mem_latticeCube x 1, rfl⟩
  · have h' : OpenAdj ω (y + unitVec i) y := (openAdj_add_unitVec hω).symm
    exact ⟨y, i, hω, mem_infiniteCluster_of_openAdj hx h', h'.mem_latticeCube_one,
      abs_sub_comm _ _⟩

/-- **The doubling search.** Let the drops of `u` across the open bonds of `ω` at the sites of the
infinite cluster be at most `M`, and let `(x₀, y₀)` be such a bond with drop at least `A > 0`,
where `M ≤ 2^K A`. Then there is an open bond `(w, i)` with `w` in the infinite cluster whose
increment `Δ = |u w - u (w + eᵢ)|` satisfies `A ≤ Δ ≤ M`, such that every open bond `(x, y)` with
`x` in the infinite cluster and in `Q_ρ(w)` has drop at most `2 Δ`, and `Q_ρ(w)` lies in
`Q_{(ρ + 1)(K + 1)}(x₀)`. -/
theorem exists_bond_doubling_stop {u : Site d → ℝ} {M A : ℝ} {K : ℕ} (ρ : ℕ)
    (hu : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → |u x - u y| ≤ M)
    {x₀ y₀ : Site d} (hxy₀ : OpenAdj ω x₀ y₀) (hx₀ : x₀ ∈ infiniteCluster ω)
    (hA : 0 < A) (hA₀ : A ≤ |u x₀ - u y₀|) (hK : M ≤ 2 ^ K * A) :
    ∃ (w : Site d) (i : Fin d), ω (w, i) = true ∧ w ∈ infiniteCluster ω ∧
      (∀ z ∈ latticeCube w ρ, z ∈ latticeCube x₀ ((ρ + 1) * (K + 1))) ∧
      A ≤ |bondDiff u (w, i)| ∧ |bondDiff u (w, i)| ≤ M ∧
      ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ latticeCube w ρ →
        |u x - u y| ≤ 2 * |bondDiff u (w, i)| := by
  let R : Site d × Site d → Site d × Site d → Prop := fun e e' =>
    e'.1 ∈ infiniteCluster ω ∧ OpenAdj ω e'.1 e'.2 ∧ e'.1 ∈ latticeCube e.1 (ρ + 1)
  let δ : Site d × Site d → ℝ := fun e => |u e.1 - u e.2|
  let Pk : ℕ → Site d × Site d → Prop := fun k e =>
    e.1 ∈ infiniteCluster ω ∧ OpenAdj ω e.1 e.2 ∧ e.1 ∈ latticeCube x₀ ((ρ + 1) * k)
  have hP₀ : Pk 0 (x₀, y₀) := ⟨hx₀, hxy₀, by simpa using center_mem_latticeCube x₀ 0⟩
  have hPR : ∀ k e e', Pk k e → R e e' → Pk (k + 1) e' := fun k e e' he he' =>
    ⟨he'.1, he'.2.1, by
      rw [mul_add_one]
      exact latticeCube_subset_latticeCube_add he.2.2 he'.2.2⟩
  have hbd : ∀ k ≤ K + 1, ∀ e, Pk k e → δ e ≤ M := fun k _ e he => hu _ _ he.2.1 he.1
  have hM : M < 2 ^ (K + 1) * δ (x₀, y₀) := by
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    have h₁ : 2 ^ K * A ≤ 2 ^ K * δ (x₀, y₀) := mul_le_mul_of_nonneg_left hA₀ h2K.le
    have h₂ : 0 < δ (x₀, y₀) := lt_of_lt_of_le hA hA₀
    rw [pow_succ]
    nlinarith
  obtain ⟨k, hk, ⟨hxsV, hxys, hxs⟩, hgrow, hstop⟩ :=
    exists_iterate_doublingStep_stop (R := R) (δ := δ) Pk hP₀ hPR hbd hM
  set e := (doublingStep R δ)^[k] (x₀, y₀) with he
  obtain ⟨w, i, hω, hwV, hw1, hΔ⟩ := exists_bond_abs_bondDiff_eq hxys hxsV u
  have hloc : ∀ z ∈ latticeCube w ρ, z ∈ latticeCube e.1 (ρ + 1) := fun z hz => by
    have := latticeCube_subset_latticeCube_add hw1 hz
    rwa [add_comm] at this
  refine ⟨w, i, hω, hwV, fun z hz => ?_, ?_, ?_, fun x y hxy hx hxQ => ?_⟩
  · have h₁ := latticeCube_subset_latticeCube_add hxs (hloc z hz)
    refine latticeCube_mono ?_ h₁
    have : (ρ + 1) * k ≤ (ρ + 1) * K := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add_one]
    omega
  · rw [hΔ]
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ δ (x₀, y₀) := abs_nonneg _
    have : δ (x₀, y₀) ≤ δ e := le_trans (by nlinarith) hgrow
    exact hA₀.trans this
  · rw [hΔ]
    exact hu _ _ hxys hxsV
  · rw [hΔ]
    exact hstop (x, y) ⟨hx, hxy, hloc x hxQ⟩

/-! ### The display `(signal)` -/

/-- **The display `(signal)` from the doubling search.** Let `g` be a normalized Green function of
the reference `ω₀` of a reveal, vanishing at the sites off the infinite cluster `V`, and
`u = ∑_{y ∈ S} g(·, y) f(y)` the potential of a neutral charge `f` carried by `S ⊆ V`. Let
`(w, i)` be an open bond with `w ∈ V` and increment `Δ = |u w - u (w + eᵢ)| > 0`, assume that the
set of the reveal is `A' = Q_{D^{0.84}}(w)`, that `f` vanishes on `S ∩ A'`, that every open bond
`(x, y)` with `x ∈ V ∩ Q_{D^{0.84} + B}(w)` has drop at most `2 Δ`, and that
`P_D ≥ 4 (B + 1)`. Then `(signal)` holds at `w` with the dyadic rounding `W = 2^{⌊log₂ Δ⌋}`. -/
theorem RevealData.signalWitness_of_drops (rd : RevealData d) {CP a : ℝ}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a rd.ω₀ g)
    (hgV : ∀ x y, x ∉ infiniteCluster rd.ω₀ → g x y = 0) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster rd.ω₀) {f : Site d → ℝ}
    (hneutral : ∑ y ∈ S, f y = 0) {w : Site d} {i : Fin d} (hω : rd.ω₀ (w, i) = true)
    (hw : w ∈ infiniteCluster rd.ω₀)
    (hA : ∀ z, z ∈ rd.A' ↔ z ∈ latticeCube w ⌈(rd.D : ℝ) ^ (0.84 : ℝ)⌉₊)
    (hpole : ∀ z ∈ latticeCube w ⌈(rd.D : ℝ) ^ (0.84 : ℝ)⌉₊, z ∈ S → f z = 0)
    (hΔ : 0 < |bondDiff (fun z => ∑ y ∈ S, g z y * f y) (w, i)|)
    (hdrop : ∀ x y, OpenAdj rd.ω₀ x y → x ∈ infiniteCluster rd.ω₀ →
      x ∈ latticeCube w (⌈(rd.D : ℝ) ^ (0.84 : ℝ)⌉₊ + rd.B) →
      |∑ z ∈ S, g x z * f z - ∑ z ∈ S, g y z * f z| ≤
        2 * |bondDiff (fun z => ∑ y ∈ S, g z y * f y) (w, i)|)
    (hPD : 4 * ((rd.B : ℝ) + 1) ≤ polylogThreshold CP rd.D) :
    rd.SignalWitness CP g S f
      (dyadicFloor |bondDiff (fun z => ∑ y ∈ S, g z y * f y) (w, i)|) w := by
  set u : Site d → ℝ := fun z => ∑ y ∈ S, g z y * f y with hu
  set Δ := |bondDiff u (w, i)| with hΔ_def
  set ρ' := ⌈(rd.D : ℝ) ^ (0.84 : ℝ)⌉₊ with hρ'
  set PD := polylogThreshold CP rd.D with hPD_def
  have hB0 : (0 : ℝ) ≤ rd.B := Nat.cast_nonneg _
  have hPD4 : 4 ≤ PD := by linarith
  obtain ⟨hW, -, hWlt, hWP, hWbd⟩ := dyadicFloor_signal hΔ hPD4
  set W := dyadicFloor Δ with hW_def
  have hu0 : ∀ x, x ∉ infiniteCluster rd.ω₀ → u x = 0 := fun x hx => by
    simp only [hu, hgV x _ hx, zero_mul, sum_const_zero]
  have h2Δ : 2 * Δ ≤ PD * W := hWbd _ le_rfl
  have hBΔ : (rd.B : ℝ) * (2 * Δ) ≤ PD * W := by
    have h₁ : (rd.B : ℝ) * (2 * Δ) ≤ rd.B * (4 * W) :=
      mul_le_mul_of_nonneg_left (by linarith) hB0
    have h₂ : (rd.B : ℝ) * (4 * W) ≤ PD * W := by
      rw [← mul_assoc, mul_comm (rd.B : ℝ) 4]
      exact mul_le_mul_of_nonneg_right (by linarith) hW.le
    linarith
  refine ⟨hW, hS, hneutral, hw, fun z hz => (hA z).2 hz, fun z hz hzV => ?_,
    ⟨i, hω, mem_infiniteCluster_of_openAdj hw (openAdj_add_unitVec hω), hWP⟩,
    fun e he h₁ _ => ?_, fun e he => ?_⟩
  · -- `u` is harmonic on the cube
    rw [hg.laplacian_sum_mul hS f hzV]
    split_ifs with hzS
    · exact hpole z hz hzS
    · rfl
  · -- the open bonds in the cube
    by_cases he₁ : e.1 ∈ infiniteCluster rd.ω₀
    · exact (hdrop _ _ (openAdj_add_unitVec he) he₁
        (latticeCube_mono (Nat.le_add_right _ _) h₁)).trans h2Δ
    · have he₂ : e.1 + unitVec e.2 ∉ infiniteCluster rd.ω₀ := fun h =>
        he₁ (mem_infiniteCluster_of_openAdj h (openAdj_add_unitVec he).symm)
      have hb : bondDiff u e = 0 := by
        simp only [bondDiff, hu0 _ he₁, hu0 _ he₂, sub_zero]
      rw [hb, abs_zero]
      exact mul_nonneg (by linarith) hW.le
  · -- the unrevealed bonds have short bypasses in the controlled cube
    obtain ⟨hV₁, -⟩ := mem_infiniteCluster_of_mem_retainedBondsInCluster he
    obtain ⟨hcand, p, hp⟩ := mem_retainedBonds.1 (retainedBondsInCluster_subset_retainedBonds he)
    have heA : e.1 ∈ latticeCube w ρ' := by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hcand
      exact (hA x).1 (mem_filter.1 hx).1
    have hG : ∀ x y, (openGraph (overwrite rd.ω₀ rd.candidates fun _ => false)).Adj x y →
        OpenAdj rd.ω₀ x y := fun x y h =>
      openGraph_mono (fun _ hb => apply_eq_true_of_overwrite_false hb fun _ _ => rfl) h
    have hQ : latticeCube e.1 p.length ⊆ latticeCube w (ρ' + rd.B) := fun z hz =>
      latticeCube_subset_latticeCube_add heA (latticeCube_mono hp hz)
    have hwalk := abs_sub_le_of_walk_latticeCube (u := u) hG
      (fun x y hxy hx hxQ => hdrop x y hxy hx hxQ) p hV₁ hQ
    have hlen : (p.length : ℝ) * (2 * Δ) ≤ rd.B * (2 * Δ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    exact hwalk.trans (hlen.trans hBΔ)

/-- **The witness of `(signal)` from a large drop.** Let `d ≥ 2`, `a > 0`, let `g` be a
normalized Green function vanishing at the sites off the infinite cluster `V`, and
`u = ∑_{y ∈ S} g(·, y) f(y)` the potential of a neutral charge `f` carried by `S ⊆ V`, with
`∑_{y ∈ S} |f y| ≤ M ≤ 2^K A` and `A > 0`. Let `(x₀, y₀)` be an open bond with `x₀ ∈ V` and
`|u x₀ - u y₀| ≥ A`, assume that `f` vanishes on `S ∩ Q_R(x₀)`,
`R = (⌈D^{0.84}⌉ + B + 1)(K + 1)`, and that `P_D ≥ 4 (B + 1)`. Then there are a site
`w ∈ Q_R(x₀)` and a level `W > A / 2` such that `(signal)` holds at `w` with level `W` for every
reveal of scale `D`, bypass length `B` and reference `ω` whose set is `Q_{⌈D^{0.84}⌉}(w)`. -/
theorem exists_signalWitness_of_drop (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g)
    (hg0 : ∀ x y, x ∉ infiniteCluster ω → g x y = 0) {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ}
    (hneutral : ∑ y ∈ S, f y = 0) {M A : ℝ} (hM : ∑ y ∈ S, |f y| ≤ M) (hA : 0 < A) {K : ℕ}
    (hK : M ≤ 2 ^ K * A) {x₀ y₀ : Site d} (hxy₀ : OpenAdj ω x₀ y₀)
    (hx₀ : x₀ ∈ infiniteCluster ω)
    (hA₀ : A ≤ |∑ y ∈ S, g x₀ y * f y - ∑ y ∈ S, g y₀ y * f y|) {D B : ℕ} {CP : ℝ}
    (hpole : ∀ z ∈ latticeCube x₀ ((⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1) * (K + 1)), z ∈ S →
      f z = 0)
    (hPD : 4 * ((B : ℝ) + 1) ≤ polylogThreshold CP D) :
    ∃ w ∈ latticeCube x₀ ((⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1) * (K + 1)), ∃ W : ℝ, A < 2 * W ∧
      ∀ rd : RevealData d, rd.D = D → rd.B = B → rd.ω₀ = ω →
        (∀ z, z ∈ rd.A' ↔ z ∈ latticeCube w ⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊) →
        rd.SignalWitness CP g S f W w := by
  set u : Site d → ℝ := fun z => ∑ y ∈ S, g z y * f y with hu
  have hdrops : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → |u x - u y| ≤ M :=
    fun x y hxy hx => (hg.abs_sub_sum_mul_le hd ha hS f hxy hx).trans hM
  obtain ⟨w, i, hω, hwV, hcube, hAΔ, -, hstop⟩ :=
    exists_bond_doubling_stop (⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ + B) hdrops hxy₀ hx₀ hA hA₀ hK
  have hΔ : 0 < |bondDiff u (w, i)| := hA.trans_le hAΔ
  refine ⟨w, hcube w (center_mem_latticeCube w _), dyadicFloor |bondDiff u (w, i)|,
    hAΔ.trans_lt (lt_two_mul_dyadicFloor _), fun rd hD hB hω₀ hA' => ?_⟩
  rcases rd with ⟨D', o', A', hsub, dir, B', ω'⟩
  simp only at hD hB hω₀ hA'
  subst hD hB hω₀
  exact RevealData.signalWitness_of_drops ⟨D', o', A', hsub, dir, B', ω'⟩ hg hg0 hS hneutral hω
    hwV hA' (fun z hz hzS => hpole z (hcube z (latticeCube_mono (Nat.le_add_right _ _) hz)) hzS)
    hΔ hstop hPD

end SandpileBall
