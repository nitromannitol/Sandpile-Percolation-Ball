import SandpilePercolationBall.Green.FlipLift
import SandpilePercolationBall.Green.FlipResistance

/-!
# The linear system for the drops when several bonds change

The system of Lemma 8.7(b). Let `ω'` agree with `ω` outside the range of an injective family of
bonds `e q`, `q ∈ ι`, and let `σ q = [ω' (e q)] - [ω (e q)]`, which may vanish. Let
`K i j = D_i G b_j` for the Green function `G` of `ω`. Applying `D_i` to
`h' = h - ∑_q σ q (D_{e q} h') G b_{e q}` gives
  `D_i h' + ∑_q K i (e q) σ q D_{e q} h' = D_i h`,
a linear system `(I + K diag σ) z = w` for the drops `z = D h'` in terms of `w = D h`.

This file states the system for the Green function of a finite set `D`
(`dropSystem_dirichlet`, `dropSystem_killedPotential`, `dropSystem_killedKernel`), for the
potentials of a neutral charge in the infinite cluster (`dropSystem_greenFunction`), for the
kernels themselves (`dropSystem_mixedKernel`) and for the harmonic coordinates
(`dropSystem_lift`). It also shows that `1 + K j j σ j ≥ 1 / (1 + B)` when the endpoints of `j`
are joined by another open path of at most `B` bonds, as in Lemma 8.7(a).

## Main definitions

* `SandpileBall.killedKernel ω D i j`: the kernel `D_i G_D b_j`.
* `SandpileBall.mixedKernel g i j`: the kernel `D_i G b_j` of a Green function `g`.
* `SandpileBall.bondIncr Φ j`: the drop of a vector-valued function across `j`.
-/

open Filter Topology Finset Function

namespace SandpileBall

variable {d : ℕ}

/-- The kernel `K^D i j = D_i G_D b_j` of a finite set `D`. -/
noncomputable def killedKernel (ω : Config d) (D : Finset (Site d)) (i j : Bond d) : ℝ :=
  bondDiff (killedPotential ω D (bondDipole j)) i

/-- The kernel `K i j = D_i G b_j = g(x_i, x_j) - g(y_i, x_j) - g(x_i, y_j) + g(y_i, y_j)` of a
Green function `g`, for bonds `i = (x_i, k)`, `y_i = x_i + e_k`, and `j = (x_j, l)`,
`y_j = x_j + e_l`. -/
noncomputable def mixedKernel (g : Site d → Site d → ℝ) (i j : Bond d) : ℝ :=
  bondDiff (fun z => g z j.1 - g z (j.1 + unitVec j.2)) i

/-- The drop `Φ x - Φ (x + eᵢ)` of a function with values in a group across the bond `(x, i)`. -/
def bondIncr {E : Type*} [AddCommGroup E] (Φ : Site d → E) (j : Bond d) : E :=
  Φ j.1 - Φ (j.1 + unitVec j.2)

@[simp]
lemma bondIncr_eq_bondDiff (h : Site d → ℝ) (j : Bond d) : bondIncr h j = bondDiff h j :=
  rfl

/-- A change of conductance lies in `[-1, 1]`. -/
lemma abs_flipSign_le_one (ω ω' : Config d) (j : Bond d) : |flipSign ω ω' j| ≤ 1 := by
  unfold flipSign
  split_ifs <;> norm_num

/-! ### Taking drops in the identity for changing bonds -/

section Differencing

variable {ι : Type*} [Fintype ι] {e : ι → Bond d}

/-- Let `e` be injective. If `Φ' = Φ - ∑_{j ∈ e(ι)} (σ j U j) (D_j Φ') + c` at both endpoints of
the bond `i`, then `D_i Φ' + ∑_q (D_i U (e q)) σ (e q) D_{e q} Φ' = D_i Φ`. -/
theorem bondIncr_add_sum_eq_of_flip {E : Type*} [AddCommGroup E] [Module ℝ E]
    (he : Injective e) {Φ Φ' : Site d → E} {U : Bond d → Site d → ℝ} {σ : Bond d → ℝ}
    {i : Bond d} {c : E}
    (h₁ : Φ' i.1 = Φ i.1 - ∑ j ∈ univ.image e, (σ j * U j i.1) • bondIncr Φ' j + c)
    (h₂ : Φ' (i.1 + unitVec i.2) = Φ (i.1 + unitVec i.2) -
      ∑ j ∈ univ.image e, (σ j * U j (i.1 + unitVec i.2)) • bondIncr Φ' j + c) :
    bondIncr Φ' i + ∑ q, (bondDiff (U (e q)) i * σ (e q)) • bondIncr Φ' (e q) = bondIncr Φ i := by
  have hinj : Set.InjOn e (univ : Finset ι) := fun p _ q _ h => he h
  have hs : ∑ q, (bondDiff (U (e q)) i * σ (e q)) • bondIncr Φ' (e q) =
      ∑ j ∈ univ.image e, (σ j * U j i.1) • bondIncr Φ' j -
        ∑ j ∈ univ.image e, (σ j * U j (i.1 + unitVec i.2)) • bondIncr Φ' j := by
    rw [sum_image hinj, sum_image hinj, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← sub_smul, bondDiff]
    congr 1
    ring
  rw [hs]
  change Φ' i.1 - Φ' (i.1 + unitVec i.2) + _ = Φ i.1 - Φ (i.1 + unitVec i.2)
  rw [h₁, h₂]
  abel

/-- The scalar form of `bondIncr_add_sum_eq_of_flip`. -/
theorem bondDiff_add_sum_eq_of_flip (he : Injective e) {H H' : Site d → ℝ}
    {U : Bond d → Site d → ℝ} {σ : Bond d → ℝ} {i : Bond d} {c : ℝ}
    (h₁ : H' i.1 = H i.1 - ∑ j ∈ univ.image e, σ j * bondDiff H' j * U j i.1 + c)
    (h₂ : H' (i.1 + unitVec i.2) = H (i.1 + unitVec i.2) -
      ∑ j ∈ univ.image e, σ j * bondDiff H' j * U j (i.1 + unitVec i.2) + c) :
    bondDiff H' i + ∑ q, bondDiff (U (e q)) i * σ (e q) * bondDiff H' (e q) = bondDiff H i := by
  have hconv : ∀ x, ∑ j ∈ univ.image e, σ j * bondDiff H' j * U j x =
      ∑ j ∈ univ.image e, (σ j * U j x) • bondIncr H' j := fun x =>
    sum_congr rfl fun j _ => by rw [smul_eq_mul, bondIncr_eq_bondDiff]; ring
  have key := bondIncr_add_sum_eq_of_flip (E := ℝ) he (h₁.trans (by rw [hconv]))
    (h₂.trans (by rw [hconv]))
  simpa only [bondIncr_eq_bondDiff, smul_eq_mul] using key

/-- Bonds outside the range of `e` lie outside its image. -/
lemma forall_notMem_image_univ {ω ω' : Config d} (hJ : ∀ j ∉ Set.range e, ω' j = ω j) :
    ∀ j ∉ univ.image e, ω' j = ω j := fun j hj =>
  hJ j fun ⟨q, hq⟩ => hj (mem_image.2 ⟨q, mem_univ q, hq⟩)

end Differencing

/-! ### The Green function of a finite set -/

section Dirichlet

variable {ι : Type*} [Fintype ι] {e : ι → Bond d} {ω ω' : Config d} {D : Finset (Site d)}

/-- **The system on a finite set.** Let `ω'` agree with `ω` outside the range of `e`. If `H` and
`H'` agree outside `D` and `Δ_{ω'} H' = Δ_ω H` on `D`, then for every bond `i`,
`D_i H' + ∑_q K^D i (e q) σ q D_{e q} H' = D_i H`, where `K^D i j = D_i G_D b_j`. -/
theorem dropSystem_dirichlet (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (he : Injective e)
    (hJ : ∀ j ∉ Set.range e, ω' j = ω j) {H H' : Site d → ℝ} (hext : ∀ x, x ∉ D → H' x = H x)
    (hL : ∀ x ∈ D, laplacian ω' H' x = laplacian ω H x) (i : Bond d) :
    bondDiff H' i + ∑ q, killedKernel ω D i (e q) * flipSign ω ω' (e q) * bondDiff H' (e q) =
      bondDiff H i := by
  have hJ' := forall_notMem_image_univ hJ
  exact bondDiff_add_sum_eq_of_flip (c := 0) he
    ((flip_formula_dirichlet hD hJ' hext hL _).trans (add_zero _).symm)
    ((flip_formula_dirichlet hD hJ' hext hL _).trans (add_zero _).symm)

/-- The potentials of a charge `f` in `D` for `ω` and `ω'` satisfy, for every bond `i`,
`D_i G'_D f + ∑_q K^D i (e q) σ q D_{e q} G'_D f = D_i G_D f`. -/
theorem dropSystem_killedPotential (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hD' : (D : Set (Site d)) ⊆ infiniteCluster ω') (he : Injective e)
    (hJ : ∀ j ∉ Set.range e, ω' j = ω j) (f : Site d → ℝ) (i : Bond d) :
    bondDiff (killedPotential ω' D f) i + ∑ q, killedKernel ω D i (e q) * flipSign ω ω' (e q) *
      bondDiff (killedPotential ω' D f) (e q) = bondDiff (killedPotential ω D f) i :=
  dropSystem_dirichlet hD he hJ
    (fun z hz => by
      rw [killedPotential_eq_zero_of_notMem f hz, killedPotential_eq_zero_of_notMem f hz])
    (fun z hz => by rw [laplacian_killedPotential hD' f hz, laplacian_killedPotential hD f hz]) i

/-- The kernels `K^D` of `ω` and `K'^D` of `ω'` satisfy
`K'^D i j + ∑_q K^D i (e q) σ q K'^D (e q) j = K^D i j`. -/
theorem dropSystem_killedKernel (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hD' : (D : Set (Site d)) ⊆ infiniteCluster ω') (he : Injective e)
    (hJ : ∀ j ∉ Set.range e, ω' j = ω j) (i j : Bond d) :
    killedKernel ω' D i j + ∑ q, killedKernel ω D i (e q) * flipSign ω ω' (e q) *
      killedKernel ω' D (e q) j = killedKernel ω D i j :=
  dropSystem_killedPotential hD hD' he hJ (bondDipole j) i

/-- **The diagonal is bounded away from `-1`, on a finite set.** Suppose that if `j` is open in
`ω` and closed in `ω'`, then its endpoints are joined by another open walk of length at most `B`
inside `D`. Then `1 / (1 + B) ≤ 1 + K^D j j σ j`. -/
theorem one_div_le_one_add_killedKernel_mul_flipSign
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {j : Bond d} (hj₁ : j.1 ∈ D)
    (hj₂ : j.1 + unitVec j.2 ∈ D) {B : ℝ} (hB : 0 ≤ B)
    (hbyp : ω j = true → ω' j = false → ∃ p : (openGraph ω).Walk j.1 (j.1 + unitVec j.2),
      s(j.1, j.1 + unitVec j.2) ∉ p.edges ∧ (∀ z ∈ p.support, z ∈ D) ∧ (p.length : ℝ) ≤ B) :
    1 / (1 + B) ≤ 1 + killedKernel ω D j j * flipSign ω ω' j := by
  have hle : 1 / (1 + B) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hK0 : 0 ≤ killedKernel ω D j j := killedPotential_dipole_sub_nonneg hD hj₁ hj₂
  cases hω : ω j <;> cases hω' : ω' j
  · simp only [flipSign, hω, hω', sub_self, mul_zero, add_zero, Bool.false_eq_true,
      ↓reduceIte]
    exact hle
  · simp only [flipSign, hω, hω', Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
    linarith
  · obtain ⟨p, hpj, hp, hpB⟩ := hbyp hω hω'
    have hK := effResistance_le_of_open_bypass hD hω p hpj hp hpB
    simp only [flipSign, hω, hω', Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg, mul_one]
    have h : 1 / (1 + B) = 1 - B / (1 + B) := by
      field_simp
      ring
    change killedKernel ω D j j ≤ B / (1 + B) at hK
    linarith
  · simp only [flipSign, hω, hω', sub_self, mul_zero, add_zero, ↓reduceIte]
    exact hle

end Dirichlet

/-! ### Green functions of the infinite cluster -/

section Green

variable {ι : Type*} [Fintype ι] {e : ι → Bond d} {ω ω' : Config d} {a : ℝ}
  {g g' : Site d → Site d → ℝ}

/-- **The system for the potentials of a neutral charge.** Let `g`, `g'` be normalized Green
functions of `ω`, `ω'`, with the same infinite cluster `V`, and let `u = ∑_y g(·, y) f y`,
`u' = ∑_y g'(·, y) f y` for a neutral charge `f` in `V`. Then for every bond `i` of `V`,
`D_i u' + ∑_q K i (e q) σ q D_{e q} u' = D_i u`, where `K = mixedKernel g`. -/
theorem dropSystem_greenFunction (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hg' : IsNormalizedGreenFunction d a ω' g') (hV : infiniteCluster ω' = infiniteCluster ω)
    (he : Injective e) (hJ : ∀ j ∉ Set.range e, ω' j = ω j)
    (hJV : ∀ q, (e q).1 ∈ infiniteCluster ω ∧ (e q).1 + unitVec (e q).2 ∈ infiniteCluster ω)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ}
    (hf : ∑ y ∈ S, f y = 0) {i : Bond d} (hi₁ : i.1 ∈ infiniteCluster ω)
    (hi₂ : i.1 + unitVec i.2 ∈ infiniteCluster ω) :
    bondDiff (fun z => ∑ y ∈ S, g' z y * f y) i + ∑ q, mixedKernel g i (e q) *
      flipSign ω ω' (e q) * bondDiff (fun z => ∑ y ∈ S, g' z y * f y) (e q) =
      bondDiff (fun z => ∑ y ∈ S, g z y * f y) i := by
  have hJV' : ∀ j ∈ univ.image e, j.1 ∈ infiniteCluster ω ∧
      j.1 + unitVec j.2 ∈ infiniteCluster ω := fun j hj => by
    obtain ⟨q, -, rfl⟩ := mem_image.1 hj
    exact hJV q
  have hJ' := forall_notMem_image_univ hJ
  exact bondDiff_add_sum_eq_of_flip (H := fun z => ∑ y ∈ S, g z y * f y)
    (H' := fun z => ∑ y ∈ S, g' z y * f y) (U := fun k z => g z k.1 - g z (k.1 + unitVec k.2))
    (σ := flipSign ω ω') (i := i) (c := 0) he
    ((flip_formula_greenFunction hd hg hg' hV hJ' hJV' hS hf hi₁).trans (add_zero _).symm)
    ((flip_formula_greenFunction hd hg hg' hV hJ' hJV' hS hf hi₂).trans (add_zero _).symm)

/-- **The system for the kernels.** The kernels `K = mixedKernel g` and `K' = mixedKernel g'`
satisfy `K' i j + ∑_q K i (e q) σ q K' (e q) j = K i j` for all bonds `i`, `j` of `V`. -/
theorem dropSystem_mixedKernel (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hg' : IsNormalizedGreenFunction d a ω' g') (hV : infiniteCluster ω' = infiniteCluster ω)
    (he : Injective e) (hJ : ∀ j ∉ Set.range e, ω' j = ω j)
    (hJV : ∀ q, (e q).1 ∈ infiniteCluster ω ∧ (e q).1 + unitVec (e q).2 ∈ infiniteCluster ω)
    {i j : Bond d} (hi₁ : i.1 ∈ infiniteCluster ω) (hi₂ : i.1 + unitVec i.2 ∈ infiniteCluster ω)
    (hj₁ : j.1 ∈ infiniteCluster ω) (hj₂ : j.1 + unitVec j.2 ∈ infiniteCluster ω) :
    mixedKernel g' i j + ∑ q, mixedKernel g i (e q) * flipSign ω ω' (e q) *
      mixedKernel g' (e q) j = mixedKernel g i j := by
  have hJ' := forall_notMem_image_univ hJ
  have hj₁' : j.1 ∈ infiniteCluster ω' := by rw [hV]; exact hj₁
  have hj₂' : j.1 + unitVec j.2 ∈ infiniteCluster ω' := by rw [hV]; exact hj₂
  have hF'0 := hg'.tendsto_sub hd hj₁' hj₂'
  rw [hV] at hF'0
  have hflip := fun {x : Site d} (hx : x ∈ infiniteCluster ω) =>
    flip_formula_decaying (U := fun k z => g z k.1 - g z (k.1 + unitVec k.2))
      (F := fun z => g z j.1 - g z (j.1 + unitVec j.2))
      (F' := fun z => g' z j.1 - g' z (j.1 + unitVec j.2)) (f := bondDipole j) hJ'
      (fun z hz => by
        rw [laplacian_sub_apply, (hg _ hj₁).1 z hz, (hg _ hj₂).1 z hz]
        rfl)
      (fun z hz => by
        have hz' : z ∈ infiniteCluster ω' := by rw [hV]; exact hz
        rw [laplacian_sub_apply, (hg' _ hj₁').1 z hz', (hg' _ hj₂').1 z hz']
        rfl)
      (fun k hk z hz => by
        obtain ⟨q, -, rfl⟩ := mem_image.1 hk
        rw [laplacian_sub_apply, (hg _ (hJV q).1).1 z hz, (hg _ (hJV q).2).1 z hz]
        rfl)
      (hg.tendsto_sub hd hj₁ hj₂) hF'0
      (fun k hk => by
        obtain ⟨q, -, rfl⟩ := mem_image.1 hk
        exact hg.tendsto_sub hd (hJV q).1 (hJV q).2) hx
  exact bondDiff_add_sum_eq_of_flip (H := fun z => g z j.1 - g z (j.1 + unitVec j.2))
    (H' := fun z => g' z j.1 - g' z (j.1 + unitVec j.2))
    (U := fun k z => g z k.1 - g z (k.1 + unitVec k.2)) (σ := flipSign ω ω') (i := i) (c := 0)
    he ((hflip hi₁).trans (add_zero _).symm) ((hflip hi₂).trans (add_zero _).symm)

/-- **The system for the harmonic coordinates.** Let `ω`, `ω'` have the same infinite cluster and
let `ξ = D Φ`, `ξ' = D Φ'` be the drops of their harmonic coordinates. Then
`ξ' i + ∑_q K i (e q) σ q ξ' (e q) = ξ i` for every bond `i` of the cluster, where
`K = mixedKernel g`. -/
theorem dropSystem_lift {θ : ℝ} {T : Site d → ℝ} {z : Site d} {T₀ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) (hg : IsNormalizedGreenFunction d a ω g)
    (hG : HasGreenAsymptotics d a Cg ω g T) (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s)
    (he : Injective e) (hJ : ∀ j ∉ Set.range e, ω' j = ω j)
    (hJV : ∀ q, (e q).1 ∈ infiniteCluster ω ∧ (e q).1 + unitVec (e q).2 ∈ infiniteCluster ω)
    (hV : infiniteCluster ω' = infiniteCluster ω) {z₁ z₂ : Site d} {Φ Φ' : Site d → Space d}
    (hΦ : IsCoordinateLift ω z₁ Φ) (hΦ' : IsCoordinateLift ω' z₂ Φ') {i : Bond d}
    (hi₁ : i.1 ∈ infiniteCluster ω) (hi₂ : i.1 + unitVec i.2 ∈ infiniteCluster ω) :
    bondIncr Φ' i + ∑ q, (mixedKernel g i (e q) * flipSign ω ω' (e q)) • bondIncr Φ' (e q) =
      bondIncr Φ i := by
  have hJV' : ∀ j ∈ univ.image e, j.1 ∈ infiniteCluster ω ∧
      j.1 + unitVec j.2 ∈ infiniteCluster ω := fun j hj => by
    obtain ⟨q, -, rfl⟩ := mem_image.1 hj
    exact hJV q
  obtain ⟨c, hc⟩ := flip_formula_lift_greenFunction hd ha hθ C₀ Cg hg hG hgood
    (forall_notMem_image_univ hJ) hJV' hV hΦ hΦ'
  exact bondIncr_add_sum_eq_of_flip (U := fun k x => g x k.1 - g x (k.1 + unitVec k.2))
    (σ := flipSign ω ω') he (hc _ hi₁) (hc _ hi₂)

/-- The diagonal coefficient `K j j = D_j G b_j` is nonnegative. -/
theorem IsNormalizedGreenFunction.mixedKernel_self_nonneg (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) {j : Bond d} (hj₁ : j.1 ∈ infiniteCluster ω)
    (hj₂ : j.1 + unitVec j.2 ∈ infiniteCluster ω) : 0 ≤ mixedKernel g j j := by
  have hu : ∀ z ∈ infiniteCluster ω,
      laplacian ω (fun w => g w j.1 - g w (j.1 + unitVec j.2)) z = bondDipole j z :=
    fun z hz => by
      rw [laplacian_sub_apply, (hg _ hj₁).1 z hz, (hg _ hj₂).1 z hz]
      rfl
  have hu0 := hg.tendsto_sub hd hj₁ hj₂
  have hlim := (tendsto_killedPotential_clusterBall hu hu0 0 hj₁).sub
    (tendsto_killedPotential_clusterBall hu hu0 0 hj₂)
  have hball : ∀ x ∈ infiniteCluster ω, ∀ᶠ R : ℝ in atTop, x ∈ clusterBall ω 0 R :=
    fun x hx => (eventually_gt_atTop (dist (toEuclidean x) (toEuclidean 0))).mono
      fun R hR => mem_clusterBall.2 ⟨hx, hR⟩
  exact ge_of_tendsto hlim (((hball _ hj₁).and (hball _ hj₂)).mono fun R hR =>
    killedPotential_dipole_sub_nonneg (coe_clusterBall_subset 0 R) hR.1 hR.2)

/-- **The diagonal is bounded away from `-1`.** Suppose that if `j` is open in `ω` and closed in
`ω'`, then its endpoints are joined by another open walk of length at most `B`. Then
`1 / (1 + B) ≤ 1 + K j j σ j` for `K = mixedKernel g`. -/
theorem IsNormalizedGreenFunction.one_div_le_one_add_mixedKernel_mul_flipSign (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) {j : Bond d} (hj₁ : j.1 ∈ infiniteCluster ω)
    (hj₂ : j.1 + unitVec j.2 ∈ infiniteCluster ω) {B : ℝ} (hB : 0 ≤ B)
    (hbyp : ω j = true → ω' j = false → ∃ p : (openGraph ω).Walk j.1 (j.1 + unitVec j.2),
      s(j.1, j.1 + unitVec j.2) ∉ p.edges ∧ (p.length : ℝ) ≤ B) :
    1 / (1 + B) ≤ 1 + mixedKernel g j j * flipSign ω ω' j := by
  have hle : 1 / (1 + B) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hK0 := hg.mixedKernel_self_nonneg hd hj₁ hj₂
  cases hω : ω j <;> cases hω' : ω' j
  · simp only [flipSign, hω, hω', sub_self, mul_zero, add_zero, Bool.false_eq_true,
      ↓reduceIte]
    exact hle
  · simp only [flipSign, hω, hω', Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
    linarith
  · obtain ⟨p, hpj, hpB⟩ := hbyp hω hω'
    have hK := hg.effResistance_le_of_open_bypass hd hj₁ hω p hpj hpB
    simp only [flipSign, hω, hω', Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg, mul_one]
    have h : 1 / (1 + B) = 1 - B / (1 + B) := by
      field_simp
      ring
    change mixedKernel g j j ≤ B / (1 + B) at hK
    linarith
  · simp only [flipSign, hω, hω', sub_self, mul_zero, add_zero, ↓reduceIte]
    exact hle

end Green

end SandpileBall
