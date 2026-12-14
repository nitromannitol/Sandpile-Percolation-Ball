import SandpilePercolationBall.Green.FlipLift
import SandpilePercolationBall.Green.FlipResistance

/-!
# The drop system for changing several bonds at once

Let `ω'` agree with `ω` off the range of an injective family `e : ι → Bond d` of *positions*,
indexed by a finite type `ι`, and write `σ q = [ω' (e q)] - [ω (e q)]` for the conductance
changes, `σ q = 0` at the unchanged positions. For a bond `i` write `D_i h` for the increment of
`h` across `i`, and let `K i j = D_i G b_j` be the mixed kernel of `ω`, for an inverse `G` of the
Laplacian of `ω`. Applying `D_i` to the flip formula `h' = h - ∑_q σ q (D_{e q} h') G b_{e q}`
gives, for every bond `i` at whose endpoints the flip formula holds,

  `D_i h' + ∑_q K i (e q) σ q D_{e q} h' = D_i h`.

At the positions `i = e p` this is the drop system `(I + K diag σ) z = w` for the drops
`z = D h'` after and `w = D h` before the change. We record it

* with the killed inverse `G_D` on a finite set `D` (`dropSystem_dirichlet`,
  `dropSystem_killedPotential`), which is finite linear algebra, for the killed kernel
  `K^D i j = D_i G_D b_j` and the killed kernel `K'^D` of `ω'` (`dropSystem_killedKernel`);
* for the potentials `G f`, `G' f` of a neutral charge given by normalized Green functions `g`,
  `g'` of `ω`, `ω'` with the same infinite cluster (`dropSystem_greenFunction`), for the mixed
  kernel `K' i j = D_i G' b_j` of `ω'` (`dropSystem_mixedKernel`), and for the increments
  `ξ = D Φ`, `ξ' = D Φ'` of coordinate lifts (`dropSystem_lift`), whose flip formula holds up to
  a constant, which does not affect increments.

Finally, the bypass bound on the diagonal: if the endpoints of a changed position are joined by
an open walk of length at most `B` not using it, then `1 + K j j σ j ≥ 1 / (1 + B)`. Indeed
`σ j = -1` for a closed position and `K j j ≤ B / (1 + B)` by parallel resistances, while
`σ j = 1` for an opened one and `K j j ≥ 0` is an effective resistance
(`one_div_le_one_add_killedKernel_mul_flipSign`,
`IsNormalizedGreenFunction.one_div_le_one_add_mixedKernel_mul_flipSign`).

## Main definitions

* `SandpileBall.killedKernel ω D i j`: the killed kernel `D_i G_D b_j`.
* `SandpileBall.mixedKernel g i j`: the mixed kernel `D_i G b_j` of a Green function `g`.
* `SandpileBall.bondIncr Φ j`: the increment of a vector-valued function across `j`.
-/

open Filter Topology Finset Function

namespace SandpileBall

variable {d : ℕ}

/-- The killed kernel `K^D i j = D_i G_D b_j` of a finite set `D`. -/
noncomputable def killedKernel (ω : Config d) (D : Finset (Site d)) (i j : Bond d) : ℝ :=
  bondDiff (killedPotential ω D (bondDipole j)) i

/-- The mixed kernel `K i j = D_i G b_j = g(x_i, x_j) - g(y_i, x_j) - g(x_i, y_j) + g(y_i, y_j)`
of a Green function `g`, for bonds `i = (x_i, k)`, `y_i = x_i + e_k`, and `j = (x_j, l)`,
`y_j = x_j + e_l`. -/
noncomputable def mixedKernel (g : Site d → Site d → ℝ) (i j : Bond d) : ℝ :=
  bondDiff (fun z => g z j.1 - g z (j.1 + unitVec j.2)) i

/-- The increment `Φ x - Φ (x + eᵢ)` of a function with values in a group across the bond
`(x, i)`. -/
def bondIncr {E : Type*} [AddCommGroup E] (Φ : Site d → E) (j : Bond d) : E :=
  Φ j.1 - Φ (j.1 + unitVec j.2)

@[simp]
lemma bondIncr_eq_bondDiff (h : Site d → ℝ) (j : Bond d) : bondIncr h j = bondDiff h j :=
  rfl

/-- A conductance change lies in `[-1, 1]`. -/
lemma abs_flipSign_le_one (ω ω' : Config d) (j : Bond d) : |flipSign ω ω' j| ≤ 1 := by
  unfold flipSign
  split_ifs <;> norm_num

/-! ### Differencing the flip formula -/

section Differencing

variable {ι : Type*} [Fintype ι] {e : ι → Bond d}

/-- **Differencing the flip formula.** Let `e` be injective. If
`Φ' = Φ - ∑_{j ∈ e(ι)} (σ j U j) (D_j Φ') + c` at both endpoints of the bond `i`, then
`D_i Φ' + ∑_q (D_i U (e q)) σ (e q) D_{e q} Φ' = D_i Φ`. -/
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

/-- **Differencing the flip formula, scalar version.** Let `e` be injective. If
`H' = H - ∑_{j ∈ e(ι)} σ j (D_j H') U j + c` at both endpoints of the bond `i`, then
`D_i H' + ∑_q (D_i U (e q)) σ (e q) D_{e q} H' = D_i H`. -/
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

/-! ### The killed inverse -/

section Dirichlet

variable {ι : Type*} [Fintype ι] {e : ι → Bond d} {ω ω' : Config d} {D : Finset (Site d)}

/-- **Drop system, Dirichlet version.** Let `D` be a finite set of sites of the infinite cluster
of `ω`, and let `ω'` agree with `ω` off the range of the injective family `e`. If `H` and `H'`
agree off `D` and `L_{ω'} H' = L_ω H` on `D`, then for every bond `i`,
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

/-- **Drop system for killed potentials.** Let `D` be a finite set of sites of the infinite
clusters of `ω` and `ω'`, which agree off the range of the injective family `e`. Then the killed
potentials of a charge `f` satisfy, for every bond `i`,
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

/-- **Drop system for the killed kernels.** Under the hypotheses of
`dropSystem_killedPotential`, the killed kernels `K^D` of `ω` and `K'^D` of `ω'` satisfy, for all
bonds `i` and `j`, `K'^D i j + ∑_q K^D i (e q) σ q K'^D (e q) j = K^D i j`. -/
theorem dropSystem_killedKernel (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hD' : (D : Set (Site d)) ⊆ infiniteCluster ω') (he : Injective e)
    (hJ : ∀ j ∉ Set.range e, ω' j = ω j) (i j : Bond d) :
    killedKernel ω' D i j + ∑ q, killedKernel ω D i (e q) * flipSign ω ω' (e q) *
      killedKernel ω' D (e q) j = killedKernel ω D i j :=
  dropSystem_killedPotential hD hD' he hJ (bondDipole j) i

/-- **The bypass bound, killed inverse.** Let `D` be a finite set of sites of the infinite
cluster of `ω` containing the endpoints of the bond `j`, and let `B ≥ 0`. If, when `j` is open in
`ω` and closed in `ω'`, its endpoints are joined by an open walk of length at most `B` inside
`D` not using `j`, then `1 / (1 + B) ≤ 1 + K^D j j σ j`. -/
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

/-! ### Green functions -/

section Green

variable {ι : Type*} [Fintype ι] {e : ι → Bond d} {ω ω' : Config d} {a : ℝ}
  {g g' : Site d → Site d → ℝ}

/-- **Drop system for Green potentials.** In dimension `d ≥ 2`, let `g`, `g'` be normalized Green
functions of `ω`, `ω'`, which have the same infinite cluster `V` and agree off the range of the
injective family `e` of bonds with endpoints in `V`. Let `f` be a neutral charge carried by a
finite set `S ⊆ V`, and `u = ∑_y g(·, y) f y`, `u' = ∑_y g'(·, y) f y`. Then for every bond `i`
with endpoints in `V`, `D_i u' + ∑_q K i (e q) σ q D_{e q} u' = D_i u`, where `K = mixedKernel g`.
-/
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

/-- **Drop system for the mixed kernels.** Under the hypotheses of `dropSystem_greenFunction`
on `g`, `g'`, `ω`, `ω'` and `e`, the mixed kernels `K = mixedKernel g` and `K' = mixedKernel g'`
satisfy `K' i j + ∑_q K i (e q) σ q K' (e q) j = K i j` for all bonds `i`, `j` with endpoints
in `V`. -/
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

/-- **Drop system for coordinate lifts.** In dimension `d ≥ 2`, let `g` be a normalized Green
function of `ω` with the Green asymptotics, and `z` a center all of whose scales `s ≥ T₀` are
good for `ω`. Let `ω'` have the same infinite cluster `V` and agree with `ω` off the range of
the injective family `e` of bonds with endpoints in `V`, and let `Φ`, `Φ'` be coordinate lifts
for `ω`, `ω'`. Then for every bond `i` with endpoints in `V`,
`ξ' i + ∑_q K i (e q) σ q ξ' (e q) = ξ i`, where `ξ = D Φ`, `ξ' = D Φ'` and `K = mixedKernel g`.
-/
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

/-- The diagonal of the mixed kernel is nonnegative: `K j j = D_j G b_j` is the effective
resistance between the endpoints of `j`, the limit of the killed ones. -/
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

/-- **The bypass bound, Green function.** In dimension `d ≥ 2`, let `g` be a normalized Green
function of `ω`, let the endpoints of the bond `j` lie in the infinite cluster, and let `B ≥ 0`.
If, when `j` is open in `ω` and closed in `ω'`, its endpoints are joined by an open walk of
length at most `B` not using `j`, then `1 / (1 + B) ≤ 1 + K j j σ j` for `K = mixedKernel g`. -/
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
