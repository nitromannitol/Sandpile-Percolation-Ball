/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/Liouville.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Connectivity
import RandomSandpile.Periodic.Coordinates
import RandomSandpile.Periodic.Existence
import Mathlib.Topology.Order.Basic


open SandpileBall

/-!
# Liouville theorem, uniqueness of the Green matrix, and quadratic growth

Let `G` be a `ℤ^d`-periodic directed multigraph (`d ≥ 1`) that is connected when directions are
forgotten, balanced at each type, and has total shift zero.

## Main results

* `PeriodicGraph.eq_zero_of_laplacian_eq_zero_of_tendsto_cofinite`: an `L`-harmonic real function
  on `ℤ^d × F` tending to `0` along `cofinite` is identically zero.
* `PeriodicGraph.eq_of_neg_laplacian_eq_delta_of_sub_tendsto_cofinite`,
  `PeriodicGraph.green_eq_of_sub_tendsto_cofinite`: uniqueness of the Green matrix: two functions
  satisfying `-L g = δ_y` whose difference tends to `0` along `cofinite` are equal.
* `PeriodicGraph.lazyStep`: the lazy walk operator `P = I + λ⁻¹ L`.
* `PeriodicGraph.exists_quadratic_growth`: quadratic growth of the odometer in harmonic
  coordinates: away from the source, from any vertex with `u x > 0` there is a vertex `y` in the
  annulus `r ≤ ‖h(y) - h(x)‖ ≤ r + J` with `u y ≥ u x + κ r²`.
-/

namespace RandomSandpile

namespace PeriodicGraph

open Filter Topology

variable {d : ℕ} {F A : Type*} [Fintype A] [DecidableEq F]

/-! ### Algebraic properties of the Laplacian -/

section Algebra

variable (G : PeriodicGraph d F A)

theorem laplacian_neg {M : Type*} [AddCommGroup M] (q : Site d × F → M) :
    G.laplacian (-q) = -G.laplacian q := by
  funext x
  simp only [laplacian, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by abel

theorem laplacian_sub {M : Type*} [AddCommGroup M] (p q : Site d × F → M) :
    G.laplacian (p - q) = G.laplacian p - G.laplacian q := by
  funext x
  simp only [laplacian, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by abel

theorem laplacian_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r : R)
    (q : Site d × F → M) : G.laplacian (r • q) = r • G.laplacian q := by
  funext x
  simp only [laplacian, Pi.smul_apply, Finset.smul_sum, smul_sub]

theorem laplacian_const {M : Type*} [AddCommGroup M] (m : M) :
    G.laplacian (fun _ => m) = 0 := by
  funext x
  simp [laplacian]

end Algebra

/-! ### Liouville theorem and uniqueness of the Green matrix -/

section Liouville

variable {G : PeriodicGraph d F A}

/-- Maximum principle along an incoming arrow: if `0 ≤ L g x` and `g` attains its global maximum
`M` at `x`, then `g` also equals `M` at every vertex with an arrow into `x`. -/
theorem eq_of_laplacian_nonneg_of_le {g : Site d × F → ℝ} {x y : Site d × F} {M : ℝ}
    (hL : 0 ≤ G.laplacian g x) (hM : ∀ z, g z ≤ M) (hx : g x = M) (hyx : G.Arrow y x) :
    g y = M := by
  obtain ⟨a, hsrc, htgt, hshift⟩ := hyx
  have ha : a ∈ Finset.univ.filter (fun b => G.tgt b = x.2) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, htgt⟩
  have hnp : ∀ b ∈ Finset.univ.filter (fun b => G.tgt b = x.2),
      g (x.1 - G.shift b, G.src b) - g x ≤ 0 := by
    intro b _
    rw [hx]
    linarith [hM (x.1 - G.shift b, G.src b)]
  have hle : G.laplacian g x ≤ 0 := Finset.sum_nonpos hnp
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 (le_antisymm hle hL) a ha
  have hpred : (x.1 - G.shift a, G.src a) = y :=
    Prod.ext (by rw [hshift]; exact add_sub_cancel_right _ _) hsrc
  rw [hpred, hx] at hzero
  linarith

/-- Maximum principle along an incoming arrow for `L`-harmonic functions. -/
theorem eq_of_laplacian_eq_zero_of_le {g : Site d × F → ℝ} {x y : Site d × F} {M : ℝ}
    (hL : G.laplacian g x = 0) (hM : ∀ z, g z ≤ M) (hx : g x = M) (hyx : G.Arrow y x) :
    g y = M :=
  eq_of_laplacian_nonneg_of_le hL.ge hM hx hyx

/-- An `L`-subharmonic function on a strongly connected lift that attains its global maximum is
constant. -/
theorem eq_of_laplacian_nonneg_of_isMax (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {g : Site d × F → ℝ} (hL : ∀ z, 0 ≤ G.laplacian g z) {x : Site d × F}
    (hx : ∀ z, g z ≤ g x) (y : Site d × F) : g y = g x := by
  have key : ∀ u v : Site d × F, Relation.ReflTransGen G.Arrow u v → g v = g x → g u = g x := by
    intro u v huv
    induction huv with
    | refl => exact id
    | @tail w z _ hwz ih =>
      intro hz
      exact ih (eq_of_laplacian_nonneg_of_le (hL z) hx hz hwz)
  exact key y x (G.reflTransGen_arrow hc hb hd y x) rfl

/-- An `L`-harmonic function on a strongly connected lift that attains its global maximum is
constant. -/
theorem eq_of_laplacian_eq_zero_of_isMax (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {g : Site d × F → ℝ} (hL : G.laplacian g = 0) {x : Site d × F}
    (hx : ∀ z, g z ≤ g x) (y : Site d × F) : g y = g x :=
  eq_of_laplacian_nonneg_of_isMax hc hb hd (fun z => (congrFun hL z).ge) hx y

/-- An `L`-subharmonic real function tending to `0` along `cofinite` is nonpositive: if it were
positive at some vertex it would attain a positive maximum, hence be constant by strong
connectivity, contradicting convergence to `0` on the infinite vertex set. -/
theorem le_zero_of_laplacian_nonneg_of_tendsto_cofinite (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {g : Site d × F → ℝ} (hL : ∀ z, 0 ≤ G.laplacian g z)
    (ht : Tendsto g cofinite (𝓝 0)) (x₀ : Site d × F) : g x₀ ≤ 0 := by
  by_contra h
  push Not at h
  have hev : ∀ᶠ z in cofinite, g z < g x₀ := ht.eventually (Iio_mem_nhds h)
  have hfin : {z : Site d × F | g x₀ ≤ g z}.Finite := by
    have h1 : {z : Site d × F | ¬ g z < g x₀}.Finite := mem_cofinite.1 hev
    refine h1.subset fun z hz => ?_
    exact not_lt.2 hz
  have hne : hfin.toFinset.Nonempty := ⟨x₀, hfin.mem_toFinset.2 (show g x₀ ≤ g x₀ from le_rfl)⟩
  obtain ⟨x, hxS, hxMax⟩ := hfin.toFinset.exists_max_image g hne
  have hgx₀ : g x₀ ≤ g x := hfin.mem_toFinset.1 hxS
  have hmax : ∀ z, g z ≤ g x := by
    intro z
    by_cases hz : g x₀ ≤ g z
    · exact hxMax z (hfin.mem_toFinset.2 hz)
    · linarith
  have hconst : ∀ z, g z = g x := eq_of_laplacian_nonneg_of_isMax hc hb hd hL hmax
  have : Infinite (Site d × F) := infinite_vertices hpos x₀
  obtain ⟨z, hz⟩ := hev.exists
  linarith [hconst z]

/-- An `L`-superharmonic real function (`L g ≤ 0`) tending to `0` along `cofinite` is
nonnegative. -/
theorem nonneg_of_laplacian_nonpos_of_tendsto_cofinite (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {g : Site d × F → ℝ} (hL : ∀ z, G.laplacian g z ≤ 0)
    (ht : Tendsto g cofinite (𝓝 0)) (x₀ : Site d × F) : 0 ≤ g x₀ := by
  have hLneg : ∀ z, 0 ≤ G.laplacian (-g) z := fun z => by
    rw [G.laplacian_neg, Pi.neg_apply]
    linarith [hL z]
  have htneg : Tendsto (-g) cofinite (𝓝 0) := by
    change Tendsto (fun z => -g z) cofinite (𝓝 0)
    simpa only [neg_zero] using ht.neg
  have hle := le_zero_of_laplacian_nonneg_of_tendsto_cofinite hc hb hd hpos hLneg htneg x₀
  simp only [Pi.neg_apply] at hle
  linarith

/-- Every column of a Green matrix tending to `0` at infinity (`-L g = δ_y`, `g → 0`) is
nonnegative. -/
theorem nonneg_of_neg_laplacian_eq_delta_of_tendsto_cofinite (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) (hpos : 0 < d) {y : Site d × F}
    {g : Site d × F → ℝ} (hL : ∀ x, -G.laplacian g x = if x = y then 1 else 0)
    (ht : Tendsto g cofinite (𝓝 0)) (x₀ : Site d × F) : 0 ≤ g x₀ := by
  refine nonneg_of_laplacian_nonpos_of_tendsto_cofinite hc hb hd hpos (fun z => ?_) ht x₀
  have hz := hL z
  split_ifs at hz <;> linarith

/-- An `L`-harmonic real function tending to `0` along `cofinite` is nonpositive. -/
theorem le_zero_of_laplacian_eq_zero_of_tendsto_cofinite (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {g : Site d × F → ℝ} (hL : G.laplacian g = 0)
    (ht : Tendsto g cofinite (𝓝 0)) (x₀ : Site d × F) : g x₀ ≤ 0 :=
  le_zero_of_laplacian_nonneg_of_tendsto_cofinite hc hb hd hpos (fun z => (congrFun hL z).ge) ht x₀

/-- **Liouville theorem at infinity.** An `L`-harmonic real function on `ℤ^d × F` (`d ≥ 1`)
tending to `0` along `cofinite` is identically zero. -/
theorem eq_zero_of_laplacian_eq_zero_of_tendsto_cofinite (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {g : Site d × F → ℝ} (hL : G.laplacian g = 0)
    (ht : Tendsto g cofinite (𝓝 0)) : g = 0 := by
  funext x
  have hle : g x ≤ 0 := le_zero_of_laplacian_eq_zero_of_tendsto_cofinite hc hb hd hpos hL ht x
  have hLneg : G.laplacian (-g) = 0 := by rw [G.laplacian_neg, hL, neg_zero]
  have htneg : Tendsto (-g) cofinite (𝓝 0) := by
    change Tendsto (fun z => -g z) cofinite (𝓝 0)
    simpa only [neg_zero] using ht.neg
  have hge : -g x ≤ 0 :=
    le_zero_of_laplacian_eq_zero_of_tendsto_cofinite hc hb hd hpos hLneg htneg x
  simp only [Pi.zero_apply]
  linarith

/-- Two real functions with the same incoming Laplacian whose difference tends to `0` along
`cofinite` are equal. -/
theorem eq_of_laplacian_eq_of_sub_tendsto_cofinite (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {g₁ g₂ : Site d × F → ℝ}
    (hL : G.laplacian g₁ = G.laplacian g₂) (ht : Tendsto (g₁ - g₂) cofinite (𝓝 0)) :
    g₁ = g₂ := by
  have hsub : G.laplacian (g₁ - g₂) = 0 := by rw [G.laplacian_sub, hL, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_laplacian_eq_zero_of_tendsto_cofinite hc hb hd hpos hsub ht)

/-- **Uniqueness of the Green matrix (column form).** Two functions satisfying `-L g = δ_y` whose
difference tends to `0` along `cofinite` are equal. -/
theorem eq_of_neg_laplacian_eq_delta_of_sub_tendsto_cofinite (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) (hpos : 0 < d) {y : Site d × F}
    {g₁ g₂ : Site d × F → ℝ}
    (h₁ : ∀ x, -G.laplacian g₁ x = if x = y then 1 else 0)
    (h₂ : ∀ x, -G.laplacian g₂ x = if x = y then 1 else 0)
    (ht : Tendsto (fun x => g₁ x - g₂ x) cofinite (𝓝 0)) : g₁ = g₂ := by
  refine eq_of_laplacian_eq_of_sub_tendsto_cofinite hc hb hd hpos ?_ ht
  funext x
  have e1 := h₁ x
  have e2 := h₂ x
  linarith

/-- **Uniqueness of the Green matrix.** Two kernels `Γ₁, Γ₂ : (ℤ^d × F) × (ℤ^d × F) → ℝ`
satisfying `-L_x Γ(x, y) = δ_y(x)` whose difference tends to `0` along `cofinite` in `x` for every
`y` are equal. -/
theorem green_eq_of_sub_tendsto_cofinite (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {Γ₁ Γ₂ : Site d × F → Site d × F → ℝ}
    (h₁ : ∀ y x, -G.laplacian (fun z => Γ₁ z y) x = if x = y then 1 else 0)
    (h₂ : ∀ y x, -G.laplacian (fun z => Γ₂ z y) x = if x = y then 1 else 0)
    (ht : ∀ y, Tendsto (fun x => Γ₁ x y - Γ₂ x y) cofinite (𝓝 0)) : Γ₁ = Γ₂ := by
  funext x y
  exact congrFun
    (eq_of_neg_laplacian_eq_delta_of_sub_tendsto_cofinite hc hb hd hpos (h₁ y) (h₂ y) (ht y)) x

end Liouville

/-! ### The lazy walk operator `P = I + λ⁻¹ L` -/

section LazyWalk

variable (G : PeriodicGraph d F A)

/-- The lazy walk operator `P f = f + λ⁻¹ L f` associated with the incoming Laplacian. -/
noncomputable def lazyStep (lam : ℝ) (f : Site d × F → ℝ) (x : Site d × F) : ℝ :=
  f x + lam⁻¹ * G.laplacian f x

theorem lazyStep_add (lam : ℝ) (f g : Site d × F → ℝ) :
    G.lazyStep lam (f + g) = G.lazyStep lam f + G.lazyStep lam g := by
  funext x
  simp only [lazyStep, Pi.add_apply, G.laplacian_add]
  ring

theorem lazyStep_sub (lam : ℝ) (f g : Site d × F → ℝ) :
    G.lazyStep lam (f - g) = G.lazyStep lam f - G.lazyStep lam g := by
  funext x
  simp only [lazyStep, Pi.sub_apply, G.laplacian_sub]
  ring

theorem lazyStep_smul (lam r : ℝ) (f : Site d × F → ℝ) :
    G.lazyStep lam (r • f) = r • G.lazyStep lam f := by
  funext x
  simp only [lazyStep, Pi.smul_apply, smul_eq_mul, G.laplacian_smul]
  ring

theorem lazyStep_const (lam m : ℝ) :
    G.lazyStep lam (fun _ => m) = fun _ => m := by
  funext x
  simp [lazyStep, G.laplacian_const]

theorem lazyStep_eq_self_of_laplacian_eq_zero (lam : ℝ) {f : Site d × F → ℝ}
    (hf : G.laplacian f = 0) : G.lazyStep lam f = f := by
  funext x
  simp [lazyStep, hf]

theorem lazyStep_eq_weighted_sum (lam : ℝ) (f : Site d × F → ℝ) (x : Site d × F) :
    G.lazyStep lam f x =
      (1 - lam⁻¹ * (G.inDeg x.2 : ℝ)) * f x +
        lam⁻¹ * ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
          f (x.1 - G.shift a, G.src a) := by
  unfold lazyStep laplacian inDeg
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

theorem lazyStep_iterate_add (lam : ℝ) (f g : Site d × F → ℝ) (t : ℕ) :
    (G.lazyStep lam)^[t] (f + g) = (G.lazyStep lam)^[t] f + (G.lazyStep lam)^[t] g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, G.lazyStep_add]

theorem lazyStep_iterate_sub (lam : ℝ) (f g : Site d × F → ℝ) (t : ℕ) :
    (G.lazyStep lam)^[t] (f - g) = (G.lazyStep lam)^[t] f - (G.lazyStep lam)^[t] g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, G.lazyStep_sub]

theorem lazyStep_iterate_smul (lam r : ℝ) (f : Site d × F → ℝ) (t : ℕ) :
    (G.lazyStep lam)^[t] (r • f) = r • (G.lazyStep lam)^[t] f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, G.lazyStep_smul]

theorem lazyStep_iterate_const (lam m : ℝ) (t : ℕ) :
    (G.lazyStep lam)^[t] (fun _ => m) = fun _ => m := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, G.lazyStep_const]

theorem lazyStep_iterate_eq_self_of_laplacian_eq_zero (lam : ℝ) {f : Site d × F → ℝ}
    (hf : G.laplacian f = 0) (t : ℕ) : (G.lazyStep lam)^[t] f = f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, G.lazyStep_eq_self_of_laplacian_eq_zero lam hf]

theorem lazyStep_iterate_finset_sum {ι : Type*} (s : Finset ι) (lam : ℝ)
    (f : ι → Site d × F → ℝ) (t : ℕ) (x : Site d × F) :
    (G.lazyStep lam)^[t] (fun w => ∑ i ∈ s, f i w) x =
      ∑ i ∈ s, (G.lazyStep lam)^[t] (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [G.lazyStep_iterate_const]
  | @insert i s hi ih =>
    have hfun : (fun w => ∑ j ∈ insert i s, f j w) = f i + fun w => ∑ j ∈ s, f j w := by
      funext w
      simp [Finset.sum_insert hi]
    rw [hfun, G.lazyStep_iterate_add, Pi.add_apply, ih, Finset.sum_insert hi]

/-- Telescoping identity: `(P^s - I) f = λ⁻¹ ∑_{t < s} P^t (L f)`. -/
theorem lazyStep_iterate_sub_self (lam : ℝ) (f : Site d × F → ℝ) (s : ℕ) (x : Site d × F) :
    (G.lazyStep lam)^[s] f x - f x =
      lam⁻¹ * ∑ t ∈ Finset.range s, (G.lazyStep lam)^[t] (G.laplacian f) x := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : G.lazyStep lam f - f = lam⁻¹ • G.laplacian f := by
      funext w
      simp [lazyStep]
    have hdiff : (G.lazyStep lam)^[s + 1] f x - (G.lazyStep lam)^[s] f x =
        lam⁻¹ * (G.lazyStep lam)^[s] (G.laplacian f) x := by
      rw [Function.iterate_succ_apply, ← Pi.sub_apply, ← G.lazyStep_iterate_sub, hstep,
        G.lazyStep_iterate_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_range_succ, mul_add]
    linarith

variable {G}

theorem one_sub_inv_mul_inDeg_nonneg {lam : ℝ} (hlam : (Fintype.card A : ℝ) < lam) (i : F) :
    0 ≤ 1 - lam⁻¹ * (G.inDeg i : ℝ) := by
  have hpos : 0 < lam := lt_of_le_of_lt (Nat.cast_nonneg _) hlam
  have hin : (G.inDeg i : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have hle : lam⁻¹ * (G.inDeg i : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hpos, mul_one]
    linarith
  linarith

theorem lazyStep_nonneg_of_arrow {lam : ℝ} (hlam : (Fintype.card A : ℝ) < lam)
    {f : Site d × F → ℝ} {x : Site d × F} (hx : 0 ≤ f x) (harr : ∀ y, G.Arrow y x → 0 ≤ f y) :
    0 ≤ G.lazyStep lam f x := by
  have hpos : 0 < lam := lt_of_le_of_lt (Nat.cast_nonneg _) hlam
  rw [G.lazyStep_eq_weighted_sum]
  refine add_nonneg (mul_nonneg (one_sub_inv_mul_inDeg_nonneg hlam x.2) hx) ?_
  refine mul_nonneg (inv_nonneg.2 hpos.le) (Finset.sum_nonneg fun a ha => ?_)
  exact harr _ ⟨a, rfl, (Finset.mem_filter.1 ha).2, (sub_add_cancel _ _).symm⟩

theorem inv_mul_le_lazyStep_of_arrow {lam : ℝ} (hlam : (Fintype.card A : ℝ) < lam)
    {f : Site d × F → ℝ} {v x : Site d × F} (hx : 0 ≤ f x) (harr : ∀ y, G.Arrow y x → 0 ≤ f y)
    (hvx : G.Arrow v x) : lam⁻¹ * f v ≤ G.lazyStep lam f x := by
  have hpos : 0 < lam := lt_of_le_of_lt (Nat.cast_nonneg _) hlam
  rw [G.lazyStep_eq_weighted_sum]
  have h1 : 0 ≤ (1 - lam⁻¹ * (G.inDeg x.2 : ℝ)) * f x :=
    mul_nonneg (one_sub_inv_mul_inDeg_nonneg hlam x.2) hx
  obtain ⟨a₀, hsrc, htgt, hshift⟩ := hvx
  have ha₀ : a₀ ∈ Finset.univ.filter (fun a => G.tgt a = x.2) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, htgt⟩
  have hpred : (x.1 - G.shift a₀, G.src a₀) = v :=
    Prod.ext (by rw [hshift]; exact add_sub_cancel_right _ _) hsrc
  have hsingle : f v ≤ ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
      f (x.1 - G.shift a, G.src a) := by
    have hnn : ∀ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
        0 ≤ f (x.1 - G.shift a, G.src a) := fun a ha =>
      harr _ ⟨a, rfl, (Finset.mem_filter.1 ha).2, (sub_add_cancel _ _).symm⟩
    simpa [hpred] using Finset.single_le_sum hnn ha₀
  have h2 : lam⁻¹ * f v ≤ lam⁻¹ * ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
      f (x.1 - G.shift a, G.src a) := mul_le_mul_of_nonneg_left hsingle (inv_nonneg.2 hpos.le)
  linarith

theorem ballUpTo_mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (z : Site d × F) :
    G.ballUpTo t₁ z ⊆ G.ballUpTo t₂ z := by
  intro w hw
  obtain ⟨j, hj, hwalk⟩ := mem_ballUpTo.1 hw
  exact mem_ballUpTo.2 ⟨j, hj.trans ht, hwalk⟩

theorem mem_ballUpTo_succ_of_arrow {t : ℕ} {u w z : Site d × F} (hwz : G.Arrow w z)
    (hu : u ∈ G.ballUpTo t w) : u ∈ G.ballUpTo (t + 1) z := by
  obtain ⟨j, hj, hwalk⟩ := mem_ballUpTo.1 hu
  exact mem_ballUpTo.2 ⟨j + 1, Nat.add_le_add_right hj 1, hwalk.trans hwz.arrowWalk_one⟩

theorem mem_ballUpTo_succ_of_arrow_left {t : ℕ} {y w z : Site d × F} (hyw : G.Arrow y w)
    (hw : w ∈ G.ballUpTo t z) : y ∈ G.ballUpTo (t + 1) z := by
  obtain ⟨j, hj, hwalk⟩ := mem_ballUpTo.1 hw
  exact mem_ballUpTo.2 ⟨j + 1, Nat.add_le_add_right hj 1, ⟨w, hyw, hwalk⟩⟩

/-- Local nonnegativity of the `t`-step lazy walk: if `f ≥ 0` on all vertices reaching `z` in at
most `t` arrows, then `P^t f z ≥ 0`. -/
theorem lazyStep_iterate_nonneg_of_ballUpTo {lam : ℝ} (hlam : (Fintype.card A : ℝ) < lam)
    {f : Site d × F → ℝ} {t : ℕ} {z : Site d × F}
    (hf : ∀ w ∈ G.ballUpTo t z, 0 ≤ f w) : 0 ≤ (G.lazyStep lam)^[t] f z := by
  induction t generalizing z with
  | zero =>
    exact hf z (mem_ballUpTo.2 ⟨0, le_rfl, rfl⟩)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine lazyStep_nonneg_of_arrow hlam ?_ ?_
    · exact ih fun w hw => hf w (ballUpTo_mono (Nat.le_succ t) z hw)
    · intro y hyz
      exact ih fun w hw => hf w (mem_ballUpTo_succ_of_arrow hyz hw)

/-- Local monotonicity of the `t`-step lazy walk. -/
theorem lazyStep_iterate_mono_of_ballUpTo {lam : ℝ} (hlam : (Fintype.card A : ℝ) < lam)
    {f g : Site d × F → ℝ} {t : ℕ} {z : Site d × F}
    (hfg : ∀ w ∈ G.ballUpTo t z, f w ≤ g w) :
    (G.lazyStep lam)^[t] f z ≤ (G.lazyStep lam)^[t] g z := by
  have h := lazyStep_iterate_nonneg_of_ballUpTo hlam (f := g - f) (t := t) (z := z)
    fun w hw => sub_nonneg.2 (hfg w hw)
  rw [G.lazyStep_iterate_sub, Pi.sub_apply] at h
  linarith

/-- Local maximum bound for the `t`-step lazy walk. -/
theorem lazyStep_iterate_le_const_of_ballUpTo {lam : ℝ} (hlam : (Fintype.card A : ℝ) < lam)
    {f : Site d × F → ℝ} {t : ℕ} {z : Site d × F} {M : ℝ}
    (hf : ∀ w ∈ G.ballUpTo t z, f w ≤ M) : (G.lazyStep lam)^[t] f z ≤ M := by
  simpa [G.lazyStep_iterate_const] using
    lazyStep_iterate_mono_of_ballUpTo hlam (g := fun _ => M) hf

/-- Reaching a vertex `v` from `z` in `t` incoming steps has probability at least `λ⁻ᵗ`. -/
theorem inv_pow_mul_le_lazyStep_iterate {lam : ℝ} (hlam : (Fintype.card A : ℝ) < lam)
    {f : Site d × F → ℝ} {t : ℕ} {v z : Site d × F}
    (hf : ∀ w ∈ G.ballUpTo t z, 0 ≤ f w) (hw : G.ArrowWalk t v z) :
    lam⁻¹ ^ t * f v ≤ (G.lazyStep lam)^[t] f z := by
  have hpos : 0 < lam := lt_of_le_of_lt (Nat.cast_nonneg _) hlam
  induction t generalizing f v with
  | zero =>
    obtain rfl : v = z := hw
    simp
  | succ t ih =>
    obtain ⟨u, hvu, huz⟩ := hw
    rw [Function.iterate_succ_apply]
    have hPf_nn : ∀ w ∈ G.ballUpTo t z, 0 ≤ G.lazyStep lam f w := by
      intro w hw'
      refine lazyStep_nonneg_of_arrow hlam
        (hf w (ballUpTo_mono (Nat.le_succ t) z hw'))
        fun y hyw => hf y (mem_ballUpTo_succ_of_arrow_left hyw hw')
    have h1 := ih hPf_nn huz
    have hu_mem : u ∈ G.ballUpTo t z := mem_ballUpTo.2 ⟨t, le_rfl, huz⟩
    have h2 : lam⁻¹ * f v ≤ G.lazyStep lam f u :=
      inv_mul_le_lazyStep_of_arrow hlam
        (hf u (ballUpTo_mono (Nat.le_succ t) z hu_mem))
        (fun y hyu => hf y (mem_ballUpTo_succ_of_arrow_left hyu hu_mem)) hvu
    have h3 : lam⁻¹ ^ t * (lam⁻¹ * f v) ≤ lam⁻¹ ^ t * G.lazyStep lam f u :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.2 hpos.le) t)
    calc lam⁻¹ ^ (t + 1) * f v = lam⁻¹ ^ t * (lam⁻¹ * f v) := by rw [pow_succ]; ring
      _ ≤ lam⁻¹ ^ t * G.lazyStep lam f u := h3
      _ ≤ (G.lazyStep lam)^[t] (G.lazyStep lam f) z := h1

end LazyWalk

/-! ### Harmonic coordinates in Euclidean space and the quadratic bound -/

section HarmonicEuclidean

omit [Fintype A] [DecidableEq F] in
/-- The harmonic coordinates `h (k, i) = k + c i` viewed as a point of Euclidean space `ℝ^d`. -/
noncomputable def harmonicPoint (c : F → Fin d → ℝ) (x : Site d × F) : Space d :=
  WithLp.toLp 2 (harmonicMap c x)

/-- A bound on the Euclidean displacement of `h` along any single arrow. -/
noncomputable def harmonicStepBound (G : PeriodicGraph d F A) (c : F → Fin d → ℝ) : ℝ :=
  ∑ a : A, ‖WithLp.toLp 2 (G.arrowVec c a)‖

omit [DecidableEq F] in
theorem harmonicStepBound_nonneg (G : PeriodicGraph d F A) (c : F → Fin d → ℝ) :
    0 ≤ G.harmonicStepBound c :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq F] in
theorem norm_harmonicPoint_sub_le_of_arrow {G : PeriodicGraph d F A} (c : F → Fin d → ℝ)
    {w v : Site d × F} (h : G.Arrow w v) :
    ‖harmonicPoint c w - harmonicPoint c v‖ ≤ G.harmonicStepBound c := by
  obtain ⟨a, h1, h2, h3⟩ := h
  have heq : harmonicPoint c v - harmonicPoint c w = WithLp.toLp 2 (G.arrowVec c a) := by
    ext j
    have := congrFun (G.harmonicMap_arrow c h1 h2 h3) j
    simp only [harmonicPoint, PiLp.sub_apply, Pi.add_apply] at this ⊢
    linarith
  rw [norm_sub_rev, heq]
  exact Finset.single_le_sum (f := fun b => ‖WithLp.toLp 2 (G.arrowVec c b)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

omit [DecidableEq F] in
theorem norm_harmonicPoint_sub_le_of_arrowWalk {G : PeriodicGraph d F A} (c : F → Fin d → ℝ)
    {j : ℕ} {w z : Site d × F} (h : G.ArrowWalk j w z) :
    ‖harmonicPoint c w - harmonicPoint c z‖ ≤ (j : ℝ) * G.harmonicStepBound c := by
  induction j generalizing w with
  | zero =>
    obtain rfl : w = z := h
    simp
  | succ j ih =>
    obtain ⟨u, hwu, huz⟩ := h
    have h1 := norm_harmonicPoint_sub_le_of_arrow c hwu
    have h2 := ih huz
    have htri : ‖harmonicPoint c w - harmonicPoint c z‖ ≤
        ‖harmonicPoint c w - harmonicPoint c u‖ + ‖harmonicPoint c u - harmonicPoint c z‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (harmonicPoint c w - harmonicPoint c u) (harmonicPoint c u - harmonicPoint c z)
    push_cast
    linarith

theorem norm_harmonicPoint_sub_le_of_mem_ballUpTo {G : PeriodicGraph d F A} (c : F → Fin d → ℝ)
    {s : ℕ} {w z : Site d × F} (hw : w ∈ G.ballUpTo s z) :
    ‖harmonicPoint c w - harmonicPoint c z‖ ≤ (s : ℝ) * G.harmonicStepBound c := by
  obtain ⟨j, hj, hwalk⟩ := mem_ballUpTo.1 hw
  have h1 := norm_harmonicPoint_sub_le_of_arrowWalk c hwalk
  have h2 : (j : ℝ) * G.harmonicStepBound c ≤ (s : ℝ) * G.harmonicStepBound c :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) (G.harmonicStepBound_nonneg c)
  exact h1.trans h2

omit [Fintype A] [DecidableEq F] in
/-- Only finitely many vertices lie within a bounded Euclidean distance in harmonic coordinates. -/
theorem finite_setOf_norm_harmonicPoint_sub_le [Finite F] (c : F → Fin d → ℝ) (x : Site d × F)
    (R : ℝ) : {y : Site d × F | ‖harmonicPoint c y - harmonicPoint c x‖ ≤ R}.Finite := by
  have := Fintype.ofFinite F
  set M : ℝ := ∑ i : F, ‖WithLp.toLp 2 (c i)‖
  have hM : ∀ i : F, ‖WithLp.toLp 2 (c i)‖ ≤ M := fun i =>
    Finset.single_le_sum (f := fun j => ‖WithLp.toLp 2 (c j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨N, hN⟩ := exists_nat_ge (R + 2 * M)
  have hfin : ((Set.univ.pi fun j : Fin d => Set.Icc (x.1 j - N) (x.1 j + N)) ×ˢ
      (Set.univ : Set F)).Finite :=
    (Set.Finite.pi fun _ => Set.finite_Icc _ _).prod Set.finite_univ
  refine hfin.subset fun y hy => ?_
  refine ⟨?_, Set.mem_univ _⟩
  intro j _
  have hdiff : toEuclidean y.1 - toEuclidean x.1 =
      (harmonicPoint c y - harmonicPoint c x) - WithLp.toLp 2 (c y.2) + WithLp.toLp 2 (c x.2) := by
    ext k
    simp only [SandpileBall.toEuclidean, harmonicPoint, harmonicMap, PiLp.sub_apply, PiLp.add_apply]
    ring
  have hnorm : ‖toEuclidean y.1 - toEuclidean x.1‖ ≤ (N : ℝ) := by
    have htri1 := norm_add_le
      ((harmonicPoint c y - harmonicPoint c x) - WithLp.toLp 2 (c y.2)) (WithLp.toLp 2 (c x.2))
    have htri2 := norm_sub_le (harmonicPoint c y - harmonicPoint c x) (WithLp.toLp 2 (c y.2))
    rw [hdiff]
    have hyR : ‖harmonicPoint c y - harmonicPoint c x‖ ≤ R := hy
    linarith [hM y.2, hM x.2]
  have hj : ‖(toEuclidean y.1 - toEuclidean x.1) j‖ ≤ (N : ℝ) :=
    (PiLp.norm_apply_le _ j).trans hnorm
  have habs : |((y.1 j - x.1 j : ℤ) : ℝ)| ≤ (N : ℝ) := by
    simpa [SandpileBall.toEuclidean, Real.norm_eq_abs] using hj
  have habsZ : |y.1 j - x.1 j| ≤ (N : ℤ) := by exact_mod_cast habs
  constructor <;> linarith [abs_le.1 habsZ]

variable {G : PeriodicGraph d F A}

theorem laplacian_harmonicMap_coord {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (j : Fin d) :
    G.laplacian (fun w => harmonicMap c w j) = 0 := by
  funext x
  have h := congrFun (hh x) j
  simpa [laplacian, Finset.sum_apply] using h

/-- Because `P h = h`, the identity `(P^s - I) ‖h - h(x)‖² (z) = P^s (‖h - h(z)‖²) (z)` holds
exactly. -/
theorem lazyStep_iterate_norm_sq_sub {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (lam : ℝ)
    (s : ℕ) (x z : Site d × F) :
    (G.lazyStep lam)^[s] (fun w => ‖harmonicPoint c w - harmonicPoint c x‖ ^ 2) z -
        ‖harmonicPoint c z - harmonicPoint c x‖ ^ 2 =
      (G.lazyStep lam)^[s] (fun w => ‖harmonicPoint c w - harmonicPoint c z‖ ^ 2) z := by
  have hexpand : (fun w => ‖harmonicPoint c w - harmonicPoint c x‖ ^ 2) =
      (fun w => ‖harmonicPoint c w - harmonicPoint c z‖ ^ 2) +
        ((fun w => ∑ j : Fin d, (2 * (harmonicMap c z j - harmonicMap c x j)) *
            (harmonicMap c w j - harmonicMap c z j)) +
          fun _ => ‖harmonicPoint c z - harmonicPoint c x‖ ^ 2) := by
    funext w
    simp only [Pi.add_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, harmonicPoint,
      PiLp.sub_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcross : (G.lazyStep lam)^[s] (fun w => ∑ j : Fin d,
      (2 * (harmonicMap c z j - harmonicMap c x j)) *
        (harmonicMap c w j - harmonicMap c z j)) z = 0 := by
    rw [G.lazyStep_iterate_finset_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hsmul : (fun w => (2 * (harmonicMap c z j - harmonicMap c x j)) *
        (harmonicMap c w j - harmonicMap c z j)) =
        (2 * (harmonicMap c z j - harmonicMap c x j)) •
          ((fun w => harmonicMap c w j) - fun _ => harmonicMap c z j) := by
      funext w
      simp [Pi.sub_apply]
    rw [hsmul, G.lazyStep_iterate_smul, G.lazyStep_iterate_sub,
      G.lazyStep_iterate_eq_self_of_laplacian_eq_zero lam (laplacian_harmonicMap_coord hh j),
      G.lazyStep_iterate_const]
    simp
  rw [hexpand, G.lazyStep_iterate_add, G.lazyStep_iterate_add, Pi.add_apply, Pi.add_apply,
    hcross, G.lazyStep_iterate_const]
  ring

/-- Quadratic growth upper bound for the squared harmonic distance under `P^s`:
`(P^s - I) ‖h - h(x)‖² (z) ≤ J²` whenever `J` bounds `s`-step displacements in `h`. -/
theorem lazyStep_iterate_norm_sq_sub_le {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {lam J : ℝ} (hlam : (Fintype.card A : ℝ) < lam) {s : ℕ}
    (hJ : (s : ℝ) * G.harmonicStepBound c ≤ J) (x z : Site d × F) :
    (G.lazyStep lam)^[s] (fun w => ‖harmonicPoint c w - harmonicPoint c x‖ ^ 2) z -
        ‖harmonicPoint c z - harmonicPoint c x‖ ^ 2 ≤ J ^ 2 := by
  rw [lazyStep_iterate_norm_sq_sub hh]
  refine lazyStep_iterate_le_const_of_ballUpTo hlam fun w hw => ?_
  have h1 := (norm_harmonicPoint_sub_le_of_mem_ballUpTo c hw).trans hJ
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

end HarmonicEuclidean

/-! ### Quadratic growth of the odometer -/

section QuadraticGrowth

variable {G : PeriodicGraph d F A}

omit [Fintype A] [DecidableEq F] in
/-- A connected periodic graph in dimension `d ≥ 1` has at least one arrow label. -/
theorem nonempty_arrow_of_pos (hc : G.IsConnected) (hpos : 0 < d) : Nonempty A := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsub := G.subsingleton_of_isEmpty hc
  obtain ⟨x₀⟩ := (hc : G.undirected.Connected).nonempty
  have : Infinite (Site d × F) := infinite_vertices hpos x₀
  exact not_subsingleton (Site d × F) hsub

/-- Away from the source, the `s`-step lazy walk strictly increases the odometer at every toppled
vertex: for `s = card A + 1` and `λ = card A + 1`, `(P^s - I) u (z) ≥ λ⁻ˢ`. -/
theorem IsOdometer.inv_pow_le_lazyStep_iterate_sub (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ}
    (hu : G.IsOdometer o n u) {z : Site d × F} (hz : 0 < u z)
    (ho : o ∉ G.ballUpTo (Fintype.card A) z) :
    (((Fintype.card A : ℝ) + 1)⁻¹) ^ (Fintype.card A + 1) ≤
      (G.lazyStep ((Fintype.card A : ℝ) + 1))^[Fintype.card A + 1] (fun w => (u w : ℝ)) z -
        (u z : ℝ) := by
  have : Nonempty A := nonempty_arrow_of_pos hc hpos
  set M := Fintype.card A
  set lam : ℝ := (M : ℝ) + 1
  have hlam : (Fintype.card A : ℝ) < lam := lt_add_one _
  have hlam_pos : 0 < lam := lt_of_le_of_lt (Nat.cast_nonneg _) hlam
  have hlam_ge : 1 ≤ lam := by
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    linarith
  have hinv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_ge
  have hLu_eq : ∀ w : Site d × F, w ≠ o →
      G.laplacian (fun v => (u v : ℝ)) w = (G.heights o n u w : ℝ) := by
    intro w hwo
    have hh : G.heights o n u w = G.laplacian (fun v => (u v : ℤ)) w := by
      simp [heights, pointMass, hwo]
    have hcast := G.laplacian_intCast (fun v => (u v : ℤ)) w
    rw [hh, hcast]
    rfl
  have hLu_nn : ∀ t ≤ M, ∀ w ∈ G.ballUpTo t z, 0 ≤ G.laplacian (fun v => (u v : ℝ)) w := by
    intro t ht w hw
    have hwo : w ≠ o := fun h => ho (h ▸ ballUpTo_mono ht z hw)
    rw [hLu_eq w hwo]
    exact Int.cast_nonneg (hu.heights_nonneg hb w)
  rw [G.lazyStep_iterate_sub_self]
  obtain ⟨j, v, hj, -, hvz, hv_pos⟩ := hu.exists_closed_walk_vertex_pos hc hb hd (Nat.ne_of_gt hz)
  set t₀ := M - j
  have ht₀_le : t₀ ≤ M := Nat.sub_le M j
  have ht₀_mem : t₀ ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le ht₀_le)
  have hsum_nn : ∀ t ∈ Finset.range (M + 1),
      0 ≤ (G.lazyStep lam)^[t] (G.laplacian (fun w => (u w : ℝ))) z := fun t ht =>
    lazyStep_iterate_nonneg_of_ballUpTo hlam (hLu_nn t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)))
  have hsingle : (G.lazyStep lam)^[t₀] (G.laplacian (fun w => (u w : ℝ))) z ≤
      ∑ t ∈ Finset.range (M + 1),
        (G.lazyStep lam)^[t] (G.laplacian (fun w => (u w : ℝ))) z :=
    Finset.single_le_sum hsum_nn ht₀_mem
  have hwalk := inv_pow_mul_le_lazyStep_iterate hlam (hLu_nn t₀ ht₀_le) hvz
  have hv_ne : v ≠ o := fun h =>
    ho (h ▸ mem_ballUpTo.2 ⟨t₀, ht₀_le, hvz⟩)
  have hLv_ge : (1 : ℝ) ≤ G.laplacian (fun w => (u w : ℝ)) v := by
    rw [hLu_eq v hv_ne]
    exact_mod_cast hv_pos
  have hpow_ge : lam⁻¹ ^ M ≤ lam⁻¹ ^ t₀ :=
    pow_le_pow_of_le_one (inv_nonneg.2 hlam_pos.le) hinv_le ht₀_le
  have hterm : lam⁻¹ ^ M ≤ (G.lazyStep lam)^[t₀] (G.laplacian (fun w => (u w : ℝ))) z := by
    calc lam⁻¹ ^ M ≤ lam⁻¹ ^ t₀ := hpow_ge
      _ = lam⁻¹ ^ t₀ * 1 := (mul_one _).symm
      _ ≤ lam⁻¹ ^ t₀ * G.laplacian (fun w => (u w : ℝ)) v :=
          mul_le_mul_of_nonneg_left hLv_ge (pow_nonneg (inv_nonneg.2 hlam_pos.le) t₀)
      _ ≤ (G.lazyStep lam)^[t₀] (G.laplacian (fun w => (u w : ℝ))) z := hwalk
  calc lam⁻¹ ^ (M + 1) = lam⁻¹ * lam⁻¹ ^ M := by rw [pow_succ']
    _ ≤ lam⁻¹ * ∑ t ∈ Finset.range (M + 1),
          (G.lazyStep lam)^[t] (G.laplacian (fun w => (u w : ℝ))) z :=
        mul_le_mul_of_nonneg_left (hterm.trans hsingle) (inv_nonneg.2 hlam_pos.le)

/-- **Quadratic growth of the odometer.** There are positive constants `κ, J` depending only on
the graph such that whenever `u` is the odometer of `n` grains at `o`, `u x > 0`, `r > 0`, and
`‖h(x) - h(o)‖ > r + J`, some vertex `y` satisfies `r ≤ ‖h(y) - h(x)‖ ≤ r + J` and
`u y ≥ u x + κ r²`. -/
theorem exists_quadratic_growth [Finite F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ κ J : ℝ, 0 < κ ∧ 0 < J ∧
      ∀ {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ}, G.IsOdometer o n u →
        ∀ {x : Site d × F} {r : ℝ}, 0 < u x → 0 < r →
          r + J < ‖harmonicPoint c x - harmonicPoint c o‖ →
          ∃ y : Site d × F,
            r ≤ ‖harmonicPoint c y - harmonicPoint c x‖ ∧
            ‖harmonicPoint c y - harmonicPoint c x‖ ≤ r + J ∧
            (u x : ℝ) + κ * r ^ 2 ≤ (u y : ℝ) := by
  set M := Fintype.card A
  set s := M + 1
  set lam : ℝ := (M : ℝ) + 1
  set J : ℝ := (s : ℝ) * G.harmonicStepBound c + 1
  set κ : ℝ := lam⁻¹ ^ s / (2 * J ^ 2)
  have hlam : (Fintype.card A : ℝ) < lam := lt_add_one _
  have hlam_pos : 0 < lam := lt_of_le_of_lt (Nat.cast_nonneg _) hlam
  have hJ_ge : 1 ≤ J := by
    have := mul_nonneg (Nat.cast_nonneg s) (G.harmonicStepBound_nonneg c)
    linarith
  have hJ_pos : 0 < J := by linarith
  have hκ_pos : 0 < κ := div_pos (pow_pos (inv_pos.2 hlam_pos) s) (by positivity)
  have hstep_le : (s : ℝ) * G.harmonicStepBound c ≤ J := by linarith
  refine ⟨κ, J, hκ_pos, hJ_pos, ?_⟩
  intro o n u hu x r hux hr hxo
  set φ : Site d × F → ℝ := fun w => (u w : ℝ) - κ * ‖harmonicPoint c w - harmonicPoint c x‖ ^ 2
  have hfin := finite_setOf_norm_harmonicPoint_sub_le c x (r + J)
  have hxT : x ∈ hfin.toFinset := hfin.mem_toFinset.2
    (show ‖harmonicPoint c x - harmonicPoint c x‖ ≤ r + J by
      rw [sub_self, norm_zero]
      linarith)
  obtain ⟨y, hyT, hyMax⟩ := hfin.toFinset.exists_max_image φ ⟨x, hxT⟩
  have hy_le : ‖harmonicPoint c y - harmonicPoint c x‖ ≤ r + J := hfin.mem_toFinset.1 hyT
  have hφ_ge : (u x : ℝ) ≤ φ y := by
    have h1 := hyMax x hxT
    simpa [φ] using h1
  have hr_le : r ≤ ‖harmonicPoint c y - harmonicPoint c x‖ := by
    by_contra hlt
    push Not at hlt
    have huy : 0 < u y := by
      have h1 : (0 : ℝ) < (u x : ℝ) := Nat.cast_pos.2 hux
      have h2 : 0 ≤ κ * ‖harmonicPoint c y - harmonicPoint c x‖ ^ 2 := by positivity
      have h3 : (0 : ℝ) < (u y : ℝ) := by
        dsimp only [φ] at hφ_ge
        linarith
      exact Nat.cast_pos.1 h3
    have hyo : J < ‖harmonicPoint c y - harmonicPoint c o‖ := by
      have htri : ‖harmonicPoint c x - harmonicPoint c o‖ ≤
          ‖harmonicPoint c x - harmonicPoint c y‖ + ‖harmonicPoint c y - harmonicPoint c o‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (harmonicPoint c x - harmonicPoint c y)
            (harmonicPoint c y - harmonicPoint c o)
      rw [norm_sub_rev (harmonicPoint c x) (harmonicPoint c y)] at htri
      linarith
    have ho : o ∉ G.ballUpTo M y := by
      intro hoM
      have hoS : o ∈ G.ballUpTo s y := ballUpTo_mono (Nat.le_succ M) y hoM
      have hdist := (norm_harmonicPoint_sub_le_of_mem_ballUpTo c hoS).trans hstep_le
      rw [norm_sub_rev] at hdist
      linarith
    have hball_sub : ∀ w ∈ G.ballUpTo s y, φ w ≤ φ y := by
      intro w hw
      refine hyMax w (hfin.mem_toFinset.2 ?_)
      change ‖harmonicPoint c w - harmonicPoint c x‖ ≤ r + J
      have h1 := (norm_harmonicPoint_sub_le_of_mem_ballUpTo c hw).trans hstep_le
      have htri : ‖harmonicPoint c w - harmonicPoint c x‖ ≤
          ‖harmonicPoint c w - harmonicPoint c y‖ + ‖harmonicPoint c y - harmonicPoint c x‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (harmonicPoint c w - harmonicPoint c y)
            (harmonicPoint c y - harmonicPoint c x)
      linarith
    have havg_le : (G.lazyStep lam)^[s] φ y - φ y ≤ 0 := by
      have := lazyStep_iterate_le_const_of_ballUpTo hlam hball_sub
      linarith
    have hφ_split : (G.lazyStep lam)^[s] φ y - φ y =
        ((G.lazyStep lam)^[s] (fun w => (u w : ℝ)) y - (u y : ℝ)) -
          κ * ((G.lazyStep lam)^[s] (fun w => ‖harmonicPoint c w - harmonicPoint c x‖ ^ 2) y -
            ‖harmonicPoint c y - harmonicPoint c x‖ ^ 2) := by
      have hφ_eq : φ = (fun w => (u w : ℝ)) -
          κ • (fun w => ‖harmonicPoint c w - harmonicPoint c x‖ ^ 2) := by
        funext w
        simp [φ]
      rw [hφ_eq, G.lazyStep_iterate_sub, G.lazyStep_iterate_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hu_grow := hu.inv_pow_le_lazyStep_iterate_sub hc hb hd hpos huy ho
    have hq_bound := lazyStep_iterate_norm_sq_sub_le hh hlam hstep_le x y
    have hκJ : κ * J ^ 2 = lam⁻¹ ^ s / 2 := by
      dsimp only [κ]
      field_simp
    have hpos_gap : 0 < lam⁻¹ ^ s / 2 := div_pos (pow_pos (inv_pos.2 hlam_pos) s) (by norm_num)
    have hmul : κ * ((G.lazyStep lam)^[s] (fun w => ‖harmonicPoint c w - harmonicPoint c x‖ ^ 2) y -
        ‖harmonicPoint c y - harmonicPoint c x‖ ^ 2) ≤ κ * J ^ 2 :=
      mul_le_mul_of_nonneg_left hq_bound hκ_pos.le
    linarith
  refine ⟨y, hr_le, hy_le, ?_⟩
  have hsq : r ^ 2 ≤ ‖harmonicPoint c y - harmonicPoint c x‖ ^ 2 :=
    pow_le_pow_left₀ hr.le hr_le 2
  have hmul : κ * r ^ 2 ≤ κ * ‖harmonicPoint c y - harmonicPoint c x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hκ_pos.le
  dsimp only [φ] at hφ_ge
  linarith

end QuadraticGrowth

end PeriodicGraph

end RandomSandpile
