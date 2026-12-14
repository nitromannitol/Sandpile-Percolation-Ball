import SandpilePercolationBall.Green.ShellsBracket
import SandpilePercolationBall.LocalDensity.LayerFlux
import SandpilePercolationBall.Percolation.ConnectivityThreshold
import SandpilePercolationBall.Combinatorics.FilledThickening

/-!
# A large drop near a shell

Let `V = infiniteCluster ω`. The *lattice shell* `{y ∈ ℤ^d : |y - z|_∞ = t}` is the boundary of
the cube `Q_t(z)`; the shell `S_t(z)` of `Green/Shells.lean` is its intersection with `V`.

*Chaining along a shell.* For `d ≥ 2` the lattice shell is connected for nearest-neighbour
adjacency: two of its sites on a common face are joined inside that face, and any two faces are
joined through at most one intermediate face. Assume that at every site `c` of the lattice shell
the connectivity threshold is at most `P`, so that `Q_P(c)` contains a site `v(c)` of `V` (a
crossing witness of the cube of size `T(c)`), and two sites of `V ∩ Q_{P+1}(c)` are joined by an
open path in `Q_{2P+2}(c)`. Following a nearest-neighbour path `c₀, c₁, …, c_m` of the lattice
shell, the sites `v(cₖ)` and `v(cₖ₊₁)` both lie in `Q_{P+1}(cₖ)`, so they are joined by an open
path within sup distance `2 (P + 1)` of the lattice shell. Hence any two sites `x₁, x₂` of
`S_t(z)` are joined by an open path in this neighbourhood.

*A large drop.* A simple open path in a finite set `R` has fewer than `#R` bonds. If
`w x₁ - w x₂ ≥ Δ > 0` along such a path, some bond `(x, y)` of the path carries
`w x - w y ≥ Δ / #R`. With `R = Q_{t + 2(P+1)}(z)` this is `Δ / (2 (t + 2 (P + 1)) + 1)^d`.

*Application to a failing layer.* Let `u` be the potential of a neutral charge carried by
`V ∩ Q_t(z)`, `M(s) = sup_{V ∖ Q_s(z)} |u|`, and for `t ≤ r` let `w` be the killed solution of
`L w = f` on `V ∩ Q_b(z)` and `A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|`. On the shell `S_t(z)` the
potential `u` has oscillation at least `M(t) ≥ M(r)` (`shell_osc_ge`), and `|w - u| ≤ M(b)` on
`V`, while `A ≤ M(r) + M(b)`. Hence `w x₁ - w x₂ ≥ A - 3 M(b)` for two sites of the shell, and
some open bond near the shell carries a drop of `w` at least
`(A - 3 M(b)) / (2 (t + 2 (P + 1)) + 1)^d`. If the layer fails, `M(b) < δ M(r)` with
`δ ≤ 1/12`, then `11 M(b) < A`, and the drop is at least `A / (2 (2 (t + 2 (P + 1)) + 1)^d)`.

## Main definitions

* `latticeShell z t`: the lattice shell `{y : |y - z|_∞ = t}`.
* `shellNeighbourhood z t K`: the sites within sup distance `K` of the lattice shell.

## Main statements

* `isConnectedOn_latticeShell`: for `d ≥ 2` the lattice shell is nearest-neighbour connected.
* `exists_mem_infiniteCluster_mem_latticeCube_of_connThreshold_le`: `Q_P(c)` contains a site of
  the infinite cluster when `T(c) ≤ P`.
* `reachable_shellNeighbourhood_of_mem_shellSites`: two sites of `S_t(z)` are joined by an open
  path within sup distance `2 (P + 1)` of the lattice shell.
* `exists_openAdj_le_sub_of_reachable`: a drop `Δ` between two sites joined by an open path in a
  finite set `R` gives an open bond with drop at least `Δ / #R`.
* `exists_openAdj_le_sub_of_mem_shellSites`: a drop `Δ` between two sites of `S_t(z)` gives an
  open bond near the shell with drop at least `Δ / (2 (t + 2 (P + 1)) + 1)^d`.
* `annulusMax_le_exteriorSup_add`: `A ≤ M(r) + M(b)`.
* `exists_openAdj_killedPotential_le_sub`, `exists_openAdj_killedPotential_le_sub_of_fail`: the
  large drop of the killed solution near the shell `S_t(z)`.
-/

open Filter Topology Finset

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Lattice shells and their neighbourhoods -/

section LatticeShell

variable {y z : Site d} {t K : ℕ}

/-- The lattice shell `{y ∈ ℤ^d : |y - z|_∞ = t}`, the boundary of the cube `Q_t(z)`. -/
def latticeShell (z : Site d) (t : ℕ) : Set (Site d) :=
  {y | y ∈ latticeCube z t ∧ ∃ i, |y i - z i| = t}

theorem mem_latticeShell : y ∈ latticeShell z t ↔ y ∈ latticeCube z t ∧ ∃ i, |y i - z i| = t :=
  Iff.rfl

/-- The shell `S_t(z)` of the infinite cluster lies in the lattice shell. -/
theorem mem_latticeShell_of_mem_shellSites (h : y ∈ shellSites ω z t) : y ∈ latticeShell z t :=
  (mem_shellSites.1 h).2

/-- The sites within sup distance `K` of the lattice shell `{|y - z|_∞ = t}`. -/
def shellNeighbourhood (z : Site d) (t K : ℕ) : Set (Site d) :=
  {y | ∃ c ∈ latticeShell z t, y ∈ latticeCube c K}

theorem mem_shellNeighbourhood :
    y ∈ shellNeighbourhood z t K ↔ ∃ c ∈ latticeShell z t, y ∈ latticeCube c K :=
  Iff.rfl

theorem latticeCube_subset_shellNeighbourhood {c : Site d} (hc : c ∈ latticeShell z t) (K : ℕ) :
    latticeCube c K ⊆ shellNeighbourhood z t K :=
  fun _ hy => ⟨c, hc, hy⟩

/-- The neighbourhood of radius `K` of the lattice shell of radius `t` lies in `Q_{t+K}(z)`. -/
theorem shellNeighbourhood_subset_latticeCube (z : Site d) (t K : ℕ) :
    shellNeighbourhood z t K ⊆ latticeCube z (t + K) := by
  rintro y ⟨c, ⟨hc, -⟩, hy⟩ i
  have h₁ := hc i
  have h₂ := hy i
  rw [abs_le] at h₁ h₂ ⊢
  push_cast
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The neighbourhood of radius `K` of the lattice shell of radius `t` avoids the cube `Q_m(z)`
when `m + K < t`. -/
theorem notMem_latticeCube_of_mem_shellNeighbourhood {m : ℕ} (hy : y ∈ shellNeighbourhood z t K)
    (hm : m + K < t) : y ∉ latticeCube z m := by
  obtain ⟨c, ⟨-, i, hi⟩, hyc⟩ := hy
  intro hym
  have h₁ := hyc i
  have h₂ := hym i
  have hmK : (m : ℤ) + K < t := by exact_mod_cast hm
  rw [abs_le] at h₁ h₂
  rcases abs_cases (c i - z i) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- Two sites of the cube `Q_t(z)` sharing a coordinate `i` with `|a i - z i| = t` are joined by
a nearest-neighbour path in the lattice shell: the sites between them keep this coordinate. -/
theorem reflTransGen_latticeShell_of_apply_eq {a b : Site d} (ha : a ∈ latticeCube z t)
    (hb : b ∈ latticeCube z t) {i : Fin d} (hai : |a i - z i| = t) (hab : a i = b i) :
    Relation.ReflTransGen
      (fun x y => x ∈ latticeShell z t ∧ y ∈ latticeShell z t ∧ LatticeAdj x y) a b :=
  reflTransGen_of_forall_between fun y hy => by
    refine ⟨fun k => ?_, i, ?_⟩
    · have h₁ := ha k
      have h₂ := hb k
      have h₃ := hy k
      rw [abs_le] at h₁ h₂ ⊢
      omega
    · have h := hy i
      have hyi : y i = a i := by omega
      rw [hyi, hai]

/-- **The lattice shell is connected.** In dimension `d ≥ 2`, any two sites of the lattice shell
`{|y - z|_∞ = t}` are joined by a nearest-neighbour path in the lattice shell. -/
theorem isConnectedOn_latticeShell (hd : 2 ≤ d) (z : Site d) (t : ℕ) :
    IsConnectedOn LatticeAdj (latticeShell z t) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  -- Sites on faces orthogonal to distinct directions `i ≠ j` are joined through the corner
  -- site obtained by copying the `j`-th coordinate.
  have key : ∀ a ∈ latticeShell z t, ∀ b ∈ latticeShell z t, ∀ i j, i ≠ j →
      |a i - z i| = t → |b j - z j| = t →
      Relation.ReflTransGen
        (fun x y => x ∈ latticeShell z t ∧ y ∈ latticeShell z t ∧ LatticeAdj x y) a b := by
    intro a ha b hb i j hij hai hbj
    have hm : Function.update a j (b j) ∈ latticeCube z t := fun k => by
      by_cases hk : k = j
      · subst hk
        rw [Function.update_self]
        exact hb.1 k
      · rw [Function.update_of_ne hk]
        exact ha.1 k
    have hmi : Function.update a j (b j) i = a i := Function.update_of_ne hij _ _
    have hmj : Function.update a j (b j) j = b j := Function.update_self _ _ _
    exact (reflTransGen_latticeShell_of_apply_eq ha.1 hm hai hmi.symm).trans
      (reflTransGen_latticeShell_of_apply_eq hm hb.1 (by rw [hmj]; exact hbj) (by rw [hmj]))
  intro a ha b hb
  obtain ⟨i, hai⟩ := ha.2
  obtain ⟨j, hbj⟩ := hb.2
  by_cases hij : i = j
  · -- Faces orthogonal to the same direction are joined through a face orthogonal to `k ≠ i`.
    subst hij
    obtain ⟨k, hk⟩ := exists_ne i
    set m := Function.update a k (z k + t) with hm_def
    have hmk : |m k - z k| = t := by
      rw [hm_def, Function.update_self, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have hmi : m i = a i := Function.update_of_ne hk.symm _ _
    have hmQ : m ∈ latticeCube z t := fun l => by
      by_cases hl : l = k
      · subst hl
        exact hmk.le
      · rw [hm_def, Function.update_of_ne hl]
        exact ha.1 l
    exact (reflTransGen_latticeShell_of_apply_eq ha.1 hmQ hai hmi.symm).trans
      (key m ⟨hmQ, k, hmk⟩ b hb k i hk hmk hbj)
  · exact key a ha b hb i j hij hai hbj

end LatticeShell

/-! ### Open paths along a shell -/

section Chain

/-- **Sites of the infinite cluster near a centre.** In dimension `d ≥ 1`, if only finitely many
cubes of center `c` fail to be pre-good and `T(c) ≤ P`, the cube `Q_P(c)` contains a site of the
infinite cluster: a crossing witness of the cube of center `c` and size `T(c)`. -/
theorem exists_mem_infiniteCluster_mem_latticeCube_of_connThreshold_le (hd : 1 ≤ d) {c : Site d}
    (hfin : ∀ᶠ N in atTop, IsPreGoodCube ω c N) {P : ℕ} (hP : connThreshold ω c ≤ P) :
    ∃ v ∈ infiniteCluster ω, v ∈ latticeCube c P := by
  obtain ⟨v, hv⟩ :=
    isPreGoodCube_iff_exists_isCrossingWitness.1 (isPreGoodCube_of_connThreshold_le hfin le_rfl)
  exact ⟨v, hv.mem_infiniteCluster hd (one_le_connThreshold ω c)
    (forall_isPreGoodCube_of_connThreshold_le hfin le_rfl), latticeCube_mono hP hv.1⟩

/-- **Chaining along a shell.** In dimension `d ≥ 2`, assume that at every site `c` of the
lattice shell `{|c - z|_∞ = t}` only finitely many cubes of center `c` fail to be pre-good and
`T(c) ≤ P`. Then any two sites of the shell `S_t(z)` of the infinite cluster are joined by an
open path within sup distance `2 (P + 1)` of the lattice shell. -/
theorem reachable_shellNeighbourhood_of_mem_shellSites (hd : 2 ≤ d) {z : Site d} {t P : ℕ}
    (hT : ∀ c ∈ latticeShell z t,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P)
    {x₁ x₂ : Site d} (hx₁ : x₁ ∈ shellSites ω z t) (hx₂ : x₂ ∈ shellSites ω z t) :
    (openGraphIn ω (shellNeighbourhood z t (2 * (P + 1)))).Reachable x₁ x₂ := by
  -- A site `v c` of the infinite cluster in `Q_P(c)`, equal to `c` when `c` itself is in the
  -- infinite cluster.
  have hv : ∀ c ∈ latticeShell z t, ∃ v ∈ infiniteCluster ω,
      v ∈ latticeCube c P ∧ (c ∈ infiniteCluster ω → v = c) := by
    intro c hc
    by_cases hcV : c ∈ infiniteCluster ω
    · exact ⟨c, hcV, center_mem_latticeCube c P, fun _ => rfl⟩
    · obtain ⟨v, hvV, hvc⟩ := exists_mem_infiniteCluster_mem_latticeCube_of_connThreshold_le
        (by omega) (hT c hc).1 (hT c hc).2
      exact ⟨v, hvV, hvc, fun h => absurd h hcV⟩
  choose! v hvV hvc hvself using hv
  -- Neighbouring sites of the lattice shell give joined sites of the infinite cluster.
  have hstep : ∀ a b, a ∈ latticeShell z t → b ∈ latticeShell z t → LatticeAdj a b →
      (openGraphIn ω (shellNeighbourhood z t (2 * (P + 1)))).Reachable (v a) (v b) := by
    intro a b ha hb hab
    have h₁ : v a ∈ latticeCube a (P + 1) := latticeCube_mono (Nat.le_succ P) (hvc a ha)
    have h₂ : v b ∈ latticeCube a (P + 1) := fun k => by
      have e₁ := hvc b hb k
      have e₂ := hab.abs_sub_le_one k
      rw [abs_le] at e₁ e₂ ⊢
      push_cast
      omega
    have hTa := (hT a ha).2
    exact (reachable_two_mul_of_connThreshold_le (hT a ha).1 (by omega) (hvV a ha) (hvV b hb)
      h₁ h₂).mono (openGraphIn_mono ω (latticeCube_subset_shellNeighbourhood ha _))
  have hpath : ∀ c, Relation.ReflTransGen
      (fun x y => x ∈ latticeShell z t ∧ y ∈ latticeShell z t ∧ LatticeAdj x y) x₁ c →
      (openGraphIn ω (shellNeighbourhood z t (2 * (P + 1)))).Reachable (v x₁) (v c) := by
    intro c hc
    induction hc with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih => exact ih.trans (hstep _ _ hbc.1 hbc.2.1 hbc.2.2)
  have hreach := hpath x₂ (isConnectedOn_latticeShell hd z t x₁
    (mem_latticeShell_of_mem_shellSites hx₁) x₂ (mem_latticeShell_of_mem_shellSites hx₂))
  rwa [hvself x₁ (mem_latticeShell_of_mem_shellSites hx₁) (coe_shellSites_subset ω z t hx₁),
    hvself x₂ (mem_latticeShell_of_mem_shellSites hx₂) (coe_shellSites_subset ω z t hx₂)]
    at hreach

end Chain

/-! ### A large drop along an open path -/

section Drop

variable {Q : Set (Site d)} {w : Site d → ℝ}

/-- Along a walk of `openGraphIn ω Q` from `u`, if every bond of `Q` whose first endpoint is
reachable from `u` carries a drop at most `K`, then the total drop is at most the length times
`K`. -/
theorem sub_le_length_mul_of_walk {K : ℝ} :
    ∀ {u v : Site d} (p : (openGraphIn ω Q).Walk u v),
      (∀ x y, (openGraphIn ω Q).Adj x y → (openGraphIn ω Q).Reachable u x → w x - w y ≤ K) →
        w u - w v ≤ p.length * K := by
  intro u v p
  induction p with
  | nil => intro _; simp
  | @cons u x v h p ih =>
    intro hK
    have h₁ := hK u x h (SimpleGraph.Reachable.refl u)
    have h₂ := ih fun a b hab hxa => hK a b hab (h.reachable.trans hxa)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- The sites visited by a walk of `openGraphIn ω Q` starting in `Q` lie in `Q`. -/
theorem mem_of_mem_support_walk :
    ∀ {u v : Site d} (p : (openGraphIn ω Q).Walk u v), u ∈ Q → ∀ x ∈ p.support, x ∈ Q := by
  intro u v p
  induction p with
  | nil =>
    intro hu x hx
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hu
  | cons h p ih =>
    intro hu x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    exacts [hu, ih h.2.2 x hx]

/-- **A large drop along an open path.** Let `x₁ ∈ Q` and `x₂` be joined by an open path in `Q`,
with `Q` contained in a finite set `R`, and let `w x₁ - w x₂ ≥ Δ > 0`. Then some open bond
`(x, y)` with both endpoints in `Q`, and `x` joined to `x₁` by an open path in `Q`, carries a drop
`w x - w y ≥ Δ / #R`. -/
theorem exists_openAdj_le_sub_of_reachable {R : Finset (Site d)} (hQR : Q ⊆ R)
    {x₁ x₂ : Site d} (hx₁ : x₁ ∈ Q) (h : (openGraphIn ω Q).Reachable x₁ x₂) {Δ : ℝ}
    (hΔ : 0 < Δ) (hdrop : Δ ≤ w x₁ - w x₂) :
    ∃ x y, OpenAdj ω x y ∧ x ∈ Q ∧ y ∈ Q ∧ (openGraphIn ω Q).Reachable x₁ x ∧
      Δ / #R ≤ w x - w y := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p⟩ := h
  -- A simple open path has fewer bonds than `#R`.
  have hq := p.bypass_isPath
  have hlen : p.bypass.length < #R := by
    have hsub : p.bypass.support.toFinset ⊆ R := fun x hx =>
      hQR (mem_of_mem_support_walk p.bypass hx₁ x (List.mem_toFinset.1 hx))
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hq.support_nodup, SimpleGraph.Walk.length_support] at this
    omega
  have hR : (0 : ℝ) < #R := by
    have : 0 < #R := by omega
    exact_mod_cast this
  have hK := sub_le_length_mul_of_walk (w := w) p.bypass fun x y hxy hx =>
    (hcon x y hxy.1 hxy.2.1 hxy.2.2 hx).le
  have hlt : (p.bypass.length : ℝ) * (Δ / #R) < #R * (Δ / #R) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hlen) (div_pos hΔ hR)
  rw [mul_div_cancel₀ _ hR.ne'] at hlt
  linarith

end Drop

/-! ### A large drop near a shell -/

/-- **A large drop near a shell.** In dimension `d ≥ 2`, assume that at every site `c` of the
lattice shell `{|c - z|_∞ = t}` only finitely many cubes of center `c` fail to be pre-good and
`T(c) ≤ P`. If two sites `x₁, x₂` of the shell `S_t(z)` satisfy `w x₁ - w x₂ ≥ Δ > 0`, then
some open bond `(x, y)` of the infinite cluster, within sup distance `2 (P + 1)` of the lattice
shell, carries a drop `w x - w y ≥ Δ / (2 (t + 2 (P + 1)) + 1)^d`.

The denominator is the number of sites of `Q_{t + 2(P+1)}(z)`, which bounds the number of bonds
of a simple open path joining `x₁` to `x₂` near the shell. -/
theorem exists_openAdj_le_sub_of_mem_shellSites (hd : 2 ≤ d) {z : Site d} {t P : ℕ}
    (hT : ∀ c ∈ latticeShell z t,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P)
    {w : Site d → ℝ} {x₁ x₂ : Site d} (hx₁ : x₁ ∈ shellSites ω z t)
    (hx₂ : x₂ ∈ shellSites ω z t) {Δ : ℝ} (hΔ : 0 < Δ) (hdrop : Δ ≤ w x₁ - w x₂) :
    ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ y ∈ infiniteCluster ω ∧
      x ∈ shellNeighbourhood z t (2 * (P + 1)) ∧ y ∈ shellNeighbourhood z t (2 * (P + 1)) ∧
      Δ / (2 * (t + 2 * (P + 1)) + 1) ^ d ≤ w x - w y := by
  have hQR : shellNeighbourhood z t (2 * (P + 1)) ⊆ ↑(siteCubeAt z (t + 2 * (P + 1))) :=
    fun y hy => mem_siteCubeAt.2 (shellNeighbourhood_subset_latticeCube z t _ hy)
  have hx₁Q : x₁ ∈ shellNeighbourhood z t (2 * (P + 1)) :=
    latticeCube_subset_shellNeighbourhood (mem_latticeShell_of_mem_shellSites hx₁) _
      (center_mem_latticeCube x₁ _)
  obtain ⟨x, y, hxy, hxQ, hyQ, hreach, hdrop'⟩ := exists_openAdj_le_sub_of_reachable hQR hx₁Q
    (reachable_shellNeighbourhood_of_mem_shellSites hd hT hx₁ hx₂) hΔ hdrop
  have hxV : x ∈ infiniteCluster ω := mem_infiniteCluster_of_reachable
    (hreach.mono (openGraphIn_le_openGraph ω _)).symm (coe_shellSites_subset ω z t hx₁)
  refine ⟨x, y, hxy, hxV, mem_infiniteCluster_of_openAdj hxV hxy, hxQ, hyQ, ?_⟩
  rw [card_siteCubeAt] at hdrop'
  push_cast at hdrop'
  exact hdrop'

/-! ### A large drop of the killed solution in a failing layer -/

section Layer

variable {a C : ℝ} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **The annulus maximum is controlled by the exterior suprema.** Let `L u = f` on `V ∩ Q_b(z)`,
with `u → 0` at infinity along the infinite cluster, and let `w` be the killed solution of
`L w = f` on `V ∩ Q_b(z)`. Then `A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w| ≤ M(r) + M(b)`. -/
theorem annulusMax_le_exteriorSup_add {f u : Site d → ℝ} {z : Site d} {r b : ℕ}
    (hu : ∀ x ∈ cubeSites ω z b, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) :
    annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) ≤
      exteriorSup ω z r u + exteriorSup ω z b u := by
  refine Real.iSup_le (fun x => ?_)
    (add_nonneg (exteriorSup_nonneg ω z r u) (exteriorSup_nonneg ω z b u))
  obtain ⟨hxb, hxr⟩ := mem_annulusSites.1 x.2
  have hxV := (mem_cubeSites.1 hxb).2
  have h₁ := abs_killedPotential_cubeSites_sub_le hu hu0 hxV
  have h₂ := abs_le_exteriorSup hu0 hxV hxr
  have h₃ := abs_sub_abs_le_abs_sub (killedPotential ω (cubeSites ω z b) f x) (u x)
  linarith

/-- **A large drop of the killed solution near a shell.** In dimension `d ≥ 2`, let `g` be the
normalized Green function with `a > 0` satisfying `(dg)`, and `u` the potential of a neutral
charge `f` carried by a finite set `S` of sites of the infinite cluster in `Q_t(z)`, the infinite
cluster meeting `Q_t(z)`. For `t ≤ r`, let `w` be the killed solution of `L w = f` on
`V ∩ Q_b(z)`, `A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|` and `M(s) = sup_{V ∖ Q_s(z)} |u|`. Assume
that at every site `c` of the lattice shell `{|c - z|_∞ = t}` only finitely many cubes of center
`c` fail to be pre-good and `T(c) ≤ P`, and that `3 M(b) < A`. Then some open bond `(x, y)` of
the infinite cluster within sup distance `2 (P + 1)` of the lattice shell carries a drop
`w x - w y ≥ (A - 3 M(b)) / (2 (t + 2 (P + 1)) + 1)^d`. -/
theorem exists_openAdj_killedPotential_le_sub (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d}
    {t r b P : ℕ} (hSt : ∀ x ∈ S, x ∈ latticeCube z t) {y₀ : Site d}
    (hy₀ : y₀ ∈ infiniteCluster ω) (hy₀t : y₀ ∈ latticeCube z t) (htr : t ≤ r)
    (hT : ∀ c ∈ latticeShell z t,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P)
    (h3 : 3 * exteriorSup ω z b u < annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f)) :
    ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ y ∈ infiniteCluster ω ∧
      x ∈ shellNeighbourhood z t (2 * (P + 1)) ∧ y ∈ shellNeighbourhood z t (2 * (P + 1)) ∧
      (annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) - 3 * exteriorSup ω z b u) /
          (2 * (t + 2 * (P + 1)) + 1) ^ d ≤
        killedPotential ω (cubeSites ω z b) f x - killedPotential ω (cubeSites ω z b) f y := by
  set w := killedPotential ω (cubeSites ω z b) f with hw
  obtain ⟨x₁, hx₁, x₂, hx₂, hosc⟩ :=
    shell_osc_ge hd ha hg hasym hS hf hneutral hu hu0 hSt hy₀ hy₀t
  have hub : ∀ x ∈ cubeSites ω z b, laplacian ω u x = f x :=
    fun x hx => hu x (mem_cubeSites.1 hx).2
  have hclose : ∀ x ∈ infiniteCluster ω, |w x - u x| ≤ exteriorSup ω z b u :=
    fun x hx => abs_killedPotential_cubeSites_sub_le hub hu0 hx
  have h₁ := hclose x₁ (coe_shellSites_subset ω z t hx₁)
  have h₂ := hclose x₂ (coe_shellSites_subset ω z t hx₂)
  rw [abs_le] at h₁ h₂
  have hMtr := exteriorSup_antitone (z := z) hu0 htr
  have hA := annulusMax_le_exteriorSup_add (r := r) hub hu0
  rw [← hw] at hA
  exact exists_openAdj_le_sub_of_mem_shellSites hd hT hx₁ hx₂ (by linarith)
    (by linarith [h₁.1, h₁.2, h₂.1, h₂.2])

/-- **A large drop of the killed solution in a failing layer.** Under the hypotheses of
`exists_openAdj_killedPotential_le_sub`, with `t ≤ r < b`, assume that the layer fails:
`M(b) < δ M(r)` with `0 ≤ δ ≤ 1/12`. Then `A > 0`, and some open bond `(x, y)` of the infinite
cluster within sup distance `2 (P + 1)` of the lattice shell `{|y - z|_∞ = t}` carries a drop
`w x - w y ≥ A / (2 (2 (t + 2 (P + 1)) + 1)^d)`. -/
theorem exists_openAdj_killedPotential_le_sub_of_fail (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d}
    {t r b P : ℕ} (hSt : ∀ x ∈ S, x ∈ latticeCube z t) {y₀ : Site d}
    (hy₀ : y₀ ∈ infiniteCluster ω) (hy₀t : y₀ ∈ latticeCube z t) (htr : t ≤ r) (hrb : r < b)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 12)
    (hfail : exteriorSup ω z b u < δ * exteriorSup ω z r u)
    (hT : ∀ c ∈ latticeShell z t,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P) :
    0 < annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) ∧
      ∃ x y, OpenAdj ω x y ∧ x ∈ infiniteCluster ω ∧ y ∈ infiniteCluster ω ∧
        x ∈ shellNeighbourhood z t (2 * (P + 1)) ∧ y ∈ shellNeighbourhood z t (2 * (P + 1)) ∧
        annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) /
            (2 * (2 * (t + 2 * (P + 1)) + 1) ^ d) ≤
          killedPotential ω (cubeSites ω z b) f x - killedPotential ω (cubeSites ω z b) f y := by
  set A := annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) with hA
  set Mb := exteriorSup ω z b u with hMb
  set Mr := exteriorSup ω z r u with hMr
  have hfr : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z r → f x = 0 :=
    fun x hx hxr => hf x hx fun hxS => hxr (latticeCube_mono htr (hSt x hxS))
  obtain ⟨-, hrA, -, -⟩ := flux_small_of_fail hu hu0 hfr hrb hδ₀ (by linarith) hfail
  rw [← hA, ← hMb, ← hMr] at hrA
  have hMb0 : 0 ≤ Mb := exteriorSup_nonneg ω z b u
  have hMr0 : 0 ≤ Mr := exteriorSup_nonneg ω z r u
  -- `11 M(b) < A`.
  have h₁ : δ * Mr ≤ δ * (A + Mb) := mul_le_mul_of_nonneg_left (by linarith) hδ₀
  have h₂ : δ * (A + Mb) ≤ 1 / 12 * (A + Mb) :=
    mul_le_mul_of_nonneg_right hδ (by linarith)
  have h11 : 11 * Mb < A := by linarith
  have hApos : 0 < A := by linarith
  refine ⟨hApos, ?_⟩
  obtain ⟨x, y, hxy, hxV, hyV, hxQ, hyQ, hdrop⟩ := exists_openAdj_killedPotential_le_sub hd ha hg
    hasym hS hf hneutral hu hu0 hSt hy₀ hy₀t htr hT (by linarith)
  refine ⟨x, y, hxy, hxV, hyV, hxQ, hyQ, le_trans ?_ hdrop⟩
  have hL : (0 : ℝ) < (2 * (t + 2 * (P + 1)) + 1) ^ d := by positivity
  rw [div_le_div_iff₀ (by positivity) hL]
  nlinarith [mul_pos hL (show 0 < A - 6 * Mb by linarith)]

end Layer

end SandpileBall
