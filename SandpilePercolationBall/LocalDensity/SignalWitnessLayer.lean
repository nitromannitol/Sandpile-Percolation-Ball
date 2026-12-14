import SandpilePercolationBall.LocalDensity.HeavyPathDrop
import SandpilePercolationBall.LocalDensity.SignalWitness

/-!
# The doubling search in a passing layer

Let `V = infiniteCluster ω`, `u` the potential of a neutral charge `f` carried by a finite set
`S ⊆ V ∩ Q_r(z)` (`L u = f` on `V`, `u → 0` at infinity along `V`), and
`M(s) = sup_{V ∖ Q_s(z)} |u|`. Fix radii `r < t ≤ b`, a search radius `ρ` and a number of moves
`n`, and assume the connectivity thresholds on the lattice shell `{|c - z|_∞ = t}` are at most
`P`.

* *A large drop near the shell.* The oscillation of `u` on the shell `S_t(z)` is at least
  `M(t) ≥ M(b)` (`shell_osc_ge`), so some open bond `e₀ = (x₀, y₀)` of `V` within sup distance
  `2 (P + 1)` of the lattice shell carries a drop `|u x₀ - u y₀| ≥ M(b) / K`, where
  `K = (2 (t + 2 (P + 1)) + 1)^d` (`exists_openAdj_le_sub_of_mem_shellSites`).
* *The doubling search.* Edges are ordered pairs `(x, y)` of open neighbours with `x ∈ V` (the
  initial site), weighted by their drop `|u x - u y|`; `e'` is near `e` when the initial site of
  `e'` lies in the cube of sup radius `ρ` about that of `e`. After `k` moves the initial site lies
  in `Q_{ρ k}(x₀)`. If `r + 2 (P + 1) + ρ n + 1 < t`, every edge reached within `n` moves has both
  endpoints in `V ∖ Q_r(z)`, so its drop is at most `2 M(r)`. If moreover
  `2 K M(r) < 2^n M(b)` (which follows from the passing condition `M(b) ≥ D^{-J} M(r)` for
  `n ≍ log D`), the search stops after fewer than `n` moves at an edge `e_* = (x_*, y_*)` such
  that every open bond of `V` with an endpoint in `Q_ρ(x_*)` has drop at most
  `2 |u x_* - u y_*|`.
* *Location.* `Q_ρ(x_*) ⊆ Q_{ρ n}(x₀)`, so `Q_ρ(x_*)` avoids `Q_r(z)`, hence `L u = 0` on
  `V ∩ Q_ρ(x_*)`, and lies in `Q_b(z)` when `t + 2 (P + 1) + ρ n ≤ b`.
* *Bypasses.* If a site `x ∈ V` is joined to `y` by an open path of length at most `B` inside
  `Q_ρ(x_*)`, then `|u x - u y| ≤ 2 B |u x_* - u y_*|`.

## Main statements

* `latticeCube_subset_latticeCube_add`, `OpenAdj.mem_latticeCube_one`,
  `shellNeighbourhood_subset_add`: cubes about points of cubes and shell neighbourhoods.
* `abs_sub_le_of_walk`: drops along open paths are at most the length times the bond bound.
* `exists_doubling_witness`: the witness edge of the doubling search in a passing layer.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Cubes -/

section Cube

variable {x y z : Site d} {M N : ℕ}

/-- If `y ∈ Q_N(z)`, then `Q_M(y) ⊆ Q_{N+M}(z)`. -/
theorem latticeCube_subset_latticeCube_add (hy : y ∈ latticeCube z N) :
    latticeCube y M ⊆ latticeCube z (N + M) := by
  intro x hx i
  have h₁ := hx i
  have h₂ := hy i
  rw [abs_le] at h₁ h₂ ⊢
  push_cast
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- An open neighbour of `x` lies in `Q_1(x)`. -/
theorem OpenAdj.mem_latticeCube_one (h : OpenAdj ω x y) : y ∈ latticeCube x 1 := fun i => by
  exact_mod_cast h.abs_sub_apply_le_one i

/-- If `x` lies within sup distance `K` of the lattice shell `{|c - z|_∞ = t}`, then `Q_M(x)`
lies within sup distance `K + M` of it. -/
theorem shellNeighbourhood_subset_add {t K : ℕ} (hx : x ∈ shellNeighbourhood z t K) :
    latticeCube x M ⊆ shellNeighbourhood z t (K + M) := by
  obtain ⟨c, hc, hxc⟩ := hx
  exact fun y hy => ⟨c, hc, latticeCube_subset_latticeCube_add hxc hy⟩

end Cube

/-! ### Drops along open paths -/

/-- **Drops along open paths.** Let `Q` be a set of sites and `K ≥ 0` such that every open bond
`(x, y)` of the infinite cluster with `x ∈ Q` carries a drop `|u x - u y| ≤ K`. If a site `x` of
the infinite cluster is joined to `y` by an open path of length at most `B` with all its sites in
`Q`, then `|u x - u y| ≤ B K`. -/
theorem abs_sub_le_of_walk {Q : Set (Site d)} {u : Site d → ℝ} {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ Q → |u x - u y| ≤ K)
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (p : (openGraphIn ω Q).Walk x y) {B : ℕ}
    (hB : p.length ≤ B) : |u x - u y| ≤ B * K := by
  have hV : ∀ a, (openGraphIn ω Q).Reachable x a → a ∈ infiniteCluster ω := fun a ha =>
    mem_infiniteCluster_of_reachable (ha.symm.mono (openGraphIn_le_openGraph ω Q)) hx
  have hab : ∀ a b, (openGraphIn ω Q).Adj a b → (openGraphIn ω Q).Reachable x a →
      |u a - u b| ≤ K := fun a b hab ha => hK a b hab.1 (hV a ha) hab.2.1
  have h₁ := sub_le_length_mul_of_walk (w := u) (K := K) p fun a b h ha =>
    (le_abs_self _).trans (hab a b h ha)
  have h₂ := sub_le_length_mul_of_walk (w := fun z => -u z) (K := K) p fun a b h ha => by
    have := hab a b h ha
    rw [abs_le] at this
    linarith
  have hBK : (p.length : ℝ) * K ≤ B * K :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hK₀
  rw [abs_le]
  constructor <;> linarith

/-! ### The witness edge in a passing layer -/

variable {a C : ℝ} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **The doubling search in a passing layer.** In dimension `d ≥ 2`, let `g` be the normalized
Green function with `a > 0` satisfying `(dg)`, and `u` the potential of a neutral charge `f`
carried by a finite set `S` of sites of the infinite cluster in `Q_r(z)`: `L u = f` on the
infinite cluster and `u → 0` at infinity along it. Let `M(s) = sup_{V ∖ Q_s(z)} |u|`, assume the
infinite cluster meets `Q_t(z)`, and that at every site `c` of the lattice shell
`{|c - z|_∞ = t}` only finitely many cubes of center `c` fail to be pre-good and `T(c) ≤ P`. Let
`ρ, n` be natural numbers, `K = (2 (t + 2 (P + 1)) + 1)^d`, and assume
* `r + 2 (P + 1) + ρ n + 1 < t` and `t + 2 (P + 1) + ρ n ≤ b` (room for `n` moves of size `ρ`
  between the shell and the boundaries of the layer);
* `M(b) > 0` and `2 K M(r) < 2^n M(b)` (the passing condition with the budget of moves).

Then there is an open bond `(x_*, y_*)` of the infinite cluster such that `Q_ρ(x_*)` lies in
`Q_b(z) ∖ Q_r(z)`, `L u = 0` on the infinite cluster in `Q_ρ(x_*)`,
`|u x_* - u y_*| ≥ M(b) / K`, and every open bond of the infinite cluster with an endpoint in
`Q_ρ(x_*)` carries a drop at most `2 |u x_* - u y_*|`. -/
theorem exists_doubling_witness (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d}
    {r t b P ρ n : ℕ} (hSr : ∀ x ∈ S, x ∈ latticeCube z r) {y₀ : Site d}
    (hy₀ : y₀ ∈ infiniteCluster ω) (hy₀t : y₀ ∈ latticeCube z t)
    (hT : ∀ c ∈ latticeShell z t,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P)
    (hrt : r + (2 * (P + 1) + ρ * n + 1) < t) (htb : t + (2 * (P + 1) + ρ * n) ≤ b)
    (hMb : 0 < exteriorSup ω z b u)
    (hn : 2 * (2 * (t + 2 * (P + 1)) + 1) ^ d * exteriorSup ω z r u <
      2 ^ n * exteriorSup ω z b u) :
    ∃ xs ys, OpenAdj ω xs ys ∧ xs ∈ infiniteCluster ω ∧
      (∀ y ∈ latticeCube xs ρ, y ∈ latticeCube z b ∧ y ∉ latticeCube z r) ∧
      (∀ x ∈ infiniteCluster ω, x ∈ latticeCube xs ρ → laplacian ω u x = 0) ∧
      exteriorSup ω z b u / (2 * (t + 2 * (P + 1)) + 1) ^ d ≤ |u xs - u ys| ∧
      ∀ x y, OpenAdj ω x y → x ∈ infiniteCluster ω →
        (x ∈ latticeCube xs ρ ∨ y ∈ latticeCube xs ρ) → |u x - u y| ≤ 2 * |u xs - u ys| := by
  set Mb := exteriorSup ω z b u with hMb_def
  set Mr := exteriorSup ω z r u with hMr_def
  set m := ρ * n with hm
  have hrt' : r ≤ t := by omega
  have htb' : t ≤ b := by omega
  -- A large drop near the shell `S_t(z)`.
  obtain ⟨x₁, hx₁, x₂, hx₂, hosc⟩ := shell_osc_ge hd ha hg hasym hS hf hneutral hu hu0
    (fun x hx => latticeCube_mono hrt' (hSr x hx)) hy₀ hy₀t
  have hMtb : Mb ≤ exteriorSup ω z t u := exteriorSup_antitone hu0 htb'
  obtain ⟨x₀, y₀', hxy₀, hx₀V, -, hx₀Q, -, hdrop₀⟩ :=
    exists_openAdj_le_sub_of_mem_shellSites hd hT hx₁ hx₂ hMb (by linarith)
  -- Sites within `ρ n + 1` of `x₀` lie outside `Q_r(z)`.
  have hfar : ∀ y ∈ latticeCube x₀ (m + 1), y ∉ latticeCube z r := fun y hy =>
    notMem_latticeCube_of_mem_shellNeighbourhood (shellNeighbourhood_subset_add hx₀Q hy)
      (by omega)
  -- The doubling search on the open bonds of the infinite cluster.
  let R : Site d × Site d → Site d × Site d → Prop := fun e e' =>
    e'.1 ∈ infiniteCluster ω ∧ OpenAdj ω e'.1 e'.2 ∧ e'.1 ∈ latticeCube e.1 ρ
  let δ : Site d × Site d → ℝ := fun e => |u e.1 - u e.2|
  let Pk : ℕ → Site d × Site d → Prop := fun k e =>
    e.1 ∈ infiniteCluster ω ∧ OpenAdj ω e.1 e.2 ∧ e.1 ∈ latticeCube x₀ (ρ * k)
  have hP₀ : Pk 0 (x₀, y₀') :=
    ⟨hx₀V, hxy₀, by simpa using center_mem_latticeCube x₀ 0⟩
  have hPR : ∀ k e e', Pk k e → R e e' → Pk (k + 1) e' := fun k e e' he he' =>
    ⟨he'.1, he'.2.1, by
      rw [mul_add_one]
      exact latticeCube_subset_latticeCube_add he.2.2 he'.2.2⟩
  -- Edges reached within `n` moves have drop at most `2 M(r)`.
  have hbd : ∀ k ≤ n, ∀ e, Pk k e → δ e ≤ 2 * Mr := by
    rintro k hk ⟨x, y⟩ ⟨hxV, hxy, hx⟩
    have hρk : ρ * k ≤ m := Nat.mul_le_mul_left ρ hk
    have hx' : x ∈ latticeCube x₀ (m + 1) := latticeCube_mono (by omega) hx
    have hy' : y ∈ latticeCube x₀ (m + 1) :=
      latticeCube_mono (by omega) (latticeCube_subset_latticeCube_add hx hxy.mem_latticeCube_one)
    have h₁ := abs_le_exteriorSup hu0 hxV (hfar x hx')
    have h₂ := abs_le_exteriorSup hu0 (mem_infiniteCluster_of_openAdj hxV hxy) (hfar y hy')
    exact (abs_sub (u x) (u y)).trans (by linarith)
  -- The budget of moves suffices.
  have hK : (0 : ℝ) < (2 * (t + 2 * (P + 1)) + 1) ^ d := by positivity
  have hδ₀ : Mb / (2 * (t + 2 * (P + 1)) + 1) ^ d ≤ δ (x₀, y₀') := hdrop₀.trans (le_abs_self _)
  have hM : 2 * Mr < 2 ^ n * δ (x₀, y₀') := by
    have h₁ : 2 * Mr < 2 ^ n * (Mb / (2 * (t + 2 * (P + 1)) + 1) ^ d) := by
      rw [mul_div_assoc', lt_div_iff₀ hK]
      linarith
    have h₂ := mul_le_mul_of_nonneg_left hδ₀ (by positivity : (0 : ℝ) ≤ 2 ^ n)
    linarith
  obtain ⟨k, hk, ⟨hxsV, hxys, hxs⟩, hgrow, hstop⟩ :=
    exists_iterate_doublingStep_stop (R := R) (δ := δ) Pk hP₀ hPR hbd hM
  set e := (doublingStep R δ)^[k] (x₀, y₀') with he
  -- `Q_{ρ+1}(x_*) ⊆ Q_{ρ n + 1}(x₀)`.
  have hloc : ∀ N ≤ 1, ∀ y ∈ latticeCube e.1 (ρ + N), y ∈ latticeCube x₀ (m + N) := by
    intro N hN y hy
    have hρk : ρ * (k + 1) ≤ m := Nat.mul_le_mul_left ρ hk
    rw [mul_add_one] at hρk
    exact latticeCube_mono (by omega) (latticeCube_subset_latticeCube_add hxs hy)
  have hout : ∀ y ∈ latticeCube e.1 ρ, y ∉ latticeCube z r := fun y hy =>
    hfar y (latticeCube_mono (Nat.le_succ m) (hloc 0 (Nat.zero_le 1) y hy))
  refine ⟨e.1, e.2, hxys, hxsV, fun y hy => ⟨?_, hout y hy⟩, fun x hx hxQ => ?_, ?_, ?_⟩
  · -- `Q_ρ(x_*) ⊆ Q_b(z)`.
    have h₁ := shellNeighbourhood_subset_add hx₀Q (hloc 0 (Nat.zero_le 1) y hy)
    exact latticeCube_mono htb (shellNeighbourhood_subset_latticeCube z t _ h₁)
  · -- `L u = 0` on the infinite cluster in `Q_ρ(x_*)`.
    rw [hu x hx, hf x hx fun hxS => hout x hxQ (hSr x hxS)]
  · -- The drop at the witness edge.
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ δ (x₀, y₀') := abs_nonneg _
    exact hδ₀.trans (le_trans (by nlinarith) hgrow)
  · -- Drops near the witness edge.
    rintro x y hxy hxV (hxQ | hyQ)
    · exact hstop (x, y) ⟨hxV, hxy, hxQ⟩
    · rw [abs_sub_comm]
      exact hstop (y, x) ⟨mem_infiniteCluster_of_openAdj hxV hxy, hxy.symm, hyQ⟩

end SandpileBall
