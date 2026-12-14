import SandpilePercolationBall.LocalDensity.AssemblyMeasurable

/-!
# Locality of the local phase laws

Source, Section 3.1: the local group `𝒯_z` "can be computed locally by using just the witnesses
supported in `Q_{Am}(z)`, testing their equations also one step outside", and the phases needed
for the small balls are read from the "labeled graphs".

Two configurations `ω, ω'` have the *same labelled graph* in a set `Q` of sites when they agree on
every bond with both endpoints in `Q`, and have the same sites of the infinite cluster in `Q`. For
the cube `Q = Q_R(z)` this finite datum determines all the local objects at the centre `z`:

* the sets `S_z = V ∩ Q_{m+1}(z)` and the cluster balls `D_m(z) = V ∩ B_m(z)`, for `m + 1 ≤ R`;
* the Laplacian `L w` of every function `w` vanishing off `Q_n(z)`, for `n + 2 ≤ R`: it vanishes
  off `Q_{n+1}(z)`, and at a site of `Q_{n+1}(z)` it reads bonds with both endpoints in
  `Q_{n+2}(z)`; hence the lattices `representableLattice ω T (Q_n(z))` and the local lattice
  `localLattice ω z m A`, for `A m + 2 ≤ R`;
* the torsion function and the phase potentials of `D_m(z)`, which read the bonds at the sites of
  `D_m(z) ⊆ Q_m(z)`.

Consequently the local Haar probability `localHaar ω z m A (E ω)` of every event `E ω` on the
phases of `S_z` which is itself determined by the labelled graph in `Q_R(z)`, such as the test
events `B_z(η)`, only depends on the labelled graph in `Q_R(z)`. Since `S_z` depends on `ω`,
events are given as families `E T ω` of sets of phases on every finite set `T`, evaluated at
`T = S_z`.

## Main definitions

* `SameLabeledGraph Q ω ω'`: `ω` and `ω'` have the same labelled graph in `Q`.
* `IsLocalPhaseEvent Q E`: the family of events `E` only depends on the labelled graph in `Q`.
* `ballPhaseEvent z m P`: the events defined by a property of the cluster ball `D_m(z)`, of its
  torsion function and of the phase potential.

## Main statements

* `SameLabeledGraph.cubeSites_eq`, `SameLabeledGraph.clusterBall_eq`,
  `SameLabeledGraph.representableLattice_eq`, `SameLabeledGraph.mem_localLattice_iff`,
  `SameLabeledGraph.phasePotential_clusterBall_eq`, `SameLabeledGraph.torsion_clusterBall_eq`:
  locality of the local objects.
* `SameLabeledGraph.localHaar_eq`, `IsLocalPhaseEvent.localHaar_eq`: locality of the local Haar
  probabilities.
* `isLocalPhaseEvent_ballPhaseEvent`, `SameLabeledGraph.localHaar_testEvent_eq`: the events read
  from the cluster ball, and in particular the test events, are local.
-/

namespace SandpileBall

variable {d : ℕ} {ω ω' : Config d}

/-! ### Cubes -/

section Cubes

variable {c x : Site d} {n : ℕ}

theorem add_unitVec_mem_latticeCube (hx : x ∈ latticeCube c n) (i : Fin d) :
    x + unitVec i ∈ latticeCube c (n + 1) := fun j => by
  have h₁ := hx j
  have h₂ := abs_unitVec_apply_le i j
  rw [abs_le] at h₁ h₂ ⊢
  simp only [Pi.add_apply]
  push_cast
  constructor <;> linarith

theorem sub_unitVec_mem_latticeCube (hx : x ∈ latticeCube c n) (i : Fin d) :
    x - unitVec i ∈ latticeCube c (n + 1) := fun j => by
  have h₁ := hx j
  have h₂ := abs_unitVec_apply_le i j
  rw [abs_le] at h₁ h₂ ⊢
  simp only [Pi.sub_apply]
  push_cast
  constructor <;> linarith

/-- The cluster ball `D_m(c)` lies in the cube `Q_m(c)`. -/
theorem clusterBall_subset_latticeCube (ω : Config d) (c : Site d) (m : ℕ) :
    (clusterBall ω c m : Set (Site d)) ⊆ latticeCube c m := fun x hx i => by
  have h := abs_sub_lt_of_dist_toEuclidean_lt (mem_clusterBall.1 hx).2 i
  have h' : |x i - c i| < (m : ℤ) := by exact_mod_cast h
  exact h'.le

/-- A function vanishing off `Q_n(c)` has zero Laplacian off `Q_{n+1}(c)`. -/
theorem laplacian_eq_zero_off_latticeCube_succ {G : Type*} [AddCommGroup G] {w : Site d → G}
    (hw : ∀ y, y ∉ latticeCube c n → w y = 0) (hx : x ∉ latticeCube c (n + 1)) :
    laplacian ω w x = 0 := by
  have h₀ : w x = 0 := hw x fun h => hx (latticeCube_mono n.le_succ h)
  have h₁ : ∀ i, w (x + unitVec i) = 0 := fun i =>
    hw _ fun h => hx (by simpa using sub_unitVec_mem_latticeCube h i)
  have h₂ : ∀ i, w (x - unitVec i) = 0 := fun i =>
    hw _ fun h => hx (by simpa using add_unitVec_mem_latticeCube h i)
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [h₀, h₁ i, h₂ i, sub_zero, ite_self, add_zero]

end Cubes

/-! ### Labelled graphs -/

/-- Two configurations have the *same labelled graph* in a set `Q` of sites when they agree on
every bond with both endpoints in `Q`, and a site of `Q` is in the infinite cluster of one exactly
when it is in the infinite cluster of the other. -/
def SameLabeledGraph (Q : Set (Site d)) (ω ω' : Config d) : Prop :=
  (∀ b : Bond d, b.1 ∈ Q → b.1 + unitVec b.2 ∈ Q → ω b = ω' b) ∧
    ∀ x ∈ Q, (x ∈ infiniteCluster ω ↔ x ∈ infiniteCluster ω')

namespace SameLabeledGraph

variable {Q Q' : Set (Site d)}

theorem refl (Q : Set (Site d)) (ω : Config d) : SameLabeledGraph Q ω ω :=
  ⟨fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩

theorem symm (h : SameLabeledGraph Q ω ω') : SameLabeledGraph Q ω' ω :=
  ⟨fun b h₁ h₂ => (h.1 b h₁ h₂).symm, fun x hx => (h.2 x hx).symm⟩

theorem mono (h : SameLabeledGraph Q ω ω') (hQ : Q' ⊆ Q) : SameLabeledGraph Q' ω ω' :=
  ⟨fun b h₁ h₂ => h.1 b (hQ h₁) (hQ h₂), fun x hx => h.2 x (hQ hx)⟩

variable {c : Site d} {R n m A : ℕ}

/-- The bonds at a site of `Q_n(c)` have both endpoints in `Q_{n+1}(c)`. -/
theorem eq_and_eq (h : SameLabeledGraph (latticeCube c R) ω ω') (hn : n + 1 ≤ R) {x : Site d}
    (hx : x ∈ latticeCube c n) (i : Fin d) :
    ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i) := by
  have hR : latticeCube c (n + 1) ⊆ latticeCube c R := latticeCube_mono hn
  have hxR : x ∈ latticeCube c R := hR (latticeCube_mono n.le_succ hx)
  refine ⟨h.1 (x, i) hxR (hR (add_unitVec_mem_latticeCube hx i)),
    h.1 (x - unitVec i, i) (hR (sub_unitVec_mem_latticeCube hx i)) ?_⟩
  simpa using hxR

/-- The bonds at the sites of a subset of `Q_n(c)` agree, for `n + 1 ≤ R`. -/
theorem forall_bondsAt (h : SameLabeledGraph (latticeCube c R) ω ω') (hn : n + 1 ≤ R)
    {D : Finset (Site d)} (hD : (D : Set (Site d)) ⊆ latticeCube c n) :
    ∀ b ∈ bondsAt D, ω b = ω' b := by
  intro b hb
  simp only [bondsAt, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_image] at hb
  rcases hb with hb | ⟨⟨x, i⟩, hx, rfl⟩
  · exact (h.eq_and_eq hn (hD hb) b.2).1
  · exact (h.eq_and_eq hn (hD hx) i).2

/-- The sets `V ∩ Q_n(c)` agree, for `n ≤ R`. -/
theorem cubeSites_eq (h : SameLabeledGraph (latticeCube c R) ω ω') (hn : n ≤ R) :
    cubeSites ω c n = cubeSites ω' c n := by
  ext x
  rw [mem_cubeSites, mem_cubeSites]
  exact and_congr_right fun hx => h.2 x (latticeCube_mono hn hx)

/-- The cluster balls `D_m(c) = V ∩ B_m(c)` agree, for `m ≤ R`. -/
theorem clusterBall_eq (h : SameLabeledGraph (latticeCube c R) ω ω') (hm : m ≤ R) :
    clusterBall ω c m = clusterBall ω' c m := by
  have key : ∀ {ω₁ ω₂ : Config d}, SameLabeledGraph (latticeCube c R) ω₁ ω₂ →
      ∀ x ∈ clusterBall ω₁ c m, x ∈ clusterBall ω₂ c m := fun h' x hx =>
    mem_clusterBall.2 ⟨(h'.2 x (latticeCube_mono hm (clusterBall_subset_latticeCube _ c m hx))).1
      (mem_clusterBall.1 hx).1, (mem_clusterBall.1 hx).2⟩
  ext x
  exact ⟨key h x, key h.symm x⟩

/-- The phase potentials of the cluster balls `D_m(c)` agree, for `m + 1 ≤ R`. -/
theorem phasePotential_clusterBall_eq (h : SameLabeledGraph (latticeCube c R) ω ω')
    (hm : m + 1 ≤ R) :
    phasePotential ω (clusterBall ω c m) = phasePotential ω' (clusterBall ω' c m) := by
  have hD := clusterBall_subset_latticeCube ω c m
  rw [← h.clusterBall_eq (by omega)]
  funext r
  exact phasePotential_congr_config (h.forall_bondsAt hm hD)
    (iff_of_true (coe_clusterBall_subset c m) fun x hx =>
      (h.2 x (latticeCube_mono (by omega) (hD hx))).1 (coe_clusterBall_subset c m hx)) r

/-- The torsion functions of the cluster balls `D_m(c)` agree, for `m + 1 ≤ R`. -/
theorem torsion_clusterBall_eq (h : SameLabeledGraph (latticeCube c R) ω ω') (hm : m + 1 ≤ R) :
    torsion ω (clusterBall ω c m) = torsion ω' (clusterBall ω' c m) := by
  rw [← h.clusterBall_eq (by omega)]
  exact torsion_congr_config (h.forall_bondsAt hm (clusterBall_subset_latticeCube ω c m))

/-- The Laplacians of a function vanishing off `Q_n(c)` agree, for `n + 2 ≤ R`. -/
theorem laplacian_eq {G : Type*} [AddCommGroup G] (h : SameLabeledGraph (latticeCube c R) ω ω')
    (hn : n + 2 ≤ R) {w : Site d → G} (hw : ∀ y, y ∉ latticeCube c n → w y = 0) (x : Site d) :
    laplacian ω w x = laplacian ω' w x := by
  by_cases hx : x ∈ latticeCube c (n + 1)
  · exact laplacian_congr_config w (h.eq_and_eq (by omega) hx)
  · rw [laplacian_eq_zero_off_latticeCube_succ hw hx,
      laplacian_eq_zero_off_latticeCube_succ hw hx]

/-- The integer charges on `T` represented by witnesses supported in `V ∩ Q_n(c)` agree, for
`n + 2 ≤ R`. -/
theorem representableLattice_eq (h : SameLabeledGraph (latticeCube c R) ω ω') (hn : n + 2 ≤ R)
    (T : Finset (Site d)) :
    representableLattice ω T (latticeCube c n) = representableLattice ω' T (latticeCube c n) := by
  have hV : latticeCube c n ∩ infiniteCluster ω = latticeCube c n ∩ infiniteCluster ω' := by
    ext x
    exact and_congr_right fun hx => h.2 x (latticeCube_mono (by omega) hx)
  ext f
  rw [mem_representableLattice, mem_representableLattice, hV]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun hw => ?_
  have hw' : ∀ y, y ∉ latticeCube c n → w y = 0 :=
    fun y hy => Function.notMem_support.1 fun h' => hy (hw h').1
  exact forall_congr' fun x => by rw [h.laplacian_eq hn hw' x]

/-- **Locality of the local group.** For `A m + 2 ≤ R`, a charge `f` on a finite set `T`, read as
a charge on `S_c = V ∩ Q_{m+1}(c)` when `S_c = T`, lies in the local lattice of `ω` exactly when
it lies in that of `ω'`. -/
theorem mem_localLattice_iff (h : SameLabeledGraph (latticeCube c R) ω ω') (hR : A * m + 2 ≤ R)
    {T : Finset (Site d)} (hT : cubeSites ω c (m + 1) = T) (hT' : cubeSites ω' c (m + 1) = T)
    (f : T → ℤ) :
    (fun x : cubeSites ω c (m + 1) => f ⟨x, hT ▸ x.2⟩) ∈ localLattice ω c m A ↔
      (fun x : cubeSites ω' c (m + 1) => f ⟨x, hT' ▸ x.2⟩) ∈ localLattice ω' c m A := by
  rw [localLattice, localLattice, mem_representableLattice_congr hT,
    mem_representableLattice_congr hT', h.representableLattice_eq hR]

/-- **Locality of the local Haar law.** Let `E T ω` be a family of events on the phases of the
finite sets `T` with `E T ω = E T ω'` for every `T`. For `A m + 2 ≤ R` and `m + 1 ≤ R`, the
local Haar probability of `E S_c` at `ω` equals that at `ω'`, where `S_c = V ∩ Q_{m+1}(c)`. -/
theorem localHaar_eq (h : SameLabeledGraph (latticeCube c R) ω ω') (hR₁ : A * m + 2 ≤ R)
    (hR₂ : m + 1 ≤ R) {E : (T : Finset (Site d)) → Config d → Set (T → UnitAddCircle)}
    (hE : ∀ T, E T ω = E T ω') :
    localHaar ω c m A (E (cubeSites ω c (m + 1)) ω) =
      localHaar ω' c m A (E (cubeSites ω' c (m + 1)) ω') := by
  let F : Config d → Finset (Site d) → ENNReal := fun ω₀ T =>
    haarAnnihilator (representableLattice ω₀ T (latticeCube c (A * m))) (E T ω₀)
  have key : ∀ T, F ω T = F ω' T := fun T => by
    simp only [F]
    rw [h.representableLattice_eq hR₁, hE T]
  change F ω (cubeSites ω c (m + 1)) = F ω' (cubeSites ω' c (m + 1))
  rw [h.cubeSites_eq hR₂]
  exact key _

end SameLabeledGraph

/-! ### Local events -/

section Events

/-- A family `E T ω` of events on the phases of the finite sets `T` is *local in `Q`* when it only
depends on the labelled graph in `Q`. -/
def IsLocalPhaseEvent (Q : Set (Site d))
    (E : (T : Finset (Site d)) → Config d → Set (T → UnitAddCircle)) : Prop :=
  ∀ ω ω', SameLabeledGraph Q ω ω' → ∀ T, E T ω = E T ω'

variable {Q Q' : Set (Site d)} {E : (T : Finset (Site d)) → Config d → Set (T → UnitAddCircle)}
  {c : Site d} {R m A : ℕ}

theorem IsLocalPhaseEvent.mono (hE : IsLocalPhaseEvent Q E) (hQ : Q ⊆ Q') :
    IsLocalPhaseEvent Q' E :=
  fun ω ω' h => hE ω ω' (h.mono hQ)

/-- **Locality of the local Haar probabilities of local events.** For an event local in `Q_R(c)`
with `A m + 2 ≤ R` and `m + 1 ≤ R`, the local Haar probability `localHaar ω c m A (E S_c ω)` only
depends on the labelled graph in `Q_R(c)`. -/
theorem IsLocalPhaseEvent.localHaar_eq (hE : IsLocalPhaseEvent (latticeCube c R) E)
    (h : SameLabeledGraph (latticeCube c R) ω ω') (hR₁ : A * m + 2 ≤ R) (hR₂ : m + 1 ≤ R) :
    localHaar ω c m A (E (cubeSites ω c (m + 1)) ω) =
      localHaar ω' c m A (E (cubeSites ω' c (m + 1)) ω') :=
  h.localHaar_eq hR₁ hR₂ (hE ω ω' h)

/-- The event on the phases `r` of a finite set `T` that a property `P` holds for the cluster ball
`D = D_m(z)`, its torsion function `τ_D`, and the phase potential `v_D(r)` of the extension of `r`
by zero. -/
def ballPhaseEvent (z : Site d) (m : ℕ)
    (P : Finset (Site d) → (Site d → ℝ) → (Site d → ℝ) → Prop) (T : Finset (Site d))
    (ω : Config d) : Set (T → UnitAddCircle) :=
  {r | P (clusterBall ω z m) (torsion ω (clusterBall ω z m))
    (phasePotential ω (clusterBall ω z m) (extendPhase r))}

/-- The events read from the cluster ball `D_m(z)` are local in `Q_{m+1}(z)`. -/
theorem isLocalPhaseEvent_ballPhaseEvent (z : Site d) (m : ℕ)
    (P : Finset (Site d) → (Site d → ℝ) → (Site d → ℝ) → Prop) :
    IsLocalPhaseEvent (latticeCube z (m + 1)) (ballPhaseEvent z m P) := by
  intro ω ω' h T
  simp only [ballPhaseEvent]
  rw [h.phasePotential_clusterBall_eq le_rfl, h.torsion_clusterBall_eq le_rfl,
    h.clusterBall_eq m.le_succ]

/-- The test event `B_z(η)` is the event read from the cluster ball `D_m(z)` that
`|v - lam τ| > η m²` somewhere on `D_m(z)`. -/
theorem testEvent_eq_ballPhaseEvent (ω : Config d) (z : Site d) (m : ℕ) (lam η : ℝ) :
    testEvent ω z m lam η = ballPhaseEvent z m
      (fun D τ v => ∃ x ∈ D, η * (m : ℝ) ^ 2 < |v x - lam * τ x|) (cubeSites ω z (m + 1)) ω :=
  rfl

/-- **Locality of the local test probabilities.** For `A m + 2 ≤ R` and `m + 1 ≤ R`, the local
Haar probability of the test event `B_c(η)` only depends on the labelled graph in `Q_R(c)`. -/
theorem SameLabeledGraph.localHaar_testEvent_eq (h : SameLabeledGraph (latticeCube c R) ω ω')
    (hR₁ : A * m + 2 ≤ R) (hR₂ : m + 1 ≤ R) (lam η : ℝ) :
    localHaar ω c m A (testEvent ω c m lam η) = localHaar ω' c m A (testEvent ω' c m lam η) :=
  ((isLocalPhaseEvent_ballPhaseEvent c m
    fun D τ v => ∃ x ∈ D, η * (m : ℝ) ^ 2 < |v x - lam * τ x|).mono
      (latticeCube_mono hR₂)).localHaar_eq h hR₁ hR₂

end Events

end SandpileBall
