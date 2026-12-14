import SandpilePercolationBall.LocalDensity.ProtectMomentMeas

/-!
# Measurable selection of lift differences

Let `S ⊆ α × β` be a Borel subset of a product of standard Borel spaces, and `U ⊆ α` a Borel set
over which every fibre of `S` is a single point. Then the function sending `a ∈ U` to the unique
`b` with `(a, b) ∈ S` extends to a Borel function on `α`
(`exists_measurable_forall_mem_of_existsUnique`). Indeed, for a Borel set `W ⊆ β`, its preimage
on `U` is the projection of `S ∩ (U × W)`, and the projection is injective on `S ∩ (U × β)`, so
the Lusin–Souslin theorem applies.

We apply this to the coordinate lift. If almost surely coordinate lifts exist and are unique up to
constants, then for a fixed site `z` the differences `Φ(x) - Φ(z)` of the chosen coordinate lift,
for `x` in the infinite cluster `V`, are almost surely equal to a measurable function of the
configuration on the event `z ∈ V` (`exists_measurable_ae_chosenLift_sub`): they are the values of
the unique lift normalized by `Φ(z) = 0` and `Φ = 0` off `V`, and these normalized lifts form a
Borel set (`measurableSet_normalizedLiftsAt`).

## Main results

* `exists_measurable_forall_mem_of_existsUnique`: measurable selection in uniquely solvable
  Borel relations between standard Borel spaces.
* `exists_measurable_ae_chosenLift_sub`: the lift differences are a random variable on the
  infinite cluster.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

open scoped Classical in
/-- **Measurable selection for uniquely solvable Borel relations.** If `S ⊆ α × β` is Borel, with
`α` and `β` standard Borel, and over a Borel set `U` every fibre of `S` is a single point, then
some Borel function `F : α → β` has its graph over `U` inside `S`. -/
theorem exists_measurable_forall_mem_of_existsUnique {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {S : Set (α × β)} (hS : MeasurableSet S) {U : Set α} (hU : MeasurableSet U)
    (h : ∀ a ∈ U, ∃! b, (a, b) ∈ S) :
    ∃ F : α → β, Measurable F ∧ ∀ a ∈ U, (a, F a) ∈ S := by
  obtain ⟨b₀⟩ := ‹Nonempty β›
  set F : α → β := fun a => if ha : a ∈ U then (h a ha).exists.choose else b₀ with hFdef
  have hF : ∀ a ∈ U, (a, F a) ∈ S := fun a ha => by
    simp only [hFdef, ha, ↓reduceDIte]
    exact (h a ha).exists.choose_spec
  have hFU : ∀ a, a ∉ U → F a = b₀ := fun a ha => by
    simp only [hFdef, ha, ↓reduceDIte]
  refine ⟨F, fun W hW => ?_, hF⟩
  have hinj : Set.InjOn Prod.fst (S ∩ Prod.fst ⁻¹' U) := by
    rintro ⟨a, b⟩ ⟨hab, ha⟩ ⟨a', b'⟩ ⟨hab', -⟩ haa'
    dsimp only at haa' hab hab' ha
    subst haa'
    exact Prod.ext rfl ((h a ha).unique hab hab')
  have heq : F ⁻¹' W =
      Prod.fst '' (S ∩ Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' W) ∪ (Uᶜ ∩ {_a | b₀ ∈ W}) := by
    ext a
    constructor
    · intro haW
      by_cases ha : a ∈ U
      · exact Or.inl ⟨(a, F a), ⟨⟨hF a ha, ha⟩, haW⟩, rfl⟩
      · refine Or.inr ⟨ha, ?_⟩
        change b₀ ∈ W
        rw [← hFU a ha]
        exact haW
    · rintro (⟨⟨a', b⟩, ⟨⟨hab, ha⟩, hbW⟩, rfl⟩ | ⟨ha, hb₀⟩)
      · change F a' ∈ W
        rw [(h a' ha).unique (hF a' ha) hab]
        exact hbW
      · change F a ∈ W
        rw [hFU a ha]
        exact hb₀
  rw [heq]
  refine MeasurableSet.union ?_ (hU.compl.inter (MeasurableSet.const _))
  exact ((hS.inter (measurable_fst hU)).inter (measurable_snd hW)).image_of_measurable_injOn
    measurable_fst (hinj.mono Set.inter_subset_left)

/-- A lift normalized at a site `z` of the infinite cluster is the difference `Φ(x) - Φ(z)` of
any coordinate lift `Φ`, on the infinite cluster, when lifts are unique up to constants. -/
theorem eq_sub_of_mem_normalizedLiftsAt {ω : Config d} (hU : CoordinateLiftsUnique ω)
    {z : Site d} (hz : z ∈ infiniteCluster ω) {Φ Ψ : Site d → Space d}
    (hΦ : IsCoordinateLift ω 0 Φ) (hΨ : (ω, Ψ) ∈ normalizedLiftsAt z) :
    ∀ x ∈ infiniteCluster ω, Ψ x = Φ x - Φ z := by
  obtain ⟨c, hc⟩ := hU 0 0 Φ Ψ hΦ hΨ.1
  have hcz : c = -Φ z := by
    have := hc z hz
    have hΨz : Ψ z = 0 := hΨ.2.1
    rw [hΨz] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  intro x hx
  rw [hc x hx, hcz, sub_eq_add_neg]

/-- **The lift differences are a random variable on the infinite cluster.** If almost surely
coordinate lifts exist and are unique up to constants, then for every site `z` some measurable
function of the configuration almost surely equals `x ↦ Φ(x) - Φ(z)` on the infinite cluster,
for the chosen coordinate lift `Φ`, whenever `z` lies in the infinite cluster. -/
theorem exists_measurable_ae_chosenLift_sub {p : unitInterval}
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) (z : Site d) :
    ∃ F : Config d → Site d → Space d, Measurable F ∧ ∀ᵐ ω ∂percolation d p,
      z ∈ infiniteCluster ω → ∀ x ∈ infiniteCluster ω, F ω x = chosenLift ω x - chosenLift ω z := by
  set μ := percolation d p
  set H : Set (Config d) :=
    {ω | CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ}
  set G : Set (Config d) := (toMeasurable μ Hᶜ)ᶜ
  have hGH : G ⊆ H := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable μ Hᶜ h)
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by
    rw [ae_iff]
    change μ Gᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 hae
  set U : Set (Config d) := G ∩ {ω | z ∈ infiniteCluster ω}
  have hUm : MeasurableSet U :=
    (measurableSet_toMeasurable μ Hᶜ).compl.inter (measurableSet_mem_infiniteCluster z)
  have huniq : ∀ ω ∈ U, ∃! Ψ, (ω, Ψ) ∈ normalizedLiftsAt z := by
    intro ω hω
    obtain ⟨hlu, hex⟩ := hGH hω.1
    have hΦ := isCoordinateLift_chosenLift hex
    obtain ⟨Ψ, hΨ⟩ := exists_mem_normalizedLiftsAt hΦ hω.2
    refine ⟨Ψ, hΨ, fun Ψ' hΨ' => funext fun y => ?_⟩
    by_cases hy : y ∈ infiniteCluster ω
    · rw [eq_sub_of_mem_normalizedLiftsAt hlu hω.2 hΦ hΨ' y hy,
        eq_sub_of_mem_normalizedLiftsAt hlu hω.2 hΦ hΨ y hy]
    · exact (hΨ'.2.2 y hy).trans (hΨ.2.2 y hy).symm
  obtain ⟨F, hFm, hF⟩ :=
    exists_measurable_forall_mem_of_existsUnique (measurableSet_normalizedLiftsAt z) hUm huniq
  refine ⟨F, hFm, ?_⟩
  filter_upwards [hGae] with ω hω hz x hx
  exact eq_sub_of_mem_normalizedLiftsAt (hGH hω).1 hz
    (isCoordinateLift_chosenLift (hGH hω).2) (hF ω ⟨hω, hz⟩) x hx

end SandpileBall
