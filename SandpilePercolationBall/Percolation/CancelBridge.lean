import SandpilePercolationBall.Percolation.CancelReveal
import SandpilePercolationBall.LocalDensity.RegularityBand

/-!
# The data of the cancellation estimate and of Proposition 3.6

The data `RevealData` of the cancellation estimate agree with the data `revealBits` used for
Proposition 3.6 when the direction of the candidate bonds is the first coordinate direction: the
mesh spacings agree, the candidates agree, and so do the bonds that may be changed. The
regularity `RevealData.Regular` does not depend on the set `A'`, so it defines events
`regularEvents` of regularity at scale `D` about `o'` for the length `B` of the paths around the
bonds and the first coordinate direction. Band regularity (`IsBandRegular`, exponent `K`),
together with the symmetry of the Green function and the supply condition, gives
`RevealData.Regular` with `P_D = (log D)^K`.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-- The mesh spacing of `RevealData` is `revealMesh`, the one used for Proposition 3.6. -/
lemma meshSpacing_eq_revealMesh (D : ℕ) : meshSpacing D = revealMesh D := rfl

/-- The data `RevealData` of a finite set `A' ⊆ Q_{D²}(o')` with candidates in the first coordinate
direction. -/
noncomputable def RevealData.ofFirst (hd : 1 ≤ d) (D : ℕ) (o' : Site d) (A' : Finset (Site d))
    (h : ∀ x ∈ A', x ∈ latticeCube o' (D ^ 2)) (B : ℕ) (ω₀ : Config d) : RevealData d :=
  ⟨D, o', A', h, ⟨0, hd⟩, B, ω₀⟩

/-- The candidates in the first coordinate direction are `revealCandidates`. -/
theorem RevealData.candidates_ofFirst (hd : 1 ≤ d) (D : ℕ) (o' : Site d) (A' : Finset (Site d))
    (h : ∀ x ∈ A', x ∈ latticeCube o' (D ^ 2)) (B : ℕ) (ω₀ : Config d) :
    (RevealData.ofFirst hd D o' A' h B ω₀).candidates = revealCandidates A' D := by
  classical
  ext ⟨x, i⟩
  simp only [RevealData.candidates, RevealData.meshSites, RevealData.ofFirst, revealCandidates,
    mem_image, mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    exact ⟨mem_filter.2 (mem_filter.1 hy), mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  · rintro ⟨hx, hi⟩
    exact ⟨x, mem_filter.2 (mem_filter.1 hx), rfl, Fin.ext (mem_filter.1 hi).2.symm⟩

/-- The bonds of `RevealData.ofFirst` that may be changed are `revealBits`. -/
theorem RevealData.unrevealed_ofFirst (hd : 1 ≤ d) (D : ℕ) (o' : Site d) (A' : Finset (Site d))
    (h : ∀ x ∈ A', x ∈ latticeCube o' (D ^ 2)) (B : ℕ) (ω₀ : Config d) :
    (RevealData.ofFirst hd D o' A' h B ω₀).unrevealed = revealBits A' D B ω₀ := by
  rw [RevealData.unrevealed, RevealData.candidates_ofFirst]
  rfl

/-- The regularity of `ω` at scale `D` about `o'`, for the length `B` of the paths around the
bonds and candidates in the first coordinate direction: some Green function of `ω` normalized at
infinity satisfies `RevealData.Regular`, which does not involve the set `A'`. -/
def regularEvents (hd : 1 ≤ d) (sd : SupplyData d) (a θ C₀ Cg CP : ℝ) (B D : ℕ) (o' : Site d) :
    Set (Config d) :=
  {ω | ∃ g : Site d → Site d → ℝ,
    (RevealData.ofFirst hd D o' ∅ (by simp) B ω).Regular sd g a θ C₀ Cg CP}

/-- The regularity of `RevealData.ofFirst` is membership in `regularEvents`. -/
theorem RevealData.regular_ofFirst_iff (hd : 1 ≤ d) (sd : SupplyData d) {a θ C₀ Cg CP : ℝ}
    (D : ℕ) (o' : Site d) (A' : Finset (Site d)) (h : ∀ x ∈ A', x ∈ latticeCube o' (D ^ 2))
    (B : ℕ) (ω₀ : Config d) :
    (∃ g, (RevealData.ofFirst hd D o' A' h B ω₀).Regular sd g a θ C₀ Cg CP) ↔
      ω₀ ∈ regularEvents hd sd a θ C₀ Cg CP B D o' :=
  ⟨fun ⟨g, h⟩ => ⟨g, ⟨h.normalized, h.symm, h.green, h.preGood, h.connThreshold_le, h.supply⟩⟩,
    fun ⟨g, h⟩ => ⟨g, ⟨h.normalized, h.symm, h.green, h.preGood, h.connThreshold_le, h.supply⟩⟩⟩

/-- **Band regularity gives the regularity of `RevealData`.** If `ω₀` is band-regular at scale `D`
about `o'` with exponent `K` (`IsBandRegular`), `g` is a Green function of `ω₀` normalized at
infinity and symmetric on `V`, and the supply condition holds, then `RevealData.Regular` holds
with `θ = θ(p)`, the density constant at radius `10`, the thresholds `max (M(y), 1)` and
`P_D = (log D)^K`. -/
theorem RevealData.regular_of_isBandRegular (rd : RevealData d) (sd : SupplyData d)
    {p : unitInterval} {a Cg : ℝ} {M : Site d → Config d → ℝ} {K : ℕ}
    (h : IsBandRegular p a Cg M K rd.D rd.o' rd.ω₀) {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a rd.ω₀ g)
    (hsymm : ∀ x ∈ infiniteCluster rd.ω₀, ∀ y ∈ infiniteCluster rd.ω₀, g x y = g y x)
    (hsupply : ∀ (b : Fin sd.N) (q : Space d), (∀ i, |q i - rd.o' i| ≤ 2 * (rd.D : ℝ) ^ 2) →
      ∃ x : Site d, (∀ i, |(x i : ℝ) - q i| ≤ (rd.D : ℝ) ^ (0.16 : ℝ)) ∧
        (∀ i, (meshSpacing rd.D : ℤ) ∣ x i) ∧ rd.ω₀ (x, rd.dir) = true ∧
        x ∈ infiniteCluster rd.ω₀ ∧ HasBypass rd.ω₀ (x, rd.dir) rd.B ∧
        liftDrop rd.ω₀ (x, rd.dir) ∈ Metric.ball (sd.ζ b) (sd.r b)) :
    rd.Regular sd g a (percolationProbability d p) (densityConstant d 10) Cg K := by
  have hP : polylogThreshold K rd.D = Real.log rd.D ^ K := Real.rpow_natCast _ _
  refine ⟨hg, hsymm, ⟨fun y => max (M y rd.ω₀) 1, h.green.2 g hg, fun z hz _ s hs =>
    h.goodScale z hz s (hP ▸ hs)⟩, fun z _ => h.preGood z, fun z hz => ?_, hsupply⟩
  rw [hP]
  exact (Nat.cast_le.2 (h.connThreshold_le z hz)).trans
    (Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg _) _))

end SandpileBall
