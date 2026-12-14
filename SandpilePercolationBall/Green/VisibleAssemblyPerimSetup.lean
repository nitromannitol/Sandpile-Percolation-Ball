import SandpilePercolationBall.Green.VisibleAssemblyPairAll
import SandpilePercolationBall.Green.VisibleAssemblyScale
import SandpilePercolationBall.Green.ObservationDecay
import SandpilePercolationBall.Percolation.PerimFrameBound

/-!
# Observations at positions, and their decay

`PerimSetup.VisibleSetup` states what is required of the observations of a `PerimSetup`. The
observation at a position is a multiple of the norm `obsNorm` on `V ∩ B_{l/10}` about a center,
taken orthogonally to `A_{d+3}`. At a regular position (2.4) holds and all scales `≥ T₀` are good
near the center. The candidate bonds lie at distance of order `l` from the center, and the good
ones have drops at least `l^{-α/4}`.

On a regular tile of side `l` the condition at a regular position holds with `T₀ = 10 l^μ`. If
the observed norm of a neutral charge is large at its own position, then at another position it is
smaller by the factor `ε₀ (1 + |pos o - pos o'|)^{-(2d+3/2)}`.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### Charges carried by pairs -/

/-- The charge of finitely many pairs vanishes off a set containing the endpoints. -/
theorem dipoleCharge_eq_zero_of_notMem {n : ℕ} {b : Fin n → Bond d} (c : Fin n → ℝ)
    {S : Finset (Site d)} (hx : ∀ i, (b i).1 ∈ S) (hy : ∀ i, (b i).1 + unitVec (b i).2 ∈ S)
    {y : Site d} (hyS : y ∉ S) : dipoleCharge b c y = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h₁ : y ≠ (b i).1 := fun h => hyS (h ▸ hx i)
  have h₂ : y ≠ (b i).1 + unitVec (b i).2 := fun h => hyS (h ▸ hy i)
  simp [bondDipole, dipole, h₁, h₂]

/-- The charge of finitely many pairs is neutral. -/
theorem sum_dipoleCharge_eq_zero {n : ℕ} {b : Fin n → Bond d} (c : Fin n → ℝ)
    {S : Finset (Site d)} (hx : ∀ i, (b i).1 ∈ S) (hy : ∀ i, (b i).1 + unitVec (b i).2 ∈ S) :
    ∑ y ∈ S, dipoleCharge b c y = 0 := by
  have h := sum_mul_dipoleCharge c hx hy (fun _ => 1)
  simpa [bondDiff] using h

/-! ### Regular tiles -/

/-- **(2.4) and good scales on a regular tile.** Let `ω` be regular at the center `c` from the
scale `l`, and let the normalized Green function `g` satisfy (2.4) beyond a minimal scale `T`.
Then `g` satisfies (2.4) with a larger constant beyond `regularTileThresholdAll`, and every scale
`s ≥ 10 l^μ` is good at every vertex of a set `U ⊆ Q_N(c)`, `2 N ≤ l^B`. -/
theorem IsRegularTile.hasGreenAsymptotics_and_isGoodScale (hd : 2 ≤ d) {P : TileParams d}
    {l : ℕ} {c : Site d} {ω : Config d} (hreg : IsRegularTile P l c ω) (hl : 400 ≤ l)
    (hB : 2 ≤ P.B) (hμ : 0 ≤ P.μ) (hμB : 2 * P.μ ≤ P.B) (hCg : 0 ≤ P.Cg)
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d P.a ω g) {T : Site d → ℝ}
    (hT : HasGreenAsymptotics d P.a P.Cg ω g T) {N : ℕ} (hN : 2 * N ≤ l ^ P.B)
    {U : Set (Site d)} (hU : U ⊆ latticeCube c N) :
    HasGreenAsymptotics d P.a (tileGreenConstant d P.Cg) ω g (regularTileThresholdAll P l c T) ∧
      ∀ x ∈ U, ∀ s ≥ 10 * (l : ℝ) ^ P.μ,
        IsGoodScale ω P.θ P.C₀ (regularTileThresholdAll P l c T) x s :=
  ⟨hreg.hasGreenAsymptotics_all hd (by omega) hB hμ hμB hCg hg hT,
    fun _ hx _ hs => hreg.isGoodScale_of_le hl hB hμ hμB T hN (hU hx) hs⟩

namespace PerimSetup

/-- **Compatibility of a `PerimSetup` with the observations.** The data are the density `θ` with
constant `C₀`, the constant `Cg` of (2.4), the radius `R`, the margin `κ₁`, an initial scale
`T₀ ≤ K₁ l^μ` with `T₀² ≤ κ₁ l`, where `l` is the tile side, and drops at least `l^{-α/4}`. -/
structure VisibleSetup (S : PerimSetup d) (θ C₀ Cg R κ₁ K₁ μ α : ℝ) where
  /-- The observation center of a position. -/
  ctr : Site d → Site d
  /-- The spacing of positions in units of the tile side. -/
  K : ℝ
  /-- The initial scale. -/
  T₀ : ℝ
  /-- The normalization of the observations. -/
  ν : ℝ
  ν_pos : 0 < ν
  /-- The observation is the observed norm on `V ∩ B_{l/10}` about the center, projected off
  `A_{d+3}`, up to the factor `ν`. -/
  vecNorm_obs : ∀ ω ∈ S.greenSet, ∀ (o : Site d) (h : Site d → ℝ), vecNorm (S.obs ω o h) =
    ν * obsNorm (S.l : ℝ) (clusterBall ω (ctr o) ((S.l : ℝ) / 10))
      (harmonicGrowth ω (ctr o) (d + 3)) h
  /-- The Green functions are symmetric on the infinite cluster. -/
  green_symm : ∀ ω ∈ S.greenSet, ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω,
    S.green ω x y = S.green ω y x
  /-- At a regular position, (2.4) holds and all scales `≥ T₀` are good within `R l` of the
  center. -/
  reg_good : ∀ ω ∈ S.greenSet, ∀ o, S.reg o ω → ∃ T : Site d → ℝ,
    HasGreenAsymptotics d S.a Cg ω (S.green ω) T ∧
      ∀ x : Site d, dist (toEuclidean x) (toEuclidean (ctr o)) ≤ R * S.l →
        ∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s
  /-- The candidate bonds lie at distance between `(1/10 + κ₁/2) l` and `R l` from the center. -/
  letter_dist : ∀ o κ k, (1 / 10 + κ₁ / 2) * (S.l : ℝ) ≤
      dist (toEuclidean (S.letter o κ k).1) (toEuclidean (ctr o)) ∧
    dist (toEuclidean (S.letter o κ k).1) (toEuclidean (ctr o)) ≤ R * S.l
  /-- Positions are the centers in units `K l`. -/
  pos_eq : ∀ o, S.pos o = ((K * S.l)⁻¹ : ℝ) • toEuclidean (ctr o)
  sq_le : T₀ ^ 2 ≤ κ₁ * S.l
  le_rpow : T₀ ≤ K₁ * (S.l : ℝ) ^ μ
  /-- Good candidate bonds have drops at least `l^{-α/4}` for every choice of harmonic
  coordinates. -/
  drop : ∀ ω ∈ S.greenSet, ∀ (u : Site d → ℝ) (o : Site d) (b : Bond d),
    S.IsGoodLetter ω u o b → ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      (S.l : ℝ) ^ (-(α / 4)) ≤ ‖liftDiff Φ b‖

variable {S : PerimSetup d} {θ C₀ Cg R κ₁ K₁ μ α : ℝ}

/-- **Decay at another position.** Let the positions `o, o'` be separated, `o'` regular for `ω`,
and let `f` be a neutral charge near the center of `o`. If the observed norm of `G f` at `o` is
at least `c₁ l^{2-d} M_{R_t}(f)` and the spacing `K` is large, then the observed norm at `o'` is at
most `ε₀ (1 + |pos o - pos o'|)^{-(2d+3/2)}` times the one at `o`, with `ε₀ = perimEps d`. -/
theorem VisibleSetup.obsNorm_le_perimEps (V : S.VisibleSetup θ C₀ Cg R κ₁ K₁ μ α)
    (hd : 2 ≤ d) (ha : 0 < S.a) {CL TL : ℝ}
    (hLift : ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d S.a ω g → HasGreenAsymptotics d S.a Cg ω g T →
      ∀ (z : Site d) (T₀ : ℝ), TL ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) →
      ∃ L, IsLift ω z T₀ CL (d + 3) L)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hK : 2 * decaySpacing d S.a Cg CL c₁ (perimEps d) ≤ V.K)
    (hKR : 9 * R + 4 ≤ V.K) (hTL : TL ≤ V.T₀) (hT₀ : 0 < V.T₀)
    (hT₀l : V.T₀ ≤ (S.l : ℝ) / 10) (hl : 10 ≤ (S.l : ℝ)) (hR : 0 ≤ R)
    {ω : Config d} (hω : ω ∈ S.greenSet) {o o' : Site d} (hsep : SupSeparated S.K₀ o o')
    (hreg : S.reg o' ω) {c : Site d}
    (hc : dist (toEuclidean c) (toEuclidean (V.ctr o)) ≤ R * S.l)
    {Rt : ℝ} (hRt : Rt ≤ (2 * R + 1) * S.l) {Sf : Finset (Site d)}
    (hS : Sf ⊆ clusterBall ω c Rt) {f : Site d → ℝ} (hf : ∀ y, y ∉ Sf → f y = 0)
    (hneutral : ∑ y ∈ Sf, f y = 0)
    (hvis : c₁ * (S.l : ℝ) ^ (2 - (d : ℝ)) * testNorm ω c Rt f ≤
      obsNorm (S.l : ℝ) (clusterBall ω (V.ctr o) ((S.l : ℝ) / 10))
        (harmonicGrowth ω (V.ctr o) (d + 3)) (fun x => ∑ y ∈ Sf, S.green ω x y * f y)) :
    obsNorm (S.l : ℝ) (clusterBall ω (V.ctr o') ((S.l : ℝ) / 10))
        (harmonicGrowth ω (V.ctr o') (d + 3)) (fun x => ∑ y ∈ Sf, S.green ω x y * f y) ≤
      perimEps d * (1 + dist (S.pos o) (S.pos o')) ^ (-(2 * (d : ℝ) + 3 / 2)) *
        obsNorm (S.l : ℝ) (clusterBall ω (V.ctr o) ((S.l : ℝ) / 10))
          (harmonicGrowth ω (V.ctr o) (d + 3)) (fun x => ∑ y ∈ Sf, S.green ω x y * f y) := by
  set l : ℝ := (S.l : ℝ) with hldef
  have hl0 : 0 < l := by linarith
  obtain ⟨T', hG', hgood'⟩ := V.reg_good ω hω o' hreg
  have hgo : ∀ s ≥ V.T₀, IsGoodScale ω θ C₀ T' (V.ctr o') s :=
    hgood' _ (by rw [dist_self]; positivity)
  obtain ⟨L, hL⟩ := hLift ω (S.green ω) T' (S.isGreen ω hω) hG' (V.ctr o') V.T₀ hTL hgo
  have hKpos : 0 < V.K := by linarith
  have hKl0 : 0 < V.K * l := mul_pos hKpos hl0
  have hδ : 1 ≤ dist (S.pos o) (S.pos o') := S.one_le_dist_pos o o' hsep
  have hδeq : V.K * l * dist (S.pos o) (S.pos o') =
      dist (toEuclidean (V.ctr o)) (toEuclidean (V.ctr o')) := by
    rw [V.pos_eq, V.pos_eq, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hKl0),
      ← mul_assoc, mul_inv_cancel₀ hKl0.ne', one_mul]
  set δ := dist (S.pos o) (S.pos o') with hδdef
  set D := dist (toEuclidean (V.ctr o')) (toEuclidean c) with hDdef
  have htri : dist (toEuclidean (V.ctr o)) (toEuclidean (V.ctr o')) ≤ R * l + D := by
    have := dist_triangle (toEuclidean (V.ctr o)) (toEuclidean c) (toEuclidean (V.ctr o'))
    rw [dist_comm (toEuclidean (V.ctr o)) (toEuclidean c),
      dist_comm (toEuclidean c) (toEuclidean (V.ctr o'))] at this
    linarith
  have hKl : V.K * l ≤ V.K * l * δ := le_mul_of_one_le_right hKl0.le hδ
  have h9 : (9 * R + 4) * l ≤ V.K * l := mul_le_mul_of_nonneg_right hKR hl0.le
  have hRl : 0 ≤ R * l := mul_nonneg hR hl0.le
  have hD : (8 * R + 4) * l ≤ D := by linarith
  have hRD : 4 * Rt ≤ D := by linarith
  have hT : ∀ x ∈ clusterBall ω (V.ctr o') (D / 4), T' x ≤ D / 4 := by
    intro x hx
    obtain ⟨hxV, hxd⟩ := mem_clusterBall.1 hx
    have hs : V.T₀ ≤ D / 40 := by linarith
    have h := (hgo (D / 40) hs).2 x hxV (by linarith)
    linarith
  have hK₀D : V.K / 2 * l * δ ≤ 2 * D := by linarith
  have hK₀ : decaySpacing d S.a Cg CL c₁ (perimEps d) ≤ V.K / 2 := by linarith
  exact obsNorm_le_decay hd ha (S.isGreen ω hω) hG' (V.green_symm ω hω) hS hf hneutral hL hT₀
    hT₀l hl hRD hT hc₁ (perimEps_pos d) hK₀ hδ hK₀D hvis

end PerimSetup

end SandpileBall
