import SandpilePercolationBall.Percolation.GoodCubeGeometry
import SandpilePercolationBall.Percolation.GoodCubeRooted

/-!
# Bond percolation in the encoding of Lattice-Probability

The vendored formalizations encode bond percolation on `ℤ^d` differently. Their sites
(`LatticeProb.Percolation.Vertex d`) are ours, but their bonds
(`LatticeProb.Percolation.Bond d`) are unordered pairs `s(x, y)` at ℓ¹ distance one, while ours
are pairs `(x, i)` standing for `{x, x + eᵢ}`. This file identifies the two models.

* **Bonds.** `(x, i) ↦ s(x, x + eᵢ)` is a bijection (`toLatticeBondEquiv`).
* **Configurations and laws.** Composing with it is a measurable equivalence
  `toLatticeConfig : Config d ≃ᵐ Configuration d`, which maps `percolation d p` to
  `latticeBondLaw d p`. Since it is a measurable equivalence, it transfers bounds on the
  measures of arbitrary, possibly non-measurable, events (`percolation_le_latticeBondLaw`).
* **Graphs.** It maps the graph of open bonds to the graph of open bonds, in `ℤ^d` and inside
  any set of sites.
* **Pre-good cubes.** A cube that is rooted in the transported configuration is pre-good, so the
  failure of pre-goodness is bounded by the failure of rootedness
  (`measure_not_isPreGoodCube_le_rootedCubeLP`).
* **Critical probabilities.** The percolation probabilities agree, and the critical probability
  of Lattice-Probability (an infimum of the parameters with `θ > 0`) is at most ours (a supremum of
  the parameters with `θ = 0`). Supercriticality therefore transfers (`lpCriticalProbability_lt`).

## Main statements

* `toLatticeConfig`, `map_toLatticeConfig_percolation`: the equivalence and its action on laws.
* `percolation_le_latticeBondLaw`: transfer of bounds on events.
* `latticeOpenGraph_toLatticeConfig`, `openIn_toLatticeConfig`: the open graphs correspond.
* `measure_not_isPreGoodCube_le_rootedCubeLP`: pre-good failure against rooted failure.
* `percolationProbability_eq_theta`, `lpCriticalProbability_le`, `lpCriticalProbability_lt`.
-/

open MeasureTheory ProbabilityTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Bonds -/

/-- The endpoints `x` and `x + eᵢ` of the bond `(x, i)` are neighbours in the lattice of
Lattice-Probability. -/
lemma lattice_adj_add_unitVec (x : Site d) (i : Fin d) :
    (LatticeProb.lattice d).Adj x (x + unitVec i) :=
  ⟨i, Or.inl rfl⟩

/-- The bond `(x, i)`, which joins `x` and `x + eᵢ`, as an unordered bond of
Lattice-Probability. -/
def toLatticeBond (b : Bond d) : LatticeProb.Percolation.Bond d :=
  LatticeProb.Percolation.bondOfAdjacent (lattice_adj_add_unitVec b.1 b.2)

lemma bondOfAdjacent_eq_toLatticeBond {x y : Site d} {i : Fin d}
    (h : (LatticeProb.lattice d).Adj x y) (hy : y = x + unitVec i) :
    LatticeProb.Percolation.bondOfAdjacent h = toLatticeBond (x, i) := by
  subst hy
  rfl

lemma bondOfAdjacent_eq_toLatticeBond_swap {x y : Site d} {i : Fin d}
    (h : (LatticeProb.lattice d).Adj x y) (hx : x = y + unitVec i) :
    LatticeProb.Percolation.bondOfAdjacent h = toLatticeBond (y, i) := by
  rw [← LatticeProb.Percolation.bondOfAdjacent_symm h]
  exact bondOfAdjacent_eq_toLatticeBond h.symm hx

lemma toLatticeBond_injective : Function.Injective (toLatticeBond (d := d)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have h' : s(x, x + unitVec i) = s(y, y + unitVec j) := congrArg Subtype.val h
  rcases Sym2.eq_iff.1 h' with ⟨rfl, hxy⟩ | ⟨rfl, hxy⟩
  · have hi := congrFun hxy i
    simp only [Pi.add_apply, unitVec, Pi.single_eq_same, Pi.single_apply, add_right_inj] at hi
    split_ifs at hi with hij
    · rw [hij]
    · exact absurd hi one_ne_zero
  · have hi := congrFun hxy i
    simp only [Pi.add_apply, unitVec, Pi.single_eq_same, Pi.single_apply] at hi
    split_ifs at hi <;> omega

lemma toLatticeBond_surjective : Function.Surjective (toLatticeBond (d := d)) := by
  rintro ⟨_, x, y, rfl, h⟩
  have hadj := LatticeProb.Percolation.lattice_adj_iff_l1Dist.2 h
  obtain ⟨i, hy | hx⟩ := id hadj
  · exact ⟨(x, i), (bondOfAdjacent_eq_toLatticeBond hadj hy).symm⟩
  · exact ⟨(y, i), (bondOfAdjacent_eq_toLatticeBond_swap hadj hx).symm⟩

/-- The bijection `(x, i) ↦ s(x, x + eᵢ)` between our bonds and those of Lattice-Probability. -/
noncomputable def toLatticeBondEquiv : Bond d ≃ LatticeProb.Percolation.Bond d :=
  Equiv.ofBijective toLatticeBond ⟨toLatticeBond_injective, toLatticeBond_surjective⟩

@[simp]
lemma toLatticeBondEquiv_apply (b : Bond d) : toLatticeBondEquiv b = toLatticeBond b := rfl

/-! ### Configurations and laws -/

/-- A configuration of our bonds as a configuration of the bonds of Lattice-Probability: the bond
`s(x, x + eᵢ)` has the state of `(x, i)`. -/
noncomputable def toLatticeConfig : Config d ≃ᵐ LatticeProb.Percolation.Configuration d :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) toLatticeBondEquiv

@[simp]
lemma toLatticeConfig_apply_toLatticeBond (ω : Config d) (b : Bond d) :
    toLatticeConfig ω (toLatticeBond b) = ω b :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) toLatticeBondEquiv ω b

/-- `toLatticeConfig` maps bond percolation to the bond law of Lattice-Probability. -/
theorem map_toLatticeConfig_percolation (p : unitInterval) :
    (percolation d p).map toLatticeConfig = LatticeProb.Percolation.latticeBondLaw d p :=
  Measure.infinitePi_map_piCongrLeft (fun _ => bernoulliMeasure true false p) toLatticeBondEquiv

/-- The law of Lattice-Probability of any event, measurable or not, is the percolation measure
of its preimage. -/
theorem percolation_preimage_toLatticeConfig (p : unitInterval)
    (T : Set (LatticeProb.Percolation.Configuration d)) :
    percolation d p (toLatticeConfig ⁻¹' T) = LatticeProb.Percolation.latticeBondLaw d p T := by
  rw [← map_toLatticeConfig_percolation, MeasurableEquiv.map_apply]

/-- If `toLatticeConfig` maps the event `S` into `T`, the probability of `S` is at most that of
`T`. Neither event needs to be measurable. -/
theorem percolation_le_latticeBondLaw {p : unitInterval} {S : Set (Config d)}
    {T : Set (LatticeProb.Percolation.Configuration d)} (h : ∀ ω ∈ S, toLatticeConfig ω ∈ T) :
    percolation d p S ≤ LatticeProb.Percolation.latticeBondLaw d p T := by
  rw [← percolation_preimage_toLatticeConfig]
  exact measure_mono h

/-! ### Open graphs -/

theorem latticeOpenGraph_adj_toLatticeConfig_iff (ω : Config d) (x y : Site d) :
    (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).Adj x y ↔ OpenAdj ω x y := by
  constructor
  · rintro ⟨h, ho⟩
    obtain ⟨i, hy | hx⟩ := id h
    · rw [bondOfAdjacent_eq_toLatticeBond h hy, toLatticeConfig_apply_toLatticeBond] at ho
      exact ⟨i, Or.inl ⟨hy, ho⟩⟩
    · rw [bondOfAdjacent_eq_toLatticeBond_swap h hx, toLatticeConfig_apply_toLatticeBond] at ho
      exact ⟨i, Or.inr ⟨hx, ho⟩⟩
  · rintro ⟨i, ⟨hy, ho⟩ | ⟨hx, ho⟩⟩
    · have h : (LatticeProb.lattice d).Adj x y := ⟨i, Or.inl hy⟩
      refine ⟨h, ?_⟩
      rw [bondOfAdjacent_eq_toLatticeBond h hy, toLatticeConfig_apply_toLatticeBond]
      exact ho
    · have h : (LatticeProb.lattice d).Adj x y := ⟨i, Or.inr hx⟩
      refine ⟨h, ?_⟩
      rw [bondOfAdjacent_eq_toLatticeBond_swap h hx, toLatticeConfig_apply_toLatticeBond]
      exact ho

/-- The open graph of the transported configuration is the open graph. -/
theorem latticeOpenGraph_toLatticeConfig (ω : Config d) :
    LatticeProb.Percolation.openGraph (toLatticeConfig ω) = openGraph ω := by
  ext x y
  exact latticeOpenGraph_adj_toLatticeConfig_iff ω x y

/-- The open graph inside `Q` of the transported configuration is the open graph inside `Q`. -/
theorem openIn_toLatticeConfig (ω : Config d) (Q : Set (Site d)) :
    Rigidity.External.openIn (toLatticeConfig ω) Q = openGraphIn ω Q := by
  ext x y
  exact (latticeOpenGraph_adj_toLatticeConfig_iff ω x y).and Iff.rfl

lemma cubeAt_eq_latticeCube (z : Site d) (N : ℕ) :
    Rigidity.External.cubeAt z N = latticeCube z N := rfl

/-! ### Pre-good cubes -/

/-- A cube rooted at displacement `a`, with `10 d a < N`, in the transported configuration is
pre-good. -/
theorem isPreGoodCube_of_isRootedCubeLP {ω : Config d} {z : Site d} {N : ℕ} {a : ℤ}
    (ha : 0 ≤ a) (haN : 10 * (d : ℤ) * a < N) (h : IsRootedCubeLP (toLatticeConfig ω) z N a) :
    IsPreGoodCube ω z N := by
  rw [IsRootedCubeLP, cubeAt_eq_latticeCube, openIn_toLatticeConfig] at h
  obtain ⟨c, hc, hlow, hup, habsorb⟩ := h
  exact isPreGoodCube_of_root_of_lt_abs ha haN hc hlow hup habsorb

/-- **Transfer of the pre-good failure event.** For `a ≥ 0` with `10 d a < N`, the probability
that the cube of center `z` and size `N` is not pre-good is at most the probability, under the law
of Lattice-Probability, that it is not rooted at displacement `a`. -/
theorem measure_not_isPreGoodCube_le_rootedCubeLP {p : unitInterval} (z : Site d) (N : ℕ)
    {a : ℤ} (ha : 0 ≤ a) (haN : 10 * (d : ℤ) * a < N) :
    percolation d p {ω | ¬ IsPreGoodCube ω z N} ≤
      LatticeProb.Percolation.latticeBondLaw d p {ω | ¬ IsRootedCubeLP ω z N a} :=
  percolation_le_latticeBondLaw fun _ hω hroot => hω (isPreGoodCube_of_isRootedCubeLP ha haN hroot)

/-! ### Percolation and critical probabilities -/

/-- Our percolation probability is that of Lattice-Probability. -/
theorem percolationProbability_eq_theta (p : unitInterval) :
    percolationProbability d p = LatticeProb.Percolation.theta d p := by
  have hset : toLatticeConfig ⁻¹' LatticeProb.Percolation.infiniteComponentEvent 0 =
      {ω : Config d | (0 : Site d) ∈ infiniteCluster ω} := by
    ext ω
    have hsupp : ((openGraph ω).connectedComponentMk 0).supp = cluster ω 0 := by
      ext y
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.reachable_comm
    simp only [Set.mem_preimage, LatticeProb.Percolation.infiniteComponentEvent,
      Set.mem_ofPred_eq, infiniteCluster]
    rw [latticeOpenGraph_toLatticeConfig, hsupp]
  rw [percolationProbability, LatticeProb.Percolation.theta, measureReal_def, measureReal_def,
    ← percolation_preimage_toLatticeConfig, hset]

/-- The critical probability of Lattice-Probability is at most ours. -/
theorem lpCriticalProbability_le [NeZero d] :
    LatticeProb.Percolation.criticalProbability d ≤ criticalProbability d := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  rcases lt_or_ge 1 r with h1 | h1
  · exact (LatticeProb.Percolation.criticalProbability_le_one d).trans h1.le
  have h0 : 0 ≤ criticalProbability d := Real.sSup_nonneg fun _ ⟨hq, _⟩ => hq.1
  have hq0 : 0 ≤ (criticalProbability d + r) / 2 := by linarith
  have hq1 : (criticalProbability d + r) / 2 ≤ 1 := by linarith
  let q : unitInterval := ⟨(criticalProbability d + r) / 2, hq0, hq1⟩
  have hq : (q : ℝ) = (criticalProbability d + r) / 2 := rfl
  -- `θ(q) = 0` would put `q` below our critical probability.
  have hθ : percolationProbability d q ≠ 0 := fun hzero => by
    have hle : (q : ℝ) ≤ criticalProbability d :=
      le_csSup ⟨1, fun _ ⟨hx, _⟩ => hx.2⟩ ⟨q.2, hzero⟩
    linarith
  have hpos : 0 < LatticeProb.Percolation.theta d q :=
    lt_of_le_of_ne (LatticeProb.Percolation.theta_nonneg d q)
      (by rw [← percolationProbability_eq_theta]; exact hθ.symm)
  exact (LatticeProb.Percolation.criticalProbability_le q hpos).trans (by linarith)

/-- **Supercriticality transfers.** Above our critical probability, the parameter is above the
critical probability of Lattice-Probability. -/
theorem lpCriticalProbability_lt [NeZero d] {p : unitInterval}
    (hpc : criticalProbability d < p) : LatticeProb.Percolation.criticalProbability d < (p : ℝ) :=
  lpCriticalProbability_le.trans_lt hpc

end SandpileBall
