import SandpilePercolationBall.Green.FlipResistance

/-!
# Closing one bond

Let `D` be a finite set of vertices of the infinite cluster of `ω`, and let `ω'` be obtained from
`ω` by closing one open bond `e`. Let `H` and `H'` agree outside `D` with `Δ_{ω'} H' = Δ_ω H` on
`D`, and let `G_D` be the Green function of `D` with zero values outside `D`. As in Lemma 6.7(b)
with a single bond, `D_e H' (1 - K) = D_e H` with `K = D_e G_D b_e`.

The coefficient `K` satisfies `0 ≤ K ≤ 1`. If the endpoints of `e` are also joined by an open path
of at most `B` bonds in `D` avoiding `e`, then `K ≤ B / (1 + B)`, as in Lemma 6.1(a). So closing
`e` multiplies the drop across `e` by a factor between `1` and `1 + B`.
-/

namespace SandpileBall

variable {d : ℕ} {ω ω' : Config d} {D : Finset (Site d)} {e : Bond d}

/-! ### The coefficient `D_e G_D b_e` -/

/-- The coefficient `K = D_e G_D b_e` is nonnegative when both endpoints of `e` lie in `D`. -/
theorem effResistance_nonneg (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (he₁ : e.1 ∈ D)
    (he₂ : e.1 + unitVec e.2 ∈ D) :
    0 ≤ bondDiff (killedPotential ω D (bondDipole e)) e :=
  killedPotential_dipole_sub_nonneg hD he₁ he₂

/-- The coefficient `K = D_e G_D b_e` of an open bond `e` with both endpoints in `D` is at most
`1`. -/
theorem effResistance_le_one (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (he : ω e = true)
    (he₁ : e.1 ∈ D) (he₂ : e.1 + unitVec e.2 ∈ D) :
    bondDiff (killedPotential ω D (bondDipole e)) e ≤ 1 := by
  have hadj : (openGraph ω).Adj e.1 (e.1 + unitVec e.2) := ⟨e.2, Or.inl ⟨rfl, he⟩⟩
  have hp : ∀ z ∈ (hadj.toWalk).support, z ∈ D := by
    intro z hz
    simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact he₁
    · exact he₂
  exact effResistance_le_of_bypass hD hadj.toWalk hp (by simp)

/-! ### The identity for closing a bond -/

/-- **Closing a bond.** Let `ω'` differ from `ω` only in that the open bond `e` is closed. If `H`
and `H'` agree outside `D` and `Δ_{ω'} H' = Δ_ω H` on `D`, then `D_e H' (1 - K) = D_e H`, where
`K = D_e G_D b_e`. -/
theorem bondDiff_mul_one_sub_effResistance (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (he : ω e = true) (he' : ω' e = false) (hω' : ∀ j, j ≠ e → ω' j = ω j)
    {H H' : Site d → ℝ} (hext : ∀ x, x ∉ D → H' x = H x)
    (hL : ∀ x ∈ D, laplacian ω' H' x = laplacian ω H x) :
    bondDiff H' e * (1 - bondDiff (killedPotential ω D (bondDipole e)) e) = bondDiff H e := by
  have hJ : ∀ j ∉ ({e} : Finset (Bond d)), ω' j = ω j := fun j hj =>
    hω' j (Finset.notMem_singleton.1 hj)
  have hσ : flipSign ω ω' e = -1 := by simp [flipSign, he, he']
  have h₁ := flip_formula_dirichlet hD hJ hext hL e.1
  have h₂ := flip_formula_dirichlet hD hJ hext hL (e.1 + unitVec e.2)
  rw [Finset.sum_singleton, hσ] at h₁ h₂
  have hX : bondDiff H' e = H' e.1 - H' (e.1 + unitVec e.2) := rfl
  have hK : bondDiff (killedPotential ω D (bondDipole e)) e =
      killedPotential ω D (bondDipole e) e.1 -
        killedPotential ω D (bondDipole e) (e.1 + unitVec e.2) := rfl
  have hH : bondDiff H e = H e.1 - H (e.1 + unitVec e.2) := rfl
  rw [hK, hH]
  linear_combination hX + h₁ - h₂

/-- If the endpoints of `e` are joined by another open path of at most `B` bonds, then
`1 - K ≥ 1 / (1 + B)`. -/
private theorem one_div_one_add_le_one_sub_effResistance
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (he : ω e = true)
    (p : (openGraph ω).Walk e.1 (e.1 + unitVec e.2)) (hpe : s(e.1, e.1 + unitVec e.2) ∉ p.edges)
    (hp : ∀ z ∈ p.support, z ∈ D) {B : ℝ} (hB : (p.length : ℝ) ≤ B) :
    0 ≤ B ∧ 1 / (1 + B) ≤ 1 - bondDiff (killedPotential ω D (bondDipole e)) e := by
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans hB
  have hK := effResistance_le_of_open_bypass hD he p hpe hp hB
  refine ⟨hB0, ?_⟩
  have h : 1 / (1 + B) = 1 - B / (1 + B) := by field_simp; ring
  rw [h]
  linarith

/-- **Closing a bond whose endpoints stay joined.** If the endpoints of `e` are joined by an open
walk in `D` not using `e`, then in the setting of `bondDiff_mul_one_sub_effResistance` we have
`D_e H' = D_e H / (1 - K)` with `K = D_e G_D b_e`. -/
theorem bondDiff_eq_div_of_open_bypass (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (he : ω e = true) (he' : ω' e = false) (hω' : ∀ j, j ≠ e → ω' j = ω j)
    (p : (openGraph ω).Walk e.1 (e.1 + unitVec e.2)) (hpe : s(e.1, e.1 + unitVec e.2) ∉ p.edges)
    (hp : ∀ z ∈ p.support, z ∈ D) {H H' : Site d → ℝ} (hext : ∀ x, x ∉ D → H' x = H x)
    (hL : ∀ x ∈ D, laplacian ω' H' x = laplacian ω H x) :
    bondDiff H' e = bondDiff H e / (1 - bondDiff (killedPotential ω D (bondDipole e)) e) := by
  obtain ⟨hB0, hden⟩ := one_div_one_add_le_one_sub_effResistance hD he p hpe hp le_rfl
  have hpos : 0 < 1 - bondDiff (killedPotential ω D (bondDipole e)) e :=
    lt_of_lt_of_le (by positivity) hden
  rw [eq_div_iff hpos.ne']
  exact bondDiff_mul_one_sub_effResistance hD he he' hω' hext hL

/-! ### The drop across the closed bond -/

/-- **Closing a bond does not decrease the drop across it.** In the setting of
`bondDiff_mul_one_sub_effResistance`, `|D_e H| ≤ |D_e H'|`. -/
theorem deletion_drop_ge (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (he₁ : e.1 ∈ D)
    (he₂ : e.1 + unitVec e.2 ∈ D) (he : ω e = true) (he' : ω' e = false)
    (hω' : ∀ j, j ≠ e → ω' j = ω j) {H H' : Site d → ℝ} (hext : ∀ x, x ∉ D → H' x = H x)
    (hL : ∀ x ∈ D, laplacian ω' H' x = laplacian ω H x) :
    |bondDiff H e| ≤ |bondDiff H' e| := by
  have hK0 := effResistance_nonneg hD he₁ he₂
  have hK1 := effResistance_le_one hD he he₁ he₂
  rw [← bondDiff_mul_one_sub_effResistance hD he he' hω' hext hL, abs_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - bondDiff (killedPotential ω D (bondDipole e)) e)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

/-- **Closing a bond increases the drop across it by a bounded factor.** If moreover the endpoints
of `e` are joined by an open walk of at most `B` bonds in `D` not using `e`, then
`|D_e H'| ≤ (1 + B) |D_e H|`. -/
theorem deletion_drop_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (he : ω e = true) (he' : ω' e = false) (hω' : ∀ j, j ≠ e → ω' j = ω j)
    (p : (openGraph ω).Walk e.1 (e.1 + unitVec e.2)) (hpe : s(e.1, e.1 + unitVec e.2) ∉ p.edges)
    (hp : ∀ z ∈ p.support, z ∈ D) {B : ℝ} (hB : (p.length : ℝ) ≤ B) {H H' : Site d → ℝ}
    (hext : ∀ x, x ∉ D → H' x = H x) (hL : ∀ x ∈ D, laplacian ω' H' x = laplacian ω H x) :
    |bondDiff H' e| ≤ (1 + B) * |bondDiff H e| := by
  obtain ⟨hB0, hden⟩ := one_div_one_add_le_one_sub_effResistance hD he p hpe hp hB
  have hid := bondDiff_mul_one_sub_effResistance hD he he' hω' hext hL
  set K := bondDiff (killedPotential ω D (bondDipole e)) e
  have hpos : 0 < 1 - K := lt_of_lt_of_le (by positivity) hden
  have h1B : 0 < 1 + B := by linarith
  -- `|D_e H'| = (1 + B) (1 / (1 + B)) |D_e H'| ≤ (1 + B) (1 - K) |D_e H'| = (1 + B) |D_e H|`
  calc |bondDiff H' e| = (1 + B) * (1 / (1 + B) * |bondDiff H' e|) := by
        field_simp
    _ ≤ (1 + B) * ((1 - K) * |bondDiff H' e|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (abs_nonneg _)) h1B.le
    _ = (1 + B) * |bondDiff H e| := by
        rw [← hid, abs_mul, abs_of_pos hpos, mul_comm (1 - K)]

end SandpileBall
