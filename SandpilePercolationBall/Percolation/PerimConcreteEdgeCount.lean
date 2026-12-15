import SandpilePercolationBall.Percolation.PerimConcreteSetup
import SandpilePercolationBall.Percolation.PerimConcreteReg
import SandpilePercolationBall.LocalDensity.FluxChoicesBand

/-!
# Good candidate bonds from steps of large drop

* Every bond whose base point lies in a tile at sup distance between `1` and `6` from `o` is a
  candidate bond at `o` (`exists_letter_eq`). A finite set of good candidate bonds at `o` bounds
  the number of indices of good candidate bonds (`card_le_card_filter_isGoodLetter`).
* Let `o` be a tile that is regular for `ω ∈ envSet P p`. An open bond `e` of the infinite
  cluster with base point in `Q_{7l}(l o)`, across which `u` changes and the drop of the harmonic
  coordinates has norm at least `thr > 0`, is a good candidate bond (`isGoodLetter_of_drop`). The
  drop is nonzero, so `e` has a bypass. The cube `Q_n(e.1)` is pre-good once `e` is closed, so
  the bypass can be taken inside `Q_n(e.1)`, within the zone of `o`.
* Steps `(s.1, s.2)` of open bonds with `f s.2 < f s.1`, pairwise distinct and with `f ∘ fst`
  and `f ∘ snd` injective, are carried by pairwise distinct bonds. At most two of them touch a
  set where `f` vanishes (`exists_finset_bonds_of_steps`).
-/

namespace SandpileBall

namespace PerimConcrete

open Finset

variable {d : ℕ} {P : TileParams d} {p : unitInterval} {k K₀ : ℕ} {hk : 0 < k} {thr : ℝ}

/-- Bonds based in the tiles at sup distance between `1` and `6` from `o` are candidate bonds. -/
theorem exists_letter_eq (hd : 1 ≤ d) {o y : Site d} (i : Fin d)
    (hy : ∀ c, |tileIndex (side d k) y c - o c| ≤ 6) (hne : tileIndex (side d k) y ≠ o) :
    ∃ x : Fin (setup P p k K₀ hk thr).L × Fin (setup P p k K₀ hk thr).q,
      (setup P p k K₀ hk thr).letter o x.1 x.2 = (y, i) := by
  obtain ⟨κ, j, h⟩ := exists_letterOf_eq (side_pos hk) (modulus_pos hk) (modulus_dvd_side hd k)
    o y i hy hne
  refine ⟨(Fintype.equivFin _ κ, Fintype.equivFin _ j), ?_⟩
  change letterOf _ _ o ((Fintype.equivFin _).symm (Fintype.equivFin _ κ))
    ((Fintype.equivFin _).symm (Fintype.equivFin _ j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact h

open scoped Classical in
/-- A finite set of good candidate bonds bounds the number of their indices. -/
theorem card_le_card_filter_isGoodLetter {ω : Config d} {u : Site d → ℝ} {o : Site d}
    {B : Finset (Bond d)}
    (hB : ∀ e ∈ B, (setup P p k K₀ hk thr).IsGoodLetter ω u o e ∧
      ∃ x : Fin (setup P p k K₀ hk thr).L × Fin (setup P p k K₀ hk thr).q,
        (setup P p k K₀ hk thr).letter o x.1 x.2 = e) :
    #B ≤ #{x : Fin (setup P p k K₀ hk thr).L × Fin (setup P p k K₀ hk thr).q |
      (setup P p k K₀ hk thr).IsGoodLetter ω u o ((setup P p k K₀ hk thr).letter o x.1 x.2)} := by
  have hsub : B ⊆ (univ.filter fun x : Fin (setup P p k K₀ hk thr).L ×
      Fin (setup P p k K₀ hk thr).q => (setup P p k K₀ hk thr).IsGoodLetter ω u o
        ((setup P p k K₀ hk thr).letter o x.1 x.2)).image
      (fun x => (setup P p k K₀ hk thr).letter o x.1 x.2) := by
    intro e he
    obtain ⟨hg, x, hx⟩ := hB e he
    exact mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx ▸ hg⟩, hx⟩
  exact (card_le_card hsub).trans card_image_le

/-- The sites of `Q_{6l}(l o)` lie within distance `7 d l` of the center of `o`. -/
theorem dist_ctr_le_of_mem_latticeCube {l : ℕ} {o x : Site d}
    (hx : x ∈ latticeCube (l • o) (6 * l)) :
    dist (toEuclidean x) (toEuclidean (ctr l o)) ≤ 7 * d * l := by
  have hmem : x ∈ latticeCube (ctr l o) (7 * l) := by
    intro c
    have h := abs_le.1 (hx c)
    have h2 : (l / 2 : ℕ) ≤ l := Nat.div_le_self l 2
    have hcc : ctr l o c = (l • o) c + ((l / 2 : ℕ) : ℤ) := by simp [ctr]
    rw [abs_le]
    push_cast at h ⊢
    constructor <;> omega
  have h1 := dist_toEuclidean_le_of_mem_latticeCube hmem
  have h2 : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
    have : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
    exact_mod_cast this
  have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  push_cast at h1
  calc _ ≤ Real.sqrt d * (7 * l) := h1
    _ ≤ d * (7 * l) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 7 * d * l := by ring

/-- A step of large drop at a regular tile is a good candidate bond. -/
theorem isGoodLetter_of_drop {n : ℕ} (hn2 : 2 ≤ n) (hnμ : (side d k : ℝ) ^ P.μ ≤ n)
    (hnl : n ≤ side d k)
    (hN : 8 * side d k ≤ 2 * side d k ^ P.B) {ω : Config d} (hω : ω ∈ envSet P p) {o : Site d}
    (hreg : IsRegularTile P (side d k) (side d k • o) ω) {u : Site d → ℝ} {e : Bond d}
    (he : ω e = true) (hV : e.1 ∈ infiniteCluster ω) (hu : bondDiff u e ≠ 0)
    (hx : e.1 ∈ latticeCube (side d k • o) (7 * side d k)) (hthr0 : 0 < thr)
    (hthr : thr ≤ ‖liftDrop ω e‖) : (setup P p k K₀ hk thr).IsGoodLetter ω u o e := by
  have hE := goodEnv_of_mem_envSet hω
  have hdrop : liftDrop ω e ≠ 0 := fun h => by
    rw [h, norm_zero] at hthr
    linarith
  obtain ⟨B', hB'⟩ := hE.2.2.2.2.2.1 e he hV hdrop
  have hQ : ∀ y ∈ latticeCube e.1 n, y ∈ latticeCube (side d k • o) (8 * side d k) := by
    intro y hy c
    have h1 := abs_le.1 (hy c)
    have h2 := abs_le.1 (hx c)
    rw [abs_le]
    push_cast at h2 ⊢
    constructor <;> omega
  have hpre : IsPreGoodCube (closeBond e ω) e.1 n :=
    isPreGoodCube_closeBond_of_isRegularTile hreg e hnμ
      fun y hy => latticeCube_mono (by omega) (hQ y hy)
  obtain ⟨w, -⟩ := exists_walk_closeBond_length_le_of_isPreGoodCube he hV hB' hn2 hpre
  refine ⟨he, hu, hV, reachable_restrictConfig_of_openGraphIn (Q := latticeCube e.1 n)
    (fun y hy i => mem_zone.2 (hQ y hy)) w.reachable, ?_⟩
  change thr ≤ ‖dropMk p e ω‖
  rw [hE.2.2.2.2.2.2 e]
  exact hthr

/-- Distinct steps are carried by distinct bonds, up to two steps that touch the zero set of `f`. -/
theorem exists_finset_bonds_of_steps {ω : Config d} {f : Site d → ℝ} {Z : Set (Site d)}
    (hZ : ∀ z ∈ Z, f z = 0) {L : List (Site d × Site d)} (hnd : L.Nodup)
    (hinj₁ : ∀ s ∈ L, ∀ s' ∈ L, f s.1 = f s'.1 → s = s')
    (hinj₂ : ∀ s ∈ L, ∀ s' ∈ L, f s.2 = f s'.2 → s = s')
    (hstep : ∀ s ∈ L, OpenAdj ω s.1 s.2 ∧ f s.2 < f s.1) :
    ∃ B : Finset (Bond d), L.length - 2 ≤ #B ∧ ∀ e ∈ B, ∃ s ∈ L, s.1 ∉ Z ∧ s.2 ∉ Z ∧
      ω e = true ∧ ((e.1 = s.1 ∧ e.1 + unitVec e.2 = s.2) ∨
        (e.1 = s.2 ∧ e.1 + unitVec e.2 = s.1)) := by
  classical
  by_cases hL : L = []
  · exact ⟨∅, by simp [hL], by simp⟩
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil L hL
  have : Nonempty (Bond d) := ⟨(exists_bond_of_openAdj (hstep s₀ hs₀).1).choose⟩
  choose! g hg using fun s (hs : s ∈ L) => exists_bond_of_openAdj (hstep s hs).1
  set L' := L.toFinset.filter (fun s => s.1 ∉ Z ∧ s.2 ∉ Z) with hL'
  have hbad₁ : #(L.toFinset.filter fun s => s.1 ∈ Z) ≤ 1 := by
    refine Finset.card_le_one.2 fun s hs s' hs' => ?_
    rw [mem_filter, List.mem_toFinset] at hs hs'
    exact hinj₁ s hs.1 s' hs'.1 ((hZ _ hs.2).trans (hZ _ hs'.2).symm)
  have hbad₂ : #(L.toFinset.filter fun s => s.2 ∈ Z) ≤ 1 := by
    refine Finset.card_le_one.2 fun s hs s' hs' => ?_
    rw [mem_filter, List.mem_toFinset] at hs hs'
    exact hinj₂ s hs.1 s' hs'.1 ((hZ _ hs.2).trans (hZ _ hs'.2).symm)
  have hcard : L.length ≤ #L' + 2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := L.toFinset)
      (fun s => s.1 ∉ Z ∧ s.2 ∉ Z)
    have h2 : #(L.toFinset.filter fun s => ¬(s.1 ∉ Z ∧ s.2 ∉ Z)) ≤
        #(L.toFinset.filter fun s => s.1 ∈ Z) + #(L.toFinset.filter fun s => s.2 ∈ Z) := by
      refine (Finset.card_le_card fun s hs => ?_).trans (Finset.card_union_le _ _)
      rw [mem_filter] at hs
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : s.1 ∈ Z
      · exact Or.inl ⟨hs.1, h⟩
      · exact Or.inr ⟨hs.1, by_contra fun h' => hs.2 ⟨h, h'⟩⟩
    rw [List.toFinset_card_of_nodup hnd, ← hL'] at h1
    omega
  have hmem : ∀ s ∈ L', s ∈ L ∧ s.1 ∉ Z ∧ s.2 ∉ Z := fun s hs => by
    rw [hL', mem_filter, List.mem_toFinset] at hs
    exact ⟨hs.1, hs.2⟩
  have hinj : Set.InjOn g ↑L' := by
    intro s hs s' hs' hge
    have hs := (hmem s hs).1
    have hs' := (hmem s' hs').1
    obtain ⟨-, h1⟩ := hg s hs
    obtain ⟨-, h2⟩ := hg s' hs'
    rw [hge] at h1
    have f1 := (hstep s hs).2
    have f2 := (hstep s' hs').2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hinj₁ s hs s' hs' (by rw [a1.symm.trans b1])
    · have e1 : s.1 = s'.2 := a1.symm.trans b1
      have e2 : s.2 = s'.1 := a2.symm.trans b2
      rw [e1, e2] at f1
      linarith
    · have e1 : s.2 = s'.1 := a1.symm.trans b1
      have e2 : s.1 = s'.2 := a2.symm.trans b2
      rw [e1, e2] at f1
      linarith
    · exact hinj₂ s hs s' hs' (by rw [a1.symm.trans b1])
  refine ⟨L'.image g, ?_, fun e he => ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    omega
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 he
    obtain ⟨hsL, h1, h2⟩ := hmem s hs
    exact ⟨s, hsL, h1, h2, (hg s hsL).1, (hg s hsL).2⟩

end PerimConcrete

end SandpileBall
