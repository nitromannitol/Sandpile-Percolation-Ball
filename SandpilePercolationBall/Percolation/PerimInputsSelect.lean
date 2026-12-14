import SandpilePercolationBall.Percolation.PerimInputsGood
import SandpilePercolationBall.Percolation.PerimInputsNear
import Mathlib.Combinatorics.Pigeonhole

/-!
# Selection of certificates for the perimeter bound

We prove the selection input (i) of the perimeter bound (`PerimSetup.exists_isPerimCert`), for a
setup `S` adapted to a sparse failure family (`PerimSetup.IsAdapted`: tiles passing all tests are
regular, and the zone of a position lies in tiles within sup distance `Z` of it), given the
per-edge statement G4.6–G4.7 (`PerimSetup.EdgeLetters`): at a boundary bond whose inner endpoint
has only regular tiles within sup distance one and is at sup distance greater than `K` from the
allowed tiles of the component, at least `M₀` letters at the outer endpoint are good.

## The selection (G4.5, G4.8)

Let `(w, A, τ)` witness a failure of (perim) on the good event, with `C₁, C₂` at least
`perimCsel d K`, and let `F` be the filled thickening of the component, with `N` boundary bonds.

* *Poles.* Take `(T, R)` from `exists_mem_perimPoles`.
* *Selection.* At most `N / (8d)` inner endpoints are within one of an irregular tile
  (`card_filter_irregular_le_of_mem_perimGood`) and at most `N / 4` boundary bonds have an inner
  endpoint within `K` of the allowed tiles of the component (`four_mul_card_filter_near_le`).
  Packing (`exists_separated_boundary_bonds`) gives `N / D` boundary bonds, `D = perimD d K₀`,
  with good far inner endpoints pairwise at sup distance more than `K₀ + 2`; their outer
  endpoints are then pairwise at sup distance more than `K₀`.
* *Classes.* At each selected bond at least `M₀` letters of the outer endpoint are good; by the
  pigeonhole principle some class `κ` has at least `M₀ / L` of them.
* *Certificate.* The labelled positions are the outer endpoints with their classes. The reduction
  sites lie in allowed tiles of the component, hence in `F`, away from the positions, and the
  letters, whose tiles are within `Z ≤ K - 1` of their position, avoid them.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

namespace PerimSetup

/-- A setup **adapted** to the failure family `fail`, with zone range `Z`: there is a class of
letters, tiles passing all tests are regular, and the endpoints of the bonds of the zone of a
position lie in tiles within sup distance `Z` of it. -/
structure IsAdapted (S : PerimSetup d) (fail : ℕ → ℕ → Site d → Set (Config d)) (Z : ℕ) :
    Prop where
  L_pos : 0 < S.L
  reg_of_forall_notMem : ∀ o ω, (∀ j, ω ∉ fail S.l j o) → S.reg o ω
  abs_tileIndex_zone_le : ∀ o, ∀ b ∈ S.zone o, ∀ i,
    |tileIndex S.l b.1 i - o i| ≤ Z ∧ |tileIndex S.l (b.1 + unitVec b.2) i - o i| ≤ Z

open scoped Classical in
/-- **Good letters at far regular boundary bonds** (G4.6–G4.7), with proximity `K` and count
`M₀`. Let `ω` have a Green function, let `w` be supported in the infinite cluster with `L w ≠ 0`
only on the allowed tiles `A`, and let `b` be a boundary bond of the filled thickening of the
component of `τ`, whose inner endpoint has only regular tiles within sup distance one and lies at
sup distance greater than `K` from every allowed tile of the component. Then at least `M₀` of
the letters at the outer endpoint of `b` are good for the potential of the component. -/
def EdgeLetters (S : PerimSetup d) (K M₀ : ℕ) : Prop :=
  ∀ (ω : Config d) (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d) (b : Bond d),
    ω ∈ S.greenSet → IsAllowedRat ω S.l w A → b ∈ edgeBoundary (witnessFill S.l w A τ) →
    (∀ y, (∀ i, |y i - innerEnd (witnessFill S.l w A τ) b i| ≤ 1) → S.reg y ω) →
    (∀ a ∈ witnessComp S.l w A τ, a ∈ A →
      SupSeparated K (innerEnd (witnessFill S.l w A τ) b) a) →
    M₀ ≤ #{x : Fin S.L × Fin S.q | S.IsGoodLetter ω (witnessPot S.l w A τ)
      (outerEnd (witnessFill S.l w A τ) b) (S.letter (outerEnd (witnessFill S.l w A τ) b) x.1 x.2)}

end PerimSetup

/-- The ratio `4d (2(K₀ + 2) + 1)^d` of boundary bonds to labelled positions. -/
def perimD (d K₀ : ℕ) : ℕ := 4 * d * (2 * (K₀ + 2) + 1) ^ d

theorem perimD_pos (hd : 2 ≤ d) (K₀ : ℕ) : 0 < perimD d K₀ := by
  unfold perimD
  have : 0 < d := by omega
  positivity

/-- The threshold `perimNearConst d K + 1` on `C₁, C₂` from which selection works. -/
noncomputable def perimCsel (d K : ℕ) : ℝ := perimNearConst d K + 1

open scoped Classical in
/-- **Pigeonhole over the classes.** If at least `M₀` letters at `o` are good, some class has at
least `M₀ / L` good letters. -/
private theorem exists_class {S : PerimSetup d} (hL : 0 < S.L) {ω : Config d}
    {u : Site d → ℝ} {o : Site d} {M₀ : ℕ}
    (h : M₀ ≤ #{x : Fin S.L × Fin S.q | S.IsGoodLetter ω u o (S.letter o x.1 x.2)}) :
    ∃ κ : Fin S.L, M₀ / S.L ≤ #{k | S.IsGoodLetter ω u o (S.letter o κ k)} := by
  have hne : (univ : Finset (Fin S.L)).Nonempty := ⟨⟨0, hL⟩, mem_univ _⟩
  obtain ⟨κ, -, hκ⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := Prod.fst)
    (n := M₀ / S.L) (fun x _ => mem_univ x.1) hne
    (by rw [card_univ, Fintype.card_fin]; exact (Nat.mul_div_le M₀ S.L).trans h)
  refine ⟨κ, hκ.trans (card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy hxy => ?_)⟩
  · obtain ⟨hxs, rfl⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hxs).2⟩
  · exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) hxy

/-- **Selection** (i). For a setup adapted to the failure family with zone range `Z`, and good
letters at far regular boundary bonds with proximity `K ≥ Z + 1` and count `M₀`, every failing
witness on the good event with a Green function and `C₁, C₂ ≥ perimCsel d K` has a certificate
with `m = M₀ / L` good letters per position, on a frame with `N / D` labelled positions and poles
`T` from the pole family with `#T min(C₁, C₂) ≤ λ_T N`. -/
theorem PerimSetup.exists_isPerimCert (S : PerimSetup d) (hd : 2 ≤ d)
    {fail : ℕ → ℕ → Site d → Set (Config d)} {Z K M₀ : ℕ} (hS : S.IsAdapted fail Z)
    (hl : 0 < S.l) (hZK : Z + 1 ≤ K) (hE : S.EdgeLetters K M₀) {ρ : Site d}
    {C₁ C₂ Cstar : ℝ} {n : ℕ} {ω : Config d} (hC₁ : perimCsel d K ≤ C₁)
    (hC₂ : perimCsel d K ≤ C₂) (hG : ω ∈ perimGood fail S.l ρ Cstar n)
    (hg : ω ∈ S.greenSet) {w : Site d →₀ ℚ} {A : Finset (Site d)} {τ : Site d}
    (hfail : IsPerimFailure ω S.l ρ n C₁ C₂ Cstar w A τ) :
    ∃ P T R, (T, R) ∈ perimPoles S.l (edgeBoundary (witnessFill S.l w A τ)) ∧
      (#T : ℝ) * min C₁ C₂ ≤ perimLamT d S.l * #(edgeBoundary (witnessFill S.l w A τ)) ∧
      #P = #(edgeBoundary (witnessFill S.l w A τ)) / perimD d S.K₀ ∧
      S.IsPerimCert ρ n (M₀ / S.L) C₁ C₂ Cstar ω P T R w A τ := by
  classical
  set C := witnessComp S.l w A τ with hCdef
  set F := witnessFill S.l w A τ with hFdef
  set E := edgeBoundary F with hEdef
  set u := witnessPot S.l w A τ with hudef
  have hnc : (0 : ℝ) ≤ perimNearConst d K := Nat.cast_nonneg _
  have hC₁' : (perimNearConst d K : ℝ) ≤ C₁ := by unfold perimCsel at hC₁; linarith
  have hC₂' : (perimNearConst d K : ℝ) ≤ C₂ := by unfold perimCsel at hC₂; linarith
  obtain ⟨T, R, hTR, hTcard, hLTR, hRadj, hRtile⟩ :=
    exists_mem_perimPoles hd hl (hnc.trans hC₁') (hnc.trans hC₂') hfail
  -- selection of separated far regular boundary bonds
  have hconn : IsConnectedFor (supAdj 2) C := isConnectedFor_componentFor fun _ _ h => h.symm
  obtain ⟨c, hcC, hcρ⟩ := hfail.2.2.1
  have hirr := card_filter_irregular_le_of_mem_perimGood hd hG hconn hcC hcρ hfail.2.1
  have hbad : 8 * d * #{x ∈ E.image (innerEnd F) | ∃ y, (∀ i, |y i - x i| ≤ 1) ∧ ¬S.reg y ω} ≤
      #E := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_)) hirr
    obtain ⟨hxI, y, hy, hyr⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨hxI, y, hy, ?_⟩
    by_contra hne
    push Not at hne
    exact hyr (hS.reg_of_forall_notMem y ω hne)
  have hnear := four_mul_card_filter_near_le K hC₁' hC₂' hfail
  obtain ⟨-, J, hJE, hJcard, hJgood, hJsep⟩ := exists_separated_boundary_bonds F
    (fun x => ∃ y, (∀ i, |y i - x i| ≤ 1) ∧ ¬S.reg y ω)
    (fun x => ∃ a ∈ C, a ∈ A ∧ ∀ i, |x i - a i| ≤ K) (S.K₀ + 2) _ hbad le_rfl
    (by convert hnear using 3)
  have hio : ∀ b i, |innerEnd F b i - outerEnd F b i| ≤ 1 := fun b i =>
    (latticeAdj_innerEnd_outerEnd F b).abs_sub_le_one i
  have hreg : ∀ b ∈ J, ∀ y, (∀ i, |y i - innerEnd F b i| ≤ 1) → S.reg y ω :=
    fun b hb y hy => by
      by_contra hy'
      exact (hJgood b hb).1 ⟨y, hy, hy'⟩
  have hfar : ∀ b ∈ J, ∀ a ∈ C, a ∈ A → SupSeparated K (innerEnd F b) a := by
    intro b hb a ha haA
    by_contra hns
    refine (hJgood b hb).2 ⟨a, ha, haA, fun i => ?_⟩
    unfold SupSeparated at hns
    push Not at hns
    exact hns i
  -- classes
  have hclass : ∀ b ∈ J, ∃ κ : Fin S.L, M₀ / S.L ≤
      #{k | S.IsGoodLetter ω u (outerEnd F b) (S.letter (outerEnd F b) κ k)} := fun b hb =>
    exists_class hS.L_pos (hE ω w A τ b hg hfail.1 (hJE hb) (hreg b hb) (hfar b hb))
  have : Nonempty (Fin S.L) := ⟨⟨0, hS.L_pos⟩⟩
  choose! κ hκ using hclass
  -- the labelled positions
  have hsepJ : ∀ b ∈ J, ∀ b' ∈ J, b ≠ b' → SupSeparated S.K₀ (outerEnd F b) (outerEnd F b') := by
    intro b hb b' hb' hne
    obtain ⟨i, hi⟩ := hJsep hb hb' hne
    refine ⟨i, ?_⟩
    have h₁ := hio b i
    have h₂ := hio b' i
    rw [abs_le] at h₁ h₂
    rw [lt_abs] at hi ⊢
    push_cast at hi
    omega
  have hinj : Set.InjOn (fun b => (outerEnd F b, κ b)) (J : Set (Bond d)) := by
    intro b hb b' hb' h
    by_contra hne
    obtain ⟨i, hi⟩ := hsepJ b hb b' hb' hne
    have h₁ : outerEnd F b = outerEnd F b' := congrArg Prod.fst h
    rw [h₁, sub_self, abs_zero] at hi
    exact absurd hi (not_lt.2 (Nat.cast_nonneg _))
  refine ⟨J.image fun b => (outerEnd F b, κ b), T, R, hTR, hTcard, ?_, ?_⟩
  · rw [card_image_of_injOn hinj, hJcard]
    rfl
  refine ⟨hfail, ⟨?_, ?_, hRadj, ?_, ?_⟩, hLTR, ?_, ?_⟩
  · intro π hπ
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hπ
    exact mem_image_of_mem _ (hJE hb)
  · intro π hπ π' hπ' hne
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hπ
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hπ'
    exact hsepJ b hb b' hb' fun h => hne (by rw [h])
  · intro x hx π hπ h
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hπ
    have h' : tileIndex S.l x = outerEnd F b := h
    exact outerEnd_notMem (hJE hb) (h' ▸ subset_filledThickening C (hRtile x hx).1)
  · intro x hx π hπ k
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hπ
    obtain ⟨haC, haA⟩ := hRtile x hx
    have hzone := hS.abs_tileIndex_zone_le (outerEnd F b) _
      (S.letter_mem_zone (outerEnd F b) (κ b) k)
    have hclose : ∀ y, y = x → (∀ i, |tileIndex S.l y i - outerEnd F b i| ≤ Z) → False := by
      rintro y rfl hy
      obtain ⟨i, hi⟩ := hfar b hb _ haC haA
      have h₁ := hy i
      have h₂ := hio b i
      rw [abs_le] at h₁ h₂
      rw [lt_abs] at hi
      have hZK' : ((Z : ℕ) : ℤ) + 1 ≤ K := by exact_mod_cast hZK
      omega
    exact ⟨fun h => hclose _ h fun i => (hzone i).1, fun h => hclose _ h fun i => (hzone i).2⟩
  · intro π hπ
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hπ
    exact hreg b hb _ fun i => by rw [abs_sub_comm]; exact hio b i
  · intro π hπ
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hπ
    exact hκ b hb

end SandpileBall
