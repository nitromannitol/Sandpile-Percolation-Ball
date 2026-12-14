import SandpilePercolationBall.Percolation.PerimWord
import SandpilePercolationBall.Percolation.PerimRelation
import SandpilePercolationBall.Sandpile.Torsion

/-!
# Deletion relations between the words of a frame

Fix a frame `(P, T, R)` with letters `β i k` and a configuration `ω'`, and let `w₁, w₂` be two
word origins of `ω'`: the letters `β i (wₖ i)` are closed in `ω'`, and `ωₖ`, the configuration
`ω'` with the letters of `wₖ` opened, lies in the frame set, all letters of `wₖ` being good for
the potential of a certificate of `ωₖ`. Write `D` for the set of positions where the words differ
and `col e` for the observed Green potentials of `ω₁` of the dipole of the bond `e`.

**Deletion relation** (`PerimSetup.frame_relation`). Some combination with nonzero coefficients
of the vectors `col (β i (w₂ i))`, `i ∈ D`, lies in the span of the observed Green potentials of
the poles in `T` and of the vectors `col (β i (w₁ i))`.

The proof has three steps.

* *Same infinite cluster.* The configurations `ω₁` and `ω₂` agree off the letters of the two
  words and contain `ω'`, and the endpoints of every letter of `wₖ` are joined by an open path of
  `ω'`: goodness provides an open path of `ωₖ` inside the zone of the position avoiding the
  letter, and `ωₖ` agrees with `ω'` there since separated positions have disjoint zones.
* *Face reduction.* Let `u` be the potential of a certificate of `ω₂`, `V` the infinite cluster
  and `R_V = R ∩ V`. Subtracting from `u` the solution `h` of the Dirichlet problem on `R_V` with
  `L h = L u` there gives `ũ = u - h` with `L_{ω₂} ũ = 0` on `V \ T` (the reduction sites are
  surrounded by `R ∪ T`), vanishing at the observed sites (the positions are outer endpoints of
  boundary bonds of the filled component, and not tiles of reduction sites), and with
  `D_b ũ = D_b u` at every letter `b` (the endpoints of letters are not reduction sites).
* *Observed Green representation.* The configurations `ω₁` and `ω₂` differ exactly at the
  letters `β i (w₁ i)`, open in `ω₁` only, and `β i (w₂ i)`, open in `ω₂` only, `i ∈ D`. The
  representation of `ũ` by the Green function of `ω₁` (`sum_obs_green_flip_eq_zero`), observed at
  the positions, gives the relation with the coefficients `-D_{β i (w₂ i)} ũ ≠ 0`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

namespace PerimSetup

variable {S : PerimSetup d}

/-! ### Same infinite cluster -/

/-- The endpoints of a good letter lie in the infinite cluster. -/
private theorem endpoints_mem_infiniteCluster {ω : Config d} {u : Site d → ℝ} {o : Site d}
    {b : Bond d} (h : S.IsGoodLetter ω u o b) :
    b.1 ∈ infiniteCluster ω ∧ b.1 + unitVec b.2 ∈ infiniteCluster ω := by
  have hr : (openGraph ω).Reachable b.1 (b.1 + unitVec b.2) :=
    h.2.2.2.1.mono (openGraph_mono fun c hc => by
      simp only [restrictConfig, Bool.and_eq_true] at hc
      exact hc.1)
  exact ⟨h.2.2.1, Set.Infinite.mono (fun _ hz => hr.symm.trans hz) h.2.2.1⟩

/-- Off the letter `β i (w i)`, an open bond of `setWord β true ω' w` in the zone of the `i`-th
position is open in `ω'`: no other letter of `w` lies in this zone. -/
private theorem restrictConfig_setWord_le {P : Finset (Site d × Fin S.L)}
    (hsep : ∀ π ∈ P, ∀ π' ∈ P, π ≠ π' → SupSeparated S.K₀ π.1 π'.1) {ω' : Config d}
    {w : Fin #P → Fin S.q} (i : Fin #P) {c : Bond d}
    (hc : restrictConfig (setWord (S.frameLetter P) true ω' w)
      ((S.zone (S.framePos P i)).erase (S.frameLetter P i (w i))) c = true) : ω' c = true := by
  simp only [restrictConfig, Bool.and_eq_true, decide_eq_true_eq, mem_erase] at hc
  obtain ⟨hω, hne, hz⟩ := hc
  by_cases hr : c ∈ Set.range fun j => S.frameLetter P j (w j)
  · obtain ⟨j, rfl⟩ := hr
    have hij : (P.equivFin.symm j : Site d × Fin S.L) ≠ P.equivFin.symm i := fun h =>
      hne (by rw [P.equivFin.symm.injective (Subtype.ext h)])
    exact absurd hz (disjoint_left.1 (S.disjoint_zone _ _
      (hsep _ (P.equivFin.symm j).2 _ (P.equivFin.symm i).2 hij))
      (S.letter_mem_zone (P.equivFin.symm j).1.1 (P.equivFin.symm j).1.2 (w j)))
  · rwa [setWord_apply_of_notMem hr] at hω

/-- **Same infinite cluster.** Opening the letters of two words, all good for the resulting
configurations, gives configurations with the same infinite cluster. -/
private theorem infiniteCluster_setWord_eq {P : Finset (Site d × Fin S.L)}
    (hsep : ∀ π ∈ P, ∀ π' ∈ P, π ≠ π' → SupSeparated S.K₀ π.1 π'.1) {ω' : Config d}
    {w₁ w₂ : Fin #P → Fin S.q} {u₁ u₂ : Site d → ℝ}
    (h₁ : ∀ i, S.IsGoodLetter (setWord (S.frameLetter P) true ω' w₁) u₁ (S.framePos P i)
      (S.frameLetter P i (w₁ i)))
    (h₂ : ∀ i, S.IsGoodLetter (setWord (S.frameLetter P) true ω' w₂) u₂ (S.framePos P i)
      (S.frameLetter P i (w₂ i))) :
    infiniteCluster (setWord (S.frameLetter P) true ω' w₁) =
      infiniteCluster (setWord (S.frameLetter P) true ω' w₂) := by
  have hle : ∀ (w : Fin #P → Fin S.q) b, ω' b = true →
      setWord (S.frameLetter P) true ω' w b = true := by
    intro w b hb
    by_cases hr : b ∈ Set.range fun j => S.frameLetter P j (w j)
    · exact setWord_apply_of_mem hr
    · rwa [setWord_apply_of_notMem hr]
  have hbyp : ∀ (w : Fin #P → Fin S.q) (u : Site d → ℝ),
      (∀ i, S.IsGoodLetter (setWord (S.frameLetter P) true ω' w) u (S.framePos P i)
        (S.frameLetter P i (w i))) →
      ∀ b ∈ Set.range fun j => S.frameLetter P j (w j),
        (openGraph ω').Reachable b.1 (b.1 + unitVec b.2) := by
    rintro w u h _ ⟨i, rfl⟩
    exact (h i).2.2.2.1.mono (openGraph_mono fun c hc => restrictConfig_setWord_le hsep i hc)
  refine infiniteCluster_eq_of_bypass (ω₀ := ω')
    (S := (Set.range fun j => S.frameLetter P j (w₁ j)) ∪
      Set.range fun j => S.frameLetter P j (w₂ j))
    (hle w₁) (hle w₂) (fun b hb => ?_) fun b hb => ?_
  · rw [Set.mem_union, not_or] at hb
    rw [setWord_apply_of_notMem hb.1, setWord_apply_of_notMem hb.2]
  · rcases hb with hb | hb
    exacts [hbyp w₁ u₁ h₁ b hb, hbyp w₂ u₂ h₂ b hb]

/-! ### Face reduction -/

/-- **Face reduction.** For a certificate of `ω` with potential `u`, there is a finitely
supported `ũ` with `L ũ = 0` on the infinite cluster off `T`, vanishing at the observed sites of
the positions, with the same increments as `u` across the letters of the positions. -/
private theorem exists_reduced_potential {ρ : Site d} {n m : ℕ} {C₁ C₂ Cstar : ℝ}
    {P : Finset (Site d × Fin S.L)} {T R : Finset (Site d)} {ω : Config d} {w : Site d →₀ ℚ}
    {A : Finset (Site d)} {τ : Site d}
    (hcert : S.IsPerimCert ρ n m C₁ C₂ Cstar ω P T R w A τ) :
    ∃ (ũ : Site d → ℝ) (U : Finset (Site d)), (∀ x ∉ U, ũ x = 0) ∧
      (∀ y ∈ infiniteCluster ω, y ∉ T → laplacian ω ũ y = 0) ∧
      (∀ j : Fin #P, ∀ x ∈ S.obsSites (S.framePos P j), ũ x = 0) ∧
      ∀ i k, bondDiff ũ (S.frameLetter P i k) =
        bondDiff (witnessPot S.l w A τ) (S.frameLetter P i k) := by
  classical
  obtain ⟨-, ⟨hpos, -, hRadj, hRpos, hRlet⟩, hlap, -, -⟩ := hcert
  obtain ⟨h, hh0, hhL⟩ := exists_laplacian_eq (ω := ω) (D := R.filter (· ∈ infiniteCluster ω))
    (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2) (laplacian ω (witnessPot S.l w A τ))
  refine ⟨fun x => witnessPot S.l w A τ x - h x, w.support ∪ R.filter (· ∈ infiniteCluster ω),
    fun x hx => ?_, fun y hy hyT => ?_, fun j x hx => ?_, fun i k => ?_⟩
  · beta_reduce
    rw [mem_union, not_or] at hx
    rw [hh0 x hx.2, sub_zero]
    by_cases hxC : tileIndex S.l x ∈ (witnessComp S.l w A τ : Set (Site d))
    · rw [witnessPot, tileRestrict_of_mem hxC, Finsupp.notMem_support_iff.1 hx.1, Rat.cast_zero]
    · exact tileRestrict_of_notMem hxC
  · rw [laplacian_sub_apply]
    by_cases hyD : y ∈ R.filter (· ∈ infiniteCluster ω)
    · rw [hhL y hyD, sub_self]
    have hyR : y ∉ R := fun hyR => hyD (mem_filter.2 ⟨hyR, hy⟩)
    have hz : ∀ z, OpenAdj ω y z → h z = 0 := by
      intro z hz
      refine hh0 z fun hzD => ?_
      have hzy : LatticeAdj z y := by
        obtain ⟨i, ⟨hzy, -⟩ | ⟨hyz, -⟩⟩ := hz
        exacts [⟨i, Or.inr hzy⟩, ⟨i, Or.inl hyz⟩]
      rcases hRadj z (mem_filter.1 hzD).1 y hzy with h' | h'
      exacts [hyR h', hyT h']
    rw [hlap y hyT hyR, laplacian_congr (ω := ω) (f := h) (g := fun _ => (0 : ℝ)) (hh0 y hyD) hz,
      laplacian_const, sub_zero]
  · beta_reduce
    have hxt := S.tileIndex_of_mem_obsSites _ x hx
    have hxR : x ∉ R := fun hxR => hRpos x hxR _ (P.equivFin.symm j).2 hxt
    rw [hh0 x fun hxD => hxR (mem_filter.1 hxD).1, sub_zero]
    refine tileRestrict_of_notMem fun hmem => ?_
    obtain ⟨b, hb, hbo⟩ := mem_image.1 (hpos _ (P.equivFin.symm j).2)
    refine outerEnd_notMem hb ?_
    rw [hbo]
    rw [hxt] at hmem
    exact subset_filledThickening _ hmem
  · have hR₁ : h (S.frameLetter P i k).1 = 0 := hh0 _ fun hD =>
      (hRlet _ (mem_filter.1 hD).1 _ (P.equivFin.symm i).2 k).1 rfl
    have hR₂ : h ((S.frameLetter P i k).1 + unitVec (S.frameLetter P i k).2) = 0 := hh0 _ fun hD =>
      (hRlet _ (mem_filter.1 hD).1 _ (P.equivFin.symm i).2 k).2 rfl
    simp only [bondDiff, hR₁, hR₂, sub_zero]

/-! ### Splitting the changed bonds -/

/-- **Splitting the changed bonds.** Let the bonds `β i k` be pairwise distinct and let the
words `w₁, w₂` differ on `D`. If `a + ∑_e (σ_e c_e) F e = 0`, the sum running over the letters
of `w₁` and `w₂` on `D`, with `σ = 1` on the letters of `w₁` and `σ = -1` on those of `w₂`, then
`∑_{i ∈ D} (-c_{β i (w₂ i)}) F (β i (w₂ i))` lies in `M ⊔ N` whenever `a ∈ M` and the
`F (β i (w₁ i))`, `i ∈ D`, lie in `N`. -/
private theorem mem_sup_of_relation {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    {q : ℕ} {β : ι → Fin q → Bond d}
    (hβ : Function.Injective fun x : ι × Fin q => β x.1 x.2) {w₁ w₂ : ι → Fin q}
    {D : Finset ι} (hD : ∀ i ∈ D, w₂ i ≠ w₁ i) {σ c : Bond d → ℝ} {F : Bond d → E} {a : E}
    (h₁ : ∀ i ∈ D, σ (β i (w₁ i)) = 1) (h₂ : ∀ i ∈ D, σ (β i (w₂ i)) = -1)
    (h : a + ∑ e ∈ D.image (fun i => β i (w₁ i)) ∪ D.image (fun i => β i (w₂ i)),
      (σ e * c e) • F e = 0)
    {M N : Submodule ℝ E} (ha : a ∈ M) (hN : ∀ i ∈ D, F (β i (w₁ i)) ∈ N) :
    ∑ i ∈ D, (-c (β i (w₂ i))) • F (β i (w₂ i)) ∈ M ⊔ N := by
  have hdisj : Disjoint (D.image fun i => β i (w₁ i)) (D.image fun i => β i (w₂ i)) := by
    rw [disjoint_left]
    intro e he₁ he₂
    obtain ⟨i, -, rfl⟩ := mem_image.1 he₁
    obtain ⟨j, hj, hji⟩ := mem_image.1 he₂
    have hp := hβ (a₁ := (j, w₂ j)) (a₂ := (i, w₁ i)) hji
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact hD j hj hp
  rw [sum_union hdisj, sum_image fun i _ j _ hij => injective_wordBond hβ w₁ hij,
    sum_image fun i _ j _ hij => injective_wordBond hβ w₂ hij] at h
  set B := ∑ i ∈ D, c (β i (w₁ i)) • F (β i (w₁ i))
  set X := ∑ i ∈ D, (-c (β i (w₂ i))) • F (β i (w₂ i))
  have h' : a + (B + X) = 0 := by
    rw [← h]
    congr 2 <;> refine sum_congr rfl fun i hi => ?_
    · rw [h₁ i hi, one_mul]
    · rw [h₂ i hi, neg_one_mul]
  have hX : X = -a + -B := by
    calc X = X - (a + (B + X)) := by rw [h', sub_zero]
      _ = -a + -B := by abel
  rw [hX]
  exact Submodule.add_mem_sup (neg_mem ha)
    (neg_mem (sum_mem fun i hi => Submodule.smul_mem _ _ (hN i hi)))

end PerimSetup

/-! ### The deletion relation -/

/-- **Deletion relation between two word origins.** Let `w₁, w₂` be word origins of `ω'` for a
frame `(P, T, R)`, and `ω₁` the configuration `ω'` with the letters of `w₁` opened. Some
combination with nonzero coefficients of the observed Green potentials of `ω₁` of the letters
`β i (w₂ i)`, over the positions `i` where the words differ, lies in the span of the observed
Green potentials of the poles in `T` and of the letters of `w₁`. -/
theorem PerimSetup.frame_relation (S : PerimSetup d) (hd : 2 ≤ d) {ρ : Site d} {n m : ℕ}
    {C₁ C₂ Cstar : ℝ} {P : Finset (Site d × Fin S.L)} {T R : Finset (Site d)} {ω' : Config d}
    {w₁ w₂ : Fin #P → Fin S.q}
    (h₁ : w₁ ∈ wordOrigins (S.frameLetter P) (S.perimFrameSet ρ n m C₁ C₂ Cstar P T R)
      (S.frameFwd ρ n m C₁ C₂ Cstar P T R) ω')
    (h₂ : w₂ ∈ wordOrigins (S.frameLetter P) (S.perimFrameSet ρ n m C₁ C₂ Cstar P T R)
      (S.frameFwd ρ n m C₁ C₂ Cstar P T R) ω') :
    ∃ c : Fin #P → ℝ, (∀ i, w₂ i ≠ w₁ i → c i ≠ 0) ∧
      ∑ i ∈ univ.filter (fun i => w₂ i ≠ w₁ i),
          c i • S.frameCol P (setWord (S.frameLetter P) true ω' w₁) (S.frameLetter P i (w₂ i)) ∈
        S.poleSpan P T (setWord (S.frameLetter P) true ω' w₁) ⊔
          Submodule.span ℝ (Set.range fun i =>
            S.frameCol P (setWord (S.frameLetter P) true ω' w₁) (S.frameLetter P i (w₁ i))) := by
  classical
  obtain ⟨hcl₁, ⟨hg₁, -⟩, hfw₁⟩ := mem_wordOrigins.1 h₁
  obtain ⟨hcl₂, -, hfw₂⟩ := mem_wordOrigins.1 h₂
  obtain ⟨w'₁, A₁, τ₁, -, hgood₁⟩ := (mem_filter.1 hfw₁).2
  obtain ⟨w', A, τ, hcert₂, hgood₂⟩ := (mem_filter.1 hfw₂).2
  have hsep := hcert₂.2.1.2.1
  have hβ := S.injective_frameLetter hsep
  have hV := PerimSetup.infiniteCluster_setWord_eq hsep hgood₁ hgood₂
  obtain ⟨u, U, hU, hL, hobs, hdiff⟩ := PerimSetup.exists_reduced_potential hcert₂
  have hoff : ∀ (w w'' : Fin #P → Fin S.q) i, w'' i ≠ w i →
      setWord (S.frameLetter P) true ω' w'' (S.frameLetter P i (w i)) =
        ω' (S.frameLetter P i (w i)) := by
    intro w w'' i hi
    refine setWord_apply_of_notMem fun ⟨j, hj⟩ => hi ?_
    have hp := hβ (a₁ := (j, w'' j)) (a₂ := (i, w i)) hj
    simp only [Prod.mk.injEq] at hp
    rw [← hp.2, hp.1]
  set D := univ.filter fun i => w₂ i ≠ w₁ i
  have hD : ∀ i ∈ D, w₂ i ≠ w₁ i := fun i hi => (mem_filter.1 hi).2
  have hΔ : ∀ e ∉ D.image (fun i => S.frameLetter P i (w₁ i)) ∪
      D.image (fun i => S.frameLetter P i (w₂ i)),
      setWord (S.frameLetter P) true ω' w₁ e = setWord (S.frameLetter P) true ω' w₂ e := by
    intro e he
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at he
    by_cases hr₁ : e ∈ Set.range fun i => S.frameLetter P i (w₁ i) <;>
      by_cases hr₂ : e ∈ Set.range fun i => S.frameLetter P i (w₂ i)
    · rw [setWord_apply_of_mem hr₁, setWord_apply_of_mem hr₂]
    · exfalso
      obtain ⟨i, rfl⟩ := hr₁
      by_cases hi : w₂ i = w₁ i
      · exact hr₂ ⟨i, congrArg (S.frameLetter P i) hi⟩
      · exact he.1 i (mem_filter.2 ⟨mem_univ i, hi⟩) rfl
    · exfalso
      obtain ⟨i, rfl⟩ := hr₂
      by_cases hi : w₂ i = w₁ i
      · exact hr₁ ⟨i, congrArg (S.frameLetter P i) hi.symm⟩
      · exact he.2 i (mem_filter.2 ⟨mem_univ i, hi⟩) rfl
    · rw [setWord_apply_of_notMem hr₁, setWord_apply_of_notMem hr₂]
  have hΔV : ∀ e ∈ D.image (fun i => S.frameLetter P i (w₁ i)) ∪
      D.image (fun i => S.frameLetter P i (w₂ i)),
      e.1 ∈ infiniteCluster (setWord (S.frameLetter P) true ω' w₁) ∧
        e.1 + unitVec e.2 ∈ infiniteCluster (setWord (S.frameLetter P) true ω' w₁) := by
    intro e he
    rcases mem_union.1 he with he | he <;> obtain ⟨i, -, rfl⟩ := mem_image.1 he
    · exact PerimSetup.endpoints_mem_infiniteCluster (hgood₁ i)
    · rw [hV]
      exact PerimSetup.endpoints_mem_infiniteCluster (hgood₂ i)
  have hLT : ∀ y ∈ infiniteCluster (setWord (S.frameLetter P) true ω' w₁),
      y ∉ T.filter (· ∈ infiniteCluster (setWord (S.frameLetter P) true ω' w₁)) →
        laplacian (setWord (S.frameLetter P) true ω' w₂) u y = 0 := by
    intro y hy hyT
    exact hL y (by rw [← hV]; exact hy) fun hyT' => hyT (mem_filter.2 ⟨hyT', hy⟩)
  have hO : ∀ f : Site d → ℝ,
      (∀ x ∈ infiniteCluster (setWord (S.frameLetter P) true ω' w₁), f x = u x) →
        (LinearMap.pi fun j => S.obs (setWord (S.frameLetter P) true ω' w₁) (S.framePos P j))
          f = 0 := by
    intro f hf
    funext j
    exact S.obs_eq_zero _ _ f fun x hx hxV => (hf x hxV).trans (hobs j x hx)
  have hrel := sum_obs_green_flip_eq_zero hd (S.isGreen _ hg₁) hΔ hΔV hU
    (fun y hy => (mem_filter.1 (mem_coe.1 hy)).2) hLT _ hO
  have hf₁ : ∀ i ∈ D, flipSign (setWord (S.frameLetter P) true ω' w₂)
      (setWord (S.frameLetter P) true ω' w₁) (S.frameLetter P i (w₁ i)) = 1 := by
    intro i hi
    rw [flipSign, setWord_apply_self, hoff w₁ w₂ i (hD i hi), hcl₁ i]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
  have hf₂ : ∀ i ∈ D, flipSign (setWord (S.frameLetter P) true ω' w₂)
      (setWord (S.frameLetter P) true ω' w₁) (S.frameLetter P i (w₂ i)) = -1 := by
    intro i hi
    rw [flipSign, setWord_apply_self, hoff w₂ w₁ i (hD i hi).symm, hcl₂ i]
    simp only [↓reduceIte, Bool.false_eq_true, zero_sub]
  refine ⟨fun i => -bondDiff u (S.frameLetter P i (w₂ i)), fun i _ => neg_ne_zero.2 ?_, ?_⟩
  · rw [hdiff]
    exact (hgood₂ i).2.1
  refine PerimSetup.mem_sup_of_relation hβ hD (F := S.frameCol P
    (setWord (S.frameLetter P) true ω' w₁)) hf₁ hf₂ hrel ?_
    fun i _ => Submodule.subset_span ⟨i, rfl⟩
  exact sum_mem fun y hy => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨y, mem_coe.2 (mem_filter.1 hy).1, rfl⟩)

end SandpileBall
