import SandpilePercolationBall.Percolation.LayerSwitching

/-!
# Switching by closing bonds

Let `ι` be a finite set of positions, each with `q` candidate bonds: the `k`-th candidate at the
position `i` is `β i k`, and these bonds are pairwise distinct. A choice `w : ι → Fin q` of one
candidate at each position selects the `|ι|` distinct bonds `β i (w i)`. The configuration
`setWord β s ω w` is `ω` with these bonds set to the state `s`.

Let `X` be an event, and assign to each configuration `ω` a finite set `fwd ω` of choices, all
of whose bonds are open in `ω` when `ω ∈ X`. Suppose that every `ω ∈ X` has at least `N₁` choices
in `fwd ω`, and that every configuration `ω'` arises from at most `N₂` pairs `(ω, w)` with
`ω ∈ X` and `w ∈ fwd ω` by closing the bonds of `w`. Then `P(X) ≤ (p / (1 - p))^{|ι|} N₂ / N₁`
(`measureReal_le_of_wordSwitching`). This is a form of Lemma 6.12.

The proof fixes the states of the bonds outside the candidate bonds. Closing the bonds of a choice
multiplies the Bernoulli weight by `((1 - p) / p)^{|ι|}`, and by assumption each configuration
obtained in this way is reached from at most `N₂` pairs. This bounds the conditional probability
of `X` (`revealAverage_indicator_le_of_wordSwitching`), and averaging gives the bound on `P(X)`.
-/

open MeasureTheory Finset

namespace SandpileBall

variable {d : ℕ} {ι : Type*}

/-! ### Setting the bonds of a choice -/

section SetWord

variable {q : ℕ}

open scoped Classical in
/-- The configuration `ω` with the bonds `β i (w i)` of the choice `w` set to the state `s`. -/
noncomputable def setWord (β : ι → Fin q → Bond d) (s : Bool) (ω : Config d) (w : ι → Fin q) :
    Config d :=
  fun b => if ∃ i, β i (w i) = b then s else ω b

variable {β : ι → Fin q → Bond d} {s : Bool} {ω : Config d} {w w' : ι → Fin q} {b : Bond d}

theorem setWord_apply_of_mem (hb : b ∈ Set.range fun i => β i (w i)) :
    setWord β s ω w b = s := by
  have h : ∃ i, β i (w i) = b := hb
  simp only [setWord, h, ↓reduceIte]

theorem setWord_apply_of_notMem (hb : b ∉ Set.range fun i => β i (w i)) :
    setWord β s ω w b = ω b := by
  have h : ¬∃ i, β i (w i) = b := hb
  simp only [setWord, h, ↓reduceIte]

@[simp]
theorem setWord_apply_self (β : ι → Fin q → Bond d) (s : Bool) (ω : Config d) (w : ι → Fin q)
    (i : ι) : setWord β s ω w (β i (w i)) = s :=
  setWord_apply_of_mem ⟨i, rfl⟩

@[simp]
theorem setWord_setWord (β : ι → Fin q → Bond d) (s t : Bool) (ω : Config d) (w : ι → Fin q) :
    setWord β t (setWord β s ω w) w = setWord β t ω w := by
  funext b
  by_cases hb : b ∈ Set.range fun i => β i (w i)
  · rw [setWord_apply_of_mem hb, setWord_apply_of_mem hb]
  · rw [setWord_apply_of_notMem hb, setWord_apply_of_notMem hb, setWord_apply_of_notMem hb]

/-- Setting the bonds of a choice to the state they already have does not change `ω`. -/
theorem setWord_eq_self (h : ∀ i, ω (β i (w i)) = s) : setWord β s ω w = ω := by
  funext b
  by_cases hb : b ∈ Set.range fun i => β i (w i)
  · obtain ⟨i, rfl⟩ := hb
    rw [setWord_apply_self, h]
  · rw [setWord_apply_of_notMem hb]

/-- Reopening the closed bonds of a choice that is open in `ω` gives back `ω`. -/
theorem setWord_true_setWord_false (h : ∀ i, ω (β i (w i)) = true) :
    setWord β true (setWord β false ω w) w = ω := by
  rw [setWord_setWord, setWord_eq_self h]

/-- Closing the bonds of a choice opens no bond. -/
theorem eq_true_of_setWord_false_eq_true (h : setWord β false ω w b = true) : ω b = true := by
  by_cases hb : b ∈ Set.range fun i => β i (w i)
  · rw [setWord_apply_of_mem hb] at h
    exact absurd h (by decide)
  · rwa [setWord_apply_of_notMem hb] at h

/-- Closing the bonds of a choice that is open in `ω` changes `ω` exactly at these bonds. -/
theorem setWord_false_apply_ne_iff (h : ∀ i, ω (β i (w i)) = true) :
    setWord β false ω w b ≠ ω b ↔ b ∈ Set.range fun i => β i (w i) := by
  by_cases hb : b ∈ Set.range fun i => β i (w i)
  · obtain ⟨i, rfl⟩ := hb
    simp [h]
  · simp [setWord_apply_of_notMem hb, hb]

/-- With pairwise distinct candidates, the bonds of a choice are pairwise distinct. -/
theorem injective_wordBond (hβ : Function.Injective fun x : ι × Fin q => β x.1 x.2)
    (w : ι → Fin q) : Function.Injective fun i => β i (w i) := fun i j h =>
  congrArg Prod.fst (@hβ (i, w i) (j, w j) h)

/-- With pairwise distinct candidates, suppose that the bond `β i (w i)`, open in `ω`, is closed
after closing the bonds of the choice `w'`. Then `w' i = w i`. -/
theorem apply_eq_of_setWord_false (hβ : Function.Injective fun x : ι × Fin q => β x.1 x.2)
    {i : ι} (hω : ω (β i (w i)) = true) (h : setWord β false ω w' (β i (w i)) = false) :
    w' i = w i := by
  obtain ⟨j, hj⟩ : β i (w i) ∈ Set.range fun j => β j (w' j) := by
    by_contra hb
    rw [setWord_apply_of_notMem hb, hω] at h
    exact absurd h (by decide)
  obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (@hβ (j, w' j) (i, w i) hj)
  exact h'

/-- Overwriting the bonds of `S` by their states in `setWord β s ω w` gives `setWord β s ω w`
when the bonds of `w` lie in `S`. -/
theorem overwrite_setWord {S : Finset (Bond d)} (hS : ∀ i, β i (w i) ∈ S) :
    overwrite ω S (fun b => setWord β s ω w b) = setWord β s ω w :=
  overwrite_eq_of_eqOn fun _ hb => setWord_apply_of_notMem fun ⟨i, hi⟩ => hb (hi ▸ hS i)

variable [Fintype ι]

/-- With pairwise distinct candidates, closing the bonds of a choice that is open in `ω` changes
`ω` at exactly `|ι|` bonds. -/
theorem card_filter_setWord_false_ne (hβ : Function.Injective fun x : ι × Fin q => β x.1 x.2)
    (h : ∀ i, ω (β i (w i)) = true) {T : Finset (Bond d)} (hT : ∀ i, β i (w i) ∈ T) :
    #(T.filter fun b => setWord β false ω w b ≠ ω b) = Fintype.card ι := by
  have hTw : (T.filter fun b => setWord β false ω w b ≠ ω b) = univ.image fun i => β i (w i) := by
    ext b
    simp only [mem_filter, setWord_false_apply_ne_iff h, mem_image, mem_univ, true_and]
    exact ⟨fun hb => hb.2, fun hb => ⟨by obtain ⟨i, rfl⟩ := hb; exact hT i, hb⟩⟩
  rw [hTw, card_image_of_injective _ (injective_wordBond hβ w), card_univ]

end SetWord

/-! ### The switching bound -/

section Letters

variable [Fintype ι] {q : ℕ}

/-- The finite set of all candidate bonds `β i k`. -/
def letterBonds (β : ι → Fin q → Bond d) : Finset (Bond d) :=
  univ.image fun x : ι × Fin q => β x.1 x.2

theorem mem_letterBonds (β : ι → Fin q → Bond d) (i : ι) (k : Fin q) : β i k ∈ letterBonds β :=
  mem_image_of_mem (fun x : ι × Fin q => β x.1 x.2) (mem_univ (i, k))

end Letters

variable [Fintype ι] [DecidableEq ι] {q : ℕ}

open scoped Classical in
/-- The choices that are closed in `ω'` and whose opening gives a configuration in `X` of which
they are forward choices. -/
noncomputable def wordOrigins (β : ι → Fin q → Bond d) (X : Set (Config d))
    (fwd : Config d → Finset (ι → Fin q)) (ω' : Config d) : Finset (ι → Fin q) :=
  Finset.univ.filter fun w => (∀ i, ω' (β i (w i)) = false) ∧ setWord β true ω' w ∈ X ∧
    w ∈ fwd (setWord β true ω' w)

theorem mem_wordOrigins {β : ι → Fin q → Bond d} {X : Set (Config d)}
    {fwd : Config d → Finset (ι → Fin q)} {ω' : Config d} {w : ι → Fin q} :
    w ∈ wordOrigins β X fwd ω' ↔ (∀ i, ω' (β i (w i)) = false) ∧ setWord β true ω' w ∈ X ∧
      w ∈ fwd (setWord β true ω' w) := by
  simp [wordOrigins]

section Switching

variable {β : ι → Fin q → Bond d} {X : Set (Config d)} {fwd : Config d → Finset (ι → Fin q)}
  {N₁ N₂ : ℕ}

/-- The bound `(p / (1 - p))^{|ι|} N₂ / N₁` on the conditional probability of `X` given the
states outside `letterBonds β`, under the assumptions of `measureReal_le_of_wordSwitching`. -/
theorem revealAverage_indicator_le_of_wordSwitching {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hβ : Function.Injective fun x : ι × Fin q => β x.1 x.2) (hN₁ : 0 < N₁)
    (hfwd : ∀ ω ∈ X, N₁ ≤ #(fwd ω)) (hopen : ∀ ω ∈ X, ∀ w ∈ fwd ω, ∀ i, ω (β i (w i)) = true)
    (hinv : ∀ ω' : Config d, #(wordOrigins β X fwd ω') ≤ N₂) (ω : Config d) :
    revealAverage p (letterBonds β) (X.indicator 1) ω ≤
      (p / (1 - p)) ^ Fintype.card ι * N₂ / N₁ := by
  set S := letterBonds β
  have hS : ∀ i k, β i k ∈ S := mem_letterBonds β
  refine revealAverage_indicator_le_of_switching_of_close
    (fun x => (fwd (overwrite ω S x)).image fun w (b : S) => setWord β false (overwrite ω S x) w b)
    hp₀ hp₁ (E := overwriteSection ω S X) (fun x hx => mem_overwriteSection.2 hx) hN₁ ?_ ?_ ?_
  · intro x hx
    rw [mem_overwriteSection] at hx
    rw [card_image_of_injOn fun w hw w' _ h => ?_]
    · exact hfwd _ hx
    funext i
    have h' := congrFun h ⟨β i (w i), hS i (w i)⟩
    simp only [setWord_apply_self] at h'
    exact (apply_eq_of_setWord_false hβ (hopen _ hx w hw i) h'.symm).symm
  · intro y
    refine (card_le_card (t := (wordOrigins β X fwd (overwrite ω S y)).image
      fun w (b : S) => setWord β true (overwrite ω S y) w b) ?_).trans
      (card_image_le.trans (hinv _))
    intro x hx
    simp only [mem_filter, mem_overwriteSection, mem_image] at hx
    obtain ⟨hxX, w, hw, rfl⟩ := hx
    have hω := hopen _ hxX w hw
    rw [(overwrite_overwrite ω S x _).symm.trans (overwrite_setWord fun i => hS i (w i))]
    refine mem_image.2 ⟨w, mem_wordOrigins.2 ⟨fun i => setWord_apply_self β false _ w i, ?_⟩, ?_⟩
    · rw [setWord_true_setWord_false hω]
      exact ⟨hxX, hw⟩
    · rw [setWord_true_setWord_false hω]
      exact funext fun b => overwrite_apply_coe x b
  · intro x hx y hy
    rw [mem_overwriteSection] at hx
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
    have hω := hopen _ hx w hw
    refine ⟨fun b hb => ?_, ?_⟩
    · rw [← overwrite_apply_coe (ω := ω) x b]
      exact eq_true_of_setWord_false_eq_true hb
    have hxw : (univ.filter fun b : S => x b ≠ setWord β false (overwrite ω S x) w b) =
        univ.image fun i => (⟨β i (w i), hS i (w i)⟩ : S) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_image]
      rw [← overwrite_apply_coe (ω := ω) x b, ne_comm, setWord_false_apply_ne_iff hω,
        Set.mem_range]
      simp only [Subtype.ext_iff]
    rw [hxw, card_image_of_injective _ fun i j hij =>
      injective_wordBond hβ w (congrArg Subtype.val hij), card_univ]

/-- **Switching by closing bonds.** Let the bonds `β i k` be pairwise distinct, and let every
`ω ∈ X` have at least `N₁` choices `w ∈ fwd ω` whose bonds are open in `ω`. If every
configuration `ω'` arises from at most `N₂` pairs `(ω, w)` by closing the bonds of `w`, then
`P(X) ≤ (p / (1 - p))^{|ι|} N₂ / N₁`. -/
theorem measureReal_le_of_wordSwitching (p : unitInterval) (hp₁ : (p : ℝ) < 1)
    (β : ι → Fin q → Bond d) (hβ : Function.Injective fun x : ι × Fin q => β x.1 x.2)
    {X : Set (Config d)} (hX : MeasurableSet X) (fwd : Config d → Finset (ι → Fin q))
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hfwd : ∀ ω ∈ X, N₁ ≤ (fwd ω).card)
    (hopen : ∀ ω ∈ X, ∀ w ∈ fwd ω, ∀ i, ω (β i (w i)) = true)
    (hinv : ∀ ω' : Config d, (wordOrigins β X fwd ω').card ≤ N₂) :
    (percolation d p).real X ≤ (p / (1 - p)) ^ Fintype.card ι * N₂ / N₁ := by
  have hR : IsUnrevealedSet fun _ : Config d => letterBonds β :=
    ⟨⟨letterBonds β, fun _ => subset_rfl⟩, fun _ => MeasurableSet.const _, fun _ _ => rfl⟩
  have h := hR.measureReal_inter_le MeasurableSet.univ (fun _ _ => by simp) p hX fun ω _ =>
    revealAverage_indicator_le_of_wordSwitching p.2.1 hp₁ hβ hN₁ hfwd hopen hinv ω
  rwa [Set.univ_inter, probReal_univ, mul_one] at h

end Switching

end SandpileBall
