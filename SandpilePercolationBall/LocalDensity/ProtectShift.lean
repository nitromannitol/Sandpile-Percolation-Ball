import SandpilePercolationBall.LocalDensity.ProtectNeutral
import SandpilePercolationBall.LocalDensity.PhaseStationarityCovariance

/-!
# Translation covariance of exceptional patterns and of the marking

The exceptional patterns are defined by the moment inequalities themselves, so the marking is
stationary as soon as the moment is. Precisely, suppose that the moment of every neutral pole `f`
on the infinite cluster of the shifted configuration `shiftConfig v ω` is the moment for `ω` of
its translate `x ↦ f (x - v)`. Then translating a choice list by `v` is a bijection between the
admissible lists of a pattern for `shiftConfig v ω` and the admissible lists of the pattern
translated by `v` for `ω`, which preserves the moments of the list and of its children. Hence a
pattern with left endpoint `start` is exceptional for `shiftConfig v ω` exactly when the pattern
with left endpoint `start + v` is exceptional for `ω`, and `x` is marked for `shiftConfig v ω`
exactly when `x + v` is marked for `ω`.

## Main statements

* `SandpileBall.isAdmissibleList_shiftConfig_iff`: covariance of admissibility.
* `SandpileBall.isExceptionalPattern_shiftConfig_iff`: covariance of exceptional patterns.
* `SandpileBall.isMarkedSite_shiftConfig_iff`: covariance of the marking.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {P : ProtectSetup d}

/-- The translate of a choice list by `v`: the pole at every position is translated by `v`. -/
def translateList (v : Site d) (c : ℤ → Site d → ℤ) : ℤ → Site d → ℤ := fun p x => c p (x - v)

theorem translateList_neg_translateList (v : Site d) (c : ℤ → Site d → ℤ) :
    translateList v (translateList (-v) c) = c := by
  funext p x
  simp [translateList]

theorem surjective_translateList (v : Site d) : Function.Surjective (translateList (d := d) v) :=
  fun c => ⟨translateList (-v) c, translateList_neg_translateList v c⟩

theorem translateList_ne_zero_iff {v : Site d} {c : ℤ → Site d → ℤ} {p : ℤ} :
    translateList v c p ≠ 0 ↔ c p ≠ 0 := by
  refine not_congr ⟨fun h => funext fun x => ?_, fun h => funext fun x => ?_⟩
  · simpa [translateList] using congrFun h (x + v)
  · simp [translateList, h]

theorem patternCentre_add (start v : Site d) (p : ℤ) :
    patternCentre P (start + v) p = patternCentre P start p + v := by
  simp only [patternCentre]
  abel

theorem mem_siteCubeAt_add {x z v : Site d} {n : ℕ} :
    x ∈ siteCubeAt (z + v) n ↔ x - v ∈ siteCubeAt z n := by
  simp only [mem_siteCubeAt, Pi.add_apply, Pi.sub_apply]
  exact forall_congr' fun i => by rw [sub_sub, add_comm (v i)]

theorem sum_siteCubeAt_add {M : Type*} [AddCommMonoid M] (g : Site d → M) (z v : Site d)
    (n : ℕ) : ∑ x ∈ siteCubeAt (z + v) n, g (x - v) = ∑ x ∈ siteCubeAt z n, g x := by
  refine sum_nbij' (· - v) (· + v) (fun x hx => mem_siteCubeAt_add.1 hx)
    (fun x hx => mem_siteCubeAt_add.2 (by simpa using hx)) (fun x _ => by simp)
    (fun x _ => by simp) fun x _ => rfl

/-- **Covariance of coefficients.** -/
theorem isPatternCoeff_add_iff {z v : Site d} {g : Site d → ℤ} :
    IsPatternCoeff P (z + v) (fun x => g (x - v)) ↔ IsPatternCoeff P z g := by
  refine and_congr ⟨fun h x hx => ?_, fun h x hx => h _ fun h' => hx (mem_siteCubeAt_add.2 h')⟩
    (and_congr ⟨fun h x => by simpa using h (x + v), fun h x => h _⟩ ?_)
  · simpa using h (x + v) fun h' => hx (by simpa using mem_siteCubeAt_add.1 h')
  · rw [sum_siteCubeAt_add g z v]

/-- **Covariance of the local lattices**, for ambient coefficients. -/
theorem mem_localLattice_shiftConfig_iff {ω : Config d} {z v : Site d} {m A : ℕ}
    {g : Site d → ℤ} :
    (fun x : cubeSites (shiftConfig v ω) z (m + 1) => g x) ∈
        localLattice (shiftConfig v ω) z m A ↔
      (fun x : cubeSites ω (z + v) (m + 1) => g (x - v)) ∈ localLattice ω (z + v) m A := by
  set e := cubeSitesShiftEquiv v z (m + 1) ω
  rw [← comap_localLattice_shiftConfig ω (e := e) (fun s => coe_cubeSitesShiftEquiv_apply s),
    AddSubgroup.mem_comap]
  have key : Function.ExtendByZero.hom ℤ e (fun x => g x) =
      fun x : cubeSites ω (z + v) (m + 1) => g (x - v) := by
    funext y
    change Function.extend e (fun x : cubeSites (shiftConfig v ω) z (m + 1) => g x) 0 y = _
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.injective.extend_apply, coe_cubeSitesShiftEquiv_apply, add_sub_cancel_right]
  rw [key]

/-- **Covariance of good choices.** -/
theorem isGoodChoice_shiftConfig_iff {ω : Config d} {z v : Site d} {g : Site d → ℤ} :
    IsGoodChoice P (shiftConfig v ω) z g ↔ IsGoodChoice P ω (z + v) (fun x => g (x - v)) := by
  refine and_congr ⟨fun h x hx => ?_, fun h x hx => ?_⟩ (and_congr ?_ ?_)
  · have := mem_infiniteCluster_shiftConfig.1 (h _ hx)
    rwa [sub_add_cancel] at this
  · exact mem_infiniteCluster_shiftConfig.2 (h _ (by simpa using hx))
  · rw [shiftConfig_shiftConfig]
  · exact not_congr mem_localLattice_shiftConfig_iff

variable {s₀ j : ℕ} {ω : Config d} {v start : Site d} {c : ℤ → Site d → ℤ}

/-- **Covariance of admissibility.** A list is admissible for the pattern with left endpoint
`start` in the shifted configuration `shiftConfig v ω` if and only if its translate by `v` is
admissible for the pattern with left endpoint `start + v` in `ω`. -/
theorem isAdmissibleList_shiftConfig_iff :
    IsAdmissibleList P s₀ (shiftConfig v ω) j start c ↔
      IsAdmissibleList P s₀ ω j (start + v) (translateList v c) := by
  refine forall₂_congr fun p _ => ?_
  rw [patternCentre_add, translateList_ne_zero_iff]
  exact and_congr isPatternCoeff_add_iff.symm
    (imp_congr_right fun _ => isGoodChoice_shiftConfig_iff)

theorem listPole_translateList (s₀ j : ℕ) (v : Site d) (c : ℤ → Site d → ℤ) :
    listPole P s₀ j (translateList v c) = fun x => listPole P s₀ j c (x - v) :=
  rfl

variable {β : Config d → (Site d → ℤ) → ℝ}

/-- The moment of a list sum is covariant, for admissible lists. -/
theorem moment_listPole_shiftConfig
    (hβ : ∀ f, IsNeutralPoleOn (shiftConfig v ω) f →
      β (shiftConfig v ω) f = β ω fun x => f (x - v))
    (hc : IsAdmissibleList P s₀ (shiftConfig v ω) j start c) :
    β (shiftConfig v ω) (listPole P s₀ j c) = β ω (listPole P s₀ j (translateList v c)) :=
  hβ _ hc.isNeutralPoleOn

/-- **Covariance of exceptional patterns.** If the moment is covariant for the neutral poles on
the infinite cluster of `shiftConfig v ω`, then the pattern with left endpoint `start` is
exceptional for `shiftConfig v ω` if and only if the pattern with left endpoint `start + v` is
exceptional for `ω`. -/
theorem isExceptionalPattern_shiftConfig_iff
    (hβ : ∀ f, IsNeutralPoleOn (shiftConfig v ω) f →
      β (shiftConfig v ω) f = β ω fun x => f (x - v)) :
    IsExceptionalPattern P β s₀ (shiftConfig v ω) j start ↔
      IsExceptionalPattern P β s₀ ω j (start + v) := by
  cases j with
  | zero =>
    simp only [IsExceptionalPattern]
    refine (exists_congr fun c => ?_).trans (surjective_translateList v).exists.symm
    rw [isAdmissibleList_shiftConfig_iff]
    refine and_congr_right fun hc => ?_
    rw [← isAdmissibleList_shiftConfig_iff] at hc
    rw [moment_listPole_shiftConfig hβ hc]
    simp only [translateList_ne_zero_iff]
  | succ j =>
    simp only [IsExceptionalPattern]
    refine (exists_congr fun c => ?_).trans (surjective_translateList v).exists.symm
    rw [isAdmissibleList_shiftConfig_iff]
    refine and_congr_right fun hc => ?_
    rw [← isAdmissibleList_shiftConfig_iff] at hc
    rw [moment_listPole_shiftConfig hβ hc, moment_listPole_shiftConfig hβ hc.left,
      moment_listPole_shiftConfig hβ hc.right]
    rfl

/-- **Stationarity of the marking.** If the moment is covariant for the neutral poles on the
infinite cluster of `shiftConfig v ω`, then `x` is marked for `shiftConfig v ω` if and only if
`x + v` is marked for `ω`. -/
theorem isMarkedSite_shiftConfig_iff
    (hβ : ∀ f, IsNeutralPoleOn (shiftConfig v ω) f →
      β (shiftConfig v ω) f = β ω fun x => f (x - v)) (x : Site d) :
    IsMarkedSite P β s₀ (shiftConfig v ω) x ↔ IsMarkedSite P β s₀ ω (x + v) := by
  constructor
  · rintro ⟨j, start, hex, p, hp, rfl⟩
    exact ⟨j, start + v, (isExceptionalPattern_shiftConfig_iff hβ).1 hex, p, hp,
      patternCentre_add start v p⟩
  · rintro ⟨j, start, hex, p, hp, hx⟩
    refine ⟨j, start - v, (isExceptionalPattern_shiftConfig_iff hβ).2 ?_, p, hp, ?_⟩
    · rwa [sub_add_cancel]
    · have h := patternCentre_add (P := P) (start - v) v p
      rw [sub_add_cancel, hx] at h
      exact add_right_cancel h.symm

end SandpileBall
