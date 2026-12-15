import SandpilePercolationBall.Sandpile.MonotonePath
import SandpilePercolationBall.Combinatorics.PathPieces
import SandpilePercolationBall.Percolation.Connectivity
import SandpilePercolationBall.Percolation.ErgodicMaximal

/-!
# Steps of large drop along a monotone path

Let `f` be harmonic on the cube `Q_N(c)`, and let `(a, a')` be an open bond with `a ∈ Q_N(c)` and
`f a' < f a`. As in Lemma 6.9(a), there is a simple path `p` of open bonds through `(a, a')`
along which `f` is strictly decreasing, whose endpoints lie outside `Q_N(c)` and whose other
sites lie in `Q_N(c)` (`exists_strictAnti_path`). All its sites lie in `Q_{N+1}(c)` and in the
open cluster of `a`. Suppose that the sites outside `Q_N(c)` are at distance at least `D` from
`a`, and that `Φ` reproduces the displacements between the sites of the open cluster of `a` in
`Q_{N+1}(c)` up to a relative error `1/4` and an additive error `E ≤ t/8`. Then
`exists_sublist_zip_tail_steps` gives at least `⌊D / (t + 1)⌋` distinct steps of `p` along which
`Φ` moves by at least `t / (2 (2t + 3)^d)`. Since `f` is strictly decreasing along `p`, a value of
`f` is taken at the first site of at most one of these steps, and at the second site of at most
one.

Also, along an open path inside `Q` between two sites where `f` takes different values, some open
bond with both endpoints in `Q` carries different values.
-/

namespace SandpileBall

namespace PerimConcrete

variable {d : ℕ}

/-- Every step of a list is a pair of consecutive entries. -/
private theorem exists_getElem_of_mem_zip_tail {p : List (Site d)} {e : Site d × Site d}
    (he : e ∈ p.zip p.tail) : ∃ (i : ℕ) (h : i + 1 < p.length), e = (p[i], p[i + 1]) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  rw [List.length_zip, List.length_tail] at hk
  exact ⟨k, by omega, by simp [List.getElem_zip, List.getElem_tail]⟩

/-- An open neighbor of a site of `Q_N(c)` lies in `Q_{N+1}(c)`. -/
private theorem mem_latticeCube_succ_of_openAdj {ω : Config d} {c x y : Site d} {N : ℕ}
    (h : OpenAdj ω x y) (hy : y ∈ latticeCube c N) : x ∈ latticeCube c (N + 1) := by
  refine fun i => ?_
  have h1 := abs_le.1 (abs_sub_le_one_of_openAdj h i)
  have h2 := abs_le.1 (hy i)
  rw [abs_le]
  push_cast
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The first site of an open path whose other sites, up to the last one, lie in `Q_N(c)`
lies in `Q_{N+1}(c)`. -/
private theorem mem_latticeCube_succ_of_isChain {ω : Config d} {c s t : Site d} {N : ℕ}
    {m : List (Site d)} (hm : m ≠ []) (hmQ : ∀ z ∈ m, z ∈ latticeCube c N)
    (hch : (s :: m ++ [t]).IsChain (OpenAdj ω)) : s ∈ latticeCube c (N + 1) := by
  obtain ⟨y, m', rfl⟩ := List.exists_cons_of_ne_nil hm
  have h := (List.isChain_cons_cons.1 hch).1
  exact mem_latticeCube_succ_of_openAdj h (hmQ y (by simp))

/-- Let `f` be harmonic on `Q_N(c)` and decrease across the open bond `(a, a')`. Then there are
at least `⌊D / (t + 1)⌋` distinct steps of a monotone path through it, along which `Φ` moves by at
least `t / (2 (2t + 3)^d)`. -/
theorem exists_steps_of_harmonic {ω : Config d} {f : Site d → ℝ} {c : Site d} {N : ℕ}
    (hU : ∀ z ∈ siteCubeAt c N, laplacian ω f z = 0) {a a' : Site d}
    (ha : a ∈ latticeCube c N) (haa' : OpenAdj ω a a') (hlt : f a' < f a) {D : ℝ}
    (hD : ∀ z, z ∉ latticeCube c N → D ≤ ‖toEuclidean z - toEuclidean a‖)
    {Φ : Site d → Space d} {E t : ℝ} (ht : 0 < t) (hE : E ≤ t / 8)
    (hΦ : ∀ x y, (openGraph ω).Reachable a x → (openGraph ω).Reachable a y →
      x ∈ latticeCube c (N + 1) → y ∈ latticeCube c (N + 1) →
      ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤
        1 / 4 * ‖toEuclidean y - toEuclidean x‖ + E) :
    ∃ L : List (Site d × Site d), ⌊D / (t + 1)⌋₊ ≤ L.length ∧ L.Nodup ∧
      (∀ s ∈ L, ∀ s' ∈ L, f s.1 = f s'.1 → s = s') ∧
      (∀ s ∈ L, ∀ s' ∈ L, f s.2 = f s'.2 → s = s') ∧
      ∀ s ∈ L, OpenAdj ω s.1 s.2 ∧ f s.2 < f s.1 ∧ (openGraph ω).Reachable a s.1 ∧
        (openGraph ω).Reachable a s.2 ∧ s.1 ∈ latticeCube c (N + 1) ∧
        s.2 ∈ latticeCube c (N + 1) ∧ t / (2 * (2 * t + 3) ^ d) ≤ ‖Φ s.1 - Φ s.2‖ := by
  obtain ⟨p, ⟨p₁, p₂, hp⟩, hch, hdec, hnd, -, s, t, m, hpst, hs, ht', hm⟩ :=
    exists_strictAnti_path (U := siteCubeAt c N) hU haa' hlt
  have hap : a ∈ p := by rw [hp]; simp
  have htp : t ∈ p := by rw [hpst]; simp
  have hmQ : ∀ z ∈ m, z ∈ latticeCube c N := fun z hz => mem_siteCubeAt.1 (hm z hz)
  have hmne : m ≠ [] := by
    rintro rfl
    have hap' := hap
    rw [hpst] at hap'
    have ha' : a ∈ siteCubeAt c N := mem_siteCubeAt.2 ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hap'
    rcases hap' with rfl | rfl
    · exact hs ha'
    · exact ht' ha'
  have hQ : ∀ z ∈ p, z ∈ latticeCube c (N + 1) := by
    intro z hz
    have hz' := hz
    rw [hpst] at hz'
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hz'
    rcases hz' with rfl | hzm | rfl
    · rw [hpst] at hch
      exact mem_latticeCube_succ_of_isChain hmne hmQ hch
    · exact fun i => (hmQ z hzm i).trans (by simp)
    · have hrev : (z :: m.reverse ++ [s]).IsChain (OpenAdj ω) := by
        have h1 : p.reverse = z :: m.reverse ++ [s] := by rw [hpst]; simp
        rw [← h1]
        exact List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)
      exact mem_latticeCube_succ_of_isChain (by simpa using hmne)
        (fun y hy => hmQ y (List.mem_reverse.1 hy)) hrev
  have : IsTrans (Site d) fun x y => (openGraph ω).Reachable x y := ⟨fun _ _ _ => .trans⟩
  have : Std.Symm fun x y : Site d => (openGraph ω).Reachable x y := ⟨fun _ _ => .symm⟩
  have : Std.Symm fun x y : Site d => f x ≠ f y := ⟨fun _ _ h => h.symm⟩
  have hpw : p.Pairwise fun x y => (openGraph ω).Reachable x y :=
    (hch.imp fun _ _ h => (show (openGraph ω).Adj _ _ from h).reachable).pairwise
  have hR : ∀ z ∈ p, (openGraph ω).Reachable a z := by
    intro z hz
    by_cases h : a = z
    · rw [← h]
    · exact hpw.forall hap hz h
  have hinj : ∀ x ∈ p, ∀ y ∈ p, f x = f y → x = y := by
    have hpf : p.Pairwise fun x y => f x ≠ f y :=
      hdec.pairwise.imp fun h => ne_of_gt h
    intro x hx y hy h
    by_contra hne
    exact hpf.forall hx hy hne h
  have hDt : D ≤ ‖toEuclidean t - toEuclidean a‖ := hD t fun h => ht' (mem_siteCubeAt.2 h)
  obtain ⟨L, hlen, hsub, hLnd, hLΦ⟩ := exists_sublist_zip_tail_steps (Φ := Φ) (ε := 1 / 4) hnd
    (isChain_norm_sub_le_one_of_openAdj hch) ht le_rfl hE
    (fun x hx y hy => hΦ x y (hR x hx) (hR y hy) (hQ x hx) (hQ y hy)) hap htp hDt
  refine ⟨L, hlen, hLnd, ?_, ?_, ?_⟩
  · intro e he e' he' h
    obtain ⟨i, hi, rfl⟩ := exists_getElem_of_mem_zip_tail (hsub.subset he)
    obtain ⟨j, hj, rfl⟩ := exists_getElem_of_mem_zip_tail (hsub.subset he')
    have := hinj _ (List.getElem_mem _) _ (List.getElem_mem _) h
    rw [hnd.getElem_inj_iff] at this
    subst this
    rfl
  · intro e he e' he' h
    obtain ⟨i, hi, rfl⟩ := exists_getElem_of_mem_zip_tail (hsub.subset he)
    obtain ⟨j, hj, rfl⟩ := exists_getElem_of_mem_zip_tail (hsub.subset he')
    have := hinj _ (List.getElem_mem _) _ (List.getElem_mem _) h
    rw [hnd.getElem_inj_iff] at this
    obtain rfl : i = j := by omega
    rfl
  · intro e he
    have hΦe := hLΦ e he
    obtain ⟨i, hi, rfl⟩ := exists_getElem_of_mem_zip_tail (hsub.subset he)
    exact ⟨List.isChain_iff_getElem.1 hch i hi, List.isChain_iff_getElem.1 hdec i hi,
      hR _ (List.getElem_mem _), hR _ (List.getElem_mem _), hQ _ (List.getElem_mem _),
      hQ _ (List.getElem_mem _), hΦe⟩

/-- Along an open path inside `Q` between sites with different values of `f`, some open bond
inside `Q` carries different values. -/
theorem exists_openAdj_ne_of_reachable {ω : Config d} {Q : Set (Site d)} {f : Site d → ℝ}
    {x y : Site d} (h : (openGraphIn ω Q).Reachable x y) (hne : f x ≠ f y) :
    ∃ a a', OpenAdj ω a a' ∧ a ∈ Q ∧ a' ∈ Q ∧ (openGraph ω).Reachable x a ∧ f a ≠ f a' := by
  suffices H : ∀ {x y : Site d} (w : (openGraphIn ω Q).Walk x y), f x ≠ f y →
      ∃ a a', OpenAdj ω a a' ∧ a ∈ Q ∧ a' ∈ Q ∧ (openGraph ω).Reachable x a ∧ f a ≠ f a' from
    H h.some hne
  intro x y w
  induction w with
  | nil => exact fun h => absurd rfl h
  | @cons u v z hadj _ ih =>
    intro hne
    by_cases hf : f u = f v
    · obtain ⟨a, a', h₁, h₂, h₃, h₄, h₅⟩ := ih (by rwa [hf] at hne)
      exact ⟨a, a', h₁, h₂, h₃,
        (show (openGraph ω).Adj u v from hadj.1).reachable.trans h₄, h₅⟩
    · exact ⟨u, v, hadj.1, hadj.2.1, hadj.2.2, .refl _, hf⟩

end PerimConcrete

end SandpileBall
