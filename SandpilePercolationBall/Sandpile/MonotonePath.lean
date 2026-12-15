import SandpilePercolationBall.LocalDensity.Recurrent

/-!
# Strictly monotone paths of harmonic functions

Let `f` be harmonic on a finite set `U`, that is, `laplacian ω f = 0` on `U`. At a vertex of `U`
with an open neighbor of strictly larger value there is an open neighbor of strictly smaller
value, and conversely. So from an open bond `(x, y)` with `f y < f x` one can follow strictly
smaller values from `y` and strictly larger values from `x` until the path leaves `U`. This gives
a simple path of open bonds through `(x, y)` along which `f` is strictly decreasing, with both
endpoints outside `U`, all other vertices in `U`, and at most `#U + 2` vertices
(`exists_strictAnti_path`).
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d} {G : Type*} [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G] {f : Site d → G} {U : Finset (Site d)}

/-- At a vertex where `Δ f ≥ 0`, an open neighbor with a strictly smaller value forces an open
neighbor with a strictly larger value. -/
theorem exists_openAdj_gt_of_laplacian_nonpos {x y : Site d} (hL : laplacian ω f x ≤ 0)
    (hxy : OpenAdj ω x y) (hlt : f y < f x) : ∃ z, OpenAdj ω x z ∧ f x < f z := by
  by_contra h
  push Not at h
  exact absurd hL (not_le.2 (laplacian_apply_pos h hxy hlt))

/-- At a vertex where `Δ f ≤ 0`, an open neighbor with a strictly larger value forces an open
neighbor with a strictly smaller value. -/
theorem exists_openAdj_lt_of_laplacian_nonneg {x y : Site d} (hL : 0 ≤ laplacian ω f x)
    (hxy : OpenAdj ω x y) (hlt : f x < f y) : ∃ z, OpenAdj ω x z ∧ f z < f x := by
  obtain ⟨z, hxz, h⟩ := exists_openAdj_gt_of_laplacian_nonpos (f := -f)
    (by rw [laplacian_neg, Pi.neg_apply]; exact neg_nonpos.2 hL) hxy (by simpa using hlt)
  exact ⟨z, hxz, by simpa using h⟩

/-- **Descending paths.** Let `Δ f ≤ 0` on a finite set `U`, and let the vertex `z` have an open
neighbor `y` with `f z < f y`. Then there is a path `q ++ [t]` of open bonds starting at `z`, along
which `f` is strictly decreasing, whose vertices in `q` lie in `U` and whose last vertex `t` lies
outside `U`. -/
theorem exists_descending_path (hU : ∀ u ∈ U, 0 ≤ laplacian ω f u) {y z : Site d}
    (hzy : OpenAdj ω z y) (hlt : f z < f y) :
    ∃ (r q : List (Site d)) (t : Site d), q ++ [t] = z :: r ∧ (∀ a ∈ q, a ∈ U) ∧ t ∉ U ∧
      (q ++ [t]).IsChain (OpenAdj ω) ∧ (q ++ [t]).IsChain (fun a b => f b < f a) := by
  obtain ⟨n, hn⟩ : ∃ n, #{u ∈ U | f u ≤ f z} = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing y z with
  | _ n ih =>
  by_cases hz : z ∈ U
  · obtain ⟨z', hzz', hlt'⟩ := exists_openAdj_lt_of_laplacian_nonneg (hU z hz) hzy hlt
    -- The number of vertices of `U` with value at most the current one decreases.
    have hcard : #{u ∈ U | f u ≤ f z'} < n := by
      rw [← hn]
      refine card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
      · rw [mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.trans hlt'.le⟩
      · exact absurd hlt' (not_lt.2 (mem_filter.1 (hsub (mem_filter.2 ⟨hz, le_rfl⟩))).2)
    obtain ⟨r, q, t, hqt, hqU, ht, hc₁, hc₂⟩ := ih _ hcard hzz'.symm hlt' rfl
    refine ⟨q ++ [t], z :: q, t, rfl, fun a ha => ?_, ht, ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      exacts [hz, hqU a ha]
    · rw [List.cons_append, hqt]
      exact List.isChain_cons_cons.2 ⟨hzz', hqt ▸ hc₁⟩
    · rw [List.cons_append, hqt]
      exact List.isChain_cons_cons.2 ⟨hlt', hqt ▸ hc₂⟩
  · exact ⟨[], [], z, rfl, by simp, hz, .singleton z, .singleton z⟩

/-- **Strictly monotone paths.** Let `f` be harmonic on a finite set `U`, and let `(x, y)` be an
open bond with `f y < f x`. Then there is a simple path `p` of open bonds that traverses `(x, y)`
and along which `f` is strictly decreasing, whose two endpoints lie outside `U` and whose other
vertices all lie in `U`. In particular `p` has at most `#U + 2` vertices. -/
theorem exists_strictAnti_path (hU : ∀ u ∈ U, laplacian ω f u = 0) {x y : Site d}
    (hxy : OpenAdj ω x y) (hlt : f y < f x) :
    ∃ p : List (Site d), (∃ p₁ p₂, p = p₁ ++ x :: y :: p₂) ∧ p.IsChain (OpenAdj ω) ∧
      p.IsChain (fun a b => f b < f a) ∧ p.Nodup ∧ p.length ≤ #U + 2 ∧
      ∃ (s t : Site d) (m : List (Site d)), p = s :: m ++ [t] ∧ s ∉ U ∧ t ∉ U ∧ ∀ a ∈ m, a ∈ U := by
  -- Uphill from `x`: a descending path of `-f`.
  obtain ⟨r₁, q₁, t₁, hq₁, hq₁U, ht₁, hc₁, hd₁⟩ := exists_descending_path (f := -f)
    (fun u hu => by rw [laplacian_neg, Pi.neg_apply, hU u hu, neg_zero]) hxy
    (by simpa using hlt)
  -- Downhill from `y`.
  obtain ⟨r₂, q₂, t₂, hq₂, hq₂U, ht₂, hc₂, hd₂⟩ :=
    exists_descending_path (fun u hu => (hU u hu).ge) hxy.symm hlt
  set p := (q₁ ++ [t₁]).reverse ++ (q₂ ++ [t₂]) with hp
  have hchain : ∀ R : Site d → Site d → Prop, (q₁ ++ [t₁]).IsChain (fun a b => R b a) →
      (q₂ ++ [t₂]).IsChain R → R x y → p.IsChain R := by
    intro R h₁ h₂ hR
    refine List.IsChain.append (List.isChain_reverse.2 h₁) h₂ ?_
    rw [hq₁, hq₂]
    simpa using hR
  have hdec : p.IsChain (fun a b => f b < f a) :=
    hchain _ (hd₁.imp fun a b h => by simpa using h) hd₂ hlt
  have hnodup : p.Nodup := by
    have : (p.map f).IsChain (· > ·) := (List.isChain_map f).2 hdec
    exact List.Nodup.of_map f (this.pairwise.imp fun hab => hab.ne')
  have hshape : p = t₁ :: (q₁.reverse ++ q₂) ++ [t₂] := by
    simp [hp, List.reverse_append, List.append_assoc]
  have hmU : ∀ a ∈ q₁.reverse ++ q₂, a ∈ U := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    exacts [hq₁U a (List.mem_reverse.1 ha), hq₂U a ha]
  refine ⟨p, ⟨r₁.reverse, r₂, ?_⟩, hchain _ (hc₁.imp fun a b h => h.symm) hc₂ hxy, hdec, hnodup,
    ?_, t₁, t₂, q₁.reverse ++ q₂, hshape, ht₁, ht₂, hmU⟩
  · simp [hp, hq₁, hq₂]
  · -- The vertices other than the endpoints are distinct vertices of `U`.
    have hm : (q₁.reverse ++ q₂).Nodup := by
      rw [hshape] at hnodup
      exact ((List.nodup_cons.1 (List.nodup_append.1 hnodup).1).2)
    have hcard : (q₁.reverse ++ q₂).length ≤ #U := by
      rw [← List.toFinset_card_of_nodup hm]
      exact card_le_card fun a ha => hmU a (List.mem_toFinset.1 ha)
    rw [hshape]
    simp only [List.length_append, List.length_cons, List.length_nil] at hcard ⊢
    omega

end SandpileBall
