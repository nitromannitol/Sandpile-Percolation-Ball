import SandpilePercolationBall.Combinatorics.ThinExtension
import SandpilePercolationBall.Combinatorics.ThinExtensionReal

/-!
# Cutting off thin extensions: growth

Let `d ≥ 2`, let `w` vanish outside a finite set `S` of sites of the infinite cluster, and let `x`
be a nonzero tile of `w` such that `L w` vanishes on the tiles of the index cube `Q_{r₀}(x)`
(`x` is far from the allowed poles). Write `W_r` for the number of nonzero tiles joined to `x`
by chains of nonzero tiles with gaps at most two inside `Q_r(x)`.

Suppose the first line of (perim) holds at a root `ρ`, with constant `C₁ > 0`, threshold
`n ≤ 2 (r₁ + 1)` and range factor `C_* ≥ 0` such that `x` lies within sup distance
`2 C_* (r₁ + 1)` of `ρ`. For every radius `r₁ ≤ r ≤ r₀` the one-radius inequality
`2d W_r^(1 - 1/d) ≤ C₁ 3^d (W_r - W_{r-2})` gives
`W_r^(1/d) - W_{r-2}^(1/d) ≥ c₀ = 2 / (C₁ 3^d)` (`rpow_card_chainComponent_add_le`).
Telescoping over the radii `r₁, r₁ + 2, …` gives `W_{r₀} ≥ (k c₀)^d` whenever
`r₁ - 2 + 2k ≤ r₀` (`pow_le_card_chainComponent`); using the last half of the radii up to `r₀`
this is `W_{r₀} ≥ c r₀^d`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d} {l : ℕ} {w : Site d → ℝ} {S : Finset (Site d)} {x : Site d}

/-- **Thin extensions grow, one step.** Under the hypotheses of the growth argument, for every
radius `r₁ ≤ r ≤ r₀`, `W_{r-2}^(1/d) + 2 / (C₁ 3^d) ≤ W_r^(1/d)`. -/
theorem rpow_card_chainComponent_add_le (hd : 2 ≤ d)
    (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω) (hS : ∀ y ∉ S, w y = 0)
    (hx : x ∈ nonzeroTiles l w S) {r₁ r₀ : ℕ} (h2 : 2 ≤ r₁)
    (hfree : ∀ y, tileIndex l y ∈ boxFinsetAt x r₀ → laplacian ω w y = 0)
    {ρ : Site d} {n : ℕ} {C₁ Cstar : ℝ} (hP : PerimLineOne ω l ρ n C₁ Cstar) (hC₁ : 0 < C₁)
    (hCstar : 0 ≤ Cstar) (hn : n ≤ 2 * (r₁ + 1))
    (hρ : ∀ i, ((|x i - ρ i| : ℤ) : ℝ) ≤ Cstar * (2 * ((r₁ : ℝ) + 1))) {r : ℕ} (hr₁ : r₁ ≤ r)
    (hr₀ : r ≤ r₀) :
    (#(chainComponent l w S x (r - 2)) : ℝ) ^ (1 / (d : ℝ)) + 2 / (C₁ * 3 ^ d) ≤
      (#(chainComponent l w S x r) : ℝ) ^ (1 / (d : ℝ)) := by
  have hrr : (r₁ : ℝ) ≤ r := by exact_mod_cast hr₁
  have h := two_mul_rpow_card_chainComponent_le hd hSV hS hx (h2.trans hr₁)
    (fun y hy => hfree y (mem_boxFinsetAt.2 fun i =>
      (mem_boxFinsetAt.1 hy i).trans (by exact_mod_cast hr₀)))
    hP hC₁.le hCstar (hn.trans (by omega))
    (fun i => (hρ i).trans (mul_le_mul_of_nonneg_left (by linarith) hCstar))
  have hW1 : (1 : ℝ) ≤ #(chainComponent l w S x r) := by
    exact_mod_cast card_pos.2 ⟨x, self_mem_chainComponent hx⟩
  have hmono : (#(chainComponent l w S x (r - 2)) : ℝ) ≤ #(chainComponent l w S x r) := by
    exact_mod_cast card_le_card (chainComponent_mono (by omega))
  exact rpow_one_div_add_le_of_le_mul_sub (by omega) hW1 (Nat.cast_nonneg _) hmono
    (by positivity) h

/-- **Growth of thin extensions** (G5.1). Let `d ≥ 2`, let `w` vanish outside a finite set `S` of
sites of the infinite cluster, let `x` be a nonzero tile of `w`, `2 ≤ r₁`, and suppose `L w`
vanishes on the tiles of `Q_{r₀}(x)`. If the first line of (perim) holds at a root `ρ` with
constant `C₁ > 0`, threshold `n ≤ 2 (r₁ + 1)` and range factor `C_* ≥ 0` such that `x` lies within
sup distance `2 C_* (r₁ + 1)` of `ρ`, then for every `k` with `r₁ - 2 + 2k ≤ r₀` the number
`W_{r₀}` of nonzero tiles joined to `x` by chains with gaps at most two inside `Q_{r₀}(x)` is at
least `(2k / (C₁ 3^d))^d`. -/
theorem pow_le_card_chainComponent (hd : 2 ≤ d)
    (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω) (hS : ∀ y ∉ S, w y = 0)
    (hx : x ∈ nonzeroTiles l w S) {r₁ r₀ : ℕ} (h2 : 2 ≤ r₁)
    (hfree : ∀ y, tileIndex l y ∈ boxFinsetAt x r₀ → laplacian ω w y = 0)
    {ρ : Site d} {n : ℕ} {C₁ Cstar : ℝ} (hP : PerimLineOne ω l ρ n C₁ Cstar) (hC₁ : 0 < C₁)
    (hCstar : 0 ≤ Cstar) (hn : n ≤ 2 * (r₁ + 1))
    (hρ : ∀ i, ((|x i - ρ i| : ℤ) : ℝ) ≤ Cstar * (2 * ((r₁ : ℝ) + 1)))
    (k : ℕ) (hk : r₁ - 2 + 2 * k ≤ r₀) :
    ((k : ℝ) * (2 / (C₁ * 3 ^ d))) ^ d ≤ #(chainComponent l w S x r₀) := by
  have htel := nat_mul_le_rpow_of_forall_add_le (d := d)
    (W := fun r => (#(chainComponent l w S x r) : ℝ)) (fun _ => Nat.cast_nonneg _) h2
    (fun r hr₁ hr₀ => rpow_card_chainComponent_add_le hd hSV hS hx h2 hfree hP hC₁ hCstar hn hρ
      hr₁ hr₀) k hk
  calc ((k : ℝ) * (2 / (C₁ * 3 ^ d))) ^ d ≤ #(chainComponent l w S x (r₁ - 2 + 2 * k)) :=
        pow_le_of_le_rpow_one_div (by omega) (by positivity) (Nat.cast_nonneg _) htel
    _ ≤ #(chainComponent l w S x r₀) := by
        exact_mod_cast card_le_card (chainComponent_mono hk)

end SandpileBall
