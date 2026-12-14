import SandpilePercolationBall.Percolation.Laplacian

/-!
# The graph Laplacian commutes with additive maps

For a function `h` with values in an additive group and an additive map `φ`, the Laplacian of
`φ ∘ h` is `φ` applied to the Laplacian of `h`. This covers coordinates of vector-valued
functions, inner products with a fixed vector, casts and quotient maps.
-/

namespace SandpileBall

variable {d : ℕ}

/-- The graph Laplacian commutes with additive maps. -/
theorem map_laplacian {G H F : Type*} [AddCommGroup G] [AddCommGroup H] [FunLike F G H]
    [AddMonoidHomClass F G H] (φ : F) (ω : Config d) (h : Site d → G) (x : Site d) :
    φ (laplacian ω h x) = laplacian ω (fun y => φ (h y)) x := by
  unfold laplacian
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add]
  congr 1 <;> split_ifs <;> simp

end SandpileBall
