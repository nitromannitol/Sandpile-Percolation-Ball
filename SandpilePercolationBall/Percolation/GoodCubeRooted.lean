import PercolationClusterHomogenization.External.WellConnected

/-!
# Rooted cubes in the encoding of Lattice-Probability

The good cube estimate is proved from results of the vendored formalizations, which use their own
encoding of bond percolation on `ℤ^d` (`LatticeProb.Percolation.Configuration`,
`LatticeProb.Percolation.latticeBondLaw`). Both the estimate for `d ≥ 3` and the one for `d = 2`
produce, in that encoding, a cube with a *root*: a site of the cube whose cluster of open bonds
inside the cube meets all `2d` faces, and to which every site joined inside the cube to a site at
coordinate distance more than `a` is joined (`IsRootedCubeLP`). A rooted cube with `10 d a < N` is
pre-good in the sense of Dario and Gu (`isPreGoodCube_of_root_of_lt_abs`), once the encodings are
identified.
-/

namespace SandpileBall

open LatticeProb.Percolation Rigidity.External

/-- The cube `z + [-N, N]^d` is *rooted at displacement `a`* in the configuration `ω` of
Lattice-Probability: some site `c` of the cube is joined, by open bonds inside the cube, to a site
of each of its `2d` faces, and to every site `x` of the cube that is joined inside the cube to a
site `y` with `|x k - y k| > a` for some coordinate `k`. -/
def IsRootedCubeLP {d : ℕ} (ω : Configuration d) (z : Vertex d) (N : ℕ) (a : ℤ) : Prop :=
  ∃ c ∈ cubeAt z N,
    (∀ i, ∃ y ∈ cubeAt z N, (openIn ω (cubeAt z N)).Reachable c y ∧ y i = z i - N) ∧
    (∀ i, ∃ y ∈ cubeAt z N, (openIn ω (cubeAt z N)).Reachable c y ∧ y i = z i + N) ∧
    ∀ x ∈ cubeAt z N, ∀ y, (openIn ω (cubeAt z N)).Reachable x y →
      ∀ k, a < |x k - y k| → (openIn ω (cubeAt z N)).Reachable c x

end SandpileBall
