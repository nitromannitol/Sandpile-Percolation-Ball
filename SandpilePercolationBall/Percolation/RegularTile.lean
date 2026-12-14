import SandpilePercolationBall.Percolation.RegularTileTest
import SandpilePercolationBall.Percolation.RegularTileTail
import SandpilePercolationBall.Percolation.RegularTileProb
import SandpilePercolationBall.Percolation.RegularTileHarmonic
import SandpilePercolationBall.Percolation.RegularTileCompare
import SandpilePercolationBall.Percolation.RegularTileGreen
import SandpilePercolationBall.Percolation.RegularTileScale

/-!
# Regular tiles (Section 4.2)

Tile tests at the scales `s = 2^j l`, built on the pattern tests: the pattern of the
configuration in the cube `Q_{4 s^B}(c)` admits a good completion (with Green, connectivity and
density thresholds at most `s^μ` on `Q_{2 s^B}(c)`), also after any single deletion, and the
labels at the sizes `4 s^B` and `4 (2s)^B` agree on `Q_{2 s^B}(c)`. A tile is regular when all
its tests pass.

* `RegularTileTest`: the definitions, locality, measurability, and the true labels on regular
  tiles (consistency to infinity).
* `RegularTileTail`, `RegularTileProb`: the failure probability `C exp(-s^c / C)` of the tests and
  the sparse failure family of the tests on all tiles.
* `RegularTileHarmonic`, `RegularTileCompare`, `RegularTileGreen`: the transfer of the Green
  function asymptotics `(dg)` from the completions to the actual configuration, with thresholds
  `l^μ` on `Q_{l^B}(c)`.
* `RegularTileScale`: good scales (density and Green thresholds) for the actual configuration at
  the centers near the tile.
-/
