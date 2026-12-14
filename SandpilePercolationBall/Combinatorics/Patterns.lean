import SandpilePercolationBall.Combinatorics.PatternsGap
import SandpilePercolationBall.Combinatorics.PatternsDef
import SandpilePercolationBall.Combinatorics.PatternsFit
import SandpilePercolationBall.Combinatorics.PatternsList
import SandpilePercolationBall.Combinatorics.PatternsHits
import SandpilePercolationBall.Combinatorics.PatternsEntropy
import SandpilePercolationBall.Combinatorics.PatternsListEntropy
import SandpilePercolationBall.Combinatorics.PatternsLabelled

/-!
# Recursive patterns, lists and their entropy

* `PatternsGap`: the gap factor `⌈exp (s ^ 0.9)⌉` and the size condition `IsLargeBase s₀ b₀`.
* `PatternsDef`: the patterns of size `2^j s₀` along an axis (`patternPositions`), their
  cardinality, the separation `b₀` of distinct positions, and the merge of two halves.
* `PatternsFit`: the diameters of the patterns at the scales `⌈exp (s₀ ^ 0.78)⌉`,
  `⌈exp (0.8 s ^ 0.9)⌉` and `⌈exp (1.5 s ^ 0.9)⌉`.
* `PatternsList`: the list parameters `listParams R s₀ = (s, N, D)` and the positions of a list
  of `N / s` copies with left endpoints `20 D` apart.
* `PatternsHits`: pigeonhole over the translates of a list.
* `PatternsEntropy`, `PatternsListEntropy`, `PatternsLabelled`: the number of labelled lists is
  at most `C R^{2d} exp (C₃ N)` with `C₃` depending only on `C / ζ`, `K` and `d`.
-/
