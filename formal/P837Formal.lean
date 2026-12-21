import P837Formal.Graph
import P837Formal.MatrixTree.Weighted
import P837Formal.MatrixTree.Forest
import P837Formal.GraphComplete
import P837Formal.GreedyForest
import P837Formal.Analysis
import P837Formal.Network
import P837Formal.Reduction
import P837Formal.Quartic
import P837Formal.QuarticComplete
import P837Formal.Jacobian

/-!
# Formal verification project for the eight-loop Feynman period P(8,37)

End-to-end formalization of `paper.tex` on Lean `v4.34.1`:
- L1 finite combinatorics, Kirchhoff Matrix-Tree theorem, exact rational/polynomial algebra,
  symbolic change-of-variables identities, and quartic singularity resolution.
- L2 real analysis & Lebesgue integrals (in progress).
- L3/L4 Hodge realization and transcendence via `openai/math` (in progress).
-/
