import P837Formal.Graph
import P837Formal.MatrixTree.Weighted
import P837Formal.MatrixTree.Forest
import P837Formal.GraphComplete
import P837Formal.GreedyForest
import P837Formal.Analysis
import P837Formal.AnalysisReduction
import P837Formal.Network
import P837Formal.NetworkGraphs
import P837Formal.NetworkStar
import P837Formal.NetworkSource
import P837Formal.NetworkComplete
import P837Formal.Reduction
import P837Formal.Quartic
import P837Formal.QuarticComplete
import P837Formal.Jacobian
import P837Formal.NormalForm
import P837Formal.NormalFormJac
import P837Formal.NormalFormHelpers
import P837Formal.NormalFormMap
import P837Formal.NormalFormInv
import P837Formal.NormalFormDeriv
import P837Formal.NormalFormIntegral

/-!
# Formal verification project for the eight-loop Feynman period P(8,37)

End-to-end formalization of `paper.tex` on Lean `v4.34.1`:
- L1 finite combinatorics, Kirchhoff Matrix-Tree theorem, exact rational/polynomial algebra,
  symbolic change-of-variables identities, and quartic singularity resolution.
- L2 real analysis, concrete graph network reductions (`G → N → K → N₀`), exact 3-sector
  Lebesgue integral decomposition (`eq:sum`), and exact 15D Jacobian/birationality (`prop:normal`).
- L3/L4 Hodge realization and transcendence via `openai/math` (in companion package `formal/oai/`).
-/
