import P837OAI.HodgeLift
import P837OAI.OAIAssembly
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts

/-!
# End-to-End Transcendence Assembly (`paper.tex` Theorem B)

Unifies the verified L1+L2 formalization (`P837Formal.NormalFormIntegral.P837_eq_sum_normalIntegrals`)
with `P837OAI.OAIAssembly` (unconditional `FrameMixed`, `FreeLine`, `PathConjugates`, etc.),
the Hodge-theoretic lifting bridge (`P837OAI.HodgeLift`), and the parametric
transcendence theorem (`P837OAI.Transcendence.theorem_B_from_theorem_A`).
-/

noncomputable section

namespace P837OAI.Main

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate
open P837Formal.Analysis
open P837OAI.Transcendence
open P837OAI.HodgeLift

/-- Theorem B from `TheoremAData`, discharging `[FreeLine]` unconditionally via
`Curves.Bipartite.assemblyStepFreeLine`. -/
theorem theorem_B_from_theorem_A_uncond_freeline
    [HComparisonTheorem] (hp : PathConjugates) (hA : TheoremAData) :
    Transcendental MZVBridge.mzvFieldPaper (P837 : ℂ) ∧
    (P837 : ℂ) ∉ MZVBridge.mzvAlgebraPaper := by
  let : FreeLine := Curves.Bipartite.assemblyStepFreeLine
  exact theorem_B_from_theorem_A hp hA

/-- Theorem B from `TheoremAData`, discharging `[FreeLine]` and `PathConjugates`
unconditionally via `P837OAI.OAIAssembly` (modulo only `[HComparisonTheorem]`). -/
theorem theorem_B_from_theorem_A_uncond
    [HComparisonTheorem] (hA : TheoremAData) :
    Transcendental MZVBridge.mzvFieldPaper (P837 : ℂ) ∧
    (P837 : ℂ) ∉ MZVBridge.mzvAlgebraPaper :=
  theorem_B_from_theorem_A_uncond_freeline OAIAssembly.pathConjugates hA

/-- Theorem B from the three compactified normal-form sector realizations, combining
`P837_eq_sum_normalIntegrals`, `lem:lift`, `FreeLine`, and `theorem_B_from_theorem_A`. -/
theorem theorem_B_from_sector_realizations
    [HComparisonTheorem] [FrameMixed]
    (hp : PathConjugates) (S : ∀ i : Fin 3, SectorCompactRealization i) :
    Transcendental MZVBridge.mzvFieldPaper (P837 : ℂ) ∧
    (P837 : ℂ) ∉ MZVBridge.mzvAlgebraPaper :=
  theorem_B_from_theorem_A_uncond_freeline hp (theoremA_of_sector_realizations S)

/-- Theorem B from the three compactified normal-form sector realizations, discharging
`[FrameMixed]`, `[FreeLine]`, and `PathConjugates` unconditionally via `P837OAI.OAIAssembly`
(modulo only `[HComparisonTheorem]`). -/
theorem theorem_B_from_sector_realizations_uncond
    [HComparisonTheorem]
    (S : ∀ i : Fin 3, SectorCompactRealization i) :
    Transcendental MZVBridge.mzvFieldPaper (P837 : ℂ) ∧
    (P837 : ℂ) ∉ MZVBridge.mzvAlgebraPaper := by
  let : FrameMixed := OAIAssembly.frameMixed
  exact theorem_B_from_sector_realizations OAIAssembly.pathConjugates S

end P837OAI.Main
