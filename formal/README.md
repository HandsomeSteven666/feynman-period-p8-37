# Formal verification of P(8,37) in Lean 4

This directory contains the Lean 4 (`v4.34.1`) + Mathlib4 (`d13f23b723b8a846827a245b89c10fc7d3f11612`, aligned with `openai/math`) formalization project for [the eight-loop Feynman period P(8,37)](../paper.tex).

All modules in both `formal/P837Formal/` and `formal/oai/P837OAI/` have **zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms** (`#print axioms` strictly subsets of `[propext, Classical.choice, Quot.sound]`).

## 1. Main package: `formal/P837Formal/` (L1 + L2, Mathlib-only)

`lake build` status: **3,608 jobs, 0 errors, 0 warnings**.

| Layer | Modules | Manuscript section | Key theorems & content |
| :--- | :--- | :--- | :--- |
| L1 Graph & Matrix-Tree | `Graph.lean`, `GraphComplete.lean`, `GreedyForest.lean`, `MatrixTree/{Basic,CauchyBinet,Forest,Kirchhoff,OrientedIncMatrix,SpanningTreeMinor,Weighted}.lean` | Sec. 2, Sec. 2.1 | Weighted Kirchhoff Matrix-Tree & two-forest theorem; exact 9-vertex/16-edge graph `G`, degree sequence, triangle list, power-counting bound `induced_edge_bound_all`, spanning tree count `det_laplacianRed = 3785`. |
| L1/L2 Analysis & Sectors | `Analysis.lean`, `AnalysisReduction.lean` | Sec. 2.2, Sec. 3, Eq. `eq:int`, `eq:sum` | Lebesgue measure-theoretic convergence, positivity, Tonelli reduction, and exact 3-sector integral decomposition `P837_eq_sum_three_sectors`. |
| L1/L2 Network Reduction | `Network.lean`, `NetworkGraphs.lean`, `NetworkStar.lean`, `NetworkSource.lean`, `NetworkComplete.lean` | Sec. 2.2, Lem. 3.1, Sec. 4 | Star-mesh / trivalent factorization (`eq:star`), concrete graph reductions `G → N → K → N₀`, two-terminal voltage formulas and positivity. |
| L1 Algebra & Quartic | `Reduction.lean`, `Quartic.lean`, `QuarticComplete.lean`, `Jacobian.lean` | Sec. 4–5, App. A, Lem. 6.1 | `triangle_jacobian_det`, `D4_scaling`, `Pstar_eleven_terms` (exact `X Y^2 w^2` term relative to `arXiv:1301.3056v1` Eq. (98)), `quartic_eq_Pstar`, `singular_locus_complete` (six points, nine blow-ups), `propNormalSign_values` (`+1, -1, -1`). |
| L2 15D/13D Normal-Form Integral | `NormalForm.lean`, `NormalFormJac.lean`, `NormalFormHelpers.lean`, `NormalFormMap.lean`, `NormalFormInv.lean`, `NormalFormDeriv.lean`, `NormalFormIntegral.lean` | Prop. `prop:normal`, Eq. `eq:three` | Factored 16-step rational diffeomorphism `normalCoordMap i` with explicit inverse `normalCoordInv i`, left-inverse & injectivity (`normalCoordInv_leftInv`, `normalCoordMap_injOn`), exact 13D Fréchet Jacobian determinant (`normalCoordMap_hasFDerivAt_abs_det`), and headline theorems `normalOpenDomain_eq_invDomain`, `normalIntegrand_integrable`, `sectorIntegral_eq_normalIntegral`, `normalIntegral_pos`, **`P837_eq_sum_normalIntegrals`**. |

## 2. Companion package: `formal/oai/P837OAI/` (L3/L4 bridge via `openai/math`)

Kept separate from `formal/` so `P837Formal` stays Mathlib-only. Uses only **already-built** modules from `/home/antigravity/deps/oai-bench` (`0` unbuilt dependencies triggered).

`lake build` status: **5,168 jobs, 0 errors, 0 warnings**.

| Module | Manuscript section | Key theorems & content |
| :--- | :--- | :--- |
| `P837OAI/MZVBridge.lean` | Sec. 1, Sec. 9 | Bridges `paper.tex` MZV field/algebra definitions to `openai/math`'s `MixedTate.mzvField`. |
| `P837OAI/Transcendence.lean` | Sec. 9 | `RelativePeriod1311`, `TheoremAData`, `L_character_eq`, `lemma_point_torus`, `lemma_point_tangent` (`eq:tangent`), and `theorem_B_from_theorem_A`. |
| `P837OAI/HodgeLift.lean` | Sec. 6–7 | `mhs_lift_of_inj_on_F` (abstract `lem:lift`), `mhs_lift_of_inj` (localization/residue lifting), `kunneth_bidegree_13_11` (`eq:absolute`: `(1,1)^{⊗10} ⊗ (3,1) = (13,11)`), `cell_pull_mhs_isHom`, `cell_lift_bidegree_13_11`, `SectorCompactRealization`, and `theoremA_of_sector_realizations` (discharging `sum_periods` via `P837_eq_sum_normalIntegrals`). |
| `P837OAI/Main.lean` | Thm. A → Thm. B | Unconditionally discharges `[FreeLine]` via `Curves.Bipartite.assemblyStepFreeLine` (`0` unbuilt deps in `oai-bench`), proving `theorem_B_from_theorem_A_uncond_freeline` and `theorem_B_from_sector_realizations`. |

## 3. Exact remaining boundary to fully unconditional Theorem A + B

To remain strictly honest with zero `sorry`s and zero custom axioms, the following two components remain as explicit typed hypotheses on `theorem_B_from_sector_realizations`:

1. **Upstream `openai/math` build closure**: Discharging `[HComparisonTheorem]` (`Proofs.GeometricPeriodFields`: 1,663 unbuilt modules), `PathConjugates` (`Proofs.CommonPeriodFields`: 1,761 unbuilt modules), and `[FrameMixed]` (1 unbuilt module). On a 15 GiB / 4-vCPU host without prebuilt `openai/math` `.olean` releases, serial builds of single modules such as `Geo.Deligne.MixedLog` (>19.5 min, >10.85 GiB RSS) and `Deep.Absolute.PPModel` (>240s, ~8.5 GiB RSS) and 4M-heartbeat modules require a larger-RAM / multi-hour build machine.
2. **Concrete geometric instantiations `SectorCompactRealization i` (`i : Fin 3`)**: Constructing the 9-point blow-up of `{T=0} ⊂ ℙ³` as a Lean `SchFT ℚ` scheme (`lem:resolve`), verifying its `(3,1)` residue class (`prop:quarticclass`), and formalizing principalization + `C¹` semialgebraic triangulation (`lem:compact`) linking `MeasureTheory.integral` on `normalOpenDomain i` to `Form.relIntegralClass`.

## Build & verify

```bash
# L1 + L2 (Mathlib-only)
cd formal
lake exe cache get   # first time only, fetches prebuilt Mathlib4 v4.34.1 oleans
GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1 lake build

# Verify axioms on headline L2 theorems
GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1 lake env lean --stdin <<'EOF'
import P837Formal
#print axioms P837Formal.NormalFormIntegral.normalOpenDomain_eq_invDomain
#print axioms P837Formal.NormalFormIntegral.normalIntegrand_integrable
#print axioms P837Formal.NormalFormIntegral.sectorIntegral_eq_normalIntegral
#print axioms P837Formal.NormalFormIntegral.normalIntegral_pos
#print axioms P837Formal.NormalFormIntegral.P837_eq_sum_normalIntegrals
EOF

# Companion L3/L4 bridge (requires prebuilt oai-bench at /home/antigravity/deps/oai-bench)
cd oai
GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1 lake build
GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1 lake env lean --stdin <<'EOF'
import P837OAI
#print axioms P837OAI.HodgeLift.mhs_lift_of_inj_on_F
#print axioms P837OAI.HodgeLift.mhs_lift_of_inj
#print axioms P837OAI.HodgeLift.kunneth_bidegree_13_11
#print axioms P837OAI.HodgeLift.cell_lift_bidegree_13_11
#print axioms P837OAI.HodgeLift.theoremA_of_sector_realizations
#print axioms P837OAI.Main.theorem_B_from_theorem_A_uncond_freeline
#print axioms P837OAI.Main.theorem_B_from_sector_realizations
EOF
```

Forbidden-token scan and baseline Python checks from the repository root:

```bash
rg -n "\b(sorry|admit|axiom|native_decide)\b" formal/P837Formal/ formal/oai/P837OAI/
python3 verify.py
python3 check_jacobian.py
```
