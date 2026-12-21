# Formal verification of P(8,37) in Lean 4

This directory contains the Lean 4 (`v4.37.1`) + Mathlib4 (`v4.37.1`) formalization project for [the eight-loop Feynman period P(8,37)](../paper.tex).

## Scope — Phase 1 (L1: finite combinatorics & explicit algebra)

Phase 1 proves the finite combinatorial, algebraic, rational-reduction, orientation-sign, and quartic-singularity statements from the manuscript **with zero `sorry`s, zero `native_decide`, and zero custom axioms**:

| Module | Manuscript section | Key theorems |
| :--- | :--- | :--- |
| `P837Formal/Graph.lean` | Sec. 2, Sec. 2.1 | Exact 9-vertex/16-edge graph `G`, simplicity, degree sequence (`deg_values`), complete triangle list (`triangles_complete`), no degree-3 triangle, induced-edge power-counting bound `e(W) ≤ 2|W| - 3` for all `2 ≤ |W| ≤ 8` (`induced_edge_bound_all`, kernel-verified over all 512 subsets), `proper_full_bound`, incidence match (`laplacianRed_matches_edges`), and spanning tree count `det(L_G_red) = 3785` via an explicit `LU` certificate (`det_laplacianRed`). |
| `P837Formal/Network.lean` | Sec. 2.2, Lem. 3.1, Sec. 3.1 | `trivalent_factorization` (`eq:star`), `recover_two_forest`, `star_from_conductances`, `inversion_sum_pairs`, `sector_denom`, endpoint checks, three forms of `R_i` (`sectorBound_eq_forests`), explicit left/right inverses for `B_*` and `y_0`, `sector_bounds` (`0 < t_0 < 1`, `1 < τ < R_i`), `sector_jacobian_identity`, and `sector_jacobian_poly`. |
| `P837Formal/Reduction.lean` | Sec. 4, Sec. 5 | `bracket_pairs` (`eq:pairs`), `bracket_dlog_num`, `bracket_inv_iff`, `cut_edge34_brackets`, `cut_edge34_f4_det`, `vertex2_bracket` / `vertex2_bracket_uv` (`eq:five`), `triangle_K_eq_inv_U`, `triangle_inverse`, exact `4×4` `triangle_jacobian_det` (`-1/(U^3 p^2)`), `vertex6_schur_and_cramer`, `threeport_table`, `eq_HI`, `bracket_HI_eq_D4`, `polyD4_expanded_29`, `D4_scaling`, `D4_scaling_jac`, `bracket_LE1_eq_Pstar`, `Pstar_eleven_terms` (exact `X Y^2 w^2` term relative to `arXiv:1301.3056v1` Eq. (98)), `quartic_eq_Pstar` (`J = (1+w) P_*`), and `final_change_jac` (`-(1+w)`). |
| `P837Formal/Quartic.lean` | App. A, Lem. 6.1 | `T_euler`, discriminant factorizations (`disc_factor`, `polyQ_diff`, `polyQ_disc_c`, `polyQ_complete_square_c`, `polyQ_at_one`, `polyQt_at_neg_one`), **`singular_locus_complete`** (complete classification of the singular locus of `{T=0} ⊂ ℙ³_ℂ` into the six points), all six local charts (`chart_row1`..`6`), all five strict transforms (`blowup_row1`..`4`, `blowup_row6`), exact Hessian determinants (`-2, 2, 2, 2` for rows 3–6), and `blowup_volume_jac` (`r^2`). |
| `P837Formal/Jacobian.lean` | Prop. 5.1 | `propNormalSign_values` (sectors 2, 3, 4 carry orientation signs `+1, -1, -1`), `triangle_and_delta_sign`, `sector_to_five_cancellation`, and `network_to_quartic_cancellation`. |

### Not yet formalized (future phases)
- **L2 (Analysis & convergence)**: Lebesgue measure-theoretic convergence, positivity, and change-of-variables for `eq:int` and `eq:sum`.
- **L3 (Theorem A — Hodge theory & relative cohomology)**: Włodarczyk principalization, K3 residue class, Ohmoto–Shiota `C^1`-triangulation, Brown–Dupont `F^n` injectivity, Brown's `X_G^{op}` comparison. Should be isolated behind explicitly typed interfaces with bibliography references.
- **L4 (Theorem B — Transcendence)**: Final minimal-polynomial / chain-rule contradiction assuming Lemma `lem:point` (OpenAI's *Effective Zilber–Pink for mixed Shimura varieties*, Dec 11, 2026 edition, Theorem 7.6(ii)) and Goncharov–Manin's Tate structure on MZVs.

## Build & verify

```bash
cd formal
lake exe cache get   # first time only, fetches prebuilt Mathlib4 v4.37.1 oleans
lake build
```

You can verify that key theorems use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake env lean --stdin <<'EOF'
import P837Formal
#print axioms P837Formal.Graph.induced_edge_bound_all
#print axioms P837Formal.Graph.det_laplacianRed
#print axioms P837Formal.Reduction.triangle_jacobian_det
#print axioms P837Formal.Reduction.Pstar_eleven_terms
#print axioms P837Formal.Reduction.quartic_eq_Pstar
#print axioms P837Formal.Quartic.singular_locus_complete
#print axioms P837Formal.Jacobian.propNormalSign_values
EOF
```

The baseline Python checks in the repository root remain unchanged:

```bash
python3 verify.py
python3 check_jacobian.py
```
