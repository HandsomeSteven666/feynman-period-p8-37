import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The Brown–Schnetz graph G, power counting, and spanning tree count (Section 2)

Formalizes Section 2 and Section 2.1 of `paper.tex`:
- Exact 9-vertex, 16-edge graph `G` (`Fin 9`, `Fin 16`)
- Simplicity (no self-loops, all 16 undirected edges distinct)
- Exact vertex degrees (`1,2,6,8` have degree 3; `3,4,5,7,9` have degree 4)
- Exact triangle classification: the only triangles are `{1,3,4}` and `{5,8,9}`
- Induced-edge bound `e(W) ≤ 2|W| - 3` for all vertex subsets `W` with `2 ≤ |W| ≤ 8`
  (implies `|S| > 2 h(S)` for every proper nonempty edge subset `S ⊂neq E(G)`, Eq. `eq:strict`)
- Exact spanning tree count `det(L_G_red) = 3785` via an explicit `LU` certificate
  over `ℚ` (zero `native_decide`, zero extra axioms).
-/

namespace P837Formal.Graph

/-- The 16 undirected edges of the decompleted Brown–Schnetz graph `G`,
0-indexed (`0 ↦ 1, ..., 8 ↦ 9`), matching `paper.tex` Section 2:
`34 14 13 12 27 25 58 78 89 59 49 47 35 36 67 69`. -/
def edge : Fin 16 → Fin 9 × Fin 9 :=
  ![(2, 3), (0, 3), (0, 2), (0, 1),
    (1, 6), (1, 4), (4, 7), (6, 7),
    (7, 8), (4, 8), (3, 8), (3, 6),
    (2, 4), (2, 5), (5, 6), (5, 8)]

/-- Adjacency relation for `G` (boolean, decidable in kernel). -/
def adjBool (u v : Fin 9) : Bool :=
  (List.finRange 16).any fun e =>
    let p := edge e
    (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- Graph `G` has no self-loops and all 16 edges are strictly ordered (`u < v`). -/
theorem edges_ordered : ∀ e : Fin 16, (edge e).1 < (edge e).2 := by
  decide

/-- All 16 edges are pairwise distinct. -/
theorem edges_injective : Function.Injective edge := by
  decide

/-- Degree of vertex `v` in `G`. -/
def deg (v : Fin 9) : Nat :=
  ((Finset.univ : Finset (Fin 16)).filter fun e => (edge e).1 = v ∨ (edge e).2 = v).card

/-- Exact degree sequence: `{1,2,6,8}` (indices `0,1,5,7`) have degree 3;
`{3,4,5,7,9}` (indices `2,3,4,6,8`) have degree 4. -/
theorem deg_values :
    deg 0 = 3 ∧ deg 1 = 3 ∧ deg 2 = 4 ∧ deg 3 = 4 ∧ deg 4 = 4 ∧
    deg 5 = 3 ∧ deg 6 = 4 ∧ deg 7 = 3 ∧ deg 8 = 4 := by
  decide

/-- Handshaking lemma check: sum of degrees equals `2 * 16 = 32`. -/
theorem sum_deg : (∑ v : Fin 9, deg v) = 32 := by
  decide

/-- Triangle predicate on strictly ordered triples `u < v < w`. -/
def isTriangle (u v w : Fin 9) : Bool :=
  u < v && v < w && adjBool u v && adjBool v w && adjBool u w

/-- The only triangles in `G` are `{1,3,4}` (`(0,2,3)`) and `{5,8,9}` (`(4,7,8)`). -/
theorem triangles_complete :
    ∀ u v w : Fin 9, isTriangle u v w = true ↔
      (u = 0 ∧ v = 2 ∧ w = 3) ∨ (u = 4 ∧ v = 7 ∧ w = 8) := by
  decide

/-- Neither triangle consists solely of degree-3 vertices. -/
theorem no_deg3_triangle :
    ∀ u v w : Fin 9, isTriangle u v w = true → ¬(deg u = 3 ∧ deg v = 3 ∧ deg w = 3) := by
  decide

/-- Number of edges of `G` with both endpoints inside a vertex mask `mask : Nat` (`0..511`). -/
def inducedEdgeCount (mask : Nat) : Nat :=
  (List.finRange 16).countP fun e =>
    let p := edge e
    mask.testBit p.1.val && mask.testBit p.2.val

/-- Number of vertices in a vertex mask `mask : Nat`. -/
def maskPopCount (mask : Nat) : Nat :=
  (List.finRange 9).countP fun v => mask.testBit v.val

/-- Single-mask predicate for `e(W) ≤ 2|W| - 3` on `2 ≤ |W| ≤ 8`. -/
def maskBoundOk (m : Nat) : Bool :=
  let v := maskPopCount m
  !(2 ≤ v && v ≤ 8) || (inducedEdgeCount m ≤ 2 * v - 3)

private theorem maskBound_block (k : Fin 16) :
    ∀ j : Fin 32, maskBoundOk (k.val * 32 + j.val) = true := by
  fin_cases k <;> decide

/-- Structural power-counting bound (Section 2.1): for every vertex subset `W ⊆ V(G)`
with `2 ≤ |W| ≤ 8`, the number of induced edges satisfies `e(W) ≤ 2|W| - 3`.
Split into 16 kernel-checked blocks of 32 masks (zero `native_decide`). -/
theorem induced_edge_bound_all (m : Fin 512)
    (h2 : 2 ≤ maskPopCount m.val) (h8 : maskPopCount m.val ≤ 8) :
    inducedEdgeCount m.val ≤ 2 * maskPopCount m.val - 3 := by
  have hk : m.val / 32 < 16 := by omega
  have hj : m.val % 32 < 32 := Nat.mod_lt _ (by omega)
  have h := maskBound_block ⟨m.val / 32, hk⟩ ⟨m.val % 32, hj⟩
  have hdiv : m.val / 32 * 32 + m.val % 32 = m.val := by omega
  simp only [hdiv, maskBoundOk, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h with (hn2 | hn8) | hok
  · exact absurd h2 hn2
  · exact absurd h8 hn8
  · exact hok

/-- Strict inequality on the full vertex set: any proper edge subset has `e ≤ 15 = 2*9 - 3`. -/
theorem proper_full_bound (S : Finset (Fin 16)) (hS : S ≠ Finset.univ) :
    S.card ≤ 15 := by
  have hlt : S.card < (Finset.univ : Finset (Fin 16)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩)
  simp at hlt
  omega

/-- The `8×8` reduced unweighted Laplacian `L_G_red` (deleting vertex `9`, index `8`). -/
def laplacianRed : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of ![
  ![3, -1, -1, -1, 0, 0, 0, 0],
  ![-1, 3, 0, 0, -1, 0, -1, 0],
  ![-1, 0, 4, -1, -1, -1, 0, 0],
  ![-1, 0, -1, 4, 0, 0, -1, 0],
  ![0, -1, -1, 0, 4, 0, 0, -1],
  ![0, 0, -1, 0, 0, 3, -1, 0],
  ![0, -1, 0, -1, 0, -1, 4, -1],
  ![0, 0, 0, 0, -1, 0, -1, 3]]

/-- Lower unitriangular factor `L` in `L_G_red = L * U`. -/
private def luL : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![-1/3, 1, 0, 0, 0, 0, 0, 0],
  ![-1/3, -1/8, 1, 0, 0, 0, 0, 0],
  ![-1/3, -1/8, -11/29, 1, 0, 0, 0, 0],
  ![0, -3/8, -9/29, -8/45, 1, 0, 0, 0],
  ![0, 0, -8/29, -11/90, -17/143, 1, 0, 0],
  ![0, -3/8, -1/29, -17/45, -28/143, -358/753, 1, 0],
  ![0, 0, 0, 0, -45/143, -34/753, -943/1853, 1]]

/-- Upper triangular factor `U` in `L_G_red = L * U`. -/
private def luU : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of ![
  ![3, -1, -1, -1, 0, 0, 0, 0],
  ![0, 8/3, -1/3, -1/3, -1, 0, -1, 0],
  ![0, 0, 29/8, -11/8, -9/8, -1, -1/8, 0],
  ![0, 0, 0, 90/29, -16/29, -11/29, -34/29, 0],
  ![0, 0, 0, 0, 143/45, -17/45, -28/45, -1],
  ![0, 0, 0, 0, 0, 753/286, -179/143, -17/143],
  ![0, 0, 0, 0, 0, 0, 1853/753, -943/753],
  ![0, 0, 0, 0, 0, 0, 0, 3785/1853]]

/-- Verification that `laplacianRed` matches the incidence definition of `G`. -/
def laplacianRedInt : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j =>
  if i = j then (deg i.castSucc : ℤ)
  else if adjBool i.castSucc j.castSucc then -1 else 0

private theorem laplacianRed_eq_int (i j : Fin 8) :
    laplacianRed i j = (laplacianRedInt i j : ℚ) := by
  let target : Fin 8 → Fin 8 → ℤ :=
    ![![3, -1, -1, -1, 0, 0, 0, 0],
      ![-1, 3, 0, 0, -1, 0, -1, 0],
      ![-1, 0, 4, -1, -1, -1, 0, 0],
      ![-1, 0, -1, 4, 0, 0, -1, 0],
      ![0, -1, -1, 0, 4, 0, 0, -1],
      ![0, 0, -1, 0, 0, 3, -1, 0],
      ![0, -1, 0, -1, 0, -1, 4, -1],
      ![0, 0, 0, 0, -1, 0, -1, 3]]
  have h : laplacianRedInt i j = target i j := by
    fin_cases i <;> fin_cases j <;> decide
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [laplacianRed, target]

theorem laplacianRed_matches_edges (i j : Fin 8) :
    laplacianRed i j =
      if i = j then
        (deg i.castSucc : ℚ)
      else
        if adjBool i.castSucc j.castSucc then -1 else 0 := by
  rw [laplacianRed_eq_int, laplacianRedInt, Matrix.of_apply]
  split_ifs <;> simp

set_option maxHeartbeats 800000 in
private theorem lu_eq : laplacianRed = luL * luU := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;>
    simp only [laplacianRed, luL, luU, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue] <;>
    norm_num

private theorem luL_transpose_upper : luL.transpose.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [luL, Matrix.transpose_apply, Matrix.of_apply]

private theorem luU_upper : luU.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [luU, Matrix.of_apply]

/-- **Spanning tree count of `G` via Matrix-Tree (`det(L_G_red) = 3785`)**.
Matches `verify.py` (`Trees: 3,785`) and `paper.tex` Appendix B. -/
theorem det_laplacianRed : Matrix.det laplacianRed = 3785 := by
  rw [lu_eq, Matrix.det_mul, ← Matrix.det_transpose luL,
    Matrix.det_of_isUpperTriangular luL_transpose_upper,
    Matrix.det_of_isUpperTriangular luU_upper]
  simp only [Fin.prod_univ_eight, luL, luU, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  norm_num

end P837Formal.Graph
