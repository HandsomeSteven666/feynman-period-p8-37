import P837Formal.NetworkGraphs

/-!
# Concrete `N₀` Laplacian (`eq:source`) and Vertex-2 Path Reduction (`eq:five`)
-/

namespace P837Formal.NetworkComplete

open Finset Matrix Sym2 P837Formal.Graph P837Formal.GraphComplete

/-- General exact formula for the `5×5` grounded Laplacian of `N₀` (`paper.tex` Eq. `eq:system`),
expressed directly in terms of `(r, s, t, p, h, x, y, z, w, 1) = (y₆, …, y₁₅)`. -/
def N0Lap5 (c : Fin 10 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  -- Interior vertices of N0: 0 ↦ E(2), 1 ↦ v6(3), 2 ↦ D(4), 3 ↦ v8(5), 4 ↦ F(6)
  -- Edges: 0:r(E-v8), 1:s(D-v8), 2:t(v8-F), 3:p(E-F), 4:h(4-F), 5:x(4-D), 6:y(3-E), 7:z(3-v6), 8:w(v6-D), 9:1(v6-F)
  let r := c 0; let s := c 1; let t := c 2; let p := c 3; let h := c 4
  let x := c 5; let y := c 6; let z := c 7; let w := c 8; let c16 := c 9
  Matrix.of ![
    ![r + p + y, 0,         0,         -r,        -p],
    ![0,         z + w + c16, -w,      0,         -c16],
    ![0,         -w,        s + x + w, -s,        0],
    ![-r,        0,         -s,        r + s + t, -t],
    ![-p,        -c16,      0,         -t,        t + p + h + c16]
  ]


/-- Exact determinant of `N0Lap5` equals `Φ(N₀) / (r s t p h x y z w)` via `eq:source`! -/
theorem det_N0Lap5_eq_source (r s t p h x y z w : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hp : p ≠ 0)
    (hh : h ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hU : Reduction.triU r s t ≠ 0) (hL : Reduction.polyL z w ≠ 0)
    (hS : (1 / x + 1 / Reduction.polyL z w) + 1 / y + (1 / h + w / Reduction.polyL z w) ≠ 0) :
    let U := Reduction.triU r s t
    let L := Reduction.polyL z w
    let α := t / U; let β := s / U + 1 / p; let γ := r / U
    let d := 1 / x + 1 / L; let e := 1 / y; let g := 1 / h + w / L; let k := z / L
    let S := d + e + g; let M := h * x * y * L * S
    let A := (d + k - d ^ 2 / S) + α + γ
    let B := (g + k - g ^ 2 / S) + β + γ
    let C := (k + d * g / S) + γ
    (r * s * t * p * h * x * y * z * w) * (N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, y⁻¹, z⁻¹, w⁻¹, 1]).det
      = U * p * M * (A * B - C ^ 2) := by
  dsimp only
  -- Reorder (E, v6, D, v8, F) -> (v8, v6, E, D, F) and apply two successive Schur complements.
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := ![3, 1, 0, 2, 4]
      invFun := ![2, 1, 3, 0, 4]
      left_inv := by decide +kernel
      right_inv := by decide +kernel }
  rw [← Matrix.det_submatrix_equiv_self σ]
  have hU_eq : Reduction.triU r s t = r * s + r * t + s * t := rfl
  have hL_eq : Reduction.polyL z w = z * w + z + w := rfl
  set U := Reduction.triU r s t
  set L := Reduction.polyL z w
  set M5 := (N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, y⁻¹, z⁻¹, w⁻¹, 1]).submatrix σ σ
  let A11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => M5 (Fin.castAdd 3 i) (Fin.castAdd 3 j)
  let A12 : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j => M5 (Fin.castAdd 3 i) (Fin.natAdd 2 j)
  let A21 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j => M5 (Fin.natAdd 2 i) (Fin.castAdd 3 j)
  let A22 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => M5 (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hblk : M5.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A11 A12 A21 A22 := by
    ext (i | i) (j | j) <;> rfl
  have hdet_blk : M5.det = (Matrix.fromBlocks A11 A12 A21 A22).det := by
    rw [← hblk]
    exact (Matrix.det_reindex_self (finSumFinEquiv (m := 2) (n := 3)).symm M5).symm
  rw [hdet_blk]
  have hg8 : r⁻¹ + s⁻¹ + t⁻¹ = U / (r * s * t) := by
    have hU' : U = r * s + r * t + s * t := hU_eq
    field_simp [hr, hs, ht]; rw [hU']; ring
  have hg6 : z⁻¹ + w⁻¹ + 1 = L / (z * w) := by
    have hL' : L = z * w + z + w := hL_eq
    field_simp [hz, hw]; rw [hL']; ring
  have hg8_ne : r⁻¹ + s⁻¹ + t⁻¹ ≠ 0 := by
    rw [hg8]; exact div_ne_zero hU (mul_ne_zero (mul_ne_zero hr hs) ht)
  have hg6_ne : z⁻¹ + w⁻¹ + 1 ≠ 0 := by
    rw [hg6]; exact div_ne_zero hL (mul_ne_zero hz hw)
  have hA11_val : A11 = Matrix.diagonal ![r⁻¹ + s⁻¹ + t⁻¹, z⁻¹ + w⁻¹ + 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A11, M5, N0Lap5, σ]
  have hdetA11 : A11.det = (U / (r * s * t)) * (L / (z * w)) := by
    rw [hA11_val, Matrix.det_diagonal, Fin.prod_univ_two]
    simp [hg8, hg6]
  have : Invertible A11 := by
    refine Matrix.invertibleOfIsUnitDet A11 ?_
    rw [hdetA11]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero
      (div_ne_zero hU (mul_ne_zero (mul_ne_zero hr hs) ht))
      (div_ne_zero hL (mul_ne_zero hz hw)))
  rw [Matrix.det_fromBlocks₁₁ A11 A12 A21 A22]
  have hinvA11 : A11⁻¹ = Matrix.diagonal ![r * s * t / U, z * w / L] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA11_val, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hg8, hg6, hU, hL,
        mul_ne_zero (mul_ne_zero hr hs) ht, mul_ne_zero hz hw]
  -- Explicit entries of the 3x3 Schur complement S3 = A22 - A21 * A11⁻¹ * A12 (vertices E, D, F)
  set S3 := A22 - A21 * A11⁻¹ * A12
  have hS3_entry (i j : Fin 3) :
      S3 i j = A22 i j - (A21 i 0 * (r * s * t / U) * A12 0 j + A21 i 1 * (z * w / L) * A12 1 j) := by
    simp only [S3, hinvA11, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    simp
  have h00 : S3 0 0 = 1 / y + 1 / p + t / U + s / U := by
    rw [hS3_entry]
    change (r⁻¹ + p⁻¹ + y⁻¹) - ((-r⁻¹) * (r * s * t / U) * (-r⁻¹) + 0 * (z * w / L) * 0) = _
    have hU' : U = r * s + r * t + s * t := hU_eq
    field_simp [hr, hs, ht, hp, hy, hU]; rw [hU']; ring
  have h01 : S3 0 1 = -(t / U) := by
    rw [hS3_entry]
    change 0 - ((-r⁻¹) * (r * s * t / U) * (-s⁻¹) + 0 * (z * w / L) * (-w⁻¹)) = _
    field_simp [hr, hs, hU]; ring
  have h02 : S3 0 2 = -(s / U + 1 / p) := by
    rw [hS3_entry]
    change (-p⁻¹) - ((-r⁻¹) * (r * s * t / U) * (-t⁻¹) + 0 * (z * w / L) * (-1)) = _
    field_simp [hr, ht, hp, hU]; ring
  have h10 : S3 1 0 = -(t / U) := by
    rw [hS3_entry]
    change 0 - ((-s⁻¹) * (r * s * t / U) * (-r⁻¹) + (-w⁻¹) * (z * w / L) * 0) = _
    field_simp [hr, hs, hU]; ring
  have h11 : S3 1 1 = (1 / x + 1 / L) + z / L + t / U + r / U := by
    rw [hS3_entry]
    change (s⁻¹ + x⁻¹ + w⁻¹) - ((-s⁻¹) * (r * s * t / U) * (-s⁻¹) + (-w⁻¹) * (z * w / L) * (-w⁻¹)) = _
    have hU' : U = r * s + r * t + s * t := hU_eq
    have hL' : L = z * w + z + w := hL_eq
    field_simp [hr, hs, ht, hx, hz, hw, hU, hL]; rw [hU', hL']; ring
  have h12 : S3 1 2 = -(z / L) - r / U := by
    rw [hS3_entry]
    change 0 - ((-s⁻¹) * (r * s * t / U) * (-t⁻¹) + (-w⁻¹) * (z * w / L) * (-1)) = _
    field_simp [hs, ht, hw, hU, hL]; ring
  have h20 : S3 2 0 = -(s / U + 1 / p) := by
    rw [hS3_entry]
    change (-p⁻¹) - ((-t⁻¹) * (r * s * t / U) * (-r⁻¹) + (-1) * (z * w / L) * 0) = _
    field_simp [hr, ht, hp, hU]; ring
  have h21 : S3 2 1 = -(z / L) - r / U := by
    rw [hS3_entry]
    change 0 - ((-t⁻¹) * (r * s * t / U) * (-s⁻¹) + (-1) * (z * w / L) * (-w⁻¹)) = _
    field_simp [hs, ht, hw, hU, hL]; ring
  have h22 : S3 2 2 = (1 / h + w / L) + z / L + (s / U + 1 / p) + r / U := by
    rw [hS3_entry]
    change (t⁻¹ + p⁻¹ + h⁻¹ + 1) - ((-t⁻¹) * (r * s * t / U) * (-t⁻¹) + (-1) * (z * w / L) * (-1)) = _
    have hU' : U = r * s + r * t + s * t := hU_eq
    have hL' : L = z * w + z + w := hL_eq
    field_simp [hr, hs, ht, hp, hh, hz, hw, hU, hL]; rw [hU', hL']; ring
  -- Congruence to (v₀, v₀ + v₁, v₀ + v₂) matches eq:system identically!
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![1, 0, 0],
    ![1, 1, 0],
    ![1, 0, 1]
  ]
  have hdetP : P.det = 1 := by
    rw [Matrix.det_fin_three]; simp [P]
  have hcong : Pᵀ * S3 * P = Matrix.of ![
    ![(1 / x + 1 / L) + 1 / y + (1 / h + w / L),
      1 / x + 1 / L,
      1 / h + w / L],
    ![1 / x + 1 / L,
      (1 / x + 1 / L) + z / L + t / U + r / U,
      -(z / L) - r / U],
    ![1 / h + w / L,
      -(z / L) - r / U,
      (1 / h + w / L) + z / L + (s / U + 1 / p) + r / U]
  ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        h00, h01, h02, h10, h11, h12, h20, h21, h22] <;> ring
  have hdetS3 : S3.det = (Pᵀ * S3 * P).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetP]; ring
  rw [hdetA11, Matrix.invOf_eq_nonsing_inv, show (A22 - A21 * A11⁻¹ * A12).det = S3.det from rfl, hdetS3, hcong]
  have hschur := (Reduction.vertex6_schur_and_cramer
    ((1 / x + 1 / L) + 1 / y + (1 / h + w / L))
    (1 / x + 1 / L)
    (1 / h + w / L)
    (z / L)
    (t / U)
    (s / U + 1 / p)
    (r / U)
    (1 / y + (1 + w) / L)
    L w hS).1
  rw [hschur]
  field_simp [hr, hs, ht, hp, hh, hx, hy, hz, hw, hU, hL]

/-! ## Concrete `N₀` Laplacian identification (`eq:source`) -/

theorem N0_weightedForestLapMatrix_eq_N0Lap5 {y : Fin 16 → ℝ} (hy15 : y 15 = 1) :
    let e5 : Fin 5 ≃ {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} :=
      { toFun := fun i => ⟨⟨i.val + 2, by omega⟩, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩⟩
        invFun := fun v => ⟨v.1.val - 2, by
          have h := v.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
          have _h0 : v.1.val ≠ 0 := fun e => h.1 (Fin.ext e)
          have _h1 : v.1.val ≠ 1 := fun e => h.2 (Fin.ext e)
          omega⟩
        left_inv := fun i => by ext; simp
        right_inv := fun v => by
          have h := v.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
          have h0 : v.1.val ≠ 0 := fun e => h.1 (Fin.ext e)
          have h1 : v.1.val ≠ 1 := fun e => h.2 (Fin.ext e)
          ext; dsimp; omega }
    (N0Simple.weightedForestLapMatrix {0, 1} (fun e => (pullN0 (resist16 y) e)⁻¹)).submatrix e5 e5 =
      N0Lap5 ![(y 6)⁻¹, (y 7)⁻¹, (y 8)⁻¹, (y 9)⁻¹, (y 10)⁻¹,
               (y 11)⁻¹, (y 12)⁻¹, (y 13)⁻¹, (y 14)⁻¹, 1] := by
  intro e5
  have hinc_eq_adj := sum_incidenceFinset_eq_sum_adj N0Simple
  have he_eq (u w : Fin 7) (i : Fin 16) (h : s(u.succ.succ, w.succ.succ) = edgeSym2 i) :
      pullN0 (resist16 y) s(u, w) = y i := by
    change resist16 y s(u.succ.succ, w.succ.succ) = y i
    rw [h, resist16_edgeSym2]
  have he_inv (u w : Fin 7) (i : Fin 16) (h : s(u.succ.succ, w.succ.succ) = edgeSym2 i) :
      (pullN0 (resist16 y) s(u, w))⁻¹ = (y i)⁻¹ := congrArg Inv.inv (he_eq u w i h)
  let adjBool (u w : Fin 7) : Bool :=
    match u.val, w.val with
    | 2, 0 | 2, 5 | 2, 6 => true
    | 3, 0 | 3, 4 | 3, 6 => true
    | 4, 1 | 4, 3 | 4, 5 => true
    | 5, 2 | 5, 4 | 5, 6 => true
    | 6, 1 | 6, 2 | 6, 3 | 6, 5 => true
    | 0, 2 | 0, 3 | 1, 4 | 1, 6 => true
    | _, _ => false
  have hAdj_row : ∀ u w : Fin 7, N0Simple.Adj u w ↔ adjBool u w = true := by
    decide +kernel
  ext i j
  simp only [Matrix.submatrix_apply, SimpleGraph.weightedForestLapMatrix_apply, N0Lap5, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [e5, Equiv.coe_fn_mk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      Subtype.ext_iff, Fin.ext_iff, Nat.reduceAdd]
  all_goals try (rw [hinc_eq_adj, Fin.sum_univ_seven])
  all_goals simp [hAdj_row, adjBool]
  all_goals first
    | rfl
    | (rw [he_inv 2 5 6 (by decide +kernel), he_inv 2 6 9 (by decide +kernel),
           he_inv 2 0 12 (by decide +kernel)]; try ring)
    | (rw [he_inv 3 0 13 (by decide +kernel), he_inv 3 4 14 (by decide +kernel),
           he_inv 3 6 15 (by decide +kernel), hy15, inv_one]; try ring)
    | (rw [he_inv 4 5 7 (by decide +kernel), he_inv 4 1 11 (by decide +kernel),
           he_inv 4 3 14 (by decide +kernel)]; try ring)
    | (rw [he_inv 5 2 6 (by decide +kernel), he_inv 5 4 7 (by decide +kernel),
           he_inv 5 6 8 (by decide +kernel)]; try ring)
    | (rw [he_inv 6 5 8 (by decide +kernel), he_inv 6 2 9 (by decide +kernel),
           he_inv 6 1 10 (by decide +kernel), he_inv 6 3 15 (by decide +kernel),
           hy15, inv_one]; try ring)
    | exact he_eq 2 5 6 (by decide +kernel)
    | exact he_eq 5 2 6 (by decide +kernel)
    | exact he_eq 4 5 7 (by decide +kernel)
    | exact he_eq 5 4 7 (by decide +kernel)
    | exact he_eq 5 6 8 (by decide +kernel)
    | exact he_eq 6 5 8 (by decide +kernel)
    | exact he_eq 2 6 9 (by decide +kernel)
    | exact he_eq 6 2 9 (by decide +kernel)
    | exact he_eq 3 4 14 (by decide +kernel)
    | exact he_eq 4 3 14 (by decide +kernel)
    | (rw [he_eq 3 6 15 (by decide +kernel), hy15])
    | (rw [he_eq 6 3 15 (by decide +kernel), hy15])

/-! ## Vertex-`2` path reduction (`eq:five`) and `N₀` source voltage (`eq:source`) -/

/-- Exact vertex-`2` path reduction (`paper.tex` Section 4.3, Eq. `eq:five`). -/
theorem vertex2_path_reduction {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    let g0 : Sym2 (Fin 7) → ℝ := fun e => (pullN0 (resist16 y) e)⁻¹
    let Q := N0Simple.weightedForestLapMatrix {0, 1} g0
    let eD : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} := ⟨4, by decide⟩
    let eE : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} := ⟨2, by decide⟩
    let b : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} → ℝ :=
      Pi.single eD 1 - Pi.single eE 1
    let Rres := dotProduct b (Q⁻¹ *ᵥ b)
    let η := -(Q⁻¹ *ᵥ b) eE
    let rhs : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} → ℝ :=
      fun u => if N0Simple.Adj u.1 0 then g0 s(u.1, 0) else 0
    let V0 := Q⁻¹ *ᵥ rhs
    let VE := V0 eE
    let ΔV := V0 eD - V0 eE
    phiK y = phiN0 y * (y 4 + y 5 + Rres) ∧
    uK y = phiN0 y * ((y 4 + y 5 + Rres) * VE + (y 5 + η) * ΔV) ∧
    vK y = phiK y - uK y := by
  classical
  intro g0 Q eD eE b Rres η rhs V0 VE ΔV
  have hN0_pos := pullN0_pos hy
  have hg0_pos : ∀ e ∈ N0Simple.edgeFinset, 0 < g0 e := fun e he => inv_pos.mpr (hN0_pos e he)
  have hK_pos : ∀ e ∈ KSimple.edgeFinset, 0 < pullN (resist16 y) e := fun e he =>
    pullN_pos hy e (by rw [edgeFinset_N_eq_insert_K]; exact Finset.mem_insert_of_mem he)
  let g : Sym2 (Fin 8) → ℝ := fun e => (pullN (resist16 y) e)⁻¹
  have hQ_pd : Q.PosDef := weightedForestLapMatrix_posDef N0Simple N0Simple_connected ⟨0, by simp⟩ g0 hg0_pos
  have : Invertible Q := Matrix.invertibleOfIsUnitDet Q (isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne')
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_unit
  have hRres_nonneg : 0 ≤ Rres := by
    simpa [Rres, star_trivial] using hQ_pd.inv.posSemidef.dotProduct_mulVec_nonneg b
  have hℓ : 0 < y 4 := hy 4
  have hm : 0 < y 5 := hy 5
  have hden_pos : 0 < y 4 + y 5 + Rres := by linarith
  -- Part 1: phiK = phiN0 * (y 4 + y 5 + Rres) via Schur complement at vertex 0 (paper 2)
  have hphiK_eq : phiK y = phiN0 y * (y 4 + y 5 + Rres) := by
    let eK : ({v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} ⊕ Unit) ≃
        {v : Fin 8 // v ∉ ({1, 2} : Finset (Fin 8))} :=
      { toFun := Sum.elim
          (fun u => ⟨u.1.succ, by
            have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu ⊢
            exact ⟨fun h => hu.1 (Fin.succ_injective _ h), fun h => hu.2 (Fin.succ_injective _ h)⟩⟩)
          (fun _ => ⟨0, by decide⟩)
        invFun := fun u =>
          if h0 : u.1 = 0 then Sum.inr ()
          else Sum.inl ⟨u.1.pred h0, by
            have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu ⊢
            exact ⟨fun h => hu.1 (by have := congrArg Fin.succ h; simpa using this),
              fun h => hu.2 (by have := congrArg Fin.succ h; simpa using this)⟩⟩
        left_inv := fun s => by
          rcases s with u | ⟨⟩
          · simp [Fin.succ_ne_zero]
          · simp
        right_inv := fun u => by
          by_cases h0 : u.1 = 0
          · ext; simp [h0]
          · ext; simp [h0] }
    let LK12 := KSimple.weightedForestLapMatrix {1, 2} g
    let piv : ℝ := (y 4)⁻¹ + (y 5)⁻¹
    have hpiv_eq : piv = (y 4 + y 5) / (y 4 * y 5) := by
      simp only [piv]; field_simp [hℓ.ne', hm.ne']; ring
    have hpiv_ne : piv ≠ 0 := by rw [hpiv_eq]; exact div_ne_zero (add_pos hℓ hm).ne' (mul_pos hℓ hm).ne'
    let A11 : Matrix {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))}
        {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} ℝ :=
      Q + Matrix.diagonal (fun u => if u = eD then (y 4)⁻¹ else if u = eE then (y 5)⁻¹ else 0)
    let c1 : Matrix {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} Unit ℝ :=
      Matrix.of fun u _ => -(if u = eD then (y 4)⁻¹ else if u = eE then (y 5)⁻¹ else 0)
    let A22 : Matrix Unit Unit ℝ := Matrix.of fun _ _ => piv
    have hK_inc (u : Fin 8) : ∑ e ∈ KSimple.incidenceFinset u, g e =
        ∑ w : Fin 8, if KSimple.Adj u w then g s(u, w) else 0 := sum_incidenceFinset_eq_sum_adj KSimple u g
    have hN0_inc (u : Fin 7) : ∑ e ∈ N0Simple.incidenceFinset u, g0 e =
        ∑ w : Fin 7, if N0Simple.Adj u w then g0 s(u, w) else 0 := sum_incidenceFinset_eq_sum_adj N0Simple u g0
    have hK_adj_succ : ∀ a b : Fin 7, KSimple.Adj a.succ b.succ ↔ N0Simple.Adj a b := K_adj_succ_iff_N0
    have hK_adj_zero : ∀ a : Fin 7, KSimple.Adj a.succ 0 ↔ (a = 4 ∨ a = 2) := K_adj_zero_iff
    have hg50 : g s((5 : Fin 8), 0) = (y 4)⁻¹ := by
      change (resist16 y (Sym2.map Fin.succ s((5 : Fin 8), 0)))⁻¹ = (y 4)⁻¹
      rw [show Sym2.map Fin.succ s((5 : Fin 8), 0) = edgeSym2 4 by decide +kernel, resist16_edgeSym2]
    have hg30 : g s((3 : Fin 8), 0) = (y 5)⁻¹ := by
      change (resist16 y (Sym2.map Fin.succ s((3 : Fin 8), 0)))⁻¹ = (y 5)⁻¹
      rw [show Sym2.map Fin.succ s((3 : Fin 8), 0) = edgeSym2 5 by decide +kernel, resist16_edgeSym2]
    have hblk : LK12.submatrix eK eK = Matrix.fromBlocks A11 c1 c1ᵀ A22 := by
      ext (u | ⟨⟩) (w | ⟨⟩)
      · simp only [eK, LK12, A11, Q, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.diagonal_apply,
          SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff, Fin.succ_inj]
        by_cases huw : u.1 = w.1
        · have heq_sub : u = w := Subtype.ext huw
          subst heq_sub
          simp only [↓reduceIte]
          rw [hK_inc u.1.succ, hN0_inc u.1]
          have h0 : (if KSimple.Adj u.1.succ 0 then g s(u.1.succ, 0) else 0) =
              (if u = eD then (y 4)⁻¹ else if u = eE then (y 5)⁻¹ else 0) := by
            have hK5 : KSimple.Adj 5 0 := by decide +kernel
            have hK3 : KSimple.Adj 3 0 := by decide +kernel
            by_cases hD : u = eD
            · rw [hD]; simp [eD, hg50, hK5]
            · by_cases hE : u = eE
              · rw [hE]; simp [eD, eE, hg30, hK3]
              · have h4 : u.1 ≠ 4 := fun h => hD (Subtype.ext h)
                have h2 : u.1 ≠ 2 := fun h => hE (Subtype.ext h)
                simp [hK_adj_zero, hD, hE, h4, h2]
          have hsplit8 : (∑ w : Fin 8, if KSimple.Adj u.1.succ w then g s(u.1.succ, w) else 0) =
              (if KSimple.Adj u.1.succ 0 then g s(u.1.succ, 0) else 0) +
              ∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) else 0 := by
            rw [Fin.sum_univ_succ]; congr 1
            exact Finset.sum_congr rfl fun v _ => by simp only [hK_adj_succ]; rfl
          rw [hsplit8, h0]; simp only [Subtype.ext_iff]; ring
        · have hne : u ≠ w := fun h => huw (congrArg Subtype.val h)
          simp only [huw, ↓reduceIte, hK_adj_succ, add_zero]
          rfl
      · simp only [eK, LK12, c1, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₁₂, Matrix.of_apply, SimpleGraph.weightedForestLapMatrix_apply,
          Subtype.ext_iff, Fin.succ_ne_zero, ↓reduceIte, hK_adj_zero]
        by_cases hD : u = eD
        · rw [hD]; simp [eD, hg50]
        · by_cases hE : u = eE
          · rw [hE]; simp [eD, eE, hg30]
          · have h4 : u.1 ≠ 4 := fun h => hD (Subtype.ext h)
            have h2 : u.1 ≠ 2 := fun h => hE (Subtype.ext h)
            simp [eD, eE, h4, h2]
      · simp only [eK, LK12, c1, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply,
          SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff,
          (Fin.succ_ne_zero _).symm, ↓reduceIte, KSimple.adj_comm, hK_adj_zero, Sym2.eq_swap]
        by_cases hD : w = eD
        · rw [hD]; simp [eD, hg50]
        · by_cases hE : w = eE
          · rw [hE]; simp [eD, eE, hg30]
          · have h4 : w.1 ≠ 4 := fun h => hD (Subtype.ext h)
            have h2 : w.1 ≠ 2 := fun h => hE (Subtype.ext h)
            simp [eD, eE, h4, h2]
      · simp only [eK, LK12, A22, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, SimpleGraph.weightedForestLapMatrix_apply, ↓reduceIte]
        rw [hK_inc 0, ← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun w : Fin 8 => KSimple.Adj 0 w) = ({5, 3} : Finset (Fin 8)) := by
          decide +kernel
        rw [hflt, Finset.sum_pair (by decide)]
        have h5 : g s(0, 5) = (y 4)⁻¹ := by rw [Sym2.eq_swap]; exact hg50
        have h3 : g s(0, 3) = (y 5)⁻¹ := by rw [Sym2.eq_swap]; exact hg30
        rw [h5, h3]
    have : Invertible A22 := Matrix.invertibleOfIsUnitDet A22 (by
      simp [A22, Matrix.det_unique, hpiv_ne])
    have hdetLK : LK12.det = piv * (Q + (y 4 + y 5)⁻¹ • Matrix.vecMulVec b b).det := by
      rw [← Matrix.det_submatrix_equiv_self eK, hblk, Matrix.det_fromBlocks₂₂ A11 c1 c1ᵀ A22,
        Matrix.invOf_eq_nonsing_inv]
      have hdet22 : A22.det = piv := by simp [A22, Matrix.det_unique]
      have hinv22 : A22⁻¹ = Matrix.of fun _ _ => piv⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        ext ⟨⟩ ⟨⟩; simp [A22, Matrix.mul_apply, hpiv_ne]
      rw [hdet22, hinv22]
      congr 2
      ext u w
      simp only [A11, c1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, b, Pi.sub_apply, Pi.single_apply, Finset.univ_unique,
        Finset.sum_singleton]
      have hDE : eD ≠ eE := by decide
      rw [hpiv_eq]
      have hsum_ne : y 4 + y 5 ≠ 0 := (add_pos hℓ hm).ne'
      by_cases huD : u = eD
      · subst huD; by_cases hwD : w = eD
        · subst hwD; simp only [↓reduceIte, hDE]; field_simp [hℓ.ne', hm.ne', hsum_ne]; ring
        · by_cases hwE : w = eE
          · subst hwE; simp only [↓reduceIte, hDE, Ne.symm hDE]; field_simp [hℓ.ne', hm.ne', hsum_ne]; ring
          · simp only [↓reduceIte, hDE, hwD, hwE, Ne.symm hwD]; ring
      · by_cases huE : u = eE
        · subst huE; by_cases hwD : w = eD
          · subst hwD; simp only [↓reduceIte, hDE, Ne.symm hDE]; field_simp [hℓ.ne', hm.ne', hsum_ne]; ring
          · by_cases hwE : w = eE
            · subst hwE; simp only [↓reduceIte, Ne.symm hDE]; field_simp [hℓ.ne', hm.ne', hsum_ne]; ring
            · simp only [↓reduceIte, Ne.symm hDE, hwD, hwE, Ne.symm hwE]; ring
        · simp only [↓reduceIte, huD, huE, ite_self, add_zero]; ring
    have hdet_rank1 : (Q + (y 4 + y 5)⁻¹ • Matrix.vecMulVec b b).det =
        Q.det * (1 + (y 4 + y 5)⁻¹ * Rres) := by
      have hfac : Q + (y 4 + y 5)⁻¹ • Matrix.vecMulVec b b =
          Q * (1 + Matrix.vecMulVec ((y 4 + y 5)⁻¹ • (Q⁻¹ *ᵥ b)) b) := by
        rw [Matrix.mul_add, Matrix.mul_one]
        congr 1; ext u w
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Pi.smul_apply,
          smul_eq_mul]
        calc (y 4 + y 5)⁻¹ * (b u * b w)
            = (y 4 + y 5)⁻¹ * ((Q *ᵥ (Q⁻¹ *ᵥ b)) u * b w) := by
                rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
          _ = ∑ k, Q u k * ((y 4 + y 5)⁻¹ * (Q⁻¹ *ᵥ b) k * b w) := by
                simp only [Matrix.mulVec, dotProduct]
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, Matrix.det_mul]
      congr 1
      -- Matrix determinant lemma: det (1 + vecMulVec u v) = 1 + dotProduct v u
      rw [show (1 + Matrix.vecMulVec ((y 4 + y 5)⁻¹ • (Q⁻¹ *ᵥ b)) b) =
          1 + Matrix.replicateCol (Fin 1) ((y 4 + y 5)⁻¹ • (Q⁻¹ *ᵥ b)) *
            Matrix.replicateRow (Fin 1) b by
        ext u w; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]]
      rw [Matrix.det_one_add_mul_comm, Matrix.det_unique]
      simp [Rres, dotProduct, Finset.mul_sum]
    rw [show phiK y = KSimple.forestPoly {1, 2} (pullN (resist16 y)) from rfl,
      show phiN0 y = N0Simple.forestPoly {0, 1} (pullN0 (resist16 y)) from rfl,
      ← KSimple.forestPoly_eq_prod_mul_det {1, 2} (pullN (resist16 y)) (fun e he => (hK_pos e he).ne'),
      ← N0Simple.forestPoly_eq_prod_mul_det {0, 1} (pullN0 (resist16 y)) (fun e he => (hN0_pos e he).ne'),
      prod_edgeFinset_K, hdetLK, hdet_rank1, hpiv_eq]
    change (y 4 * y 5 * ∏ e ∈ N0Simple.edgeFinset, pullN0 (resist16 y) e) *
        ((y 4 + y 5) / (y 4 * y 5) * (Q.det * (1 + (y 4 + y 5)⁻¹ * Rres))) =
      ((∏ e ∈ N0Simple.edgeFinset, pullN0 (resist16 y) e) * Q.det) * (y 4 + y 5 + Rres)
    field_simp [hℓ.ne', hm.ne', (add_pos hℓ hm).ne']
  -- Part 2: harmonic voltage formula eq:five via KSimple.harmonic_voltage_eq_twoForest
  have huK_eq : uK y = phiN0 y * ((y 4 + y 5 + Rres) * VE + (y 5 + η) * ΔV) := by
    let Istar : ℝ := ΔV / (y 4 + y 5 + Rres)
    let V' : Fin 8 → ℝ := fun z =>
      if hz0 : z = 0 then VE + (y 5 + η) * Istar
      else if z = 1 then 1
      else if z = 2 then 0
      else
        let w : Fin 7 := z.pred hz0
        if hw : w ∈ ({0, 1} : Finset (Fin 7)) then 0
        else V0 ⟨w, hw⟩ - Istar * (Q⁻¹ *ᵥ b) ⟨w, hw⟩
    have hV2 : V' 2 = 0 := by simp [V']
    have hV1 : V' 1 = 1 := by simp [V']
    have hV0 : V' 0 = VE + (y 5 + η) * Istar := by simp [V']
    have hV_int : ∀ u : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))},
        V' u.1.succ = V0 u - Istar * (Q⁻¹ *ᵥ b) u := by
      intro u
      have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have hne2 : u.1.succ ≠ 2 := fun h => hu.2 (Fin.succ_injective _ h)
      have hne1 : u.1.succ ≠ 1 := fun h => hu.1 (Fin.succ_injective _ h)
      have hne0 : u.1.succ ≠ 0 := Fin.succ_ne_zero _
      simp only [V', hne0, hne1, hne2, ↓reduceDIte, ↓reduceIte, Fin.pred_succ, u.2]
    have hV_D : V' 5 = V0 eD - Istar * (Q⁻¹ *ᵥ b) eD := hV_int eD
    have hV_E : V' 3 = VE + Istar * η := by
      have h3 : V' 3 = V0 eE - Istar * (Q⁻¹ *ᵥ b) eE := hV_int eE
      simp only [VE, η]; linarith
    have hRres_diff : (Q⁻¹ *ᵥ b) eD - (Q⁻¹ *ᵥ b) eE = Rres := by
      simp [Rres, b, dotProduct, Pi.single_apply]
    have hDE_diff : V' 5 - V' 3 = (y 4 + y 5) * Istar := by
      have hmul : (y 4 + y 5 + Rres) * Istar = ΔV := mul_div_cancel₀ ΔV hden_pos.ne'
      calc V' 5 - V' 3
          = (V0 eD - V0 eE) - Istar * ((Q⁻¹ *ᵥ b) eD - (Q⁻¹ *ᵥ b) eE) := by
              rw [hV_D, hV_E]; simp only [VE, η]; ring
        _ = (y 4 + y 5) * Istar := by rw [hRres_diff]; change ΔV - _ = _; rw [← hmul]; ring
    have hHarm : ∀ z : Fin 8, z ≠ 2 → z ≠ 1 →
        ∑ w : Fin 8, (if KSimple.Adj z w then g s(z, w) * (V' z - V' w) else 0) = 0 := by
      intro z hz2 hz1
      by_cases hz0 : z = 0
      · subst hz0
        rw [← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun w : Fin 8 => KSimple.Adj 0 w) = ({5, 3} : Finset (Fin 8)) := by
          decide +kernel
        rw [hflt, Finset.sum_pair (by decide)]
        have h5 : g s(0, 5) = (y 4)⁻¹ := by
          change (resist16 y (Sym2.map Fin.succ s((0 : Fin 8), 5)))⁻¹ = (y 4)⁻¹
          rw [show Sym2.map Fin.succ s((0 : Fin 8), 5) = edgeSym2 4 by decide +kernel, resist16_edgeSym2]
        have h3 : g s(0, 3) = (y 5)⁻¹ := by
          change (resist16 y (Sym2.map Fin.succ s((0 : Fin 8), 3)))⁻¹ = (y 5)⁻¹
          rw [show Sym2.map Fin.succ s((0 : Fin 8), 3) = edgeSym2 5 by decide +kernel, resist16_edgeSym2]
        have h0E : V' 0 - V' 3 = y 5 * Istar := by linarith [hV0, hV_E]
        have h0D : V' 0 - V' 5 = -(y 4 * Istar) := by linarith [h0E, hDE_diff]
        rw [h5, h3, h0E, h0D]
        field_simp [hℓ.ne', hm.ne']; ring
      · let w0 : Fin 7 := z.pred hz0
        have hw0_eq : w0.succ = z := Fin.succ_pred z hz0
        have hw0_not : w0 ∉ ({0, 1} : Finset (Fin 7)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hz1 (by rw [← hw0_eq, h]; rfl), fun h => hz2 (by rw [← hw0_eq, h]; rfl)⟩
        let u : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} := ⟨w0, hw0_not⟩
        rw [← hw0_eq, Fin.sum_univ_succ]
        have hK0 : KSimple.Adj u.1.succ 0 ↔ (u = eD ∨ u = eE) := by
          simpa [eD, eE, Subtype.ext_iff] using K_adj_zero_iff u.1
        have hK_succ : ∀ v : Fin 7, KSimple.Adj u.1.succ v.succ ↔ N0Simple.Adj u.1 v :=
          K_adj_succ_iff_N0 u.1
        have hpath_term : (if KSimple.Adj u.1.succ 0 then g s(u.1.succ, 0) * (V' u.1.succ - V' 0) else 0) =
            Istar * b u := by
          by_cases hD : u = eD
          · rw [hD]
            have h5 : g s((5 : Fin 8), 0) = (y 4)⁻¹ := by
              change (resist16 y (Sym2.map Fin.succ s((5 : Fin 8), 0)))⁻¹ = (y 4)⁻¹
              rw [show Sym2.map Fin.succ s((5 : Fin 8), 0) = edgeSym2 4 by decide +kernel, resist16_edgeSym2]
            have h5D : V' 5 - V' 0 = y 4 * Istar := by linarith [hV0, hV_E, hDE_diff]
            have hK5 : KSimple.Adj (5 : Fin 8) 0 := by decide +kernel
            change (if KSimple.Adj (5 : Fin 8) 0 then g s(5, 0) * (V' 5 - V' 0) else 0) = Istar * b eD
            rw [ite_eq_left hK5, h5, h5D]
            simp only [b, Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne (by decide : eD ≠ eE), sub_zero, mul_one]
            field_simp [hℓ.ne']
          · by_cases hE : u = eE
            · rw [hE]
              have h3 : g s((3 : Fin 8), 0) = (y 5)⁻¹ := by
                change (resist16 y (Sym2.map Fin.succ s((3 : Fin 8), 0)))⁻¹ = (y 5)⁻¹
                rw [show Sym2.map Fin.succ s((3 : Fin 8), 0) = edgeSym2 5 by decide +kernel, resist16_edgeSym2]
              have h3E : V' 3 - V' 0 = -(y 5 * Istar) := by linarith [hV0, hV_E]
              have hK3 : KSimple.Adj (3 : Fin 8) 0 := by decide +kernel
              change (if KSimple.Adj (3 : Fin 8) 0 then g s(3, 0) * (V' 3 - V' 0) else 0) = Istar * b eE
              rw [ite_eq_left hK3, h3, h3E]
              simp only [b, Pi.sub_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne (by decide : eE ≠ eD), zero_sub, mul_neg, mul_one]
              field_simp [hm.ne']
            · simp [hK0, hD, hE, b]
        have hN0_sum :
            ∑ v : Fin 7, (if KSimple.Adj u.1.succ v.succ then g s(u.1.succ, v.succ) * (V' u.1.succ - V' v.succ) else 0) =
            (Q *ᵥ (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t)) u - rhs u := by
          have hinc_u : ∑ e ∈ N0Simple.incidenceFinset u.1, g0 e =
              ∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) else 0 :=
            sum_incidenceFinset_eq_sum_adj N0Simple u.1 g0
          have hL :
              (∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) * (V' u.1.succ - V' v.succ) else 0) =
              (∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) else 0) * V' u.1.succ -
              ∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) * V' v.succ else 0 := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
          simp only [hK_succ, show ∀ v : Fin 7, g s(u.1.succ, v.succ) = g0 s(u.1, v) from fun _ => rfl]
          rw [hL, ← hinc_u]
          have hsplit7 :
              ∑ v : Fin 7, (if N0Simple.Adj u.1 v then g0 s(u.1, v) * V' v.succ else 0) =
              rhs u + ∑ t : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))},
                (if N0Simple.Adj u.1 t.1 then g0 s(u.1, t.1) * V' t.1.succ else 0) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin 7 => v ∈ ({0, 1} : Finset (Fin 7)))]
            refine congrArg₂ (· + ·) ?_ ?_
            · rw [show Finset.univ.filter (fun v : Fin 7 => v ∈ ({0, 1} : Finset (Fin 7))) = {0, 1} by decide,
                Finset.sum_pair (by decide)]
              simp [rhs, hV1, hV2]
            · exact Finset.sum_subtype (Finset.univ.filter (fun v : Fin 7 => v ∉ ({0, 1} : Finset (Fin 7))))
                (by intro v; simp) _
          rw [hsplit7]
          have hQ_row : (Q *ᵥ (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t)) u =
              (∑ e ∈ N0Simple.incidenceFinset u.1, g0 e) * V' u.1.succ -
              ∑ t : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))},
                (if N0Simple.Adj u.1 t.1 then g0 s(u.1, t.1) * V' t.1.succ else 0) := by
            have hsubV : (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t) = fun t => V' t.1.succ :=
              funext fun t => (hV_int t).symm
            rw [hsubV]
            simp only [Matrix.mulVec, dotProduct, Q, SimpleGraph.weightedForestLapMatrix_apply]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
            simp only [↓reduceIte]
            have hrest : ∑ t ∈ Finset.univ.erase u,
                (if u = t then ∑ e ∈ N0Simple.incidenceFinset u.1, g0 e
                 else if N0Simple.Adj u.1 t.1 then -g0 s(u.1, t.1) else 0) * V' t.1.succ =
                -(∑ t ∈ Finset.univ.erase u,
                  if N0Simple.Adj u.1 t.1 then g0 s(u.1, t.1) * V' t.1.succ else 0) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun t ht => ?_
              have hne : u ≠ t := (Finset.mem_erase.mp ht).1.symm
              by_cases hadj : N0Simple.Adj u.1 t.1
              · simp [hne, hadj]
              · simp [hne, hadj]
            rw [hrest, ← Finset.add_sum_erase _
              (fun t : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} =>
                if N0Simple.Adj u.1 t.1 then g0 s(u.1, t.1) * V' t.1.succ else 0) (Finset.mem_univ u)]
            simp; ring
          linarith
        have hQ_eq : (Q *ᵥ (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t)) u - rhs u = -(Istar * b u) := by
          have hlin : Q *ᵥ (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t) =
              Q *ᵥ V0 - Istar • (Q *ᵥ (Q⁻¹ *ᵥ b)) := by
            ext k
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun x _ => by ring
          rw [hlin, show Q *ᵥ V0 = rhs by simp [V0, Matrix.mulVec_mulVec, hQQinv],
            show Q *ᵥ (Q⁻¹ *ᵥ b) = b by rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]]
          simp
        rw [hpath_term, hN0_sum, hQ_eq]; ring
    have hvolt := KSimple.harmonic_voltage_eq_twoForest KSimple_connected (by decide)
      (pullN (resist16 y)) hK_pos V' hV2 hV1 hHarm 0
    have hphi_eq : KSimple.forestPoly {2, 1} (pullN (resist16 y)) = phiK y := by
      have : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
      rw [this]; rfl
    rw [hphi_eq] at hvolt
    change KSimple.twoForestToB 2 1 0 (pullN (resist16 y)) = _
    rw [← hvolt, hphiK_eq, hV0]
    have hmul : (y 4 + y 5 + Rres) * Istar = ΔV := mul_div_cancel₀ ΔV hden_pos.ne'
    calc phiN0 y * (y 4 + y 5 + Rres) * (VE + (y 5 + η) * Istar)
        = phiN0 y * ((y 4 + y 5 + Rres) * VE + (y 5 + η) * ((y 4 + y 5 + Rres) * Istar)) := by ring
      _ = phiN0 y * ((y 4 + y 5 + Rres) * VE + (y 5 + η) * ΔV) := by rw [hmul]
  refine ⟨hphiK_eq, huK_eq, ?_⟩
  have hsum := forestPoly_pair_eq_add_twoForestToB KSimple (a := 2) (b := 1) (by decide) 0 (pullN (resist16 y))
  have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
  rw [hpc] at hsum
  change phiK y = uK y + vK y at hsum
  linarith


/-- Product of edge resistances over all 10 edges of `N₀`. -/
theorem prod_edgeFinset_N0 (y : Fin 16 → ℝ) :
    ∏ e ∈ N0Simple.edgeFinset, pullN0 (resist16 y) e =
      y 6 * y 7 * y 8 * y 9 * y 10 * y 11 * y 12 * y 13 * y 14 * y 15 := by
  let f : Fin 10 → Sym2 (Fin 7) := fun k => s((edgeN0 k).1, (edgeN0 k).2)
  have hf_inj : Function.Injective f := by decide +kernel
  have hset : N0Simple.edgeFinset = Finset.univ.image f := by
    ext e; induction e using Sym2.ind with | _ u w =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
      Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨k, hk | hk⟩
      · exact ⟨k, by rw [hk]⟩
      · exact ⟨k, by rw [hk]; exact Sym2.eq_swap⟩
    · rintro ⟨k, hk⟩
      rw [Sym2.eq_iff] at hk
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨k, Or.inl (Prod.ext h1 h2)⟩
      · exact ⟨k, Or.inr (Prod.ext h1 h2)⟩
  rw [hset, Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
  have hval : ∀ k : Fin 10, pullN0 (resist16 y) (f k) = y ⟨k.val + 6, by omega⟩ := by
    intro k
    have he : Sym2.map (fun v : Fin 7 => v.succ.succ) (f k) = edgeSym2 ⟨k.val + 6, by omega⟩ := by
      fin_cases k <;> decide +kernel
    rw [pullN0, he, resist16_edgeSym2]
  simp_rw [hval]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change y 6 * (y 7 * (y 8 * (y 9 * (y 10 * (y 11 * (y 12 * (y 13 * (y 14 * y 15)))))))) = _
  ring

/-- Free-variable helper for the 5 rows of `N0Lap5 *ᵥ v5 = ![yE⁻¹, z⁻¹, 0, 0, 0]` so
`linear_combination` never unfolds `let`-bound network quantities. -/
private lemma N0Lap5_mulVec_gen
    (r s t p h x yE z w U L α β γ d e g k S Tstar v₀ v₁ v₂ v₆ v₈ : ℝ)
    (hS : S = d + e + g) (hT : Tstar = e + (1 + w) / L)
    (hα : α = t / U) (hβ : β = s / U + 1 / p) (hγ : γ = r / U)
    (hd : d = 1 / x + 1 / L) (he : e = 1 / yE) (hg : g = 1 / h + w / L) (hk : k = z / L)
    (hr1 : S * v₀ + d * v₁ + g * v₂ = Tstar)
    (hr2 : d * v₀ + (d + k + α + γ) * v₁ + (-k - γ) * v₂ = 1 / L)
    (hr3 : g * v₀ + (-k - γ) * v₁ + (g + k + β + γ) * v₂ = w / L)
    (hv8_eq : r⁻¹ * v₀ + s⁻¹ * (v₀ + v₁) + t⁻¹ * (v₀ + v₂) = (r⁻¹ + s⁻¹ + t⁻¹) * v₈)
    (hv6_eq : z⁻¹ + w⁻¹ * (v₀ + v₁) + (v₀ + v₂) = (z⁻¹ + w⁻¹ + 1) * v₆)
    (hv8_0 : r⁻¹ * (v₀ - v₈) = -(t / U) * v₁ - (s / U) * v₂)
    (hv8_1 : s⁻¹ * (v₀ + v₁ - v₈) = (t / U + r / U) * v₁ - (r / U) * v₂)
    (hv8_2 : t⁻¹ * (v₀ + v₂ - v₈) = -(r / U) * v₁ + (s / U + r / U) * v₂)
    (hv6_1 : w⁻¹ * (v₀ + v₁ - v₆) = (1 / L) * v₀ + (1 / L + z / L) * v₁ - (z / L) * v₂ - 1 / L)
    (hv6_2 : v₀ + v₂ - v₆ = (w / L) * v₀ - (z / L) * v₁ + (w / L + z / L) * v₂ - w / L) :
    N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, yE⁻¹, z⁻¹, w⁻¹, 1] *ᵥ ![v₀, v₆, v₀ + v₁, v₈, v₀ + v₂] =
      ![yE⁻¹, z⁻¹, 0, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, N0Lap5]
  · have h0 : e * v₀ - α * v₁ - β * v₂ = e := by
      have hsub : (S - d - g) * v₀ + (d - (d + k + α + γ) - (-k - γ)) * v₁ +
          (g - (-k - γ) - (g + k + β + γ)) * v₂ = Tstar - 1 / L - w / L := by
        linear_combination hr1 - hr2 - hr3
      have hT' : Tstar - 1 / L - w / L = e := by rw [hT]; ring
      rw [hS, hT'] at hsub; linear_combination hsub
    simp only [hα, hβ, he, one_div] at h0
    linear_combination hv8_0 + h0
  · linear_combination -hv6_eq
  · simp only [hd, hk, hα, hγ, one_div] at hr2 hv6_1
    linear_combination hr2 + hv8_1 + hv6_1
  · linear_combination -hv8_eq
  · simp only [hg, hk, hβ, hγ, one_div] at hr3 hv6_2
    linear_combination hr3 + hv8_2 + hv6_2

/-- Concrete `N₀` source theorem (`paper.tex` Eq. `eq:source`):
both `Φ = U p M Z_*` and `Δ_V = (B j₁ + C j₂) / Z_*` follow directly from the grounded
`5×5` Laplacian of `N0Simple` via `N0_weightedForestLapMatrix_eq_N0Lap5`, `det_N0Lap5_eq_source`,
and `Reduction.vertex6_schur_and_cramer`. -/
theorem network_N0_source {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) (hy15 : y 15 = 1) :
    let r := y 6; let s := y 7; let t := y 8; let p := y 9; let h := y 10
    let x := y 11; let yE := y 12; let z := y 13; let w := y 14
    let U := Reduction.triU r s t
    let L := Reduction.polyL z w
    let α := t / U; let β := s / U + 1 / p; let γ := r / U
    let d := 1 / x + 1 / L; let e := 1 / yE; let g := 1 / h + w / L; let k := z / L
    let S := d + e + g; let Tstar := e + (1 + w) / L; let M := h * x * yE * L * S
    let A := (d + k - d ^ 2 / S) + α + γ
    let B := (g + k - g ^ 2 / S) + β + γ
    let C := (k + d * g / S) + γ
    let j₁ := 1 / L - d * Tstar / S
    let j₂ := w / L - g * Tstar / S
    let Z := A * B - C ^ 2
    let g0 : Sym2 (Fin 7) → ℝ := fun ed => (pullN0 (resist16 y) ed)⁻¹
    let Q := N0Simple.weightedForestLapMatrix {0, 1} g0
    let eD : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} := ⟨4, by decide⟩
    let eE : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} := ⟨2, by decide⟩
    let rhs : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} → ℝ :=
      fun u => if N0Simple.Adj u.1 0 then g0 s(u.1, 0) else 0
    let V0 := Q⁻¹ *ᵥ rhs
    phiN0 y = U * p * M * Z ∧ V0 eD - V0 eE = (B * j₁ + C * j₂) / Z := by
  intro r s t p h x yE z w U L α β γ d e g k S Tstar M A B C j₁ j₂ Z g0 Q eD eE rhs V0
  have hr : 0 < r := hy 6; have hs : 0 < s := hy 7; have ht : 0 < t := hy 8
  have hp : 0 < p := hy 9; have hh : 0 < h := hy 10; have hx : 0 < x := hy 11
  have hyE : 0 < yE := hy 12; have hz : 0 < z := hy 13; have hw : 0 < w := hy 14
  have hU_pos : 0 < U := by change 0 < r * s + r * t + s * t; positivity
  have hL_pos : 0 < L := by change 0 < z * w + z + w; positivity
  have hS_pos : 0 < S := by
    have : 0 < 1 / x + 1 / L := by positivity
    have : 0 < 1 / yE := by positivity
    have : 0 < 1 / h + w / L := by positivity
    linarith
  have hM_pos : 0 < M := by positivity
  let e5 : Fin 5 ≃ {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} :=
    { toFun := fun i => ⟨⟨i.val + 2, by omega⟩, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun eq => by have := congrArg Fin.val eq; dsimp at this; omega,
               fun eq => by have := congrArg Fin.val eq; dsimp at this; omega⟩⟩
      invFun := fun v => ⟨v.1.val - 2, by
        have hv := v.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        have h0 : v.1.val ≠ 0 := fun eq => hv.1 (Fin.ext eq)
        have h1 : v.1.val ≠ 1 := fun eq => hv.2 (Fin.ext eq)
        omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun v => by
        have hv := v.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        have h0 : v.1.val ≠ 0 := fun eq => hv.1 (Fin.ext eq)
        have h1 : v.1.val ≠ 1 := fun eq => hv.2 (Fin.ext eq)
        ext; dsimp; omega }
  have hQ_eq : Q.submatrix e5 e5 = N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, yE⁻¹, z⁻¹, w⁻¹, 1] :=
    N0_weightedForestLapMatrix_eq_N0Lap5 hy15
  have hphi_eq : phiN0 y = U * p * M * Z := by
    have hpos := pullN0_pos hy
    have hne : ∀ ed ∈ N0Simple.edgeFinset, pullN0 (resist16 y) ed ≠ 0 := fun ed hed => (hpos ed hed).ne'
    rw [phiN0, ← N0Simple.forestPoly_eq_prod_mul_det {0, 1} _ hne, prod_edgeFinset_N0, hy15, mul_one]
    change (r * s * t * p * h * x * yE * z * w) * Q.det = _
    rw [← Matrix.det_submatrix_equiv_self e5, hQ_eq]
    exact det_N0Lap5_eq_source r s t p h x yE z w hr.ne' hs.ne' ht.ne' hp.ne' hh.ne' hx.ne' hyE.ne'
      hz.ne' hw.ne' hU_pos.ne' hL_pos.ne' hS_pos.ne'
  refine ⟨hphi_eq, ?_⟩
  -- Nonvanishing of `Z` follows from positivity of `phiN0 y` (grounded Laplacian is `PosDef`).
  have hg0_pos : ∀ ed ∈ N0Simple.edgeFinset, 0 < g0 ed := fun ed hed => inv_pos.mpr (pullN0_pos hy ed hed)
  have hQ_pd : Q.PosDef := weightedForestLapMatrix_posDef N0Simple N0Simple_connected ⟨0, by simp⟩ g0 hg0_pos
  have hphi_pos : 0 < phiN0 y :=
    forestPoly_pos_of_conn N0Simple N0Simple_connected ⟨0, by simp⟩ _ (pullN0_pos hy)
  have hZ_ne : Z ≠ 0 := by
    intro h0; rw [hphi_eq, h0, mul_zero] at hphi_pos; exact lt_irrefl 0 hphi_pos
  have hsys := (Reduction.vertex6_schur_and_cramer S d g k α β γ Tstar L w hS_pos.ne').2 hZ_ne
  let v₁ := (B * j₁ + C * j₂) / Z
  let v₂ := (C * j₁ + A * j₂) / Z
  let v₀ := (Tstar - d * v₁ - g * v₂) / S
  have hG8_ne : r⁻¹ + s⁻¹ + t⁻¹ ≠ 0 := by positivity
  have hG6_ne : z⁻¹ + w⁻¹ + 1 ≠ 0 := by positivity
  let v₆ := (z⁻¹ + w⁻¹ * (v₀ + v₁) + (v₀ + v₂)) / (z⁻¹ + w⁻¹ + 1)
  let v₈ := (r⁻¹ * v₀ + s⁻¹ * (v₀ + v₁) + t⁻¹ * (v₀ + v₂)) / (r⁻¹ + s⁻¹ + t⁻¹)
  let v5 : Fin 5 → ℝ := ![v₀, v₆, v₀ + v₁, v₈, v₀ + v₂]
  have hU_def : U = r * s + r * t + s * t := rfl
  have hL_def : L = z * w + z + w := rfl
  have hv8_eq : r⁻¹ * v₀ + s⁻¹ * (v₀ + v₁) + t⁻¹ * (v₀ + v₂) = (r⁻¹ + s⁻¹ + t⁻¹) * v₈ := by
    simp only [v₈]; field_simp [hG8_ne]
  have hv6_eq : z⁻¹ + w⁻¹ * (v₀ + v₁) + (v₀ + v₂) = (z⁻¹ + w⁻¹ + 1) * v₆ := by
    simp only [v₆]; field_simp [hG6_ne]
  -- Five compact Schur-reduction identities eliminate `v₆` and `v₈` cleanly (generalized so `ring` is O(1)).
  have heq_U : r⁻¹ + s⁻¹ + t⁻¹ = U / (r * s * t) := by
    rw [hU_def]; field_simp [hr.ne', hs.ne', ht.ne']; ring
  have heq_L : z⁻¹ + w⁻¹ + 1 = L / (z * w) := by
    rw [hL_def]; field_simp [hz.ne', hw.ne']; ring
  have hv8_gen (a b c : ℝ) :
      let v8 := (r⁻¹ * a + s⁻¹ * (a + b) + t⁻¹ * (a + c)) / (r⁻¹ + s⁻¹ + t⁻¹)
      r⁻¹ * (a - v8) = -(t / U) * b - (s / U) * c ∧
      s⁻¹ * (a + b - v8) = (t / U + r / U) * b - (r / U) * c ∧
      t⁻¹ * (a + c - v8) = -(r / U) * b + (s / U + r / U) * c := by
    intro v8; refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [v8]; rw [heq_U]; field_simp [hr.ne', hs.ne', ht.ne', hU_pos.ne']; rw [hU_def]; ring)
  have hv6_gen (a b c : ℝ) :
      let v6 := (z⁻¹ + w⁻¹ * (a + b) + (a + c)) / (z⁻¹ + w⁻¹ + 1)
      w⁻¹ * (a + b - v6) = (1 / L) * a + (1 / L + z / L) * b - (z / L) * c - 1 / L ∧
      a + c - v6 = (w / L) * a - (z / L) * b + (w / L + z / L) * c - w / L := by
    intro v6; refine ⟨?_, ?_⟩ <;>
      (dsimp only [v6]; rw [heq_L]; field_simp [hz.ne', hw.ne', hL_pos.ne']; rw [hL_def]; ring)
  obtain ⟨hv8_0, hv8_1, hv8_2⟩ := hv8_gen v₀ v₁ v₂
  obtain ⟨hv6_1, hv6_2⟩ := hv6_gen v₀ v₁ v₂
  -- Check all 5 rows of `N0Lap5 *ᵥ v5 = ![yE⁻¹, z⁻¹, 0, 0, 0]`!
  have hmv : N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, yE⁻¹, z⁻¹, w⁻¹, 1] *ᵥ v5 =
      ![yE⁻¹, z⁻¹, 0, 0, 0] :=
    N0Lap5_mulVec_gen r s t p h x yE z w U L α β γ d e g k S Tstar v₀ v₁ v₂ v₆ v₈
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsys.1 hsys.2.1 hsys.2.2 hv8_eq hv6_eq hv8_0 hv8_1 hv8_2 hv6_1 hv6_2
  have hrhs_eq : rhs ∘ e5 = ![yE⁻¹, z⁻¹, 0, 0, 0] := by
    ext i
    have hAdj0 : ∀ u : Fin 7, N0Simple.Adj u 0 ↔ u = 2 ∨ u = 3 := by decide +kernel
    fin_cases i
    · change (if N0Simple.Adj 2 0 then g0 s(2, 0) else 0) = yE⁻¹
      rw [ite_eq_left ((hAdj0 2).mpr (Or.inl rfl))]
      change (resist16 y s(4, 2))⁻¹ = (y 12)⁻¹
      rw [show s((4 : Fin 9), 2) = edgeSym2 12 by decide +kernel, resist16_edgeSym2]
    · change (if N0Simple.Adj 3 0 then g0 s(3, 0) else 0) = z⁻¹
      rw [ite_eq_left ((hAdj0 3).mpr (Or.inr rfl))]
      change (resist16 y s(5, 2))⁻¹ = (y 13)⁻¹
      rw [show s((5 : Fin 9), 2) = edgeSym2 13 by decide +kernel, resist16_edgeSym2]
    · change (if N0Simple.Adj 4 0 then g0 s(4, 0) else 0) = 0
      rw [ite_eq_right (by rw [hAdj0]; decide)]
    · change (if N0Simple.Adj 5 0 then g0 s(5, 0) else 0) = 0
      rw [ite_eq_right (by rw [hAdj0]; decide)]
    · change (if N0Simple.Adj 6 0 then g0 s(6, 0) else 0) = 0
      rw [ite_eq_right (by rw [hAdj0]; decide)]
  have hQ_sol : Q *ᵥ (v5 ∘ e5.symm) = rhs := by
    ext u
    have hi := congrFun hmv (e5.symm u)
    rw [← hQ_eq, ← hrhs_eq] at hi
    change ∑ x, Q u x * v5 (e5.symm x) = rhs u
    rw [← Equiv.sum_comp e5]
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hi
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hV0_eq : V0 = v5 ∘ e5.symm := by
    simp only [V0, ← hQ_sol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ_unit, Matrix.one_mulVec]
  rw [hV0_eq]
  change v5 (e5.symm eD) - v5 (e5.symm eE) = v₁
  have heD : e5.symm eD = 2 := by ext; rfl
  have heE : e5.symm eE = 0 := by ext; rfl
  rw [heD, heE]
  simp only [v5, Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue]
  ring

end P837Formal.NetworkComplete
