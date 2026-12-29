import P837Formal.NetworkGraphs

/-!
# Star Identity (`lem:star`, `eq:star`) and Edge-34 Cut (`eq:cut`) on `G`
-/

namespace P837Formal.NetworkComplete

open Finset Matrix Sym2 P837Formal.Graph P837Formal.GraphComplete

/-! ## Lemma 3.1 (`lem:star`, `eq:star`) on the actual graphs `GSimple` and `NSimple` -/

private lemma schur_3x3_embed {ι : Type*} [Fintype ι]
    (D : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix ι (Fin 3) ℝ) (M : Matrix ι ι ℝ)
    (a b c : ℝ) :
    Matrix.of ![![a + b + c, -c, -b], ![-c, D 0 0 + c, D 0 1], ![-b, D 1 0, D 1 1 + b]] -
      (Matrix.of fun u (t : Fin 3) => if t = 0 then 0 else if t = 1 then B u 0 else B u 1)ᵀ * M *
      (Matrix.of fun u (t : Fin 3) => if t = 0 then 0 else if t = 1 then B u 0 else B u 1) =
    Matrix.of ![
      ![a + b + c, -c, -b],
      ![-c, (D - Bᵀ * M * B) 0 0 + c, (D - Bᵀ * M * B) 0 1],
      ![-b, (D - Bᵀ * M * B) 1 0, (D - Bᵀ * M * B) 1 1 + b]] := by
  have hmul : ∀ (s t : Fin 3),
      ((Matrix.of fun u (k : Fin 3) => if k = 0 then 0 else if k = 1 then B u 0 else B u 1)ᵀ * M *
       (Matrix.of fun u (k : Fin 3) => if k = 0 then 0 else if k = 1 then B u 0 else B u 1)) s t =
      match s.val, t.val with
      | 1, 1 => (Bᵀ * M * B) 0 0
      | 1, 2 => (Bᵀ * M * B) 0 1
      | 2, 1 => (Bᵀ * M * B) 1 0
      | 2, 2 => (Bᵀ * M * B) 1 1
      | _, _ => 0 := by
    intro s t
    fin_cases s <;> fin_cases t <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply]
  ext s t
  rw [Matrix.sub_apply, hmul]
  fin_cases s <;> fin_cases t <;> simp [Matrix.sub_apply] <;> ring

/-- Schur complement proof of both identities of `paper.tex` Lemma 3.1 (`eq:star`). -/
theorem star_identity_graph_G {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    GSimple.symanzikPoly 3 (resist16 y) =
      f0 y * (y 1 * y 2 + y 1 * y 3 + y 2 * y 3) +
      (f3 y + f4 y) * y 1 + (f2 y + f4 y) * y 2 + (f2 y + f3 y) * y 3 + qPoly y ∧
    f0 y * qPoly y = f2 y * f3 y + f2 y * f4 y + f3 y * f4 y := by
  classical
  let g : Sym2 (Fin 8) → ℝ := fun e => (pullN (resist16 y) e)⁻¹
  let gG : Sym2 (Fin 9) → ℝ := fun e => (resist16 y e)⁻¹
  have hg_pos : ∀ e ∈ NSimple.edgeFinset, 0 < g e := fun e he => inv_pos.mpr (pullN_pos hy e he)
  let R3 : Finset (Fin 8) := {0, 1, 2}
  let Q0 : Matrix {v : Fin 8 // v ∉ R3} {v : Fin 8 // v ∉ R3} ℝ :=
    NSimple.weightedForestLapMatrix R3 g
  have hQ0_pd : Q0.PosDef := weightedForestLapMatrix_posDef NSimple NSimple_connected ⟨0, by simp [R3]⟩ g hg_pos
  have : Invertible Q0 := Matrix.invertibleOfIsUnitDet Q0 (isUnit_iff_ne_zero.mpr hQ0_pd.det_pos.ne')
  -- Full 8×8 weighted Laplacian of NSimple
  let LN : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun u w =>
    if u = w then ∑ e ∈ NSimple.incidenceFinset u, g e
    else if NSimple.Adj u w then -g s(u, w) else 0
  have hLN_symm : LNᵀ = LN := by
    ext u w
    simp only [LN, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : u = w
    · subst h; simp
    · simp [h, Ne.symm h, NSimple.adj_comm, Sym2.eq_swap]
  have hLN_rowSum : ∀ u : Fin 8, ∑ w : Fin 8, LN u w = 0 := by
    intro u
    have hdiag : ∑ e ∈ NSimple.incidenceFinset u, g e =
        ∑ w : Fin 8, if NSimple.Adj u w then g s(u, w) else 0 := sum_incidenceFinset_eq_sum_adj NSimple u g
    calc ∑ w : Fin 8, LN u w
        = LN u u + ∑ w ∈ Finset.univ.erase u, LN u w := (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
      _ = (∑ w : Fin 8, if NSimple.Adj u w then g s(u, w) else 0) +
            ∑ w ∈ Finset.univ.erase u, (if NSimple.Adj u w then -g s(u, w) else 0) := by
          congr 1
          · simp [LN, hdiag]
          · refine Finset.sum_congr rfl fun w hw => ?_
            simp [LN, (Finset.mem_erase.mp hw).1.symm]
      _ = 0 := by
          rw [← Finset.add_sum_erase _ (fun w => if NSimple.Adj u w then g s(u, w) else 0) (Finset.mem_univ u)]
          simp only [NSimple.loopless.irrefl u, ↓reduceIte, zero_add, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun w _ => by split_ifs <;> ring
  let eInt : Fin 5 ≃ {v : Fin 8 // v ∉ R3} :=
    { toFun := fun i => ⟨⟨i.val + 3, by omega⟩, by
        simp only [R3, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
               fun h => by have := congrArg Fin.val h; dsimp at this; omega,
               fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩⟩
      invFun := fun v => ⟨v.1.val - 3, by
        have h := v.2; simp only [R3, Finset.mem_insert, Finset.mem_singleton, not_or] at h
        have h0 : v.1.val ≠ 0 := fun e => h.1 (Fin.ext e)
        have h1 : v.1.val ≠ 1 := fun e => h.2.1 (Fin.ext e)
        have h2 : v.1.val ≠ 2 := fun e => h.2.2 (Fin.ext e)
        omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun v => by
        have h := v.2; simp only [R3, Finset.mem_insert, Finset.mem_singleton, not_or] at h
        have h0 : v.1.val ≠ 0 := fun e => h.1 (Fin.ext e)
        have h1 : v.1.val ≠ 1 := fun e => h.2.1 (Fin.ext e)
        have h2 : v.1.val ≠ 2 := fun e => h.2.2 (Fin.ext e)
        ext; dsimp; omega }
  let B3 : Matrix {v : Fin 8 // v ∉ R3} (Fin 3) ℝ := Matrix.of fun u t => LN u.1 ⟨t.val, by omega⟩
  let D3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun s t => LN ⟨s.val, by omega⟩ ⟨t.val, by omega⟩
  let S3 : Matrix (Fin 3) (Fin 3) ℝ := D3 - B3ᵀ * Q0⁻¹ * B3
  have hS3_symm : S3ᵀ = S3 := by
    have hD : D3ᵀ = D3 := by ext s t; exact congrFun (congrFun hLN_symm _) _
    have hQ : (Q0⁻¹)ᵀ = Q0⁻¹ := by
      have hQs : Q0ᵀ = Q0 := by
        ext u w
        simp only [Q0, Matrix.transpose_apply, SimpleGraph.weightedForestLapMatrix_apply]
        by_cases h : u = w
        · subst h; simp
        · simp [h, Ne.symm h, NSimple.adj_comm, Sym2.eq_swap]
      rw [Matrix.transpose_nonsing_inv, hQs]
    simp [S3, hD, hQ, Matrix.transpose_mul, Matrix.mul_assoc]
  have hR3_split (f : Fin 8 → ℝ) :
      ∑ w : Fin 8, f w = (∑ t : Fin 3, f ⟨t.val, by omega⟩) + ∑ u : {v : Fin 8 // v ∉ R3}, f u.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin 8 => w ∈ R3)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (Finset.sum_nbij (fun t : Fin 3 => (⟨t.val, by omega⟩ : Fin 8))
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by fin_cases t <;> simp [R3]⟩)
        (fun t₁ _ t₂ _ h => by ext; simpa using congrArg Fin.val h)
        (fun w hw => by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [R3, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact ⟨0, Finset.mem_univ _, rfl⟩
          · exact ⟨1, Finset.mem_univ _, rfl⟩
          · exact ⟨2, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    · exact Finset.sum_subtype (Finset.univ.filter (fun w : Fin 8 => w ∉ R3))
        (by intro w; simp) f
  have hS3_rowSum : ∀ s : Fin 3, S3 s 0 + S3 s 1 + S3 s 2 = 0 := by
    intro s
    have h1Q : Q0 *ᵥ (fun _ => (1 : ℝ)) + B3 *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      ext u
      have hr := hLN_rowSum u.1
      rw [hR3_split] at hr
      change (Q0 *ᵥ fun _ => 1) u + (B3 *ᵥ fun _ => 1) u = 0
      simp only [Matrix.mulVec, dotProduct, mul_one, B3, Matrix.of_apply]
      have hQ_eq : ∑ w : {v : Fin 8 // v ∉ R3}, Q0 u w =
          ∑ w : {v : Fin 8 // v ∉ R3}, LN u.1 w.1 :=
        Finset.sum_congr rfl fun w _ => by
          simp [Q0, SimpleGraph.weightedForestLapMatrix_apply, LN, Subtype.ext_iff]
      rw [hQ_eq]; linarith
    have h1D : B3ᵀ *ᵥ (fun _ => (1 : ℝ)) + D3 *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      ext t
      have hr := hLN_rowSum ⟨t.val, by omega⟩
      rw [hR3_split] at hr
      change (B3ᵀ *ᵥ fun _ => 1) t + (D3 *ᵥ fun _ => 1) t = 0
      simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply, B3, D3, Matrix.of_apply]
      have hB_eq : ∑ u : {v : Fin 8 // v ∉ R3}, LN u.1 ⟨t.val, by omega⟩ =
          ∑ u : {v : Fin 8 // v ∉ R3}, LN ⟨t.val, by omega⟩ u.1 :=
        Finset.sum_congr rfl fun u _ => congrFun (congrFun hLN_symm _) _
      rw [hB_eq]; linarith
    have hmul : S3 *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      have hinv : Q0⁻¹ *ᵥ (B3 *ᵥ fun _ => (1 : ℝ)) = -(fun _ => (1 : ℝ)) := by
        have : B3 *ᵥ (fun _ => (1 : ℝ)) = -(Q0 *ᵥ fun _ => (1 : ℝ)) := eq_neg_of_add_eq_zero_right h1Q
        rw [this, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ0_pd.det_pos.ne'), Matrix.one_mulVec]
      calc S3 *ᵥ (fun _ => (1 : ℝ))
          = D3 *ᵥ (fun _ => 1) - B3ᵀ *ᵥ (Q0⁻¹ *ᵥ (B3 *ᵥ fun _ => 1)) := by
            simp [S3, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = D3 *ᵥ (fun _ => 1) + B3ᵀ *ᵥ (fun _ => 1) := by
            rw [hinv, Matrix.mulVec_neg]; abel
        _ = 0 := by rw [add_comm]; exact h1D
    have := congrFun hmul s
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  let c01 : ℝ := -S3 0 1
  let c02 : ℝ := -S3 0 2
  let c12 : ℝ := -S3 1 2
  have hS01 : S3 0 1 = -c01 := by simp [c01]
  have hS10 : S3 1 0 = -c01 := by rw [← hS3_symm]; exact hS01
  have hS02 : S3 0 2 = -c02 := by simp [c02]
  have hS20 : S3 2 0 = -c02 := by rw [← hS3_symm]; exact hS02
  have hS12 : S3 1 2 = -c12 := by simp [c12]
  have hS21 : S3 2 1 = -c12 := by rw [← hS3_symm]; exact hS12
  have hS00 : S3 0 0 = c01 + c02 := by linarith [hS3_rowSum 0, hS01, hS02]
  have hS11 : S3 1 1 = c01 + c12 := by linarith [hS3_rowSum 1, hS10, hS12]
  have hS22 : S3 2 2 = c02 + c12 := by linarith [hS3_rowSum 2, hS20, hS21]
  set PN := ∏ e ∈ NSimple.edgeFinset, pullN (resist16 y) e
  have hq_eq : qPoly y = PN * Q0.det :=
    (NSimple.forestPoly_eq_prod_mul_det R3 (pullN (resist16 y)) (fun e he => (pullN_pos hy e he).ne')).symm
  have hq_ne : qPoly y ≠ 0 := (qPoly_pos hy).ne'
  -- Express pairwise forest polynomials via 1×1 Schur complements of Q0
  have hpair_det : ∀ (t : Fin 3),
      (NSimple.weightedForestLapMatrix (R3.erase ⟨t.val, by omega⟩) g).det = Q0.det * S3 t t := by
    intro t
    let tv : Fin 8 := ⟨t.val, by omega⟩
    let Rt := R3.erase tv
    let e : ({v : Fin 8 // v ∉ R3} ⊕ Unit) ≃ {v : Fin 8 // v ∉ Rt} :=
      { toFun := Sum.elim (fun u => ⟨u.1, fun hm => u.2 (Finset.mem_of_mem_erase hm)⟩)
          (fun _ => ⟨tv, Finset.notMem_erase tv R3⟩)
        invFun := fun u => if h : u.1 = tv then Sum.inr () else
          Sum.inl ⟨u.1, fun hm => h (by
            have hn := u.2; simp only [Rt, Finset.mem_erase, not_and] at hn
            by_contra hne; exact hn hne hm)⟩
        left_inv := fun s => by
          rcases s with u | ⟨⟩
          · have hne : u.1 ≠ tv := fun h => u.2 (by rw [h]; fin_cases t <;> simp [tv, R3])
            simp [hne]
          · simp
        right_inv := fun u => by
          by_cases h : u.1 = tv
          · ext; simp [h]
          · ext; simp [h] }
    let B1 : Matrix {v : Fin 8 // v ∉ R3} Unit ℝ := Matrix.of fun u _ => B3 u t
    let D1 : Matrix Unit Unit ℝ := Matrix.of fun _ _ => D3 t t
    have hblk : (NSimple.weightedForestLapMatrix Rt g).submatrix e e =
        Matrix.fromBlocks Q0 B1 B1ᵀ D1 := by
      ext (u | ⟨⟩) (w | ⟨⟩)
      · simp [e, Q0, SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff]
      · simp [e, B1, B3, LN, tv, SimpleGraph.weightedForestLapMatrix_apply,
          show u.1 ≠ ⟨t.val, by omega⟩ from fun h => u.2 (by rw [h]; fin_cases t <;> simp [R3])]
      · simp [e, B1, B3, LN, tv, SimpleGraph.weightedForestLapMatrix_apply,
          show (⟨t.val, by omega⟩ : Fin 8) ≠ w.1 from fun h => w.2 (by rw [← h]; fin_cases t <;> simp [R3]),
          show w.1 ≠ (⟨t.val, by omega⟩ : Fin 8) from fun h => w.2 (by rw [h]; fin_cases t <;> simp [R3]),
          NSimple.adj_comm, Sym2.eq_swap]
      · simp [e, D1, D3, LN, tv, SimpleGraph.weightedForestLapMatrix_apply]
    rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks₁₁ Q0 B1 B1ᵀ D1]
    congr 1
    simp [Matrix.det_unique, S3, D1, B1, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
  have hF12 : f2 y + f3 y = qPoly y * (c01 + c02) := by
    have he1 : R3.erase 0 = ({1, 2} : Finset (Fin 8)) := by decide
    have hsum := (forestPoly_pair_eq_add_twoForestToB NSimple (a := 2) (b := 1) (by decide) 0 (pullN (resist16 y)))
    have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
    rw [hpc] at hsum
    rw [← show f2 y = NSimple.twoForestToB 2 1 0 (pullN (resist16 y)) from rfl,
        ← show f3 y = NSimple.twoForestToB 1 2 0 (pullN (resist16 y)) from rfl] at hsum
    have hpd0 : (NSimple.weightedForestLapMatrix (R3.erase 0) g).det = Q0.det * S3 0 0 := by
      simpa using hpair_det 0
    rw [← hsum, ← NSimple.forestPoly_eq_prod_mul_det {1, 2} (pullN (resist16 y))
      (fun e he => (pullN_pos hy e he).ne'), ← he1, hpd0, hS00, hq_eq]
    ring
  have hF02 : f2 y + f4 y = qPoly y * (c01 + c12) := by
    have he1 : R3.erase 1 = ({0, 2} : Finset (Fin 8)) := by decide
    have hsum := forestPoly_pair_eq_add_twoForestToB NSimple (a := 2) (b := 0) (by decide) 1 (pullN (resist16 y))
    have hpc : ({2, 0} : Finset (Fin 8)) = {0, 2} := by decide
    rw [hpc, twoForestToB_swap_partition NSimple (by decide) (by decide) (by decide)] at hsum
    rw [← show f2 y = NSimple.twoForestToB 2 1 0 (pullN (resist16 y)) from rfl,
        ← show f4 y = NSimple.twoForestToB 0 2 1 (pullN (resist16 y)) from rfl] at hsum
    have hpd1 : (NSimple.weightedForestLapMatrix (R3.erase 1) g).det = Q0.det * S3 1 1 := by
      simpa using hpair_det 1
    rw [← hsum, ← NSimple.forestPoly_eq_prod_mul_det {0, 2} (pullN (resist16 y))
      (fun e he => (pullN_pos hy e he).ne'), ← he1, hpd1, hS11, hq_eq]
    ring
  have hF01 : f3 y + f4 y = qPoly y * (c02 + c12) := by
    have he1 : R3.erase 2 = ({0, 1} : Finset (Fin 8)) := by decide
    have hsum := forestPoly_pair_eq_add_twoForestToB NSimple (a := 1) (b := 0) (by decide) 2 (pullN (resist16 y))
    have hpc : ({1, 0} : Finset (Fin 8)) = {0, 1} := by decide
    rw [hpc, twoForestToB_swap_partition NSimple (by decide) (by decide) (by decide),
      twoForestToB_swap_partition NSimple (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)] at hsum
    rw [← show f3 y = NSimple.twoForestToB 1 2 0 (pullN (resist16 y)) from rfl,
        ← show f4 y = NSimple.twoForestToB 0 2 1 (pullN (resist16 y)) from rfl] at hsum
    have hpd2 : (NSimple.weightedForestLapMatrix (R3.erase 2) g).det = Q0.det * S3 2 2 := by
      simpa using hpair_det 2
    rw [← hsum, ← NSimple.forestPoly_eq_prod_mul_det {0, 1} (pullN (resist16 y))
      (fun e he => (pullN_pos hy e he).ne'), ← he1, hpd2, hS22, hq_eq]
    ring
  have hrec := Network.recover_two_forest (f2 y) (f3 y) (f4 y)
    (qPoly y * (c02 + c12)) (qPoly y * (c01 + c12)) (qPoly y * (c01 + c02))
    (by linarith [hF01]) (by linarith [hF02]) (by linarith [hF12])
  have hf2_eq' : f2 y = qPoly y * c01 := by linarith [hrec.1]
  have hf3_eq' : f3 y = qPoly y * c02 := by linarith [hrec.2.1]
  have hf4_eq' : f4 y = qPoly y * c12 := by linarith [hrec.2.2]
  -- Express f0 = PN * det(Q0) * det(S3_{01})
  have hf0_eq : f0 y = qPoly y * (c01 * c02 + c01 * c12 + c02 * c12) := by
    let e : ({v : Fin 8 // v ∉ R3} ⊕ Fin 2) ≃ {v : Fin 8 // v ≠ (2 : Fin 8)} :=
      { toFun := Sum.elim (fun u => ⟨u.1, fun h => u.2 (by simp [R3, h])⟩)
          (fun t => ⟨⟨t.val, by omega⟩, by fin_cases t <;> decide⟩)
        invFun := fun u =>
          if h0 : u.1 = 0 then Sum.inr 0
          else if h1 : u.1 = 1 then Sum.inr 1
          else Sum.inl ⟨u.1, by simp [R3, h0, h1, u.2]⟩
        left_inv := fun s => by
          rcases s with u | t
          · have h0 : u.1 ≠ 0 := fun h => u.2 (by simp [R3, h])
            have h1 : u.1 ≠ 1 := fun h => u.2 (by simp [R3, h])
            simp [h0, h1]
          · fin_cases t <;> simp
        right_inv := fun u => by
          by_cases h0 : u.1 = 0
          · ext; simp [h0]
          · by_cases h1 : u.1 = 1
            · ext; simp [h1]
            · ext; simp [h0, h1] }
    let B2 : Matrix {v : Fin 8 // v ∉ R3} (Fin 2) ℝ := Matrix.of fun u t => B3 u (Fin.castSucc t)
    let D2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s t => D3 (Fin.castSucc s) (Fin.castSucc t)
    have hblk : (NSimple.weightedReducedLapMatrix 2 g).submatrix e e =
        Matrix.fromBlocks Q0 B2 B2ᵀ D2 := by
      ext (u | s) (w | t)
      · simp [e, Q0, SimpleGraph.weightedReducedLapMatrix_apply,
          SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff]
      · simp [e, B2, B3, LN, SimpleGraph.weightedReducedLapMatrix_apply,
          show u.1 ≠ ⟨t.val, by omega⟩ from fun h => u.2 (by rw [h]; fin_cases t <;> simp [R3])]
      · simp [e, B2, B3, LN, SimpleGraph.weightedReducedLapMatrix_apply,
          show (⟨s.val, by omega⟩ : Fin 8) ≠ w.1 from fun h => w.2 (by rw [← h]; fin_cases s <;> simp [R3]),
          show w.1 ≠ (⟨s.val, by omega⟩ : Fin 8) from fun h => w.2 (by rw [h]; fin_cases s <;> simp [R3]),
          NSimple.adj_comm, Sym2.eq_swap]
      · fin_cases s <;> fin_cases t <;>
          simp [e, D2, D3, LN, SimpleGraph.weightedReducedLapMatrix_apply]
    have hdet : (NSimple.weightedReducedLapMatrix 2 g).det =
        Q0.det * (c01 * c02 + c01 * c12 + c02 * c12) := by
      rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks₁₁ Q0 B2 B2ᵀ D2]
      congr 1
      have hsch : (D2 - B2ᵀ * Q0⁻¹ * B2) = Matrix.of ![![S3 0 0, S3 0 1], ![S3 1 0, S3 1 1]] := by
        ext s t; fin_cases s <;> fin_cases t <;>
          simp [S3, D2, B2, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Matrix.invOf_eq_nonsing_inv, hsch, Matrix.det_fin_two]
      simp [hS00, hS01, hS10, hS11]; ring
    rw [show f0 y = NSimple.symanzikPoly 2 (pullN (resist16 y)) from rfl,
      ← NSimple.symanzikPoly_eq_prod_mul_det 2 (pullN (resist16 y))
        (fun e he => (pullN_pos hy e he).ne'), hdet, hq_eq]
    ring
  refine ⟨?_, Network.star_from_conductances (f0 y) (f2 y) (f3 y) (f4 y) (qPoly y)
    c12 c02 c01 hf2_eq' hf3_eq' hf4_eq' (by rw [hf0_eq]; ring)⟩
  -- Part 1: Schur complement of Q0 in GSimple.weightedReducedLapMatrix 3 gG
  let g2 : ℝ := (y 1)⁻¹; let g3 : ℝ := (y 2)⁻¹; let g4 : ℝ := (y 3)⁻¹
  let eG : ({v : Fin 8 // v ∉ R3} ⊕ Fin 3) ≃ {v : Fin 9 // v ≠ (3 : Fin 9)} :=
    { toFun := Sum.elim (fun u => ⟨u.1.succ, fun h => u.2 (by
          have : u.1 = 2 := Fin.succ_injective _ h; simp [R3, this])⟩)
        (fun t => ⟨⟨t.val, by omega⟩, by fin_cases t <;> decide⟩)
      invFun := fun u =>
        if h0 : u.1 = 0 then Sum.inr 0
        else if h1 : u.1 = 1 then Sum.inr 1
        else if h2 : u.1 = 2 then Sum.inr 2
        else Sum.inl ⟨u.1.pred h0, by
          simp only [R3, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => h1 (by have := congrArg Fin.succ h; simpa using this),
            fun h => h2 (by have := congrArg Fin.succ h; simpa using this),
            fun h => u.2 (by have := congrArg Fin.succ h; simpa using this)⟩⟩
      left_inv := fun s => by
        rcases s with u | t
        · have h0 : u.1.succ ≠ 0 := Fin.succ_ne_zero _
          have h1 : u.1.succ ≠ 1 := fun h => u.2 (by
            have : u.1 = 0 := Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm); simp [R3, this])
          have h2 : u.1.succ ≠ 2 := fun h => u.2 (by
            have : u.1 = 1 := Fin.succ_injective _ (h.trans Fin.succ_one_eq_two.symm); simp [R3, this])
          simp [h0, h1, h2]
        · fin_cases t <;> simp
      right_inv := fun u => by
        by_cases h0 : u.1 = 0
        · ext; simp [h0]
        · by_cases h1 : u.1 = 1
          · ext; simp [h1]
          · by_cases h2 : u.1 = 2
            · ext; simp [h2]
            · ext; simp [h0, h1, h2] }
  let BG : Matrix {v : Fin 8 // v ∉ R3} (Fin 3) ℝ :=
    Matrix.of fun u t => if t = 0 then 0 else if t = 1 then B3 u 0 else B3 u 1
  let DG : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![g2 + g3 + g4, -g4,       -g3],
    ![-g4,          D3 0 0 + g4, D3 0 1],
    ![-g3,          D3 1 0,    D3 1 1 + g3]
  ]
  have hblkG : (GSimple.weightedReducedLapMatrix 3 gG).submatrix eG eG =
      Matrix.fromBlocks Q0 BG BGᵀ DG := by
    ext (u | s) (w | t)
    · -- Non-terminal to non-terminal: GSimple matches NSimple identically!
      simp only [eG, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Q0, SimpleGraph.weightedReducedLapMatrix_apply,
        SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff, Fin.succ_inj]
      by_cases huw : u.1 = w.1
      · have heq_sub : u = w := Subtype.ext huw
        subst heq_sub; simp only [↓reduceIte]
        rw [sum_incidenceFinset_eq_sum_adj GSimple u.1.succ gG,
            sum_incidenceFinset_eq_sum_adj NSimple u.1 g, Fin.sum_univ_succ]
        have hnot0 : ¬ GSimple.Adj u.1.succ 0 := fun h => u.2 (G_adj_zero_mem u.1 h.symm)
        simp only [hnot0, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun v _ => by simp only [G_adj_succ_iff_N]; rfl
      · simp only [huw, ↓reduceIte]
        have hadj_iff : GSimple.Adj u.1.succ w.1.succ ↔ NSimple.Adj u.1 w.1 :=
          G_adj_succ_iff_N u.1 w.1
        simp [hadj_iff, g, gG, pullN]
    · -- Non-terminal to {0, 1, 2}
      fin_cases t <;> simp [eG, BG, B3, LN, g, gG, pullN, SimpleGraph.weightedReducedLapMatrix_apply]
      · have hnot : ¬ GSimple.Adj u.1.succ 0 := fun h => u.2 (G_adj_zero_mem u.1 h.symm)
        simp [hnot]
      · have hadj : GSimple.Adj u.1.succ 1 ↔ NSimple.Adj u.1 0 := G_adj_succ_iff_N u.1 0
        have hne : u.1 ≠ 0 := fun h => u.2 (by simp [R3, h])
        simp [hadj, hne, show u.1.succ ≠ (1 : Fin 9) from fun h => hne (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))]
      · have hadj : GSimple.Adj u.1.succ 2 ↔ NSimple.Adj u.1 1 := G_adj_succ_iff_N u.1 1
        have hne : u.1 ≠ 1 := fun h => u.2 (by simp [R3, h])
        simp [hadj, hne, show u.1.succ ≠ (2 : Fin 9) from fun h => hne (Fin.succ_injective _ (h.trans Fin.succ_one_eq_two.symm))]
    · -- {0, 1, 2} to non-terminal (transpose)
      fin_cases s <;> simp [eG, BG, B3, LN, g, gG, pullN, SimpleGraph.weightedReducedLapMatrix_apply]
      · have hnot : ¬ GSimple.Adj 0 w.1.succ := fun h => w.2 (G_adj_zero_mem w.1 h)
        simp [hnot, (Fin.succ_ne_zero _).symm]
      · have hadj : GSimple.Adj 1 w.1.succ ↔ NSimple.Adj 0 w.1 := G_adj_succ_iff_N 0 w.1
        have hne : w.1 ≠ 0 := fun h => w.2 (by simp [R3, h])
        simp [hadj, hne, NSimple.adj_comm,
          show (1 : Fin 9) ≠ w.1.succ from fun h => hne (Fin.succ_injective _ (h.symm.trans Fin.succ_zero_eq_one.symm)),
          Sym2.eq_swap]
      · have hadj : GSimple.Adj 2 w.1.succ ↔ NSimple.Adj 1 w.1 := G_adj_succ_iff_N 1 w.1
        have hne : w.1 ≠ 1 := fun h => w.2 (by simp [R3, h])
        simp [hadj, hne, NSimple.adj_comm,
          show (2 : Fin 9) ≠ w.1.succ from fun h => hne (Fin.succ_injective _ (h.symm.trans Fin.succ_one_eq_two.symm)),
          Sym2.eq_swap]
    · -- {0, 1, 2} to {0, 1, 2}: explicit 3×3 block
      have hG_inc (u : Fin 9) : ∑ e ∈ GSimple.incidenceFinset u, gG e =
          ∑ w : Fin 9, if GSimple.Adj u w then gG s(u, w) else 0 := sum_incidenceFinset_eq_sum_adj GSimple u gG
      have hN_inc (u : Fin 8) : ∑ e ∈ NSimple.incidenceFinset u, g e =
          ∑ w : Fin 8, if NSimple.Adj u w then g s(u, w) else 0 := sum_incidenceFinset_eq_sum_adj NSimple u g
      have hG_edge (i : Fin 16) : gG (edgeSym2 i) = (y i)⁻¹ := by
        simp only [gG, resist16_edgeSym2]
      fin_cases s <;> fin_cases t <;>
        simp only [eG, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₂, DG, D3, LN, Matrix.of_apply,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.mk_zero, Fin.mk_one,
          Matrix.cons_val,
          SimpleGraph.weightedReducedLapMatrix_apply, Subtype.ext_iff,
          Fin.ext_iff, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff]
      · change (∑ e ∈ GSimple.incidenceFinset 0, gG e) = g2 + g3 + g4
        rw [hG_inc, ← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun w : Fin 9 => GSimple.Adj 0 w) = ({1, 2, 3} : Finset (Fin 9)) := by
          decide +kernel
        rw [hflt]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          show (1 : Fin 9) ≠ 2 by decide, show (1 : Fin 9) ≠ 3 by decide,
          show (2 : Fin 9) ≠ 3 by decide, or_self, not_false_eq_true]
        rw [show s((0 : Fin 9), 1) = edgeSym2 3 from by decide +kernel,
          show s((0 : Fin 9), 2) = edgeSym2 2 from by decide +kernel,
          show s((0 : Fin 9), 3) = edgeSym2 1 from by decide +kernel,
          hG_edge, hG_edge, hG_edge]
        simp [g2, g3, g4]; ring
      · change (if GSimple.Adj 0 1 then -gG s(0, 1) else 0) = -g4
        rw [ite_eq_left (by decide +kernel : GSimple.Adj 0 1),
          show s(0, 1) = edgeSym2 3 from by decide +kernel, hG_edge]
      · change (if GSimple.Adj 0 2 then -gG s(0, 2) else 0) = -g3
        rw [ite_eq_left (by decide +kernel : GSimple.Adj 0 2),
          show s(0, 2) = edgeSym2 2 from by decide +kernel, hG_edge]
      · change (if GSimple.Adj 1 0 then -gG s(1, 0) else 0) = -g4
        rw [ite_eq_left (by decide +kernel : GSimple.Adj 1 0),
          show s(1, 0) = edgeSym2 3 from by decide +kernel, hG_edge]
      · change (∑ e ∈ GSimple.incidenceFinset 1, gG e) = (∑ e ∈ NSimple.incidenceFinset 0, g e) + g4
        rw [hG_inc, hN_inc, Fin.sum_univ_succ]
        have h10 : GSimple.Adj 1 0 := by decide +kernel
        have h1s : ∀ w : Fin 8, GSimple.Adj 1 w.succ ↔ NSimple.Adj 0 w := G_adj_succ_iff_N 0
        simp only [h10, ↓reduceIte, h1s]
        rw [show s(1, 0) = edgeSym2 3 from by decide +kernel, hG_edge]
        have htail : ∑ w : Fin 8, (if NSimple.Adj 0 w then gG s(1, w.succ) else 0) =
            ∑ w : Fin 8, (if NSimple.Adj 0 w then g s(0, w) else 0) := rfl
        rw [htail]; simp only [g4]; ring
      · change (if GSimple.Adj 1 2 then -gG s(1, 2) else 0) = if NSimple.Adj 0 1 then -g s(0, 1) else 0
        have h12 : GSimple.Adj 1 2 ↔ NSimple.Adj 0 1 := G_adj_succ_iff_N 0 1
        simp only [h12]; rfl
      · change (if GSimple.Adj 2 0 then -gG s(2, 0) else 0) = -g3
        rw [ite_eq_left (by decide +kernel : GSimple.Adj 2 0),
          show s(2, 0) = edgeSym2 2 from by decide +kernel, hG_edge]
      · change (if GSimple.Adj 2 1 then -gG s(2, 1) else 0) = if NSimple.Adj 1 0 then -g s(1, 0) else 0
        have h21 : GSimple.Adj 2 1 ↔ NSimple.Adj 1 0 := G_adj_succ_iff_N 1 0
        simp only [h21]; rfl
      · change (∑ e ∈ GSimple.incidenceFinset 2, gG e) = (∑ e ∈ NSimple.incidenceFinset 1, g e) + g3
        rw [hG_inc, hN_inc, Fin.sum_univ_succ]
        have h20 : GSimple.Adj 2 0 := by decide +kernel
        have h2s : ∀ w : Fin 8, GSimple.Adj 2 w.succ ↔ NSimple.Adj 1 w := G_adj_succ_iff_N 1
        simp only [h20, ↓reduceIte, h2s]
        rw [show s(2, 0) = edgeSym2 2 from by decide +kernel, hG_edge]
        have htail : ∑ w : Fin 8, (if NSimple.Adj 1 w then gG s(2, w.succ) else 0) =
            ∑ w : Fin 8, (if NSimple.Adj 1 w then g s(1, w) else 0) := rfl
        rw [htail]; simp only [g3]; ring
  have hdetG : (GSimple.weightedReducedLapMatrix 3 gG).det =
      Q0.det * (Matrix.of ![
        ![g2 + g3 + g4, -g4, -g3],
        ![-g4, S3 0 0 + g4, S3 0 1],
        ![-g3, S3 1 0, S3 1 1 + g3]
      ]).det := by
    rw [← Matrix.det_submatrix_equiv_self eG, hblkG, Matrix.det_fromBlocks₁₁ Q0 BG BGᵀ DG,
      Matrix.invOf_eq_nonsing_inv]
    congr 1
    exact congrArg Matrix.det (schur_3x3_embed D3 B3 Q0⁻¹ g2 g3 g4)
  rw [← GSimple.symanzikPoly_eq_prod_mul_det 3 (resist16 y)
      (fun e he => by
        obtain ⟨i, hi⟩ := (mem_edgeSet_iff _).mp (GSimple.mem_edgeFinset.mp he)
        rw [← hi, resist16_edgeSym2]; exact (hy i).ne'),
    prod_edgeFinset_G, hdetG]
  have hdet3 : (Matrix.of ![
      ![g2 + g3 + g4, -g4, -g3],
      ![-g4, S3 0 0 + g4, S3 0 1],
      ![-g3, S3 1 0, S3 1 1 + g3]
    ]).det =
      g2 * g3 * g4 + (c01 + c02) * g2 * g3 + (c01 + c12) * g2 * g4 + (c02 + c12) * g3 * g4 +
        (c01 * c02 + c01 * c12 + c02 * c12) * (g2 + g3 + g4) := by
    rw [Matrix.det_fin_three]
    simp [hS00, hS01, hS10, hS11]
    ring
  rw [hdet3]
  have h1 : y 1 * y 2 * y 3 * PN * Q0.det = y 1 * y 2 * y 3 * qPoly y := by rw [hq_eq]; ring
  rw [← mul_assoc, h1]
  simp only [g2, g3, g4]
  have hy1 := (hy 1).ne'; have hy2 := (hy 2).ne'; have hy3 := (hy 3).ne'
  rw [hf0_eq, hf2_eq', hf3_eq', hf4_eq']
  field_simp [hy1, hy2, hy3]
  ring

/-! ## Edge `34` cut (`eq:cut`) and vertex-`2` path reduction (`eq:five`) -/

theorem eq_cut_graph_G {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    f2 y = y 0 * uK y ∧ f3 y = y 0 * vK y ∧ f0 y = y 0 * psiK y + uK y + vK y := by
  classical
  have hN_pos := pullN_pos hy
  have hK_pos : ∀ e ∈ KSimple.edgeFinset, 0 < pullN (resist16 y) e := fun e he =>
    hN_pos e (by rw [edgeFinset_N_eq_insert_K]; exact Finset.mem_insert_of_mem he)
  -- Helper: any {1,2}-rooted forest of NSimple avoids edge s(1,2)
  have hbij_12 : ∀ (b a v : Fin 8), ({a, b} : Finset (Fin 8)) = {1, 2} →
      NSimple.twoForestToB a b v (pullN (resist16 y)) =
        y 0 * KSimple.twoForestToB a b v (pullN (resist16 y)) := by
    intro b a v hpair
    unfold SimpleGraph.twoForestToB
    rw [Finset.mul_sum]
    refine Finset.sum_nbij id ?_ (fun _ _ _ _ h => h) ?_ ?_
    · intro F hF
      rw [NSimple.mem_rootedForests_iff] at hF
      rw [KSimple.mem_rootedForests_iff]
      refine ⟨fun e he => ?_, hF.2.1, hF.2.2⟩
      have hne : e ≠ s(1, 2) := by
        intro heq; subst heq
        have hadj : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 (Fin 8)))).Adj 1 2 := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, by decide⟩
        have h12 := hF.2.2 1 (by rw [hpair]; simp) 2 (by rw [hpair]; simp) hadj.reachable
        exact absurd h12 (by decide)
      have hm := NSimple.mem_edgeFinset.mpr (hF.1 he)
      rw [edgeFinset_N_eq_insert_K, Finset.mem_insert] at hm
      exact KSimple.mem_edgeFinset.mp (hm.resolve_left hne)
    · intro F hF
      have hF' := (KSimple.mem_rootedForests_iff _).mp (Finset.mem_coe.mp hF)
      refine ⟨F, Finset.mem_coe.mpr ((NSimple.mem_rootedForests_iff _).mpr ⟨fun e he => ?_, hF'.2.1, hF'.2.2⟩), rfl⟩
      exact NSimple.mem_edgeFinset.mp (by
        rw [edgeFinset_N_eq_insert_K]
        exact Finset.mem_insert_of_mem (KSimple.mem_edgeFinset.mpr (hF'.1 he)))
    · intro F hF
      dsimp only [id]
      by_cases hvb : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 (Fin 8)))).Reachable v b
      · rw [ite_eq_left hvb, ite_eq_left hvb]
        have hnot12 : (s(1, 2) : Sym2 (Fin 8)) ∉ F.1 := fun hm => by
          have hrf := (NSimple.mem_rootedForests_iff _).mp hF
          have hadj : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 (Fin 8)))).Adj 1 2 := by
            rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hm, by decide⟩
          exact absurd (hrf.2.2 1 (by rw [hpair]; simp) 2 (by rw [hpair]; simp) hadj.reachable) (by decide)
        have hsdiff : NSimple.edgeFinset \ F.1 = insert s(1, 2) (KSimple.edgeFinset \ F.1) := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_insert, edgeFinset_N_eq_insert_K]
          constructor
          · rintro ⟨rfl | hK, hF'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hK, hF'⟩
          · rintro (rfl | ⟨hK, hF'⟩)
            · exact ⟨Or.inl rfl, hnot12⟩
            · exact ⟨Or.inr hK, hF'⟩
        have hnot_s : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.edgeFinset \ F.1 := fun hm =>
          (by rw [KSimple.mem_edgeFinset]; decide : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.edgeFinset)
            (Finset.mem_sdiff.mp hm).1
        refine (Finset.prod_congr (s₂ := insert s(1, 2) (KSimple.edgeFinset \ F.1))
          (by ext e; simpa [Finset.mem_sdiff, Finset.mem_insert] using
            show e ∈ NSimple.edgeFinset \ F.1 ↔ e ∈ insert s(1, 2) (KSimple.edgeFinset \ F.1) from by rw [hsdiff])
          fun _ _ => rfl).trans ?_
        rw [Finset.prod_insert hnot_s, show pullN (resist16 y) s(1, 2) = y 0 from resist16_edgeSym2 y 0]
        exact congrArg (y 0 * ·) (Finset.prod_congr (by ext e; simp) fun _ _ => rfl)
      · rw [ite_eq_right hvb, ite_eq_right hvb, mul_zero]
  refine ⟨hbij_12 1 2 0 (by decide), hbij_12 2 1 0 (by decide), ?_⟩
  -- Part 3: f0 = y0 * psiK + uK + vK via rank-1 update LN2 = LK2 + (y0)⁻¹ e₁ e₁ᵀ
  let g : Sym2 (Fin 8) → ℝ := fun e => (pullN (resist16 y) e)⁻¹
  let LN2 := NSimple.weightedReducedLapMatrix 2 g
  let LK2 := KSimple.weightedReducedLapMatrix 2 g
  let e : ({v : Fin 8 // v ∉ ({1, 2} : Finset (Fin 8))} ⊕ Unit) ≃ {v : Fin 8 // v ≠ (2 : Fin 8)} :=
    { toFun := Sum.elim (fun u => ⟨u.1, fun h => u.2 (by simp [h])⟩) (fun _ => ⟨1, by decide⟩)
      invFun := fun u => if h : u.1 = 1 then Sum.inr () else Sum.inl ⟨u.1, by simp [h, u.2]⟩
      left_inv := fun s => by
        rcases s with u | ⟨⟩
        · simp [show u.1 ≠ 1 from fun h => u.2 (by simp [h])]
        · simp
      right_inv := fun u => by
        by_cases h : u.1 = 1
        · ext; simp [h]
        · ext; simp [h] }
  let Q12 := KSimple.weightedForestLapMatrix {1, 2} g
  let b1 : Matrix {v : Fin 8 // v ∉ ({1, 2} : Finset (Fin 8))} Unit ℝ :=
    Matrix.of fun u _ => LK2 ⟨u.1, fun h => u.2 (by simp [h])⟩ ⟨1, by decide⟩
  let d1 : ℝ := LK2 ⟨1, by decide⟩ ⟨1, by decide⟩
  have hLK_blk : LK2.submatrix e e = Matrix.fromBlocks Q12 b1 b1ᵀ (Matrix.of fun _ _ => d1) := by
    ext (u | ⟨⟩) (w | ⟨⟩) <;>
      simp [e, LK2, Q12, b1, d1, SimpleGraph.weightedReducedLapMatrix_apply,
        SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff,
        show ∀ v : {v : Fin 8 // v ∉ ({1, 2} : Finset (Fin 8))}, v.1 ≠ 1 from fun v h => v.2 (by simp [h]),
        show ∀ v : {v : Fin 8 // v ∉ ({1, 2} : Finset (Fin 8))}, (1 : Fin 8) ≠ v.1 from fun v h => v.2 (by simp [← h]),
        KSimple.adj_comm, Sym2.eq_swap]
  have hLN_blk : LN2.submatrix e e = Matrix.fromBlocks Q12 b1 b1ᵀ (Matrix.of fun _ _ => d1 + (y 0)⁻¹) := by
    ext (u | ⟨⟩) (w | ⟨⟩)
    · simp only [e, LN2, Q12, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, SimpleGraph.weightedReducedLapMatrix_apply,
        SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff]
      by_cases huw : u.1 = w.1
      · have heq_sub : u = w := Subtype.ext huw
        subst heq_sub; simp only [↓reduceIte]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e'; simp only [SimpleGraph.mem_incidenceFinset]
        constructor
        · rintro ⟨heN, hmem⟩
          have hm' : e' ∈ NSimple.edgeFinset := NSimple.mem_edgeFinset.mpr heN
          rw [edgeFinset_N_eq_insert_K, Finset.mem_insert] at hm'
          rcases hm' with rfl | hK
          · exfalso; rcases Sym2.mem_iff.mp hmem with hu | hu <;> exact u.2 (by simp [hu])
          · exact ⟨KSimple.mem_edgeFinset.mp hK, hmem⟩
        · rintro ⟨hK, hmem⟩
          exact ⟨NSimple.mem_edgeFinset.mp (by
            rw [edgeFinset_N_eq_insert_K]
            exact Finset.mem_insert_of_mem (KSimple.mem_edgeFinset.mpr hK)), hmem⟩
      · simp only [huw, ↓reduceIte]
        have hadj : NSimple.Adj u.1 w.1 ↔ KSimple.Adj u.1 w.1 := by
          simp only [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
            edgeFinset_N_eq_insert_K, Finset.mem_insert]
          constructor
          · rintro (heq | hK)
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact u.2 (by simp [h1])
            · exact hK
          · exact Or.inr
        simp [hadj]
    · simp only [e, LN2, b1, LK2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        SimpleGraph.weightedReducedLapMatrix_apply, Subtype.ext_iff,
        show u.1 ≠ 1 from fun h => u.2 (by simp [h]), ↓reduceIte]
      have hadj : NSimple.Adj u.1 1 ↔ KSimple.Adj u.1 1 := by
        simp only [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
          edgeFinset_N_eq_insert_K, Finset.mem_insert]
        constructor
        · rintro (heq | hK)
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact u.2 (by simp [h1])
          · exact hK
        · exact Or.inr
      simp [hadj]
    · simp only [e, LN2, b1, LK2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply,
        SimpleGraph.weightedReducedLapMatrix_apply, Subtype.ext_iff,
        show (1 : Fin 8) ≠ w.1 from fun h => w.2 (by simp [← h]),
        show w.1 ≠ (1 : Fin 8) from fun h => w.2 (by simp [h]), ↓reduceIte]
      have hadj : NSimple.Adj 1 w.1 ↔ KSimple.Adj w.1 1 := by
        rw [KSimple.adj_comm]
        simp only [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
          edgeFinset_N_eq_insert_K, Finset.mem_insert]
        constructor
        · rintro (heq | hK)
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact w.2 (by simp [h2])
          · exact hK
        · exact Or.inr
      simp [hadj, Sym2.eq_swap]
    · simp only [e, LN2, d1, LK2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        SimpleGraph.weightedReducedLapMatrix_apply, ↓reduceIte]
      have hinc : NSimple.incidenceFinset 1 = insert s(1, 2) (KSimple.incidenceFinset 1) := by
        ext e'; simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_insert]
        constructor
        · rintro ⟨heN, hm⟩
          have hm' : e' ∈ NSimple.edgeFinset := NSimple.mem_edgeFinset.mpr heN
          rw [edgeFinset_N_eq_insert_K, Finset.mem_insert] at hm'
          rcases hm' with rfl | hK
          · exact Or.inl rfl
          · exact Or.inr ⟨KSimple.mem_edgeFinset.mp hK, hm⟩
        · rintro (rfl | ⟨hK, hm⟩)
          · exact ⟨NSimple.mem_edgeFinset.mp (by rw [edgeFinset_N_eq_insert_K]; simp), by simp⟩
          · exact ⟨NSimple.mem_edgeFinset.mp (by
              rw [edgeFinset_N_eq_insert_K]
              exact Finset.mem_insert_of_mem (KSimple.mem_edgeFinset.mpr hK)), hm⟩
      have hnot : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.incidenceFinset 1 := fun hm =>
        (by rw [KSimple.mem_edgeFinset]; decide : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.edgeFinset)
          (KSimple.mem_edgeFinset.mpr ((SimpleGraph.mem_incidenceFinset).mp hm).1)
      rw [hinc, Finset.sum_insert hnot]
      have hval : g s(1, 2) = (y 0)⁻¹ := by
        show (resist16 y (edgeSym2 0))⁻¹ = (y 0)⁻¹
        rw [resist16_edgeSym2]
      rw [hval]; ring
  have hQ12_pd : Q12.PosDef := weightedForestLapMatrix_posDef KSimple KSimple_connected ⟨1, by simp⟩ g
    (fun e he => inv_pos.mpr (hK_pos e he))
  have : Invertible Q12 := Matrix.invertibleOfIsUnitDet Q12 (isUnit_iff_ne_zero.mpr hQ12_pd.det_pos.ne')
  have hdet_rel : LN2.det = LK2.det + (y 0)⁻¹ * Q12.det := by
    rw [← Matrix.det_submatrix_equiv_self e, hLN_blk,
      ← Matrix.det_submatrix_equiv_self e, hLK_blk,
      Matrix.det_fromBlocks₁₁ Q12 b1 b1ᵀ (Matrix.of fun _ _ => d1 + (y 0)⁻¹),
      Matrix.det_fromBlocks₁₁ Q12 b1 b1ᵀ (Matrix.of fun _ _ => d1)]
    simp only [Matrix.det_unique, Matrix.sub_apply, Matrix.of_apply]
    ring
  rw [show f0 y = NSimple.symanzikPoly 2 (pullN (resist16 y)) from rfl,
    ← NSimple.symanzikPoly_eq_prod_mul_det 2 (pullN (resist16 y)) (fun e he => (hN_pos e he).ne'),
    prod_edgeFinset_N, hdet_rel]
  have hpsi : (∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * LK2.det = psiK y :=
    KSimple.symanzikPoly_eq_prod_mul_det 2 (pullN (resist16 y)) (fun e he => (hK_pos e he).ne')
  have hphi : (∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * Q12.det = phiK y :=
    KSimple.forestPoly_eq_prod_mul_det {1, 2} (pullN (resist16 y)) (fun e he => (hK_pos e he).ne')
  have hphi_uv : phiK y = uK y + vK y := by
    have hsum := forestPoly_pair_eq_add_twoForestToB KSimple (a := 2) (b := 1) (by decide) 0 (pullN (resist16 y))
    have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
    rw [hpc] at hsum; exact hsum
  have hy0 := (hy 0).ne'
  calc y 0 * (∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * (LK2.det + (y 0)⁻¹ * Q12.det)
      = y 0 * ((∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * LK2.det) +
          (y 0 * (y 0)⁻¹) * ((∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * Q12.det) := by ring
    _ = y 0 * psiK y + 1 * phiK y := by rw [hpsi, hphi, mul_inv_cancel₀ hy0]
    _ = y 0 * psiK y + uK y + vK y := by rw [hphi_uv]; ring


end P837Formal.NetworkComplete
