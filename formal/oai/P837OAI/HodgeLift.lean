import P837Formal.NormalFormIntegral
import P837OAI.Transcendence
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Hodge.Strict
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed

/-!
# Hodge-Theoretic Lifting and Theorem A Assembly

Formalizes the Hodge-theoretic arguments of `paper.tex` Sections 6-7 using only
already-built `openai/math` modules:
- `mhs_lift_of_inj_on_F` (Lemma `lem:lift`, abstract MHS level)
- `mhs_lift_of_inj` (Prop. `prop:quarticclass`, injective MHS step)
- `kunneth_bidegree_13_11` (Eq. `eq:absolute`, ten `(1,1)` factors and one `(3,1)` factor)
- `cell_pull_mhs_isHom` and `cell_lift_bidegree_13_11` (framed `Cell.Frames` form)
- `SectorCompactRealization` and `theoremA_of_sector_realizations`
-/

noncomputable section

namespace P837OAI.HodgeLift

open Matrix AlgebraicGeometry DirectSum
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open P837OAI.Transcendence
open P837Formal.Analysis
open P837Formal.NormalFormIntegral

/-- Abstract `lem:lift`: if `f : M → N` is a morphism of mixed Hodge structures,
`v ∈ M.F p`, `f` is injective on `M.F p`, and `f *ᵥ v ∈ N.piece (p, q)`, then
`v ∈ hodgeSpace M.action (p, q)`. -/
theorem mhs_lift_of_inj_on_F {n m : Type} [DecidableEq n] [Fintype n]
    [DecidableEq m] [Fintype m]
    {M : MHS n} {N : MHS m} {f : Matrix m n ℂ} (hf : M.IsHom N f)
    {p q : ℤ} {v : n → ℂ}
    (hvF : v ∈ M.F p)
    (hinj : ∀ u ∈ M.F p, f *ᵥ u = 0 → u = 0)
    (hfv : f *ᵥ v ∈ N.piece (p, q)) :
    v ∈ hodgeSpace M.action (p, q) := by
  rw [M.hodgeSpace_eq]
  have ht := hf.triple
  have hM := M.internal
  have hN := N.internal
  have hproj_zero : ∀ i : ℤ × ℤ, i ≠ (p, q) → hM.proj i v = 0 := by
    intro i hi
    by_cases hpi : p ≤ i.1
    · have hmem_i : hM.proj i v ∈ M.piece i := hM.proj_mem i v
      have hmem_F : hM.proj i v ∈ M.F p :=
        M.opposed.antiF hpi (M.piece_le_F i hmem_i)
      have hmap : f *ᵥ hM.proj i v = 0 := by
        calc f *ᵥ hM.proj i v
            = hN.proj i (f *ᵥ v) := (ht.proj_natural M.opposed N.opposed i v).symm
          _ = 0 := hN.proj_ne hi hfv
      exact hinj _ hmem_F hmap
    · have hv_part : v ∈ DirectSum.part M.piece (fun j : ℤ × ℤ => p ≤ j.1) := by
        rwa [← M.F_eq p]
      exact hM.proj_eq_zero_of_mem_part hv_part hpi
  have hmem_singleton : v ∈ DirectSum.part M.piece (fun i : ℤ × ℤ => i = (p, q)) :=
    hM.mem_part.mpr fun i hi => hproj_zero i hi
  have hpart_eq : DirectSum.part M.piece (fun i : ℤ × ℤ => i = (p, q)) = M.piece (p, q) := by
    unfold DirectSum.part
    apply le_antisymm
    · refine iSup₂_le fun i hi => ?_
      subst hi; exact le_rfl
    · exact le_iSup₂_of_le (p, q) rfl le_rfl
  exact hpart_eq ▸ hmem_singleton

/-- Abstract injective MHS lifting: if `f : M → N` is injective and maps `v` into
`N.piece (p, q)`, then `v ∈ hodgeSpace M.action (p, q)`. -/
theorem mhs_lift_of_inj {n m : Type} [DecidableEq n] [Fintype n]
    [DecidableEq m] [Fintype m]
    {M : MHS n} {N : MHS m} {f : Matrix m n ℂ} (hf : M.IsHom N f)
    (hinj : Function.Injective f.mulVecLin)
    {p q : ℤ} {v : n → ℂ} (hfv : f *ᵥ v ∈ N.piece (p, q)) :
    v ∈ hodgeSpace M.action (p, q) := by
  rw [M.hodgeSpace_eq]
  have hcomap := hf.triple.strict_piece_inj M.opposed N.opposed hinj (p, q)
  change v ∈ delignePiece M.W M.F (fun q => conjSub (M.F q)) (p, q)
  rw [← hcomap]
  exact hfv

/-- Index type for `k` tensor copies of `α`. -/
def IterIdx (α : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => α × IterIdx α k

instance instDecidableEqIterIdx {α : Type} [DecidableEq α] :
    ∀ k : ℕ, DecidableEq (IterIdx α k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqProd _ _ _ (instDecidableEqIterIdx k)

instance instFintypeIterIdx {α : Type} [Fintype α] :
    ∀ k : ℕ, Fintype (IterIdx α k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ _ (instFintypeIterIdx k)

/-- `k`-fold Kronecker tensor product of Hodge torus actions. -/
def iterGlTens {α : Type} [DecidableEq α] [Fintype α] :
    (k : ℕ) → (Fin k → (HT → GL α ℂ)) → (HT → GL (IterIdx α k) ℂ)
  | 0, _ => fun _ => 1
  | k + 1, T => fun t => glTens (T 0 t, iterGlTens k (fun j => T j.succ) t)

/-- `k`-fold tensor product of vectors. -/
def iterVecTensor {α : Type} :
    (k : ℕ) → (Fin k → (α → ℂ)) → (IterIdx α k → ℂ)
  | 0, _ => fun _ => 1
  | k + 1, v => vecTensor (v 0) (iterVecTensor k (fun j => v j.succ))

lemma iterVecTensor_mem_hodgeSpace {α : Type} [DecidableEq α] [Fintype α]
    {b : ℤ × ℤ} :
    ∀ (k : ℕ) (T : Fin k → (HT → GL α ℂ)) (v : Fin k → (α → ℂ)),
      (∀ j : Fin k, v j ∈ hodgeSpace (T j) b) →
      iterVecTensor k v ∈ hodgeSpace (iterGlTens k T) (k • b)
  | 0, _, _, _ => by
    refine mem_hodgeSpace.mpr fun _ => ?_
    simp [iterGlTens, hodgeChar]
  | k + 1, T, v, hv => by
    have h0 : v 0 ∈ hodgeSpace (T 0) b := hv 0
    have hrest : iterVecTensor k (fun j => v j.succ) ∈
        hodgeSpace (iterGlTens k (fun j => T j.succ)) (k • b) :=
      iterVecTensor_mem_hodgeSpace k (fun j => T j.succ) (fun j => v j.succ)
        (fun j => hv j.succ)
    have hprod := vecTensor_mem_hodgeSpace h0 hrest
    have hidx : b + k • b = (k + 1) • b := by
      rw [add_smul, one_smul, add_comm]
    rwa [hidx] at hprod

/-- Künneth bidegree `(13, 11)`: ten `(1, 1)` classes tensored with one `(3, 1)` class. -/
theorem kunneth_bidegree_13_11 {α β : Type}
    [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    (T_gm : Fin 10 → (HT → GL α ℂ)) (v_gm : Fin 10 → (α → ℂ))
    (h_gm : ∀ j : Fin 10, v_gm j ∈ hodgeSpace (T_gm j) (1, 1))
    (T_U3 : HT → GL β ℂ) (v_U3 : β → ℂ)
    (h_U3 : v_U3 ∈ hodgeSpace T_U3 (3, 1)) :
    vecTensor (iterVecTensor 10 v_gm) v_U3 ∈
      hodgeSpace (fun t => glTens (iterGlTens 10 T_gm t, T_U3 t)) (13, 11) := by
  have h10 : iterVecTensor 10 v_gm ∈ hodgeSpace (iterGlTens 10 T_gm) (10, 10) := by
    have h := iterVecTensor_mem_hodgeSpace 10 T_gm v_gm h_gm
    have heq : (10 : ℕ) • ((1, 1) : ℤ × ℤ) = (10, 10) := by decide
    rwa [heq] at h
  have hsum : ((10, 10) : ℤ × ℤ) + (3, 1) = (13, 11) := by decide
  simpa only [hsum] using vecTensor_mem_hodgeSpace h10 h_U3

/-- Pullback between framed cells over `ℚ` induces a morphism of mixed Hodge structures. -/
theorem cell_pull_mhs_isHom [MumfordTate.FrameMixed]
    {X_rel X_open : Cell (SchFT ℚ)} {i : ℤ} (φ : X_open ⟶ X_rel)
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (r_rel : X_rel.Frames (algebraMap ℚ ℂ) i n)
    (r_open : X_open.Frames (algebraMap ℚ ℂ) i m) :
    r_rel.mhs.IsHom r_open.mhs (Cell.pullMat (algebraMap ℚ ℂ) φ r_rel.b r_open.b) := by
  have hB : ∀ u : n → ℂ,
      r_open.B (Cell.pullMat (algebraMap ℚ ℂ) φ r_rel.b r_open.b *ᵥ u) =
        Cell.pullB (Sp.pt (algebraMap ℚ ℂ)) ℂ i φ (r_rel.B u) := by
    intro u
    rw [Cell.Frames.B_apply, ← (Cell.Frames.expresses_pull φ r_rel r_open).mulVec,
      Cell.Frames.B_apply, map_sum]
    simp only [map_smul]
  have hf := Cell.mapsHodge_pullB (algebraMap ℚ ℂ) i φ
  refine ⟨?_, ?_, ?_⟩
  · refine isRationalPoint_matrix_iff.mpr fun a b => ?_
    rw [Cell.pullMat, LinearMap.toMatrixOver_apply]
    exact isRationalPoint_algebraMap _
  · intro w
    rintro _ ⟨u, hu, rfl⟩
    rw [mulVecLin_apply, Cell.Frames.mhs_W, Cell.Frames.mem_W, hB]
    exact hf.mapW w ⟨_, hu, rfl⟩
  · intro p
    rintro _ ⟨u, hu, rfl⟩
    rw [mulVecLin_apply, Cell.Frames.mhs_F, Cell.Frames.mem_F, hB]
    exact hf.mapF p ⟨_, hu, rfl⟩

/-- Framed `lem:lift` in degree `13` and bidegree `(13, 11)`. -/
theorem cell_lift_bidegree_13_11 [MumfordTate.FrameMixed]
    {X_rel X_open : Cell (SchFT ℚ)} (φ : X_open ⟶ X_rel)
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (r_rel : X_rel.Frames (algebraMap ℚ ℂ) 13 n)
    (r_open : X_open.Frames (algebraMap ℚ ℂ) 13 m)
    {v : n → ℂ}
    (hvF : v ∈ r_rel.F 13)
    (hinj : ∀ u ∈ r_rel.F 13,
      Cell.pullMat (algebraMap ℚ ℂ) φ r_rel.b r_open.b *ᵥ u = 0 → u = 0)
    (hopen : Cell.pullMat (algebraMap ℚ ℂ) φ r_rel.b r_open.b *ᵥ v ∈
      hodgeSpace r_open.hod (13, 11)) :
    v ∈ hodgeSpace r_rel.hod (13, 11) := by
  have hhom := cell_pull_mhs_isHom φ r_rel r_open
  have hopen_piece : Cell.pullMat (algebraMap ℚ ℂ) φ r_rel.b r_open.b *ᵥ v ∈
      r_open.mhs.piece (13, 11) := by
    rwa [← r_open.mhs.hodgeSpace_eq]
  exact mhs_lift_of_inj_on_F hhom hvF hinj hopen_piece

/-- Compactified realization data for the `i`-th normal-form sector integral. -/
structure SectorCompactRealization (i : Fin 3) where
  X_rel : Cell (SchFT ℚ)
  X_open : Cell (SchFT ℚ)
  φ : X_open ⟶ X_rel
  n : Type
  m : Type
  [decEqN : DecidableEq n]
  [fintypeN : Fintype n]
  [decEqM : DecidableEq m]
  [fintypeM : Fintype m]
  r_rel : X_rel.Frames (algebraMap ℚ ℂ) 13 n
  r_open : X_open.Frames (algebraMap ℚ ℂ) 13 m
  dVec : n → ℚ
  σVec : n → ℚ
  in_F13 : (r_rel.period⁻¹).val *ᵥ (fun j => (dVec j : ℂ)) ∈ r_rel.F 13
  inj_F13 : ∀ u ∈ r_rel.F 13,
    Cell.pullMat (algebraMap ℚ ℂ) φ r_rel.b r_open.b *ᵥ u = 0 → u = 0
  pull_13_11 :
    Cell.pullMat (algebraMap ℚ ℂ) φ r_rel.b r_open.b *ᵥ
      ((r_rel.period⁻¹).val *ᵥ (fun j => (dVec j : ℂ))) ∈
      hodgeSpace r_open.hod (13, 11)
  period_eq_normal :
    ∑ j, (σVec j : ℂ) * ((r_rel.period⁻¹).val *ᵥ (fun k => (dVec k : ℂ))) j =
      (normalIntegral i : ℂ)

attribute [instance] SectorCompactRealization.decEqN SectorCompactRealization.fintypeN
  SectorCompactRealization.decEqM SectorCompactRealization.fintypeM

/-- Convert a sector's compactified realization into a `RelativePeriod1311`. -/
def SectorCompactRealization.toRelativePeriod1311 [MumfordTate.FrameMixed]
    {i : Fin 3} (S : SectorCompactRealization i) : RelativePeriod1311 where
  X := S.X_rel
  n := S.n
  r := S.r_rel
  dVec := S.dVec
  σVec := S.σVec
  bidegree := cell_lift_bidegree_13_11 S.φ S.r_rel S.r_open S.in_F13 S.inj_F13 S.pull_13_11

theorem SectorCompactRealization.periodVal_eq [MumfordTate.FrameMixed]
    {i : Fin 3} (S : SectorCompactRealization i) :
    S.toRelativePeriod1311.periodVal = (normalIntegral i : ℂ) :=
  S.period_eq_normal

/-- Assemble `TheoremAData` from three sector realizations using `P837_eq_sum_normalIntegrals`. -/
def theoremA_of_sector_realizations [MumfordTate.FrameMixed]
    (S : ∀ i : Fin 3, SectorCompactRealization i) : TheoremAData where
  V₂ := (S 0).toRelativePeriod1311
  V₃ := (S 1).toRelativePeriod1311
  V₄ := (S 2).toRelativePeriod1311
  sum_periods := by
    rw [(S 0).periodVal_eq, (S 1).periodVal_eq, (S 2).periodVal_eq]
    rw [P837_eq_sum_normalIntegrals, Fin.sum_univ_three]
    push_cast
    rfl

end P837OAI.HodgeLift
