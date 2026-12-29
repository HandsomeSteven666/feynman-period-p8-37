import P837Formal.NormalFormIntegral
import P837OAI.Transcendence
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Hodge.Strict
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross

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

/-! ## Stage 1 shortcuts: pure weight-4 `(3,1)` and `𝔾_m` `(1,1)` classes -/

/-- Any vector in `M.F p` of a mixed Hodge structure with `M.W (w - 1) = ⊥`, `M.W w = ⊤`,
and `M.F (p + 1) = ⊥` lies strictly in the single Deligne piece `I^{p, w - p}`. -/
theorem mhs_bidegree_of_pure_weight_top_F {n : Type} [DecidableEq n] [Fintype n]
    {M : MHS n} {w p : ℤ} {v : n → ℂ}
    (hW_bot : M.W (w - 1) = ⊥)
    (hW_top : M.W w = ⊤)
    (hF_bot : M.F (p + 1) = ⊥)
    (hvF : v ∈ M.F p) :
    v ∈ hodgeSpace M.action (p, w - p) := by
  rw [M.hodgeSpace_eq]
  have hM := M.internal
  have hproj_zero : ∀ i : ℤ × ℤ, i ≠ (p, w - p) → hM.proj i v = 0 := by
    intro i hi
    have hmem_i : hM.proj i v ∈ M.piece i := hM.proj_mem i v
    by_cases h1 : i.1 + i.2 ≤ w - 1
    · have hw : hM.proj i v ∈ M.W (w - 1) := M.opposed.monoW h1 (M.piece_le_W i hmem_i)
      rwa [hW_bot, Submodule.mem_bot] at hw
    · by_cases h2 : i.1 + i.2 ≤ w
      · by_cases h3 : p ≤ i.1
        · by_cases h4 : p + 1 ≤ i.1
          · have hf : hM.proj i v ∈ M.F (p + 1) := M.opposed.antiF h4 (M.piece_le_F i hmem_i)
            rwa [hF_bot, Submodule.mem_bot] at hf
          · exfalso
            apply hi
            exact Prod.ext (by omega) (by omega)
        · have hv_part : v ∈ DirectSum.part M.piece (fun j : ℤ × ℤ => p ≤ j.1) := by
            rwa [← M.F_eq p]
          exact hM.proj_eq_zero_of_mem_part hv_part h3
      · have hv_top : v ∈ M.W w := by rw [hW_top]; trivial
        have hv_part : v ∈ DirectSum.part M.piece (fun j : ℤ × ℤ => j.1 + j.2 ≤ w) := by
          rwa [← M.W_eq w]
        exact hM.proj_eq_zero_of_mem_part hv_part h2
  have hmem_singleton : v ∈ DirectSum.part M.piece (fun i : ℤ × ℤ => i = (p, w - p)) :=
    hM.mem_part.mpr fun i hi => hproj_zero i hi
  have hpart_eq : DirectSum.part M.piece (fun i : ℤ × ℤ => i = (p, w - p)) = M.piece (p, w - p) := by
    unfold DirectSum.part
    apply le_antisymm
    · refine iSup₂_le fun i hi => ?_
      subst hi; exact le_rfl
    · exact le_iSup₂_of_le (p, w - p) rfl le_rfl
  exact hpart_eq ▸ hmem_singleton

/-- Specialization to `(p, q) = (3, 1)` for weight 4 (`paper.tex` Prop. `prop:quarticclass`,
bypassing K3/adjunction/Serre duality/residue nonvanishing). -/
theorem mhs_bidegree_3_1_of_pure_weight4_F3 {n : Type} [DecidableEq n] [Fintype n]
    {M : MHS n} {v : n → ℂ}
    (hW3 : M.W 3 = ⊥) (hW4 : M.W 4 = ⊤) (hF4 : M.F 4 = ⊥) (hvF : v ∈ M.F 3) :
    v ∈ hodgeSpace M.action (3, 1) := by
  simpa using mhs_bidegree_of_pure_weight_top_F (w := 4) (p := 3) hW3 hW4 hF4 hvF

/-- Framed `U₃` version of the weight-4 `(3, 1)` shortcut: `F⁴ H³(U₃) = ⊥` is discharged
automatically via `Cell.F_eq_bot_of_lt`. -/
theorem cell_bidegree_3_1_of_weight4_F3 [MumfordTate.FrameMixed]
    {U₃ : SchFT ℚ} {n : Type} [DecidableEq n] [Fintype n]
    (r : (Cell.single U₃).Frames (algebraMap ℚ ℂ) 3 n)
    {v : n → ℂ}
    (hW3 : (Cell.single U₃).W (algebraMap ℚ ℂ) ℂ 3 3 = ⊥)
    (hW4 : (Cell.single U₃).W (algebraMap ℚ ℂ) ℂ 3 4 = ⊤)
    (hvF : v ∈ r.F 3) :
    v ∈ hodgeSpace r.hod (3, 1) := by
  have hker : LinearMap.ker r.B = ⊥ := LinearMap.ker_eq_bot.mpr r.bijective_B.injective
  have hW_bot : r.mhs.W 3 = ⊥ := by
    rw [Cell.Frames.mhs_W, Cell.Frames.W, hW3, Submodule.comap_bot, hker]
  have hW_top : r.mhs.W 4 = ⊤ := by
    rw [Cell.Frames.mhs_W, Cell.Frames.W, hW4, Submodule.comap_top]
  have hF_bot : r.mhs.F 4 = ⊥ := by
    rw [Cell.Frames.mhs_F, Cell.Frames.F,
      Cell.F_eq_bot_of_lt (Cell.single U₃) (algebraMap ℚ ℂ) 3 (fun _ => show (3 : ℤ) - 0 < 4 by omega),
      Submodule.comap_bot, hker]
  rw [← Cell.Frames.mhs_action]
  exact mhs_bidegree_3_1_of_pure_weight4_F3 hW_bot hW_top hF_bot (by rwa [Cell.Frames.mhs_F])

/-- Every vector in `H¹(𝔾_m)` has pure Hodge bidegree `(1, 1)` (via built `gm_frames_hod`). -/
theorem gm_bidegree_1_1 [MumfordTate.ArchTateTheory] (v : Unit → ℂ) :
    v ∈ hodgeSpace (AlgebraicGeometry.Gm.frames (algebraMap ℚ ℂ)).hod (1, 1) := by
  refine mem_hodgeSpace.mpr fun t => ?_
  funext u
  cases u
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, hodgeChar_apply, zpow_one]
  change (gl1 ((AlgebraicGeometry.Gm.frames (algebraMap ℚ ℂ)).hod t)).val * v () =
    (t.1 : ℂ) * (t.2 : ℂ) * v ()
  rw [MumfordTate.gm_frames_hod]
  rfl

/-- Combined `eq:absolute` shortcut: ten `H¹(𝔾_m)` classes tensored with a weight-4 `F³` class
on `U₃` lie in `hodgeSpace ... (13, 11)`. -/
theorem gm10_U3_bidegree_13_11 [MumfordTate.ArchTateTheory]
    {U₃ : SchFT ℚ} {β : Type} [DecidableEq β] [Fintype β]
    (r_U3 : (Cell.single U₃).Frames (algebraMap ℚ ℂ) 3 β)
    (v_gm : Fin 10 → (Unit → ℂ))
    {v_U3 : β → ℂ}
    (hW3 : (Cell.single U₃).W (algebraMap ℚ ℂ) ℂ 3 3 = ⊥)
    (hW4 : (Cell.single U₃).W (algebraMap ℚ ℂ) ℂ 3 4 = ⊤)
    (hvF : v_U3 ∈ r_U3.F 3) :
    vecTensor (iterVecTensor 10 v_gm) v_U3 ∈
      hodgeSpace
        (fun t => glTens (iterGlTens 10 (fun _ => (AlgebraicGeometry.Gm.frames (algebraMap ℚ ℂ)).hod) t,
          r_U3.hod t))
        (13, 11) :=
  kunneth_bidegree_13_11
    (fun _ => (AlgebraicGeometry.Gm.frames (algebraMap ℚ ℂ)).hod)
    v_gm
    (fun j => gm_bidegree_1_1 (v_gm j))
    r_U3.hod
    v_U3
    (cell_bidegree_3_1_of_weight4_F3 r_U3 hW3 hW4 hvF)

end P837OAI.HodgeLift
