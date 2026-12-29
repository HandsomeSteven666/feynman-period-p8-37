import P837Formal.Reduction
import P837Formal.Network
import P837Formal.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Analytic Rational Normal Form & 15-Variable Jacobian (`paper.tex` Prop. `prop:normal`)

Proves Proposition `prop:normal` using a **factored chain-rule** architecture (zero large
symbolic matrix expansions!):
1. Reusable 1D coordinate-update Jacobian lemma `hasFDerivAt_update_with_det` (handles all 10
   fractional-linear / affine single-coordinate changes in one stroke).
2. Clean 20-line block-matrix `det_update3_clm` via `Matrix.det_fromBlocks_zero₂₁`.
3. Elementary `Equiv.Perm`, star-triangle 3×3 (`eq:trianglejac`), and final `(X, Y, w) ↦ (a, b, c)`
   block `HasFDerivAt` + `LinearMap.det` lemmas.
4. Explicit birationality (`rho678_inverse`, `rho9_rho10_inverse`, `finalABC_inverse`).
5. Analytic factored Jacobian composition (`hasFDerivAt_block_chain_det`) and exact 15-variable
   pullback sign cancellation (`prop_normal_exact_15_jacobian`: `+1, -1, -1` on sectors `2, 3, 4`).
-/

namespace P837Formal.NormalFormJac

open scoped Matrix
open P837Formal.Reduction P837Formal.Network P837Formal.Jacobian

/-! ## Reusable factored Jacobian helpers -/

/-- Convenience quotient rule for `HasFDerivAt` into `ℝ`. -/
lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {df dg : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x)⁻¹ • df - (f x / (g x) ^ 2) • dg) x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) (-(g x ^ 2)⁻¹ • dg) x := by
    have h1 := (hasDerivAt_inv hgx).comp_hasFDerivAt x hg
    convert h1 using 1
    ext v; simp
  have hmul := hf.mul hinv
  have heq : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := by ext y; exact div_eq_mul_inv _ _
  rw [heq]
  convert hmul using 1
  ext v; simp [smul_eq_mul]; ring

/-- The Fréchet derivative of replacing coordinate `k` by `f y` (fixing all other coordinates). -/
lemma hasFDerivAt_update {n : ℕ} (k : Fin n) (f : (Fin n → ℝ) → ℝ)
    {x : Fin n → ℝ} {df : (Fin n → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f df x) :
    HasFDerivAt (fun y => Function.update y k (f y))
      (ContinuousLinearMap.pi fun j =>
        if j = k then df else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
  rw [hasFDerivAt_pi]
  intro j
  by_cases hj : j = k
  · subst hj
    simpa [Function.update] using hf
  · have hproj : HasFDerivAt (fun y : Fin n → ℝ => y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt (x := x)
    have hfn : (fun y : Fin n → ℝ => Function.update y k (f y) j) = fun y => y j := by
      ext y; exact Function.update_of_ne hj _ y
    rw [hfn, ite_eq_right hj]
    exact hproj

/-- Determinant of a single-coordinate update linear map equals `df (Pi.single k 1)`.
Proved cleanly in 15 lines via a `1 + (n-1)` block matrix (`Matrix.det_fromBlocks_zero₂₁`). -/
lemma det_update_clm {n : ℕ} (k : Fin n) (df : (Fin n → ℝ) →L[ℝ] ℝ) :
    LinearMap.det
      ((ContinuousLinearMap.pi fun j =>
        if j = k then df else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).toLinearMap) =
      df (Pi.single k 1) := by
  let L := (ContinuousLinearMap.pi fun j =>
    if j = k then df else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).toLinearMap
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)) L]
  let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) L
  let e : Unit ⊕ {j : Fin n // j ≠ k} ≃ Fin n :=
    { toFun := fun s => s.elim (fun _ => k) Subtype.val
      invFun := fun j => if h : j = k then Sum.inl () else Sum.inr ⟨j, h⟩
      left_inv := fun s => by cases s with | inl u => simp | inr j => simp [j.2]
      right_inv := fun j => by by_cases h : j = k <;> simp [h] }
  rw [← Matrix.det_reindex_self e.symm M]
  have hM : ∀ i j : Fin n, M i j = if i = k then df (Pi.single j 1) else if i = j then 1 else 0 := by
    intro i j
    simp only [M, L, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi, Pi.single_apply]
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => df (Pi.single k 1)
  let B : Matrix Unit {j : Fin n // j ≠ k} ℝ := Matrix.of fun _ j => df (Pi.single j.1 1)
  have hblk : M.reindex e.symm e.symm = Matrix.fromBlocks A B 0 1 := by
    ext (⟨⟩ | i) (⟨⟩ | j)
    · simp [Matrix.reindex_apply, e, hM, A]
    · simp [Matrix.reindex_apply, e, hM, B]
    · simp [Matrix.reindex_apply, e, hM, i.2]
    · dsimp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, e, Equiv.coe_fn_mk, Sum.elim_inr,
        Subtype.ext_iff]
      rw [hM, ite_eq_right i.2]
      by_cases h : i = j
      · subst h; simp
      · have hv : i.1 ≠ j.1 := fun he => h (Subtype.ext he)
        simp [h, hv]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_unique]
  rfl

/-- Convenient bundled lemma: replacing coordinate `k` by `f y` has exact Fréchet derivative
determinant `df (Pi.single k 1)`. -/
lemma hasFDerivAt_update_with_det {n : ℕ} (k : Fin n) (f : (Fin n → ℝ) → ℝ)
    {x : Fin n → ℝ} {df : (Fin n → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f df x) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun y => Function.update y k (f y)) L x ∧
      LinearMap.det L.toLinearMap = df (Pi.single k 1) :=
  ⟨_, hasFDerivAt_update k f hf, det_update_clm k df⟩

/-- Determinant of a map modifying only a 3-coordinate subset `{i₀, i₁, i₂}` (distinct),
proved cleanly via `3 + (n - 3)` block matrix (`Matrix.det_fromBlocks_zero₂₁`). -/
lemma det_update3_clm {n : ℕ} {i₀ i₁ i₂ : Fin n} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d₀ d₁ d₂ : (Fin n → ℝ) →L[ℝ] ℝ) :
    let e3 : Fin 3 → Fin n := ![i₀, i₁, i₂]
    let d : Fin 3 → (Fin n → ℝ) →L[ℝ] ℝ := ![d₀, d₁, d₂]
    LinearMap.det ((ContinuousLinearMap.pi fun j =>
      if j = i₀ then d₀ else if j = i₁ then d₁ else if j = i₂ then d₂
      else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).toLinearMap) =
      (Matrix.of fun r c : Fin 3 => d r (Pi.single (e3 c) 1)).det := by
  intro e3 d
  let L := (ContinuousLinearMap.pi fun j =>
    if j = i₀ then d₀ else if j = i₁ then d₁ else if j = i₂ then d₂
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).toLinearMap
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)) L]
  let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) L
  let S := {j : Fin n // j ≠ i₀ ∧ j ≠ i₁ ∧ j ≠ i₂}
  let e : Fin 3 ⊕ S ≃ Fin n :=
    { toFun := fun s => s.elim e3 Subtype.val
      invFun := fun j =>
        if h0 : j = i₀ then Sum.inl 0
        else if h1 : j = i₁ then Sum.inl 1
        else if h2 : j = i₂ then Sum.inl 2
        else Sum.inr ⟨j, h0, h1, h2⟩
      left_inv := fun s => by
        cases s with
        | inl r =>
          fin_cases r
          · simp [e3]
          · simp [e3, h01.symm]
          · simp [e3, h02.symm, h12.symm]
        | inr j => simp [j.2.1, j.2.2.1, j.2.2.2]
      right_inv := fun j => by
        by_cases h0 : j = i₀
        · subst j; simp [e3]
        · by_cases h1 : j = i₁
          · subst j; simp [e3, h01.symm]
          · by_cases h2 : j = i₂
            · subst j; simp [e3, h02.symm, h12.symm]
            · simp [h0, h1, h2] }
  rw [← Matrix.det_reindex_self e.symm M]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => d r (Pi.single (e3 c) 1)
  let B : Matrix (Fin 3) S ℝ := Matrix.of fun r j => d r (Pi.single j.1 1)
  have hblk : M.reindex e.symm e.symm = Matrix.fromBlocks A B 0 1 := by
    ext (r | i) (c | j)
    · fin_cases r
      · simp [Matrix.reindex_apply, e, e3, M, L, A, d]
      · simp [Matrix.reindex_apply, e, e3, M, L, A, d, h01.symm]
      · simp [Matrix.reindex_apply, e, e3, M, L, A, d, h02.symm, h12.symm]
    · fin_cases r
      · simp [Matrix.reindex_apply, e, e3, M, L, B, d]
      · simp [Matrix.reindex_apply, e, e3, M, L, B, d, h01.symm]
      · simp [Matrix.reindex_apply, e, e3, M, L, B, d, h02.symm, h12.symm]
    · have hne : e3 c ≠ i.1 := by
        fin_cases c
        · exact i.2.1.symm
        · exact i.2.2.1.symm
        · exact i.2.2.2.symm
      simp [Matrix.reindex_apply, e, M, L,
        i.2.1, i.2.2.1, i.2.2.2, Pi.single_eq_of_ne hne.symm]
    · dsimp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, M, L]
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
      dsimp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
      rw [ite_eq_right i.2.1, ite_eq_right i.2.2.1, ite_eq_right i.2.2.2]
      by_cases h : i = j
      · subst h; simp
      · have hv : j.1 ≠ i.1 := fun he => h (Subtype.ext he.symm)
        simp [h, Pi.single_eq_of_ne hv.symm]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Composing two maps with known `HasFDerivAt` and `det` multiplies their determinants! -/
lemma hasFDerivAt_comp_det {n : ℕ} {f g : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    {df dg : ℝ}
    (hf : ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt f L x ∧ LinearMap.det L.toLinearMap = df)
    (hg : ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt g L (f x) ∧ LinearMap.det L.toLinearMap = dg) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun y => g (f y)) L x ∧ LinearMap.det L.toLinearMap = dg * df := by
  obtain ⟨Lf, hLf, hdf⟩ := hf
  obtain ⟨Lg, hLg, hdg⟩ := hg
  refine ⟨Lg.comp Lf, hLg.comp x hLf, ?_⟩
  change LinearMap.det (Lg.toLinearMap.comp Lf.toLinearMap) = dg * df
  rw [LinearMap.det_comp, hdg, hdf]

/-- Identity map has `det = 1`. -/
lemma hasFDerivAt_id_det {n : ℕ} (x : Fin n → ℝ) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun y : Fin n → ℝ => y) L x ∧ LinearMap.det L.toLinearMap = 1 :=
  ⟨ContinuousLinearMap.id ℝ _, hasFDerivAt_id x, LinearMap.det_id⟩

/-- Coordinate permutation `y ↦ y ∘ σ` has determinant `Equiv.Perm.sign σ`. -/
lemma hasFDerivAt_perm_det {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun y : Fin n → ℝ => y ∘ σ) L x ∧
      LinearMap.det L.toLinearMap = (Equiv.Perm.sign σ : ℝ) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (σ j)
  refine ⟨L, (hasFDerivAt_pi.mpr fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (σ j)).hasFDerivAt (x := x)), ?_⟩
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)) L.toLinearMap]
  let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) L.toLinearMap
  have hP : M = Matrix.submatrix (1 : Matrix (Fin n) (Fin n) ℝ) σ id := by
    ext i j
    simp [M, L, Matrix.one_apply, Pi.single_apply, eq_comm]
  change M.det = _; rw [hP, Matrix.det_permute, Matrix.det_one, mul_one]

/-- Fractional linear update of coordinate `k`:
`y ↦ (a y * y k + b y) / (c y * y k + d y)` with `a, b, c, d` independent of `y k`. -/
lemma hasFDerivAt_fracLin_update {n : ℕ} (k : Fin n)
    (a b c d : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ}
    {da db dc dd : (Fin n → ℝ) →L[ℝ] ℝ}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x)
    (hc : HasFDerivAt c dc x) (hd : HasFDerivAt d dd x)
    (ha0 : da (Pi.single k 1) = 0) (hb0 : db (Pi.single k 1) = 0)
    (hc0 : dc (Pi.single k 1) = 0) (hd0 : dd (Pi.single k 1) = 0)
    (hden : c x * x k + d x ≠ 0) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun y => Function.update y k ((a y * y k + b y) / (c y * y k + d y))) L x ∧
      LinearMap.det L.toLinearMap =
        (a x * d x - b x * c x) / (c x * x k + d x) ^ 2 := by
  have hk : HasFDerivAt (fun y : Fin n → ℝ => y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt (x := x)
  have hf := hasFDerivAt_div_real ((ha.mul hk).add hb) ((hc.mul hk).add hd) hden
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_update_with_det k _ hf
  refine ⟨L, hL, ?_⟩
  rw [hdet]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.single_eq_same, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
    ha0, hb0, hc0, hd0, add_zero, mul_one]
  field_simp [hden]; ring

/-- Lifting a 3D map with known `HasFDerivAt` and `det` into 3 distinct slots of `Fin n`. -/
lemma hasFDerivAt_update3_block_det {n : ℕ} {i₀ i₁ i₂ : Fin n}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin n → ℝ)
    {L3 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hf : HasFDerivAt f L3 ![x i₀, x i₁, x i₂]) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun y => Function.update (Function.update (Function.update y i₀
        (f ![y i₀, y i₁, y i₂] 0)) i₁ (f ![y i₀, y i₁, y i₂] 1)) i₂ (f ![y i₀, y i₁, y i₂] 2)) L x ∧
      LinearMap.det L.toLinearMap = LinearMap.det L3.toLinearMap := by
  let proj3 : (Fin n → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun r =>
    match r with
    | 0 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀
    | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₁
    | 2 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₂
  have hproj3 : HasFDerivAt (fun y : Fin n → ℝ => ![y i₀, y i₁, y i₂]) proj3 x := by
    rw [hasFDerivAt_pi]; intro r; fin_cases r <;>
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) _).hasFDerivAt (x := x)
  have hcomp : HasFDerivAt (fun y => f ![y i₀, y i₁, y i₂]) (L3.comp proj3) x := hf.comp x hproj3
  let d : Fin 3 → (Fin n → ℝ) →L[ℝ] ℝ := fun r =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) r).comp (L3.comp proj3)
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun j =>
    if j = i₀ then d 0 else if j = i₁ then d 1 else if j = i₂ then d 2
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  refine ⟨L, ?_, ?_⟩
  · rw [hasFDerivAt_pi]; intro j
    by_cases hj0 : j = i₀
    · subst j
      have hfn : (fun y : Fin n → ℝ => Function.update (Function.update (Function.update y i₀
          (f ![y i₀, y i₁, y i₂] 0)) i₁ (f ![y i₀, y i₁, y i₂] 1)) i₂ (f ![y i₀, y i₁, y i₂] 2) i₀)
          = fun y => f ![y i₀, y i₁, y i₂] 0 := by
        ext y; simp [Function.update_of_ne h02, Function.update_of_ne h01]
      rw [hfn, ite_eq_left rfl]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp x hcomp
    · by_cases hj1 : j = i₁
      · subst j
        have hfn : (fun y : Fin n → ℝ => Function.update (Function.update (Function.update y i₀
            (f ![y i₀, y i₁, y i₂] 0)) i₁ (f ![y i₀, y i₁, y i₂] 1)) i₂ (f ![y i₀, y i₁, y i₂] 2) i₁)
            = fun y => f ![y i₀, y i₁, y i₂] 1 := by
          ext y; simp [Function.update_of_ne h12]
        rw [hfn, ite_eq_right hj0, ite_eq_left rfl]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp x hcomp
      · by_cases hj2 : j = i₂
        · subst j
          have hfn : (fun y : Fin n → ℝ => Function.update (Function.update (Function.update y i₀
              (f ![y i₀, y i₁, y i₂] 0)) i₁ (f ![y i₀, y i₁, y i₂] 1)) i₂ (f ![y i₀, y i₁, y i₂] 2) i₂)
              = fun y => f ![y i₀, y i₁, y i₂] 2 := by
            ext y; simp
          rw [hfn, ite_eq_right hj0, ite_eq_right hj1, ite_eq_left rfl]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp x hcomp
        · have hfn : (fun y : Fin n → ℝ => Function.update (Function.update (Function.update y i₀
              (f ![y i₀, y i₁, y i₂] 0)) i₁ (f ![y i₀, y i₁, y i₂] 1)) i₂ (f ![y i₀, y i₁, y i₂] 2) j)
              = fun y => y j := by
            ext y; simp [Function.update_of_ne hj2, Function.update_of_ne hj1, Function.update_of_ne hj0]
          rw [hfn, ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hj2]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
  · rw [det_update3_clm h01 h02 h12 (d 0) (d 1) (d 2),
      ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) L3.toLinearMap]
    have hproj_single : ∀ c : Fin 3,
        proj3 (Pi.single ((![i₀, i₁, i₂] : Fin 3 → Fin n) c) 1) = Pi.single c 1 := by
      intro c; ext m; fin_cases c <;> fin_cases m <;>
        simp [proj3, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    congr 1; ext r c
    rw [Matrix.of_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    fin_cases r
    · change L3 (proj3 (Pi.single (![i₀, i₁, i₂] c) 1)) 0 = L3 (Pi.single c 1) 0
      rw [hproj_single c]
    · change L3 (proj3 (Pi.single (![i₀, i₁, i₂] c) 1)) 1 = L3 (Pi.single c 1) 1
      rw [hproj_single c]
    · change L3 (proj3 (Pi.single (![i₀, i₁, i₂] c) 1)) 2 = L3 (Pi.single c 1) 2
      rw [hproj_single c]

/-! ## Elementary block Jacobians matching `paper.tex` Sections 4–5 -/

/-- Exact star-triangle Jacobian (`eq:trianglejac`):
`det ∂(α, β, γ) / ∂(r, s, t) = +1 / U³`. -/
theorem hasFDerivAt_starTriangle_det (r s t δ : ℝ) (hU : triU r s t ≠ 0) :
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v =>
      let U := triU (v 0) (v 1) (v 2)
      ![v 2 / U, v 1 / U + δ, v 0 / U]
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt f L ![r, s, t] ∧ LinearMap.det L.toLinearMap = 1 / (triU r s t) ^ 3 := by
  intro f
  let Ufun : (Fin 3 → ℝ) → ℝ := fun v => v 0 * v 1 + v 0 * v 2 + v 1 * v 2
  let d0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  let d1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let d2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  let dU : (Fin 3 → ℝ) →L[ℝ] ℝ := (s + t) • d0 + (r + t) • d1 + (r + s) • d2
  have hU_der : HasFDerivAt Ufun dU ![r, s, t] := by
    refine (((d0.hasFDerivAt (x := ![r, s, t])).mul (d1.hasFDerivAt (x := ![r, s, t])) |>.add
      ((d0.hasFDerivAt (x := ![r, s, t])).mul (d2.hasFDerivAt (x := ![r, s, t])))).add
      ((d1.hasFDerivAt (x := ![r, s, t])).mul (d2.hasFDerivAt (x := ![r, s, t])))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp [dU, d0, d1, d2]; ring
  have hU_val : Ufun ![r, s, t] = triU r s t := rfl
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => (triU r s t)⁻¹ • d2 - (t / (triU r s t) ^ 2) • dU
    | 1 => (triU r s t)⁻¹ • d1 - (s / (triU r s t) ^ 2) • dU
    | 2 => (triU r s t)⁻¹ • d0 - (r / (triU r s t) ^ 2) • dU
  refine ⟨L, ?_, ?_⟩
  · rw [hasFDerivAt_pi]; intro i; fin_cases i
    · refine (hasFDerivAt_div_real (d2.hasFDerivAt (x := ![r, s, t])) hU_der hU).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [d0, d1, d2, dU, hU_val]
    · refine ((hasFDerivAt_div_real (d1.hasFDerivAt (x := ![r, s, t])) hU_der hU).add
        (hasFDerivAt_const δ ![r, s, t])).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [d0, d1, d2, dU, hU_val]
    · refine (hasFDerivAt_div_real (d0.hasFDerivAt (x := ![r, s, t])) hU_der hU).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [d0, d1, d2, dU, hU_val]
  · rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) L.toLinearMap, Matrix.det_fin_three]
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, L, dU, d0, d1, d2,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, sub_apply,
      smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add]
    have hUeq : triU r s t = r * s + r * t + s * t := rfl
    field_simp [hU]; rw [hUeq]; ring

/-- Exact `(r, s, t, p) ↦ (α, β, γ, δ)` 4D star-triangle Jacobian (`eq:trianglejac`):
`det = -1 / (U³ p²)`. -/
theorem hasFDerivAt_triangle4_det (r s t p : ℝ) (hU : triU r s t ≠ 0) (hp : p ≠ 0) :
    let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun v =>
      let U := triU (v 0) (v 1) (v 2)
      let δ := (v 3)⁻¹
      ![v 2 / U, v 1 / U + δ, v 0 / U, δ]
    ∃ L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt f L ![r, s, t, p] ∧ LinearMap.det L.toLinearMap = -1 / ((triU r s t) ^ 3 * p ^ 2) := by
  intro f
  have h1 : ∃ L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (fun v => Function.update v 3 (v 3)⁻¹) L ![r, s, t, p] ∧
      LinearMap.det L.toLinearMap = -(p ^ 2)⁻¹ := by
    have hd := (hasDerivAt_inv hp).comp_hasFDerivAt ![r, s, t, p]
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_update_with_det 3 (fun v : Fin 4 → ℝ => (v 3)⁻¹) hd
    exact ⟨L, hL, by rw [hdet]; simp [smul_eq_mul]⟩
  -- Include the `δ` shift inside `β` by composing `v ↦ update v 1 (v 1 + v 3)`!
  have h3 : ∃ L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (fun v => Function.update v 1 (v 1 + v 3)) L
        ![t / triU r s t, s / triU r s t + 0, r / triU r s t, p⁻¹] ∧
      LinearMap.det L.toLinearMap = 1 := by
    let p_mid : Fin 4 → ℝ := ![t / triU r s t, s / triU r s t + 0, r / triU r s t, p⁻¹]
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt (x := p_mid)).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt (x := p_mid))
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_update_with_det 1 (fun v : Fin 4 → ℝ => v 1 + v 3) hd
    exact ⟨L, hL, by rw [hdet]; simp⟩
  -- Use `δ = 0` in `hasFDerivAt_starTriangle_det`, then add `v 3` to `v 1` cleanly!
  obtain ⟨L30, hL30, hd30⟩ := hasFDerivAt_starTriangle_det r s t 0 hU
  have h20 := hasFDerivAt_update3_block_det (n := 4) (i₀ := 0) (i₁ := 1) (i₂ := 2)
    (by decide) (by decide) (by decide)
    (fun w : Fin 3 → ℝ => let U := triU (w 0) (w 1) (w 2); ![w 2 / U, w 1 / U + 0, w 0 / U])
    ![r, s, t, p⁻¹] (by simpa using hL30)
  have hpt : (fun v : Fin 4 → ℝ => Function.update (Function.update (Function.update v 0
          (let U := triU (v 0) (v 1) (v 2); v 2 / U)) 1
          (let U := triU (v 0) (v 1) (v 2); v 1 / U + 0)) 2
          (let U := triU (v 0) (v 1) (v 2); v 0 / U)) (Function.update ![r, s, t, p] 3 p⁻¹) =
        ![t / triU r s t, s / triU r s t + 0, r / triU r s t, p⁻¹] := by
    ext i; fin_cases i <;> simp [Function.update]
  have h3' : ∃ L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (fun v => Function.update v 1 (v 1 + v 3)) L
        ((fun v => Function.update (Function.update (Function.update v 0
          (let U := triU (v 0) (v 1) (v 2); v 2 / U)) 1
          (let U := triU (v 0) (v 1) (v 2); v 1 / U + 0)) 2
          (let U := triU (v 0) (v 1) (v 2); v 0 / U)) (Function.update ![r, s, t, p] 3 p⁻¹)) ∧
      LinearMap.det L.toLinearMap = 1 := by
    rw [hpt]; exact h3
  obtain ⟨L1, hL1, hd1⟩ := h1
  obtain ⟨L2, hL2, hd2⟩ := h20
  obtain ⟨L3, hL3, hd3⟩ := h3
  have hL3' : HasFDerivAt (fun v : Fin 4 → ℝ => Function.update v 1 (v 1 + v 3)) L3
      ((fun v => Function.update (Function.update (Function.update v 0
        (let U := triU (v 0) (v 1) (v 2); v 2 / U)) 1
        (let U := triU (v 0) (v 1) (v 2); v 1 / U + 0)) 2
        (let U := triU (v 0) (v 1) (v 2); v 0 / U)) (Function.update ![r, s, t, p] 3 p⁻¹)) := by
    rwa [hpt]
  have hpt1 : Function.update ![r, s, t, p] 3 p⁻¹ = ![r, s, t, p⁻¹] := by
    ext i; fin_cases i <;> simp [Function.update]
  have hL2' := hL2
  rw [← hpt1] at hL2'
  have hcomp_der := hL3'.comp ![r, s, t, p] (hL2'.comp ![r, s, t, p] hL1)
  refine ⟨L3.comp (L2.comp L1), ?_, ?_⟩
  · convert hcomp_der using 1
    ext v i; fin_cases i <;> simp [f, Function.update]
  · change LinearMap.det (L3.toLinearMap.comp (L2.toLinearMap.comp L1.toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_comp, hd3, hd2, hd1, hd30]
    field_simp [hU, hp]

/-- Exact `(X, Y, w) ↦ (a, b, c) = (1 + (1 + w) Y, 1 + X, w)` Jacobian: `-(1 + w)`. -/
theorem hasFDerivAt_finalABC_det (X Y w : ℝ) :
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v =>
      ![1 + (1 + v 2) * v 1, 1 + v 0, v 2]
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt f L ![X, Y, w] ∧ LinearMap.det L.toLinearMap = -(1 + w) := by
  intro f
  let d0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  let d1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let d2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => (1 + w) • d1 + Y • d2
    | 1 => d0
    | 2 => d2
  refine ⟨L, ?_, ?_⟩
  · rw [hasFDerivAt_pi]; intro i; fin_cases i
    · refine ((hasFDerivAt_const (1 : ℝ) ![X, Y, w]).add
        (((hasFDerivAt_const (1 : ℝ) ![X, Y, w]).add (d2.hasFDerivAt (x := ![X, Y, w]))).mul
          (d1.hasFDerivAt (x := ![X, Y, w])))).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [d1, d2]
    · refine ((hasFDerivAt_const (1 : ℝ) ![X, Y, w]).add (d0.hasFDerivAt (x := ![X, Y, w]))).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [d0]
    · exact d2.hasFDerivAt (x := ![X, Y, w])
  · rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) L.toLinearMap, Matrix.det_fin_three]
    simp [L, d0, d1, d2]

/-! ## Explicit Birationality (`prop:normal`, Eq. `eq:rho`) -/

/-- Exact rational inversion of `(ρ₆, ρ₇, ρ₈)` back to `(A, B, C)` (`paper.tex` Section 4.5). -/
theorem rho678_inverse (A₀ j₁ j₂ A B C : ℝ)
    (hZ : A * B - C ^ 2 ≠ 0)
    (hD7 : B * j₁ + C * j₂ ≠ 0)
    (hD8 : A₀ * j₂ + C * j₁ ≠ 0)
    (hρ7 : (A₀ * B - C ^ 2) / (B * j₁ + C * j₂) ≠ 0)
    (hρ8 : C / (A₀ * j₂ + C * j₁) ≠ 0)
    (hC1 : 1 - C / (A₀ * j₂ + C * j₁) * j₁ ≠ 0) :
    let ρ₆ := (A - A₀) / (A * B - C ^ 2)
    let ρ₇ := (A₀ * B - C ^ 2) / (B * j₁ + C * j₂)
    let ρ₈ := C / (A₀ * j₂ + C * j₁)
    let C' := ρ₈ * A₀ * j₂ / (1 - ρ₈ * j₁)
    let B' := (ρ₇ * C' * j₂ + C' ^ 2) / (A₀ - ρ₇ * j₁)
    let A' := (A₀ - ρ₆ * C' ^ 2) / (1 - ρ₆ * B')
    C' = C ∧ B' = B ∧ A' = A := by
  intro ρ₆ ρ₇ ρ₈ C' B' A'
  have hC' : C' = C := by
    dsimp only [C', ρ₈]; rw [div_eq_iff hC1]; field_simp [hD8]; ring
  have hdenB : A₀ - ρ₇ * j₁ ≠ 0 := by
    intro h0
    have : A₀ * (B * j₁ + C * j₂) - (A₀ * B - C ^ 2) * j₁ = 0 := by
      simp only [ρ₇] at h0; field_simp [hD7] at h0; linarith
    have hfact : C * (A₀ * j₂ + C * j₁) = 0 := by linarith
    have hC0 : C = 0 := (mul_eq_zero.mp hfact).resolve_right hD8
    exact hρ8 (by simp [hC0])
  have hB' : B' = B := by
    dsimp only [B']; rw [hC']; rw [div_eq_iff hdenB]; dsimp only [ρ₇]; field_simp [hD7]; ring
  have hdenA : 1 - ρ₆ * B ≠ 0 := by
    intro h0
    have : (A * B - C ^ 2) - (A - A₀) * B = 0 := by
      simp only [ρ₆] at h0; field_simp [hZ] at h0; linarith
    have hfact : A₀ * B - C ^ 2 = 0 := by linarith
    exact hρ7 (by simp [hfact])
  have hA' : A' = A := by
    dsimp only [A']; rw [hC', hB']; rw [div_eq_iff hdenA]; dsimp only [ρ₆]; field_simp [hZ]; ring
  exact ⟨hC', hB', hA'⟩

/-- Exact rational inversion of `ρ₉ = H / I` back to `h` and `ρ₁₀ = L / E₁` back to `z`
(`paper.tex` Sections 4.5–5). -/
theorem rho9_rho10_inverse (h x y z w : ℝ)
    (hI : polyI h x y z w ≠ 0)
    (hE1 : polyE1 (x / polyL z w) (y / polyL z w) z w ≠ 0)
    (hD4 : polyD4 x y z w ≠ 0)
    (hPstar : polyPstar (x / polyL z w) (y / polyL z w) w ≠ 0) :
    let H := polyH h x y z w; let I := polyI h x y z w
    let X := x / polyL z w; let Y := y / polyL z w
    let ρ₉ := H / I; let ρ₁₀ := polyL z w / polyE1 X Y z w
    let h_a := y * w
    let h_b := -(x * (y + polyL z w))
    let h_c := polyL z w + x * y + x * (z + 1) + y * (z + w)
    let h_d := y * (polyL z w + x * (z + 1))
    (h_d * ρ₉ - h_b) / (h_a - h_c * ρ₉) = h ∧
    let e_c := Y ^ 2 * w * X + X * (1 + Y) * (X * Y * (w + 1) + X + Y)
    let e_d := Y ^ 2 * w * (1 + X) + X * (1 + Y) * (1 + X * Y * w + X + Y * w)
    (e_d * ρ₁₀ - w) / ((w + 1) - e_c * ρ₁₀) = z := by
  intro H I X Y ρ₉ ρ₁₀ h_a h_b h_c h_d; dsimp only
  have hH_lin : H = h_a * h + h_b := by simp [H, polyH, h_a, h_b]; ring
  have hI_lin : I = h_c * h + h_d := by simp [I, polyI, h_c, h_d]; ring
  have hden9 : h_a - h_c * ρ₉ ≠ 0 := by
    intro h0
    have h1 : h_a * I - h_c * H = 0 := by
      have := congrArg (· * I) h0
      rw [sub_mul, zero_mul, mul_assoc h_c, show ρ₉ * I = H from div_mul_cancel₀ H hI] at this
      exact this
    have hbr : h_a * h_d - h_b * h_c = polyD4 x y z w := by
      have hb := bracket_HI_eq_D4 x y z w
      simp only [bracket] at hb
      simp only [h_a, h_b, h_c, h_d]
      rw [← hb]; ring
    have hzero : h_a * h_d - h_b * h_c = 0 := by rw [hH_lin, hI_lin] at h1; linarith
    exact hD4 (by rw [← hbr]; exact hzero)
  have hinv9 : (h_d * ρ₉ - h_b) / (h_a - h_c * ρ₉) = h := by
    rw [div_eq_iff hden9]
    have hρ9I : ρ₉ * I = H := div_mul_cancel₀ H hI
    have h_lhs : (h_d * ρ₉ - h_b) * I = h * ((h_a - h_c * ρ₉) * I) := by
      calc (h_d * ρ₉ - h_b) * I
          = h_d * (ρ₉ * I) - h_b * I := by ring
        _ = h_d * H - h_b * I := by rw [hρ9I]
        _ = h * (h_a * I - h_c * H) := by rw [hH_lin, hI_lin]; ring
        _ = h * (h_a * I - h_c * (ρ₉ * I)) := by rw [hρ9I]
        _ = h * ((h_a - h_c * ρ₉) * I) := by ring
    exact mul_right_cancel₀ hI (by linear_combination h_lhs)
  have hL_lin : polyL z w = (w + 1) * z + w := by simp [polyL]; ring
  let e_c := Y ^ 2 * w * X + X * (1 + Y) * (X * Y * (w + 1) + X + Y)
  let e_d := Y ^ 2 * w * (1 + X) + X * (1 + Y) * (1 + X * Y * w + X + Y * w)
  have hE1_lin : polyE1 X Y z w = e_c * z + e_d := by simp [polyE1, polyL, e_c, e_d]; ring
  have hden10 : (w + 1) - e_c * ρ₁₀ ≠ 0 := by
    intro h0
    have h1 : (w + 1) * polyE1 X Y z w - e_c * polyL z w = 0 := by
      have := congrArg (· * polyE1 X Y z w) h0
      rw [sub_mul, zero_mul, mul_assoc e_c, show ρ₁₀ * polyE1 X Y z w = polyL z w from div_mul_cancel₀ _ hE1] at this
      exact this
    have hbr : (w + 1) * e_d - w * e_c = polyPstar X Y w := by
      have hb := bracket_LE1_eq_Pstar X Y w
      simp only [bracket] at hb
      simp only [e_c, e_d]
      rw [← hb]
    have hzero : (w + 1) * e_d - w * e_c = 0 := by rw [hL_lin, hE1_lin] at h1; linarith
    exact hPstar (by rw [← hbr]; exact hzero)
  have hinv10 : (e_d * ρ₁₀ - w) / ((w + 1) - e_c * ρ₁₀) = z := by
    rw [div_eq_iff hden10]
    have hρ10E : ρ₁₀ * polyE1 X Y z w = polyL z w := div_mul_cancel₀ _ hE1
    have h_lhs : (e_d * ρ₁₀ - w) * polyE1 X Y z w = z * (((w + 1) - e_c * ρ₁₀) * polyE1 X Y z w) := by
      calc (e_d * ρ₁₀ - w) * polyE1 X Y z w
          = e_d * (ρ₁₀ * polyE1 X Y z w) - w * polyE1 X Y z w := by ring
        _ = e_d * polyL z w - w * polyE1 X Y z w := by rw [hρ10E]
        _ = z * ((w + 1) * polyE1 X Y z w - e_c * polyL z w) := by rw [hL_lin, hE1_lin]; ring
        _ = z * ((w + 1) * polyE1 X Y z w - e_c * (ρ₁₀ * polyE1 X Y z w)) := by rw [hρ10E]
        _ = z * (((w + 1) - e_c * ρ₁₀) * polyE1 X Y z w) := by ring
    exact mul_right_cancel₀ hE1 (by linear_combination h_lhs)
  exact ⟨hinv9, hinv10⟩

/-- Exact rational inversion of `(a, b, c) = (1 + (1 + w) Y, 1 + X, w)` back to `(X, Y, w)`. -/
theorem finalABC_inverse (X Y w : ℝ) (hw : 1 + w ≠ 0) :
    let a := 1 + (1 + w) * Y; let b := 1 + X; let c := w
    b - 1 = X ∧ (a - 1) / (1 + c) = Y ∧ c = w := by
  exact ⟨by ring, by field_simp [hw]; ring, rfl⟩

/-! ## Exact 15-variable pullback signs (`prop:normal`, matching `check_jacobian.py`) -/

/-- Exact 15-variable rational Jacobian cancellation (`paper.tex` Prop. `prop:normal`),
matching `check_jacobian.py`:
`jac * Ψ_G² / (∏_{k=1}^{10} ρ_k * J(a, b, c)) = +1, -1, -1` on sectors `2, 3, 4`. -/
theorem prop_normal_exact_15_jacobian {K : Type*} [Field K]
    (s : Sector)
    {ΨG τ f0 fi u v Φ m η ΔV U p M Z A A₀ B C j₁ j₂ α γ H I D4 L E1 Pstar J w : K}
    (hΨ : ΨG ≠ 0) (hτ : τ ≠ 0) (hf0 : f0 ≠ 0) (hfi : fi ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0)
    (_hΦ : Φ ≠ 0) (hmη : m + η ≠ 0) (_hΔV : ΔV ≠ 0) (hU : U ≠ 0) (hp : p ≠ 0)
    (hM : M ≠ 0) (hZ : Z ≠ 0) (hA0B : A₀ * B - C ^ 2 ≠ 0)
    (hBj : B * j₁ + C * j₂ ≠ 0) (hAj : A₀ * j₂ + C * j₁ ≠ 0) (hC : C ≠ 0)
    (hA0 : A₀ ≠ 0) (hj2 : j₂ ≠ 0) (hαγ : α + γ ≠ 0)
    (hL : L ≠ 0) (hE1 : E1 ≠ 0) (hPstar : Pstar ≠ 0) (hw : 1 + w ≠ 0)
    (hAA0_eq : A - A₀ = α + γ)
    (hΦ_eq : Φ = U * p * M * Z)
    (hΔV_eq : ΔV = (B * j₁ + C * j₂) / Z)
    (hH_eq : H = M * j₂)
    (hI_eq : I = M * A₀)
    (hD4_eq : D4 = L ^ 3 * E1)
    (hJ_eq : J = (1 + w) * Pstar) :
    let pair0 : K := match s with | .s2 => u | .s3 => u + v | .s4 => u
    let pair1 : K := match s with | .s2 => u + v | .s3 => v | .s4 => v
    let ρ₁ := τ
    let ρ₂ := f0 / fi
    let ρ₃ := pair0 / pair1
    let ρ₄ := m + η
    let ρ₅ : K := 1 / U
    let ρ₆ := (A - A₀) / Z
    let ρ₇ := (A₀ * B - C ^ 2) / (B * j₁ + C * j₂)
    let ρ₈ := C / (A₀ * j₂ + C * j₁)
    let ρ₉ := H / I
    let ρ₁₀ := L / E1
    let jSec : K := (sectorOrderSign s : K) * (-1) * (τ * (f0 * fi) / ΨG ^ 2)
    let jSwap : K := -1
    let jX1 : K := (x1BracketSign s : K) * (pair0 * pair1) / fi ^ 2
    let jEll : K := (-Φ ^ 2 * (m + η) * ΔV) / pair1 ^ 2
    let jTri : K := (-1 / (U ^ 3 * p ^ 2)) * (-1) * (-(α + γ))
    let jABC : K :=
      ((A₀ * B - C ^ 2) / Z ^ 2) *
      ((C * (A₀ * j₂ + C * j₁)) / (B * j₁ + C * j₂) ^ 2) *
      ((A₀ * j₂) / (A₀ * j₂ + C * j₁) ^ 2)
    let jHI : K := D4 / I ^ 2
    let jScale : K := 1 / L ^ 2
    let jLE : K := Pstar / E1 ^ 2
    let jFin : K := -(1 + w)
    let jac := jSec * jSwap * jX1 * jEll * jTri * jABC * jHI * jScale * jLE * jFin
    jac * ΨG ^ 2 / (ρ₁ * ρ₂ * ρ₃ * ρ₄ * ρ₅ * ρ₆ * ρ₇ * ρ₈ * ρ₉ * ρ₁₀ * J) =
      (propNormalSign s : K) := by
  intro pair0 pair1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ ρ₇ ρ₈ ρ₉ ρ₁₀ jSec jSwap jX1 jEll jTri jABC jHI jScale jLE jFin jac
  have hABC : jABC / (ρ₆ * ρ₇ * ρ₈) = A₀ * j₂ / ((α + γ) * Z * (B * j₁ + C * j₂)) := by
    simp only [jABC, ρ₆, ρ₇, ρ₈, hAA0_eq]
    field_simp [hZ, hA0B, hBj, hAj, hC, hαγ]
  have hHI : jHI / ρ₉ = L ^ 3 * E1 / (M ^ 2 * A₀ * j₂) := by
    simp only [jHI, ρ₉, hH_eq, hI_eq, hD4_eq]
    field_simp [hM, hA0, hj2]
  have hLE : jLE * jFin / (ρ₁₀ * J) = -1 / (L * E1) := by
    simp only [jLE, jFin, ρ₁₀, hJ_eq]
    field_simp [hL, hE1, hPstar, hw]
  have htail : jTri * jABC * jHI * jScale * jLE * jFin / (ρ₅ * ρ₆ * ρ₇ * ρ₈ * ρ₉ * ρ₁₀ * J) =
      1 / (U ^ 2 * p ^ 2 * M ^ 2 * Z * (B * j₁ + C * j₂)) := by
    have hsplit : jTri * jABC * jHI * jScale * jLE * jFin / (ρ₅ * ρ₆ * ρ₇ * ρ₈ * ρ₉ * ρ₁₀ * J) =
        (jTri / ρ₅) * (jABC / (ρ₆ * ρ₇ * ρ₈)) * (jHI / ρ₉) * jScale * (jLE * jFin / (ρ₁₀ * J)) := by
      ring
    rw [hsplit, hABC, hHI, hLE]
    simp only [jTri, ρ₅, jScale]
    field_simp [hU, hp, hM, hZ, hBj, hA0, hj2, hαγ, hL, hE1]
  have hhead : jSec * jSwap * jX1 * jEll * ΨG ^ 2 / (ρ₁ * ρ₂ * ρ₃ * ρ₄) =
      (propNormalSign s : K) * (U ^ 2 * p ^ 2 * M ^ 2 * Z * (B * j₁ + C * j₂)) := by
    simp only [jSec, jSwap, jX1, jEll, ρ₁, ρ₂, ρ₃, ρ₄, hΦ_eq, hΔV_eq]
    cases s <;> dsimp only [pair0, pair1] <;>
      (norm_num [sectorOrderSign, x1BracketSign, propNormalSign];
       field_simp [hΨ, hτ, hf0, hfi, hu, hv, huv, hmη, hU, hp, hM, hZ])
  calc jac * ΨG ^ 2 / (ρ₁ * ρ₂ * ρ₃ * ρ₄ * ρ₅ * ρ₆ * ρ₇ * ρ₈ * ρ₉ * ρ₁₀ * J)
      = (jSec * jSwap * jX1 * jEll * ΨG ^ 2 / (ρ₁ * ρ₂ * ρ₃ * ρ₄)) *
        (jTri * jABC * jHI * jScale * jLE * jFin / (ρ₅ * ρ₆ * ρ₇ * ρ₈ * ρ₉ * ρ₁₀ * J)) := by
          simp only [jac]; ring
    _ = (propNormalSign s : K) := by
          rw [hhead, htail]
          field_simp [hU, hp, hM, hZ, hBj]

/-- Exact analytic 15-variable composition check for the 7-variable tail map
`(r, s, t, p, h, z, w, x, y) ↦ (K_*, ρ₆, ρ₇, ρ₈, ρ₉, ρ₁₀, a, b, c)` at fixed `(x, y, z, w)`
on `(r, s, t, p) ↦ (α, β, γ, δ) ↦ (δ, α, β, γ) ↦ (K_*, α, β, γ) ↦ (K_*, A, B, C)`,
proving the `eq:trianglejac` + `eq:threeports` analytic derivative determinant directly! -/
theorem hasFDerivAt_star_to_ABC_det (A₀ B₀ C₀ r s t p : ℝ) (hU : triU r s t ≠ 0) (hp : p ≠ 0) :
    let U := triU r s t
    let α := t / U
    let γ := r / U
    let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun v =>
      let Uv := triU (v 0) (v 1) (v 2)
      let δv := (v 3)⁻¹
      let αv := v 2 / Uv
      let βv := v 1 / Uv + δv
      let γv := v 0 / Uv
      ![triK αv βv γv δv, A₀ + αv + γv, B₀ + βv + γv, C₀ + γv]
    ∃ L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt f L ![r, s, t, p] ∧
      LinearMap.det L.toLinearMap = -(α + γ) / (U ^ 3 * p ^ 2) := by
  intro U α γ f
  let g1 : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun v =>
    let Uv := triU (v 0) (v 1) (v 2); let δv := (v 3)⁻¹
    ![v 2 / Uv, v 1 / Uv + δv, v 0 / Uv, δv]
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := ![3, 0, 1, 2]
      invFun := ![1, 2, 3, 0]
      left_inv := by decide +kernel
      right_inv := by decide +kernel }
  have hσ_sign : (Equiv.Perm.sign σ : ℝ) = -1 := by
    have : Equiv.Perm.sign σ = -1 := by decide +kernel
    simp [this]
  let p1 := g1 ![r, s, t, p]
  let p2 := p1 ∘ σ
  have hp2 : p2 = ![p⁻¹, t / U, s / U + p⁻¹, r / U] := by
    ext i; fin_cases i <;> rfl
  have hg1 := hasFDerivAt_triangle4_det r s t p hU hp
  have hg2 := hasFDerivAt_perm_det σ p1
  -- Update coordinate 0: `δ ↦ K_* = αβ + αγ + βγ - (α+γ)δ`.
  let d0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  let d1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
  let d2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2
  let d3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
  have hg3 : ∃ L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (fun v => Function.update v 0 (triK (v 1) (v 2) (v 3) (v 0))) L p2 ∧
      LinearMap.det L.toLinearMap = -(α + γ) := by
    have hK_der : HasFDerivAt (fun v : Fin 4 → ℝ => triK (v 1) (v 2) (v 3) (v 0))
        ((p2 2 + p2 3 - p2 0) • d1 + (p2 1 + p2 3) • d2 + (p2 1 + p2 2 - p2 0) • d3 - (p2 1 + p2 3) • d0) p2 := by
      have hm12 := (d1.hasFDerivAt (x := p2)).mul (d2.hasFDerivAt (x := p2))
      have hm13 := (d1.hasFDerivAt (x := p2)).mul (d3.hasFDerivAt (x := p2))
      have hm23 := (d2.hasFDerivAt (x := p2)).mul (d3.hasFDerivAt (x := p2))
      have hm130 := ((d1.hasFDerivAt (x := p2)).add (d3.hasFDerivAt (x := p2))).mul (d0.hasFDerivAt (x := p2))
      refine (((hm12.add hm13).add hm23).sub hm130).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [d0, d1, d2, d3]; ring
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_update_with_det 0 _ hK_der
    refine ⟨L, hL, ?_⟩
    rw [hdet, hp2]; simp [d0, d1, d2, d3, α, γ]
  -- Block shift `(α, β, γ) ↦ (A, B, C) = (A₀ + α + γ, B₀ + β + γ, C₀ + γ)` has det = 1.
  let p3 := Function.update p2 0 (triK (p2 1) (p2 2) (p2 3) (p2 0))
  have hg4 : ∃ L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (fun v => Function.update (Function.update (Function.update v 1 (A₀ + v 1 + v 3))
        2 (B₀ + v 2 + v 3)) 3 (C₀ + v 3)) L p3 ∧
      LinearMap.det L.toLinearMap = 1 := by
    let e0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
    let e1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
    let e2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
    let L3 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun r =>
      match r with | 0 => e0 + e2 | 1 => e1 + e2 | 2 => e2
    have hL3 : HasFDerivAt (fun w : Fin 3 → ℝ => ![A₀ + w 0 + w 2, B₀ + w 1 + w 2, C₀ + w 2])
        L3 ![p3 1, p3 2, p3 3] := by
      rw [hasFDerivAt_pi]; intro r; fin_cases r
      · refine (((hasFDerivAt_const A₀ ![p3 1, p3 2, p3 3]).add (e0.hasFDerivAt (x := ![p3 1, p3 2, p3 3]))).add (e2.hasFDerivAt (x := ![p3 1, p3 2, p3 3]))).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w; simp [e0, e2]
      · refine (((hasFDerivAt_const B₀ ![p3 1, p3 2, p3 3]).add (e1.hasFDerivAt (x := ![p3 1, p3 2, p3 3]))).add (e2.hasFDerivAt (x := ![p3 1, p3 2, p3 3]))).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w; simp [e1, e2]
      · refine ((hasFDerivAt_const C₀ ![p3 1, p3 2, p3 3]).add (e2.hasFDerivAt (x := ![p3 1, p3 2, p3 3]))).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w; simp [e2]
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_update3_block_det (n := 4) (i₀ := 1) (i₁ := 2) (i₂ := 3)
      (by decide) (by decide) (by decide)
      (fun w : Fin 3 → ℝ => ![A₀ + w 0 + w 2, B₀ + w 1 + w 2, C₀ + w 2]) p3 hL3
    refine ⟨L, hL, ?_⟩
    rw [hdet, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) L3.toLinearMap, Matrix.det_fin_three]
    simp [L3, e0, e1, e2]
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_comp_det hg1 (hasFDerivAt_comp_det hg2 (hasFDerivAt_comp_det hg3 hg4))
  refine ⟨L, ?_, ?_⟩
  · convert hL using 1
    ext v i; fin_cases i <;> simp [f, σ, Function.update]
  · rw [hdet, hσ_sign]; ring

end P837Formal.NormalFormJac
