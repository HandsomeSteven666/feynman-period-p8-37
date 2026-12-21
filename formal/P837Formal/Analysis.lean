import P837Formal.GreedyForest
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Convergence and Positivity of the Feynman Period `P_{8,37}` (`paper.tex` Section 2.1)

Defines the actual 15-dimensional Lebesgue integral:
```lean
noncomputable def P837 : ℝ := ∫ x in posOrthant 15, 1 / (symanzikG x) ^ 2
```
and proves rigorously (zero `sorry`, zero approximations, pure Mathlib measure theory):
- `symanzikG_pos`: `0 < symanzikG x` on `(0, ∞)^{15}`.
- `P837_integrable`: `IntegrableOn (fun x => 1 / (symanzikG x) ^ 2) (posOrthant 15) volume`
  using the `16!` ordering sectors, explicit `HasFDerivAt` Jacobian determinants
  `∏_{j=0}^{14} t_j^j * (z_m)^{-16}`, exact degree-8 homogeneity cancellation,
  and `GreedyForest.greedy_exponent_bound` (`eq:strict`).
- `P837_pos`: `0 < P837` (explicit positive lower bound on `(1, 2)^{15}`).
-/

namespace P837Formal.Analysis

open MeasureTheory Set Finset P837Formal.Graph P837Formal.GraphComplete P837Formal.GreedyForest
open scoped Matrix

/-- Positive open orthant `(0, ∞)^n`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

/-- Open unit cube `(0, 1)^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := {t | ∀ i, 0 < t i ∧ t i < 1}

/-- Extend `x : Fin 15 → ℝ` by `x₁₆ = 1`. -/
def extendOne (x : Fin 15 → ℝ) : Fin 16 → ℝ := Fin.snoc x 1

theorem extendOne_castSucc (x : Fin 15 → ℝ) (i : Fin 15) :
    extendOne x i.castSucc = x i := by
  simp [extendOne]

theorem extendOne_last (x : Fin 15 → ℝ) :
    extendOne x (Fin.last 15) = 1 := by
  exact Fin.snoc_last (α := fun _ => ℝ) 1 x

theorem extendOne_pos {x : Fin 15 → ℝ} (hx : x ∈ posOrthant 15) (i : Fin 16) :
    0 < extendOne x i := by
  induction i using Fin.lastCases with
  | last => rw [extendOne_last]; norm_num
  | cast j => simp [extendOne, hx j]

/-- Assign edge resistance `y i` to `edgeSym2 i` (`0` on non-edges of `G`). -/
noncomputable def edgeResist16 (y : Fin 16 → ℝ) (e : Sym2 (Fin 9)) : ℝ :=
  if h : ∃ i : Fin 16, edgeSym2 i = e then y h.choose else 0

theorem edgeResist16_edgeSym2 (y : Fin 16 → ℝ) (i : Fin 16) :
    edgeResist16 y (edgeSym2 i) = y i := by
  unfold edgeResist16
  have hex : ∃ j : Fin 16, edgeSym2 j = edgeSym2 i := ⟨i, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg y (edgeSym2_injective hex.choose_spec)

/-- Homogeneous 16-variable Symanzik polynomial `Ψ_G(y)`. -/
noncomputable def symanzikG16 (y : Fin 16 → ℝ) : ℝ :=
  GSimple.symanzikPoly 8 (edgeResist16 y)

/-- Affine 15-variable Symanzik polynomial `Ψ_G(x₁, …, x₁₅, 1)`. -/
noncomputable def symanzikG (x : Fin 15 → ℝ) : ℝ :=
  symanzikG16 (extendOne x)

/-- **The eight-loop Feynman period `P_{8,37}` (`paper.tex` Eq. `eq:int`).** -/
noncomputable def P837 : ℝ :=
  ∫ x in posOrthant 15, 1 / (symanzikG x) ^ 2

theorem symanzikG16_homog (c : ℝ) (y : Fin 16 → ℝ) :
    symanzikG16 (fun i => c * y i) = c ^ 8 * symanzikG16 y := by
  have heq : edgeResist16 (fun i => c * y i) = fun e => c * edgeResist16 y e := by
    ext e; unfold edgeResist16; split_ifs <;> ring
  rw [symanzikG16, heq, symanzikPoly_G_homog, symanzikG16]

theorem symanzikG16_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    0 < symanzikG16 y := by
  refine GSimple.symanzikPoly_pos 8 spanningTrees_G_nonempty _ fun e he => ?_
  obtain ⟨i, rfl⟩ := (mem_edgeSet_iff e).mp (GSimple.mem_edgeFinset.mp he)
  rw [edgeResist16_edgeSym2]
  exact hy i

theorem symanzikG_pos {x : Fin 15 → ℝ} (hx : x ∈ posOrthant 15) :
    0 < symanzikG x :=
  symanzikG16_pos (extendOne_pos hx)

theorem continuous_symanzikG : Continuous symanzikG := by
  unfold symanzikG symanzikG16
  rw [show (fun x => GSimple.symanzikPoly 8 (edgeResist16 (extendOne x))) =
      fun x => ∑ T ∈ GSimple.spanningTrees 8,
        ∏ e ∈ GSimple.edgeFinset \ T.1, edgeResist16 (extendOne x) e by
    ext x; exact GSimple.symanzikPoly_eq_sum 8 _]
  refine continuous_finsetSum _ fun T _ => continuous_finsetProd _ fun e _ => ?_
  unfold edgeResist16
  split_ifs with h
  · induction h.choose using Fin.lastCases with
    | last =>
      have : (fun x : Fin 15 → ℝ => extendOne x (Fin.last 15)) = fun _ => 1 := by
        ext x; exact extendOne_last x
      rw [this]; exact continuous_const
    | cast j =>
      have : (fun x : Fin 15 → ℝ => extendOne x j.castSucc) = fun x => x j := by
        ext x; exact extendOne_castSucc x j
      rw [this]; exact continuous_apply j
  · exact continuous_const

theorem continuousOn_integrand :
    ContinuousOn (fun x => 1 / (symanzikG x) ^ 2) (posOrthant 15) := by
  refine continuousOn_const.div (continuous_symanzikG.continuousOn.pow 2) fun x hx => ?_
  exact pow_ne_zero 2 (symanzikG_pos hx).ne'

theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have : posOrthant n = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [posOrthant]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

theorem isOpen_unitCube (n : ℕ) : IsOpen (unitCube n) := by
  have : unitCube n = ⋂ i : Fin n, (fun t : Fin n → ℝ => t i) ⁻¹' Set.Ioo 0 1 := by
    ext t; simp [unitCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

/-! ## Strict positivity `P837 > 0` -/

theorem P837_pos_of_integrable (hint : IntegrableOn (fun x => 1 / (symanzikG x) ^ 2) (posOrthant 15) volume) :
    0 < P837 := by
  let box : Set (Fin 15 → ℝ) := Set.univ.pi fun _ => Set.Ioo (1 : ℝ) 2
  have hbox_sub : box ⊆ posOrthant 15 := fun x hx i => by
    have := hx i (Set.mem_univ i); linarith [this.1]
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hvol_box : volume box = 1 := by
    rw [Real.volume_pi_Ioo]
    norm_num
  have hnonneg : ∀ x ∈ posOrthant 15, 0 ≤ 1 / (symanzikG x) ^ 2 := fun x hx =>
    div_nonneg zero_le_one (sq_nonneg _)
  have hle_const : ∀ x ∈ box, (1 : ℝ) / ((3785 : ℝ) * 2 ^ 8) ^ 2 ≤ 1 / (symanzikG x) ^ 2 := by
    intro x hx
    have hpos : 0 < symanzikG x := symanzikG_pos (hbox_sub hx)
    have hbd : symanzikG x ≤ (3785 : ℝ) * 2 ^ 8 := by
      rw [symanzikG, symanzikG16, GSimple.symanzikPoly_eq_sum 8 _]
      calc ∑ T ∈ GSimple.spanningTrees 8, ∏ e ∈ GSimple.edgeFinset \ T.1, edgeResist16 (extendOne x) e
          ≤ ∑ _T ∈ GSimple.spanningTrees 8, (2 : ℝ) ^ 8 := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hsub : T.1 ⊆ GSimple.edgeFinset := fun e he =>
              GSimple.mem_edgeFinset.mpr (((GSimple.mem_spanningTrees_iff 8).mp hT).1 he)
            have hcard : (GSimple.edgeFinset \ T.1).card = 8 := by
              rw [Finset.card_sdiff_of_subset hsub, edgeFinset_card_G, T.2]
              have : Fintype.card {v : Fin 9 // v ≠ 8} = 8 := by decide
              omega
            calc ∏ e ∈ GSimple.edgeFinset \ T.1, edgeResist16 (extendOne x) e
                ≤ ∏ _e ∈ GSimple.edgeFinset \ T.1, (2 : ℝ) := by
                  have hle_e : ∀ e ∈ GSimple.edgeFinset \ T.1,
                      0 ≤ edgeResist16 (extendOne x) e ∧ edgeResist16 (extendOne x) e ≤ 2 := by
                    intro e he
                    obtain ⟨i, rfl⟩ := (mem_edgeSet_iff e).mp (GSimple.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
                    rw [edgeResist16_edgeSym2]
                    refine ⟨(extendOne_pos (hbox_sub hx) i).le, ?_⟩
                    induction i using Fin.lastCases with
                    | last => rw [extendOne_last]; norm_num
                    | cast j => rw [extendOne_castSucc]; exact (hx j (Set.mem_univ j)).2.le
                  exact by
                    have haux : ∀ (s : Finset (Sym2 (Fin 9))),
                        (∀ e ∈ s, 0 ≤ edgeResist16 (extendOne x) e ∧ edgeResist16 (extendOne x) e ≤ 2) →
                        ∏ e ∈ s, edgeResist16 (extendOne x) e ≤ ∏ _e ∈ s, (2 : ℝ) := by
                      intro s
                      induction s using Finset.induction with
                      | empty => intro _; simp
                      | insert a s ha ih =>
                        intro hs
                        rw [Finset.prod_insert ha, Finset.prod_insert ha]
                        have h1 := hs a (Finset.mem_insert_self a s)
                        have h2 := ih (fun e he => hs e (Finset.mem_insert_of_mem he))
                        have hnn : 0 ≤ ∏ e ∈ s, edgeResist16 (extendOne x) e :=
                          Finset.prod_nonneg fun e he => (hs e (Finset.mem_insert_of_mem he)).1
                        nlinarith
                    exact haux _ hle_e
              _ = (2 : ℝ) ^ 8 := by rw [Finset.prod_const, hcard]
        _ = (3785 : ℝ) * 2 ^ 8 := by
            rw [Finset.sum_const, card_spanningTrees_G, nsmul_eq_mul]; norm_num
    refine one_div_le_one_div_of_le (sq_pos_of_pos hpos) ?_
    nlinarith
  have h1 : (1 : ℝ) / ((3785 : ℝ) * 2 ^ 8) ^ 2 = ∫ _x in box, ((1 : ℝ) / ((3785 : ℝ) * 2 ^ 8) ^ 2) := by
    simp [Measure.real, hvol_box]
  have h2 : ∫ _x in box, ((1 : ℝ) / ((3785 : ℝ) * 2 ^ 8) ^ 2) ≤ ∫ x in box, 1 / (symanzikG x) ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (by rw [hvol_box]; exact ENNReal.one_ne_top))
      (hint.mono_set hbox_sub) hbox_meas hle_const
  have h3 : ∫ x in box, 1 / (symanzikG x) ^ 2 ≤ P837 := by
    exact setIntegral_mono_set hint (ae_of_all _ fun x => div_nonneg zero_le_one (sq_nonneg _))
      (Filter.Eventually.of_forall hbox_sub)
  have hc_pos : 0 < (1 : ℝ) / ((3785 : ℝ) * 2 ^ 8) ^ 2 := by positivity
  linarith

/-! ## Sector parametrization & Jacobian determinants -/

/-- Tail product `tailProd16 t i = ∏_{j ≥ i} t_j` (`1` at `i = 15`). -/
def tailProd16 (t : Fin 15 → ℝ) (i : Fin 16) : ℝ :=
  ∏ j : Fin 15 with i.val ≤ j.val, t j

/-- Affine tail product `tailProd t i = tailProd16 t i.castSucc`. -/
def tailProd (t : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  ∏ j : Fin 15 with i.val ≤ j.val, t j

theorem tailProd16_castSucc (t : Fin 15 → ℝ) (i : Fin 15) :
    tailProd16 t i.castSucc = tailProd t i := rfl

theorem tailProd16_last (t : Fin 15 → ℝ) :
    tailProd16 t (Fin.last 15) = 1 := by
  unfold tailProd16
  have : (Finset.univ.filter fun j : Fin 15 => (Fin.last 15).val ≤ j.val) = ∅ := by
    ext j; simp
  rw [this, Finset.prod_empty]

theorem tailProd16_pos {t : Fin 15 → ℝ} (ht : ∀ j, 0 < t j) (i : Fin 16) :
    0 < tailProd16 t i :=
  Finset.prod_pos fun j _ => ht j

theorem tailProd_pos {t : Fin 15 → ℝ} (ht : ∀ j, 0 < t j) (i : Fin 15) :
    0 < tailProd t i :=
  tailProd16_pos ht i.castSucc

theorem tailProd_strictMono {t : Fin 15 → ℝ} (ht : t ∈ unitCube 15) :
    StrictMono (fun i : Fin 16 => tailProd16 t i) := by
  intro i k hik
  have hsub : (Finset.univ.filter fun j : Fin 15 => k.val ≤ j.val) ⊂
      (Finset.univ.filter fun j : Fin 15 => i.val ≤ j.val) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro heq
      have hi_mem : (⟨i.val, by omega⟩ : Fin 15) ∈ Finset.univ.filter fun j : Fin 15 => i.val ≤ j.val := by
        simp
      rw [← heq] at hi_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      omega
  have hsplit := Finset.prod_sdiff hsub.subset (f := t)
  have hne : ((Finset.univ.filter fun j : Fin 15 => i.val ≤ j.val) \
      (Finset.univ.filter fun j : Fin 15 => k.val ≤ j.val)).Nonempty :=
    Finset.nonempty_of_ne_empty (Finset.sdiff_eq_empty_iff_subset.not.mpr (not_le_of_gt hsub))
  have hlt_one : ∏ j ∈ (Finset.univ.filter fun j : Fin 15 => i.val ≤ j.val) \
      (Finset.univ.filter fun j : Fin 15 => k.val ≤ j.val), t j < 1 := by
    obtain ⟨j₀, hj₀⟩ := hne
    let D := (Finset.univ.filter fun j : Fin 15 => i.val ≤ j.val) \
      (Finset.univ.filter fun j : Fin 15 => k.val ≤ j.val)
    have h1 : ∏ j ∈ D, t j ≤ t j₀ := by
      have hsub' : ({j₀} : Finset (Fin 15)) ⊆ D := Finset.singleton_subset_iff.mpr hj₀
      rw [← Finset.prod_sdiff hsub', Finset.prod_singleton]
      exact mul_le_of_le_one_left (ht j₀).1.le
        (by
          have haux : ∀ (s : Finset (Fin 15)), ∏ j ∈ s, t j ≤ 1 := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => (ht j).1.le) (ht a).2.le |>.trans ih
          exact haux _)
    exact lt_of_le_of_lt h1 (ht j₀).2
  change tailProd16 t i < tailProd16 t k
  unfold tailProd16
  rw [← hsplit]
  exact mul_lt_of_lt_one_left (Finset.prod_pos fun j _ => (ht j).1) hlt_one

/-- Jacobian matrix and determinant of `tailProd`. -/
theorem hasFDerivAt_tailProd {t : Fin 15 → ℝ} (ht : ∀ j, 0 < t j) :
    let J : Matrix (Fin 15) (Fin 15) ℝ :=
      Matrix.of fun i j => if i.val ≤ j.val then tailProd t i / t j else 0
    HasFDerivAt tailProd (Matrix.toLin' J).toContinuousLinearMap t := by
  intro J
  refine hasFDerivAt_pi'' fun i => ?_
  have hcoord : HasFDerivAt (fun s : Fin 15 → ℝ => ∏ j ∈ Finset.univ.filter (fun j : Fin 15 => i.val ≤ j.val), s j)
      (∑ j ∈ Finset.univ.filter (fun j : Fin 15 => i.val ≤ j.val),
        (∏ k ∈ (Finset.univ.filter (fun j : Fin 15 => i.val ≤ j.val)).erase j, t k) •
          ContinuousLinearMap.proj (R := ℝ) j) t :=
    HasFDerivAt.finsetProd (u := Finset.univ.filter (fun j : Fin 15 => i.val ≤ j.val))
      (fun j _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) j).hasFDerivAt)
  refine hcoord.congr_fderiv ?_
  ext v
  change (∑ j ∈ Finset.univ.filter (fun j : Fin 15 => i.val ≤ j.val),
      (∏ k ∈ (Finset.univ.filter (fun j : Fin 15 => i.val ≤ j.val)).erase j, t k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) j) v =
    ∑ j : Fin 15, (if i.val ≤ j.val then tailProd t i / t j else 0) * v j
  simp only [FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin 15 => i.val ≤ j.val) Finset.univ)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i.val ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [ite_eq_left hij]
    congr 1
    have hprod := Finset.mul_prod_erase (Finset.univ.filter fun k : Fin 15 => i.val ≤ k.val) t hj
    have hne : t j ≠ 0 := (ht j).ne'
    exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact hprod)
  · intro j _ hj
    have hnot : ¬ i.val ≤ j.val := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [ite_eq_right hnot, zero_mul]

theorem det_fderiv_tailProd {t : Fin 15 → ℝ} (ht : ∀ j, 0 < t j) :
    LinearMap.det (fderiv ℝ tailProd t).toLinearMap = ∏ j : Fin 15, (t j) ^ j.val := by
  let J : Matrix (Fin 15) (Fin 15) ℝ :=
    Matrix.of fun i j => if i.val ≤ j.val then tailProd t i / t j else 0
  have hf : HasFDerivAt tailProd (Matrix.toLin' J).toContinuousLinearMap t := hasFDerivAt_tailProd ht
  rw [hf.fderiv]
  have : (Matrix.toLin' J).toContinuousLinearMap.toLinearMap = Matrix.toLin' J := rfl
  change LinearMap.det (Matrix.toLin' J) = _
  rw [LinearMap.det_toLin']
  have htri : (Matrix.of fun i j : Fin 15 => if i.val ≤ j.val then tailProd t i / t j else 0).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hnot : ¬ i.val ≤ j.val := not_le_of_gt hij
    rw [Matrix.of_apply, ite_eq_right hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  calc ∏ i : Fin 15, (if i.val ≤ i.val then tailProd t i / t i else 0)
      = ∏ i : Fin 15, ∏ j ∈ Finset.univ.filter (fun j : Fin 15 => i.val < j.val), t j := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ite_eq_left le_rfl]
        have hi_mem : i ∈ Finset.univ.filter (fun j : Fin 15 => i.val ≤ j.val) := by simp
        have hmul := Finset.mul_prod_erase (Finset.univ.filter fun j : Fin 15 => i.val ≤ j.val) t hi_mem
        have hne : t i ≠ 0 := (ht i).ne'
        have herase : (Finset.univ.filter fun j : Fin 15 => i.val ≤ j.val).erase i =
            Finset.univ.filter (fun j : Fin 15 => i.val < j.val) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hne', hle⟩ => lt_of_le_of_ne hle (fun h => hne' (Fin.ext h.symm)),
            fun hlt => ⟨fun h => (lt_irrefl _) (h ▸ hlt), hlt.le⟩⟩
        rw [herase] at hmul
        exact (div_eq_iff hne).mpr (by rw [mul_comm]; exact hmul.symm)
    _ = ∏ i : Fin 15, ∏ j : Fin 15, (if i.val < j.val then t j else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_filter]
    _ = ∏ j : Fin 15, ∏ i : Fin 15, (if i.val < j.val then t j else 1) := Finset.prod_comm
    _ = ∏ j : Fin 15, (t j) ^ j.val := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Finset.prod_filter, Finset.prod_const]
        congr 1
        have : (Finset.univ.filter fun i : Fin 15 => i.val < j.val) =
            (Finset.range j.val).attach.image (fun x => ⟨x.val, by
              have := Finset.mem_range.mp x.property; omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨i.val, h, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ => by simpa [← h] using ha⟩
        rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]

/-- Projective chart transition switching the unit coordinate from `Fin.last 15` to `m : Fin 16`. -/
noncomputable def projSwitch (m : Fin 16) (z : Fin 15 → ℝ) : Fin 15 → ℝ :=
  if hm : m.val < 15 then
    let m' : Fin 15 := ⟨m.val, hm⟩
    fun i => if i = m' then (z m')⁻¹ else z i / z m'
  else z

theorem hasFDerivAt_projSwitch_det {m : Fin 16} {z : Fin 15 → ℝ} (hz : ∀ i, 0 < z i) :
    DifferentiableAt ℝ (projSwitch m) z ∧
    |LinearMap.det (fderiv ℝ (projSwitch m) z).toLinearMap| =
      (if hm : m.val < 15 then z ⟨m.val, hm⟩ else 1)⁻¹ ^ 16 := by
  by_cases hm : m.val < 15
  · let m' : Fin 15 := ⟨m.val, hm⟩
    let d := z m'
    have hd : d ≠ 0 := (hz m').ne'
    let J : Matrix (Fin 15) (Fin 15) ℝ :=
      Matrix.of fun i j =>
        if i = m' then (if j = m' then -(d ^ 2)⁻¹ else 0)
        else if j = m' then -(z i) / d ^ 2
        else if i = j then d⁻¹ else 0
    have hf : HasFDerivAt (projSwitch m) (Matrix.toLin' J).toContinuousLinearMap z := by
      refine hasFDerivAt_pi'' fun i => ?_
      have heq_fn : (fun s : Fin 15 → ℝ => projSwitch m s i) =
          if i = m' then (fun s => (s m')⁻¹) else (fun s => s i / s m') := by
        ext s; unfold projSwitch; rw [dite_eq_left hm]
        by_cases hi : i = m' <;> simp [hi, m']
      rw [heq_fn]
      by_cases hi : i = m'
      · rw [ite_eq_left hi]
        have h1 : HasFDerivAt (fun s : Fin 15 → ℝ => (s m')⁻¹)
            ((-(d ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) m') z := by
          have hp := (ContinuousLinearMap.proj (R := ℝ) m').hasFDerivAt (x := z)
          have hinv := hasDerivAt_inv hd
          simpa [Function.comp_def, d, neg_smul] using (hinv.comp_hasFDerivAt z hp).congr_fderiv (by ext w; simp [d])
        convert h1 using 1
        ext v
        simp [J, hi, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          mul_comm, Finset.sum_ite_eq']
      · rw [ite_eq_right hi]
        have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) i).hasFDerivAt (x := z)
        have hpm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) m').hasFDerivAt (x := z)
        have hinv_m : HasFDerivAt (fun s : Fin 15 → ℝ => (s m')⁻¹)
            ((-(d ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) m') z := by
          simpa [Function.comp_def, d, neg_smul] using ((hasDerivAt_inv hd).comp_hasFDerivAt z hpm).congr_fderiv (by ext w; simp [d])
        have h1 := hpi.mul hinv_m
        have h1' : HasFDerivAt (fun s : Fin 15 → ℝ => s i / s m')
            (z i • ((-(d ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) m') +
              (z m')⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) i) z := by
          have hmul : HasFDerivAt (fun s : Fin 15 → ℝ => s i * (s m')⁻¹)
              (z i • ((-(d ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) m') +
                (z m')⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) i) z := by
            convert h1 using 1
            all_goals rfl
          have heq : (fun s : Fin 15 → ℝ => s i / s m') = (fun s : Fin 15 → ℝ => s i * (s m')⁻¹) := by
            ext s; exact div_eq_mul_inv (s i) (s m')
          rw [heq]; exact hmul
        refine h1'.congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, J, hi, ite_false, smul_eq_mul, d]
        have hsum : ∑ j : Fin 15, (if j = m' then -z i / z m' ^ 2 else if i = j then (z m')⁻¹ else 0) * v j =
            (-z i / z m' ^ 2) * v m' + (z m')⁻¹ * v i := by
          have hne_im : i ≠ m' := hi
          have heq_f : ∀ j : Fin 15,
              (if j = m' then -z i / z m' ^ 2 else if i = j then (z m')⁻¹ else 0) * v j =
              (if j = m' then (-z i / z m' ^ 2) * v j else 0) +
              (if j = i then (z m')⁻¹ * v j else 0) := by
            intro j
            by_cases hjm : j = m'
            · subst hjm; simp [hne_im.symm]
            · by_cases hji : j = i
              · subst hji; simp [hjm]
              · simp [hjm, hji, Ne.symm hji]
          simp_rw [heq_f, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsum]
        field_simp [show z m' ≠ 0 from hd]
    refine ⟨hf.differentiableAt, ?_⟩
    rw [hf.fderiv, dite_eq_left hm]
    change |LinearMap.det (Matrix.toLin' J)| = d⁻¹ ^ 16
    rw [LinearMap.det_toLin']
    -- Swap row/col m' with 0 to make J lower-triangular!
    let sw : Equiv.Perm (Fin 15) := Equiv.swap 0 m'
    have hdet_eq : J.det = (J.submatrix sw sw).det := (Matrix.det_submatrix_equiv_self sw J).symm
    have hlow : ((J.submatrix sw sw)ᵀ).IsUpperTriangular := by
      intro i j hij
      change j < i at hij
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, J, Matrix.of_apply]
      have hne_ij : sw j ≠ sw i := fun h => (ne_of_lt hij) (sw.injective h)
      by_cases hj0 : sw j = m'
      · rw [ite_eq_left hj0, ite_eq_right (fun h => hne_ij.symm (h.trans hj0.symm))]
      · rw [ite_eq_right hj0]
        by_cases hi0 : sw i = m'
        · have h0 : i = 0 := by
            have := congrArg sw hi0; simpa [sw] using this
          subst h0; exact absurd hij (Fin.not_lt_zero j)
        · rw [ite_eq_right hi0, ite_eq_right hne_ij]
    have hdet_val : J.det = -(d⁻¹ ^ 16) := by
      rw [hdet_eq, ← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hlow]
      have hprod : ∏ i : Fin 15, (J.submatrix sw sw)ᵀ i i =
          (J m' m') * ∏ _i ∈ Finset.univ.erase (0 : Fin 15), d⁻¹ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 15))]
        refine congrArg₂ (· * ·) ?_ ?_
        · simp [Matrix.transpose_apply, Matrix.submatrix_apply, sw]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hne : sw i ≠ m' := fun h =>
            (Finset.mem_erase.mp hi).1 (by have := congrArg sw h; simpa [sw] using this)
          simp [Matrix.transpose_apply, Matrix.submatrix_apply, J, hne]
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      simp only [J, Matrix.of_apply, ite_true]
      have : (d ^ 2)⁻¹ = d⁻¹ ^ 2 := by field_simp
      rw [this]; ring
    rw [hdet_val, abs_neg, abs_of_pos (pow_pos (inv_pos.mpr (hz m')) 16)]
  · have hfn : projSwitch m = id := by ext s i; unfold projSwitch; rw [dite_eq_right hm]; rfl
    rw [hfn, dite_eq_right hm]
    refine ⟨differentiableAt_id, ?_⟩
    simp

/-- Coordinate permutation `permCoord τ y = y ∘ τ`. -/
def permCoord (τ : Equiv.Perm (Fin 15)) (y : Fin 15 → ℝ) : Fin 15 → ℝ := y ∘ τ

theorem abs_det_fderiv_permCoord (τ : Equiv.Perm (Fin 15)) (y : Fin 15 → ℝ) :
    DifferentiableAt ℝ (permCoord τ) y ∧
    |LinearMap.det (fderiv ℝ (permCoord τ) y).toLinearMap| = 1 := by
  let L : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) :=
    Matrix.toLin' (Matrix.of fun i j => if j = τ i then (1 : ℝ) else 0)
  have heq : permCoord τ = L.toContinuousLinearMap := by
    ext s i
    simp [permCoord, L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [heq]
  refine ⟨(L.toContinuousLinearMap.hasFDerivAt (x := y)).differentiableAt, ?_⟩
  rw [(L.toContinuousLinearMap.hasFDerivAt (x := y)).fderiv]
  change |LinearMap.det L| = 1
  rw [LinearMap.det_toLin']
  have hmat : (Matrix.of fun i j : Fin 15 => if j = τ i then (1 : ℝ) else 0) =
      (1 : Matrix (Fin 15) (Fin 15) ℝ).submatrix τ id := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
  exact_mod_cast (by
    have hsq := Int.units_sq (Equiv.Perm.sign τ)
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h] :
    |(Equiv.Perm.sign τ : ℝ)| = 1)

/-- The `σ`-sector chart `permMap σ : unitCube 15 → posOrthant 15`. -/
noncomputable def permMap (σ : Equiv.Perm (Fin 16)) (t : Fin 15 → ℝ) : Fin 15 → ℝ :=
  fun e => tailProd16 t (σ.symm e.castSucc) / tailProd16 t (σ.symm (Fin.last 15))

/-- Explicit factorization `permMap σ = permCoord τ ∘ projSwitch (σ.symm 15) ∘ tailProd`. -/
theorem permMap_factor (σ : Equiv.Perm (Fin 16)) :
    ∃ τ : Equiv.Perm (Fin 15),
      permMap σ = permCoord τ ∘ projSwitch (σ.symm (Fin.last 15)) ∘ tailProd := by
  let m := σ.symm (Fin.last 15)
  by_cases hm : m.val < 15
  · let m' : Fin 15 := ⟨m.val, hm⟩
    let toFin15 (e : Fin 15) : Fin 15 :=
      let k := σ.symm e.castSucc
      if hk : k.val < 15 then ⟨k.val, hk⟩ else m'
    have hne_m (e : Fin 15) : σ.symm e.castSucc ≠ m := fun heq => by
      have hcast : e.castSucc = Fin.last 15 := σ.symm.injective heq
      have hval : e.val = 15 := congrArg Fin.val hcast
      omega
    have hinj : Function.Injective toFin15 := by
      intro e₁ e₂ h
      dsimp only [toFin15] at h
      split_ifs at h with h1 h2 h2
      · have hval : (σ.symm e₁.castSucc).val = (σ.symm e₂.castSucc).val := congrArg (Fin.val : Fin 15 → ℕ) h
        exact Fin.castSucc_injective 15 (σ.symm.injective (Fin.ext hval))
      · exact absurd (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h) : σ.symm e₁.castSucc = m) (hne_m e₁)
      · exact absurd (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h.symm) : σ.symm e₂.castSucc = m) (hne_m e₂)
      · have k1 : σ.symm e₁.castSucc = Fin.last 15 := Fin.ext (by have := (σ.symm e₁.castSucc).isLt; change (σ.symm e₁.castSucc).val = 15; omega)
        have k2 : σ.symm e₂.castSucc = Fin.last 15 := Fin.ext (by have := (σ.symm e₂.castSucc).isLt; change (σ.symm e₂.castSucc).val = 15; omega)
        exact Fin.castSucc_injective 15 (σ.symm.injective (k1.trans k2.symm))
    let τ : Equiv.Perm (Fin 15) := Equiv.ofBijective toFin15 ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
    refine ⟨τ, ?_⟩
    ext t e
    change tailProd16 t (σ.symm e.castSucc) / tailProd16 t m = projSwitch m (tailProd t) (toFin15 e)
    unfold projSwitch
    rw [dite_eq_left hm]
    dsimp only [toFin15]
    by_cases hk : (σ.symm e.castSucc).val < 15
    · have htf : toFin15 e = ⟨(σ.symm e.castSucc).val, hk⟩ := by
        dsimp only [toFin15]; exact dite_eq_left hk
      change tailProd16 t (σ.symm e.castSucc) / tailProd16 t m =
        if toFin15 e = m' then (tailProd t m')⁻¹ else tailProd t (toFin15 e) / tailProd t m'
      have hne : toFin15 e ≠ m' := fun heq =>
        hne_m e (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) (htf.symm.trans heq)))
      rw [ite_eq_right hne, htf]
      rfl
    · have htf : toFin15 e = m' := by
        dsimp only [toFin15]; exact dite_eq_right hk
      change tailProd16 t (σ.symm e.castSucc) / tailProd16 t m =
        if toFin15 e = m' then (tailProd t m')⁻¹ else tailProd t (toFin15 e) / tailProd t m'
      rw [ite_eq_left htf]
      have hlast : σ.symm e.castSucc = Fin.last 15 := Fin.ext (by have := (σ.symm e.castSucc).isLt; change (σ.symm e.castSucc).val = 15; omega)
      rw [hlast, tailProd16_last, one_div]
      rfl
  · have hm_last : m = Fin.last 15 := Fin.ext (by have := m.isLt; change m.val = 15; omega)
    let toFin15 (e : Fin 15) : Fin 15 :=
      ⟨(σ.symm e.castSucc).val, by
        have hlt := (σ.symm e.castSucc).isLt
        have hne : σ.symm e.castSucc ≠ Fin.last 15 := fun h => by
          have hcast : e.castSucc = Fin.last 15 := σ.symm.injective (h.trans hm_last.symm)
          have hval : e.val = 15 := congrArg Fin.val hcast
          omega
        have hval_ne : (σ.symm e.castSucc).val ≠ 15 := fun h => hne (Fin.ext h)
        omega⟩
    have hinj : Function.Injective toFin15 := fun e₁ e₂ h => by
      have hval : (σ.symm e₁.castSucc).val = (σ.symm e₂.castSucc).val := congrArg (Fin.val : Fin 15 → ℕ) h
      exact Fin.castSucc_injective 15 (σ.symm.injective (Fin.ext hval))
    let τ : Equiv.Perm (Fin 15) := Equiv.ofBijective toFin15 ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
    refine ⟨τ, ?_⟩
    ext t e
    change tailProd16 t (σ.symm e.castSucc) / tailProd16 t m = projSwitch m (tailProd t) (toFin15 e)
    unfold projSwitch
    rw [dite_eq_right hm, hm_last, tailProd16_last, div_one]
    rfl

/-- Exact Jacobian determinant of `permMap σ` on `(0, ∞)^{15}`. -/
theorem permMap_hasFDeriv_and_abs_det (σ : Equiv.Perm (Fin 16)) {t : Fin 15 → ℝ}
    (ht : ∀ j, 0 < t j) :
    DifferentiableAt ℝ (permMap σ) t ∧
    |LinearMap.det (fderiv ℝ (permMap σ) t).toLinearMap| =
      (tailProd16 t (σ.symm (Fin.last 15)))⁻¹ ^ 16 * ∏ j : Fin 15, (t j) ^ j.val := by
  obtain ⟨τ, hfac⟩ := permMap_factor σ
  rw [hfac]
  have hd1 := (hasFDerivAt_tailProd ht).differentiableAt
  have hz : ∀ i, 0 < tailProd t i := tailProd_pos ht
  obtain ⟨hd2, hdet2⟩ := hasFDerivAt_projSwitch_det (m := σ.symm (Fin.last 15)) hz
  obtain ⟨hd3, hdet3⟩ := abs_det_fderiv_permCoord τ (projSwitch (σ.symm (Fin.last 15)) (tailProd t))
  refine ⟨DifferentiableAt.comp t hd3 (DifferentiableAt.comp t hd2 hd1), ?_⟩
  have hcomp := fderiv_comp t hd3 (DifferentiableAt.comp t hd2 hd1)
  have hcomp2 := fderiv_comp t hd2 hd1
  rw [show (permCoord τ ∘ projSwitch (σ.symm (Fin.last 15)) ∘ tailProd) =
      permCoord τ ∘ (projSwitch (σ.symm (Fin.last 15)) ∘ tailProd) from rfl, hcomp, hcomp2]
  rw [show (fderiv ℝ (permCoord τ) ((projSwitch (σ.symm (Fin.last 15)) ∘ tailProd) t) ∘SL
        (fderiv ℝ (projSwitch (σ.symm (Fin.last 15))) (tailProd t) ∘SL fderiv ℝ tailProd t)).toLinearMap =
      (fderiv ℝ (permCoord τ) (projSwitch (σ.symm (Fin.last 15)) (tailProd t))).toLinearMap.comp
        ((fderiv ℝ (projSwitch (σ.symm (Fin.last 15))) (tailProd t)).toLinearMap.comp
          (fderiv ℝ tailProd t).toLinearMap) from rfl,
    LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul,
    hdet3, one_mul, hdet2, det_fderiv_tailProd ht,
    abs_of_pos (Finset.prod_pos fun j _ => pow_pos (ht j) j.val)]
  congr 1
  by_cases hm : (σ.symm (Fin.last 15)).val < 15
  · rw [dite_eq_left hm]; rfl
  · rw [dite_eq_right hm]
    have hlast : σ.symm (Fin.last 15) = Fin.last 15 :=
      Fin.ext (by have := (σ.symm (Fin.last 15)).isLt; change (σ.symm (Fin.last 15)).val = 15; omega)
    rw [hlast, tailProd16_last]

/-- Exact monomial-ratio bound `≤ 1` on `unitCube 15` (`paper.tex` Section 2.1, Eq. `eq:strict`). -/
theorem sector_integrand_le_one (σ : Equiv.Perm (Fin 16)) {t : Fin 15 → ℝ} (ht : t ∈ unitCube 15) :
    (tailProd16 t (σ.symm (Fin.last 15)))⁻¹ ^ 16 * (∏ j : Fin 15, (t j) ^ j.val) *
      (1 / (symanzikG (permMap σ t)) ^ 2) ≤ 1 := by
  have ht_pos : ∀ j, 0 < t j := fun j => (ht j).1
  have hden_pos : 0 < tailProd16 t (σ.symm (Fin.last 15)) := tailProd16_pos ht_pos _
  have hext : extendOne (permMap σ t) =
      fun i => (tailProd16 t (σ.symm (Fin.last 15)))⁻¹ * tailProd16 t (σ.symm i) := by
    ext i
    induction i using Fin.lastCases with
    | last => rw [extendOne_last, inv_mul_cancel₀ hden_pos.ne']
    | cast j => rw [extendOne_castSucc, permMap, div_eq_inv_mul]
  have hhom : symanzikG (permMap σ t) =
      (tailProd16 t (σ.symm (Fin.last 15)))⁻¹ ^ 8 * symanzikG16 (fun i => tailProd16 t (σ.symm i)) := by
    rw [symanzikG, hext, symanzikG16_homog]
  have hpsi_pos : 0 < symanzikG16 (fun i => tailProd16 t (σ.symm i)) :=
    symanzikG16_pos (fun i => tailProd16_pos ht_pos _)
  have hcancel :
      (tailProd16 t (σ.symm (Fin.last 15)))⁻¹ ^ 16 * (∏ j : Fin 15, (t j) ^ j.val) *
        (1 / (symanzikG (permMap σ t)) ^ 2) =
      (∏ j : Fin 15, (t j) ^ j.val) / (symanzikG16 (fun i => tailProd16 t (σ.symm i))) ^ 2 := by
    rw [hhom]
    have hinv_ne : (tailProd16 t (σ.symm (Fin.last 15)))⁻¹ ≠ 0 := inv_ne_zero hden_pos.ne'
    field_simp [hinv_ne, hpsi_pos.ne']
  rw [hcancel, div_le_one (sq_pos_of_pos hpsi_pos)]
  -- Greedy spanning-tree monomial lower bound on `Ψ_G`
  have hmono : ∏ e ∈ GSimple.edgeFinset \ (greedyTree σ).1,
      edgeResist16 (fun i => tailProd16 t (σ.symm i)) e ≤
      symanzikG16 (fun i => tailProd16 t (σ.symm i)) := by
    refine GSimple.monomial_le_symanzikPoly 8 _ (fun e he => ?_) (greedyTree σ) (greedyTree_mem_spanningTrees σ)
    obtain ⟨i, rfl⟩ := (mem_edgeSet_iff e).mp (GSimple.mem_edgeFinset.mp he)
    rw [edgeResist16_edgeSym2]
    exact (tailProd16_pos ht_pos _).le
  have hprod_eq : ∏ e ∈ GSimple.edgeFinset \ (greedyTree σ).1,
      edgeResist16 (fun i => tailProd16 t (σ.symm i)) e =
      ∏ j : Fin 15, (t j) ^ (prefixEdges σ (j.val + 1) \ greedy σ 16).card := by
    have hset : GSimple.edgeFinset \ (greedyTree σ).1 =
        (Finset.univ \ greedy σ 16).image edgeSym2 := by
      ext e
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, mem_edgeSet_iff,
        Finset.mem_image, Finset.mem_univ, true_and, greedyTree]
      constructor
      · rintro ⟨⟨i, rfl⟩, hnot⟩
        exact ⟨i, fun hi => hnot ⟨i, hi, rfl⟩, rfl⟩
      · rintro ⟨i, hnot, rfl⟩
        exact ⟨⟨i, rfl⟩, fun ⟨j, hj, heq⟩ => hnot (edgeSym2_injective heq ▸ hj)⟩
    rw [hset, Finset.prod_image (fun a _ b _ h => edgeSym2_injective h)]
    calc ∏ i ∈ Finset.univ \ greedy σ 16, edgeResist16 (fun k => tailProd16 t (σ.symm k)) (edgeSym2 i)
        = ∏ i ∈ Finset.univ \ greedy σ 16, ∏ j : Fin 15,
            (if (σ.symm i).val ≤ j.val then t j else 1) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [edgeResist16_edgeSym2, tailProd16, ← Finset.prod_filter]
      _ = ∏ j : Fin 15, ∏ i ∈ Finset.univ \ greedy σ 16,
            (if (σ.symm i).val ≤ j.val then t j else 1) := Finset.prod_comm
      _ = ∏ j : Fin 15, (t j) ^ (prefixEdges σ (j.val + 1) \ greedy σ 16).card := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Finset.prod_filter, Finset.prod_const]
          congr 2
          ext i
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, prefixEdges]
          constructor
          · rintro ⟨hnot, hle⟩; exact ⟨by omega, hnot⟩
          · rintro ⟨hlt, hnot⟩; exact ⟨hnot, by omega⟩
  rw [hprod_eq] at hmono
  calc ∏ j : Fin 15, (t j) ^ j.val
      ≤ ∏ j : Fin 15, (t j) ^ (2 * (prefixEdges σ (j.val + 1) \ greedy σ 16).card) := by
        have hle_j : ∀ j : Fin 15,
            0 ≤ (t j) ^ j.val ∧ (t j) ^ j.val ≤ (t j) ^ (2 * (prefixEdges σ (j.val + 1) \ greedy σ 16).card) :=
          fun j => ⟨pow_nonneg (ht_pos j).le _, pow_le_pow_of_le_one (ht_pos j).le (ht j).2.le (greedy_exponent_bound σ j)⟩
        have haux : ∀ (s : Finset (Fin 15)),
            ∏ j ∈ s, (t j) ^ j.val ≤ ∏ j ∈ s, (t j) ^ (2 * (prefixEdges σ (j.val + 1) \ greedy σ 16).card) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have h1 := hle_j a
            have hnn : 0 ≤ ∏ j ∈ s, (t j) ^ j.val := Finset.prod_nonneg fun j _ => (hle_j j).1
            nlinarith
        exact haux Finset.univ
    _ = (∏ j : Fin 15, (t j) ^ (prefixEdges σ (j.val + 1) \ greedy σ 16).card) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
    _ ≤ (symanzikG16 (fun i => tailProd16 t (σ.symm i))) ^ 2 := by
        have hnn : 0 ≤ ∏ j : Fin 15, (t j) ^ (prefixEdges σ (j.val + 1) \ greedy σ 16).card :=
          Finset.prod_nonneg fun j _ => pow_nonneg (ht_pos j).le _
        nlinarith

/-- Covering `posOrthant 15` up to a measure-zero union of coordinate-equality hyperplanes
by the `16!` open sector images `permMap σ '' unitCube 15`. -/
theorem posOrthant_diff_null :
    volume (posOrthant 15 \ ⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15) = 0 := by
  let wall (p : Fin 16 × Fin 16) : Set (Fin 15 → ℝ) :=
    if p.1 = p.2 then ∅ else {x | extendOne x p.1 = extendOne x p.2}
  have hsub : posOrthant 15 \ ⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15 ⊆
      ⋃ p : Fin 16 × Fin 16, wall p := by
    intro x ⟨hx_pos, hx_not⟩
    by_contra hnot_wall
    simp only [Set.mem_iUnion, wall, not_exists] at hnot_wall
    have hinj : Function.Injective (extendOne x) := by
      intro i j hij
      by_contra hne
      have hw := hnot_wall (i, j)
      rw [ite_eq_right hne] at hw
      exact hw hij
    -- Sort the 16 distinct values in strictly increasing order!
    let vals : Finset ℝ := Finset.univ.image (extendOne x)
    have hcard : vals.card = 16 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hbij : Function.Bijective
        (fun i : Fin 16 => (⟨extendOne x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ :
          {r : ℝ // r ∈ vals})) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun a b h => hinj (congrArg Subtype.val h), by rw [Fintype.card_coe, hcard, Fintype.card_fin]⟩
    let σ : Equiv.Perm (Fin 16) :=
      ((vals.orderIsoOfFin hcard).toEquiv.trans (Equiv.ofBijective _ hbij).symm)
    have hmono : StrictMono (fun i : Fin 16 => extendOne x (σ i)) := by
      intro i j hij
      have hval (k : Fin 16) : extendOne x (σ k) = vals.orderEmbOfFin hcard k := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val ((Equiv.ofBijective _ hbij).apply_symm_apply _)
      change extendOne x (σ i) < extendOne x (σ j)
      rw [hval i, hval j]
      exact (vals.orderEmbOfFin hcard).strictMono hij
    let t : Fin 15 → ℝ := fun j => extendOne x (σ j.castSucc) / extendOne x (σ j.succ)
    have ht_mem : t ∈ unitCube 15 := by
      intro j
      have hp1 := extendOne_pos hx_pos (σ j.castSucc)
      have hp2 := extendOne_pos hx_pos (σ j.succ)
      have hlt : extendOne x (σ j.castSucc) < extendOne x (σ j.succ) :=
        hmono Fin.castSucc_lt_succ
      exact ⟨div_pos hp1 hp2, (div_lt_one hp2).mpr hlt⟩
    have htail (i : Fin 16) : tailProd16 t i = extendOne x (σ i) / extendOne x (σ (Fin.last 15)) := by
      have hdesc : ∀ d : ℕ, (hd : d ≤ 15) →
          tailProd16 t ⟨15 - d, by omega⟩ =
            extendOne x (σ ⟨15 - d, by omega⟩) / extendOne x (σ (Fin.last 15)) := by
        intro d
        induction d with
        | zero =>
          intro _
          have heq : (⟨15 - 0, by omega⟩ : Fin 16) = Fin.last 15 := rfl
          rw [heq, tailProd16_last, div_self (extendOne_pos hx_pos _).ne']
        | succ d ih =>
          intro hd
          let k : Fin 15 := ⟨15 - (d + 1), by omega⟩
          have hfilt : (Finset.univ.filter fun j : Fin 15 => k.val ≤ j.val) =
              insert k (Finset.univ.filter fun j : Fin 15 => (15 - d) ≤ j.val) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k]
            constructor
            · intro h
              by_cases hj : j.val = 15 - (d + 1)
              · left; exact Fin.ext hj
              · right; omega
            · rintro (rfl | h)
              · exact le_rfl
              · omega
          have hnot : k ∉ Finset.univ.filter fun j : Fin 15 => (15 - d) ≤ j.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]
            omega
          have hnext : k.succ = ⟨15 - d, by omega⟩ := Fin.ext (by simp [k]; omega)
          have hprev : k.castSucc = ⟨15 - (d + 1), by omega⟩ := Fin.ext (by simp [k])
          change ∏ j ∈ Finset.univ.filter (fun j : Fin 15 => k.val ≤ j.val), t j = _
          rw [hfilt, Finset.prod_insert hnot]
          change t k * tailProd16 t ⟨15 - d, by omega⟩ = _
          rw [ih (by omega)]
          simp only [t, hnext, hprev]
          have hne : extendOne x (σ ⟨15 - d, by omega⟩) ≠ 0 := (extendOne_pos hx_pos _).ne'
          field_simp [hne]
      have := hdesc (15 - i.val) (by omega)
      have hi_eq : (⟨15 - (15 - i.val), by omega⟩ : Fin 16) = i := Fin.ext (by change 15 - (15 - i.val) = i.val; have := i.isLt; omega)
      simpa [hi_eq] using this
    have hmap_eq : permMap σ t = x := by
      ext e
      simp only [permMap, htail]
      simp only [Equiv.apply_symm_apply, extendOne_castSucc, extendOne_last]
      have hne : extendOne x (σ (Fin.last 15)) ≠ 0 := (extendOne_pos hx_pos _).ne'
      field_simp [hne]
    exact hx_not (Set.mem_iUnion.mpr ⟨σ, t, ht_mem, hmap_eq⟩)
  refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
  unfold wall
  by_cases h : p.1 = p.2
  · simp [h]
  · rw [ite_eq_right h]
    -- Each hyperplane `{x | extendOne x i = extendOne x j}` (i ≠ j) has Lebesgue measure 0
    have hcoord_one (k : Fin 15) : volume {x : Fin 15 → ℝ | x k = 1} = 0 := by
      let φ : (Fin 15 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) k
      have hpre : {x : Fin 15 → ℝ | x k = 1} =
          (fun x : Fin 15 → ℝ => (fun _ => (-1 : ℝ)) + x) ⁻¹' (LinearMap.ker φ : Set (Fin 15 → ℝ)) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
          φ, LinearMap.proj_apply, Pi.add_apply]
        constructor <;> intro hx <;> linarith
      rw [hpre, measure_preimage_add volume (fun _ => (-1 : ℝ))]
      exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker φ) (by
        intro htop
        have hmem : (fun _ : Fin 15 => (1 : ℝ)) ∈ LinearMap.ker φ := by rw [htop]; trivial
        simp [φ] at hmem)
    have hzero_hyper : ∀ (i j : Fin 16), i ≠ j →
        volume {x : Fin 15 → ℝ | extendOne x i = extendOne x j} = 0 := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j' =>
          have : {x : Fin 15 → ℝ | extendOne x (Fin.last 15) = extendOne x j'.castSucc} =
              {x : Fin 15 → ℝ | x j' = 1} := by
            ext x; change extendOne x (Fin.last 15) = extendOne x j'.castSucc ↔ x j' = 1
            rw [extendOne_last, extendOne_castSucc, eq_comm]
          rw [this]; exact hcoord_one j'
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          have : {x : Fin 15 → ℝ | extendOne x i'.castSucc = extendOne x (Fin.last 15)} =
              {x : Fin 15 → ℝ | x i' = 1} := by
            ext x; change extendOne x i'.castSucc = extendOne x (Fin.last 15) ↔ x i' = 1
            rw [extendOne_last, extendOne_castSucc]
          rw [this]; exact hcoord_one i'
        | cast j' =>
          have hne' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
          let φ : (Fin 15 → ℝ) →ₗ[ℝ] ℝ :=
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) i' -
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) j'
          have hker : {x : Fin 15 → ℝ | extendOne x i'.castSucc = extendOne x j'.castSucc} =
              (LinearMap.ker φ : Set (Fin 15 → ℝ)) := by
            ext x; simp [φ, extendOne_castSucc, sub_eq_zero]
          rw [hker]
          exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker φ) (by
            intro htop
            have hmem : (Pi.single i' (1 : ℝ) : Fin 15 → ℝ) ∈ LinearMap.ker φ := by
              rw [htop]; trivial
            simp [φ, hne'.symm] at hmem)
    exact hzero_hyper p.1 p.2 h

/-- Injectivity of `permMap σ` on `unitCube 15` (so change of variables applies directly). -/
theorem permMap_injOn (σ : Equiv.Perm (Fin 16)) : InjOn (permMap σ) (unitCube 15) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : ∀ j : Fin 15,
      tailProd16 t₁ (σ.symm j.castSucc) / tailProd16 t₁ (σ.symm (Fin.last 15)) =
      tailProd16 t₂ (σ.symm j.castSucc) / tailProd16 t₂ (σ.symm (Fin.last 15)) :=
    fun j => congrFun heq j
  -- Ratio of consecutive ordered values recovers `t_k = tailProd16 t k.castSucc / tailProd16 t k.succ`!
  have hrat (i : Fin 16) :
      tailProd16 t₁ i / tailProd16 t₁ (σ.symm (Fin.last 15)) =
      tailProd16 t₂ i / tailProd16 t₂ (σ.symm (Fin.last 15)) := by
    have he := σ.apply_symm_apply (σ i)
    induction hsi : σ i using Fin.lastCases with
    | last =>
      have : i = σ.symm (Fin.last 15) := σ.injective (hsi.trans (σ.apply_symm_apply _).symm)
      subst this
      rw [div_self (tailProd16_pos (fun j => (ht₁ j).1) _).ne',
          div_self (tailProd16_pos (fun j => (ht₂ j).1) _).ne']
    | cast j =>
      have hi : i = σ.symm j.castSucc := σ.injective (hsi.trans (σ.apply_symm_apply _).symm)
      subst hi; exact h1 j
  ext k
  have hk1 := hrat k.castSucc
  have hk2 := hrat k.succ
  have hd1 := (tailProd16_pos (fun j => (ht₁ j).1) (σ.symm (Fin.last 15))).ne'
  have hd2 := (tailProd16_pos (fun j => (ht₂ j).1) (σ.symm (Fin.last 15))).ne'
  have hs1 := (tailProd16_pos (fun j => (ht₁ j).1) k.succ).ne'
  have hs2 := (tailProd16_pos (fun j => (ht₂ j).1) k.succ).ne'
  have hdiv : tailProd16 t₁ k.castSucc / tailProd16 t₁ k.succ =
      tailProd16 t₂ k.castSucc / tailProd16 t₂ k.succ := by
    calc tailProd16 t₁ k.castSucc / tailProd16 t₁ k.succ
        = (tailProd16 t₁ k.castSucc / tailProd16 t₁ (σ.symm (Fin.last 15))) /
            (tailProd16 t₁ k.succ / tailProd16 t₁ (σ.symm (Fin.last 15))) := by
              field_simp [hd1, hs1]
      _ = (tailProd16 t₂ k.castSucc / tailProd16 t₂ (σ.symm (Fin.last 15))) /
            (tailProd16 t₂ k.succ / tailProd16 t₂ (σ.symm (Fin.last 15))) := by rw [hk1, hk2]
      _ = tailProd16 t₂ k.castSucc / tailProd16 t₂ k.succ := by
              field_simp [hd2, hs2]
  have hrec (t : Fin 15 → ℝ) (ht : ∀ j, 0 < t j) :
      tailProd16 t k.castSucc / tailProd16 t k.succ = t k := by
    have hfilt : (Finset.univ.filter fun j : Fin 15 => k.castSucc.val ≤ j.val) =
        insert k (Finset.univ.filter fun j : Fin 15 => k.succ.val ≤ j.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_castSucc, Fin.val_succ]
      constructor
      · intro h; by_cases hj : j.val = k.val
        · left; exact Fin.ext hj
        · right; omega
      · rintro (rfl | h) <;> omega
    have hnot : k ∉ Finset.univ.filter fun j : Fin 15 => k.succ.val ≤ j.val := by
      simp [Fin.val_succ]
    change (∏ j ∈ Finset.univ.filter (fun j : Fin 15 => k.castSucc.val ≤ j.val), t j) /
        (∏ j ∈ Finset.univ.filter (fun j : Fin 15 => k.succ.val ≤ j.val), t j) = t k
    rw [hfilt, Finset.prod_insert hnot, mul_div_cancel_right₀ _ (Finset.prod_pos fun j _ => ht j).ne']
  rw [hrec t₁ (fun j => (ht₁ j).1), hrec t₂ (fun j => (ht₂ j).1)] at hdiv
  exact hdiv

/-- **Exact absolute convergence of `P_{8,37}` (`paper.tex` Section 2.1, Eq. `eq:int`).** -/
theorem P837_integrable :
    IntegrableOn (fun x => 1 / (symanzikG x) ^ 2) (posOrthant 15) volume := by
  refine ⟨continuousOn_integrand.aestronglyMeasurable (isOpen_posOrthant 15).measurableSet, ?_⟩
  rw [HasFiniteIntegral]
  have hcov : posOrthant 15 ⊆
      (⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15) ∪
      (posOrthant 15 \ ⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15) :=
    fun x hx => by
      by_cases h : x ∈ ⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
  calc ∫⁻ x in posOrthant 15, ‖1 / (symanzikG x) ^ 2‖ₑ
      ≤ ∫⁻ x in (⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15) ∪
          (posOrthant 15 \ ⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15),
          ‖1 / (symanzikG x) ^ 2‖ₑ := lintegral_mono_set hcov
    _ ≤ (∫⁻ x in ⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15,
          ‖1 / (symanzikG x) ^ 2‖ₑ) +
        (∫⁻ x in posOrthant 15 \ ⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15,
          ‖1 / (symanzikG x) ^ 2‖ₑ) := lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ σ : Equiv.Perm (Fin 16), permMap σ '' unitCube 15,
          ‖1 / (symanzikG x) ^ 2‖ₑ := by
        rw [setLIntegral_measure_zero _ _ posOrthant_diff_null, add_zero]
    _ ≤ ∑ σ : Equiv.Perm (Fin 16), ∫⁻ x in permMap σ '' unitCube 15, ‖1 / (symanzikG x) ^ 2‖ₑ := by
        have h := lintegral_iUnion_le (μ := volume) (fun σ : Equiv.Perm (Fin 16) => permMap σ '' unitCube 15) (fun x => ‖1 / (symanzikG x) ^ 2‖ₑ)
        simpa [tsum_fintype, one_div] using h
    _ ≤ ∑ _σ : Equiv.Perm (Fin 16), (1 : ENNReal) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hch := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
          (isOpen_unitCube 15).measurableSet
          (fun t ht => (permMap_hasFDeriv_and_abs_det σ (fun j => (ht j).1)).1.hasFDerivAt.hasFDerivWithinAt)
          (permMap_injOn σ)
          (fun x => ‖1 / (symanzikG x) ^ 2‖ₑ)
        rw [hch]
        calc ∫⁻ t in unitCube 15,
              ENNReal.ofReal |(fderiv ℝ (permMap σ) t).det| * ‖1 / (symanzikG (permMap σ t)) ^ 2‖ₑ
            ≤ ∫⁻ _t in unitCube 15, (1 : ENNReal) := by
              refine setLIntegral_mono' (isOpen_unitCube 15).measurableSet fun t ht => ?_
              have hdet := (permMap_hasFDeriv_and_abs_det σ (fun j => (ht j).1)).2
              have hpos_val : 0 < 1 / (symanzikG (permMap σ t)) ^ 2 := by
                refine div_pos zero_lt_one (sq_pos_of_pos (symanzikG_pos fun e => ?_))
                exact div_pos (tailProd16_pos (fun j => (ht j).1) _) (tailProd16_pos (fun j => (ht j).1) _)
              rw [show |(fderiv ℝ (permMap σ) t).det| =
                    |LinearMap.det (fderiv ℝ (permMap σ) t).toLinearMap| from rfl,
                hdet, Real.enorm_eq_ofReal hpos_val.le,
                ← ENNReal.ofReal_mul (by
                  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (tailProd16_pos (fun j => (ht j).1) _).le) 16)
                    (Finset.prod_nonneg fun j _ => pow_nonneg (ht j).1.le _))]
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (sector_integrand_le_one σ ht)
          _ = volume (unitCube 15) := by simp
          _ = 1 := by
              have : unitCube 15 = Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1 := by
                ext t; simp [unitCube]
              rw [this, Real.volume_pi_Ioo]; simp
    _ < ⊤ := by
        simp [ENNReal.natCast_lt_top]

/-- **Strict positivity of `P_{8,37}` (`paper.tex` Section 2.1).** -/
theorem P837_pos : 0 < P837 :=
  P837_pos_of_integrable P837_integrable

end P837Formal.Analysis
