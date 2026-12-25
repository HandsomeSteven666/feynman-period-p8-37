import P837Formal.NormalForm
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Helpers for the 13D Normal-Form Integral Change of Variables

Provides:
1. Edge-1 cut identities for `qPoly` (`eq_qK_cut`) and `f4` (`eq_f4_cut`), plus independence of
   `uK, vK, psiK, phiK, qK` from `x₁` and `phiN0, Rres, η, VE, ΔV` from `(τ, x₁, ℓ, m)`.
2. Explicit rational formulas for `Rres`, `η`, `VE`, `ΔV` (`network_N0_all`) extending
   `NetworkComplete.network_N0_source` via `N0Lap5`.
3. `extend13` / `flat13Equiv` (measure-preserving `ℝ × (Fin 12 → ℝ) ≃ᵐ (Fin 13 → ℝ)`).
4. `DifferentiableAt` + zero partial derivative helpers for coordinate updates.
5. `volume_eq_zero_of_affine_slice` for showing algebraic hypersurfaces have Lebesgue measure 0.
-/

namespace P837Formal.NormalFormHelpers

open MeasureTheory Set Finset Matrix P837Formal.NetworkComplete P837Formal.NormalForm
open P837Formal.Reduction P837Formal.GraphComplete P837Formal.Analysis P837Formal.Graph

/-! ## Measure-preserving 13D flattening -/

/-- Flatten `(τ, ξ) : ℝ × (Fin 12 → ℝ)` into `p : Fin 13 → ℝ` with `p 0 = τ`, `p 1 = x₁`,
`p 2 = ℓ`, `p 3 = m`, `p 4..12 = (r, s, t, p, h, x, y, z, w)`. -/
def flat13Equiv : ℝ × (Fin 12 → ℝ) ≃ᵐ (Fin 13 → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 13 => ℝ) 0).symm

lemma flat13Equiv_apply (q : ℝ × (Fin 12 → ℝ)) :
    flat13Equiv q = Fin.cons q.1 q.2 := by
  ext k
  cases k using Fin.cases with
  | zero => simp [flat13Equiv]
  | succ j => simp [flat13Equiv]

lemma flat13Equiv_symm_apply (p : Fin 13 → ℝ) :
    flat13Equiv.symm p = (p 0, Fin.tail p) := by
  ext
  · simp [flat13Equiv]
  · simp [flat13Equiv, Fin.tail]

theorem measurePreserving_flat13Equiv :
    MeasurePreserving flat13Equiv (volume.prod volume) volume :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 13 => ℝ) 0).symm

/-- Extend `p : Fin 13 → ℝ` (where `p 0 = τ`, `Fin.tail p = ξ`) to `Fin 16 → ℝ`. -/
def extend13 (p : Fin 13 → ℝ) : Fin 16 → ℝ := extend12 (Fin.tail p)

lemma extend13_eq_tail (p : Fin 13 → ℝ) : extend13 p = extend12 (Fin.tail p) := rfl

lemma extend13_pos {p : Fin 13 → ℝ} (hξ : ∀ j : Fin 12, 0 < p j.succ) :
    ∀ k : Fin 16, 0 < extend13 p k :=
  extend12_pos hξ

@[simp] lemma extend13_zero (p : Fin 13 → ℝ) : extend13 p 0 = p 1 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 0).trans rfl
@[simp] lemma extend13_one (p : Fin 13 → ℝ) : extend13 p 1 = 1 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 1).trans rfl
@[simp] lemma extend13_two (p : Fin 13 → ℝ) : extend13 p 2 = 1 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 2).trans rfl
@[simp] lemma extend13_three (p : Fin 13 → ℝ) : extend13 p 3 = 1 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 3).trans rfl
@[simp] lemma extend13_four (p : Fin 13 → ℝ) : extend13 p 4 = p 2 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 4).trans rfl
@[simp] lemma extend13_five (p : Fin 13 → ℝ) : extend13 p 5 = p 3 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 5).trans rfl
@[simp] lemma extend13_six (p : Fin 13 → ℝ) : extend13 p 6 = p 4 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 6).trans rfl
@[simp] lemma extend13_seven (p : Fin 13 → ℝ) : extend13 p 7 = p 5 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 7).trans rfl
@[simp] lemma extend13_eight (p : Fin 13 → ℝ) : extend13 p 8 = p 6 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 8).trans rfl
@[simp] lemma extend13_nine (p : Fin 13 → ℝ) : extend13 p 9 = p 7 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 9).trans rfl
@[simp] lemma extend13_ten (p : Fin 13 → ℝ) : extend13 p 10 = p 8 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 10).trans rfl
@[simp] lemma extend13_eleven (p : Fin 13 → ℝ) : extend13 p 11 = p 9 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 11).trans rfl
@[simp] lemma extend13_twelve (p : Fin 13 → ℝ) : extend13 p 12 = p 10 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 12).trans rfl
@[simp] lemma extend13_thirteen (p : Fin 13 → ℝ) : extend13 p 13 = p 11 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 13).trans rfl
@[simp] lemma extend13_fourteen (p : Fin 13 → ℝ) : extend13 p 14 = p 12 :=
  (extendOne_castSucc (merge15 (fun _ => 1) (Fin.tail p)) 14).trans rfl
@[simp] lemma extend13_fifteen (p : Fin 13 → ℝ) : extend13 p 15 = 1 :=
  extendOne_last (merge15 (fun _ => 1) (Fin.tail p))

/-! ## Edge-1 cut identities for `qPoly` and `f4` -/

/-- `{0, 1, 2}`-rooted forest polynomial on `K = N \ {34}`. -/
noncomputable def qK (y : Fin 16 → ℝ) : ℝ := KSimple.forestPoly {0, 1, 2} (pullN (resist16 y))

theorem eq_qK_cut {y : Fin 16 → ℝ} : qPoly y = y 0 * qK y := by
  classical
  unfold qPoly qK
  rw [NSimple.forestPoly_eq_sum {0, 1, 2}, KSimple.forestPoly_eq_sum {0, 1, 2}, Finset.mul_sum]
  refine Finset.sum_nbij id ?_ (fun _ _ _ _ h => h) ?_ ?_
  · intro F hF
    rw [NSimple.mem_rootedForests_iff] at hF
    rw [KSimple.mem_rootedForests_iff]
    refine ⟨fun e he => ?_, hF.2.1, hF.2.2⟩
    have hne : e ≠ s(1, 2) := by
      intro heq; subst heq
      have hadj : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 (Fin 8)))).Adj 1 2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, by decide⟩
      exact absurd (hF.2.2 1 (by simp) 2 (by simp) hadj.reachable) (by decide)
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
    have hnot12 : (s(1, 2) : Sym2 (Fin 8)) ∉ F.1 := fun hm => by
      have hrf := (NSimple.mem_rootedForests_iff _).mp hF
      have hadj : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 (Fin 8)))).Adj 1 2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hm, by decide⟩
      exact absurd (hrf.2.2 1 (by simp) 2 (by simp) hadj.reachable) (by decide)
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
      (by ext e; show e ∈ NSimple.edgeFinset \ F.1 ↔ _; rw [hsdiff])
      fun _ _ => rfl).trans ?_
    rw [Finset.prod_insert hnot_s, show pullN (resist16 y) s(1, 2) = y 0 from resist16_edgeSym2 y 0]

/-- Leading `x₁`-coefficient of `f₄`: `(ψK * qK - uK * vK) / phiK`. -/
noncomputable def f4Coeff (y : Fin 16 → ℝ) : ℝ :=
  (psiK y * qK y - uK y * vK y) / phiK y

/-- Exact affine cut identity for `f₄` in `x₁ = y 0`, derived from `star_identity_graph_G`,
`eq_cut_graph_G`, and `eq_qK_cut`. -/
theorem eq_f4_cut {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    f4 y = y 0 * f4Coeff y + qK y := by
  have hstar := (star_identity_graph_G hy).2
  have ⟨hf2, hf3, hf0⟩ := eq_cut_graph_G hy
  have hq : qPoly y = y 0 * qK y := eq_qK_cut
  have hsum : phiK y = uK y + vK y := by
    have h := forestPoly_pair_eq_add_twoForestToB KSimple (a := 2) (b := 1) (by decide) 0
      (pullN (resist16 y))
    have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
    rw [hpc] at h; exact h
  have hphi_pos : 0 < phiK y :=
    forestPoly_pos_of_conn KSimple KSimple_connected ⟨1, by simp⟩ _
      (fun e he => pullN_pos hy e (by rw [edgeFinset_N_eq_insert_K]; exact Finset.mem_insert_of_mem he))
  have hphi_ne : phiK y ≠ 0 := hphi_pos.ne'
  have hy0_ne : y 0 ≠ 0 := (hy 0).ne'
  rw [hf0, hq, hf2, hf3] at hstar
  have hdiv : (y 0 * psiK y + uK y + vK y) * qK y =
      y 0 * (uK y * vK y) + (uK y + vK y) * f4 y := by
    apply mul_left_cancel₀ hy0_ne; linear_combination hstar
  have hmul : phiK y * f4 y = phiK y * (y 0 * f4Coeff y + qK y) := by
    simp only [f4Coeff]
    rw [mul_add, mul_left_comm (phiK y) (y 0), mul_div_cancel₀ _ hphi_ne]
    rw [hsum]
    linear_combination -hdiv
  exact mul_left_cancel₀ hphi_ne hmul

/-- Bracket `[f₀, f₄]_{x₁} = uK * vK` directly from `eq_f4_cut`. -/
theorem bracket_f0_f4 {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    psiK y * qK y - (uK y + vK y) * f4Coeff y = uK y * vK y := by
  have hsum : phiK y = uK y + vK y := by
    have h := forestPoly_pair_eq_add_twoForestToB KSimple (a := 2) (b := 1) (by decide) 0
      (pullN (resist16 y))
    have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
    rw [hpc] at h; exact h
  have hphi_pos : 0 < phiK y :=
    forestPoly_pos_of_conn KSimple KSimple_connected ⟨1, by simp⟩ _
      (fun e he => pullN_pos hy e (by rw [edgeFinset_N_eq_insert_K]; exact Finset.mem_insert_of_mem he))
  simp only [f4Coeff, ← hsum]
  rw [mul_div_cancel₀ _ hphi_pos.ne']
  ring

/-! ## Edge-weight independence lemmas -/

lemma pullN_K_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 4 ≤ k.val → y₁ k = y₂ k) :
    ∀ e ∈ KSimple.edgeFinset, pullN (resist16 y₁) e = pullN (resist16 y₂) e := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  obtain ⟨k, hk⟩ := KSimple.mem_edgeFinset.mp he
  let idx : Fin 16 := ⟨k.val + 4, by omega⟩
  have hsym : Sym2.map Fin.succ s(a, b) = edgeSym2 idx := by
    have hedge : edge idx = ((edgeK k).1.succ, (edgeK k).2.succ) := by fin_cases k <;> rfl
    change s(a.succ, b.succ) = s((edge idx).1, (edge idx).2)
    rw [hedge]
    rcases hk with hk | hk <;> (rw [hk]; try exact Sym2.eq_swap)
  rw [pullN, pullN, hsym, resist16_edgeSym2, resist16_edgeSym2]
  exact h idx (by dsimp [idx]; omega)

lemma pullN0_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 6 ≤ k.val → y₁ k = y₂ k) :
    ∀ e ∈ N0Simple.edgeFinset, pullN0 (resist16 y₁) e = pullN0 (resist16 y₂) e := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  obtain ⟨k, hk⟩ := N0Simple.mem_edgeFinset.mp he
  let idx : Fin 16 := ⟨k.val + 6, by omega⟩
  have hsym : Sym2.map (fun v : Fin 7 => v.succ.succ) s(a, b) = edgeSym2 idx := by
    have hedge : edge idx = ((edgeN0 k).1.succ.succ, (edgeN0 k).2.succ.succ) := by fin_cases k <;> rfl
    change s(a.succ.succ, b.succ.succ) = s((edge idx).1, (edge idx).2)
    rw [hedge]
    rcases hk with hk | hk <;> (rw [hk]; try exact Sym2.eq_swap)
  rw [pullN0, pullN0, hsym, resist16_edgeSym2, resist16_edgeSym2]
  exact h idx (by dsimp [idx]; omega)

private lemma symanzikPoly_congr' {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) {w₁ w₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, w₁ e = w₂ e) :
    G.symanzikPoly v₀ w₁ = G.symanzikPoly v₀ w₂ := by
  rw [G.symanzikPoly_eq_sum v₀ w₁, G.symanzikPoly_eq_sum v₀ w₂]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e he => hw e (Finset.sdiff_subset he)

private lemma forestPoly_congr' {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) {w₁ w₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, w₁ e = w₂ e) :
    G.forestPoly R w₁ = G.forestPoly R w₂ := by
  rw [G.forestPoly_eq_sum R w₁, G.forestPoly_eq_sum R w₂]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e he => hw e (Finset.sdiff_subset he)

private lemma twoForestToB_congr' {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b v : V) {w₁ w₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, w₁ e = w₂ e) :
    G.twoForestToB a b v w₁ = G.twoForestToB a b v w₂ := by
  have hw' : ∀ e ∈ G.edgeSet, w₁ e = w₂ e := fun e he => hw e (G.mem_edgeFinset.mpr he)
  unfold SimpleGraph.twoForestToB
  refine Finset.sum_congr rfl fun F _ => ?_
  split_ifs
  · refine Finset.prod_congr rfl fun e he => hw' e ?_
    simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  · rfl

lemma psiK_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 4 ≤ k.val → y₁ k = y₂ k) :
    psiK y₁ = psiK y₂ := symanzikPoly_congr' KSimple 2 (pullN_K_congr h)
lemma phiK_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 4 ≤ k.val → y₁ k = y₂ k) :
    phiK y₁ = phiK y₂ := forestPoly_congr' KSimple {1, 2} (pullN_K_congr h)
lemma qK_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 4 ≤ k.val → y₁ k = y₂ k) :
    qK y₁ = qK y₂ := forestPoly_congr' KSimple {0, 1, 2} (pullN_K_congr h)
lemma uK_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 4 ≤ k.val → y₁ k = y₂ k) :
    uK y₁ = uK y₂ := twoForestToB_congr' KSimple 2 1 0 (pullN_K_congr h)
lemma vK_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 4 ≤ k.val → y₁ k = y₂ k) :
    vK y₁ = vK y₂ := twoForestToB_congr' KSimple 1 2 0 (pullN_K_congr h)
lemma f4Coeff_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 4 ≤ k.val → y₁ k = y₂ k) :
    f4Coeff y₁ = f4Coeff y₂ := by
  simp only [f4Coeff, psiK_congr h, qK_congr h, uK_congr h, vK_congr h, phiK_congr h]
lemma phiN0_congr {y₁ y₂ : Fin 16 → ℝ} (h : ∀ k : Fin 16, 6 ≤ k.val → y₁ k = y₂ k) :
    phiN0 y₁ = phiN0 y₂ := forestPoly_congr' N0Simple {0, 1} (pullN0_congr h)

lemma phiK_eq_add_uv (y : Fin 16 → ℝ) : phiK y = uK y + vK y := by
  have h := forestPoly_pair_eq_add_twoForestToB KSimple (a := 2) (b := 1) (by decide) 0
    (pullN (resist16 y))
  have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
  rw [hpc] at h; exact h

lemma uK_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < uK y := by
  have h := (eq_cut_graph_G hy).1
  have hf2 := f2_pos hy
  rw [h] at hf2
  exact pos_of_mul_pos_right hf2 (hy 0).le

lemma vK_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < vK y := by
  have h := (eq_cut_graph_G hy).2.1
  have hf3 := f3_pos hy
  rw [h] at hf3
  exact pos_of_mul_pos_right hf3 (hy 0).le

lemma phiK_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < phiK y := by
  rw [phiK_eq_add_uv]; exact add_pos (uK_pos hy) (vK_pos hy)

lemma qK_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < qK y := by
  have hK : ∀ e ∈ KSimple.edgeFinset, 0 < pullN (resist16 y) e := fun e he =>
    pullN_pos hy e (by rw [edgeFinset_N_eq_insert_K]; exact Finset.mem_insert_of_mem he)
  exact forestPoly_pos_of_conn KSimple KSimple_connected ⟨0, by simp⟩ _ hK

lemma psiK_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < psiK y := by
  have hK : ∀ e ∈ KSimple.edgeFinset, 0 < pullN (resist16 y) e := fun e he =>
    pullN_pos hy e (by rw [edgeFinset_N_eq_insert_K]; exact Finset.mem_insert_of_mem he)
  have hne : ∀ e ∈ KSimple.edgeFinset, pullN (resist16 y) e ≠ 0 := fun e he => (hK e he).ne'
  rw [psiK, ← KSimple.symanzikPoly_eq_prod_mul_det 2 _ hne]
  have hprod : 0 < ∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e := Finset.prod_pos hK
  let e : {v : Fin 8 // v ∉ ({2} : Finset (Fin 8))} ≃ {v : Fin 8 // v ≠ (2 : Fin 8)} :=
    { toFun := fun v => ⟨v.1, by simpa using v.2⟩
      invFun := fun v => ⟨v.1, by simpa using v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmat : (KSimple.weightedReducedLapMatrix 2 (fun e' => (pullN (resist16 y) e')⁻¹)).submatrix e e =
      KSimple.weightedForestLapMatrix {2} (fun e' => (pullN (resist16 y) e')⁻¹) := by
    ext u w
    simp only [Matrix.submatrix_apply, SimpleGraph.weightedReducedLapMatrix_apply,
      SimpleGraph.weightedForestLapMatrix_apply, e, Equiv.coe_fn_mk, Subtype.ext_iff]
  have hdet : 0 < (KSimple.weightedReducedLapMatrix 2 (fun e' => (pullN (resist16 y) e')⁻¹)).det := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat]
    exact (weightedForestLapMatrix_posDef KSimple KSimple_connected ⟨2, by simp⟩ _
      (fun e' he' => inv_pos.mpr (hK e' he'))).det_pos
  exact mul_pos hprod hdet

/-! ## Explicit rational formulas for `Rres`, `η`, `VE`, `ΔV` (`network_N0_all`) -/

private lemma N0Lap5_mulVec_b_gen
    (r s t p h x yE z w U L α β γ d e g k S u₀ u₁ u₂ u₆ u₈ : ℝ)
    (hS : S = d + e + g)
    (hα : α = t / U) (hβ : β = s / U + 1 / p) (hγ : γ = r / U)
    (hd : d = 1 / x + 1 / L) (he : e = 1 / yE) (hg : g = 1 / h + w / L) (hk : k = z / L)
    (hr1 : S * u₀ + d * u₁ + g * u₂ = 0)
    (hr2 : d * u₀ + (d + k + α + γ) * u₁ + (-k - γ) * u₂ = 1)
    (hr3 : g * u₀ + (-k - γ) * u₁ + (g + k + β + γ) * u₂ = 0)
    (hu8_eq : r⁻¹ * u₀ + s⁻¹ * (u₀ + u₁) + t⁻¹ * (u₀ + u₂) = (r⁻¹ + s⁻¹ + t⁻¹) * u₈)
    (hu6_eq : w⁻¹ * (u₀ + u₁) + (u₀ + u₂) = (z⁻¹ + w⁻¹ + 1) * u₆)
    (hu8_0 : r⁻¹ * (u₀ - u₈) = -(t / U) * u₁ - (s / U) * u₂)
    (hu8_1 : s⁻¹ * (u₀ + u₁ - u₈) = (t / U + r / U) * u₁ - (r / U) * u₂)
    (hu8_2 : t⁻¹ * (u₀ + u₂ - u₈) = -(r / U) * u₁ + (s / U + r / U) * u₂)
    (hu6_1 : w⁻¹ * (u₀ + u₁ - u₆) = (1 / L) * u₀ + (1 / L + z / L) * u₁ - (z / L) * u₂)
    (hu6_2 : u₀ + u₂ - u₆ = (w / L) * u₀ - (z / L) * u₁ + (w / L + z / L) * u₂) :
    N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, yE⁻¹, z⁻¹, w⁻¹, 1] *ᵥ ![u₀, u₆, u₀ + u₁, u₈, u₀ + u₂] =
      ![-1, 0, 1, 0, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, N0Lap5]
  · have h0 : e * u₀ - α * u₁ - β * u₂ = -1 := by
      have hsub : (S - d - g) * u₀ + (d - (d + k + α + γ) - (-k - γ)) * u₁ +
          (g - (-k - γ) - (g + k + β + γ)) * u₂ = -1 := by
        linear_combination hr1 - hr2 - hr3
      rw [hS] at hsub; linear_combination hsub
    simp only [hα, hβ, he, one_div] at h0
    linear_combination hu8_0 + h0
  · linear_combination -hu6_eq
  · simp only [hd, hk, hα, hγ, one_div] at hr2 hu6_1
    linear_combination hr2 + hu8_1 + hu6_1
  · linear_combination -hu8_eq
  · simp only [hg, hk, hβ, hγ, one_div] at hr3 hu6_2
    linear_combination hr3 + hu8_2 + hu6_2

private lemma N0Lap5_mulVec_v_gen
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
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, N0Lap5]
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

/-- Full rational solution for `N₀`: gives `phiN0`, `Rres`, `η`, `VE`, and `ΔV` in terms of
`(A, B, C, d, g, S, Tstar, j₁, j₂, Z)`. -/
theorem network_N0_all {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) (hy15 : y 15 = 1) :
    let r := y 6; let s := y 7; let t := y 8; let p := y 9; let h := y 10
    let x := y 11; let yE := y 12; let z := y 13; let w := y 14
    let U := triU r s t; let L := polyL z w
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
    let b : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} → ℝ := Pi.single eD 1 - Pi.single eE 1
    let rhs : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} → ℝ :=
      fun u => if N0Simple.Adj u.1 0 then g0 s(u.1, 0) else 0
    let V0 := Q⁻¹ *ᵥ rhs
    phiN0 y = U * p * M * Z ∧
    dotProduct b (Q⁻¹ *ᵥ b) = B / Z ∧
    -(Q⁻¹ *ᵥ b) eE = (d * B + g * C) / (S * Z) ∧
    V0 eE = (Tstar - d * ((B * j₁ + C * j₂) / Z) - g * ((C * j₁ + A * j₂) / Z)) / S ∧
    V0 eD - V0 eE = (B * j₁ + C * j₂) / Z := by
  classical
  intro r s t p h x yE z w U L α β γ d e g k S Tstar M A B C j₁ j₂ Z g0 Q eD eE b rhs V0
  have ⟨hphi, hΔV⟩ := network_N0_source hy hy15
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
  have hphi_pos : 0 < phiN0 y :=
    forestPoly_pos_of_conn N0Simple N0Simple_connected ⟨0, by simp⟩ _ (pullN0_pos hy)
  have hZ_ne : Z ≠ 0 := fun h0 => by
    have hp0 : phiN0 y = 0 := by rw [hphi]; change U * p * M * Z = 0; rw [h0, mul_zero]
    exact hphi_pos.ne' hp0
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
  have hQ_pd : Q.PosDef := weightedForestLapMatrix_posDef N0Simple N0Simple_connected ⟨0, by simp⟩ g0
    (fun ed hed => inv_pos.mpr (pullN0_pos hy ed hed))
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hG8_ne : r⁻¹ + s⁻¹ + t⁻¹ ≠ 0 := by positivity
  have hG6_ne : z⁻¹ + w⁻¹ + 1 ≠ 0 := by positivity
  have hU_def : U = r * s + r * t + s * t := rfl
  have hL_def : L = z * w + z + w := rfl
  have heq_U : r⁻¹ + s⁻¹ + t⁻¹ = U / (r * s * t) := by
    rw [hU_def]; field_simp [hr.ne', hs.ne', ht.ne']; ring
  have heq_L : z⁻¹ + w⁻¹ + 1 = L / (z * w) := by
    rw [hL_def]; field_simp [hz.ne', hw.ne']; ring
  -- Part A: solve `Q *ᵥ u = b` for `Rres` and `η`
  let u₁ := B / Z; let u₂ := C / Z; let u₀ := -(d * B + g * C) / (S * Z)
  let u₆ := (w⁻¹ * (u₀ + u₁) + (u₀ + u₂)) / (z⁻¹ + w⁻¹ + 1)
  let u₈ := (r⁻¹ * u₀ + s⁻¹ * (u₀ + u₁) + t⁻¹ * (u₀ + u₂)) / (r⁻¹ + s⁻¹ + t⁻¹)
  let u5 : Fin 5 → ℝ := ![u₀, u₆, u₀ + u₁, u₈, u₀ + u₂]
  have hur1 : S * u₀ + d * u₁ + g * u₂ = 0 := by
    dsimp only [u₀, u₁, u₂]; field_simp [hS_pos.ne', hZ_ne]; ring
  have hur2 : d * u₀ + (d + k + α + γ) * u₁ + (-k - γ) * u₂ = 1 := by
    have hAB : A * u₁ - C * u₂ = 1 := by
      dsimp only [u₁, u₂]; field_simp [hZ_ne]; dsimp only [Z]
    have hA' : d + k + α + γ = A + d ^ 2 / S := by dsimp only [A]; ring
    have hC' : -k - γ = -C + d * g / S := by dsimp only [C]; ring
    rw [hA', hC']; field_simp [hS_pos.ne']
    linear_combination d * hur1 + S * hAB
  have hur3 : g * u₀ + (-k - γ) * u₁ + (g + k + β + γ) * u₂ = 0 := by
    have hCB : -C * u₁ + B * u₂ = 0 := by dsimp only [u₁, u₂]; field_simp [hZ_ne]; ring
    have hB' : g + k + β + γ = B + g ^ 2 / S := by dsimp only [B]; ring
    have hC' : -k - γ = -C + d * g / S := by dsimp only [C]; ring
    rw [hB', hC']; field_simp [hS_pos.ne']
    linear_combination g * hur1 + S * hCB
  have hu8_gen (a₁ b₁ c₁ : ℝ) :
      let v8 := (r⁻¹ * a₁ + s⁻¹ * (a₁ + b₁) + t⁻¹ * (a₁ + c₁)) / (r⁻¹ + s⁻¹ + t⁻¹)
      r⁻¹ * (a₁ - v8) = -(t / U) * b₁ - (s / U) * c₁ ∧
      s⁻¹ * (a₁ + b₁ - v8) = (t / U + r / U) * b₁ - (r / U) * c₁ ∧
      t⁻¹ * (a₁ + c₁ - v8) = -(r / U) * b₁ + (s / U + r / U) * c₁ := by
    intro v8; refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [v8]; rw [heq_U]; field_simp [hr.ne', hs.ne', ht.ne', hU_pos.ne']; rw [hU_def]; ring)
  have hu6_b_gen (a₁ b₁ c₁ : ℝ) :
      let v6 := (w⁻¹ * (a₁ + b₁) + (a₁ + c₁)) / (z⁻¹ + w⁻¹ + 1)
      w⁻¹ * (a₁ + b₁ - v6) = (1 / L) * a₁ + (1 / L + z / L) * b₁ - (z / L) * c₁ ∧
      a₁ + c₁ - v6 = (w / L) * a₁ - (z / L) * b₁ + (w / L + z / L) * c₁ := by
    intro v6; refine ⟨?_, ?_⟩ <;>
      (dsimp only [v6]; rw [heq_L]; field_simp [hz.ne', hw.ne', hL_pos.ne']; rw [hL_def]; ring)
  obtain ⟨hu8_0, hu8_1, hu8_2⟩ := hu8_gen u₀ u₁ u₂
  obtain ⟨hu6_1, hu6_2⟩ := hu6_b_gen u₀ u₁ u₂
  have hmv_b : N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, yE⁻¹, z⁻¹, w⁻¹, 1] *ᵥ u5 =
      ![-1, 0, 1, 0, 0] :=
    N0Lap5_mulVec_b_gen r s t p h x yE z w U L α β γ d e g k S u₀ u₁ u₂ u₆ u₈
      rfl rfl rfl rfl rfl rfl rfl rfl
      hur1 hur2 hur3
      (by simp only [u₈]; field_simp [hG8_ne])
      (by simp only [u₆]; field_simp [hG6_ne])
      hu8_0 hu8_1 hu8_2 hu6_1 hu6_2
  have heD : e5.symm eD = 2 := by ext; rfl
  have heE : e5.symm eE = 0 := by ext; rfl
  have hb_eq : b ∘ e5 = ![-1, 0, 1, 0, 0] := by
    ext i; fin_cases i <;> simp [b, eD, eE, e5, Subtype.ext_iff]
  have hQ_sol_b : Q *ᵥ (u5 ∘ e5.symm) = b := by
    ext u
    have hi := congrFun hmv_b (e5.symm u)
    rw [← hQ_eq, ← hb_eq] at hi
    change ∑ k, Q u k * u5 (e5.symm k) = b u
    rw [← Equiv.sum_comp e5]
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hi
  have hQb : Q⁻¹ *ᵥ b = u5 ∘ e5.symm := by
    simp only [← hQ_sol_b, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ_unit, Matrix.one_mulVec]
  -- Part B: `VE` from `V0 = Q⁻¹ *ᵥ rhs` using free-variable helper `N0Lap5_mulVec_v_gen`
  have hVE : V0 eE = (Tstar - d * ((B * j₁ + C * j₂) / Z) - g * ((C * j₁ + A * j₂) / Z)) / S := by
    have hsys := (Reduction.vertex6_schur_and_cramer S d g k α β γ Tstar L w hS_pos.ne').2 hZ_ne
    let v₁ := (B * j₁ + C * j₂) / Z; let v₂ := (C * j₁ + A * j₂) / Z
    let v₀ := (Tstar - d * v₁ - g * v₂) / S
    let v₆ := (z⁻¹ + w⁻¹ * (v₀ + v₁) + (v₀ + v₂)) / (z⁻¹ + w⁻¹ + 1)
    let v₈ := (r⁻¹ * v₀ + s⁻¹ * (v₀ + v₁) + t⁻¹ * (v₀ + v₂)) / (r⁻¹ + s⁻¹ + t⁻¹)
    let v5 : Fin 5 → ℝ := ![v₀, v₆, v₀ + v₁, v₈, v₀ + v₂]
    obtain ⟨hv8_0, hv8_1, hv8_2⟩ := hu8_gen v₀ v₁ v₂
    have hv6_gen (a₁ b₁ c₁ : ℝ) :
        let w6 := (z⁻¹ + w⁻¹ * (a₁ + b₁) + (a₁ + c₁)) / (z⁻¹ + w⁻¹ + 1)
        w⁻¹ * (a₁ + b₁ - w6) = (1 / L) * a₁ + (1 / L + z / L) * b₁ - (z / L) * c₁ - 1 / L ∧
        a₁ + c₁ - w6 = (w / L) * a₁ - (z / L) * b₁ + (w / L + z / L) * c₁ - w / L := by
      intro w6; refine ⟨?_, ?_⟩ <;>
        (dsimp only [w6]; rw [heq_L]; field_simp [hz.ne', hw.ne', hL_pos.ne']; rw [hL_def]; ring)
    obtain ⟨hv6_1, hv6_2⟩ := hv6_gen v₀ v₁ v₂
    have hmv_v : N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, yE⁻¹, z⁻¹, w⁻¹, 1] *ᵥ v5 =
        ![yE⁻¹, z⁻¹, 0, 0, 0] :=
      N0Lap5_mulVec_v_gen r s t p h x yE z w U L α β γ d e g k S Tstar v₀ v₁ v₂ v₆ v₈
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hsys.1 hsys.2.1 hsys.2.2
        (by simp only [v₈]; field_simp [hG8_ne])
        (by simp only [v₆]; field_simp [hG6_ne])
        hv8_0 hv8_1 hv8_2 hv6_1 hv6_2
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
      · change (if N0Simple.Adj 4 0 then g0 s(4, 0) else 0) = 0; rw [ite_eq_right (by rw [hAdj0]; decide)]
      · change (if N0Simple.Adj 5 0 then g0 s(5, 0) else 0) = 0; rw [ite_eq_right (by rw [hAdj0]; decide)]
      · change (if N0Simple.Adj 6 0 then g0 s(6, 0) else 0) = 0; rw [ite_eq_right (by rw [hAdj0]; decide)]
    have hQ_sol_v : Q *ᵥ (v5 ∘ e5.symm) = rhs := by
      ext u
      have hi := congrFun hmv_v (e5.symm u)
      rw [← hQ_eq, ← hrhs_eq] at hi
      change ∑ k, Q u k * v5 (e5.symm k) = rhs u
      rw [← Equiv.sum_comp e5]
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hi
    have hV0_eq : V0 = v5 ∘ e5.symm := by
      simp only [V0, ← hQ_sol_v, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ_unit, Matrix.one_mulVec]
    rw [hV0_eq]; change v5 (e5.symm eE) = v₀; rw [heE]; rfl
  refine ⟨hphi, ?_, ?_, hVE, hΔV⟩
  · rw [hQb]; simp only [b, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change u5 (e5.symm eD) - u5 (e5.symm eE) = u₁
    rw [heD, heE]; simp [u5]
  · rw [hQb]; change -u5 (e5.symm eE) = (d * B + g * C) / (S * Z)
    rw [heE]; simp [u5, u₀]; ring

/-! ## Differentiability helpers for functions depending only on a subset of coordinates -/

lemma hasFDerivAt_proj_apply {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt

lemma fderiv_single_eq_zero_of_indep {n : ℕ} (k : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hind : ∀ t : ℝ, f (Function.update x k t) = f x) :
    fderiv ℝ f x (Pi.single k 1) = 0 := by
  have hg : HasDerivAt (fun t : ℝ => Function.update x k t) (Pi.single k 1) (x k) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hj : j = k
    · subst hj
      have hfn : (fun t : ℝ => Function.update x j t j) = id := funext fun t => Function.update_self j t x
      rw [hfn, Pi.single_eq_same]
      exact hasDerivAt_id (x j)
    · have hfn : (fun t : ℝ => Function.update x k t j) = fun _ => x j := funext fun t => Function.update_of_ne hj t x
      rw [hfn, Pi.single_eq_of_ne hj]
      exact hasDerivAt_const (x k) (x j)
  have hcomp : HasDerivAt (fun t : ℝ => f (Function.update x k t)) (fderiv ℝ f x (Pi.single k 1)) (x k) := by
    have h1 : HasFDerivAt f (fderiv ℝ f x) (Function.update x k (x k)) := by
      rw [Function.update_eq_self k x]; exact hf.hasFDerivAt
    exact h1.comp_hasDerivAt (x k) hg
  have hconst : HasDerivAt (fun t : ℝ => f (Function.update x k t)) 0 (x k) := by
    have : (fun t : ℝ => f (Function.update x k t)) = fun _ => f x := funext hind
    rw [this]; exact hasDerivAt_const (x k) (f x)
  exact hcomp.unique hconst

private lemma differentiable_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a t ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiable_pullN_extend13 (e : Sym2 (Fin 8)) :
    Differentiable ℝ (fun p : Fin 13 → ℝ => pullN (resist16 (extend13 p)) e) := by
  unfold pullN resist16
  split_ifs with h
  · have hcomp : ∀ k : Fin 16, Differentiable ℝ (fun p : Fin 13 → ℝ => extend13 p k) := fun k => by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        extend13_zero, extend13_one, extend13_two, extend13_three,
        extend13_four, extend13_five, extend13_six, extend13_seven,
        extend13_eight, extend13_nine, extend13_ten, extend13_eleven,
        extend13_twelve, extend13_thirteen, extend13_fourteen, extend13_fifteen]
      all_goals first | exact differentiable_const _ | exact differentiable_apply _
    exact hcomp h.choose
  · exact differentiable_const _

lemma differentiable_psiK13 : Differentiable ℝ (fun p : Fin 13 → ℝ => psiK (extend13 p)) := by
  have : (fun p : Fin 13 → ℝ => psiK (extend13 p)) = fun p =>
      ∑ T ∈ KSimple.spanningTrees 2, ∏ e ∈ KSimple.edgeFinset \ T.1, pullN (resist16 (extend13 p)) e :=
    funext fun p => KSimple.symanzikPoly_eq_sum 2 _
  rw [this]
  exact Differentiable.fun_sum fun _ _ => differentiable_finset_prod _ fun e _ => differentiable_pullN_extend13 e

lemma differentiable_phiK13 : Differentiable ℝ (fun p : Fin 13 → ℝ => phiK (extend13 p)) := by
  have : (fun p : Fin 13 → ℝ => phiK (extend13 p)) = fun p =>
      ∑ F ∈ KSimple.rootedForests ({1, 2} : Finset (Fin 8)),
        ∏ e ∈ KSimple.edgeFinset \ F.1, pullN (resist16 (extend13 p)) e :=
    funext fun p => KSimple.forestPoly_eq_sum {1, 2} _
  rw [this]
  exact Differentiable.fun_sum fun _ _ => differentiable_finset_prod _ fun e _ => differentiable_pullN_extend13 e

lemma differentiable_qK13 : Differentiable ℝ (fun p : Fin 13 → ℝ => qK (extend13 p)) := by
  have : (fun p : Fin 13 → ℝ => qK (extend13 p)) = fun p =>
      ∑ F ∈ KSimple.rootedForests ({0, 1, 2} : Finset (Fin 8)),
        ∏ e ∈ KSimple.edgeFinset \ F.1, pullN (resist16 (extend13 p)) e :=
    funext fun p => KSimple.forestPoly_eq_sum {0, 1, 2} _
  rw [this]
  exact Differentiable.fun_sum fun _ _ => differentiable_finset_prod _ fun e _ => differentiable_pullN_extend13 e

private lemma differentiable_twoForestK13 (a b v : Fin 8) :
    Differentiable ℝ (fun p : Fin 13 → ℝ => KSimple.twoForestToB a b v (pullN (resist16 (extend13 p)))) := by
  classical
  unfold SimpleGraph.twoForestToB
  refine Differentiable.fun_sum fun F _ => ?_
  split_ifs
  · exact differentiable_finset_prod _ fun e _ => differentiable_pullN_extend13 e
  · exact differentiable_const _

lemma differentiable_uK13 : Differentiable ℝ (fun p : Fin 13 → ℝ => uK (extend13 p)) :=
  differentiable_twoForestK13 2 1 0

lemma differentiable_vK13 : Differentiable ℝ (fun p : Fin 13 → ℝ => vK (extend13 p)) :=
  differentiable_twoForestK13 1 2 0

lemma differentiableAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hgx : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x :=
  (hf.mul ((differentiableAt_inv hgx).comp x hg)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => div_eq_mul_inv (f y) (g y))

lemma differentiableAt_f4Coeff13 {p : Fin 13 → ℝ} (hφ : phiK (extend13 p) ≠ 0) :
    DifferentiableAt ℝ (fun q : Fin 13 → ℝ => f4Coeff (extend13 q)) p := by
  have hnum : DifferentiableAt ℝ
      (fun q : Fin 13 → ℝ => psiK (extend13 q) * qK (extend13 q) - uK (extend13 q) * vK (extend13 q)) p :=
    ((differentiable_psiK13 p).mul (differentiable_qK13 p)).sub
      ((differentiable_uK13 p).mul (differentiable_vK13 p))
  have hden : DifferentiableAt ℝ (fun q : Fin 13 → ℝ => phiK (extend13 q)) p := differentiable_phiK13 p
  change DifferentiableAt ℝ
    (fun q : Fin 13 → ℝ => (psiK (extend13 q) * qK (extend13 q) - uK (extend13 q) * vK (extend13 q)) /
      phiK (extend13 q)) p
  exact differentiableAt_div_real hnum hden hφ

/-! ## Measure-zero lemma for affine-slice hypersurfaces -/

/-- If a measurable set `S ⊆ ℝ^d` meets every axis-parallel line in coordinate `k` in at most
one point, then `volume S = 0`. -/
theorem volume_eq_zero_of_affine_slice {d : ℕ} [NeZero d] (S : Set (Fin d → ℝ)) (k : Fin d)
    (hmeas : MeasurableSet S)
    (hslice : ∀ x : Fin d → ℝ, ({t : ℝ | Function.update x k t ∈ S}).Subsingleton) :
    volume S = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let ek : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
  have hmp : MeasurePreserving ek (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet]
  have hpre_meas : MeasurableSet (ek ⁻¹' S) := ek.measurable hmeas
  rw [← lintegral_indicator_one hpre_meas, lintegral_prod_symm _ (measurable_one.indicator hpre_meas).aemeasurable]
  have hinner : ∀ y : Fin m → ℝ,
      ∫⁻ t : ℝ, (ek ⁻¹' S).indicator (1 : ℝ × (Fin m → ℝ) → ENNReal) (t, y) = 0 := by
    intro y
    let x₀ : Fin (m + 1) → ℝ := ek (0, y)
    have hsub : {t : ℝ | (t, y) ∈ ek ⁻¹' S}.Subsingleton := by
      intro t₁ ht₁ t₂ ht₂
      have heq : ∀ t : ℝ, ek (t, y) = Function.update x₀ k t := fun t => by
        ext j
        by_cases hj : j = k
        · subst hj; simp [ek, x₀]
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj
          subst hi; simp [ek, x₀]
      have h1 : Function.update x₀ k t₁ ∈ S := by rw [← heq t₁]; exact ht₁
      have h2 : Function.update x₀ k t₂ ∈ S := by rw [← heq t₂]; exact ht₂
      exact hslice x₀ h1 h2
    have hvol : volume {t : ℝ | (t, y) ∈ ek ⁻¹' S} = 0 :=
      Set.Subsingleton.measure_zero hsub volume
    have hmeas_slice : MeasurableSet {t : ℝ | (t, y) ∈ ek ⁻¹' S} :=
      hpre_meas.preimage (measurable_id.prodMk measurable_const)
    have hcongr : ∫⁻ t : ℝ, (ek ⁻¹' S).indicator (1 : ℝ × (Fin m → ℝ) → ENNReal) (t, y) =
        ∫⁻ t : ℝ, {t : ℝ | (t, y) ∈ ek ⁻¹' S}.indicator (1 : ℝ → ENNReal) t := by
      refine lintegral_congr fun t => ?_
      by_cases h : (t, y) ∈ ek ⁻¹' S
      · have h' : t ∈ {t : ℝ | (t, y) ∈ ek ⁻¹' S} := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']; rfl
      · have h' : t ∉ {t : ℝ | (t, y) ∈ ek ⁻¹' S} := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [hcongr, lintegral_indicator_one hmeas_slice, hvol]
  exact (lintegral_congr hinner).trans lintegral_zero

end P837Formal.NormalFormHelpers

