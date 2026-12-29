import P837Formal.Analysis
import P837Formal.AnalysisReduction
import P837Formal.NetworkComplete
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three-Sector Integral Decomposition of `P_{8,37}` (`paper.tex` Eq. `eq:sum`)

Combines:
- `NetworkComplete.star_identity_graph_G` (`lem:star`, `eq:star`),
- `AnalysisReduction.eq_sum_3d` (exact 3D rational change of variables at fixed `ξ`), and
- `Analysis.P837_integrable` + Tonelli's theorem on `(0, ∞)^15 ≃ (0, ∞)^3 × (0, ∞)^12`,

to prove `P837_eq_sum_three_sectors`:
`P837 = ∑ i : Fin 3, ∫ p in sectorDomain i, 1 / (f0ξ p.2 * fVecξ p.2 i * p.1)`,
together with finiteness (`sectorIntegral_integrable`) and strict positivity
(`sectorIntegral_pos`) of each summand.
-/

namespace P837Formal.NormalForm

open MeasureTheory Set Finset P837Formal.Analysis P837Formal.AnalysisReduction
open P837Formal.NetworkComplete P837Formal.GraphComplete

/-- `NetworkComplete.resist16` and `Analysis.edgeResist16` are definitionally equal. -/
theorem resist16_eq_edgeResist16 : resist16 = edgeResist16 := rfl

/-- Partition `Fin 15` into the three star-edge indices `{1, 2, 3}` (`x₂, x₃, x₄`)
and the remaining twelve edge indices `{0, 4, 5, …, 14}` (`x₁, x₅, …, x₁₅`). -/
def split15Idx : Fin 15 ≃ Fin 3 ⊕ Fin 12 where
  toFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl 0
    | 2 => Sum.inl 1
    | 3 => Sum.inl 2
    | 4 => Sum.inr 1
    | 5 => Sum.inr 2
    | 6 => Sum.inr 3
    | 7 => Sum.inr 4
    | 8 => Sum.inr 5
    | 9 => Sum.inr 6
    | 10 => Sum.inr 7
    | 11 => Sum.inr 8
    | 12 => Sum.inr 9
    | 13 => Sum.inr 10
    | 14 => Sum.inr 11
  invFun
    | Sum.inl 0 => 1
    | Sum.inl 1 => 2
    | Sum.inl 2 => 3
    | Sum.inr 0 => 0
    | Sum.inr 1 => 4
    | Sum.inr 2 => 5
    | Sum.inr 3 => 6
    | Sum.inr 4 => 7
    | Sum.inr 5 => 8
    | Sum.inr 6 => 9
    | Sum.inr 7 => 10
    | Sum.inr 8 => 11
    | Sum.inr 9 => 12
    | Sum.inr 10 => 13
    | Sum.inr 11 => 14
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Merge star variables `u = (x₂, x₃, x₄)` and remaining variables `ξ = (x₁, x₅, …, x₁₅)`
into `x : Fin 15 → ℝ`. -/
def merge15 (u : Fin 3 → ℝ) (ξ : Fin 12 → ℝ) : Fin 15 → ℝ :=
  fun k => (split15Idx k).elim u ξ

/-- Split `x : Fin 15 → ℝ` into `((x₂, x₃, x₄), (x₁, x₅, …, x₁₅))`. -/
def split15Fun (x : Fin 15 → ℝ) : (Fin 3 → ℝ) × (Fin 12 → ℝ) :=
  (fun i => x (split15Idx.symm (Sum.inl i)), fun j => x (split15Idx.symm (Sum.inr j)))

/-- Measure-preserving measurable equivalence `ℝ^15 ≃ᵐ ℝ^3 × ℝ^12`. -/
def split15Equiv : (Fin 15 → ℝ) ≃ᵐ (Fin 3 → ℝ) × (Fin 12 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) split15Idx).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 12 => ℝ))

lemma split15Equiv_apply (x : Fin 15 → ℝ) :
    split15Equiv x = split15Fun x := by
  ext i <;>
    simp only [split15Equiv, split15Fun, MeasurableEquiv.trans_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
      MeasurableEquiv.coe_piCongrLeft]
  · simpa using Equiv.piCongrLeft_apply_eq_cast (P := fun _ => ℝ) (e := split15Idx) x (Sum.inl i)
  · simpa using Equiv.piCongrLeft_apply_eq_cast (P := fun _ => ℝ) (e := split15Idx) x (Sum.inr i)

lemma split15Equiv_symm_apply (p : (Fin 3 → ℝ) × (Fin 12 → ℝ)) :
    split15Equiv.symm p = merge15 p.1 p.2 := by
  ext k
  change (Equiv.piCongrLeft (fun _ => ℝ) split15Idx).symm
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 12 => ℝ)).symm p) k = merge15 p.1 p.2 k
  simp [merge15, Equiv.piCongrLeft_symm_apply, Equiv.sumPiEquivProdPi_symm_apply]
  cases split15Idx k <;> rfl

theorem measurePreserving_split15Equiv :
    MeasurePreserving split15Equiv volume (volume.prod volume) := by
  refine (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) split15Idx).trans ?_
  exact MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 12 => ℝ)

theorem split15Equiv_symm_image :
    split15Equiv.symm '' (posOrthant 3 ×ˢ posOrthant 12) = posOrthant 15 := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩ k
    rw [split15Equiv_symm_apply, merge15]
    cases hk : split15Idx k with
    | inl i => exact hp.1 i
    | inr j => exact hp.2 j
  · intro hx
    refine ⟨split15Equiv x, ?_, split15Equiv.symm_apply_apply x⟩
    rw [split15Equiv_apply]
    exact ⟨fun i => hx _, fun j => hx _⟩

/-- Extend `ξ : Fin 12 → ℝ` to `Fin 16 → ℝ` with dummy `1`s in the star slots `{1, 2, 3}`
and `x₁₆ = 1`. -/
def extend12 (ξ : Fin 12 → ℝ) : Fin 16 → ℝ :=
  extendOne (merge15 (fun _ => 1) ξ)

theorem extend12_pos {ξ : Fin 12 → ℝ} (hξ : ξ ∈ posOrthant 12) (i : Fin 16) :
    0 < extend12 ξ i := by
  refine extendOne_pos (fun k => ?_) i
  simp only [merge15]
  cases split15Idx k with
  | inl _ => norm_num
  | inr j => exact hξ j

/-- The pulled-back resistances on `NSimple` depend only on `ξ`, not on `u = (x₂, x₃, x₄)`. -/
theorem pullN_merge15 (u : Fin 3 → ℝ) (ξ : Fin 12 → ℝ) :
    ∀ e ∈ NSimple.edgeFinset,
      pullN (resist16 (extendOne (merge15 u ξ))) e = pullN (resist16 (extend12 ξ)) e := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨k, hk⟩ := NSimple.mem_edgeFinset.mp he
    have hi : edgeSym2 (edgeIdxN k) = s(a.succ, b.succ) := by
      simp only [edgeSym2, edge_edgeIdxN]
      rcases hk with hk | hk <;> (rw [hk]; try simp only [Sym2.eq_swap])
    rw [pullN, pullN, show Sym2.map Fin.succ s(a, b) = edgeSym2 (edgeIdxN k) from hi.symm,
      resist16_edgeSym2, resist16_edgeSym2, extend12]
    have h15 : ∀ (j : Fin 13) (hj : (edgeIdxN j).val < 15),
        ∃ m : Fin 12, split15Idx ⟨(edgeIdxN j).val, hj⟩ = Sum.inr m := by decide +kernel
    by_cases hlt : (edgeIdxN k).val < 15
    · obtain ⟨m, hm⟩ := h15 k hlt
      have hcast : edgeIdxN k = Fin.castSucc ⟨(edgeIdxN k).val, hlt⟩ := Fin.ext rfl
      rw [hcast, extendOne_castSucc, extendOne_castSucc, merge15, merge15, hm]; rfl
    · have hlast : edgeIdxN k = Fin.last 15 := Fin.ext (by have := (edgeIdxN k).isLt; dsimp [Fin.last]; omega)
      rw [hlast, extendOne_last, extendOne_last]

/-- Helper: `symanzikPoly`, `forestPoly`, and `twoForestToB` depend only on values on `edgeFinset`. -/
private lemma symanzikPoly_congr {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) {w₁ w₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, w₁ e = w₂ e) :
    G.symanzikPoly v₀ w₁ = G.symanzikPoly v₀ w₂ := by
  rw [G.symanzikPoly_eq_sum v₀ w₁, G.symanzikPoly_eq_sum v₀ w₂]
  refine Finset.sum_congr rfl fun T _ => Finset.prod_congr rfl fun e he => ?_
  exact hw e (Finset.sdiff_subset he)

private lemma forestPoly_congr {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) {w₁ w₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, w₁ e = w₂ e) :
    G.forestPoly R w₁ = G.forestPoly R w₂ := by
  rw [G.forestPoly_eq_sum R w₁, G.forestPoly_eq_sum R w₂]
  refine Finset.sum_congr rfl fun F _ => Finset.prod_congr rfl fun e he => ?_
  exact hw e (Finset.sdiff_subset he)

private lemma twoForestToB_congr {V : Type*} [Fintype V] [LinearOrder V]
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

/-- The `ξ`-dependent network polynomials `f₀, q, f₂, f₃, f₄`. -/
noncomputable def f0ξ (ξ : Fin 12 → ℝ) : ℝ := f0 (extend12 ξ)
noncomputable def qξ (ξ : Fin 12 → ℝ) : ℝ := qPoly (extend12 ξ)
noncomputable def f2ξ (ξ : Fin 12 → ℝ) : ℝ := f2 (extend12 ξ)
noncomputable def f3ξ (ξ : Fin 12 → ℝ) : ℝ := f3 (extend12 ξ)
noncomputable def f4ξ (ξ : Fin 12 → ℝ) : ℝ := f4 (extend12 ξ)

/-- Vector `![f₂(ξ), f₃(ξ), f₄(ξ)]`. -/
noncomputable def fVecξ (ξ : Fin 12 → ℝ) : Fin 3 → ℝ := ![f2ξ ξ, f3ξ ξ, f4ξ ξ]

/-- Upper integration bound `Rᵢ(ξ) = 1 + fᵢ(ξ)² / (f₀(ξ) q(ξ))` (`eq:bounds`). -/
noncomputable def sectorBoundξ (i : Fin 3) (ξ : Fin 12 → ℝ) : ℝ :=
  1 + (fVecξ ξ i) ^ 2 / (f0ξ ξ * qξ ξ)

/-- Integration domain `𝒟ᵢ = {(τ, ξ) : ξ > 0, 1 < τ < Rᵢ(ξ)}` (`eq:three`). -/
def sectorDomain (i : Fin 3) : Set (ℝ × (Fin 12 → ℝ)) :=
  {p | p.2 ∈ posOrthant 12 ∧ 1 < p.1 ∧ p.1 < sectorBoundξ i p.2}

/-- Positive density `1 / (f₀(ξ) fᵢ(ξ) τ)` on `𝒟ᵢ` (`eq:three`). -/
noncomputable def sectorIntegrand (i : Fin 3) (p : ℝ × (Fin 12 → ℝ)) : ℝ :=
  1 / (f0ξ p.2 * fVecξ p.2 i * p.1)

/-- The `i`-th sector integral (`eq:sum`). -/
noncomputable def sectorIntegral (i : Fin 3) : ℝ :=
  ∫ p in sectorDomain i, sectorIntegrand i p

theorem f0ξ_pos {ξ : Fin 12 → ℝ} (hξ : ξ ∈ posOrthant 12) : 0 < f0ξ ξ :=
  f0_pos (extend12_pos hξ)

theorem qξ_pos {ξ : Fin 12 → ℝ} (hξ : ξ ∈ posOrthant 12) : 0 < qξ ξ :=
  qPoly_pos (extend12_pos hξ)

theorem f2ξ_pos {ξ : Fin 12 → ℝ} (hξ : ξ ∈ posOrthant 12) : 0 < f2ξ ξ :=
  f2_pos (extend12_pos hξ)

theorem f3ξ_pos {ξ : Fin 12 → ℝ} (hξ : ξ ∈ posOrthant 12) : 0 < f3ξ ξ :=
  f3_pos (extend12_pos hξ)

theorem f4ξ_pos {ξ : Fin 12 → ℝ} (hξ : ξ ∈ posOrthant 12) : 0 < f4ξ ξ :=
  f4_pos (extend12_pos hξ)

theorem fVecξ_pos {ξ : Fin 12 → ℝ} (hξ : ξ ∈ posOrthant 12) (i : Fin 3) : 0 < fVecξ ξ i := by
  fin_cases i
  · exact f2ξ_pos hξ
  · exact f3ξ_pos hξ
  · exact f4ξ_pos hξ

theorem one_lt_sectorBoundξ {ξ : Fin 12 → ℝ} (hξ : ξ ∈ posOrthant 12) (i : Fin 3) :
    1 < sectorBoundξ i ξ := by
  unfold sectorBoundξ
  have hf0 := f0ξ_pos hξ
  have hq := qξ_pos hξ
  have hfi := fVecξ_pos hξ i
  linarith [show 0 < (fVecξ ξ i) ^ 2 / (f0ξ ξ * qξ ξ) by positivity]

/-- Continuity of `pullN (resist16 (extend12 ξ)) e` in `ξ`. -/
private lemma continuous_pullN_extend12 (e : Sym2 (Fin 8)) :
    Continuous (fun ξ : Fin 12 → ℝ => pullN (resist16 (extend12 ξ)) e) := by
  unfold pullN resist16
  split_ifs with h
  · have hcomp : ∀ k : Fin 16, Continuous (fun ξ : Fin 12 → ℝ => extend12 ξ k) := fun k => by
      induction k using Fin.lastCases with
      | last =>
        exact (continuous_const : Continuous fun _ : Fin 12 → ℝ => (1 : ℝ)).congr
          fun ξ => (extendOne_last _).symm
      | cast j =>
        simp only [extend12, extendOne_castSucc, merge15]
        cases split15Idx j with
        | inl _ => exact continuous_const
        | inr m => exact continuous_apply m
    exact hcomp h.choose
  · exact continuous_const

theorem continuous_f0ξ : Continuous f0ξ := by
  have : f0ξ = fun ξ => ∑ T ∈ NSimple.spanningTrees 2,
      ∏ e ∈ NSimple.edgeFinset \ T.1, pullN (resist16 (extend12 ξ)) e := by
    ext ξ; exact NSimple.symanzikPoly_eq_sum 2 _
  rw [this]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun e _ => continuous_pullN_extend12 e

theorem continuous_qξ : Continuous qξ := by
  have : qξ = fun ξ => ∑ F ∈ NSimple.rootedForests ({0, 1, 2} : Finset (Fin 8)),
      ∏ e ∈ NSimple.edgeFinset \ F.1, pullN (resist16 (extend12 ξ)) e := by
    ext ξ; exact NSimple.forestPoly_eq_sum ({0, 1, 2} : Finset (Fin 8)) (pullN (resist16 (extend12 ξ)))
  rw [this]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun e _ => continuous_pullN_extend12 e

theorem continuous_fVecξ (i : Fin 3) : Continuous (fun ξ => fVecξ ξ i) := by
  classical
  have hcont_two : ∀ a b v : Fin 8,
      Continuous (fun ξ => NSimple.twoForestToB a b v (pullN (resist16 (extend12 ξ)))) := fun a b v => by
    unfold SimpleGraph.twoForestToB
    refine continuous_finsetSum _ fun F _ => ?_
    split_ifs
    · exact continuous_finsetProd _ fun e _ => continuous_pullN_extend12 e
    · exact continuous_const
  fin_cases i
  · exact hcont_two 2 1 0
  · exact hcont_two 1 2 0
  · exact hcont_two 0 2 1

theorem measurableSet_sectorDomain (i : Fin 3) : MeasurableSet (sectorDomain i) := by
  have hR_meas : Measurable (sectorBoundξ i) :=
    continuous_const.measurable.add
      (((continuous_fVecξ i).measurable.pow_const 2).div
        (continuous_f0ξ.measurable.mul continuous_qξ.measurable))
  have h1 : MeasurableSet {p : ℝ × (Fin 12 → ℝ) | p.2 ∈ posOrthant 12} :=
    ((isOpen_posOrthant 12).preimage continuous_snd).measurableSet
  have h2 : MeasurableSet {p : ℝ × (Fin 12 → ℝ) | 1 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h3 : MeasurableSet {p : ℝ × (Fin 12 → ℝ) | p.1 < sectorBoundξ i p.2} :=
    measurableSet_lt measurable_fst (hR_meas.comp measurable_snd)
  convert (h1.inter h2).inter h3 using 1
  ext p; simp [sectorDomain, and_assoc]

theorem continuousOn_sectorIntegrand (i : Fin 3) :
    ContinuousOn (sectorIntegrand i) (sectorDomain i) := by
  unfold sectorIntegrand
  refine continuousOn_const.div ?_ fun p hp => ?_
  · exact ((continuous_f0ξ.comp continuous_snd).mul
      ((continuous_fVecξ i).comp continuous_snd)).mul continuous_fst |>.continuousOn
  · have h1 := f0ξ_pos hp.1
    have h2 := fVecξ_pos hp.1 i
    have h3 : 0 < p.1 := lt_trans one_pos hp.2.1
    positivity

/-- Inner `τ`-integral: `∫⁻ τ in Ioo 1 R, ENNReal.ofReal (1 / (c * τ)) = ENNReal.ofReal (Real.log R / c)`. -/
private lemma inner_tau_lintegral {c R : ℝ} (hc : 0 < c) (hR : 1 < R) :
    ∫⁻ τ in Set.Ioo 1 R, ENNReal.ofReal (1 / (c * τ)) = ENNReal.ofReal (Real.log R / c) := by
  have hcont : ContinuousOn (fun τ : ℝ => 1 / (c * τ)) (Set.Icc 1 R) :=
    continuousOn_const.div (continuous_const.mul continuous_id).continuousOn fun τ hτ => by
      have : 0 < τ := lt_of_lt_of_le one_pos hτ.1
      positivity
  have hint : IntegrableOn (fun τ : ℝ => 1 / (c * τ)) (Set.Ioo 1 R) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 1 R)] fun τ : ℝ => 1 / (c * τ) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
    have : 0 < τ := lt_trans one_pos hτ.1
    positivity
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le]
  have hfun : (fun τ : ℝ => 1 / (c * τ)) = fun τ => c⁻¹ * τ⁻¹ := by
    ext τ; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    integral_inv_of_pos one_pos (lt_trans one_pos hR), div_one, div_eq_inv_mul]

/-- Exact Lebesgue-integral version of `P837_eq_sum_three_sectors` (`eq:sum`). -/
theorem lintegral_eq_sum_three_sectors :
    ∫⁻ x in posOrthant 15, ENNReal.ofReal (1 / (symanzikG x) ^ 2) =
      ∑ i : Fin 3, ∫⁻ p in sectorDomain i, ENNReal.ofReal (sectorIntegrand i p) := by
  have hsym := (measurePreserving_split15Equiv.symm split15Equiv)
  rw [← split15Equiv_symm_image,
    ← hsym.setLIntegral_comp_preimage_emb split15Equiv.symm.measurableEmbedding
      (fun x => ENNReal.ofReal (1 / (symanzikG x) ^ 2))
      (split15Equiv.symm '' (posOrthant 3 ×ˢ posOrthant 12))]
  have hpre : split15Equiv.symm ⁻¹' (split15Equiv.symm '' (posOrthant 3 ×ˢ posOrthant 12)) =
      posOrthant 3 ×ˢ posOrthant 12 :=
    Set.preimage_image_eq _ split15Equiv.symm.injective
  rw [hpre]
  -- Swap `posOrthant 3 ×ˢ posOrthant 12` to `ξ`-outer, `u`-inner via Tonelli.
  have hmeas_lhs : Measurable (fun p : (Fin 3 → ℝ) × (Fin 12 → ℝ) =>
      ENNReal.ofReal (1 / (symanzikG (split15Equiv.symm p)) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div ((continuous_symanzikG.comp
        (by
          have : Continuous split15Equiv.symm := by
            have heq : (split15Equiv.symm : _ → _) = fun p => merge15 p.1 p.2 :=
              funext split15Equiv_symm_apply
            rw [heq]
            exact continuous_pi fun k => by
              simp only [merge15]
              cases split15Idx k with
              | inl i => exact (continuous_apply i).comp continuous_fst
              | inr j => exact (continuous_apply j).comp continuous_snd
          exact this)).measurable.pow_const 2))
  rw [← Measure.prod_restrict, lintegral_prod_symm _ hmeas_lhs.aemeasurable]
  -- Evaluate the inner 3D integral for each `ξ ∈ posOrthant 12`.
  have hinner : ∫⁻ ξ in posOrthant 12,
      (∫⁻ u in posOrthant 3, ENNReal.ofReal (1 / (symanzikG (split15Equiv.symm (u, ξ))) ^ 2)) =
    ∫⁻ ξ in posOrthant 12,
      ∑ i : Fin 3, ∫⁻ τ in Set.Ioo 1 (sectorBoundξ i ξ),
        ENNReal.ofReal (1 / (f0ξ ξ * fVecξ ξ i * τ)) := by
    refine setLIntegral_congr_fun (isOpen_posOrthant 12).measurableSet fun ξ hξ => ?_
    have hcongr_u : ∫⁻ u in posOrthant 3,
        ENNReal.ofReal (1 / (symanzikG (split15Equiv.symm (u, ξ))) ^ 2) =
      ∫⁻ u in posOrthant 3,
        ENNReal.ofReal (1 / (f0ξ ξ * (u 0 * u 1 + u 0 * u 2 + u 1 * u 2) +
          (f3ξ ξ + f4ξ ξ) * u 0 + (f2ξ ξ + f4ξ ξ) * u 1 + (f2ξ ξ + f3ξ ξ) * u 2 + qξ ξ) ^ 2) := by
      refine setLIntegral_congr_fun (isOpen_posOrthant 3).measurableSet fun u hu => ?_
      congr 3
      rw [split15Equiv_symm_apply]
      let y := extendOne (merge15 u ξ)
      have hy : ∀ k : Fin 16, 0 < y k := extendOne_pos (fun k => by
        simp only [merge15]
        cases split15Idx k with
        | inl i => exact hu i
        | inr j => exact hξ j)
      have hstar := (star_identity_graph_G hy).1
      rw [symanzikG16_eq_root3] at hstar
      have hpull := pullN_merge15 u ξ
      have hf0_eq : f0 y = f0ξ ξ := symanzikPoly_congr NSimple 2 hpull
      have hq_eq : qPoly y = qξ ξ := forestPoly_congr NSimple {0, 1, 2} hpull
      have hf2_eq : f2 y = f2ξ ξ := twoForestToB_congr NSimple 2 1 0 hpull
      have hf3_eq : f3 y = f3ξ ξ := twoForestToB_congr NSimple 1 2 0 hpull
      have hf4_eq : f4 y = f4ξ ξ := twoForestToB_congr NSimple 0 2 1 hpull
      have hy1 : y 1 = u 0 := by
        dsimp only [y]; rw [show (1 : Fin 16) = (1 : Fin 15).castSucc from rfl, extendOne_castSucc]; rfl
      have hy2 : y 2 = u 1 := by
        dsimp only [y]; rw [show (2 : Fin 16) = (2 : Fin 15).castSucc from rfl, extendOne_castSucc]; rfl
      have hy3 : y 3 = u 2 := by
        dsimp only [y]; rw [show (3 : Fin 16) = (3 : Fin 15).castSucc from rfl, extendOne_castSucc]; rfl
      change GSimple.symanzikPoly 8 (resist16 y) = _
      rw [hstar, hf0_eq, hq_eq, hf2_eq, hf3_eq, hf4_eq, hy1, hy2, hy3]
    rw [hcongr_u]
    have hstar2 : f0ξ ξ * qξ ξ = f2ξ ξ * f3ξ ξ + f2ξ ξ * f4ξ ξ + f3ξ ξ * f4ξ ξ := by
      have h := (star_identity_graph_G (extend12_pos hξ)).2
      exact h
    exact eq_sum_3d (f0ξ_pos hξ) (qξ_pos hξ) (f2ξ_pos hξ) (f3ξ_pos hξ) (f4ξ_pos hξ) hstar2
  rw [hinner]
  -- Move finite sum outside via explicit `log` formula (makes measurability trivial!).
  have hlog : ∀ i : Fin 3,
      ∫⁻ ξ in posOrthant 12,
        ∫⁻ τ in Set.Ioo 1 (sectorBoundξ i ξ), ENNReal.ofReal (1 / (f0ξ ξ * fVecξ ξ i * τ)) =
      ∫⁻ p in sectorDomain i, ENNReal.ofReal (sectorIntegrand i p) := by
    intro i
    have hmeas_i : Measurable (fun p : ℝ × (Fin 12 → ℝ) => ENNReal.ofReal (sectorIntegrand i p)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.div (((continuous_f0ξ.comp continuous_snd).mul
          ((continuous_fVecξ i).comp continuous_snd)).mul continuous_fst).measurable)
    rw [← lintegral_indicator (measurableSet_sectorDomain i),
      show (volume : Measure (ℝ × (Fin 12 → ℝ))) = volume.prod volume from rfl,
      lintegral_prod_symm _ (hmeas_i.indicator (measurableSet_sectorDomain i)).aemeasurable]
    have hfun_eq : (fun ξ : Fin 12 → ℝ =>
        ∫⁻ τ : ℝ, (sectorDomain i).indicator
          (fun p : ℝ × (Fin 12 → ℝ) => ENNReal.ofReal (sectorIntegrand i p)) (τ, ξ)) =
      fun ξ => (posOrthant 12).indicator
        (fun ξ => ∫⁻ τ in Set.Ioo 1 (sectorBoundξ i ξ),
          ENNReal.ofReal (1 / (f0ξ ξ * fVecξ ξ i * τ))) ξ := by
      ext ξ
      by_cases hξ : ξ ∈ posOrthant 12
      · rw [Set.indicator_of_mem hξ, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext τ
        by_cases hτ : τ ∈ Set.Ioo 1 (sectorBoundξ i ξ)
        · rw [Set.indicator_of_mem (show (τ, ξ) ∈ sectorDomain i from ⟨hξ, hτ.1, hτ.2⟩),
            Set.indicator_of_mem hτ]; rfl
        · rw [Set.indicator_of_notMem (fun h => hτ ⟨h.2.1, h.2.2⟩), Set.indicator_of_notMem hτ]
      · rw [Set.indicator_of_notMem hξ]
        have : (fun τ : ℝ => (sectorDomain i).indicator
            (fun p : ℝ × (Fin 12 → ℝ) => ENNReal.ofReal (sectorIntegrand i p)) (τ, ξ)) = 0 := by
          ext τ; exact Set.indicator_of_notMem (fun h => hξ h.1) _
        rw [this]; change ∫⁻ (_ : ℝ), (0 : ENNReal) ∂volume = 0; exact lintegral_zero
    rw [← lintegral_indicator (isOpen_posOrthant 12).measurableSet]
    exact lintegral_congr (fun ξ => (congrFun hfun_eq ξ).symm)
  have hmeas_term : ∀ i : Fin 3, AEMeasurable
      (fun ξ : Fin 12 → ℝ => ∫⁻ τ in Set.Ioo 1 (sectorBoundξ i ξ),
        ENNReal.ofReal (1 / (f0ξ ξ * fVecξ ξ i * τ))) (volume.restrict (posOrthant 12)) := by
    intro i
    have hcont_log : ContinuousOn (fun ξ : Fin 12 → ℝ =>
        Real.log (sectorBoundξ i ξ) / (f0ξ ξ * fVecξ ξ i)) (posOrthant 12) := by
      have hR_cont : ContinuousOn (sectorBoundξ i) (posOrthant 12) :=
        continuousOn_const.add (((continuous_fVecξ i).continuousOn.pow 2).div
          (continuous_f0ξ.continuousOn.mul continuous_qξ.continuousOn) fun ξ hξ =>
            mul_ne_zero (f0ξ_pos hξ).ne' (qξ_pos hξ).ne')
      exact (Real.continuousOn_log.comp hR_cont fun ξ hξ =>
          (lt_trans one_pos (one_lt_sectorBoundξ hξ i)).ne').div
        (continuous_f0ξ.continuousOn.mul (continuous_fVecξ i).continuousOn) fun ξ hξ =>
          mul_ne_zero (f0ξ_pos hξ).ne' (fVecξ_pos hξ i).ne'
    refine (ENNReal.measurable_ofReal.comp_aemeasurable
      (hcont_log.aemeasurable (isOpen_posOrthant 12).measurableSet)).congr ?_
    refine (ae_restrict_iff' (isOpen_posOrthant 12).measurableSet).mpr
      (Filter.Eventually.of_forall fun ξ hξ => ?_)
    exact (inner_tau_lintegral (mul_pos (f0ξ_pos hξ) (fVecξ_pos hξ i))
      (one_lt_sectorBoundξ hξ i)).symm
  rw [MeasureTheory.lintegral_finsetSum' _ fun i _ => hmeas_term i]
  exact Finset.sum_congr rfl fun i _ => hlog i

/-- Each of the three sector integrals is finite (`IntegrableOn`) (`paper.tex` Section 3). -/
theorem sectorIntegral_integrable (i : Fin 3) :
    IntegrableOn (sectorIntegrand i) (sectorDomain i) volume := by
  have hfin : ∫⁻ x in posOrthant 15, ENNReal.ofReal (1 / (symanzikG x) ^ 2) ≠ ⊤ := by
    have hnn : 0 ≤ᵐ[volume.restrict (posOrthant 15)] fun x => 1 / (symanzikG x) ^ 2 :=
      (ae_restrict_iff' (isOpen_posOrthant 15).measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx => by
          have := symanzikG_pos hx; positivity)
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp P837_integrable.hasFiniteIntegral).ne
  have hsum_fin : ∑ j : Fin 3, ∫⁻ p in sectorDomain j,
      ENNReal.ofReal (sectorIntegrand j p) ≠ ⊤ := by
    rwa [← lintegral_eq_sum_three_sectors]
  have hi_fin : ∫⁻ p in sectorDomain i, ENNReal.ofReal (sectorIntegrand i p) < ⊤ :=
    lt_of_le_of_lt
      (Finset.single_le_sum
        (f := fun j : Fin 3 => ∫⁻ p in sectorDomain j, ENNReal.ofReal (sectorIntegrand j p))
        (fun _ _ => zero_le) (Finset.mem_univ i))
      hsum_fin.lt_top
  refine ⟨(continuousOn_sectorIntegrand i).aestronglyMeasurable (measurableSet_sectorDomain i), ?_⟩
  have hnn : 0 ≤ᵐ[volume.restrict (sectorDomain i)] sectorIntegrand i :=
    (ae_restrict_iff' (measurableSet_sectorDomain i)).mpr
      (Filter.Eventually.of_forall fun p hp => by
        unfold sectorIntegrand
        have h1 := f0ξ_pos hp.1; have h2 := fVecξ_pos hp.1 i; have h3 := lt_trans one_pos hp.2.1
        positivity)
  exact (hasFiniteIntegral_iff_ofReal hnn).mpr hi_fin

/-- **Exact three-sector integral decomposition (`paper.tex` Eq. `eq:sum`)**:
`P_{8,37} = ∑_{i=2}^4 ∫_{𝒟ᵢ} dτ d¹²ξ / (f₀ fᵢ τ)`. -/
theorem P837_eq_sum_three_sectors :
    P837 = ∑ i : Fin 3, sectorIntegral i := by
  have hnn_G : 0 ≤ᵐ[volume.restrict (posOrthant 15)] fun x => 1 / (symanzikG x) ^ 2 :=
    (ae_restrict_iff' (isOpen_posOrthant 15).measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => by have := symanzikG_pos hx; positivity)
  have hnn_i : ∀ i : Fin 3, 0 ≤ᵐ[volume.restrict (sectorDomain i)] sectorIntegrand i :=
    fun i => (ae_restrict_iff' (measurableSet_sectorDomain i)).mpr
      (Filter.Eventually.of_forall fun p hp => by
        unfold sectorIntegrand
        have h1 := f0ξ_pos hp.1; have h2 := fVecξ_pos hp.1 i; have h3 := lt_trans one_pos hp.2.1
        positivity)
  have hlin := lintegral_eq_sum_three_sectors
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal P837_integrable hnn_G] at hlin
  have hrhs : ∑ i : Fin 3, ∫⁻ p in sectorDomain i, ENNReal.ofReal (sectorIntegrand i p) =
      ENNReal.ofReal (∑ i : Fin 3, sectorIntegral i) := by
    unfold sectorIntegral
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
      MeasureTheory.integral_nonneg_of_ae (hnn_i i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (sectorIntegral_integrable i) (hnn_i i)).symm
  rw [hrhs] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff
    (MeasureTheory.integral_nonneg_of_ae hnn_G)
    (Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg_of_ae (hnn_i i))).mp hlin

/-- Each of the three sector integrals is strictly positive (`paper.tex` Section 3). -/
theorem sectorIntegral_pos (i : Fin 3) : 0 < sectorIntegral i := by
  have hnn_i : 0 ≤ᵐ[volume.restrict (sectorDomain i)] sectorIntegrand i :=
    (ae_restrict_iff' (measurableSet_sectorDomain i)).mpr
      (Filter.Eventually.of_forall fun p hp => by
        unfold sectorIntegrand
        have h1 := f0ξ_pos hp.1; have h2 := fVecξ_pos hp.1 i; have h3 := lt_trans one_pos hp.2.1
        positivity)
  have hpos_lint : 0 < ∫⁻ p in sectorDomain i, ENNReal.ofReal (sectorIntegrand i p) := by
    have hopen : IsOpen (sectorDomain i) := by
      have hR_cont : ContinuousOn (sectorBoundξ i) (posOrthant 12) :=
        continuousOn_const.add (((continuous_fVecξ i).continuousOn.pow 2).div
          (continuous_f0ξ.continuousOn.mul continuous_qξ.continuousOn) fun ξ hξ =>
            mul_ne_zero (f0ξ_pos hξ).ne' (qξ_pos hξ).ne')
      rw [Metric.isOpen_iff]
      intro p hp
      have h1 : ∀ᶠ q : ℝ × (Fin 12 → ℝ) in nhds p, q.2 ∈ posOrthant 12 :=
        ((isOpen_posOrthant 12).preimage continuous_snd).mem_nhds hp.1
      have h2 : ∀ᶠ q : ℝ × (Fin 12 → ℝ) in nhds p, 1 < q.1 :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hp.2.1
      have hR_nhds : ContinuousAt (fun q : ℝ × (Fin 12 → ℝ) => sectorBoundξ i q.2) p :=
        (hR_cont.continuousAt ((isOpen_posOrthant 12).mem_nhds hp.1)).comp continuous_snd.continuousAt
      have h3 : ∀ᶠ q : ℝ × (Fin 12 → ℝ) in nhds p, q.1 < sectorBoundξ i q.2 :=
        (continuous_fst.continuousAt.eventually_lt hR_nhds hp.2.2)
      exact Metric.eventually_nhds_iff.mp
        (((h1.and h2).and h3).mono fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
    let ξ₀ : Fin 12 → ℝ := fun _ => 1
    have hξ₀ : ξ₀ ∈ posOrthant 12 := fun _ => one_pos
    have hR₀ := one_lt_sectorBoundξ hξ₀ i
    let p₀ : ℝ × (Fin 12 → ℝ) := ((1 + sectorBoundξ i ξ₀) / 2, ξ₀)
    have hp₀ : p₀ ∈ sectorDomain i := ⟨hξ₀, by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩
    have hval_pos : 0 < sectorIntegrand i p₀ := by
      unfold sectorIntegrand
      have h1 := f0ξ_pos hξ₀; have h2 := fVecξ_pos hξ₀ i; have h3 : 0 < p₀.1 := by dsimp [p₀]; linarith
      positivity
    have hsub_nhds : ∀ᶠ q in nhds p₀,
        q ∈ sectorDomain i ∧ sectorIntegrand i p₀ / 2 < sectorIntegrand i q := by
      have hca := (continuousOn_sectorIntegrand i).continuousAt (hopen.mem_nhds hp₀)
      exact Filter.Eventually.and (hopen.mem_nhds hp₀)
        (hca.eventually (isOpen_Ioi.mem_nhds (half_lt_self hval_pos)))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hsub_nhds
    have hball_pos : 0 < volume (Metric.ball p₀ δ) := Metric.measure_ball_pos volume p₀ hδ
    have hle : ENNReal.ofReal (sectorIntegrand i p₀ / 2) * volume (Metric.ball p₀ δ) ≤
        ∫⁻ p in sectorDomain i, ENNReal.ofReal (sectorIntegrand i p) := by
      calc ENNReal.ofReal (sectorIntegrand i p₀ / 2) * volume (Metric.ball p₀ δ)
          = ∫⁻ _ in Metric.ball p₀ δ, ENNReal.ofReal (sectorIntegrand i p₀ / 2) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ p in Metric.ball p₀ δ, ENNReal.ofReal (sectorIntegrand i p) := by
              refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun q hq => ?_
              exact ENNReal.ofReal_le_ofReal (hδ_sub hq).2.le
        _ ≤ ∫⁻ p in sectorDomain i, ENNReal.ofReal (sectorIntegrand i p) :=
              MeasureTheory.lintegral_mono_set (fun q hq => (hδ_sub hq).1)
    exact lt_of_lt_of_le (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (by linarith)).ne' hball_pos.ne') hle
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (sectorIntegral_integrable i) hnn_i] at hpos_lint
  exact ENNReal.ofReal_pos.mp hpos_lint

end P837Formal.NormalForm
