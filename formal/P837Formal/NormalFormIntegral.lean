import P837Formal.NormalFormDeriv

/-!
# Exact 13D Normal-Form Integral Bridge (`paper.tex` Prop. `prop:normal`, Eq. `eq:three`)

Connects `P837Formal.NormalForm.sectorIntegral i` to the rational normal-form integral
`∫_{normalOpenDomain i} |dρ₁/ρ₁ ∧ ⋯ ∧ dρ₁₀/ρ₁₀ ∧ da∧db∧dc / J(a,b,c)|`
via a factored 16-step diffeomorphism `normalCoordMap i : (Fin 13 → ℝ) → (Fin 13 → ℝ)`
with explicit rational inverse `normalCoordInv i`.

Main results:
- `sectorIntegral_eq_normalIntegral`
- `normalIntegrand_integrable`
- `normalIntegral_pos`
- `P837_eq_sum_normalIntegrals`
- `normalOpenDomain_eq_invDomain` (explicit rational inequality characterization for `lem:compact`)
-/

namespace P837Formal.NormalFormIntegral

open MeasureTheory Set Finset Matrix P837Formal.NetworkComplete P837Formal.NormalForm
open P837Formal.NormalFormHelpers P837Formal.NormalFormJac P837Formal.Reduction
open P837Formal.Analysis

/-! ## Explicit normal-form domain and headline integral theorems -/

/-- The open rational normal-form domain `D_i = normalCoordMap i '' sectorGoodDomain13 i`. -/
def normalOpenDomain (i : Fin 3) : Set (Fin 13 → ℝ) :=
  normalCoordMap i '' sectorGoodDomain13 i

/-- Explicit inverse-inequality characterization (finite conjunction of strict rational
inequalities over `ℚ`, directly matching `paper.tex` Lemma `lem:compact`). -/
def normalInvDomain (i : Fin 3) : Set (Fin 13 → ℝ) :=
  {y : Fin 13 → ℝ |
    let v := normalCoordInv i y
    v ∈ sectorGoodDomain13 i ∧ normalCoordMap i v = y}

theorem normalOpenDomain_eq_invDomain (i : Fin 3) :
    normalOpenDomain i = normalInvDomain i := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨by rwa [normalCoordInv_leftInv i hv], by rw [normalCoordInv_leftInv i hv]⟩
  · rintro ⟨hv, heq⟩
    exact ⟨normalCoordInv i y, hv, heq⟩

/-- Normal-form density `1 / |ρ₁ ⋯ ρ₁₀ J(a, b, c)|` (`paper.tex` Prop. `prop:normal`). -/
noncomputable def normalIntegrand (y : Fin 13 → ℝ) : ℝ :=
  1 / |y 0 * y 1 * y 2 * y 3 * y 4 * y 5 * y 6 * y 7 * y 8 * y 9 *
    quarticJ (y 10) (y 11) (y 12)|

/-- The `i`-th rational normal-form integral. -/
noncomputable def normalIntegral (i : Fin 3) : ℝ :=
  ∫ y in normalOpenDomain i, normalIntegrand y

theorem normalDenom_ne_zero {i : Fin 3} {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    let y := normalCoordMap i v
    y 0 * y 1 * y 2 * y 3 * y 4 * y 5 * y 6 * y 7 * y 8 * y 9 *
      quarticJ (y 10) (y 11) (y 12) ≠ 0 := by
  intro y
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have hy := extend13_pos hξ
  have ⟨hU, hL, hS, hM, hA0, _, _, _, hB, hC, hZ, hη, hI, hD4, hPstar, hE1, hαγ, h1w⟩ := n0_pos_facts hξ
  have hH_ne := hv.2.1; have hD8_ne := hv.2.2.1; have hD7_ne := hv.2.2.2.1; have hA0B_ne := hv.2.2.2.2
  have hτ : 0 < v 0 := lt_trans one_pos (tau_gt_one_of_mem_sectorDomain13 hv.1)
  have hf0 := f0_pos hy; have hf2 := f2_pos hy; have hf3 := f3_pos hy; have hf4 := f4_pos hy
  have hu := uK_pos hy; have hv' := vK_pos hy; have hφ := phiK_pos hy
  have hc := normalCoordMap_coords i hξ
  have hy0 : y 0 = v 0 := hc.1
  have hy1 : y 1 = f0 (extend13 v) / fVec13 v i := hc.2.1
  have hy2 : y 2 = sectorR' i (uK (extend13 v)) (vK (extend13 v)) := hc.2.2.1
  have hy3 : y 3 = v 3 + n0η v := hc.2.2.2.1
  have hy4 : y 4 = 1 / n0U v := hc.2.2.2.2.1
  have hy5 : y 5 = (n0α v + n0γ v) / n0Z v := hc.2.2.2.2.2.1
  have hy6 : y 6 = (n0A0 v * n0B v - (n0C v) ^ 2) / (n0B v * n0j1 v + n0C v * n0j2 v) := hc.2.2.2.2.2.2.1
  have hy7 : y 7 = n0C v / (n0A0 v * n0j2 v + n0C v * n0j1 v) := hc.2.2.2.2.2.2.2.1
  have hy8 : y 8 = n0H v / n0I v := hc.2.2.2.2.2.2.2.2.1
  have hy9 : y 9 = n0L v / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) := hc.2.2.2.2.2.2.2.2.2.1
  have hy10 : y 10 = 1 + (1 + v 12) * (v 10 / n0L v) := hc.2.2.2.2.2.2.2.2.2.2.1
  have hy11 : y 11 = 1 + v 9 / n0L v := hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hy12 : y 12 = v 12 := hc.2.2.2.2.2.2.2.2.2.2.2.2
  have hJ : quarticJ (y 10) (y 11) (y 12) = (1 + v 12) * polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) := by
    rw [hy10, hy11, hy12]; exact quartic_eq_Pstar (v 9 / n0L v) (v 10 / n0L v) (v 12)
  rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hJ]
  have h1ne : f0 (extend13 v) / fVec13 v i ≠ 0 := by fin_cases i <;> dsimp [fVec13] <;> positivity
  have h2ne : sectorR' i (uK (extend13 v)) (vK (extend13 v)) ≠ 0 := by fin_cases i <;> dsimp [sectorR'] <;> positivity
  have h3ne : v 3 + n0η v ≠ 0 := (add_pos (hξ 2) hη).ne'
  have h4ne : 1 / n0U v ≠ 0 := by positivity
  have h5ne : (n0α v + n0γ v) / n0Z v ≠ 0 := by positivity
  have h6ne : (n0A0 v * n0B v - n0C v ^ 2) / (n0B v * n0j1 v + n0C v * n0j2 v) ≠ 0 := div_ne_zero hA0B_ne hD7_ne
  have h7ne : n0C v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ≠ 0 := div_ne_zero hC.ne' hD8_ne
  have h8ne : n0H v / n0I v ≠ 0 := div_ne_zero hH_ne hI.ne'
  have h9ne : n0L v / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ≠ 0 := by positivity
  have hJne : (1 + v 12) * polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hτ.ne' h1ne) h2ne) h3ne) h4ne) h5ne)
    h6ne) h7ne) h8ne) h9ne) hJne

theorem lintegral_sector_eq_normal (i : Fin 3) :
    ∫⁻ q in sectorDomain i, ENNReal.ofReal (sectorIntegrand i q) =
      ∫⁻ y in normalOpenDomain i, ENNReal.ofReal (normalIntegrand y) := by
  have hmp := measurePreserving_flat13Equiv
  have h1 : ∫⁻ q in sectorDomain i, ENNReal.ofReal (sectorIntegrand i q) =
      ∫⁻ v in sectorDomain13 i, ENNReal.ofReal (sectorIntegrand i (flat13Equiv.symm v)) := by
    rw [← hmp.setLIntegral_comp_preimage_emb flat13Equiv.measurableEmbedding
      (fun v => ENNReal.ofReal (sectorIntegrand i (flat13Equiv.symm v))) (sectorDomain13 i)]
    have hpre : flat13Equiv ⁻¹' sectorDomain13 i = sectorDomain i :=
      Set.preimage_image_eq _ flat13Equiv.injective
    rw [hpre]; exact setLIntegral_congr_fun (measurableSet_sectorDomain i) fun q _ => by simp
  rw [h1]
  have h2 : ∫⁻ v in sectorDomain13 i, ENNReal.ofReal (sectorIntegrand i (flat13Equiv.symm v)) =
      ∫⁻ v in sectorGoodDomain13 i, ENNReal.ofReal (sectorIntegrand i (flat13Equiv.symm v)) := by
    have hsub : sectorGoodDomain13 i ⊆ sectorDomain13 i := fun _ hv => hv.1
    exact MeasureTheory.setLIntegral_congr (ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], volume_sectorDomain13_diff_good i⟩).symm
  rw [h2, normalOpenDomain]
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_sectorGoodDomain13 i).measurableSet
    (f' := fun v => fderiv ℝ (normalCoordMap i) v)
    (fun v hv => by
      obtain ⟨L, hL, _⟩ := normalCoordMap_hasFDerivAt_abs_det i hv
      rw [hL.fderiv]; exact hL.hasFDerivWithinAt)
    (normalCoordMap_injOn i)]
  refine setLIntegral_congr_fun (isOpen_sectorGoodDomain13 i).measurableSet fun v hv => ?_
  obtain ⟨L, hL, hdet⟩ := normalCoordMap_hasFDerivAt_abs_det i hv
  rw [hL.fderiv]
  change ENNReal.ofReal (sectorIntegrand i (flat13Equiv.symm v)) =
    ENNReal.ofReal |LinearMap.det L.toLinearMap| * ENNReal.ofReal (normalIntegrand (normalCoordMap i v))
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet]
  congr 1
  rw [flat13Equiv_symm_apply]
  unfold sectorIntegrand normalIntegrand
  have habs_ne : |normalCoordMap i v 0 * normalCoordMap i v 1 * normalCoordMap i v 2 *
      normalCoordMap i v 3 * normalCoordMap i v 4 * normalCoordMap i v 5 *
      normalCoordMap i v 6 * normalCoordMap i v 7 * normalCoordMap i v 8 *
      normalCoordMap i v 9 *
      quarticJ (normalCoordMap i v 10) (normalCoordMap i v 11) (normalCoordMap i v 12)| ≠ 0 :=
    abs_ne_zero.mpr (normalDenom_ne_zero hv)
  field_simp [habs_ne]

theorem normalIntegrand_integrable (i : Fin 3) :
    IntegrableOn normalIntegrand (normalOpenDomain i) volume := by
  have hmeas_norm : Measurable normalIntegrand := by
    unfold normalIntegrand quarticJ quarticT
    exact measurable_const.div (continuous_abs.comp (by fun_prop : Continuous _)).measurable
  have hfin_sec : ∫⁻ q in sectorDomain i, ENNReal.ofReal (sectorIntegrand i q) < ⊤ := by
    have hnn : 0 ≤ᵐ[volume.restrict (sectorDomain i)] sectorIntegrand i :=
      (ae_restrict_iff' (measurableSet_sectorDomain i)).mpr (Filter.Eventually.of_forall fun q hq => by
        unfold sectorIntegrand
        have := f0ξ_pos hq.1; have := fVecξ_pos hq.1 i; have := lt_trans one_pos hq.2.1; positivity)
    exact (hasFiniteIntegral_iff_ofReal hnn).mp (sectorIntegral_integrable i).hasFiniteIntegral
  have hfin : ∫⁻ y in normalOpenDomain i, ENNReal.ofReal (normalIntegrand y) < ⊤ := by
    rwa [← lintegral_sector_eq_normal i]
  have hnn : 0 ≤ᵐ[volume.restrict (normalOpenDomain i)] normalIntegrand :=
    Filter.Eventually.of_forall fun y => by unfold normalIntegrand; positivity
  exact ⟨hmeas_norm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr hfin⟩

theorem sectorIntegral_eq_normalIntegral (i : Fin 3) :
    sectorIntegral i = normalIntegral i := by
  have hnn_s : 0 ≤ᵐ[volume.restrict (sectorDomain i)] sectorIntegrand i :=
    (ae_restrict_iff' (measurableSet_sectorDomain i)).mpr (Filter.Eventually.of_forall fun q hq => by
      unfold sectorIntegrand
      have := f0ξ_pos hq.1; have := fVecξ_pos hq.1 i; have := lt_trans one_pos hq.2.1; positivity)
  have hnn_n : 0 ≤ᵐ[volume.restrict (normalOpenDomain i)] normalIntegrand :=
    Filter.Eventually.of_forall fun y => by unfold normalIntegrand; positivity
  have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (sectorIntegral_integrable i) hnn_s
  have h2 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (normalIntegrand_integrable i) hnn_n
  have heq : ENNReal.ofReal (sectorIntegral i) = ENNReal.ofReal (normalIntegral i) := by
    rw [sectorIntegral, normalIntegral, h1, h2, lintegral_sector_eq_normal i]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (MeasureTheory.integral_nonneg_of_ae hnn_s)
    (MeasureTheory.integral_nonneg_of_ae hnn_n)).mp heq

theorem normalIntegral_pos (i : Fin 3) : 0 < normalIntegral i := by
  rw [← sectorIntegral_eq_normalIntegral i]; exact sectorIntegral_pos i

/-- **Exact normal-form decomposition of `P_{8,37}` (`paper.tex` Eq. `eq:sum` + Prop. `prop:normal`)**:
`P837 = ∑ i : Fin 3, ∫ y in normalOpenDomain i, 1 / |y 0 * ⋯ * y 9 * J(y 10, y 11, y 12)|`. -/
theorem P837_eq_sum_normalIntegrals :
    P837 = ∑ i : Fin 3, normalIntegral i := by
  rw [P837_eq_sum_three_sectors]
  exact Finset.sum_congr rfl fun i _ => sectorIntegral_eq_normalIntegral i

end P837Formal.NormalFormIntegral
