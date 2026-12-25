import P837Formal.NormalFormHelpers
import P837Formal.NormalFormJac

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

/-! ## Compact accessors for the `N₀` coordinates on `Fin 13 → ℝ` -/

noncomputable abbrev n0L (v : Fin 13 → ℝ) : ℝ := polyL (v 11) (v 12)
noncomputable abbrev n0d (v : Fin 13 → ℝ) : ℝ := 1 / v 9 + 1 / n0L v
noncomputable abbrev n0e (v : Fin 13 → ℝ) : ℝ := 1 / v 10
noncomputable abbrev n0g (v : Fin 13 → ℝ) : ℝ := 1 / v 8 + v 12 / n0L v
noncomputable abbrev n0k (v : Fin 13 → ℝ) : ℝ := v 11 / n0L v
noncomputable abbrev n0S (v : Fin 13 → ℝ) : ℝ := n0d v + n0e v + n0g v
noncomputable abbrev n0T (v : Fin 13 → ℝ) : ℝ := n0e v + (1 + v 12) / n0L v
noncomputable abbrev n0M (v : Fin 13 → ℝ) : ℝ := v 8 * v 9 * v 10 * n0L v * n0S v
noncomputable abbrev n0A0 (v : Fin 13 → ℝ) : ℝ := n0d v + n0k v - (n0d v) ^ 2 / n0S v
noncomputable abbrev n0B0 (v : Fin 13 → ℝ) : ℝ := n0g v + n0k v - (n0g v) ^ 2 / n0S v
noncomputable abbrev n0C0 (v : Fin 13 → ℝ) : ℝ := n0k v + n0d v * n0g v / n0S v
noncomputable abbrev n0j1 (v : Fin 13 → ℝ) : ℝ := 1 / n0L v - n0d v * n0T v / n0S v
noncomputable abbrev n0j2 (v : Fin 13 → ℝ) : ℝ := v 12 / n0L v - n0g v * n0T v / n0S v
abbrev n0H (v : Fin 13 → ℝ) : ℝ := polyH (v 8) (v 9) (v 10) (v 11) (v 12)
abbrev n0I (v : Fin 13 → ℝ) : ℝ := polyI (v 8) (v 9) (v 10) (v 11) (v 12)
abbrev n0D4 (v : Fin 13 → ℝ) : ℝ := polyD4 (v 9) (v 10) (v 11) (v 12)

noncomputable abbrev n0U (v : Fin 13 → ℝ) : ℝ := triU (v 4) (v 5) (v 6)
noncomputable abbrev n0α (v : Fin 13 → ℝ) : ℝ := v 6 / n0U v
noncomputable abbrev n0β (v : Fin 13 → ℝ) : ℝ := v 5 / n0U v + 1 / v 7
noncomputable abbrev n0γ (v : Fin 13 → ℝ) : ℝ := v 4 / n0U v
noncomputable abbrev n0A (v : Fin 13 → ℝ) : ℝ := n0A0 v + n0α v + n0γ v
noncomputable abbrev n0B (v : Fin 13 → ℝ) : ℝ := n0B0 v + n0β v + n0γ v
noncomputable abbrev n0C (v : Fin 13 → ℝ) : ℝ := n0C0 v + n0γ v
noncomputable abbrev n0Z (v : Fin 13 → ℝ) : ℝ := n0A v * n0B v - (n0C v) ^ 2
noncomputable abbrev n0Rres (v : Fin 13 → ℝ) : ℝ := n0B v / n0Z v
noncomputable abbrev n0η (v : Fin 13 → ℝ) : ℝ := (n0d v * n0B v + n0g v * n0C v) / (n0S v * n0Z v)
noncomputable abbrev n0ΔV (v : Fin 13 → ℝ) : ℝ := (n0B v * n0j1 v + n0C v * n0j2 v) / n0Z v
noncomputable abbrev n0VE (v : Fin 13 → ℝ) : ℝ :=
  (n0T v - n0d v * n0ΔV v - n0g v * ((n0C v * n0j1 v + n0A v * n0j2 v) / n0Z v)) / n0S v

noncomputable def fVec13 (v : Fin 13 → ℝ) : Fin 3 → ℝ :=
  ![f2 (extend13 v), f3 (extend13 v), f4 (extend13 v)]

noncomputable def sectorR' (i : Fin 3) (u w : ℝ) : ℝ :=
  match i with
  | 0 => u / (u + w)
  | 1 => (u + w) / w
  | 2 => u / w

/-! ## Positivity on `(0, ∞)^12` and the 4 exceptional hypersurfaces -/

def sectorDomain13 (i : Fin 3) : Set (Fin 13 → ℝ) :=
  flat13Equiv '' sectorDomain i

def sectorGoodDomain13 (i : Fin 3) : Set (Fin 13 → ℝ) :=
  {v ∈ sectorDomain13 i |
    n0H v ≠ 0 ∧
    n0A0 v * n0j2 v + n0C v * n0j1 v ≠ 0 ∧
    n0B v * n0j1 v + n0C v * n0j2 v ≠ 0 ∧
    n0A0 v * n0B v - (n0C v) ^ 2 ≠ 0}

lemma tail_pos_of_mem_sectorDomain13 {i : Fin 3} {v : Fin 13 → ℝ} (hv : v ∈ sectorDomain13 i) :
    ∀ j : Fin 12, 0 < v j.succ := by
  obtain ⟨q, hq, rfl⟩ := hv
  intro j
  rw [flat13Equiv_apply, Fin.cons_succ]
  exact hq.1 j

lemma tau_gt_one_of_mem_sectorDomain13 {i : Fin 3} {v : Fin 13 → ℝ} (hv : v ∈ sectorDomain13 i) :
    1 < v 0 := by
  obtain ⟨q, hq, rfl⟩ := hv
  rw [flat13Equiv_apply, Fin.cons_zero]
  exact hq.2.1

lemma tau_lt_bound_of_mem_sectorDomain13 {i : Fin 3} {v : Fin 13 → ℝ} (hv : v ∈ sectorDomain13 i) :
    v 0 < sectorBoundξ i (Fin.tail v) := by
  obtain ⟨q, hq, rfl⟩ := hv
  rw [flat13Equiv_apply, Fin.cons_zero, Fin.tail_cons]
  exact hq.2.2

lemma isOpen_sectorDomain13 (i : Fin 3) : IsOpen (sectorDomain13 i) := by
  have heq : sectorDomain13 i = {v : Fin 13 → ℝ |
      (∀ j : Fin 12, 0 < v j.succ) ∧ 1 < v 0 ∧ v 0 < sectorBoundξ i (Fin.tail v)} := by
    ext v
    constructor
    · intro hv
      exact ⟨tail_pos_of_mem_sectorDomain13 hv, tau_gt_one_of_mem_sectorDomain13 hv,
        tau_lt_bound_of_mem_sectorDomain13 hv⟩
    · rintro ⟨hξ, h1, h2⟩
      exact ⟨(v 0, Fin.tail v), ⟨hξ, h1, h2⟩, by
        rw [flat13Equiv_apply]; exact Fin.cons_self_tail v⟩
  rw [heq]
  have hcont_tail : Continuous (Fin.tail : (Fin 13 → ℝ) → (Fin 12 → ℝ)) :=
    continuous_pi fun j => continuous_apply j.succ
  have hopen_pos : IsOpen {v : Fin 13 → ℝ | ∀ j : Fin 12, 0 < v j.succ} := by
    have : {v : Fin 13 → ℝ | ∀ j : Fin 12, 0 < v j.succ} =
        ⋂ j : Fin 12, (fun v : Fin 13 → ℝ => v j.succ) ⁻¹' Ioi 0 := by ext v; simp
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j.succ)
  have hR_cont : ContinuousOn (fun v : Fin 13 → ℝ => sectorBoundξ i (Fin.tail v))
      {v : Fin 13 → ℝ | ∀ j : Fin 12, 0 < v j.succ} := by
    unfold sectorBoundξ
    refine continuousOn_const.add (((continuous_fVecξ i).comp hcont_tail).continuousOn.pow 2 |>.div
      ((continuous_f0ξ.comp hcont_tail).continuousOn.mul (continuous_qξ.comp hcont_tail).continuousOn)
      fun v hv => mul_ne_zero (f0ξ_pos hv).ne' (qξ_pos hv).ne')
  rw [Metric.isOpen_iff]
  rintro v ⟨hξ, h1, h2⟩
  have ha := hopen_pos.mem_nhds hξ
  have hb := (isOpen_lt (continuous_const : Continuous fun _ : Fin 13 → ℝ => (1 : ℝ))
    (continuous_apply 0)).mem_nhds (show (1 : ℝ) < v 0 from h1)
  have hca := hR_cont.continuousAt ha
  have hc := (continuous_apply 0).continuousAt.eventually_lt hca h2
  exact Metric.eventually_nhds_iff.mp (by filter_upwards [ha, hb, hc] with w hwa hwb hwc; exact ⟨hwa, hwb, hwc⟩)

lemma n0_pos_facts {v : Fin 13 → ℝ} (hv : ∀ j : Fin 12, 0 < v j.succ) :
    0 < n0U v ∧ 0 < n0L v ∧ 0 < n0S v ∧ 0 < n0M v ∧ 0 < n0A0 v ∧ 0 < n0B0 v ∧
    0 < n0C0 v ∧ 0 < n0A v ∧ 0 < n0B v ∧ 0 < n0C v ∧ 0 < n0Z v ∧ 0 < n0η v ∧
    0 < n0I v ∧ 0 < n0D4 v ∧ 0 < polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) ∧
    0 < polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ∧ 0 < n0α v + n0γ v ∧
    0 < 1 + v 12 := by
  have h4 := hv 3; have h5 := hv 4; have h6 := hv 5; have h7 := hv 6
  have h8 := hv 7; have h9 := hv 8; have h10 := hv 9; have h11 := hv 10; have h12 := hv 11
  change 0 < v 4 at h4; change 0 < v 5 at h5; change 0 < v 6 at h6; change 0 < v 7 at h7
  change 0 < v 8 at h8; change 0 < v 9 at h9; change 0 < v 10 at h10
  change 0 < v 11 at h11; change 0 < v 12 at h12
  have hU : 0 < n0U v := by dsimp [n0U, triU]; positivity
  have hL : 0 < n0L v := by dsimp [n0L, polyL]; positivity
  have hd : 0 < n0d v := by dsimp [n0d]; positivity
  have he : 0 < n0e v := by dsimp [n0e]; positivity
  have hg : 0 < n0g v := by dsimp [n0g]; positivity
  have hk : 0 < n0k v := by dsimp [n0k]; positivity
  have hS : 0 < n0S v := by dsimp [n0S]; linarith
  have hM : 0 < n0M v := by dsimp [n0M]; positivity
  have hHI := eq_HI (v 8) (v 9) (v 10) (v 11) (v 12) h8.ne' h9.ne' h10.ne' hL.ne' hS.ne'
  have hI : 0 < n0I v := by dsimp [n0I, polyI]; positivity
  have hA0 : 0 < n0A0 v := by
    have : n0M v * n0A0 v = n0I v := hHI.2
    exact pos_of_mul_pos_right (this ▸ hI) hM.le
  have hB0 : 0 < n0B0 v := by
    have hSA : n0S v * n0B0 v = n0g v * (n0d v + n0e v) + n0k v * n0S v := by
      dsimp [n0B0, n0S]; field_simp [hS.ne']; ring
    exact pos_of_mul_pos_right (hSA ▸ by positivity) hS.le
  have hC0 : 0 < n0C0 v := by dsimp [n0C0]; positivity
  have hα : 0 < n0α v := by dsimp [n0α]; positivity
  have hβ : 0 < n0β v := by dsimp [n0β]; positivity
  have hγ : 0 < n0γ v := by dsimp [n0γ]; positivity
  have hA : 0 < n0A v := by dsimp [n0A]; linarith
  have hB : 0 < n0B v := by dsimp [n0B]; linarith
  have hC : 0 < n0C v := by dsimp [n0C]; linarith
  have hphi := (network_N0_source (extend13_pos hv) (extend13_fifteen v)).1
  simp only [extend13_six, extend13_seven, extend13_eight, extend13_nine, extend13_ten,
    extend13_eleven, extend13_twelve, extend13_thirteen, extend13_fourteen] at hphi
  have hphi_pos : 0 < phiN0 (extend13 v) :=
    forestPoly_pos_of_conn N0Simple N0Simple_connected ⟨0, by simp⟩ _ (pullN0_pos (extend13_pos hv))
  have hZ : 0 < n0Z v := by
    have : n0U v * v 7 * n0M v * n0Z v = phiN0 (extend13 v) := hphi.symm
    exact pos_of_mul_pos_right (this ▸ hphi_pos) (by positivity)
  have hη : 0 < n0η v := by dsimp [n0η]; positivity
  have hD4 : 0 < n0D4 v := by dsimp [n0D4, polyD4]; positivity
  have hPstar : 0 < polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) := by dsimp [polyPstar]; positivity
  have hE1 : 0 < polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) := by dsimp [polyE1, polyL]; positivity
  exact ⟨hU, hL, hS, hM, hA0, hB0, hC0, hA, hB, hC, hZ, hη, hI, hD4, hPstar, hE1, by linarith, by linarith⟩

lemma n0_continuousOn {v : Fin 13 → ℝ} (hv : ∀ j : Fin 12, 0 < v j.succ) :
    ContinuousAt n0L v ∧ ContinuousAt n0d v ∧ ContinuousAt n0e v ∧ ContinuousAt n0g v ∧
    ContinuousAt n0k v ∧ ContinuousAt n0S v ∧ ContinuousAt n0T v ∧ ContinuousAt n0M v ∧
    ContinuousAt n0A0 v ∧ ContinuousAt n0B0 v ∧ ContinuousAt n0C0 v ∧
    ContinuousAt n0j1 v ∧ ContinuousAt n0j2 v ∧ ContinuousAt n0H v ∧ ContinuousAt n0I v ∧
    ContinuousAt n0U v ∧ ContinuousAt n0A v ∧ ContinuousAt n0B v ∧ ContinuousAt n0C v ∧
    ContinuousAt n0Z v ∧ ContinuousAt n0η v ∧ ContinuousAt n0Rres v ∧
    ContinuousAt n0ΔV v ∧ ContinuousAt n0VE v := by
  have h4 := hv 3; have h5 := hv 4; have h6 := hv 5; have h7 := hv 6
  have h8 := hv 7; have h9 := hv 8; have h10 := hv 9; have h11 := hv 10; have h12 := hv 11
  change 0 < v 4 at h4; change 0 < v 5 at h5; change 0 < v 6 at h6; change 0 < v 7 at h7
  change 0 < v 8 at h8; change 0 < v 9 at h9; change 0 < v 10 at h10
  change 0 < v 11 at h11; change 0 < v 12 at h12
  have ⟨hU, hL, hS, _, _, _, _, _, _, _, hZ, _, _, _, _, _, _, _⟩ := n0_pos_facts hv
  have cp : ∀ k : Fin 13, ContinuousAt (fun q : Fin 13 → ℝ => q k) v := fun k =>
    (continuous_apply k).continuousAt
  have cL : ContinuousAt n0L v := by unfold n0L polyL; fun_prop
  have cd : ContinuousAt n0d v := (continuousAt_const.div (cp 9) h9.ne').add
    (continuousAt_const.div cL hL.ne')
  have ce : ContinuousAt n0e v := continuousAt_const.div (cp 10) h10.ne'
  have cg : ContinuousAt n0g v := (continuousAt_const.div (cp 8) h8.ne').add
    ((cp 12).div cL hL.ne')
  have ck : ContinuousAt n0k v := (cp 11).div cL hL.ne'
  have cS : ContinuousAt n0S v := (cd.add ce).add cg
  have cT : ContinuousAt n0T v := ce.add ((continuousAt_const.add (cp 12)).div cL hL.ne')
  have cM : ContinuousAt n0M v := ((((cp 8).mul (cp 9)).mul (cp 10)).mul cL).mul cS
  have cA0 : ContinuousAt n0A0 v := (cd.add ck).sub ((cd.pow 2).div cS hS.ne')
  have cB0 : ContinuousAt n0B0 v := (cg.add ck).sub ((cg.pow 2).div cS hS.ne')
  have cC0 : ContinuousAt n0C0 v := ck.add ((cd.mul cg).div cS hS.ne')
  have cj1 : ContinuousAt n0j1 v := (continuousAt_const.div cL hL.ne').sub ((cd.mul cT).div cS hS.ne')
  have cj2 : ContinuousAt n0j2 v := ((cp 12).div cL hL.ne').sub ((cg.mul cT).div cS hS.ne')
  have cH : ContinuousAt n0H v := by unfold n0H polyH polyL; fun_prop
  have cI : ContinuousAt n0I v := by unfold n0I polyI polyL; fun_prop
  have cU : ContinuousAt n0U v := by unfold n0U triU; fun_prop
  have cα : ContinuousAt n0α v := (cp 6).div cU hU.ne'
  have cβ : ContinuousAt n0β v := ((cp 5).div cU hU.ne').add
    (continuousAt_const.div (cp 7) h7.ne')
  have cγ : ContinuousAt n0γ v := (cp 4).div cU hU.ne'
  have cA : ContinuousAt n0A v := (cA0.add cα).add cγ
  have cB : ContinuousAt n0B v := (cB0.add cβ).add cγ
  have cC : ContinuousAt n0C v := cC0.add cγ
  have cZ : ContinuousAt n0Z v := (cA.mul cB).sub (cC.pow 2)
  have cη : ContinuousAt n0η v := ((cd.mul cB).add (cg.mul cC)).div (cS.mul cZ) (mul_ne_zero hS.ne' hZ.ne')
  have cR : ContinuousAt n0Rres v := cB.div cZ hZ.ne'
  have cΔ : ContinuousAt n0ΔV v := ((cB.mul cj1).add (cC.mul cj2)).div cZ hZ.ne'
  have cVE : ContinuousAt n0VE v :=
    ((cT.sub (cd.mul cΔ)).sub (cg.mul (((cC.mul cj1).add (cA.mul cj2)).div cZ hZ.ne'))).div cS hS.ne'
  exact ⟨cL, cd, ce, cg, ck, cS, cT, cM, cA0, cB0, cC0, cj1, cj2, cH, cI, cU, cA, cB, cC, cZ, cη, cR, cΔ, cVE⟩

lemma isOpen_sectorGoodDomain13 (i : Fin 3) : IsOpen (sectorGoodDomain13 i) := by
  rw [Metric.isOpen_iff]
  intro v hv
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have ⟨_, _, _, _, _, _, _, _, cA0, _, _, cj1, cj2, cH, _, _, _, cB, cC, _, _, _, _, _⟩ := n0_continuousOn hξ
  have h1 : ∀ᶠ w in nhds v, w ∈ sectorDomain13 i := (isOpen_sectorDomain13 i).mem_nhds hv.1
  have h2 : ∀ᶠ w in nhds v, n0H w ≠ 0 := cH.eventually_ne hv.2.1
  have h3 : ∀ᶠ w in nhds v, n0A0 w * n0j2 w + n0C w * n0j1 w ≠ 0 :=
    ((cA0.mul cj2).add (cC.mul cj1)).eventually_ne hv.2.2.1
  have h4 : ∀ᶠ w in nhds v, n0B w * n0j1 w + n0C w * n0j2 w ≠ 0 :=
    ((cB.mul cj1).add (cC.mul cj2)).eventually_ne hv.2.2.2.1
  have h5 : ∀ᶠ w in nhds v, n0A0 w * n0B w - (n0C w) ^ 2 ≠ 0 :=
    ((cA0.mul cB).sub (cC.pow 2)).eventually_ne hv.2.2.2.2
  exact Metric.eventually_nhds_iff.mp
    (((((h1.and h2).and h3).and h4).and h5).mono fun w hw =>
      ⟨hw.1.1.1.1, hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2⟩)

theorem volume_sectorDomain13_diff_good (i : Fin 3) :
    volume (sectorDomain13 i \ sectorGoodDomain13 i) = 0 := by
  let D := sectorDomain13 i
  have hD_meas : MeasurableSet D := (isOpen_sectorDomain13 i).measurableSet
  have hcont_on : ∀ {f : (Fin 13 → ℝ) → ℝ}, (∀ v ∈ D, ContinuousAt f v) →
      MeasurableSet {v ∈ D | f v = 0} := fun {f} hf => by
    have : IsOpen {v ∈ D | f v ≠ 0} := by
      rw [Metric.isOpen_iff]
      rintro v ⟨hv, hne⟩
      exact Metric.eventually_nhds_iff.mp
        (Filter.inter_mem ((isOpen_sectorDomain13 i).mem_nhds hv) ((hf v hv).eventually_ne hne))
    have hdiff : {v ∈ D | f v = 0} = D \ {v ∈ D | f v ≠ 0} := by
      ext v; simp only [mem_ofPred_eq, mem_sdiff]; tauto
    rw [hdiff]; exact hD_meas.diff this.measurableSet
  let S1 := {v ∈ D | n0H v = 0}
  let S2 := {v ∈ D | n0H v ≠ 0 ∧ n0A0 v * n0j2 v + n0C v * n0j1 v = 0}
  let S3 := {v ∈ D | n0H v ≠ 0 ∧ n0B v * n0j1 v + n0C v * n0j2 v = 0}
  let S4 := {v ∈ D | n0A0 v * n0B v - (n0C v) ^ 2 = 0}
  have hS1_m : MeasurableSet S1 :=
    hcont_on fun v hv => (n0_continuousOn (tail_pos_of_mem_sectorDomain13 hv)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS2_m : MeasurableSet S2 := by
    have hH_op : IsOpen {v ∈ D | n0H v ≠ 0} := by
      rw [Metric.isOpen_iff]; rintro v ⟨hv, hne⟩
      exact Metric.eventually_nhds_iff.mp
        (Filter.inter_mem ((isOpen_sectorDomain13 i).mem_nhds hv)
          ((n0_continuousOn (tail_pos_of_mem_sectorDomain13 hv)).2.2.2.2.2.2.2.2.2.2.2.2.2.1.eventually_ne hne))
    have hZ2_m := hcont_on fun v hv =>
      let c := n0_continuousOn (tail_pos_of_mem_sectorDomain13 hv)
      (c.2.2.2.2.2.2.2.2.1.mul c.2.2.2.2.2.2.2.2.2.2.2.2.1).add
        (c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mul c.2.2.2.2.2.2.2.2.2.2.2.1)
    convert hH_op.measurableSet.inter hZ2_m using 1; ext v; simp [S2]
  have hS3_m : MeasurableSet S3 := by
    have hH_op : IsOpen {v ∈ D | n0H v ≠ 0} := by
      rw [Metric.isOpen_iff]; rintro v ⟨hv, hne⟩
      exact Metric.eventually_nhds_iff.mp
        (Filter.inter_mem ((isOpen_sectorDomain13 i).mem_nhds hv)
          ((n0_continuousOn (tail_pos_of_mem_sectorDomain13 hv)).2.2.2.2.2.2.2.2.2.2.2.2.2.1.eventually_ne hne))
    have hZ3_m := hcont_on fun v hv =>
      let c := n0_continuousOn (tail_pos_of_mem_sectorDomain13 hv)
      (c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mul c.2.2.2.2.2.2.2.2.2.2.2.1).add
        (c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mul c.2.2.2.2.2.2.2.2.2.2.2.2.1)
    convert hH_op.measurableSet.inter hZ3_m using 1; ext v; simp [S3]
  have hS4_m : MeasurableSet S4 := hcont_on fun v hv =>
    let c := n0_continuousOn (tail_pos_of_mem_sectorDomain13 hv)
    (c.2.2.2.2.2.2.2.2.1.mul c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).sub
      (c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.pow 2)
  have h1 : volume S1 = 0 := volume_eq_zero_of_affine_slice S1 8 hS1_m fun x t₁ ht₁ t₂ ht₂ => by
    have h10 : 0 < x 10 := by
      have := tail_pos_of_mem_sectorDomain13 ht₁.1 9; simpa [Function.update_of_ne] using this
    have h12 : 0 < x 12 := by
      have := tail_pos_of_mem_sectorDomain13 ht₁.1 11; simpa [Function.update_of_ne] using this
    have e1 : t₁ * x 10 * x 12 - x 9 * (x 10 + polyL (x 11) (x 12)) = 0 := by
      simpa [n0H, polyH, polyL, Function.update] using ht₁.2
    have e2 : t₂ * x 10 * x 12 - x 9 * (x 10 + polyL (x 11) (x 12)) = 0 := by
      simpa [n0H, polyH, polyL, Function.update] using ht₂.2
    have : (t₁ - t₂) * (x 10 * x 12) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right (mul_pos h10 h12).ne'
    linarith
  have h2 : volume S2 = 0 := volume_eq_zero_of_affine_slice S2 4 hS2_m fun x t₁ ht₁ t₂ ht₂ => by
    have hξ1 := tail_pos_of_mem_sectorDomain13 ht₁.1
    have hξ2 := tail_pos_of_mem_sectorDomain13 ht₂.1
    have ht1 : 0 < t₁ := by simpa using hξ1 3
    have ht2 : 0 < t₂ := by simpa using hξ2 3
    have h5 : 0 < x 5 := by simpa [Function.update_of_ne] using hξ1 4
    have h6 : 0 < x 6 := by simpa [Function.update_of_ne] using hξ1 5
    have h8 : 0 < x 8 := by simpa [Function.update_of_ne] using hξ1 7
    have h9 : 0 < x 9 := by simpa [Function.update_of_ne] using hξ1 8
    have h10 : 0 < x 10 := by simpa [Function.update_of_ne] using hξ1 9
    have h11 : 0 < x 11 := by simpa [Function.update_of_ne] using hξ1 10
    have h12 : 0 < x 12 := by simpa [Function.update_of_ne] using hξ1 11
    have hL_x : 0 < polyL (x 11) (x 12) := by dsimp [polyL]; positivity
    have hS_x : 0 < (1 / x 9 + 1 / polyL (x 11) (x 12)) + 1 / x 10 + (1 / x 8 + x 12 / polyL (x 11) (x 12)) := by
      positivity
    have hHI := eq_HI (x 8) (x 9) (x 10) (x 11) (x 12) h8.ne' h9.ne' h10.ne' hL_x.ne' hS_x.ne'
    have hH_ne : n0H x ≠ 0 := by simpa [n0H, polyH, polyL, Function.update_of_ne] using ht₁.2.1
    have hM_ne : n0M x ≠ 0 := by
      have := (n0_pos_facts hξ1).2.2.2.1
      simpa [n0M, n0S, n0d, n0e, n0g, n0L, Function.update_of_ne] using this.ne'
    have hA0_ne : n0A0 x ≠ 0 := by
      have := (n0_pos_facts hξ1).2.2.2.2.1
      simpa [n0A0, n0d, n0k, n0S, n0e, n0g, n0L, Function.update_of_ne] using this.ne'
    have hj2_ne : n0j2 x ≠ 0 := fun hz => hH_ne (by
      have hm : n0M x * n0j2 x = n0H x := hHI.1
      rw [hz, mul_zero] at hm; exact hm.symm)
    have hup : ∀ (t : ℝ),
        n0A0 (Function.update x 4 t) = n0A0 x ∧ n0C0 (Function.update x 4 t) = n0C0 x ∧
        n0j1 (Function.update x 4 t) = n0j1 x ∧ n0j2 (Function.update x 4 t) = n0j2 x ∧
        n0γ (Function.update x 4 t) = t / triU t (x 5) (x 6) := fun t => by
      simp only [n0A0, n0C0, n0j1, n0j2, n0T, n0d, n0e, n0g, n0k, n0S, n0L, n0γ, n0U,
        Function.update_self, Function.update_of_ne (by decide : (5 : Fin 13) ≠ 4),
        Function.update_of_ne (by decide : (6 : Fin 13) ≠ 4),
        Function.update_of_ne (by decide : (8 : Fin 13) ≠ 4),
        Function.update_of_ne (by decide : (9 : Fin 13) ≠ 4),
        Function.update_of_ne (by decide : (10 : Fin 13) ≠ 4),
        Function.update_of_ne (by decide : (11 : Fin 13) ≠ 4),
        Function.update_of_ne (by decide : (12 : Fin 13) ≠ 4)]
      repeat' constructor
    have e1 : n0A0 x * n0j2 x + (n0C0 x + t₁ / triU t₁ (x 5) (x 6)) * n0j1 x = 0 := by
      have h := ht₁.2.2; obtain ⟨ha, hc0, hj1, hj2, hγ⟩ := hup t₁
      rwa [ha, hj2, show n0C (Function.update x 4 t₁) = n0C0 x + t₁ / triU t₁ (x 5) (x 6) by
        change n0C0 _ + n0γ _ = _; rw [hc0, hγ], hj1] at h
    have e2 : n0A0 x * n0j2 x + (n0C0 x + t₂ / triU t₂ (x 5) (x 6)) * n0j1 x = 0 := by
      have h := ht₂.2.2; obtain ⟨ha, hc0, hj1, hj2, hγ⟩ := hup t₂
      rwa [ha, hj2, show n0C (Function.update x 4 t₂) = n0C0 x + t₂ / triU t₂ (x 5) (x 6) by
        change n0C0 _ + n0γ _ = _; rw [hc0, hγ], hj1] at h
    by_cases hj1 : n0j1 x = 0
    · rw [hj1, mul_zero, add_zero] at e1
      exact absurd e1 (mul_ne_zero hA0_ne hj2_ne)
    · have hsub : (t₁ / triU t₁ (x 5) (x 6) - t₂ / triU t₂ (x 5) (x 6)) * n0j1 x = 0 := by linarith
      have heq : t₁ / triU t₁ (x 5) (x 6) = t₂ / triU t₂ (x 5) (x 6) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hj1)
      have hU1 : triU t₁ (x 5) (x 6) ≠ 0 := by dsimp [triU]; positivity
      have hU2 : triU t₂ (x 5) (x 6) ≠ 0 := by dsimp [triU]; positivity
      rw [div_eq_div_iff hU1 hU2] at heq
      have hdiff : (t₁ - t₂) * (x 5 * x 6) = 0 := by dsimp [triU] at heq; linarith
      have := (mul_eq_zero.mp hdiff).resolve_right (mul_pos h5 h6).ne'
      linarith
  have h3 : volume S3 = 0 := volume_eq_zero_of_affine_slice S3 7 hS3_m fun x t₁ ht₁ t₂ ht₂ => by
    have hξ1 := tail_pos_of_mem_sectorDomain13 ht₁.1
    have hξ2 := tail_pos_of_mem_sectorDomain13 ht₂.1
    have ht1 : 0 < t₁ := by simpa using hξ1 6
    have ht2 : 0 < t₂ := by simpa using hξ2 6
    have h8 : 0 < x 8 := by simpa [Function.update_of_ne] using hξ1 7
    have h9 : 0 < x 9 := by simpa [Function.update_of_ne] using hξ1 8
    have h10 : 0 < x 10 := by simpa [Function.update_of_ne] using hξ1 9
    have h11 : 0 < x 11 := by simpa [Function.update_of_ne] using hξ1 10
    have h12 : 0 < x 12 := by simpa [Function.update_of_ne] using hξ1 11
    have hL_x : 0 < polyL (x 11) (x 12) := by dsimp [polyL]; positivity
    have hS_x : 0 < (1 / x 9 + 1 / polyL (x 11) (x 12)) + 1 / x 10 + (1 / x 8 + x 12 / polyL (x 11) (x 12)) := by
      positivity
    have hHI := eq_HI (x 8) (x 9) (x 10) (x 11) (x 12) h8.ne' h9.ne' h10.ne' hL_x.ne' hS_x.ne'
    have hH_ne : n0H x ≠ 0 := by simpa [n0H, polyH, polyL, Function.update_of_ne] using ht₁.2.1
    have hC_ne : n0C x ≠ 0 := by
      have := (n0_pos_facts hξ1).2.2.2.2.2.2.2.2.2.1
      simpa [n0C, n0C0, n0γ, n0U, n0d, n0e, n0g, n0k, n0S, n0L, Function.update_of_ne] using this.ne'
    have hj2_ne : n0j2 x ≠ 0 := fun hz => hH_ne (by
      have hm : n0M x * n0j2 x = n0H x := hHI.1
      rw [hz, mul_zero] at hm; exact hm.symm)
    let Bbase := n0B0 x + x 5 / n0U x + n0γ x
    have hup : ∀ (t : ℝ),
        n0B (Function.update x 7 t) = Bbase + 1 / t ∧
        n0C (Function.update x 7 t) = n0C x ∧
        n0j1 (Function.update x 7 t) = n0j1 x ∧
        n0j2 (Function.update x 7 t) = n0j2 x := fun t => by
      simp only [Bbase, n0B, n0β, n0C, n0C0, n0γ, n0U, n0B0, n0d, n0e, n0g, n0k, n0S, n0T, n0j1, n0j2, n0L,
        Function.update_self, Function.update_of_ne (by decide : (4 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (5 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (6 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (8 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (9 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (10 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (11 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (12 : Fin 13) ≠ 7)]
      refine ⟨by ring, ?_, ?_, ?_⟩ <;> trivial
    have e1 : (Bbase + 1 / t₁) * n0j1 x + n0C x * n0j2 x = 0 := by
      have h := ht₁.2.2; obtain ⟨hb, hc, hj1, hj2⟩ := hup t₁; rwa [hb, hc, hj1, hj2] at h
    have e2 : (Bbase + 1 / t₂) * n0j1 x + n0C x * n0j2 x = 0 := by
      have h := ht₂.2.2; obtain ⟨hb, hc, hj1, hj2⟩ := hup t₂; rwa [hb, hc, hj1, hj2] at h
    by_cases hj1 : n0j1 x = 0
    · rw [hj1, mul_zero, zero_add] at e1
      exact absurd e1 (mul_ne_zero hC_ne hj2_ne)
    · have hsub : (1 / t₁ - 1 / t₂) * n0j1 x = 0 := by linarith
      have heq : 1 / t₁ = 1 / t₂ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hj1)
      field_simp [ht1.ne', ht2.ne'] at heq; exact heq.symm
  have h4 : volume S4 = 0 := volume_eq_zero_of_affine_slice S4 7 hS4_m fun x t₁ ht₁ t₂ ht₂ => by
    have hξ1 := tail_pos_of_mem_sectorDomain13 ht₁.1
    have hξ2 := tail_pos_of_mem_sectorDomain13 ht₂.1
    have ht1 : 0 < t₁ := by simpa using hξ1 6
    have ht2 : 0 < t₂ := by simpa using hξ2 6
    have hA0_ne : n0A0 x ≠ 0 := by
      have := (n0_pos_facts hξ1).2.2.2.2.1
      simpa [n0A0, n0d, n0k, n0S, n0e, n0g, n0L, Function.update_of_ne] using this.ne'
    let Bbase := n0B0 x + x 5 / n0U x + n0γ x
    have hup : ∀ (t : ℝ),
        n0A0 (Function.update x 7 t) = n0A0 x ∧
        n0B (Function.update x 7 t) = Bbase + 1 / t ∧
        n0C (Function.update x 7 t) = n0C x := fun t => by
      simp only [Bbase, n0A0, n0B, n0β, n0C, n0C0, n0γ, n0U, n0B0, n0d, n0e, n0g, n0k, n0S, n0L,
        Function.update_self, Function.update_of_ne (by decide : (4 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (5 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (6 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (8 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (9 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (10 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (11 : Fin 13) ≠ 7),
        Function.update_of_ne (by decide : (12 : Fin 13) ≠ 7)]
      refine ⟨?_, by ring, ?_⟩ <;> trivial
    have e1 : n0A0 x * (Bbase + 1 / t₁) - (n0C x) ^ 2 = 0 := by
      have h := ht₁.2; obtain ⟨ha, hb, hc⟩ := hup t₁; rwa [ha, hb, hc] at h
    have e2 : n0A0 x * (Bbase + 1 / t₂) - (n0C x) ^ 2 = 0 := by
      have h := ht₂.2; obtain ⟨ha, hb, hc⟩ := hup t₂; rwa [ha, hb, hc] at h
    have hsub : n0A0 x * (1 / t₁ - 1 / t₂) = 0 := by linarith
    have heq : 1 / t₁ = 1 / t₂ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hA0_ne)
    field_simp [ht1.ne', ht2.ne'] at heq; exact heq.symm
  have hsub : D \ sectorGoodDomain13 i ⊆ S1 ∪ (S2 ∪ (S3 ∪ S4)) := by
    intro v ⟨hv, hng⟩
    by_cases c1 : n0H v = 0
    · exact Or.inl ⟨hv, c1⟩
    · by_cases c2 : n0A0 v * n0j2 v + n0C v * n0j1 v = 0
      · exact Or.inr (Or.inl ⟨hv, c1, c2⟩)
      · by_cases c3 : n0B v * n0j1 v + n0C v * n0j2 v = 0
        · exact Or.inr (Or.inr (Or.inl ⟨hv, c1, c3⟩))
        · by_cases c4 : n0A0 v * n0B v - (n0C v) ^ 2 = 0
          · exact Or.inr (Or.inr (Or.inr ⟨hv, c4⟩))
          · exact absurd ⟨hv, c1, c2, c3, c4⟩ hng
  exact measure_mono_null hsub (measure_union_null h1 (measure_union_null h2 (measure_union_null h3 h4)))

/-! ## Factored 16-step diffeomorphism `normalCoordMap i` and inverse `normalCoordInv i` -/

/-- Cyclic permutation `(4, 5, 6, 7) ↦ (7, 4, 5, 6)` sending `(α, β, γ, δ) ↦ (δ, α, β, γ)`. -/
def permRSTP : Equiv.Perm (Fin 13) :=
  { toFun := ![0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11, 12]
    invFun := ![0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11, 12]
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

/-- Permutation reordering `(…, a, b, ρ₁₀, c) ↦ (…, ρ₁₀, a, b, c)`. -/
def permABC : Equiv.Perm (Fin 13) :=
  { toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12]
    invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9, 12]
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

noncomputable def st1 (i : Fin 3) (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 1 (f0 (extend13 v) / fVec13 v i)

noncomputable def st2 (i : Fin 3) (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 2 (sectorR' i (uK (extend13 v)) (vK (extend13 v)))

noncomputable def st3 (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 3 (v 3 + n0η v)
noncomputable def st4p (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 7 (v 7)⁻¹
noncomputable def st4t (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update (Function.update (Function.update v 4 (v 6 / n0U v)) 5 (v 5 / n0U v)) 6 (v 4 / n0U v)
noncomputable def st4s (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 5 (v 5 + v 7)
def st4perm (v : Fin 13 → ℝ) : Fin 13 → ℝ := v ∘ permRSTP
noncomputable def st4K (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 4 (triK (v 5) (v 6) (v 7) (v 4))
noncomputable def st4b (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 5 (n0A0 v + v 5 + v 7)
noncomputable def st4c (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 6 (n0B0 v + v 6 + v 7)
noncomputable def st4d (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 7 (n0C0 v + v 7)
noncomputable def st5a (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 5 ((v 5 - n0A0 v) / (v 5 * v 6 - (v 7) ^ 2))
noncomputable def st5b (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 6 ((n0A0 v * v 6 - (v 7) ^ 2) / (v 6 * n0j1 v + v 7 * n0j2 v))
noncomputable def st5c (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 7 (v 7 / (n0A0 v * n0j2 v + v 7 * n0j1 v))
noncomputable def st6 (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 8 (n0H v / n0I v)
noncomputable def st7a (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 9 (v 9 / n0L v)
noncomputable def st7b (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 10 (v 10 / n0L v)
noncomputable def st8 (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 11 (n0L v / polyE1 (v 9) (v 10) (v 11) (v 12))
noncomputable def st9 (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update (Function.update (Function.update v 9 (1 + (1 + v 12) * v 10)) 10 (1 + v 9)) 12 (v 12)
def st10 (v : Fin 13 → ℝ) : Fin 13 → ℝ := v ∘ permABC

/-- The 13D rational normal-form coordinate map `(τ, x₁, ℓ, m, r, s, t, p, h, x, y, z, w) ↦
(ρ₁, …, ρ₁₀, a, b, c)` (`paper.tex` Prop. `prop:normal`). -/
noncomputable def normalCoordMap (i : Fin 3) (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  st10 (st9 (st8 (st7b (st7a (st6 (st5c (st5b (st5a (st4d (st4c (st4b
    (st4K (st4perm (st4s (st4t (st4p (st3 (st2 i (st1 i v)))))))))))))))))))

/-- Explicit rational inverse steps in reverse order. -/
def inv_st10 (y : Fin 13 → ℝ) : Fin 13 → ℝ := y ∘ permABC.symm
noncomputable def inv_st9 (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update (Function.update v 9 (v 10 - 1)) 10 ((v 9 - 1) / (1 + v 12))
noncomputable def inv_st8 (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  let X := v 9; let Y := v 10; let w := v 12; let ρ := v 11
  let e_c := Y ^ 2 * w * X + X * (1 + Y) * (X * Y * (w + 1) + X + Y)
  let e_d := Y ^ 2 * w * (1 + X) + X * (1 + Y) * (1 + X * Y * w + X + Y * w)
  Function.update v 11 ((e_d * ρ - w) / ((w + 1) - e_c * ρ))
noncomputable def inv_st7b (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 10 (v 10 * n0L v)
noncomputable def inv_st7a (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 9 (v 9 * n0L v)
noncomputable def inv_st6 (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  let x := v 9; let yE := v 10; let z := v 11; let w := v 12; let ρ := v 8
  let h_a := yE * w; let h_b := -(x * (yE + polyL z w))
  let h_c := polyL z w + x * yE + x * (z + 1) + yE * (z + w)
  let h_d := yE * (polyL z w + x * (z + 1))
  Function.update v 8 ((h_d * ρ - h_b) / (h_a - h_c * ρ))
noncomputable def inv_st5c (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 7 (v 7 * n0A0 v * n0j2 v / (1 - v 7 * n0j1 v))
noncomputable def inv_st5b (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 6 ((v 6 * v 7 * n0j2 v + (v 7) ^ 2) / (n0A0 v - v 6 * n0j1 v))
noncomputable def inv_st5a (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  Function.update v 5 ((n0A0 v - v 5 * (v 7) ^ 2) / (1 - v 5 * v 6))
noncomputable def inv_st4d (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 7 (v 7 - n0C0 v)
noncomputable def inv_st4c (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 6 (v 6 - n0B0 v - v 7)
noncomputable def inv_st4b (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 5 (v 5 - n0A0 v - v 7)
noncomputable def inv_st4K (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  let K := v 4; let α := v 5; let β := v 6; let γ := v 7
  Function.update v 4 ((α * β + α * γ + β * γ - K) / (α + γ))
def inv_st4perm (v : Fin 13 → ℝ) : Fin 13 → ℝ := v ∘ permRSTP.symm
noncomputable def inv_st4s (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 5 (v 5 - v 7)
noncomputable def inv_st4t (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  let α := v 4; let β := v 5; let γ := v 6
  let K := α * β + α * γ + β * γ
  Function.update (Function.update (Function.update v 4 (γ / K)) 5 (β / K)) 6 (α / K)
noncomputable def inv_st4p (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 7 (v 7)⁻¹
noncomputable def inv_st3 (v : Fin 13 → ℝ) : Fin 13 → ℝ := Function.update v 3 (v 3 - n0η v)
noncomputable def inv_st2 (i : Fin 3) (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  let ρ := v 2; let φ0 := phiN0 (extend13 v); let R := n0Rres v; let η := n0η v
  let VE := n0VE v; let ΔV := n0ΔV v; let m := v 3
  let a_u := φ0 * VE; let b_u := φ0 * ((m + R) * VE + (m + η) * ΔV)
  let a_p := φ0; let b_p := φ0 * (m + R)
  let l := match i with
    | 0 => (b_p * ρ - b_u) / (a_u - a_p * ρ)
    | 1 => ((b_p - b_u) * ρ - b_p) / (a_p - (a_p - a_u) * ρ)
    | 2 => ((b_p - b_u) * ρ - b_u) / (a_u - (a_p - a_u) * ρ)
  Function.update v 2 l
noncomputable def inv_st1 (i : Fin 3) (v : Fin 13 → ℝ) : Fin 13 → ℝ :=
  let ρ := v 1; let y := extend13 v
  let u := uK y; let w := vK y; let ψ := psiK y; let q := qK y; let c4 := f4Coeff y
  let x1 := match i with
    | 0 => (u + w) / (u * ρ - ψ)
    | 1 => (u + w) / (w * ρ - ψ)
    | 2 => (q * ρ - (u + w)) / (ψ - c4 * ρ)
  Function.update v 1 x1

/-- Explicit rational inverse of `normalCoordMap i`. -/
noncomputable def normalCoordInv (i : Fin 3) (y : Fin 13 → ℝ) : Fin 13 → ℝ :=
  inv_st1 i (inv_st2 i (inv_st3 (inv_st4p (inv_st4t (inv_st4s (inv_st4perm (inv_st4K
    (inv_st4b (inv_st4c (inv_st4d (inv_st5a (inv_st5b (inv_st5c (inv_st6
      (inv_st7a (inv_st7b (inv_st8 (inv_st9 (inv_st10 y)))))))))))))))))))

/-! ## Coordinate-preservation helpers (prevent `whnf` / kernel blowups) -/

lemma extend13_congr_K {a b : Fin 13 → ℝ} (h : ∀ j : Fin 13, 2 ≤ j.val → a j = b j) :
    ∀ k : Fin 16, 4 ≤ k.val → extend13 a k = extend13 b k := by
  intro k hk
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · show extend13 a 4 = extend13 b 4; rw [extend13_four, extend13_four]; exact h 2 (by decide)
  · show extend13 a 5 = extend13 b 5; rw [extend13_five, extend13_five]; exact h 3 (by decide)
  · show extend13 a 6 = extend13 b 6; rw [extend13_six, extend13_six]; exact h 4 (by decide)
  · show extend13 a 7 = extend13 b 7; rw [extend13_seven, extend13_seven]; exact h 5 (by decide)
  · show extend13 a 8 = extend13 b 8; rw [extend13_eight, extend13_eight]; exact h 6 (by decide)
  · show extend13 a 9 = extend13 b 9; rw [extend13_nine, extend13_nine]; exact h 7 (by decide)
  · show extend13 a 10 = extend13 b 10; rw [extend13_ten, extend13_ten]; exact h 8 (by decide)
  · show extend13 a 11 = extend13 b 11; rw [extend13_eleven, extend13_eleven]; exact h 9 (by decide)
  · show extend13 a 12 = extend13 b 12; rw [extend13_twelve, extend13_twelve]; exact h 10 (by decide)
  · show extend13 a 13 = extend13 b 13; rw [extend13_thirteen, extend13_thirteen]; exact h 11 (by decide)
  · show extend13 a 14 = extend13 b 14; rw [extend13_fourteen, extend13_fourteen]; exact h 12 (by decide)
  · show extend13 a 15 = extend13 b 15; rw [extend13_fifteen, extend13_fifteen]

lemma extend13_congr_N0 {a b : Fin 13 → ℝ} (h : ∀ j : Fin 13, 4 ≤ j.val → a j = b j) :
    ∀ k : Fin 16, 6 ≤ k.val → extend13 a k = extend13 b k := by
  intro k hk
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · show extend13 a 6 = extend13 b 6; rw [extend13_six, extend13_six]; exact h 4 (by decide)
  · show extend13 a 7 = extend13 b 7; rw [extend13_seven, extend13_seven]; exact h 5 (by decide)
  · show extend13 a 8 = extend13 b 8; rw [extend13_eight, extend13_eight]; exact h 6 (by decide)
  · show extend13 a 9 = extend13 b 9; rw [extend13_nine, extend13_nine]; exact h 7 (by decide)
  · show extend13 a 10 = extend13 b 10; rw [extend13_ten, extend13_ten]; exact h 8 (by decide)
  · show extend13 a 11 = extend13 b 11; rw [extend13_eleven, extend13_eleven]; exact h 9 (by decide)
  · show extend13 a 12 = extend13 b 12; rw [extend13_twelve, extend13_twelve]; exact h 10 (by decide)
  · show extend13 a 13 = extend13 b 13; rw [extend13_thirteen, extend13_thirteen]; exact h 11 (by decide)
  · show extend13 a 14 = extend13 b 14; rw [extend13_fourteen, extend13_fourteen]; exact h 12 (by decide)
  · show extend13 a 15 = extend13 b 15; rw [extend13_fifteen, extend13_fifteen]

lemma extend13_update_K (v : Fin 13 → ℝ) (m : Fin 13) (hm : m.val < 2) (t : ℝ) :
    ∀ k : Fin 16, 4 ≤ k.val → extend13 (Function.update v m t) k = extend13 v k :=
  extend13_congr_K fun j hj => Function.update_of_ne (by intro h; subst h; omega) t v

lemma extend13_update_N0 (v : Fin 13 → ℝ) (m : Fin 13) (hm : m.val < 4) (t : ℝ) :
    ∀ k : Fin 16, 6 ≤ k.val → extend13 (Function.update v m t) k = extend13 v k :=
  extend13_congr_N0 fun j hj => Function.update_of_ne (by intro h; subst h; omega) t v

lemma n0_tail_congr {a b : Fin 13 → ℝ} (h : ∀ k : Fin 13, 8 ≤ k.val → a k = b k) :
    n0L a = n0L b ∧ n0d a = n0d b ∧ n0e a = n0e b ∧ n0g a = n0g b ∧
    n0k a = n0k b ∧ n0S a = n0S b ∧ n0T a = n0T b ∧ n0M a = n0M b ∧
    n0A0 a = n0A0 b ∧ n0B0 a = n0B0 b ∧ n0C0 a = n0C0 b ∧
    n0j1 a = n0j1 b ∧ n0j2 a = n0j2 b ∧ n0H a = n0H b ∧ n0I a = n0I b ∧ n0D4 a = n0D4 b := by
  have h8 := h 8 (by decide); have h9 := h 9 (by decide); have h10 := h 10 (by decide)
  have h11 := h 11 (by decide); have h12 := h 12 (by decide)
  simp only [n0L, n0d, n0e, n0g, n0k, n0S, n0T, n0M, n0A0, n0B0, n0C0, n0j1, n0j2, n0H, n0I, n0D4,
    h8, h9, h10, h11, h12]
  repeat' constructor

lemma n0_full_congr {a b : Fin 13 → ℝ} (h : ∀ k : Fin 13, 4 ≤ k.val → a k = b k) :
    n0U a = n0U b ∧ n0α a = n0α b ∧ n0β a = n0β b ∧ n0γ a = n0γ b ∧
    n0A a = n0A b ∧ n0B a = n0B b ∧ n0C a = n0C b ∧ n0Z a = n0Z b ∧
    n0Rres a = n0Rres b ∧ n0η a = n0η b ∧ n0ΔV a = n0ΔV b ∧ n0VE a = n0VE b := by
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have ht := n0_tail_congr fun k hk => h k (by omega)
  have hU : n0U a = n0U b := by simp only [n0U, h4, h5, h6]
  have hα : n0α a = n0α b := by simp only [n0α, h6, hU]
  have hβ : n0β a = n0β b := by simp only [n0β, h5, h7, hU]
  have hγ : n0γ a = n0γ b := by simp only [n0γ, h4, hU]
  have hA : n0A a = n0A b := by simp only [n0A, ht.2.2.2.2.2.2.2.2.1, hα, hγ]
  have hB : n0B a = n0B b := by simp only [n0B, ht.2.2.2.2.2.2.2.2.2.1, hβ, hγ]
  have hC : n0C a = n0C b := by simp only [n0C, ht.2.2.2.2.2.2.2.2.2.2.1, hγ]
  have hZ : n0Z a = n0Z b := by simp only [n0Z, hA, hB, hC]
  have hR : n0Rres a = n0Rres b := by simp only [n0Rres, hB, hZ]
  have hη : n0η a = n0η b := by simp only [n0η, ht.2.1, ht.2.2.2.1, ht.2.2.2.2.2.1, hB, hC, hZ]
  have hΔ : n0ΔV a = n0ΔV b := by
    simp only [n0ΔV, hB, hC, ht.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ]
  have hVE : n0VE a = n0VE b := by
    simp only [n0VE, ht.2.2.2.2.2.2.1, ht.2.1, ht.2.2.2.1, ht.2.2.2.2.2.1,
      hA, hC, hZ, hΔ, ht.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact ⟨hU, hα, hβ, hγ, hA, hB, hC, hZ, hR, hη, hΔ, hVE⟩

end P837Formal.NormalFormIntegral
