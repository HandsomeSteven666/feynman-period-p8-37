import P837Formal.NormalFormInv

/-!
# Factored 13D Fréchet Derivative and Jacobian Determinant of `normalCoordMap i`

Split out of `NormalFormIntegral.lean` into clean per-stage derivative lemmas, each with
explicit `(Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ)` types and zero giant `simp` blocks:
- `hasFDerivAt_st1_det`, `hasFDerivAt_st2_det`, `hasFDerivAt_st3_det`
- `hasFDerivAt_st4_chain_det`, `hasFDerivAt_st5_chain_det`, `hasFDerivAt_st6_10_chain_det`
- `normalCoordMap_hasFDerivAt_abs_det`
-/

namespace P837Formal.NormalFormIntegral

open Set Matrix P837Formal.NetworkComplete P837Formal.NormalForm
open P837Formal.NormalFormHelpers P837Formal.NormalFormJac P837Formal.Reduction

/-! ## Local update derivative and `N₀` differentiability helpers -/

private lemma hasFDerivAt_affine_update {k : Fin 13} (f : (Fin 13 → ℝ) → ℝ) {x : Fin 13 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hind : ∀ t : ℝ, f (Function.update x k t) = f x) :
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (fun v => Function.update v k (v k + f v)) L x ∧
      LinearMap.det L.toLinearMap = 1 := by
  have hd := (hasFDerivAt_proj_apply k x).add hf.hasFDerivAt
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_update_with_det k (fun v => v k + f v) hd
  refine ⟨L, hL, ?_⟩
  rw [hdet, _root_.add_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    fderiv_single_eq_zero_of_indep k hf hind, add_zero]

private lemma hasFDerivAt_update_div_const {k : Fin 13} (f : (Fin 13 → ℝ) → ℝ) {x : Fin 13 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hind : ∀ t : ℝ, f (Function.update x k t) = f x)
    (hfx : f x ≠ 0) :
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (fun v => Function.update v k (v k / f v)) L x ∧
      LinearMap.det L.toLinearMap = 1 / f x := by
  have hd := hasFDerivAt_div_real (hasFDerivAt_proj_apply k x) hf.hasFDerivAt hfx
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_update_with_det k (fun v => v k / f v) hd
  refine ⟨L, hL, ?_⟩
  rw [hdet]
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    smul_eq_mul, fderiv_single_eq_zero_of_indep k hf hind, mul_zero, sub_zero, mul_one, one_div]

private lemma differentiableAt_n0_tail {v : Fin 13 → ℝ}
    (h8 : 0 < v 8) (h9 : 0 < v 9) (h10 : 0 < v 10) (h11 : 0 < v 11) (h12 : 0 < v 12) :
    DifferentiableAt ℝ n0L v ∧ DifferentiableAt ℝ n0d v ∧ DifferentiableAt ℝ n0e v ∧
    DifferentiableAt ℝ n0g v ∧ DifferentiableAt ℝ n0k v ∧ DifferentiableAt ℝ n0S v ∧
    DifferentiableAt ℝ n0T v ∧ DifferentiableAt ℝ n0A0 v ∧ DifferentiableAt ℝ n0B0 v ∧
    DifferentiableAt ℝ n0C0 v ∧ DifferentiableAt ℝ n0j1 v ∧ DifferentiableAt ℝ n0j2 v := by
  have hL : 0 < n0L v := by dsimp [n0L, polyL]; positivity
  have hd : 0 < n0d v := by dsimp [n0d]; positivity
  have he : 0 < n0e v := by dsimp [n0e]; positivity
  have hg : 0 < n0g v := by dsimp [n0g]; positivity
  have hS : 0 < n0S v := by dsimp [n0S]; linarith
  have p := fun k : Fin 13 => (hasFDerivAt_proj_apply k v).differentiableAt
  have dL : DifferentiableAt ℝ n0L v := (((p 11).mul (p 12)).add (p 11)).add (p 12)
  have dd : DifferentiableAt ℝ n0d v := (differentiableAt_div_real (differentiableAt_const 1) (p 9) h9.ne').add
    (differentiableAt_div_real (differentiableAt_const 1) dL hL.ne')
  have de : DifferentiableAt ℝ n0e v := differentiableAt_div_real (differentiableAt_const 1) (p 10) h10.ne'
  have dg : DifferentiableAt ℝ n0g v := (differentiableAt_div_real (differentiableAt_const 1) (p 8) h8.ne').add
    (differentiableAt_div_real (p 12) dL hL.ne')
  have dk : DifferentiableAt ℝ n0k v := differentiableAt_div_real (p 11) dL hL.ne'
  have dS : DifferentiableAt ℝ n0S v := (dd.add de).add dg
  have dT : DifferentiableAt ℝ n0T v := de.add (differentiableAt_div_real ((differentiableAt_const 1).add (p 12)) dL hL.ne')
  have dA0 : DifferentiableAt ℝ n0A0 v := (dd.add dk).sub (differentiableAt_div_real (dd.pow 2) dS hS.ne')
  have dB0 : DifferentiableAt ℝ n0B0 v := (dg.add dk).sub (differentiableAt_div_real (dg.pow 2) dS hS.ne')
  have dC0 : DifferentiableAt ℝ n0C0 v := dk.add (differentiableAt_div_real (dd.mul dg) dS hS.ne')
  have dj1 : DifferentiableAt ℝ n0j1 v := (differentiableAt_div_real (differentiableAt_const 1) dL hL.ne').sub
    (differentiableAt_div_real (dd.mul dT) dS hS.ne')
  have dj2 : DifferentiableAt ℝ n0j2 v := (differentiableAt_div_real (p 12) dL hL.ne').sub
    (differentiableAt_div_real (dg.mul dT) dS hS.ne')
  exact ⟨dL, dd, de, dg, dk, dS, dT, dA0, dB0, dC0, dj1, dj2⟩

private lemma hasFDerivAt_n0_basic {v : Fin 13 → ℝ} (hv : ∀ j : Fin 12, 0 < v j.succ) :
    DifferentiableAt ℝ n0L v ∧ DifferentiableAt ℝ n0d v ∧ DifferentiableAt ℝ n0e v ∧
    DifferentiableAt ℝ n0g v ∧ DifferentiableAt ℝ n0k v ∧ DifferentiableAt ℝ n0S v ∧
    DifferentiableAt ℝ n0T v ∧ DifferentiableAt ℝ n0A0 v ∧ DifferentiableAt ℝ n0B0 v ∧
    DifferentiableAt ℝ n0C0 v ∧ DifferentiableAt ℝ n0j1 v ∧ DifferentiableAt ℝ n0j2 v ∧
    DifferentiableAt ℝ n0η v ∧ DifferentiableAt ℝ n0Rres v ∧
    DifferentiableAt ℝ n0ΔV v ∧ DifferentiableAt ℝ n0VE v := by
  have h7 := hv 6; have h8 := hv 7; have h9 := hv 8; have h10 := hv 9; have h11 := hv 10; have h12 := hv 11
  change 0 < v 7 at h7; change 0 < v 8 at h8; change 0 < v 9 at h9
  change 0 < v 10 at h10; change 0 < v 11 at h11; change 0 < v 12 at h12
  have ⟨hU, _, hS, _, _, _, _, _, _, _, hZ, _, _, _, _, _, _, _⟩ := n0_pos_facts hv
  have ⟨dL, dd, de, dg, dk, dS, dT, dA0, dB0, dC0, dj1, dj2⟩ :=
    differentiableAt_n0_tail h8 h9 h10 h11 h12
  have p := fun k : Fin 13 => (hasFDerivAt_proj_apply k v).differentiableAt
  have dU : DifferentiableAt ℝ n0U v := (((p 4).mul (p 5)).add ((p 4).mul (p 6))).add ((p 5).mul (p 6))
  have dα : DifferentiableAt ℝ n0α v := differentiableAt_div_real (p 6) dU hU.ne'
  have dβ : DifferentiableAt ℝ n0β v := (differentiableAt_div_real (p 5) dU hU.ne').add
    (differentiableAt_div_real (differentiableAt_const 1) (p 7) h7.ne')
  have dγ : DifferentiableAt ℝ n0γ v := differentiableAt_div_real (p 4) dU hU.ne'
  have dA : DifferentiableAt ℝ n0A v := (dA0.add dα).add dγ
  have dB : DifferentiableAt ℝ n0B v := (dB0.add dβ).add dγ
  have dC : DifferentiableAt ℝ n0C v := dC0.add dγ
  have dZ : DifferentiableAt ℝ n0Z v := (dA.mul dB).sub (dC.pow 2)
  have dη : DifferentiableAt ℝ n0η v := differentiableAt_div_real ((dd.mul dB).add (dg.mul dC))
    (dS.mul dZ) (mul_ne_zero hS.ne' hZ.ne')
  have dR : DifferentiableAt ℝ n0Rres v := differentiableAt_div_real dB dZ hZ.ne'
  have dΔ : DifferentiableAt ℝ n0ΔV v := differentiableAt_div_real ((dB.mul dj1).add (dC.mul dj2)) dZ hZ.ne'
  have dVE : DifferentiableAt ℝ n0VE v :=
    differentiableAt_div_real
      ((dT.sub (dd.mul dΔ)).sub (dg.mul (differentiableAt_div_real ((dC.mul dj1).add (dA.mul dj2)) dZ hZ.ne')))
      dS hS.ne'
  exact ⟨dL, dd, de, dg, dk, dS, dT, dA0, dB0, dC0, dj1, dj2, dη, dR, dΔ, dVE⟩

private noncomputable def st1Det (i : Fin 3) (v : Fin 13 → ℝ) : ℝ :=
  match i with
  | 0 => -(uK (extend13 v) * (uK (extend13 v) + vK (extend13 v))) / (f2 (extend13 v)) ^ 2
  | 1 => -(vK (extend13 v) * (uK (extend13 v) + vK (extend13 v))) / (f3 (extend13 v)) ^ 2
  | 2 => (uK (extend13 v) * vK (extend13 v)) / (f4 (extend13 v)) ^ 2

private noncomputable def st2Det (i : Fin 3) (v : Fin 13 → ℝ) : ℝ :=
  match i with
  | 0 => -(phiN0 (extend13 v)) ^ 2 * (v 3 + n0η v) * n0ΔV v / (phiK (extend13 v)) ^ 2
  | 1 => -(phiN0 (extend13 v)) ^ 2 * (v 3 + n0η v) * n0ΔV v / (vK (extend13 v)) ^ 2
  | 2 => -(phiN0 (extend13 v)) ^ 2 * (v 3 + n0η v) * n0ΔV v / (vK (extend13 v)) ^ 2

private lemma tail_pos_w1 (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    ∀ j : Fin 12, 0 < st1 i v j.succ := fun j => by
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have hy := extend13_pos hξ
  have hf0_pos := f0_pos hy; have hf2_pos := f2_pos hy; have hf3_pos := f3_pos hy; have hf4_pos := f4_pos hy
  by_cases hj : j = 0
  · subst hj; change 0 < st1 i v 1; rw [st1, Function.update_self]
    fin_cases i <;> dsimp [fVec13] <;> positivity
  · change 0 < st1 i v j.succ
    rw [st1, Function.update_of_ne (by intro h; exact hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))]
    exact hξ j

private lemma tail_pos_w2 (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    ∀ j : Fin 12, 0 < st2 i (st1 i v) j.succ := fun j => by
  have hy := extend13_pos (tail_pos_of_mem_sectorDomain13 hv.1)
  have hu_pos := uK_pos hy; have hv_pos := vK_pos hy
  by_cases hj : j = 1
  · subst hj; change 0 < st2 i (st1 i v) 2; rw [st2, Function.update_self]
    have hK_w1 : ∀ k : Fin 16, 4 ≤ k.val → extend13 (st1 i v) k = extend13 v k :=
      extend13_update_K v 1 (by decide) (f0 (extend13 v) / fVec13 v i)
    rw [uK_congr hK_w1, vK_congr hK_w1]
    fin_cases i <;> dsimp [sectorR'] <;> positivity
  · change 0 < st2 i (st1 i v) j.succ
    rw [st2, Function.update_of_ne (by intro h; exact hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))]
    exact tail_pos_w1 i hv j

/-! ## Per-stage Fréchet derivative determinant lemmas -/

private lemma hasFDerivAt_st1_det (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (st1 i) L v ∧ LinearMap.det L.toLinearMap = st1Det i v := by
  have hy := extend13_pos (tail_pos_of_mem_sectorDomain13 hv.1)
  have hφ_pos := phiK_pos hy
  have hf2_pos := f2_pos hy; have hf3_pos := f3_pos hy; have hf4_pos := f4_pos hy
  have ⟨hf2_cut, hf3_cut, hf0_cut⟩ := eq_cut_graph_G hy
  have hf4_cut := eq_f4_cut hy
  have dψ := (differentiable_psiK13 v).hasFDerivAt
  have du := (differentiable_uK13 v).hasFDerivAt
  have dw := (differentiable_vK13 v).hasFDerivAt
  have dq := (differentiable_qK13 v).hasFDerivAt
  have dc4 := (differentiableAt_f4Coeff13 hφ_pos.ne').hasFDerivAt
  have hψ0 := fderiv_single_eq_zero_of_indep 1 (differentiable_psiK13 v) fun t =>
    psiK_congr (extend13_update_K v 1 (by decide) t)
  have hu0 := fderiv_single_eq_zero_of_indep 1 (differentiable_uK13 v) fun t =>
    uK_congr (extend13_update_K v 1 (by decide) t)
  have hw0 := fderiv_single_eq_zero_of_indep 1 (differentiable_vK13 v) fun t =>
    vK_congr (extend13_update_K v 1 (by decide) t)
  have hq0 := fderiv_single_eq_zero_of_indep 1 (differentiable_qK13 v) fun t =>
    qK_congr (extend13_update_K v 1 (by decide) t)
  have hc40 := fderiv_single_eq_zero_of_indep 1 (differentiableAt_f4Coeff13 hφ_pos.ne') fun t =>
    f4Coeff_congr (extend13_update_K v 1 (by decide) t)
  fin_cases i
  · have hev : (fun q => f0 (extend13 q) / fVec13 q 0) =ᶠ[nhds v]
        fun q => (psiK (extend13 q) * q 1 + (uK (extend13 q) + vK (extend13 q))) /
          (uK (extend13 q) * q 1 + 0) := by
      filter_upwards [(isOpen_sectorDomain13 0).mem_nhds hv.1] with q hq
      have hqy := extend13_pos (tail_pos_of_mem_sectorDomain13 hq)
      have ⟨h2, _, h0⟩ := eq_cut_graph_G hqy
      change f0 (extend13 q) / f2 (extend13 q) = _
      rw [h0, h2, extend13_zero]; ring
    have hden_eq : uK (extend13 v) * v 1 + 0 = f2 (extend13 v) := by
      rw [add_zero, mul_comm, ← extend13_zero v]; exact hf2_cut.symm
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 1
      (fun q => psiK (extend13 q)) (fun q => uK (extend13 q) + vK (extend13 q))
      (fun q => uK (extend13 q)) (fun _ => 0) dψ (du.add dw) du (hasFDerivAt_const 0 v)
      hψ0 (by simp [hu0, hw0]) hu0 rfl (by rw [hden_eq]; exact hf2_pos.ne')
    refine ⟨L, hL'.congr_of_eventuallyEq (hev.mono fun q hq => congrArg (Function.update q 1) hq), ?_⟩
    rw [hdet, hden_eq]; dsimp only [st1Det]; ring
  · have hev : (fun q => f0 (extend13 q) / fVec13 q 1) =ᶠ[nhds v]
        fun q => (psiK (extend13 q) * q 1 + (uK (extend13 q) + vK (extend13 q))) /
          (vK (extend13 q) * q 1 + 0) := by
      filter_upwards [(isOpen_sectorDomain13 1).mem_nhds hv.1] with q hq
      have hqy := extend13_pos (tail_pos_of_mem_sectorDomain13 hq)
      have ⟨_, h3, h0⟩ := eq_cut_graph_G hqy
      change f0 (extend13 q) / f3 (extend13 q) = _
      rw [h0, h3, extend13_zero]; ring
    have hden_eq : vK (extend13 v) * v 1 + 0 = f3 (extend13 v) := by
      rw [add_zero, mul_comm, ← extend13_zero v]; exact hf3_cut.symm
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 1
      (fun q => psiK (extend13 q)) (fun q => uK (extend13 q) + vK (extend13 q))
      (fun q => vK (extend13 q)) (fun _ => 0) dψ (du.add dw) dw (hasFDerivAt_const 0 v)
      hψ0 (by simp [hu0, hw0]) hw0 rfl (by rw [hden_eq]; exact hf3_pos.ne')
    refine ⟨L, hL'.congr_of_eventuallyEq (hev.mono fun q hq => congrArg (Function.update q 1) hq), ?_⟩
    rw [hdet, hden_eq]; dsimp only [st1Det]; ring
  · have hev : (fun q => f0 (extend13 q) / fVec13 q 2) =ᶠ[nhds v]
        fun q => (psiK (extend13 q) * q 1 + (uK (extend13 q) + vK (extend13 q))) /
          (f4Coeff (extend13 q) * q 1 + qK (extend13 q)) := by
      filter_upwards [(isOpen_sectorDomain13 2).mem_nhds hv.1] with q hq
      have hqy := extend13_pos (tail_pos_of_mem_sectorDomain13 hq)
      have ⟨_, _, h0⟩ := eq_cut_graph_G hqy
      have h4 := eq_f4_cut hqy
      change f0 (extend13 q) / f4 (extend13 q) = _
      rw [h0, h4, extend13_zero]; ring
    have hden_eq : f4Coeff (extend13 v) * v 1 + qK (extend13 v) = f4 (extend13 v) := by
      rw [mul_comm, ← extend13_zero v]; exact hf4_cut.symm
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 1
      (fun q => psiK (extend13 q)) (fun q => uK (extend13 q) + vK (extend13 q))
      (fun q => f4Coeff (extend13 q)) (fun q => qK (extend13 q)) dψ (du.add dw) dc4 dq
      hψ0 (by simp [hu0, hw0]) hc40 hq0 (by rw [hden_eq]; exact hf4_pos.ne')
    refine ⟨L, hL'.congr_of_eventuallyEq (hev.mono fun q hq => congrArg (Function.update q 1) hq), ?_⟩
    rw [hdet, hden_eq]; dsimp only [st1Det]; rw [bracket_f0_f4 hy]

private noncomputable def st2FracFun (i : Fin 3) (auf buf apf bpf : (Fin 13 → ℝ) → ℝ) :
    (Fin 13 → ℝ) → ℝ :=
  match i with
  | 0 => fun q => (auf q * q 2 + buf q) / (apf q * q 2 + bpf q)
  | 1 => fun q => (apf q * q 2 + bpf q) / ((apf q - auf q) * q 2 + (bpf q - buf q))
  | 2 => fun q => (auf q * q 2 + buf q) / ((apf q - auf q) * q 2 + (bpf q - buf q))

private noncomputable def st2DetBranch (i : Fin 3) (br φv vv : ℝ) : ℝ :=
  match i with
  | 0 => br / φv ^ 2
  | 1 => br / vv ^ 2
  | 2 => br / vv ^ 2

private lemma hasFDerivAt_st2_frac (i : Fin 3) {w1 : Fin 13 → ℝ}
    {auf buf apf bpf : (Fin 13 → ℝ) → ℝ}
    (dau : DifferentiableAt ℝ auf w1) (dbu : DifferentiableAt ℝ buf w1)
    (dap : DifferentiableAt ℝ apf w1) (dbp : DifferentiableAt ℝ bpf w1)
    (hau0 : fderiv ℝ auf w1 (Pi.single 2 1) = 0)
    (hbu0 : fderiv ℝ buf w1 (Pi.single 2 1) = 0)
    (hap0 : fderiv ℝ apf w1 (Pi.single 2 1) = 0)
    (hbp0 : fderiv ℝ bpf w1 (Pi.single 2 1) = 0)
    {φv vv br : ℝ} (hφ_ne : φv ≠ 0) (hv_ne : vv ≠ 0)
    (hval_φ : apf w1 * w1 2 + bpf w1 = φv)
    (hval_v : (apf w1 - auf w1) * w1 2 + (bpf w1 - buf w1) = vv)
    (hbr : auf w1 * bpf w1 - buf w1 * apf w1 = br)
    (hev : (fun q => sectorR' i (uK (extend13 q)) (vK (extend13 q))) =ᶠ[nhds w1]
      st2FracFun i auf buf apf bpf) :
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (st2 i) L w1 ∧
      LinearMap.det L.toLinearMap = st2DetBranch i br φv vv := by
  fin_cases i
  · dsimp only [st2FracFun, st2DetBranch] at hev ⊢
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 2 auf buf apf bpf
      dau.hasFDerivAt dbu.hasFDerivAt dap.hasFDerivAt dbp.hasFDerivAt
      hau0 hbu0 hap0 hbp0 (by rw [hval_φ]; exact hφ_ne)
    exact ⟨L, hL'.congr_of_eventuallyEq (hev.mono fun q hq => congrArg (Function.update q 2) hq),
      by rw [hdet, hval_φ, hbr]⟩
  · dsimp only [st2FracFun, st2DetBranch] at hev ⊢
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 2 apf bpf
      (fun q => apf q - auf q) (fun q => bpf q - buf q)
      dap.hasFDerivAt dbp.hasFDerivAt (dap.sub dau).hasFDerivAt (dbp.sub dbu).hasFDerivAt
      hap0 hbp0 (by rw [fderiv_sub dap dau, _root_.sub_apply, hap0, hau0, sub_self])
      (by rw [fderiv_sub dbp dbu, _root_.sub_apply, hbp0, hbu0, sub_self]) (by rw [hval_v]; exact hv_ne)
    refine ⟨L, hL'.congr_of_eventuallyEq (hev.mono fun q hq => congrArg (Function.update q 2) hq), ?_⟩
    rw [hdet, hval_v, ← hbr]; congr 1; ring
  · dsimp only [st2FracFun, st2DetBranch] at hev ⊢
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 2 auf buf
      (fun q => apf q - auf q) (fun q => bpf q - buf q)
      dau.hasFDerivAt dbu.hasFDerivAt (dap.sub dau).hasFDerivAt (dbp.sub dbu).hasFDerivAt
      hau0 hbu0 (by rw [fderiv_sub dap dau, _root_.sub_apply, hap0, hau0, sub_self])
      (by rw [fderiv_sub dbp dbu, _root_.sub_apply, hbp0, hbu0, sub_self]) (by rw [hval_v]; exact hv_ne)
    refine ⟨L, hL'.congr_of_eventuallyEq (hev.mono fun q hq => congrArg (Function.update q 2) hq), ?_⟩
    rw [hdet, hval_v, ← hbr]; congr 1; ring

private lemma differentiableAt_phiN0_13 {w : Fin 13 → ℝ} (hw : ∀ j : Fin 12, 0 < w j.succ) :
    DifferentiableAt ℝ (fun q : Fin 13 → ℝ => phiN0 (extend13 q)) w := by
  have hdb := hasFDerivAt_n0_basic hw
  have hopen_pos : IsOpen {q : Fin 13 → ℝ | ∀ j : Fin 12, 0 < q j.succ} := by
    have : {q : Fin 13 → ℝ | ∀ j : Fin 12, 0 < q j.succ} =
        ⋂ j : Fin 12, (fun q : Fin 13 → ℝ => q j.succ) ⁻¹' Ioi 0 := by ext q; simp
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j.succ)
  have heq_f : (fun q : Fin 13 → ℝ => phiN0 (extend13 q)) =ᶠ[nhds w] fun q =>
      n0U q * q 7 * (q 8 * q 9 * q 10 * n0L q * n0S q) * n0Z q := by
    filter_upwards [hopen_pos.mem_nhds hw] with q hq
    have h := (network_N0_source (extend13_pos hq) (extend13_fifteen q)).1
    simpa only [extend13_six, extend13_seven, extend13_eight, extend13_nine, extend13_ten,
      extend13_eleven, extend13_twelve, extend13_thirteen, extend13_fourteen] using h
  have p := fun k : Fin 13 => (hasFDerivAt_proj_apply k w).differentiableAt
  have hU_w := ((((p 4).mul (p 5)).add ((p 4).mul (p 6))).add ((p 5).mul (p 6)))
  have hZ_w : DifferentiableAt ℝ n0Z w := by
    have h1 := n0_pos_facts hw
    have dA := (hdb.2.2.2.2.2.2.2.1.add (differentiableAt_div_real (p 6) hU_w h1.1.ne')).add
      (differentiableAt_div_real (p 4) hU_w h1.1.ne')
    have dB := (hdb.2.2.2.2.2.2.2.2.1.add
      ((differentiableAt_div_real (p 5) hU_w h1.1.ne').add
        (differentiableAt_div_real (differentiableAt_const 1) (p 7) (hw 6).ne'))).add
      (differentiableAt_div_real (p 4) hU_w h1.1.ne')
    have dC := hdb.2.2.2.2.2.2.2.2.2.1.add (differentiableAt_div_real (p 4) hU_w h1.1.ne')
    exact (dA.mul dB).sub (dC.pow 2)
  exact (((hU_w.mul (p 7)).mul (((((p 8).mul (p 9)).mul (p 10)).mul hdb.1).mul hdb.2.2.2.2.2.1)).mul hZ_w).congr_of_eventuallyEq heq_f

private noncomputable def st2Apf (q : Fin 13 → ℝ) : ℝ := phiN0 (extend13 q)
private noncomputable def st2Bpf (q : Fin 13 → ℝ) : ℝ := phiN0 (extend13 q) * (q 3 + n0Rres q)
private noncomputable def st2Auf (q : Fin 13 → ℝ) : ℝ := phiN0 (extend13 q) * n0VE q
private noncomputable def st2Buf (q : Fin 13 → ℝ) : ℝ :=
  phiN0 (extend13 q) * ((q 3 + n0Rres q) * n0VE q + (q 3 + n0η q) * n0ΔV q)

private lemma n0_lin_coords {q : Fin 13 → ℝ} (hq : ∀ j : Fin 12, 0 < q j.succ) :
    uK (extend13 q) = st2Auf q * q 2 + st2Buf q ∧
    phiK (extend13 q) = st2Apf q * q 2 + st2Bpf q ∧
    vK (extend13 q) = (st2Apf q - st2Auf q) * q 2 + (st2Bpf q - st2Buf q) := by
  have hqy := extend13_pos hq
  have ⟨hp, hu, _⟩ := vertex2_path_reduction hqy
  have ⟨_, hR, hη', hVE', hΔ'⟩ := network_N0_all hqy (extend13_fifteen q)
  simp only [extend13_four, extend13_five, extend13_six, extend13_seven, extend13_eight,
    extend13_nine, extend13_ten, extend13_eleven, extend13_twelve, extend13_thirteen,
    extend13_fourteen] at hp hu hR hη' hVE' hΔ'
  have hu_eq : uK (extend13 q) = st2Auf q * q 2 + st2Buf q := by
    rw [hu, hR, hη', hΔ', hVE']; unfold st2Auf st2Buf; ring
  have hp_eq : phiK (extend13 q) = st2Apf q * q 2 + st2Bpf q := by
    rw [hp, hR]; unfold st2Apf st2Bpf; ring
  have hsub : vK (extend13 q) = phiK (extend13 q) - uK (extend13 q) :=
    eq_sub_of_add_eq' (phiK_eq_add_uv (extend13 q)).symm
  exact ⟨hu_eq, hp_eq, by rw [hsub, hp_eq, hu_eq]; ring⟩

private lemma st2_coeffs_deriv {w : Fin 13 → ℝ} (hw : ∀ j : Fin 12, 0 < w j.succ) :
    DifferentiableAt ℝ st2Auf w ∧ DifferentiableAt ℝ st2Buf w ∧
    DifferentiableAt ℝ st2Apf w ∧ DifferentiableAt ℝ st2Bpf w ∧
    fderiv ℝ st2Auf w (Pi.single 2 1) = 0 ∧
    fderiv ℝ st2Buf w (Pi.single 2 1) = 0 ∧
    fderiv ℝ st2Apf w (Pi.single 2 1) = 0 ∧
    fderiv ℝ st2Bpf w (Pi.single 2 1) = 0 := by
  have hdb := hasFDerivAt_n0_basic hw
  have hphiN0_diff : DifferentiableAt ℝ st2Apf w := differentiableAt_phiN0_13 hw
  have hq3 := (hasFDerivAt_proj_apply 3 w).differentiableAt
  have dau : DifferentiableAt ℝ st2Auf w := hphiN0_diff.mul hdb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have dbu : DifferentiableAt ℝ st2Buf w := hphiN0_diff.mul
    (((hq3.add hdb.2.2.2.2.2.2.2.2.2.2.2.2.2.1).mul hdb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).add
     ((hq3.add hdb.2.2.2.2.2.2.2.2.2.2.2.2.1).mul hdb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
  have dap : DifferentiableAt ℝ st2Apf w := hphiN0_diff
  have dbp : DifferentiableAt ℝ st2Bpf w := hphiN0_diff.mul (hq3.add hdb.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hφ0_2 : ∀ t : ℝ, st2Apf (Function.update w 2 t) = st2Apf w := fun t =>
    phiN0_congr (extend13_update_N0 w 2 (by decide) t)
  have hfn_2 (t : ℝ) := n0_full_congr (a := Function.update w 2 t) (b := w) fun k hk =>
    Function.update_of_ne (by intro h; subst h; omega) t w
  have h3_2 : ∀ t : ℝ, Function.update w 2 t 3 = w 3 := fun t => Function.update_of_ne (by decide) t w
  have hau0 := fderiv_single_eq_zero_of_indep 2 dau fun t => by
    unfold st2Auf; rw [show phiN0 (extend13 (Function.update w 2 t)) = phiN0 (extend13 w) from hφ0_2 t,
      (hfn_2 t).2.2.2.2.2.2.2.2.2.2.2]
  have hbu0 := fderiv_single_eq_zero_of_indep 2 dbu fun t => by
    have hc := hfn_2 t
    unfold st2Buf
    rw [show phiN0 (extend13 (Function.update w 2 t)) = phiN0 (extend13 w) from hφ0_2 t,
      h3_2 t, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2]
  have hap0 := fderiv_single_eq_zero_of_indep 2 dap hφ0_2
  have hbp0 := fderiv_single_eq_zero_of_indep 2 dbp fun t => by
    unfold st2Bpf
    rw [show phiN0 (extend13 (Function.update w 2 t)) = phiN0 (extend13 w) from hφ0_2 t,
      h3_2 t, (hfn_2 t).2.2.2.2.2.2.2.2.1]
  exact ⟨dau, dbu, dap, dbp, hau0, hbu0, hap0, hbp0⟩

private lemma st2_hev (i : Fin 3) {w : Fin 13 → ℝ} (hw : ∀ j : Fin 12, 0 < w j.succ) :
    (fun q => sectorR' i (uK (extend13 q)) (vK (extend13 q))) =ᶠ[nhds w]
      st2FracFun i st2Auf st2Buf st2Apf st2Bpf := by
  have hopen_pos : IsOpen {q : Fin 13 → ℝ | ∀ j : Fin 12, 0 < q j.succ} := by
    have : {q : Fin 13 → ℝ | ∀ j : Fin 12, 0 < q j.succ} =
        ⋂ j : Fin 12, (fun q : Fin 13 → ℝ => q j.succ) ⁻¹' Ioi 0 := by ext q; simp
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j.succ)
  filter_upwards [hopen_pos.mem_nhds hw] with q hq
  obtain ⟨hu_eq, hp_eq, hv_eq⟩ := n0_lin_coords hq
  fin_cases i
  · dsimp only [st2FracFun]
    change uK (extend13 q) / (uK (extend13 q) + vK (extend13 q)) = _
    rw [← phiK_eq_add_uv (extend13 q), hu_eq, hp_eq]
  · dsimp only [st2FracFun]
    change (uK (extend13 q) + vK (extend13 q)) / vK (extend13 q) = _
    rw [← phiK_eq_add_uv (extend13 q), hp_eq, hv_eq]
  · dsimp only [st2FracFun]
    change uK (extend13 q) / vK (extend13 q) = _
    rw [hu_eq, hv_eq]

private lemma st2DetBranch_eq_st2Det (i : Fin 3) (v : Fin 13 → ℝ) :
    st2DetBranch i (-(phiN0 (extend13 v)) ^ 2 * (v 3 + n0η v) * n0ΔV v)
      (phiK (extend13 v)) (vK (extend13 v)) = st2Det i v := by
  fin_cases i <;> rfl

private lemma hasFDerivAt_st2_det (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    let w1 := st1 i v
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (st2 i) L w1 ∧ LinearMap.det L.toLinearMap = st2Det i v := by
  intro w1
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have hy := extend13_pos hξ
  have hφ_pos := phiK_pos hy; have hv_pos := vK_pos hy
  have hφ_sum := phiK_eq_add_uv (extend13 v)
  have hξ_w1 := tail_pos_w1 i hv
  have hK_w1 := extend13_update_K v 1 (by decide) (f0 (extend13 v) / fVec13 v i)
  have hN0_w1 := extend13_update_N0 v 1 (by decide) (f0 (extend13 v) / fVec13 v i)
  have hfn_w1 := n0_full_congr (a := w1) (b := v) fun k hk =>
    Function.update_of_ne (by intro h; subst h; omega) _ v
  obtain ⟨dau, dbu, dap, dbp, hau0, hbu0, hap0, hbp0⟩ := st2_coeffs_deriv hξ_w1
  have ⟨hw1_u, hw1_p, _⟩ := n0_lin_coords hξ_w1
  have hval_φ : st2Apf w1 * w1 2 + st2Bpf w1 = phiK (extend13 v) := hw1_p.symm.trans (phiK_congr hK_w1)
  have hval_u : st2Auf w1 * w1 2 + st2Buf w1 = uK (extend13 v) := hw1_u.symm.trans (uK_congr hK_w1)
  have hval_v : (st2Apf w1 - st2Auf w1) * w1 2 + (st2Bpf w1 - st2Buf w1) = vK (extend13 v) := by
    have hsub : vK (extend13 v) = phiK (extend13 v) - uK (extend13 v) := eq_sub_of_add_eq' hφ_sum.symm
    rw [hsub, ← hval_φ, ← hval_u]
    generalize st2Apf w1 = ap; generalize st2Auf w1 = au
    generalize st2Bpf w1 = bp; generalize st2Buf w1 = bu
    generalize w1 2 = x
    ring
  have hw1_3 : w1 3 = v 3 := Function.update_of_ne (by decide) _ v
  have hφ0_w1 : phiN0 (extend13 w1) = phiN0 (extend13 v) := phiN0_congr hN0_w1
  have hdet_br : st2Auf w1 * st2Bpf w1 - st2Buf w1 * st2Apf w1 =
      -(phiN0 (extend13 v)) ^ 2 * (v 3 + n0η v) * n0ΔV v := by
    unfold st2Auf st2Buf st2Apf st2Bpf
    rw [hφ0_w1, hw1_3, hfn_w1.2.2.2.2.2.2.2.2.1, hfn_w1.2.2.2.2.2.2.2.2.2.1,
      hfn_w1.2.2.2.2.2.2.2.2.2.2.1, hfn_w1.2.2.2.2.2.2.2.2.2.2.2]
    simpa only [bracket] using
      vertex2_bracket (phiN0 (extend13 v)) (v 3) (n0Rres v) (n0η v) (n0VE v) (n0ΔV v)
  obtain ⟨L, hL', hdet⟩ := hasFDerivAt_st2_frac i dau dbu dap dbp hau0 hbu0 hap0 hbp0
    hφ_pos.ne' hv_pos.ne' hval_φ hval_v hdet_br (st2_hev i hξ_w1)
  exact ⟨L, hL', hdet.trans (st2DetBranch_eq_st2Det i v)⟩

private lemma hasFDerivAt_st3_det (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    let w2 := st2 i (st1 i v)
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st3 L w2 ∧ LinearMap.det L.toLinearMap = 1 := by
  intro w2
  exact hasFDerivAt_affine_update n0η (hasFDerivAt_n0_basic (tail_pos_w2 i hv)).2.2.2.2.2.2.2.2.2.2.2.2.1
    fun t => (n0_full_congr (a := Function.update w2 3 t) (b := w2) fun k hk =>
      Function.update_of_ne (by intro h; subst h; omega) t w2).2.2.2.2.2.2.2.2.2.1

private lemma hasFDerivAt_st4_chain_det (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    let w3 := st3 (st2 i (st1 i v))
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (fun q => st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p q)))))))) L w3 ∧
      LinearMap.det L.toLinearMap =
        1 * (-(v 7 ^ 2)⁻¹) * (1 / n0U v ^ 3) * 1 * ((Equiv.Perm.sign permRSTP : ℤ) : ℝ) *
          (-(n0α v + n0γ v)) * 1 * 1 * 1 := by
  intro w3
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have ⟨hU, _, _, _, hA0, hB0, hC0, _, _, _, _, hη, _, _, _, _, _, _⟩ := n0_pos_facts hξ
  set w1 := st1 i v; set w2 := st2 i w1
  set w4p := st4p w3; set w4t := st4t w4p; set w4s := st4s w4t
  set w4pm := st4perm w4s; set w4K := st4K w4pm; set w4b := st4b w4K; set w4c := st4c w4b
  have hw2_pos := tail_pos_w2 i hv
  have hw3_ge4 : ∀ k : Fin 13, 4 ≤ k.val → w3 k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w2).trans
      ((Function.update_of_ne (by intro h; subst h; omega) _ w1).trans
        (Function.update_of_ne (by intro h; subst h; omega) _ v))
  have hw3_pos : ∀ j : Fin 12, 0 < w3 j.succ := fun j => by
    by_cases hj : j.succ = 3
    · rw [hj]; change 0 < st3 w2 3; rw [st3, Function.update_self]
      exact add_pos (hw2_pos 2) (n0_pos_facts hw2_pos).2.2.2.2.2.2.2.2.2.2.2.1
    · change 0 < st3 w2 j.succ; rw [st3, Function.update_of_ne hj]; exact hw2_pos j
  have h4_w3 : w3 4 = v 4 := hw3_ge4 4 (by decide)
  have h5_w3 : w3 5 = v 5 := hw3_ge4 5 (by decide)
  have h6_w3 : w3 6 = v 6 := hw3_ge4 6 (by decide)
  have h7_w3 : w3 7 = v 7 := hw3_ge4 7 (by decide)
  have hd4p : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st4p L w3 ∧ LinearMap.det L.toLinearMap = -(v 7 ^ 2)⁻¹ := by
    have hdp := (hasDerivAt_inv (by rw [h7_w3]; exact (hξ 6).ne')).comp_hasFDerivAt w3 (hasFDerivAt_proj_apply 7 w3)
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_update_with_det 7 (fun q : Fin 13 → ℝ => (q 7)⁻¹) hdp
    exact ⟨L, hL', by rw [hdet, h7_w3]; simp [smul_eq_mul]⟩
  have h4' : w4p 4 = v 4 := (Function.update_of_ne (by decide) _ w3).trans h4_w3
  have h5' : w4p 5 = v 5 := (Function.update_of_ne (by decide) _ w3).trans h5_w3
  have h6' : w4p 6 = v 6 := (Function.update_of_ne (by decide) _ w3).trans h6_w3
  have h7' : w4p 7 = (v 7)⁻¹ := by rw [show w4p 7 = (w3 7)⁻¹ from Function.update_self 7 _ w3, h7_w3]
  have hd4t : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st4t L w4p ∧ LinearMap.det L.toLinearMap = 1 / (n0U v) ^ 3 := by
    obtain ⟨L3, hL3, hd30⟩ := hasFDerivAt_starTriangle_det (v 4) (v 5) (v 6) 0 hU.ne'
    have h := hasFDerivAt_update3_block_det (n := 13) (i₀ := 4) (i₁ := 5) (i₂ := 6)
      (by decide) (by decide) (by decide)
      (fun w : Fin 3 → ℝ => let U := triU (w 0) (w 1) (w 2); ![w 2 / U, w 1 / U + 0, w 0 / U])
      w4p (by simpa only [h4', h5', h6'] using hL3)
    obtain ⟨L, hL', hdet⟩ := h
    exact ⟨L, by simpa [st4t, n0U] using hL', by rw [hdet, hd30]⟩
  have hd4s : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st4s L w4t ∧ LinearMap.det L.toLinearMap = 1 :=
    hasFDerivAt_affine_update (fun q => q 7) (hasFDerivAt_proj_apply 7 w4t).differentiableAt
      fun t => Function.update_of_ne (by decide) t w4t
  have hd4pm : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st4perm L w4s ∧ LinearMap.det L.toLinearMap = ((Equiv.Perm.sign permRSTP : ℤ) : ℝ) :=
    hasFDerivAt_perm_det permRSTP w4s
  have hUwp : n0U w4p = n0U v := by simp only [n0U, h4', h5', h6']
  have hwt4 : w4t 4 = n0α v := by
    simp only [w4t, st4t, Function.update_of_ne (by decide : (4 : Fin 13) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 13) ≠ 5), Function.update_self, h6', hUwp, n0α]
  have hwt5 : w4t 5 = v 5 / n0U v := by
    simp only [w4t, st4t, Function.update_of_ne (by decide : (5 : Fin 13) ≠ 6),
      Function.update_self, h5', hUwp]
  have hwt6 : w4t 6 = n0γ v := by
    simp only [w4t, st4t, Function.update_self, h4', hUwp, n0γ]
  have hwt7 : w4t 7 = (v 7)⁻¹ := by
    simp only [w4t, st4t, Function.update_of_ne (by decide : (7 : Fin 13) ≠ 6),
      Function.update_of_ne (by decide : (7 : Fin 13) ≠ 5),
      Function.update_of_ne (by decide : (7 : Fin 13) ≠ 4), h7']
  have hw4pm4 : w4pm 4 = (v 7)⁻¹ := by
    change w4s 7 = _; exact (Function.update_of_ne (by decide) _ w4t).trans hwt7
  have hw4pm5 : w4pm 5 = n0α v := by
    change w4s 4 = _; exact (Function.update_of_ne (by decide) _ w4t).trans hwt4
  have hw4pm6 : w4pm 6 = n0β v := by
    change w4s 5 = n0β v
    rw [show w4s 5 = w4t 5 + w4t 7 from Function.update_self 5 _ w4t, hwt5, hwt7, n0β, one_div]
  have hw4pm7 : w4pm 7 = n0γ v := by
    change w4s 6 = _; exact (Function.update_of_ne (by decide) _ w4t).trans hwt6
  have hd4K : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st4K L w4pm ∧ LinearMap.det L.toLinearMap = -(n0α v + n0γ v) := by
    have p := fun k : Fin 13 => hasFDerivAt_proj_apply k w4pm
    have hf := (((p 5).mul (p 6)).add ((p 5).mul (p 7))).add ((p 6).mul (p 7)) |>.sub
      (((p 5).add (p 7)).mul (p 4))
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_update_with_det 4 (fun q => triK (q 5) (q 6) (q 7) (q 4)) hf
    refine ⟨L, hL', ?_⟩
    rw [hdet]; simp [hw4pm5, hw4pm7]
  have htail_w4K : ∀ k : Fin 13, 8 ≤ k.val → w4K k = v k := fun k hk => by
    have a : w4K k = w4pm k := Function.update_of_ne (by intro h; subst h; omega) _ w4pm
    have b : w4pm k = w4s k := by change w4s (permRSTP k) = _; rw [permRSTP_eq_self_of_ge8 hk]
    have c : w4s k = w4t k := Function.update_of_ne (by intro h; subst h; omega) _ w4t
    have d : w4t k = w4p k := by
      simp only [w4t, st4t, Function.update_of_ne (show k ≠ 6 by intro h; subst h; omega),
        Function.update_of_ne (show k ≠ 5 by intro h; subst h; omega),
        Function.update_of_ne (show k ≠ 4 by intro h; subst h; omega)]
    have e : w4p k = w3 k := Function.update_of_ne (by intro h; subst h; omega) _ w3
    rw [a, b, c, d, e, hw3_ge4 k (by omega)]
  have hlt4_w4K : ∀ k : Fin 13, k.val < 4 → w4K k = w3 k := fun k hk => by
    have a : w4K k = w4pm k := Function.update_of_ne (by intro h; subst h; omega) _ w4pm
    have b : w4pm k = w4s k := by change w4s (permRSTP k) = _; rw [permRSTP_eq_self_of_lt4 hk]
    have c : w4s k = w4t k := Function.update_of_ne (by intro h; subst h; omega) _ w4t
    have d : w4t k = w4p k := by
      simp only [w4t, st4t, Function.update_of_ne (show k ≠ 6 by intro h; subst h; omega),
        Function.update_of_ne (show k ≠ 5 by intro h; subst h; omega),
        Function.update_of_ne (show k ≠ 4 by intro h; subst h; omega)]
    have e : w4p k = w3 k := Function.update_of_ne (by intro h; subst h; omega) _ w3
    rw [a, b, c, d, e]
  have hξ_w4K : ∀ j : Fin 12, 0 < w4K j.succ := fun j => by
    have h4p : 0 < v 4 := hξ 3; have h5p : 0 < v 5 := hξ 4
    have h6p : 0 < v 6 := hξ 5; have h7p : 0 < v 7 := hξ 6
    by_cases hge : 8 ≤ j.succ.val
    · rw [htail_w4K j.succ hge]; exact hξ j
    · by_cases hlt : j.succ.val < 4
      · rw [hlt4_w4K j.succ hlt]; exact hw3_pos j
      · by_cases h4 : j.succ = 4
        · rw [h4, show w4K 4 = triK (w4pm 5) (w4pm 6) (w4pm 7) (w4pm 4) from Function.update_self 4 _ w4pm,
            hw4pm4, hw4pm5, hw4pm6, hw4pm7]
          dsimp only [n0U, n0α, n0β, n0γ]
          rw [← one_div (v 7), triangle_K_eq_inv_U (v 4) (v 5) (v 6) (v 7) hU.ne' (hξ 6).ne']; positivity
        · by_cases h5 : j.succ = 5
          · rw [h5, show w4K 5 = w4pm 5 from Function.update_of_ne (by decide) _ w4pm, hw4pm5]; dsimp [n0α]; positivity
          · by_cases h6 : j.succ = 6
            · rw [h6, show w4K 6 = w4pm 6 from Function.update_of_ne (by decide) _ w4pm, hw4pm6]; dsimp [n0β]; positivity
            · have h7 : j.succ = 7 := by
                apply Fin.ext
                have hne4 : j.succ.val ≠ 4 := fun e => h4 (Fin.ext e)
                have hne5 : j.succ.val ≠ 5 := fun e => h5 (Fin.ext e)
                have hne6 : j.succ.val ≠ 6 := fun e => h6 (Fin.ext e)
                change j.succ.val = 7; omega
              rw [h7, show w4K 7 = w4pm 7 from Function.update_of_ne (by decide) _ w4pm, hw4pm7]; dsimp [n0γ]; positivity
  have hd4b : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st4b L w4K ∧ LinearMap.det L.toLinearMap = 1 := by
    have hdb := hasFDerivAt_n0_basic hξ_w4K
    have hf := hdb.2.2.2.2.2.2.2.1.add (hasFDerivAt_proj_apply 7 w4K).differentiableAt
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_affine_update (fun q => n0A0 q + q 7) hf fun t => by
      have ht := n0_tail_congr (a := Function.update w4K 5 t) (b := w4K) fun k hk =>
        Function.update_of_ne (by intro h; subst h; omega) t w4K
      rw [ht.2.2.2.2.2.2.2.2.1, Function.update_of_ne (by decide) t w4K]
    exact ⟨L, by simpa [st4b, add_assoc, add_comm, add_left_comm] using hL', hdet⟩
  have hξ_w4b : ∀ j : Fin 12, 0 < w4b j.succ := fun j => by
    by_cases hj : j.succ = 5
    · rw [hj]; change 0 < st4b w4K 5; rw [st4b, Function.update_self]
      have ha0 : 0 < n0A0 w4K := (n0_pos_facts hξ_w4K).2.2.2.2.1
      have h5 : 0 < w4K 5 := hξ_w4K 4; have h7 : 0 < w4K 7 := hξ_w4K 6; linarith
    · change 0 < st4b w4K j.succ; rw [st4b, Function.update_of_ne hj]; exact hξ_w4K j
  have hd4c : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st4c L w4b ∧ LinearMap.det L.toLinearMap = 1 := by
    have hdb := hasFDerivAt_n0_basic hξ_w4b
    have hf := hdb.2.2.2.2.2.2.2.2.1.add (hasFDerivAt_proj_apply 7 w4b).differentiableAt
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_affine_update (fun q => n0B0 q + q 7) hf fun t => by
      have ht := n0_tail_congr (a := Function.update w4b 6 t) (b := w4b) fun k hk =>
        Function.update_of_ne (by intro h; subst h; omega) t w4b
      rw [ht.2.2.2.2.2.2.2.2.2.1, Function.update_of_ne (by decide) t w4b]
    exact ⟨L, by simpa [st4c, add_assoc, add_comm, add_left_comm] using hL', hdet⟩
  have hξ_w4c : ∀ j : Fin 12, 0 < w4c j.succ := fun j => by
    by_cases hj : j.succ = 6
    · rw [hj]; change 0 < st4c w4b 6; rw [st4c, Function.update_self]
      have hb0 : 0 < n0B0 w4b := (n0_pos_facts hξ_w4b).2.2.2.2.2.1
      have h6 : 0 < w4b 6 := hξ_w4b 5; have h7 : 0 < w4b 7 := hξ_w4b 6; linarith
    · change 0 < st4c w4b j.succ; rw [st4c, Function.update_of_ne hj]; exact hξ_w4b j
  have hd4d : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st4d L w4c ∧ LinearMap.det L.toLinearMap = 1 := by
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_affine_update n0C0 (hasFDerivAt_n0_basic hξ_w4c).2.2.2.2.2.2.2.2.2.1 fun t =>
      (n0_tail_congr (a := Function.update w4c 7 t) (b := w4c) fun k hk =>
        Function.update_of_ne (by intro h; subst h; omega) t w4c).2.2.2.2.2.2.2.2.2.2.1
    exact ⟨L, by simpa [st4d, add_comm] using hL', hdet⟩
  have h12 := hasFDerivAt_comp_det hd4p hd4t
  have h13 := hasFDerivAt_comp_det h12 hd4s
  have h14 := hasFDerivAt_comp_det h13 hd4pm
  have h15 := hasFDerivAt_comp_det h14 hd4K
  have h16 := hasFDerivAt_comp_det h15 hd4b
  have h17 := hasFDerivAt_comp_det h16 hd4c
  have h18 := hasFDerivAt_comp_det h17 hd4d
  obtain ⟨L, hL, hdet⟩ := h18
  exact ⟨L, hL, by rw [hdet]; ring⟩

private lemma hasFDerivAt_st5a_at {w : Fin 13 → ℝ}
    (h8 : 0 < w 8) (h9 : 0 < w 9) (h10 : 0 < w 10) (h11 : 0 < w 11) (h12 : 0 < w 12)
    (hZ : w 5 * w 6 - (w 7) ^ 2 ≠ 0) :
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st5a L w ∧
      LinearMap.det L.toLinearMap = (n0A0 w * w 6 - (w 7) ^ 2) / (w 5 * w 6 - (w 7) ^ 2) ^ 2 := by
  have ⟨_, _, _, _, _, _, _, dA0, _, _, _, _⟩ := differentiableAt_n0_tail h8 h9 h10 h11 h12
  have p := fun k : Fin 13 => hasFDerivAt_proj_apply k w
  have hden : w 6 * w 5 + -(w 7) ^ 2 ≠ 0 := fun h => hZ (by linarith)
  obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 5
    (fun _ => 1) (fun q => -n0A0 q) (fun q => q 6) (fun q => -(q 7) ^ 2)
    (hasFDerivAt_const 1 w) dA0.neg.hasFDerivAt (p 6) ((p 7).pow 2).neg
    rfl
    (fderiv_single_eq_zero_of_indep 5 dA0.neg fun t => by
      have ht := n0_tail_congr (a := Function.update w 5 t) (b := w) fun k hk =>
        Function.update_of_ne (by intro h; subst h; omega) t w
      exact congrArg Neg.neg ht.2.2.2.2.2.2.2.2.1)
    (by simp) (by simp) hden
  refine ⟨L, hL'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp [st5a, sub_eq_add_neg, mul_comm]), ?_⟩
  rw [hdet]
  generalize n0A0 w = A0
  ring

private lemma hasFDerivAt_st5b_at {w : Fin 13 → ℝ}
    (h8 : 0 < w 8) (h9 : 0 < w 9) (h10 : 0 < w 10) (h11 : 0 < w 11) (h12 : 0 < w 12)
    (hD7 : w 6 * n0j1 w + w 7 * n0j2 w ≠ 0) :
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st5b L w ∧
      LinearMap.det L.toLinearMap =
        w 7 * (n0A0 w * n0j2 w + w 7 * n0j1 w) / (w 6 * n0j1 w + w 7 * n0j2 w) ^ 2 := by
  have p := fun k : Fin 13 => hasFDerivAt_proj_apply k w
  have ⟨_, _, _, _, _, _, _, dA0, _, _, dj1, dj2⟩ := differentiableAt_n0_tail h8 h9 h10 h11 h12
  have hden : n0j1 w * w 6 + w 7 * n0j2 w ≠ 0 := by rwa [mul_comm (n0j1 w)]
  obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 6
    n0A0 (fun q => -(q 7) ^ 2) n0j1 (fun q => q 7 * n0j2 q)
    dA0.hasFDerivAt ((p 7).pow 2).neg dj1.hasFDerivAt ((p 7).differentiableAt.mul dj2).hasFDerivAt
    (fderiv_single_eq_zero_of_indep 6 dA0 fun t =>
      (n0_tail_congr (a := Function.update w 6 t) (b := w) fun k hk =>
        Function.update_of_ne (by intro h; subst h; omega) t w).2.2.2.2.2.2.2.2.1)
    (by simp)
    (fderiv_single_eq_zero_of_indep 6 dj1 fun t =>
      (n0_tail_congr (a := Function.update w 6 t) (b := w) fun k hk =>
        Function.update_of_ne (by intro h; subst h; omega) t w).2.2.2.2.2.2.2.2.2.2.2.1)
    (fderiv_single_eq_zero_of_indep 6 ((p 7).differentiableAt.mul dj2) fun t => by
      change Function.update w 6 t 7 * n0j2 (Function.update w 6 t) = w 7 * n0j2 w
      rw [Function.update_of_ne (by decide : (7 : Fin 13) ≠ 6) t w,
        (n0_tail_congr (a := Function.update w 6 t) (b := w) fun k hk =>
          Function.update_of_ne (by intro h; subst h; omega) t w).2.2.2.2.2.2.2.2.2.2.2.2.1])
    hden
  refine ⟨L, hL'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp [st5b, sub_eq_add_neg, mul_comm]), ?_⟩
  rw [hdet]
  generalize n0A0 w = A0; generalize n0j1 w = j1; generalize n0j2 w = j2
  ring

private lemma hasFDerivAt_st5c_at {w : Fin 13 → ℝ}
    (h8 : 0 < w 8) (h9 : 0 < w 9) (h10 : 0 < w 10) (h11 : 0 < w 11) (h12 : 0 < w 12)
    (hD8 : n0A0 w * n0j2 w + w 7 * n0j1 w ≠ 0) :
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st5c L w ∧
      LinearMap.det L.toLinearMap = n0A0 w * n0j2 w / (n0A0 w * n0j2 w + w 7 * n0j1 w) ^ 2 := by
  have ⟨_, _, _, _, _, _, _, dA0, _, _, dj1, dj2⟩ := differentiableAt_n0_tail h8 h9 h10 h11 h12
  have hden : n0j1 w * w 7 + n0A0 w * n0j2 w ≠ 0 := fun h => hD8 (by linarith)
  obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 7
    (fun _ => 1) (fun _ => 0) n0j1 (fun q => n0A0 q * n0j2 q)
    (hasFDerivAt_const 1 w) (hasFDerivAt_const 0 w) dj1.hasFDerivAt (dA0.mul dj2).hasFDerivAt
    rfl rfl
    (fderiv_single_eq_zero_of_indep 7 dj1 fun t =>
      (n0_tail_congr (a := Function.update w 7 t) (b := w) fun k hk =>
        Function.update_of_ne (by intro h; subst h; omega) t w).2.2.2.2.2.2.2.2.2.2.2.1)
    (fderiv_single_eq_zero_of_indep 7 (dA0.mul dj2) fun t => by
      change n0A0 (Function.update w 7 t) * n0j2 (Function.update w 7 t) = n0A0 w * n0j2 w
      have ht := n0_tail_congr (a := Function.update w 7 t) (b := w) fun k hk =>
        Function.update_of_ne (by intro h; subst h; omega) t w
      rw [ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.1])
    hden
  refine ⟨L, hL'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp [st5c]; congr 2; ring), ?_⟩
  rw [hdet]
  generalize n0A0 w = A0; generalize n0j1 w = j1; generalize n0j2 w = j2
  ring

private lemma hasFDerivAt_st5_chain_det (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    let w4d := st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p (st3 (st2 i (st1 i v))))))))))
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (fun q => st5c (st5b (st5a q))) L w4d ∧
      LinearMap.det L.toLinearMap =
        ((n0A0 v * n0B v - (n0C v) ^ 2) / (n0Z v) ^ 2) *
        (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) *
        (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2) := by
  intro w4d
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have ⟨hU, _, _, _, _, _, _, _, _, _, hZ, _, _, _, _, _, _, _⟩ := n0_pos_facts hξ
  have hD8_ne := hv.2.2.1; have hD7_ne := hv.2.2.2.1
  set w1 := st1 i v; set w2 := st2 i w1; set w3 := st3 w2
  set w5a := st5a w4d; set w5b := st5b w5a
  have hw3_ge4 : ∀ k : Fin 13, 4 ≤ k.val → w3 k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w2).trans
      ((Function.update_of_ne (by intro h; subst h; omega) _ w1).trans
        (Function.update_of_ne (by intro h; subst h; omega) _ v))
  have hf3 := n0_full_congr hw3_ge4
  have h4 := coords_stage_w4d w3 (by rw [hf3.1]; exact hU.ne') (by rw [hw3_ge4 7 (by decide)]; exact (hξ 6).ne')
  dsimp only at h4
  have h5_w4d : w4d 5 = n0A v := h4.2.1.trans hf3.2.2.2.2.1
  have h6_w4d : w4d 6 = n0B v := h4.2.2.1.trans hf3.2.2.2.2.2.1
  have h7_w4d : w4d 7 = n0C v := h4.2.2.2.1.trans hf3.2.2.2.2.2.2.1
  have htail_w4d : ∀ k : Fin 13, 8 ≤ k.val → w4d k = v k := fun k hk =>
    (h4.2.2.2.2.1 k hk).trans (hw3_ge4 k (by omega))
  have ht4 := n0_tail_congr htail_w4d
  have htail_w5a : ∀ k : Fin 13, 8 ≤ k.val → w5a k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w4d).trans (htail_w4d k hk)
  have ht5a := n0_tail_congr htail_w5a
  have h6_w5a : w5a 6 = n0B v := (Function.update_of_ne (by decide) _ w4d).trans h6_w4d
  have h7_w5a : w5a 7 = n0C v := (Function.update_of_ne (by decide) _ w4d).trans h7_w4d
  have htail_w5b : ∀ k : Fin 13, 8 ≤ k.val → w5b k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w5a).trans (htail_w5a k hk)
  have ht5b := n0_tail_congr htail_w5b
  have h7_w5b : w5b 7 = n0C v := (Function.update_of_ne (by decide) _ w5a).trans h7_w5a
  have hd5a : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st5a L w4d ∧ LinearMap.det L.toLinearMap = (n0A0 v * n0B v - (n0C v) ^ 2) / (n0Z v) ^ 2 := by
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_st5a_at (w := w4d)
      (by rw [htail_w4d 8 (by decide)]; exact hξ 7) (by rw [htail_w4d 9 (by decide)]; exact hξ 8)
      (by rw [htail_w4d 10 (by decide)]; exact hξ 9) (by rw [htail_w4d 11 (by decide)]; exact hξ 10)
      (by rw [htail_w4d 12 (by decide)]; exact hξ 11)
      (by rw [h5_w4d, h6_w4d, h7_w4d]; exact hZ.ne')
    exact ⟨L, hL', by rw [hdet, ht4.2.2.2.2.2.2.2.2.1, h5_w4d, h6_w4d, h7_w4d]⟩
  have hd5b : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st5b L w5a ∧
      LinearMap.det L.toLinearMap =
        n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2 := by
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_st5b_at (w := w5a)
      (by rw [htail_w5a 8 (by decide)]; exact hξ 7) (by rw [htail_w5a 9 (by decide)]; exact hξ 8)
      (by rw [htail_w5a 10 (by decide)]; exact hξ 9) (by rw [htail_w5a 11 (by decide)]; exact hξ 10)
      (by rw [htail_w5a 12 (by decide)]; exact hξ 11)
      (by rw [h6_w5a, h7_w5a, ht5a.2.2.2.2.2.2.2.2.2.2.2.1, ht5a.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hD7_ne)
    exact ⟨L, hL', by
      rw [hdet, ht5a.2.2.2.2.2.2.2.2.1, ht5a.2.2.2.2.2.2.2.2.2.2.2.1, ht5a.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h6_w5a, h7_w5a]⟩
  have hd5c : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st5c L w5b ∧
      LinearMap.det L.toLinearMap = (n0A0 v * n0j2 v) / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2 := by
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_st5c_at (w := w5b)
      (by rw [htail_w5b 8 (by decide)]; exact hξ 7) (by rw [htail_w5b 9 (by decide)]; exact hξ 8)
      (by rw [htail_w5b 10 (by decide)]; exact hξ 9) (by rw [htail_w5b 11 (by decide)]; exact hξ 10)
      (by rw [htail_w5b 12 (by decide)]; exact hξ 11)
      (by rw [h7_w5b, ht5b.2.2.2.2.2.2.2.2.1, ht5b.2.2.2.2.2.2.2.2.2.2.2.1, ht5b.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hD8_ne)
    exact ⟨L, hL', by
      rw [hdet, ht5b.2.2.2.2.2.2.2.2.1, ht5b.2.2.2.2.2.2.2.2.2.2.2.1, ht5b.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h7_w5b]⟩
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_comp_det (hasFDerivAt_comp_det hd5a hd5b) hd5c
  refine ⟨L, hL, ?_⟩
  rw [hdet]
  generalize ((n0A0 v * n0B v - (n0C v) ^ 2) / (n0Z v) ^ 2) = a
  generalize (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) = b
  generalize (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2) = c
  ring

private lemma hasFDerivAt_st6_10_chain_det (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    let w5c := st5c (st5b (st5a (st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p (st3 (st2 i (st1 i v)))))))))))))
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (fun q => st10 (st9 (st8 (st7b (st7a (st6 q)))))) L w5c ∧
      LinearMap.det L.toLinearMap =
        (n0D4 v / n0I v ^ 2) * (1 / n0L v) * (1 / n0L v) *
        (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ^ 2) *
        (-(1 + v 12)) * ((Equiv.Perm.sign permABC : ℤ) : ℝ) := by
  intro w5c
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have ⟨hU, hL, _, _, _, _, _, _, _, _, _, _, hI, _, _, hE1, _, _⟩ := n0_pos_facts hξ
  set w1 := st1 i v; set w2 := st2 i w1; set w3 := st3 w2
  set w4d := st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p w3)))))))
  set w6 := st6 w5c; set w7a := st7a w6; set w7b := st7b w7a; set w8 := st8 w7b; set w9 := st9 w8
  have hw3_ge4 : ∀ k : Fin 13, 4 ≤ k.val → w3 k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w2).trans
      ((Function.update_of_ne (by intro h; subst h; omega) _ w1).trans
        (Function.update_of_ne (by intro h; subst h; omega) _ v))
  have h4 := coords_stage_w4d w3 (by rw [(n0_full_congr hw3_ge4).1]; exact hU.ne')
    (by rw [hw3_ge4 7 (by decide)]; exact (hξ 6).ne')
  dsimp only at h4
  have h5 := coords_stage_w5c w4d; dsimp only at h5
  have htail_w5c : ∀ k : Fin 13, 8 ≤ k.val → w5c k = v k := fun k hk =>
    (h5.2.2.2.1 k hk).trans ((h4.2.2.2.2.1 k hk).trans (hw3_ge4 k (by omega)))
  have hd6 : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st6 L w5c ∧ LinearMap.det L.toLinearMap = n0D4 v / (n0I v) ^ 2 := by
    have p := fun k : Fin 13 => hasFDerivAt_proj_apply k w5c
    have dL := (((p 11).mul (p 12)).add (p 11)).add (p 12)
    have h8 := htail_w5c 8 (by decide); have h9 := htail_w5c 9 (by decide); have h10 := htail_w5c 10 (by decide)
    have h11 := htail_w5c 11 (by decide); have h12 := htail_w5c 12 (by decide)
    let fa := fun q : Fin 13 → ℝ => q 10 * q 12
    let fb := fun q : Fin 13 → ℝ => -(q 9 * (q 10 + n0L q))
    let fc := fun q : Fin 13 → ℝ => n0L q + q 9 * q 10 + q 9 * (q 11 + 1) + q 10 * (q 11 + q 12)
    let fd := fun q : Fin 13 → ℝ => q 10 * (n0L q + q 9 * (q 11 + 1))
    have dfa := (p 10).mul (p 12)
    have dfb := ((p 9).mul ((p 10).add dL)).neg
    have dfc := ((dL.add ((p 9).mul (p 10))).add ((p 9).mul ((p 11).add (hasFDerivAt_const 1 w5c)))).add ((p 10).mul ((p 11).add (p 12)))
    have dfd := (p 10).mul (dL.add ((p 9).mul ((p 11).add (hasFDerivAt_const 1 w5c))))
    have hd_I : fc w5c * w5c 8 + fd w5c = n0I v := by dsimp [fc, fd, n0I, polyI, n0L]; rw [h8, h9, h10, h11, h12]; ring
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 8 fa fb fc fd dfa dfb dfc dfd
      (by simp) (by simp) (by simp) (by simp) (by rw [hd_I]; exact hI.ne')
    refine ⟨L, hL'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      simp [st6, fa, fb, fc, fd, n0H, polyH, n0I, polyI, n0L]; ring), ?_⟩
    rw [hdet, hd_I]; congr 1
    have hb := bracket_HI_eq_D4 (v 9) (v 10) (v 11) (v 12)
    simp only [bracket] at hb
    dsimp [fa, fb, fc, fd, n0D4, n0L]; rw [h9, h10, h11, h12, ← hb]; ring
  have h9_w6 : w6 9 = v 9 := (Function.update_of_ne (by decide) _ w5c).trans (htail_w5c 9 (by decide))
  have h10_w6 : w6 10 = v 10 := (Function.update_of_ne (by decide) _ w5c).trans (htail_w5c 10 (by decide))
  have h11_w6 : w6 11 = v 11 := (Function.update_of_ne (by decide) _ w5c).trans (htail_w5c 11 (by decide))
  have h12_w6 : w6 12 = v 12 := (Function.update_of_ne (by decide) _ w5c).trans (htail_w5c 12 (by decide))
  have hLw6 : n0L w6 = n0L v := by simp only [n0L, h11_w6, h12_w6]
  have hd7a : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st7a L w6 ∧ LinearMap.det L.toLinearMap = 1 / n0L v := by
    have p := fun k : Fin 13 => (hasFDerivAt_proj_apply k w6).differentiableAt
    have dL := (((p 11).mul (p 12)).add (p 11)).add (p 12)
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_update_div_const n0L dL
      (fun t => by dsimp only [n0L, polyL]; rw [Function.update_of_ne (by decide : (11 : Fin 13) ≠ 9), Function.update_of_ne (by decide : (12 : Fin 13) ≠ 9)])
      (by rw [hLw6]; exact hL.ne')
    exact ⟨L, hL', by rw [hdet, hLw6]⟩
  have h10_w7a : w7a 10 = v 10 := (Function.update_of_ne (by decide) _ w6).trans h10_w6
  have h11_w7a : w7a 11 = v 11 := (Function.update_of_ne (by decide) _ w6).trans h11_w6
  have h12_w7a : w7a 12 = v 12 := (Function.update_of_ne (by decide) _ w6).trans h12_w6
  have hLw7a : n0L w7a = n0L v := by simp only [n0L, h11_w7a, h12_w7a]
  have hd7b : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st7b L w7a ∧ LinearMap.det L.toLinearMap = 1 / n0L v := by
    have p := fun k : Fin 13 => (hasFDerivAt_proj_apply k w7a).differentiableAt
    have dL := (((p 11).mul (p 12)).add (p 11)).add (p 12)
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_update_div_const n0L dL
      (fun t => by dsimp only [n0L, polyL]; rw [Function.update_of_ne (by decide : (11 : Fin 13) ≠ 10), Function.update_of_ne (by decide : (12 : Fin 13) ≠ 10)])
      (by rw [hLw7a]; exact hL.ne')
    exact ⟨L, hL', by rw [hdet, hLw7a]⟩
  have h9_w7b : w7b 9 = v 9 / n0L v := by
    have a : w7b 9 = w7a 9 := Function.update_of_ne (by decide) _ w7a
    rw [a, show w7a 9 = w6 9 / n0L w6 from Function.update_self 9 _ w6, h9_w6, hLw6]
  have h10_w7b : w7b 10 = v 10 / n0L v := by
    rw [show w7b 10 = w7a 10 / n0L w7a from Function.update_self 10 _ w7a, h10_w7a, hLw7a]
  have h11_w7b : w7b 11 = v 11 := (Function.update_of_ne (by decide) _ w7a).trans h11_w7a
  have h12_w7b : w7b 12 = v 12 := (Function.update_of_ne (by decide) _ w7a).trans h12_w7a
  have hd8 : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st8 L w7b ∧
      LinearMap.det L.toLinearMap = polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) /
        (polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12)) ^ 2 := by
    have p := fun k : Fin 13 => hasFDerivAt_proj_apply k w7b
    let fa := fun q : Fin 13 → ℝ => q 12 + 1
    let fb := fun q : Fin 13 → ℝ => q 12
    let fc := fun q : Fin 13 → ℝ => (q 10) ^ 2 * q 12 * q 9 + q 9 * (1 + q 10) * (q 9 * q 10 * (q 12 + 1) + q 9 + q 10)
    let fd := fun q : Fin 13 → ℝ => (q 10) ^ 2 * q 12 * (1 + q 9) + q 9 * (1 + q 10) * (1 + q 9 * q 10 * q 12 + q 9 + q 10 * q 12)
    have dfa := (p 12).add (hasFDerivAt_const 1 w7b)
    have dfb := p 12
    have dfc := (((p 10).pow 2).mul (p 12) |>.mul (p 9)).add (((p 9).mul ((hasFDerivAt_const 1 w7b).add (p 10))).mul
      ((((p 9).mul (p 10) |>.mul ((p 12).add (hasFDerivAt_const 1 w7b))).add (p 9)).add (p 10)))
    have dfd := (((p 10).pow 2).mul (p 12) |>.mul ((hasFDerivAt_const 1 w7b).add (p 9))).add (((p 9).mul ((hasFDerivAt_const 1 w7b).add (p 10))).mul
      (((((hasFDerivAt_const 1 w7b).add (((p 9).mul (p 10)).mul (p 12))).add (p 9)).add ((p 10).mul (p 12)))))
    have hd_E : fc w7b * w7b 11 + fd w7b = polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) := by
      dsimp [fc, fd, polyE1, polyL]; rw [h9_w7b, h10_w7b, h11_w7b, h12_w7b]; ring
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_fracLin_update 11 fa fb fc fd dfa dfb dfc dfd
      (by simp) (by simp) (by simp) (by simp) (by rw [hd_E]; exact hE1.ne')
    refine ⟨L, hL'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      simp [st8, fa, fb, fc, fd, n0L, polyL, polyE1]; congr 2 <;> ring), ?_⟩
    rw [hdet, hd_E]; congr 1
    have hb := bracket_LE1_eq_Pstar (v 9 / n0L v) (v 10 / n0L v) (v 12)
    simp only [bracket] at hb
    dsimp [fa, fb, fc, fd]; rw [h9_w7b, h10_w7b, h12_w7b, ← hb]
  have hd9 : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st9 L w8 ∧ LinearMap.det L.toLinearMap = -(1 + v 12) := by
    have h12' : w8 12 = v 12 := (Function.update_of_ne (by decide) _ w7b).trans h12_w7b
    obtain ⟨L3, hL3, hd30⟩ := hasFDerivAt_finalABC_det (w8 9) (w8 10) (w8 12)
    obtain ⟨L, hL', hdet⟩ := hasFDerivAt_update3_block_det (n := 13) (i₀ := 9) (i₁ := 10) (i₂ := 12)
      (by decide) (by decide) (by decide)
      (fun q : Fin 3 → ℝ => ![1 + (1 + q 2) * q 1, 1 + q 0, q 2]) w8 hL3
    exact ⟨L, by simpa [st9] using hL', by rw [hdet, hd30, h12']⟩
  have hd10 : ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt st10 L w9 ∧ LinearMap.det L.toLinearMap = ((Equiv.Perm.sign permABC : ℤ) : ℝ) :=
    hasFDerivAt_perm_det permABC w9
  have h1 := hasFDerivAt_comp_det (hasFDerivAt_comp_det (hasFDerivAt_comp_det
    (hasFDerivAt_comp_det (hasFDerivAt_comp_det hd6 hd7a) hd7b) hd8) hd9) hd10
  obtain ⟨L, hL', hdet⟩ := h1
  exact ⟨L, hL', by rw [hdet]; ring⟩

/-! ## Headline 13D absolute Jacobian determinant theorem -/

private lemma hd12_alg (i : Fin 3) (τ f0v f2v f3v f4v u w φ mη p0 ΔV : ℝ)
    (h2 : f2v ≠ 0) (h3 : f3v ≠ 0) (h4 : f4v ≠ 0) (hφ : φ ≠ 0) (hw : w ≠ 0) (hsum : φ = u + w) :
    |(match i with
      | 0 => -(u * (u + w)) / f2v ^ 2
      | 1 => -(w * (u + w)) / f3v ^ 2
      | 2 => u * w / f4v ^ 2) *
     (match i with
      | 0 => -p0 ^ 2 * mη * ΔV / φ ^ 2
      | 1 => -p0 ^ 2 * mη * ΔV / w ^ 2
      | 2 => -p0 ^ 2 * mη * ΔV / w ^ 2) *
     (f0v * (![f2v, f3v, f4v] i) * τ)| =
    |τ * (f0v / ![f2v, f3v, f4v] i) * sectorR' i u w * mη * p0 ^ 2 * ΔV| := by
  fin_cases i
  · change |-(u * (u + w)) / f2v ^ 2 * (-p0 ^ 2 * mη * ΔV / φ ^ 2) * (f0v * f2v * τ)| =
        |τ * (f0v / f2v) * (u / (u + w)) * mη * p0 ^ 2 * ΔV|
    rw [← hsum]; congr 1; field_simp [h2, hφ]
  · change |-(w * (u + w)) / f3v ^ 2 * (-p0 ^ 2 * mη * ΔV / w ^ 2) * (f0v * f3v * τ)| =
        |τ * (f0v / f3v) * ((u + w) / w) * mη * p0 ^ 2 * ΔV|
    congr 1; field_simp [h3, hw]
  · change |u * w / f4v ^ 2 * (-p0 ^ 2 * mη * ΔV / w ^ 2) * (f0v * f4v * τ)| =
        |τ * (f0v / f4v) * (u / w) * mη * p0 ^ 2 * ΔV|
    have : u * w / f4v ^ 2 * (-p0 ^ 2 * mη * ΔV / w ^ 2) * (f0v * f4v * τ) =
        -(τ * (f0v / f4v) * (u / w) * mη * p0 ^ 2 * ΔV) := by field_simp [h4, hw]
    rw [this, abs_neg]

private lemma hcore_alg (U p M Z αγ A0B D7 D8 C A0 j2 L E1 Pstar w1 H I : ℝ)
    (hp : p ≠ 0) (hU : U ≠ 0) (hZ : Z ≠ 0) (hD7 : D7 ≠ 0) (hD8 : D8 ≠ 0)
    (hI : I ≠ 0) (hL : L ≠ 0) (hE1 : E1 ≠ 0)
    (hHI1 : M * j2 = H) (hHI2 : M * A0 = I) :
    (U * p * M * Z) ^ 2 * (D7 / Z) *
      ((p ^ 2)⁻¹ * (1 / U ^ 3) * αγ * (A0B / Z ^ 2) *
        (C * D8 / D7 ^ 2) * (A0 * j2 / D8 ^ 2) *
        (L ^ 3 * E1 / I ^ 2) * (1 / L) * (1 / L) *
        (Pstar / E1 ^ 2) * w1) =
    (1 / U) * (αγ / Z) * (A0B / D7) * (C / D8) * (H / I) * (L / E1) * (w1 * Pstar) := by
  rw [← hHI1, ← hHI2]
  have hM0 : M ≠ 0 := left_ne_zero_of_mul (hHI2.symm ▸ hI)
  have hA00 : A0 ≠ 0 := right_ne_zero_of_mul (hHI2.symm ▸ hI)
  field_simp

theorem normalCoordMap_hasFDerivAt_abs_det (i : Fin 3) {v : Fin 13 → ℝ}
    (hv : v ∈ sectorGoodDomain13 i) :
    let y := normalCoordMap i v
    ∃ L : (Fin 13 → ℝ) →L[ℝ] (Fin 13 → ℝ),
      HasFDerivAt (normalCoordMap i) L v ∧
      |LinearMap.det L.toLinearMap| =
        |y 0 * y 1 * y 2 * y 3 * y 4 * y 5 * y 6 * y 7 * y 8 * y 9 *
          quarticJ (y 10) (y 11) (y 12)| /
        (f0ξ (Fin.tail v) * fVecξ (Fin.tail v) i * v 0) := by
  intro y
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have hy := extend13_pos hξ
  have ⟨hU, hL, hS, hM, _, _, _, _, _, _, hZ, _, hI, _, _, hE1, _, _⟩ := n0_pos_facts hξ
  have hD8_ne := hv.2.2.1; have hD7_ne := hv.2.2.2.1
  have hHI := eq_HI (v 8) (v 9) (v 10) (v 11) (v 12) (hξ 7).ne' (hξ 8).ne' (hξ 9).ne' hL.ne' hS.ne'
  have hφ_pos := phiK_pos hy; have hv_pos := vK_pos hy
  have hf0_pos := f0_pos hy; have hf2_pos := f2_pos hy; have hf3_pos := f3_pos hy; have hf4_pos := f4_pos hy
  have hτ_pos : 0 < v 0 := lt_trans one_pos (tau_gt_one_of_mem_sectorDomain13 hv.1)
  have hφ_sum := phiK_eq_add_uv (extend13 v)
  have ⟨hphiN0_eq, _, _, _, _⟩ := network_N0_all hy (extend13_fifteen v)
  simp only [extend13_six, extend13_seven, extend13_eight,
    extend13_nine, extend13_ten, extend13_eleven, extend13_twelve, extend13_thirteen,
    extend13_fourteen] at hphiN0_eq
  have hd1 := hasFDerivAt_st1_det i hv
  have hd2 := hasFDerivAt_st2_det i hv
  have hd3 := hasFDerivAt_st3_det i hv
  have hd4 := hasFDerivAt_st4_chain_det i hv
  have hd5 := hasFDerivAt_st5_chain_det i hv
  have hd6 := hasFDerivAt_st6_10_chain_det i hv
  have hcomp := hasFDerivAt_comp_det
    (hasFDerivAt_comp_det (hasFDerivAt_comp_det (hasFDerivAt_comp_det (hasFDerivAt_comp_det hd1 hd2) hd3) hd4) hd5) hd6
  obtain ⟨L, hL', hdet⟩ := hcomp
  refine ⟨L, hL', ?_⟩
  rw [hdet]
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12⟩ := normalCoordMap_coords i hξ
  have hs1 : |((Equiv.Perm.sign permRSTP : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign permRSTP) with h | h <;> simp [h]
  have hs2 : |((Equiv.Perm.sign permABC : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign permABC) with h | h <;> simp [h]
  have hJ : quarticJ (y 10) (y 11) (y 12) = (1 + v 12) * polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) := by
    rw [show y 10 = _ from hy10, show y 11 = _ from hy11, show y 12 = _ from hy12]; exact quartic_eq_Pstar (v 9 / n0L v) (v 10 / n0L v) (v 12)
  have hD4_sc : n0D4 v = (n0L v) ^ 3 * polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) := by
    have hsc := D4_scaling (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12)
    simpa only [n0D4, n0L, mul_div_cancel₀ _ hL.ne'] using hsc
  have hd12 : |st1Det i v * st2Det i v * (f0 (extend13 v) * fVec13 v i * v 0)| =
      |y 0 * y 1 * y 2 * y 3 * (phiN0 (extend13 v)) ^ 2 * n0ΔV v| := by
    rw [show y 0 = _ from hy0, show y 1 = _ from hy1, show y 2 = _ from hy2, show y 3 = _ from hy3]
    exact hd12_alg i (v 0) (f0 (extend13 v)) (f2 (extend13 v)) (f3 (extend13 v)) (f4 (extend13 v))
      (uK (extend13 v)) (vK (extend13 v)) (phiK (extend13 v)) (v 3 + n0η v) (phiN0 (extend13 v))
      (n0ΔV v) hf2_pos.ne' hf3_pos.ne' hf4_pos.ne' hφ_pos.ne' hv_pos.ne' hφ_sum
  have hphiN0_clean : phiN0 (extend13 v) = n0U v * v 7 * n0M v * n0Z v := hphiN0_eq
  have hcore : (phiN0 (extend13 v)) ^ 2 * n0ΔV v *
      ((v 7 ^ 2)⁻¹ * (1 / n0U v ^ 3) * (n0α v + n0γ v) *
       ((n0A0 v * n0B v - n0C v ^ 2) / n0Z v ^ 2) *
       (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) *
       (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2) *
       (n0D4 v / n0I v ^ 2) * (1 / n0L v) * (1 / n0L v) *
       (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ^ 2) *
       (1 + v 12)) =
      y 4 * y 5 * y 6 * y 7 * y 8 * y 9 * quarticJ (y 10) (y 11) (y 12) := by
    rw [hphiN0_clean, show y 4 = _ from hy4, show y 5 = _ from hy5, show y 6 = _ from hy6,
      show y 7 = _ from hy7, show y 8 = _ from hy8, show y 9 = _ from hy9, hJ, hD4_sc]
    exact hcore_alg (n0U v) (v 7) (n0M v) (n0Z v) (n0α v + n0γ v)
      (n0A0 v * n0B v - n0C v ^ 2) (n0B v * n0j1 v + n0C v * n0j2 v)
      (n0A0 v * n0j2 v + n0C v * n0j1 v) (n0C v) (n0A0 v) (n0j2 v) (n0L v)
      (polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12))
      (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12)) (1 + v 12) (n0H v) (n0I v)
      (hξ 6).ne' hU.ne' hZ.ne' hD7_ne hD8_ne hI.ne' hL.ne' hE1.ne' hHI.1 hHI.2
  have hpos_den : 0 < f0 (extend13 v) * fVec13 v i * v 0 := by
    fin_cases i <;> dsimp [fVec13] <;> positivity
  have hf0_eq : f0ξ (Fin.tail v) = f0 (extend13 v) := rfl
  have hfi_eq : fVecξ (Fin.tail v) i = fVec13 v i := by fin_cases i <;> rfl
  rw [hf0_eq, hfi_eq, eq_div_iff hpos_den.ne', ← abs_of_pos hpos_den, ← abs_mul]
  rw [show (_ * (f0 (extend13 v) * fVec13 v i * v 0)) =
      st1Det i v * st2Det i v * 1 *
        (1 * -(v 7 ^ 2)⁻¹ * (1 / n0U v ^ 3) * 1 * ((Equiv.Perm.sign permRSTP : ℤ) : ℝ) * -(n0α v + n0γ v) * 1 * 1 * 1) *
        ((n0A0 v * n0B v - n0C v ^ 2) / n0Z v ^ 2 *
          (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) *
          (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2)) *
        (n0D4 v / n0I v ^ 2 * (1 / n0L v) * (1 / n0L v) *
          (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ^ 2) *
          -(1 + v 12) * ((Equiv.Perm.sign permABC : ℤ) : ℝ)) *
        (f0 (extend13 v) * fVec13 v i * v 0) by
      generalize st1Det i v = g1; generalize st2Det i v = g2
      generalize (1 * -(v 7 ^ 2)⁻¹ * (1 / n0U v ^ 3) * 1 * ((Equiv.Perm.sign permRSTP : ℤ) : ℝ) * -(n0α v + n0γ v) * 1 * 1 * 1) = g4
      generalize ((n0A0 v * n0B v - n0C v ^ 2) / n0Z v ^ 2 *
          (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) *
          (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2)) = g5
      generalize (n0D4 v / n0I v ^ 2 * (1 / n0L v) * (1 / n0L v) *
          (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ^ 2) *
          -(1 + v 12) * ((Equiv.Perm.sign permABC : ℤ) : ℝ)) = g6
      generalize (f0 (extend13 v) * fVec13 v i * v 0) = gd
      ring]
  calc |st1Det i v * st2Det i v * 1 *
          (1 * -(v 7 ^ 2)⁻¹ * (1 / n0U v ^ 3) * 1 * ((Equiv.Perm.sign permRSTP : ℤ) : ℝ) * -(n0α v + n0γ v) * 1 * 1 * 1) *
          ((n0A0 v * n0B v - n0C v ^ 2) / n0Z v ^ 2 *
            (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) *
            (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2)) *
          (n0D4 v / n0I v ^ 2 * (1 / n0L v) * (1 / n0L v) *
            (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ^ 2) *
            -(1 + v 12) * ((Equiv.Perm.sign permABC : ℤ) : ℝ)) *
          (f0 (extend13 v) * fVec13 v i * v 0)|
      = |st1Det i v * st2Det i v * (f0 (extend13 v) * fVec13 v i * v 0)| *
        |(v 7 ^ 2)⁻¹ * (1 / n0U v ^ 3) * (n0α v + n0γ v) *
          ((n0A0 v * n0B v - n0C v ^ 2) / n0Z v ^ 2) *
          (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) *
          (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2) *
          (n0D4 v / n0I v ^ 2) * (1 / n0L v) * (1 / n0L v) *
          (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ^ 2) *
          (1 + v 12)| := by
        simp only [mul_one, one_mul, abs_mul, abs_neg, hs1, hs2]; ring
    _ = |y 0 * y 1 * y 2 * y 3 * (phiN0 (extend13 v)) ^ 2 * n0ΔV v| *
        |(v 7 ^ 2)⁻¹ * (1 / n0U v ^ 3) * (n0α v + n0γ v) *
          ((n0A0 v * n0B v - n0C v ^ 2) / n0Z v ^ 2) *
          (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) *
          (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2) *
          (n0D4 v / n0I v ^ 2) * (1 / n0L v) * (1 / n0L v) *
          (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ^ 2) *
          (1 + v 12)| := by rw [hd12]
    _ = |y 0 * y 1 * y 2 * y 3 *
          ((phiN0 (extend13 v)) ^ 2 * n0ΔV v *
            ((v 7 ^ 2)⁻¹ * (1 / n0U v ^ 3) * (n0α v + n0γ v) *
              ((n0A0 v * n0B v - n0C v ^ 2) / n0Z v ^ 2) *
              (n0C v * (n0A0 v * n0j2 v + n0C v * n0j1 v) / (n0B v * n0j1 v + n0C v * n0j2 v) ^ 2) *
              (n0A0 v * n0j2 v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ^ 2) *
              (n0D4 v / n0I v ^ 2) * (1 / n0L v) * (1 / n0L v) *
              (polyPstar (v 9 / n0L v) (v 10 / n0L v) (v 12) / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ^ 2) *
              (1 + v 12)))| := by
        rw [← abs_mul]; congr 1; simp only [mul_assoc]
    _ = |y 0 * y 1 * y 2 * y 3 * y 4 * y 5 * y 6 * y 7 * y 8 * y 9 *
          quarticJ (y 10) (y 11) (y 12)| := by
        rw [hcore]; congr 1; simp only [mul_assoc]

end P837Formal.NormalFormIntegral
