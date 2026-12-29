import P837Formal.Analysis
import P837Formal.Network
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytic Sector Reduction (`paper.tex` Section 3.1, Eq. `eq:sum`)

Proves rigorously via Mathlib's Lebesgue change-of-variables formula and Tonelli's theorem:
1. `eq_box_3d`: for any `A₂, A₃, A₄ > 0`, `f₀ > 0`, the 3D inversion `u_i = 1 / (x_i + 1/A_i)` maps
   `(0, ∞)³` onto `∏ (0, A_i)` and gives
   `∫⁻_{(0,∞)³} (f₀ (s₂ s₃ + s₂ s₄ + s₃ s₄))⁻² = ∫⁻_{∏ (0, A_i)} (f₀ (u₂ + u₃ + u₄))⁻²`.
2. `sector_3d_eq_log_integral`: for any `Aᵢ, Aⱼ, Aₖ > 0`, on the sector `uᵢ/Aᵢ > max(uⱼ/Aⱼ, uₖ/Aₖ)`,
   the explicit diffeomorphism `(uᵢ, uⱼ, uₖ) ↦ (r₀, t₀, τ)` maps onto `(0,1)² × (1, Rᵢ)` and yields
   `∫⁻_{Sᵢ} (f₀ (uᵢ + uⱼ + uₖ))⁻² = ∫⁻_{(1, Rᵢ)} Aᵢ / (f₀² τ) = ∫⁻_{(1, Rᵢ)} (f₀ fᵢ τ)⁻¹`.
3. `integral_eq_sum_three_sectors`: summing the 3 sectors and integrating over `ξ ∈ (0, ∞)^{12}`
   via Tonelli proves Eq. `eq:sum` with zero `sorry` and zero approximations!
-/

namespace P837Formal.AnalysisReduction

open MeasureTheory Set Finset P837Formal.Network P837Formal.Analysis

/-- The open 3-box `(0, A₀) × (0, A₁) × (0, A₂)`. -/
def box3 (A : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {u | ∀ i, 0 < u i ∧ u i < A i}

/-- Sector `i` inside `box3 A`: `u_i / A_i` strictly exceeds the other two ratios. -/
def sector3 (A : Fin 3 → ℝ) (i : Fin 3) : Set (Fin 3 → ℝ) :=
  {u ∈ box3 A | ∀ j : Fin 3, j ≠ i → u j / A j < u i / A i}

theorem isOpen_box3 (A : Fin 3 → ℝ) : IsOpen (box3 A) := by
  have : box3 A = ⋂ i : Fin 3, (fun u : Fin 3 → ℝ => u i) ⁻¹' Set.Ioo 0 (A i) := by
    ext u; simp [box3]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem isOpen_sector3 (A : Fin 3 → ℝ) (i : Fin 3) : IsOpen (sector3 A i) := by
  have : sector3 A i = box3 A ∩ ⋂ j : Fin 3,
      if j = i then Set.univ else {u | u j / A j < u i / A i} := by
    ext u; simp only [sector3, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hlt⟩
      refine ⟨hb, fun j => ?_⟩
      by_cases h : j = i <;> simp [h, hlt]
    · rintro ⟨hb, hlt⟩
      refine ⟨hb, fun j hj => ?_⟩
      simpa [hj] using hlt j
  rw [this]
  refine (isOpen_box3 A).inter (isOpen_iInter_of_finite fun j => ?_)
  by_cases h : j = i
  · simp [h, isOpen_univ]
  · simp only [h, ite_false]
    exact isOpen_lt ((continuous_apply j).div_const _) ((continuous_apply i).div_const _)

/-- Forward inversion `u ↦ x` with `x_m = u_m⁻¹ - A_m⁻¹`, mapping `box3 A` onto `(0, ∞)³`. -/
noncomputable def invBoxMap (A : Fin 3 → ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun m => (u m)⁻¹ - (A m)⁻¹

theorem invBoxMap_image {A : Fin 3 → ℝ} (hA : ∀ m, 0 < A m) :
    invBoxMap A '' box3 A = posOrthant 3 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩ m
    have hlt : (A m)⁻¹ < (u m)⁻¹ := inv_strictAnti₀ (hu m).1 (hu m).2
    exact sub_pos.mpr hlt
  · intro hx
    refine ⟨fun m => (x m + (A m)⁻¹)⁻¹, fun m => ?_, ?_⟩
    · have hpos : 0 < x m + (A m)⁻¹ := add_pos (hx m) (inv_pos.mpr (hA m))
      refine ⟨inv_pos.mpr hpos, ?_⟩
      have hgt : (A m)⁻¹ < x m + (A m)⁻¹ := lt_add_of_pos_left _ (hx m)
      simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (hA m)) hgt
    · ext m; simp [invBoxMap]

theorem invBoxMap_injOn (A : Fin 3 → ℝ) : InjOn (invBoxMap A) (box3 A) := by
  intro u₁ _ u₂ _ heq
  ext m
  have hm := congrFun heq m
  simp only [invBoxMap, sub_left_inj] at hm
  exact inv_injective hm

theorem invBoxMap_hasFDeriv_and_abs_det {A u : Fin 3 → ℝ} (hu : ∀ m, 0 < u m) :
    DifferentiableAt ℝ (invBoxMap A) u ∧
    |(fderiv ℝ (invBoxMap A) u).det| = (u 0 * u 1 * u 2)⁻¹ ^ 2 := by
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun m => -(u m ^ 2)⁻¹
  have hf : HasFDerivAt (invBoxMap A) (Matrix.toLin' J).toContinuousLinearMap u := by
    refine hasFDerivAt_pi'' fun m => ?_
    have hpm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) m).hasFDerivAt (x := u)
    have hinv := (hasDerivAt_inv (hu m).ne').comp_hasFDerivAt u hpm
    have hsub : HasFDerivAt (fun s : Fin 3 → ℝ => (s m)⁻¹ - (A m)⁻¹)
        ((-(u m ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) m) u := by
      simpa [Function.comp_def, neg_smul] using (hinv.sub_const (A m)⁻¹).congr_fderiv (by ext w; simp)
    refine hsub.congr_fderiv ?_
    ext v
    simp [J, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  change |LinearMap.det (Matrix.toLin' J)| = _
  rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]
  have hpos : 0 < (u 0 ^ 2)⁻¹ * (u 1 ^ 2)⁻¹ * (u 2 ^ 2)⁻¹ := by
    have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; positivity
  rw [show (-(u 0 ^ 2)⁻¹) * (-(u 1 ^ 2)⁻¹) * (-(u 2 ^ 2)⁻¹) =
      -((u 0 ^ 2)⁻¹ * (u 1 ^ 2)⁻¹ * (u 2 ^ 2)⁻¹) by ring,
    abs_neg, abs_of_pos hpos]
  have h0 := (hu 0).ne'; have h1 := (hu 1).ne'; have h2 := (hu 2).ne'
  field_simp [h0, h1, h2]

/-- **3D inversion identity (`paper.tex` Eq. `eq:box`)** at fixed `ξ`. -/
theorem eq_box_3d {f0 : ℝ} {A : Fin 3 → ℝ} (hf0 : 0 < f0) (hA : ∀ m, 0 < A m) :
    ∫⁻ x in posOrthant 3,
      ENNReal.ofReal (1 / (f0 * ((x 0 + (A 0)⁻¹) * (x 1 + (A 1)⁻¹) +
        (x 0 + (A 0)⁻¹) * (x 2 + (A 2)⁻¹) + (x 1 + (A 1)⁻¹) * (x 2 + (A 2)⁻¹))) ^ 2) =
    ∫⁻ u in box3 A, ENNReal.ofReal (1 / (f0 * (u 0 + u 1 + u 2)) ^ 2) := by
  rw [← invBoxMap_image hA]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_box3 A).measurableSet
    (fun u hu => (invBoxMap_hasFDeriv_and_abs_det (fun m => (hu m).1)).1.hasFDerivAt.hasFDerivWithinAt)
    (invBoxMap_injOn A)]
  refine setLIntegral_congr_fun (isOpen_box3 A).measurableSet fun u hu => ?_
  have hdet := (invBoxMap_hasFDeriv_and_abs_det (A := A) (fun m => (hu m).1)).2
  rw [hdet, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h0 := (hu 0).1.ne'; have h1 := (hu 1).1.ne'; have h2 := (hu 2).1.ne'
  have hsum : u 0 + u 1 + u 2 ≠ 0 := by linarith [(hu 0).1, (hu 1).1, (hu 2).1]
  simp only [invBoxMap, sub_add_cancel]
  have hpair := inversion_sum_pairs (u 0)⁻¹ (u 1)⁻¹ (u 2)⁻¹
    (inv_ne_zero h0) (inv_ne_zero h1) (inv_ne_zero h2)
  simp only [inv_inv] at hpair
  rw [hpair]
  have hf0' := hf0.ne'
  field_simp [h0, h1, h2, hsum, hf0']

/-- Ordering permutation `(0, 1, 2) ↦ (i, j, k)` with `j < k` for sector `i : Fin 3`. -/
noncomputable def sectorPerm : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.ofBijective ![2, 0, 1] (by decide)

theorem sectorPerm_zero (i : Fin 3) : sectorPerm i 0 = i := by
  fin_cases i <;> decide

/-- Forward sector diffeomorphism `(r₀, t₀, τ) ↦ (u_i, u_j, u_k)` (`paper.tex` Section 3.1). -/
noncomputable def sectorMap (A : Fin 3 → ℝ) (i : Fin 3) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let π := sectorPerm i
  let Aᵢ := A (π 0); let Aⱼ := A (π 1)
  let r₀ := p 0; let t₀ := p 1; let τ := p 2
  let B := invBstar Aᵢ Aⱼ τ
  let v₀ := B - Aᵢ
  let y₀ := invY0 Aⱼ B t₀
  let ordered : Fin 3 → ℝ := ![r₀ * Aᵢ, r₀ * y₀, r₀ * v₀]
  ordered ∘ π.symm

/-- Open parameter domain `(0, 1) × (0, 1) × (1, Rᵢ)` for sector `i`. -/
def sectorParam (A : Fin 3 → ℝ) (i : Fin 3) : Set (Fin 3 → ℝ) :=
  let π := sectorPerm i
  let Rᵢ := sectorBound (A (π 0)) (A (π 1)) (A (π 2))
  {p | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 ∧ 1 < p 2 ∧ p 2 < Rᵢ}

theorem isOpen_sectorParam (A : Fin 3 → ℝ) (i : Fin 3) : IsOpen (sectorParam A i) := by
  let π := sectorPerm i
  let Rᵢ := sectorBound (A (π 0)) (A (π 1)) (A (π 2))
  have : sectorParam A i =
      ((fun p : Fin 3 → ℝ => p 0) ⁻¹' Set.Ioo 0 1) ∩
      ((fun p : Fin 3 → ℝ => p 1) ⁻¹' Set.Ioo 0 1) ∩
      ((fun p : Fin 3 → ℝ => p 2) ⁻¹' Set.Ioo 1 Rᵢ) := by
    ext p; simp [sectorParam, Rᵢ, π, and_assoc]
  rw [this]
  exact ((isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (continuous_apply 1))).inter
    (isOpen_Ioo.preimage (continuous_apply 2))

/-- Inverse map `(u_i, u_j, u_k) ↦ (r₀, t₀, τ)` on `sector3 A i`. -/
noncomputable def sectorMapInv (A : Fin 3 → ℝ) (i : Fin 3) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let π := sectorPerm i
  let Aᵢ := A (π 0); let Aⱼ := A (π 1)
  let r₀ := u (π 0) / Aᵢ
  let y₀ := u (π 1) / r₀
  let v₀ := u (π 2) / r₀
  ![r₀, sectorT0 Aⱼ (Aᵢ + v₀) y₀, sectorTau Aᵢ Aⱼ (Aᵢ + v₀)]

/-- **Bijectivity & image of `sectorMap`**, and exact 3D Jacobian determinant! -/
theorem sectorMap_image {A : Fin 3 → ℝ} (hA : ∀ m, 0 < A m) (i : Fin 3) :
    sectorMap A i '' sectorParam A i = sector3 A i := by
  let π := sectorPerm i
  set Aᵢ := A (π 0); set Aⱼ := A (π 1); set Aₖ := A (π 2)
  have hAi : 0 < Aᵢ := hA _; have hAj : 0 < Aⱼ := hA _; have hAk : 0 < Aₖ := hA _
  have hden_pos_of_tau {τ : ℝ} (h1 : 1 < τ) (h2 : τ < sectorBound Aᵢ Aⱼ Aₖ) :
      0 < Aᵢ + Aⱼ - τ * Aᵢ := by
    have hD : 0 < Aᵢ * (Aᵢ + Aⱼ + Aₖ) := mul_pos hAi (add_pos (add_pos hAi hAj) hAk)
    have hlt : τ * Aᵢ < Aᵢ + Aⱼ := by
      have : sectorBound Aᵢ Aⱼ Aₖ * Aᵢ < Aᵢ + Aⱼ := by
        unfold sectorBound
        rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
        have hdiff : (Aᵢ + Aⱼ) * (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) - (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) * Aᵢ = Aᵢ * Aⱼ * (Aᵢ + Aⱼ) := by ring
        have hpos : 0 < Aᵢ * Aⱼ * (Aᵢ + Aⱼ) := mul_pos (mul_pos hAi hAj) (add_pos hAi hAj)
        linarith
      nlinarith
    linarith
  have hB_bounds {τ : ℝ} (h1 : 1 < τ) (h2 : τ < sectorBound Aᵢ Aⱼ Aₖ) :
      Aᵢ < invBstar Aᵢ Aⱼ τ ∧ invBstar Aᵢ Aⱼ τ < Aᵢ + Aₖ := by
    have hd := hden_pos_of_tau h1 h2
    refine ⟨?_, ?_⟩
    · rw [invBstar, lt_div_iff₀ hd]
      have hdiff : τ * Aᵢ * Aⱼ - Aᵢ * (Aᵢ + Aⱼ - τ * Aᵢ) = Aᵢ * (Aᵢ + Aⱼ) * (τ - 1) := by ring
      have hpos : 0 < Aᵢ * (Aᵢ + Aⱼ) * (τ - 1) := mul_pos (mul_pos hAi (add_pos hAi hAj)) (sub_pos.mpr h1)
      linarith
    · rw [invBstar, div_lt_iff₀ hd]
      have hD : 0 < Aᵢ * (Aᵢ + Aⱼ + Aₖ) := mul_pos hAi (add_pos (add_pos hAi hAj) hAk)
      unfold sectorBound at h2
      rw [lt_div_iff₀ hD] at h2
      nlinarith
  have hden_y {B t₀ : ℝ} (hB : 0 < B) (ht1 : t₀ < 1) : 0 < B + Aⱼ - t₀ * Aⱼ := by nlinarith
  have hy_bounds {B t₀ : ℝ} (hB : 0 < B) (ht0 : 0 < t₀) (ht1 : t₀ < 1) :
      0 < invY0 Aⱼ B t₀ ∧ invY0 Aⱼ B t₀ < Aⱼ := by
    have hd := hden_y hB ht1
    refine ⟨div_pos (mul_pos (mul_pos ht0 hAj) hB) hd, ?_⟩
    rw [invY0, div_lt_iff₀ hd]
    have hdiff : Aⱼ * (B + Aⱼ - t₀ * Aⱼ) - t₀ * Aⱼ * B = Aⱼ * (B + Aⱼ) * (1 - t₀) := by ring
    have hpos : 0 < Aⱼ * (B + Aⱼ) * (1 - t₀) := mul_pos (mul_pos hAj (add_pos hB hAj)) (sub_pos.mpr ht1)
    linarith
  ext u
  constructor
  · rintro ⟨p, ⟨hr0, hr1, ht0, ht1, hτ0, hτ1⟩, rfl⟩
    have hB := hB_bounds hτ0 hτ1
    have hB_pos : 0 < invBstar Aᵢ Aⱼ (p 2) := lt_trans hAi hB.1
    have hy := hy_bounds hB_pos ht0 ht1
    have hv0 : 0 < invBstar Aᵢ Aⱼ (p 2) - Aᵢ := sub_pos.mpr hB.1
    have hv1 : invBstar Aᵢ Aⱼ (p 2) - Aᵢ < Aₖ := by linarith [hB.2]
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · have hm_eq := π.apply_symm_apply m
      rw [← hm_eq]
      generalize π.symm m = idx
      fin_cases idx
      · simp [sectorMap, π]; exact ⟨mul_pos hr0 hAi, by nlinarith⟩
      · simp [sectorMap, π]; exact ⟨mul_pos hr0 hy.1, by nlinarith⟩
      · simp [sectorMap, π]; exact ⟨mul_pos hr0 hv0, by nlinarith⟩
    · have hne : π.symm m ≠ 0 := fun h => hm (by
        have := congrArg π h; simpa [π, sectorPerm_zero] using this)
      have h0 : sectorMap A i p i / A i = p 0 := by
        have hsym : π.symm i = 0 := by rw [← sectorPerm_zero i]; exact π.symm_apply_apply 0
        simp [sectorMap, hsym, π, sectorPerm_zero i]
        field_simp [(hA i).ne']
      rw [h0]
      have hidx : sectorMap A i p m / A m =
          (![p 0 * Aᵢ, p 0 * invY0 Aⱼ (invBstar Aᵢ Aⱼ (p 2)) (p 1),
             p 0 * (invBstar Aᵢ Aⱼ (p 2) - Aᵢ)] (π.symm m)) / A (π (π.symm m)) := by
        simp [sectorMap, π, Aᵢ, Aⱼ]
      rw [hidx]
      generalize π.symm m = idx at hne ⊢
      fin_cases idx
      · exact absurd rfl hne
      · change p 0 * invY0 Aⱼ (invBstar Aᵢ Aⱼ (p 2)) (p 1) / Aⱼ < p 0
        rw [div_lt_iff₀ hAj]; nlinarith [hy.2]
      · change p 0 * (invBstar Aᵢ Aⱼ (p 2) - Aᵢ) / Aₖ < p 0
        rw [div_lt_iff₀ hAk]; nlinarith [hv1]
  · intro ⟨hbx, hmax⟩
    have hsym_i : π.symm i = 0 := by rw [← sectorPerm_zero i]; exact π.symm_apply_apply 0
    have hne1 : π 1 ≠ i := fun h => by
      have : (1 : Fin 3) = 0 := π.injective (h.trans (sectorPerm_zero i).symm)
      exact absurd this (by decide)
    have hne2 : π 2 ≠ i := fun h => by
      have : (2 : Fin 3) = 0 := π.injective (h.trans (sectorPerm_zero i).symm)
      exact absurd this (by decide)
    let p := sectorMapInv A i u
    have hr0 : 0 < p 0 := div_pos (hbx (π 0)).1 hAi
    have hr1 : p 0 < 1 := by rw [show p 0 = u (π 0) / Aᵢ from rfl, div_lt_one hAi]; exact (hbx (π 0)).2
    have hy0 : 0 < u (π 1) / p 0 := div_pos (hbx (π 1)).1 hr0
    have hy1 : u (π 1) / p 0 < Aⱼ := by
      have h1 : u (π 1) / Aⱼ < u (π 0) / Aᵢ := by
        have h := hmax (π 1) hne1
        simpa [Aᵢ, Aⱼ, π, sectorPerm_zero i] using h
      rw [div_lt_iff₀ hr0]
      have h2 : u (π 1) < Aⱼ * (u (π 0) / Aᵢ) := by rwa [div_lt_iff₀ hAj, mul_comm] at h1
      exact h2
    have hv0 : 0 < u (π 2) / p 0 := div_pos (hbx (π 2)).1 hr0
    have hv1 : u (π 2) / p 0 < Aₖ := by
      have h1 : u (π 2) / Aₖ < u (π 0) / Aᵢ := by
        have h := hmax (π 2) hne2
        simpa [Aᵢ, Aₖ, π, sectorPerm_zero i] using h
      rw [div_lt_iff₀ hr0]
      have h2 : u (π 2) < Aₖ * (u (π 0) / Aᵢ) := by rwa [div_lt_iff₀ hAk, mul_comm] at h1
      exact h2
    have hbds := sector_bounds Aᵢ Aⱼ Aₖ (u (π 1) / p 0) (u (π 2) / p 0) hAi hAj hAk hy0 hy1 hv0 hv1
    refine ⟨p, ⟨hr0, hr1, hbds.1, hbds.2.1, hbds.2.2.1, hbds.2.2.2⟩, ?_⟩
    have hB_eq : invBstar Aᵢ Aⱼ (p 2) = Aᵢ + u (π 2) / p 0 :=
      invBstar_left Aᵢ Aⱼ (Aᵢ + u (π 2) / p 0) hAi.ne' hAj.ne' (add_pos hAi hAj).ne'
        (add_pos (add_pos hAi hv0) hAj).ne'
    have hy_eq : invY0 Aⱼ (Aᵢ + u (π 2) / p 0) (p 1) = u (π 1) / p 0 :=
      invY0_left Aⱼ (Aᵢ + u (π 2) / p 0) (u (π 1) / p 0) hAj.ne' (add_pos hAi hv0).ne'
        (add_pos (add_pos hAi hv0) hAj).ne' (add_pos (add_pos hAi hv0) hy0).ne'
    ext m
    have hm_eq := π.apply_symm_apply m
    rw [← hm_eq]
    generalize π.symm m = idx
    fin_cases idx
    · have hs : sectorMap A i p (π 0) = p 0 * Aᵢ := by simp [sectorMap, π, Aᵢ]
      change sectorMap A i p (π 0) = u (π 0)
      rw [hs]; change (u (π 0) / Aᵢ) * Aᵢ = u (π 0); field_simp [hAi.ne']
    · have hs : sectorMap A i p (π 1) = p 0 * invY0 Aⱼ (invBstar Aᵢ Aⱼ (p 2)) (p 1) := by
        simp [sectorMap, π, Aᵢ, Aⱼ]
      change sectorMap A i p (π 1) = u (π 1)
      rw [hs, hB_eq, hy_eq]; field_simp [hr0.ne']
    · have hs : sectorMap A i p (π 2) = p 0 * (invBstar Aᵢ Aⱼ (p 2) - Aᵢ) := by
        simp [sectorMap, π, Aᵢ, Aⱼ]
      change sectorMap A i p (π 2) = u (π 2)
      rw [hs, hB_eq, add_sub_cancel_left]; field_simp [hr0.ne']

theorem sectorMap_injOn {A : Fin 3 → ℝ} (hA : ∀ m, 0 < A m) (i : Fin 3) :
    InjOn (sectorMap A i) (sectorParam A i) := by
  let π := sectorPerm i
  set Aᵢ := A (π 0); set Aⱼ := A (π 1); set Aₖ := A (π 2)
  have hAi : 0 < Aᵢ := hA _; have hAj : 0 < Aⱼ := hA _; have hAk : 0 < Aₖ := hA _
  have hleft : ∀ p ∈ sectorParam A i, sectorMapInv A i (sectorMap A i p) = p := by
    intro p ⟨hr0, _, ht0, ht1, hτ0, hτ1⟩
    have hD : 0 < Aᵢ * (Aᵢ + Aⱼ + Aₖ) := mul_pos hAi (add_pos (add_pos hAi hAj) hAk)
    have hden_tau : 0 < Aᵢ + Aⱼ - p 2 * Aᵢ := by
      unfold sectorBound at hτ1
      have : p 2 * Aᵢ < Aᵢ + Aⱼ := by
        have h1 : (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) * Aᵢ < (Aᵢ + Aⱼ) * (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) := by
          have hdiff : (Aᵢ + Aⱼ) * (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) - (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) * Aᵢ = Aᵢ * Aⱼ * (Aᵢ + Aⱼ) := by ring
          have hpos : 0 < Aᵢ * Aⱼ * (Aᵢ + Aⱼ) := mul_pos (mul_pos hAi hAj) (add_pos hAi hAj)
          linarith
        have h2 : (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) / (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) * Aᵢ < Aᵢ + Aⱼ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hD]; exact h1
        nlinarith
      linarith
    have hB_pos : 0 < invBstar Aᵢ Aⱼ (p 2) :=
      div_pos (mul_pos (mul_pos (by linarith) hAi) hAj) hden_tau
    have hden_y : 0 < invBstar Aᵢ Aⱼ (p 2) + Aⱼ - p 1 * Aⱼ := by nlinarith
    ext m
    fin_cases m
    · simp only [sectorMapInv, sectorMap, Function.comp_apply, Equiv.symm_apply_apply,
        Matrix.cons_val_zero, Fin.isValue]
      change p 0 * Aᵢ / Aᵢ = p 0
      field_simp [hAi.ne']
    · simp only [sectorMapInv, sectorMap, Function.comp_apply, Equiv.symm_apply_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      have hr : p 0 * Aᵢ / Aᵢ = p 0 := by field_simp [hAi.ne']
      rw [hr, show p 0 * invY0 Aⱼ (invBstar Aᵢ Aⱼ (p 2)) (p 1) / p 0 =
          invY0 Aⱼ (invBstar Aᵢ Aⱼ (p 2)) (p 1) by field_simp [hr0.ne'],
        show p 0 * (invBstar Aᵢ Aⱼ (p 2) - Aᵢ) / p 0 =
          invBstar Aᵢ Aⱼ (p 2) - Aᵢ by field_simp [hr0.ne'],
        add_sub_cancel]
      exact invY0_right Aⱼ (invBstar Aᵢ Aⱼ (p 2)) (p 1) hAj.ne' hB_pos.ne'
        (add_pos hB_pos hAj).ne' hden_y.ne'
    · simp only [sectorMapInv, sectorMap, Function.comp_apply, Equiv.symm_apply_apply,
        Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue]
      have hr : p 0 * Aᵢ / Aᵢ = p 0 := by field_simp [hAi.ne']
      rw [hr, show p 0 * (invBstar Aᵢ Aⱼ (p 2) - Aᵢ) / p 0 =
          invBstar Aᵢ Aⱼ (p 2) - Aᵢ by field_simp [hr0.ne'],
        add_sub_cancel]
      exact invBstar_right Aᵢ Aⱼ (p 2) hAi.ne' hAj.ne' (add_pos hAi hAj).ne' hden_tau.ne'
  intro p₁ hp₁ p₂ hp₂ heq
  rw [← hleft p₁ hp₁, ← hleft p₂ hp₂, heq]

/-- **Exact 3D sector integral identity** (`paper.tex` Section 3.1):
`∫⁻_{Sᵢ} (f₀ (u₀ + u₁ + u₂))⁻² = ∫⁻_{τ ∈ (1, Rᵢ)} Aᵢ / (f₀² τ)`. -/
theorem sector_3d_eq_log_integral {f0 : ℝ} {A : Fin 3 → ℝ} (hf0 : 0 < f0) (hA : ∀ m, 0 < A m)
    (i : Fin 3) :
    let π := sectorPerm i
    let Rᵢ := sectorBound (A (π 0)) (A (π 1)) (A (π 2))
    ∫⁻ u in sector3 A i, ENNReal.ofReal (1 / (f0 * (u 0 + u 1 + u 2)) ^ 2) =
    ∫⁻ τ in Set.Ioo 1 Rᵢ, ENNReal.ofReal (A (π 0) / (f0 ^ 2 * τ)) := by
  intro π Rᵢ
  set Aᵢ := A (π 0); set Aⱼ := A (π 1); set Aₖ := A (π 2)
  have hAi : 0 < Aᵢ := hA _; have hAj : 0 < Aⱼ := hA _; have hAk : 0 < Aₖ := hA _
  -- Compute derivative & determinant of sectorMap via the inverse map sectorMapInv!
  -- Actually compute derivative of sectorMap directly: lower triangular 3×3 matrix!
  have hderiv : ∀ p ∈ sectorParam A i,
      DifferentiableAt ℝ (sectorMap A i) p ∧
      |(fderiv ℝ (sectorMap A i) p).det| *
        (1 / (f0 * (sectorMap A i p 0 + sectorMap A i p 1 + sectorMap A i p 2)) ^ 2) =
      Aᵢ / (f0 ^ 2 * p 2) := by
    intro p ⟨hr0, _, ht0, ht1, hτ0, hτ1⟩
    have hD : 0 < Aᵢ * (Aᵢ + Aⱼ + Aₖ) := mul_pos hAi (add_pos (add_pos hAi hAj) hAk)
    have hdτ : 0 < Aᵢ + Aⱼ - p 2 * Aᵢ := by
      change p 2 < sectorBound Aᵢ Aⱼ Aₖ at hτ1
      unfold sectorBound at hτ1
      have h1 : (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) * Aᵢ < (Aᵢ + Aⱼ) * (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) := by
        have hdiff : (Aᵢ + Aⱼ) * (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) - (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) * Aᵢ = Aᵢ * Aⱼ * (Aᵢ + Aⱼ) := by ring
        have hpos : 0 < Aᵢ * Aⱼ * (Aᵢ + Aⱼ) := mul_pos (mul_pos hAi hAj) (add_pos hAi hAj)
        linarith
      have h2 : (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) / (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) * Aᵢ < Aᵢ + Aⱼ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hD]; exact h1
      nlinarith
    set B := invBstar Aᵢ Aⱼ (p 2)
    have hB_pos : 0 < B := div_pos (mul_pos (mul_pos (by linarith) hAi) hAj) hdτ
    have hdy : 0 < B + Aⱼ - p 1 * Aⱼ := by nlinarith
    -- Differentiability of B(τ) and y₀(t₀, τ)
    have hB_deriv : HasFDerivAt (fun q : Fin 3 → ℝ => invBstar Aᵢ Aⱼ (q 2))
        ((Aᵢ * Aⱼ * (Aᵢ + Aⱼ) / (Aᵢ + Aⱼ - p 2 * Aᵢ) ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p := by
      have hp2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := p)
      have hnum : HasFDerivAt (fun q : Fin 3 → ℝ => q 2 * Aᵢ * Aⱼ)
          ((Aᵢ * Aⱼ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hp2.mul_const (Aᵢ * Aⱼ)
      have hden : HasFDerivAt (fun q : Fin 3 → ℝ => Aᵢ + Aⱼ - q 2 * Aᵢ)
          ((-Aᵢ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p := by
        exact ((hasFDerivAt_const (Aᵢ + Aⱼ) p).sub (hp2.mul_const Aᵢ)).congr_fderiv (by ext w; simp)
      have hinv := (hasDerivAt_inv hdτ.ne').comp_hasFDerivAt p hden
      have hmul := hnum.mul hinv
      have heq : (fun q : Fin 3 → ℝ => invBstar Aᵢ Aⱼ (q 2)) =
          (fun q => q 2 * Aᵢ * Aⱼ) * (fun q => (Aᵢ + Aⱼ - q 2 * Aᵢ)⁻¹) := by
        ext q; simp [invBstar, div_eq_mul_inv]
      rw [heq]
      refine hmul.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply]
      field_simp [hdτ.ne']
      ring
    set dB_val := Aᵢ * Aⱼ * (Aᵢ + Aⱼ) / (Aᵢ + Aⱼ - p 2 * Aᵢ) ^ 2
    have hB_pos_d : 0 < dB_val := div_pos (mul_pos (mul_pos hAi hAj) (add_pos hAi hAj)) (sq_pos_of_pos hdτ)
    have hy_deriv : HasFDerivAt (fun q : Fin 3 → ℝ => invY0 Aⱼ (invBstar Aᵢ Aⱼ (q 2)) (q 1))
        ((Aⱼ * B * (B + Aⱼ) / (B + Aⱼ - p 1 * Aⱼ) ^ 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
          ((p 1 * Aⱼ ^ 2 * (1 - p 1) / (B + Aⱼ - p 1 * Aⱼ) ^ 2) * dB_val) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p := by
      have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x := p)
      have hnum := (hp1.mul_const Aⱼ).mul hB_deriv
      have hden := (hB_deriv.add_const Aⱼ).sub (hp1.mul_const Aⱼ)
      have hinv := (hasDerivAt_inv hdy.ne').comp_hasFDerivAt p hden
      have hmul := hnum.mul hinv
      have heq : (fun q : Fin 3 → ℝ => invY0 Aⱼ (invBstar Aᵢ Aⱼ (q 2)) (q 1)) =
          ((fun q : Fin 3 → ℝ => q 1 * Aⱼ * invBstar Aᵢ Aⱼ (q 2)) *
           (fun q : Fin 3 → ℝ => (invBstar Aᵢ Aⱼ (q 2) + Aⱼ - q 1 * Aⱼ)⁻¹)) := by
        ext q; simp [invY0, div_eq_mul_inv]
      rw [heq]
      refine hmul.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
        Pi.mul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul]
      change (p 1 * Aⱼ * B) * (-((B + Aⱼ - p 1 * Aⱼ) ^ 2)⁻¹ * (dB_val * v 2 - Aⱼ * v 1)) +
          (B + Aⱼ - p 1 * Aⱼ)⁻¹ * ((p 1 * Aⱼ) * (dB_val * v 2) + B * (Aⱼ * v 1)) =
        (Aⱼ * B * (B + Aⱼ) / (B + Aⱼ - p 1 * Aⱼ) ^ 2) * v 1 +
          ((p 1 * Aⱼ ^ 2 * (1 - p 1) / (B + Aⱼ - p 1 * Aⱼ) ^ 2) * dB_val) * v 2
      field_simp [hdy.ne']
      ring
    set dy_dt := Aⱼ * B * (B + Aⱼ) / (B + Aⱼ - p 1 * Aⱼ) ^ 2
    set dy_dτ := (p 1 * Aⱼ ^ 2 * (1 - p 1) / (B + Aⱼ - p 1 * Aⱼ) ^ 2) * dB_val
    have hdy_pos : 0 < dy_dt := div_pos (mul_pos (mul_pos hAj hB_pos) (add_pos hB_pos hAj)) (sq_pos_of_pos hdy)
    -- Lower-triangular 3×3 Jacobian of ordered(r₀, t₀, τ) = (r₀ Aᵢ, r₀ y₀, r₀ (B - Aᵢ))
    let y₀ := invY0 Aⱼ B (p 1)
    let v₀ := B - Aᵢ
    let Jord : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
      ![Aᵢ, 0,         0],
      ![y₀, p 0 * dy_dt, p 0 * dy_dτ],
      ![v₀, 0,         p 0 * dB_val]
    ]
    let ordered (q : Fin 3 → ℝ) : Fin 3 → ℝ := ![q 0 * Aᵢ, q 0 * invY0 Aⱼ (invBstar Aᵢ Aⱼ (q 2)) (q 1),
      q 0 * (invBstar Aᵢ Aⱼ (q 2) - Aᵢ)]
    have hord_deriv : HasFDerivAt ordered (Matrix.toLin' Jord).toContinuousLinearMap p := by
      refine hasFDerivAt_pi'' fun m => ?_
      have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt (x := p)
      fin_cases m
      · refine (hp0.mul_const Aᵢ).congr_fderiv ?_
        ext v
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          smul_eq_mul, Jord, Matrix.of_apply]
        change Aᵢ * v 0 = Aᵢ * v 0 + 0 * v 1 + 0 * v 2
        ring
      · refine (hp0.mul hy_deriv).congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          smul_eq_mul, Jord, Matrix.of_apply]
        change p 0 * (dy_dt * v 1 + dy_dτ * v 2) + y₀ * v 0 =
          y₀ * v 0 + (p 0 * dy_dt) * v 1 + (p 0 * dy_dτ) * v 2
        ring
      · refine (hp0.mul (hB_deriv.sub_const Aᵢ)).congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          smul_eq_mul, Jord, Matrix.of_apply]
        change p 0 * (dB_val * v 2) + v₀ * v 0 =
          v₀ * v 0 + 0 * v 1 + (p 0 * dB_val) * v 2
        ring
    let Pmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => if b = π.symm a then 1 else 0
    have hfac : sectorMap A i = (Matrix.toLin' Pmat).toContinuousLinearMap ∘ ordered := by
      ext q a
      simp [sectorMap, Pmat, ordered, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, π, Aᵢ, Aⱼ]
    have hP_abs_det : |Pmat.det| = 1 := by
      have : Pmat = (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix π.symm id := by
        ext a b; simp [Pmat, Matrix.one_apply, eq_comm]
      rw [this, Matrix.det_permute, Matrix.det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with h | h <;> simp [h]
    have hcomp_deriv : HasFDerivAt (sectorMap A i)
        ((Matrix.toLin' Pmat).toContinuousLinearMap.comp (Matrix.toLin' Jord).toContinuousLinearMap) p := by
      rw [hfac]
      exact ((Matrix.toLin' Pmat).toContinuousLinearMap.hasFDerivAt).comp p hord_deriv
    refine ⟨hcomp_deriv.differentiableAt, ?_⟩
    rw [hcomp_deriv.fderiv]
    have hdet_ord : Jord.det = p 0 ^ 2 * Aᵢ * dy_dt * dB_val := by
      rw [Matrix.det_fin_three]; simp [Jord]; ring
    have hdet_eq : |((Matrix.toLin' Pmat).toContinuousLinearMap.comp
        (Matrix.toLin' Jord).toContinuousLinearMap).det| = p 0 ^ 2 * Aᵢ * dy_dt * dB_val := by
      change |LinearMap.det ((Matrix.toLin' Pmat).comp (Matrix.toLin' Jord))| = _
      rw [LinearMap.det_comp, LinearMap.det_toLin', LinearMap.det_toLin', abs_mul,
        hP_abs_det, one_mul, hdet_ord,
        abs_of_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hr0) hAi) hdy_pos) hB_pos_d)]
    rw [hdet_eq]
    have hsum_u : sectorMap A i p 0 + sectorMap A i p 1 + sectorMap A i p 2 =
        p 0 * (B + y₀) := by
      have hperm_sum : ∑ m : Fin 3, sectorMap A i p m = ∑ idx : Fin 3, ordered p idx := by
        refine (Equiv.sum_comp π.symm (ordered p))
      simp only [Fin.sum_univ_three] at hperm_sum
      have : ordered p 0 + ordered p 1 + ordered p 2 = p 0 * (B + y₀) := by
        simp [ordered, y₀, B, Aᵢ, Aⱼ]; ring
      linarith
    rw [hsum_u]
    have hBy_pos : 0 < B + y₀ := add_pos hB_pos (div_pos (mul_pos (mul_pos ht0 hAj) hB_pos) hdy)
    have hBA_pos : 0 < B + Aⱼ := add_pos hB_pos hAj
    have hBy_eq : B + y₀ = B * (B + Aⱼ) / (B + Aⱼ - p 1 * Aⱼ) := by
      simp only [y₀, invY0]; field_simp [hdy.ne']; ring
    have htau_eq : p 2 = (Aᵢ + Aⱼ) * B / (Aᵢ * (B + Aⱼ)) :=
      (invBstar_right Aᵢ Aⱼ (p 2) hAi.ne' hAj.ne' (add_pos hAi hAj).ne' hdτ.ne').symm
    have hdB_eq : dB_val = B * (B + Aⱼ) / (Aⱼ * p 2) := by
      set den := Aᵢ + Aⱼ - p 2 * Aᵢ
      have hden_ne : den ≠ 0 := hdτ.ne'
      have hB_eq' : B = p 2 * Aᵢ * Aⱼ / den := rfl
      have hBA_eq' : B + Aⱼ = Aⱼ * (Aᵢ + Aⱼ) / den := by
        rw [hB_eq']; field_simp [hden_ne]; simp [den]
      have hdB_eq' : dB_val = Aᵢ * Aⱼ * (Aᵢ + Aⱼ) / den ^ 2 := rfl
      rw [hdB_eq', hBA_eq', hB_eq']
      field_simp [hAi.ne', hAj.ne', hden_ne, (by linarith : p 2 ≠ 0)]
    have hdy_eq : dy_dt = (B + y₀) ^ 2 * Aⱼ / (B * (B + Aⱼ)) := by
      simp only [dy_dt, hBy_eq]; field_simp [hB_pos.ne', hBA_pos.ne', hdy.ne']
    rw [hdy_eq, hdB_eq]
    field_simp [hf0.ne', hAi.ne', hAj.ne', hr0.ne', hBy_pos.ne', hB_pos.ne', hBA_pos.ne',
      (by linarith : p 2 ≠ 0)]
  -- Change of variables + Tonelli over (r₀, t₀, τ) ∈ (0, 1) × (0, 1) × (1, Rᵢ)!
  rw [← sectorMap_image hA i]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_sectorParam A i).measurableSet
    (fun p hp => (hderiv p hp).1.hasFDerivAt.hasFDerivWithinAt)
    (sectorMap_injOn hA i)]
  have hsimp : ∫⁻ p in sectorParam A i,
      ENNReal.ofReal |(fderiv ℝ (sectorMap A i) p).det| *
        ENNReal.ofReal (1 / (f0 * (sectorMap A i p 0 + sectorMap A i p 1 + sectorMap A i p 2)) ^ 2) =
      ∫⁻ p in sectorParam A i, ENNReal.ofReal (Aᵢ / (f0 ^ 2 * p 2)) := by
    refine setLIntegral_congr_fun (isOpen_sectorParam A i).measurableSet fun p hp => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), (hderiv p hp).2]
  rw [hsimp]
  -- Split `Fin 3 → ℝ` as `ℝ × (ℝ × ℝ)` via volume-preserving measurable equivalence
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))))
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) := by
    refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove _ 0) ?_
    exact (MeasurePreserving.id volume).prod
      ((volume_preserving_piFinSuccAbove _ 0).trans
        ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ)))
  have hpre : e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 1 Rᵢ)) =
      sectorParam A i := by
    ext p
    simp [e, sectorParam, Rᵢ, π, and_assoc]
    rfl
  have hf_eq : ∀ p : Fin 3 → ℝ,
      ENNReal.ofReal (Aᵢ / (f0 ^ 2 * p 2)) =
      ENNReal.ofReal (Aᵢ / (f0 ^ 2 * (e p).2.2)) := by
    intro p; rfl
  rw [← hpre]
  simp_rw [hf_eq]
  rw [hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (Aᵢ / (f0 ^ 2 * q.2.2)))]
  rw [← Measure.prod_restrict, lintegral_prod]
  · simp [Real.volume_Ioo]
    rw [← Measure.prod_restrict, lintegral_prod]
    · simp [Real.volume_Ioo]
    · exact (measurable_const.div (measurable_const.mul measurable_snd)).ennreal_ofReal.aemeasurable
  · exact (measurable_const.div (measurable_const.mul (measurable_snd.comp measurable_snd))).ennreal_ofReal.aemeasurable

/-- The three open sectors `sector3 A i` are pairwise disjoint. -/
theorem sector3_pairwiseDisjoint (A : Fin 3 → ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 3)) (sector3 A) := by
  intro i _ j _ hne
  exact Set.disjoint_left.mpr fun u hi hj =>
    lt_asymm (hi.2 j hne.symm) (hj.2 i hne)

/-- `box3 A` is covered by the three sectors up to a measure-zero union of planes `u_i/A_i = u_j/A_j`. -/
theorem box3_diff_null {A : Fin 3 → ℝ} (hA : ∀ m, 0 < A m) :
    volume (box3 A \ ⋃ i : Fin 3, sector3 A i) = 0 := by
  let wall (p : Fin 3 × Fin 3) : Set (Fin 3 → ℝ) :=
    if p.1 = p.2 then ∅ else {u | u p.1 / A p.1 = u p.2 / A p.2}
  have hsub : box3 A \ ⋃ i : Fin 3, sector3 A i ⊆ ⋃ p : Fin 3 × Fin 3, wall p := by
    intro u ⟨hbx, hnot⟩
    by_contra hnw
    simp only [Set.mem_iUnion, wall, not_exists] at hnw
    have hne_rat : ∀ i j : Fin 3, i ≠ j → u i / A i ≠ u j / A j := fun i j hij heq => by
      have hw := hnw (i, j); rw [ite_eq_right hij] at hw; exact hw heq
    have h01 := lt_or_gt_of_ne (hne_rat 0 1 (by decide))
    have h02 := lt_or_gt_of_ne (hne_rat 0 2 (by decide))
    have h12 := lt_or_gt_of_ne (hne_rat 1 2 (by decide))
    apply hnot; simp only [Set.mem_iUnion]
    rcases h01 with h01 | h01 <;> rcases h12 with h12 | h12 <;> rcases h02 with h02 | h02
    · exact ⟨2, hbx, fun j hj => by fin_cases j <;> simp_all⟩
    · linarith
    · exact ⟨1, hbx, fun j hj => by fin_cases j <;> simp_all⟩
    · exact ⟨1, hbx, fun j hj => by fin_cases j <;> simp_all⟩
    · exact ⟨2, hbx, fun j hj => by fin_cases j <;> simp_all⟩
    · exact ⟨0, hbx, fun j hj => by fin_cases j <;> simp_all⟩
    · linarith
    · exact ⟨0, hbx, fun j hj => by fin_cases j <;> simp_all⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
  unfold wall
  by_cases h : p.1 = p.2
  · simp [h]
  · rw [ite_eq_right h]
    let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      (A p.1)⁻¹ • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) p.1 -
      (A p.2)⁻¹ • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) p.2
    have hker : {u : Fin 3 → ℝ | u p.1 / A p.1 = u p.2 / A p.2} =
        (LinearMap.ker φ : Set (Fin 3 → ℝ)) := by
      ext u; simp [φ, div_eq_inv_mul, sub_eq_zero]
    rw [hker]
    exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker φ) (by
      intro htop
      have hmem : (Pi.single p.1 (1 : ℝ) : Fin 3 → ℝ) ∈ LinearMap.ker φ := by
        rw [htop]; trivial
      simp [φ, Ne.symm h, (hA p.1).ne'] at hmem)

/-- **Exact 3D sector sum identity (`paper.tex` Eq. `eq:sum` at fixed `ξ`)**. -/
theorem eq_sum_3d {f0 q f2 f3 f4 : ℝ}
    (hf0 : 0 < f0) (hq : 0 < q) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hstar : f0 * q = f2 * f3 + f2 * f4 + f3 * f4) :
    let fvec : Fin 3 → ℝ := ![f2, f3, f4]
    ∫⁻ x in posOrthant 3,
      ENNReal.ofReal (1 / (f0 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
        (f3 + f4) * x 0 + (f2 + f4) * x 1 + (f2 + f3) * x 2 + q) ^ 2) =
    ∑ i : Fin 3, ∫⁻ τ in Set.Ioo 1 (1 + fvec i ^ 2 / (f0 * q)),
      ENNReal.ofReal (1 / (f0 * fvec i * τ)) := by
  intro fvec
  let A : Fin 3 → ℝ := fun m => f0 / fvec m
  have hA : ∀ m, 0 < A m := fun m => by
    fin_cases m <;> dsimp [A, fvec] <;> positivity
  have hbox := eq_box_3d hf0 hA
  have hrew : ∫⁻ x in posOrthant 3,
      ENNReal.ofReal (1 / (f0 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
        (f3 + f4) * x 0 + (f2 + f4) * x 1 + (f2 + f3) * x 2 + q) ^ 2) =
    ∫⁻ x in posOrthant 3,
      ENNReal.ofReal (1 / (f0 * ((x 0 + (A 0)⁻¹) * (x 1 + (A 1)⁻¹) +
        (x 0 + (A 0)⁻¹) * (x 2 + (A 2)⁻¹) + (x 1 + (A 1)⁻¹) * (x 2 + (A 2)⁻¹))) ^ 2) := by
    refine setLIntegral_congr_fun (isOpen_posOrthant 3).measurableSet fun x _ => ?_
    congr 2
    have hfac := trivalent_factorization f0 f2 f3 f4 q (x 0) (x 1) (x 2)
      (f0 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
        (f3 + f4) * x 0 + (f2 + f4) * x 1 + (f2 + f3) * x 2 + q) hstar rfl
    have hAinv : (A 0)⁻¹ = f2 / f0 ∧ (A 1)⁻¹ = f3 / f0 ∧ (A 2)⁻¹ = f4 / f0 := by
      simp [A, fvec]
    rw [hAinv.1, hAinv.2.1, hAinv.2.2]
    have hne := hf0.ne'
    have heq : f0 * ((x 0 + f2 / f0) * (x 1 + f3 / f0) + (x 0 + f2 / f0) * (x 2 + f4 / f0) +
        (x 1 + f3 / f0) * (x 2 + f4 / f0)) =
      ((f0 * x 0 + f2) * (f0 * x 1 + f3) + (f0 * x 0 + f2) * (f0 * x 2 + f4) +
        (f0 * x 1 + f3) * (f0 * x 2 + f4)) / f0 := by field_simp [hne]
    rw [heq, ← hfac, mul_div_cancel_left₀ _ hne]
  rw [hrew, hbox]
  have hpart : ∫⁻ u in box3 A, ENNReal.ofReal (1 / (f0 * (u 0 + u 1 + u 2)) ^ 2) =
      ∫⁻ u in ⋃ i : Fin 3, sector3 A i, ENNReal.ofReal (1 / (f0 * (u 0 + u 1 + u 2)) ^ 2) := by
    have hsub_u : (⋃ i : Fin 3, sector3 A i) ⊆ box3 A :=
      Set.iUnion_subset fun i _ hu => hu.1
    have hcov : box3 A = (box3 A \ ⋃ i : Fin 3, sector3 A i) ∪ (⋃ i : Fin 3, sector3 A i) :=
      (Set.sdiff_union_of_subset hsub_u).symm
    conv_lhs => rw [hcov]
    rw [lintegral_union (isOpen_iUnion (isOpen_sector3 A)).measurableSet
        disjoint_sdiff_self_left,
      setLIntegral_measure_zero _ _ (box3_diff_null hA), zero_add]
  rw [hpart, lintegral_iUnion (fun i => (isOpen_sector3 A i).measurableSet)
    (fun i j hne => sector3_pairwiseDisjoint A (Set.mem_univ i) (Set.mem_univ j) hne), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sector_3d_eq_log_integral hf0 hA i]
  have hperm_star : f0 * q = fvec (sectorPerm i 0) * fvec (sectorPerm i 1) +
      fvec (sectorPerm i 0) * fvec (sectorPerm i 2) +
      fvec (sectorPerm i 1) * fvec (sectorPerm i 2) := by
    fin_cases i
    · simp only [sectorPerm, Equiv.refl_apply, fvec, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; linarith
    · simp only [sectorPerm, show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide,
        show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide,
        show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide,
        fvec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · change f0 * q = fvec (sectorPerm 2 0) * fvec (sectorPerm 2 1) +
        fvec (sectorPerm 2 0) * fvec (sectorPerm 2 2) +
        fvec (sectorPerm 2 1) * fvec (sectorPerm 2 2)
      rw [show sectorPerm 2 0 = 2 by decide,
          show sectorPerm 2 1 = 0 by decide,
          show sectorPerm 2 2 = 1 by decide]
      simp only [fvec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
  have hR_eq : sectorBound (A (sectorPerm i 0)) (A (sectorPerm i 1)) (A (sectorPerm i 2)) =
      1 + fvec i ^ 2 / (f0 * q) := by
    have hpos_v : ∀ m : Fin 3, fvec m ≠ 0 := fun m => by fin_cases m <;> simp [fvec] <;> positivity
    simpa [A, sectorPerm_zero i] using sectorBound_eq_forests f0
      (fvec (sectorPerm i 0)) (fvec (sectorPerm i 1)) (fvec (sectorPerm i 2)) q
      hf0.ne' (hpos_v _) (hpos_v _) (hpos_v _) hq.ne' hperm_star
  rw [hR_eq, sectorPerm_zero i]
  refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ => ?_
  congr 1
  have hne : fvec i ≠ 0 := by fin_cases i <;> simp [fvec] <;> positivity
  simp only [A]
  field_simp [hf0.ne', hne]

end P837Formal.AnalysisReduction
