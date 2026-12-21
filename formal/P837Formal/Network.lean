import Mathlib.Tactic

/-!
# Network Schur complement and sector substitution identities

Formalizes the algebraic identities from Sections 2.2, 3, and 3.1 of `paper.tex`:
- Lemma 3.1 (`lem:star`, `eq:star`): trivalent vertex-1 identity and recovery of `f_i`
- Section 3.1 (`eq:box`, `eq:tau`, `eq:bounds`): rational sector substitution,
  endpoints, positivity/bounds, explicit inverses, and the algebraic Jacobian identity.
-/

namespace P837Formal.Network

section Trivalent

variable {R : Type*} [CommRing R]

/-- Lemma 3.1 (`eq:star`): given `f₀ * q = f₂ * f₃ + f₂ * f₄ + f₃ * f₄`, the shifted
polynomial factors `f₀ * xᵢ + fᵢ` give `f₀ * Ψ_G`. -/
theorem trivalent_factorization (f₀ f₂ f₃ f₄ q x₂ x₃ x₄ Ψ : R)
    (hstar : f₀ * q = f₂ * f₃ + f₂ * f₄ + f₃ * f₄)
    (hpsi : Ψ = f₀ * (x₂ * x₃ + x₂ * x₄ + x₃ * x₄) +
      (f₃ + f₄) * x₂ + (f₂ + f₄) * x₃ + (f₂ + f₃) * x₄ + q) :
    f₀ * Ψ = (f₀ * x₂ + f₂) * (f₀ * x₃ + f₃) +
      (f₀ * x₂ + f₂) * (f₀ * x₄ + f₄) +
      (f₀ * x₃ + f₃) * (f₀ * x₄ + f₄) := by
  rw [hpsi]
  linear_combination hstar

/-- Recovering `fᵢ` from the pairwise two-forest sums `gᵢ = fⱼ + fₖ`
(used in the proof of Lemma 3.1 and in `verify.py`). -/
theorem recover_two_forest (f₂ f₃ f₄ g₂ g₃ g₄ : R)
    (hg₂ : g₂ = f₃ + f₄) (hg₃ : g₃ = f₂ + f₄) (hg₄ : g₄ = f₂ + f₃) :
    2 * f₂ = (g₂ + g₃ + g₄) - 2 * g₂ ∧
    2 * f₃ = (g₂ + g₃ + g₄) - 2 * g₃ ∧
    2 * f₄ = (g₂ + g₃ + g₄) - 2 * g₄ := by
  subst hg₂ hg₃ hg₄
  refine ⟨by ring, by ring, by ring⟩

/-- Schur-complement derivation of the second identity of `eq:star` from
the reduced conductance matrix `(gᵢⱼ)` on the three terminals. -/
theorem star_from_conductances (f₀ f₂ f₃ f₄ q g₂₃ g₂₄ g₃₄ : R)
    (hf₂ : f₂ = q * g₃₄) (hf₃ : f₃ = q * g₂₄) (hf₄ : f₄ = q * g₂₃)
    (hf₀ : f₀ = q * (g₂₃ * g₂₄ + g₂₃ * g₃₄ + g₂₄ * g₃₄)) :
    f₀ * q = f₂ * f₃ + f₂ * f₄ + f₃ * f₄ := by
  rw [hf₀, hf₂, hf₃, hf₄]
  ring

end Trivalent

section SectorSubstitution

variable {K : Type*} [Field K]

/-- Inversion identity used to obtain `eq:box`:
`s₂ s₃ + s₂ s₄ + s₃ s₄ = (u₂ + u₃ + u₄) / (u₂ u₃ u₄)` where `uᵢ = 1 / sᵢ`. -/
theorem inversion_sum_pairs (s₂ s₃ s₄ : K)
    (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0) (hs₄ : s₄ ≠ 0) :
    s₂ * s₃ + s₂ * s₄ + s₃ * s₄ =
      (s₂⁻¹ + s₃⁻¹ + s₄⁻¹) / (s₂⁻¹ * s₃⁻¹ * s₄⁻¹) := by
  field_simp
  ring

/-- Sector denominator identity: after `(uᵢ, uⱼ, uₖ) = r₀ * (Aᵢ, y₀, v₀)` and `B_* = Aᵢ + v₀`,
`uᵢ + uⱼ + uₖ = r₀ * (B_* + y₀)`. -/
theorem sector_denom (Aᵢ r₀ y₀ v₀ : K) :
    (r₀ * Aᵢ + r₀ * y₀ + r₀ * v₀) ^ 2 = r₀ ^ 2 * ((Aᵢ + v₀) + y₀) ^ 2 := by
  ring

/-- The sector coordinate `t₀` from `eq:tau`. -/
def sectorT0 (Aⱼ Bstar y₀ : K) : K :=
  y₀ * (Bstar + Aⱼ) / (Aⱼ * (Bstar + y₀))

/-- The sector coordinate `τ` from `eq:tau`. -/
def sectorTau (Aᵢ Aⱼ Bstar : K) : K :=
  (Aᵢ + Aⱼ) * Bstar / (Aᵢ * (Bstar + Aⱼ))

/-- The upper endpoint `Rᵢ` from `eq:bounds`. -/
def sectorBound (Aᵢ Aⱼ Aₖ : K) : K :=
  (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) / (Aᵢ * (Aᵢ + Aⱼ + Aₖ))

/-- Endpoint values of `t₀` and `τ` (`eq:tau` and `eq:bounds`). -/
theorem sectorT0_zero (Aⱼ Bstar : K) :
    sectorT0 Aⱼ Bstar 0 = 0 := by
  simp [sectorT0]

theorem sectorT0_upper (Aⱼ Bstar : K) (hAⱼ : Aⱼ ≠ 0) (hBA : Bstar + Aⱼ ≠ 0) :
    sectorT0 Aⱼ Bstar Aⱼ = 1 := by
  unfold sectorT0
  field_simp

theorem sectorTau_zero (Aᵢ Aⱼ : K) (hAᵢ : Aᵢ ≠ 0) (hAA : Aᵢ + Aⱼ ≠ 0) :
    sectorTau Aᵢ Aⱼ Aᵢ = 1 := by
  unfold sectorTau
  field_simp

theorem sectorTau_upper (Aᵢ Aⱼ Aₖ : K) :
    sectorTau Aᵢ Aⱼ (Aᵢ + Aₖ) = sectorBound Aᵢ Aⱼ Aₖ := by
  simp only [sectorTau, sectorBound]
  congr 2
  ring

/-- The three equivalent expressions for `Rᵢ` in `eq:bounds`. -/
theorem sectorBound_eq_one_add (Aᵢ Aⱼ Aₖ : K)
    (hAᵢ : Aᵢ ≠ 0) (hsum : Aᵢ + Aⱼ + Aₖ ≠ 0) :
    sectorBound Aᵢ Aⱼ Aₖ = 1 + Aⱼ * Aₖ / (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) := by
  unfold sectorBound
  field_simp
  ring

theorem sectorBound_eq_forests (f₀ fᵢ fⱼ fₖ q : K)
    (hf₀ : f₀ ≠ 0) (hfᵢ : fᵢ ≠ 0) (hfⱼ : fⱼ ≠ 0) (hfₖ : fₖ ≠ 0) (hq : q ≠ 0)
    (hstar : f₀ * q = fᵢ * fⱼ + fᵢ * fₖ + fⱼ * fₖ) :
    sectorBound (f₀ / fᵢ) (f₀ / fⱼ) (f₀ / fₖ) = 1 + fᵢ ^ 2 / (f₀ * q) := by
  have hsum_eq : f₀ / fᵢ + f₀ / fⱼ + f₀ / fₖ = f₀ ^ 2 * q / (fᵢ * fⱼ * fₖ) := by
    calc f₀ / fᵢ + f₀ / fⱼ + f₀ / fₖ
        = f₀ * (fᵢ * fⱼ + fᵢ * fₖ + fⱼ * fₖ) / (fᵢ * fⱼ * fₖ) := by field_simp; ring
      _ = f₀ * (f₀ * q) / (fᵢ * fⱼ * fₖ) := by rw [← hstar]
      _ = f₀ ^ 2 * q / (fᵢ * fⱼ * fₖ) := by ring
  have hsum : f₀ / fᵢ + f₀ / fⱼ + f₀ / fₖ ≠ 0 := by
    rw [hsum_eq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hf₀) hq)
      (mul_ne_zero (mul_ne_zero hfᵢ hfⱼ) hfₖ)
  rw [sectorBound_eq_one_add _ _ _ (div_ne_zero hf₀ hfᵢ) hsum]
  rw [hsum_eq]
  field_simp

/-- Explicit inverse formulas for `B_*`, `v₀`, and `y₀` from Section 3.1. -/
def invBstar (Aᵢ Aⱼ τ : K) : K :=
  τ * Aᵢ * Aⱼ / (Aᵢ + Aⱼ - τ * Aᵢ)

def invY0 (Aⱼ Bstar t₀ : K) : K :=
  t₀ * Aⱼ * Bstar / (Bstar + Aⱼ - t₀ * Aⱼ)

theorem invBstar_left (Aᵢ Aⱼ Bstar : K)
    (hAᵢ : Aᵢ ≠ 0) (hAⱼ : Aⱼ ≠ 0) (hAA : Aᵢ + Aⱼ ≠ 0) (hBA : Bstar + Aⱼ ≠ 0) :
    invBstar Aᵢ Aⱼ (sectorTau Aᵢ Aⱼ Bstar) = Bstar := by
  have hden : Aᵢ + Aⱼ - sectorTau Aᵢ Aⱼ Bstar * Aᵢ = Aⱼ * (Aᵢ + Aⱼ) / (Bstar + Aⱼ) := by
    unfold sectorTau; field_simp; ring
  unfold invBstar
  rw [hden]
  unfold sectorTau
  field_simp

theorem invBstar_right (Aᵢ Aⱼ τ : K)
    (hAᵢ : Aᵢ ≠ 0) (hAⱼ : Aⱼ ≠ 0) (hAA : Aᵢ + Aⱼ ≠ 0) (hden : Aᵢ + Aⱼ - τ * Aᵢ ≠ 0) :
    sectorTau Aᵢ Aⱼ (invBstar Aᵢ Aⱼ τ) = τ := by
  have hBA : invBstar Aᵢ Aⱼ τ + Aⱼ = Aⱼ * (Aᵢ + Aⱼ) / (Aᵢ + Aⱼ - τ * Aᵢ) := by
    unfold invBstar; field_simp; ring
  unfold sectorTau
  rw [hBA]
  unfold invBstar
  field_simp
  exact mul_div_cancel_right₀ τ (by intro h; exact hden (by linear_combination h))

theorem invY0_left (Aⱼ Bstar y₀ : K)
    (hAⱼ : Aⱼ ≠ 0) (hB : Bstar ≠ 0) (hBA : Bstar + Aⱼ ≠ 0) (hBy : Bstar + y₀ ≠ 0) :
    invY0 Aⱼ Bstar (sectorT0 Aⱼ Bstar y₀) = y₀ := by
  have hden : Bstar + Aⱼ - sectorT0 Aⱼ Bstar y₀ * Aⱼ = Bstar * (Bstar + Aⱼ) / (Bstar + y₀) := by
    unfold sectorT0; field_simp; ring
  unfold invY0
  rw [hden]
  unfold sectorT0
  field_simp

theorem invY0_right (Aⱼ Bstar t₀ : K)
    (hAⱼ : Aⱼ ≠ 0) (hB : Bstar ≠ 0) (hBA : Bstar + Aⱼ ≠ 0)
    (hden : Bstar + Aⱼ - t₀ * Aⱼ ≠ 0) :
    sectorT0 Aⱼ Bstar (invY0 Aⱼ Bstar t₀) = t₀ := by
  have hBy : Bstar + invY0 Aⱼ Bstar t₀ = Bstar * (Bstar + Aⱼ) / (Bstar + Aⱼ - t₀ * Aⱼ) := by
    unfold invY0; field_simp; ring
  unfold sectorT0
  rw [hBy]
  unfold invY0
  field_simp

/-- Algebraic Jacobian identity for `(y₀, v₀) ↦ (t₀, τ)` (matching `verify.py:rational_sector`):
`(∂_{y₀} t₀) * (∂_{v₀} τ / τ) = 1 / (B_* + y₀)^2`. -/
theorem sector_jacobian_identity (Aⱼ Bstar y₀ : K)
    (hAⱼ : Aⱼ ≠ 0) (hB : Bstar ≠ 0) (hBA : Bstar + Aⱼ ≠ 0) (hBy : Bstar + y₀ ≠ 0) :
    let dt0_dy0 := Bstar * (Bstar + Aⱼ) / (Aⱼ * (Bstar + y₀) ^ 2)
    let dlogtau_dv0 := Aⱼ / (Bstar * (Bstar + Aⱼ))
    dt0_dy0 * dlogtau_dv0 = 1 / (Bstar + y₀) ^ 2 := by
  dsimp only
  field_simp

/-- Clearing-denominators version from `verify.py` lines 233–235:
numerator derivatives of `t₀ = N/D` and `τ = M/L` satisfy `nt * nu * (B_* + y₀)^2 = D^2 * M * L`. -/
theorem sector_jacobian_poly (Aᵢ Aⱼ Bstar y₀ : K) :
    let N := y₀ * (Bstar + Aⱼ)
    let D := Aⱼ * (Bstar + y₀)
    let M := (Aᵢ + Aⱼ) * Bstar
    let L := Aᵢ * (Bstar + Aⱼ)
    let nt := (Bstar + Aⱼ) * D - N * Aⱼ
    let nu := (Aᵢ + Aⱼ) * L - M * Aᵢ
    nt * nu * (Bstar + y₀) ^ 2 = D ^ 2 * M * L := by
  dsimp only
  ring

end SectorSubstitution

section SectorBounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- On the open box `0 < y₀ < Aⱼ`, `0 < v₀ < Aₖ` with `Aᵢ, Aⱼ, Aₖ > 0`,
we have `0 < t₀ < 1` and `1 < τ < Rᵢ` (Section 3.1). -/
theorem sector_bounds (Aᵢ Aⱼ Aₖ y₀ v₀ : K)
    (hAᵢ : 0 < Aᵢ) (hAⱼ : 0 < Aⱼ) (hAₖ : 0 < Aₖ)
    (hy0 : 0 < y₀) (hy1 : y₀ < Aⱼ) (hv0 : 0 < v₀) (hv1 : v₀ < Aₖ) :
    0 < sectorT0 Aⱼ (Aᵢ + v₀) y₀ ∧ sectorT0 Aⱼ (Aᵢ + v₀) y₀ < 1 ∧
    1 < sectorTau Aᵢ Aⱼ (Aᵢ + v₀) ∧
    sectorTau Aᵢ Aⱼ (Aᵢ + v₀) < sectorBound Aᵢ Aⱼ Aₖ := by
  have hB : 0 < Aᵢ + v₀ := add_pos hAᵢ hv0
  have hBA : 0 < (Aᵢ + v₀) + Aⱼ := add_pos hB hAⱼ
  have hBy : 0 < (Aᵢ + v₀) + y₀ := add_pos hB hy0
  have hD₁ : 0 < Aⱼ * ((Aᵢ + v₀) + y₀) := mul_pos hAⱼ hBy
  have hD₂ : 0 < Aᵢ * ((Aᵢ + v₀) + Aⱼ) := mul_pos hAᵢ hBA
  have hD₃ : 0 < Aᵢ * (Aᵢ + Aⱼ + Aₖ) := mul_pos hAᵢ (add_pos (add_pos hAᵢ hAⱼ) hAₖ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_pos (mul_pos hy0 hBA) hD₁
  · rw [sectorT0, div_lt_one hD₁]
    nlinarith
  · rw [sectorTau, one_lt_div hD₂]
    nlinarith
  · rw [sectorTau, sectorBound, div_lt_div_iff₀ hD₂ hD₃]
    have hdiff :
        (Aᵢ + Aⱼ) * (Aᵢ + Aₖ) * (Aᵢ * ((Aᵢ + v₀) + Aⱼ)) -
        (Aᵢ + Aⱼ) * (Aᵢ + v₀) * (Aᵢ * (Aᵢ + Aⱼ + Aₖ)) =
        Aᵢ * Aⱼ * (Aᵢ + Aⱼ) * (Aₖ - v₀) := by ring
    have hpos : 0 < Aᵢ * Aⱼ * (Aᵢ + Aⱼ) * (Aₖ - v₀) :=
      mul_pos (mul_pos (mul_pos hAᵢ hAⱼ) (add_pos hAᵢ hAⱼ)) (sub_pos.mpr hv1)
    linarith

end SectorBounds

end P837Formal.Network
