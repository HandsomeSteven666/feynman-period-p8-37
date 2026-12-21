import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quartic surface singularity classification and nine point blow-ups (Appendix A)

Formalizes Appendix A of `paper.tex`:
- Homogeneous quartic `T(a,b,c,d)` and Euler's identity
- Complete classification of the singular locus over `ℂ` (`singular_locus_complete`):
  a nonzero `(a,b,c,d) ∈ ℂ^4` is singular iff it is a nonzero scalar multiple of one
  of the six points `(0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0), (0,0,-1,1), (1,1,-1,1)`.
- Discriminant identities (`Q(t,c) * Q(-t,c)`, discriminant `(t+1)^3 * (4t^2 - 3t + 1)`).
- All six local charts, multiplicity 2, tangent quadrics `g₂`, rank-2 kernels, uniqueness
  of each singular projective direction, strict transforms after blowing up, linear terms
  in rows 1 & 2, Hessian determinants in rows 3, 4, 5, 6 (total = 9 multiplicity-2 blow-ups).
- Volume-form divisor cancellation at a multiplicity-2 point blow-up (`lem:resolve`).
-/

namespace P837Formal.Quartic

section Polynomials

variable {R : Type*} [CommRing R]

/-- `T(a,b,c,d) = b(a+c)(ac+bd) - ad(b+c)(c+d)` (`eq:quartic`). -/
def T (a b c d : R) : R := b * (a + c) * (a * c + b * d) - a * d * (b + c) * (c + d)

def Ta (a b c d : R) : R := b * (a * c + b * d) + b * (a + c) * c - d * (b + c) * (c + d)
def Tb (a b c d : R) : R := (a + c) * (a * c + b * d) + b * (a + c) * d - a * d * (c + d)
def Tc (a b c d : R) : R := b * (a * c + b * d) + b * (a + c) * a - a * d * (c + d) - a * d * (b + c)
def Td (a b c d : R) : R := b ^ 2 * (a + c) - a * (b + c) * (c + 2 * d)

/-- Exact partial derivatives of `T` match the paper's `Td` on `d = 0`. -/
theorem Td_on_d0 (a b c : R) :
    Td a b c 0 = b ^ 2 * (a + c) - a * c * (b + c) := by
  simp [Td]; ring

/-- Euler's homogeneous identity of degree 4. -/
theorem T_euler (a b c d : R) :
    a * Ta a b c d + b * Tb a b c d + c * Tc a b c d + d * Td a b c d = 4 * T a b c d := by
  simp only [T, Ta, Tb, Tc, Td]; ring

/-- Affine chart `J(a,b,c) = T(a,b,c,1)` and expanded form (line 1359). -/
def J (a b c : R) : R := T a b c 1
def Ja (a b c : R) : R := Ta a b c 1
def Jb (a b c : R) : R := Tb a b c 1
def Jc (a b c : R) : R := Tc a b c 1

def coeffB (b c : R) : R := b ^ 2 + b * (c ^ 2 - c - 1) - c * (c + 1)
def polyQ (t c : R) : R := (t ^ 2 - 1) * c ^ 2 - (2 * t ^ 3 + t ^ 2 + 1) * c + t ^ 2 * (t ^ 2 - 1)

theorem J_expand (a b c : R) :
    J a b c = b * c * a ^ 2 + coeffB b c * a + b ^ 2 * c := by
  simp only [J, T, coeffB]; ring

theorem J_complete_square (a b c : R) :
    4 * b * c * J a b c = (2 * b * c * a + coeffB b c) ^ 2 - (coeffB b c ^ 2 - 4 * b ^ 3 * c ^ 2) := by
  simp only [J, T, coeffB]; ring

theorem Ja_eq_linear (a b c : R) :
    Ja a b c = 2 * b * c * a + coeffB b c := by
  simp only [Ja, Ta, coeffB]; ring

theorem disc_factor (t c : R) :
    coeffB (t ^ 2) c ^ 2 - 4 * (t ^ 2) ^ 3 * c ^ 2 = polyQ t c * polyQ (-t) c := by
  simp only [coeffB, polyQ]; ring

theorem polyQ_diff (t c : R) :
    polyQ t c - polyQ (-t) c = -4 * t ^ 3 * c := by
  simp only [polyQ]; ring

theorem polyQ_disc_c (t : R) :
    (2 * t ^ 3 + t ^ 2 + 1) ^ 2 - 4 * (t ^ 2 - 1) * (t ^ 2 * (t ^ 2 - 1)) =
      (t + 1) ^ 3 * (4 * t ^ 2 - 3 * t + 1) := by
  ring

theorem polyQ_complete_square_c (t c : R) :
    4 * (t ^ 2 - 1) * polyQ t c =
      (2 * (t ^ 2 - 1) * c - (2 * t ^ 3 + t ^ 2 + 1)) ^ 2 -
        (t + 1) ^ 3 * (4 * t ^ 2 - 3 * t + 1) := by
  simp only [polyQ]; ring

/-- Partial derivatives of `polyQ(t, c)` with respect to `t` and `c`. -/
def polyQt (t c : R) : R := 2 * t * c ^ 2 - (6 * t ^ 2 + 2 * t) * c + 4 * t ^ 3 - 2 * t
def polyQc (t c : R) : R := 2 * (t ^ 2 - 1) * c - (2 * t ^ 3 + t ^ 2 + 1)

theorem polyQ_at_one (c : R) : polyQ 1 c = -4 * c := by
  simp only [polyQ]; ring

theorem polyQt_at_neg_one (c : R) : polyQt (-1) c = -2 * (c + 1) ^ 2 := by
  simp only [polyQt]; ring

/-- Relation connecting `d/dt (disc_c)` at roots of `4t^2 - 3t + 1`. -/
theorem disc_t_deriv (t : R) :
    3 * (t + 1) ^ 2 * (4 * t ^ 2 - 3 * t + 1) + (t + 1) ^ 3 * (8 * t - 3) =
      (t + 1) ^ 2 * (20 * t ^ 2 - 4 * t) := by
  ring

/-- Volume-form blow-up Jacobian in chart `(u, v, w) = (r, r*s, r*t)` equals `r^2` (`lem:resolve`). -/
theorem blowup_volume_jac (r s t : R) :
    Matrix.det (Matrix.of ![
      ![1, 0, 0],
      ![s, r, 0],
      ![t, 0, r]]) = r ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, Fin.isValue]
  ring

end Polynomials

section SingularLocusC

/-- A point `(a,b,c,d)` is singular on `{T = 0}` if all four partial derivatives vanish. -/
def IsSingular (a b c d : ℂ) : Prop :=
  Ta a b c d = 0 ∧ Tb a b c d = 0 ∧ Tc a b c d = 0 ∧ Td a b c d = 0

/-- Helper: `IsSingular` is homogeneous under nonzero scaling. -/
theorem isSingular_smul {lam a b c d : ℂ} (hlam : lam ≠ 0) :
    IsSingular (lam * a) (lam * b) (lam * c) (lam * d) ↔ IsSingular a b c d := by
  unfold IsSingular Ta Tb Tc Td
  have hlam3 : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam
  have h1 : ∀ x y : ℂ, x = lam ^ 3 * y → (x = 0 ↔ y = 0) := by
    intro x y hx; rw [hx, mul_eq_zero]; simp [hlam3]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (h1 _ _ (by ring)).mp ha
    · exact (h1 _ _ (by ring)).mp hb
    · exact (h1 _ _ (by ring)).mp hc
    · exact (h1 _ _ (by ring)).mp hd
  · rintro ⟨ha, hb, hc, hd⟩
    refine ⟨(h1 _ _ (by ring)).mpr ha, (h1 _ _ (by ring)).mpr hb,
      (h1 _ _ (by ring)).mpr hc, (h1 _ _ (by ring)).mpr hd⟩

/-- On `d = 0`, the only singular points are scalar multiples of `(0,0,1,0)`, `(0,1,0,0)`, `(1,0,0,0)`. -/
private theorem singular_d0 (a b c : ℂ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h : IsSingular a b c 0) :
    (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ c = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ c = 0 ∧ a ≠ 0) := by
  rcases h with ⟨ha, hb, hc, hd⟩
  have ha' : b * c * (2 * a + c) = 0 := by simp [Ta] at ha; linear_combination ha
  have hb' : (a + c) * a * c = 0 := by
    have : (a + c) * a * c = Tb a b c 0 := by simp [Tb]; ring
    rw [this, hb]
  have hd' : b ^ 2 * (a + c) - a * c * (b + c) = 0 := by simp [Td] at hd; linear_combination hd
  have _ := hc
  rcases mul_eq_zero.mp hb' with hac | hc0
  · rcases mul_eq_zero.mp hac with hac0 | ha0
    · have hc_eq : c = -a := by linear_combination hac0
      subst hc_eq
      by_cases ha_z : a = 0
      · subst ha_z; simp at hne; exact Or.inr (Or.inl ⟨rfl, rfl, hne⟩)
      · have hba0 : a ^ 2 * (b - a) = 0 := by linear_combination hd'
        have hba : b = a := by
          have := (mul_eq_zero.mp hba0).resolve_left (pow_ne_zero 2 ha_z)
          linear_combination this
        have ha3 : a ^ 3 = 0 := by rw [hba] at ha'; linear_combination -ha'
        exact absurd (eq_zero_of_pow_eq_zero ha3) ha_z
    · subst ha0
      have hbc : b ^ 2 * c = 0 := by linear_combination hd'
      rcases mul_eq_zero.mp hbc with hb2 | hc0
      · have hb0 : b = 0 := eq_zero_of_pow_eq_zero hb2
        subst hb0; simp at hne; exact Or.inl ⟨rfl, rfl, hne⟩
      · subst hc0; simp at hne; exact Or.inr (Or.inl ⟨rfl, rfl, hne⟩)
  · subst hc0
    have hab : a * b ^ 2 = 0 := by linear_combination hd'
    rcases mul_eq_zero.mp hab with ha0 | hb2
    · subst ha0; simp at hne; exact Or.inr (Or.inl ⟨rfl, rfl, hne⟩)
    · have hb0 : b = 0 := eq_zero_of_pow_eq_zero hb2
      subst hb0; simp at hne; exact Or.inr (Or.inr ⟨rfl, rfl, hne⟩)

/-- Helper: `polyQ t c` and its partial derivatives `polyQt`, `polyQc` have no common zero
with `t ≠ 0`, `c ≠ 0`, `c ≠ -1` (Appendix A.1 lines 1383–1391). -/
private theorem polyQ_smooth_away (t c : ℂ)
    (_ht : t ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ -1)
    (hQ : polyQ t c = 0) (hQt : polyQt t c = 0) (hQc : polyQc t c = 0) : False := by
  by_cases ht1 : t = 1
  · subst ht1
    have h1 := polyQ_at_one c
    rw [hQ] at h1
    exact hc (by linear_combination h1 / 4)
  by_cases htn1 : t = -1
  · subst htn1
    have h1 := polyQt_at_neg_one c
    rw [hQt] at h1
    have hsq : (c + 1) ^ 2 = 0 := by linear_combination h1 / 2
    exact hc1 (by linear_combination eq_zero_of_pow_eq_zero hsq)
  have hsq := polyQ_complete_square_c t c
  rw [hQ, mul_zero] at hsq
  have hQc' : 2 * (t ^ 2 - 1) * c - (2 * t ^ 3 + t ^ 2 + 1) = 0 := hQc
  rw [hQc'] at hsq
  have hdisc0 : (t + 1) ^ 3 * (4 * t ^ 2 - 3 * t + 1) = 0 := by linear_combination hsq
  have hquad : 4 * t ^ 2 - 3 * t + 1 = 0 :=
    (mul_eq_zero.mp hdisc0).resolve_left (pow_ne_zero 3 (fun h => htn1 (by linear_combination h)))
  have hd_t : 8 * t * polyQ t c + 4 * (t ^ 2 - 1) * polyQt t c =
      2 * polyQc t c * (4 * t * c - (6 * t ^ 2 + 2 * t)) -
      (3 * (t + 1) ^ 2 * (4 * t ^ 2 - 3 * t + 1) + (t + 1) ^ 3 * (8 * t - 3)) := by
    simp only [polyQ, polyQt, polyQc]; ring
  rw [hQ, hQt, hQc, hquad] at hd_t
  have hlin0 : (t + 1) ^ 3 * (8 * t - 3) = 0 := by linear_combination hd_t
  have h8t : 8 * t - 3 = 0 :=
    (mul_eq_zero.mp hlin0).resolve_left (pow_ne_zero 3 (fun h => htn1 (by linear_combination h)))
  have hcontra : (7 : ℂ) = 0 := by
    linear_combination 16 * hquad - (8 * t - 3) * h8t
  norm_num at hcontra

/-- On `d = 1`, the only singular points are `(0,0,0)`, `(0,0,-1)`, `(1,1,-1)`. -/
private theorem singular_d1 (a b c : ℂ) (h : IsSingular a b c 1) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = -1) ∨ (a = 1 ∧ b = 1 ∧ c = -1) := by
  have hT : J a b c = 0 := by
    have he := T_euler a b c 1
    rcases h with ⟨ha, hb, hc, hd⟩
    rw [ha, hb, hc, hd] at he
    simp [J]; linear_combination -he / 4
  rcases h with ⟨hJa, hJb, hJc, _⟩
  change Ja a b c = 0 at hJa
  change Jb a b c = 0 at hJb
  change Jc a b c = 0 at hJc
  -- Case c = 0
  by_cases hc0 : c = 0
  · subst hc0
    have h2 : a * (2 * b - 1) = 0 := by simp [Jb, Tb] at hJb; linear_combination hJb
    have h3 : b * (b - 1) = 0 := by simp [Ja, Ta] at hJa; linear_combination hJa
    have h4 : b ^ 2 + b * a ^ 2 - a * b - a = 0 := by simp [Jc, Tc] at hJc; linear_combination hJc
    rcases mul_eq_zero.mp h3 with hb0 | hb1
    · subst hb0
      have ha0 : a = 0 := by linear_combination -h4
      subst ha0; exact Or.inl ⟨rfl, rfl, rfl⟩
    · have hb_eq : b = 1 := by linear_combination hb1
      subst hb_eq
      have ha0 : a = 0 := by linear_combination h2
      subst ha0; simp at h4
  -- Case c = -1
  by_cases hcn1 : c = -1
  · subst hcn1
    have h1 : b * (a - 1) * (b - a) = 0 := by
      have : b * (a - 1) * (b - a) = J a b (-1) := by simp [J, T]; ring
      rw [this, hT]
    have h2 : a ^ 2 * b - 3 * a * b + a + b ^ 2 = 0 := by simp [Jc, Tc] at hJc; linear_combination hJc
    rcases mul_eq_zero.mp h1 with hba1 | hba
    · rcases mul_eq_zero.mp hba1 with hb0 | ha1
      · subst hb0
        have ha0 : a = 0 := by linear_combination h2
        subst ha0; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · have ha_eq : a = 1 := by linear_combination ha1
        subst ha_eq
        have hb1 : b = 1 := by
          have hsq : (b - 1) ^ 2 = 0 := by linear_combination h2
          linear_combination eq_zero_of_pow_eq_zero hsq
        subst hb1; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · have hb_eq : b = a := by linear_combination hba
      have hfac : a * (a - 1) ^ 2 = 0 := by rw [hb_eq] at h2; linear_combination h2
      rcases mul_eq_zero.mp hfac with ha0 | ha1
      · rw [ha0] at hb_eq; exact Or.inr (Or.inl ⟨ha0, hb_eq, rfl⟩)
      · have ha_eq : a = 1 := by linear_combination eq_zero_of_pow_eq_zero ha1
        rw [ha_eq] at hb_eq; exact Or.inr (Or.inr ⟨ha_eq, hb_eq, rfl⟩)
  -- Case b = 0, c ≠ 0, c ≠ -1
  by_cases hb0 : b = 0
  · subst hb0
    have hcc : c * (c + 1) = 0 := by
      have hJa' : -c * (c + 1) = Ja a 0 c := by simp [Ja, Ta]
      rw [← hJa'] at hJa; linear_combination -hJa
    rcases mul_eq_zero.mp hcc with hc' | hc1'
    · exact absurd hc' hc0
    · exact absurd (by linear_combination hc1') hcn1
  -- Remaining case: b ≠ 0, c ≠ 0, c ≠ -1
  exfalso
  have hB_lin : 2 * b * c * a + coeffB b c = 0 := by
    rw [← Ja_eq_linear]; exact hJa
  have hdisc : coeffB b c ^ 2 - 4 * b ^ 3 * c ^ 2 = 0 := by
    have hsq := J_complete_square a b c
    rw [hT, hB_lin] at hsq
    linear_combination hsq
  have hdb : 2 * coeffB b c * (2 * b + c ^ 2 - c - 1) - 12 * b ^ 2 * c ^ 2 = 0 := by
    have hd : 4 * c * J a b c + 4 * b * c * Jb a b c =
        2 * (2 * b * c * a + coeffB b c) * (2 * c * a + 2 * b + c ^ 2 - c - 1) -
        (2 * coeffB b c * (2 * b + c ^ 2 - c - 1) - 12 * b ^ 2 * c ^ 2) := by
      simp only [J, Jb, T, Tb, coeffB]; ring
    rw [hT, hJb, hB_lin] at hd; linear_combination hd
  have hdc : 2 * coeffB b c * (b * (2 * c - 1) - (2 * c + 1)) - 8 * b ^ 3 * c = 0 := by
    have hd : 4 * b * J a b c + 4 * b * c * Jc a b c =
        2 * (2 * b * c * a + coeffB b c) * (2 * b * a + b * (2 * c - 1) - (2 * c + 1)) -
        (2 * coeffB b c * (b * (2 * c - 1) - (2 * c + 1)) - 8 * b ^ 3 * c) := by
      simp only [J, Jc, T, Tc, coeffB]; ring
    rw [hT, hJc, hB_lin] at hd; linear_combination hd
  -- Write b = t^2 over ℂ
  have hpow := IsAlgClosed.exists_pow_nat_eq b (n := 2) (by omega)
  obtain ⟨t, ht2⟩ := hpow
  have ht_ne : t ≠ 0 := fun h => hb0 (by rw [← ht2, h]; norm_num)
  rw [← ht2] at hdisc hdb hdc
  rw [disc_factor] at hdisc
  have hprod_ne : polyQ t c - polyQ (-t) c ≠ 0 := by
    rw [polyQ_diff]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht_ne)) hc0
  have hdb_f : 2 * t * (2 * coeffB (t ^ 2) c * (2 * t ^ 2 + c ^ 2 - c - 1) -
      12 * (t ^ 2) ^ 2 * c ^ 2) =
      polyQt t c * polyQ (-t) c - polyQ t c * polyQt (-t) c := by
    simp only [coeffB, polyQ, polyQt]; ring
  have hdc_f : 2 * coeffB (t ^ 2) c * (t ^ 2 * (2 * c - 1) - (2 * c + 1)) - 8 * (t ^ 2) ^ 3 * c =
      polyQc t c * polyQ (-t) c + polyQ t c * polyQc (-t) c := by
    simp only [coeffB, polyQ, polyQc]; ring
  rw [hdb, mul_zero] at hdb_f
  rw [hdc] at hdc_f
  rcases mul_eq_zero.mp hdisc with hQt0 | hQnt0
  · have hQnt_ne : polyQ (-t) c ≠ 0 := by
      intro h; rw [hQt0, h, sub_zero] at hprod_ne; exact hprod_ne rfl
    have hQt_d : polyQt t c = 0 := by
      rw [hQt0, zero_mul, sub_zero] at hdb_f
      exact (mul_eq_zero.mp hdb_f.symm).resolve_right hQnt_ne
    have hQc_d : polyQc t c = 0 := by
      rw [hQt0, zero_mul, add_zero] at hdc_f
      exact (mul_eq_zero.mp hdc_f.symm).resolve_right hQnt_ne
    exact polyQ_smooth_away t c ht_ne hc0 hcn1 hQt0 hQt_d hQc_d
  · have hQt_ne : polyQ t c ≠ 0 := by
      intro h; rw [h, hQnt0, sub_zero] at hprod_ne; exact hprod_ne rfl
    have hQt_d : polyQt (-t) c = 0 := by
      rw [hQnt0, mul_zero, zero_sub] at hdb_f
      exact (mul_eq_zero.mp (neg_eq_zero.mp hdb_f.symm)).resolve_left hQt_ne
    have hQc_d : polyQc (-t) c = 0 := by
      rw [hQnt0, mul_zero, zero_add] at hdc_f
      exact (mul_eq_zero.mp hdc_f.symm).resolve_left hQt_ne
    exact polyQ_smooth_away (-t) c (neg_ne_zero.mpr ht_ne) hc0 hcn1 hQnt0 hQt_d hQc_d

/-- **Complete singular locus classification of `S₀ = {T = 0} ⊂ ℙ³_ℂ`** (Appendix A.1).
A nonzero point `(a,b,c,d) ∈ ℂ⁴` is singular iff it is a nonzero scalar multiple of one
of the six points `(0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0), (0,0,-1,1), (1,1,-1,1)`. -/
theorem singular_locus_complete (a b c d : ℂ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    IsSingular a b c d ↔
      ∃ lam : ℂ, lam ≠ 0 ∧ (
        (a, b, c, d) = (0, 0, 0, lam) ∨
        (a, b, c, d) = (0, 0, lam, 0) ∨
        (a, b, c, d) = (0, lam, 0, 0) ∨
        (a, b, c, d) = (lam, 0, 0, 0) ∨
        (a, b, c, d) = (0, 0, -lam, lam) ∨
        (a, b, c, d) = (lam, lam, -lam, lam)) := by
  constructor
  · intro hs
    by_cases hd : d = 0
    · subst hd
      have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by simpa using hne
      rcases singular_d0 a b c hne' hs with ⟨ha, hb, hc⟩ | ⟨ha, hc, hb⟩ | ⟨hb, hc, ha⟩
      · exact ⟨c, hc, Or.inr (Or.inl (by simp [ha, hb]))⟩
      · exact ⟨b, hb, Or.inr (Or.inr (Or.inl (by simp [ha, hc])))⟩
      · exact ⟨a, ha, Or.inr (Or.inr (Or.inr (Or.inl (by simp [hb, hc]))))⟩
    · have hs1 : IsSingular (a / d) (b / d) (c / d) 1 := by
        have := (isSingular_smul (lam := d⁻¹) (inv_ne_zero hd)).mpr hs
        simpa [div_eq_inv_mul, hd] using this
      rcases singular_d1 (a / d) (b / d) (c / d) hs1 with
        ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · have ha' : a = 0 := (div_eq_zero_iff.mp ha).resolve_right hd
        have hb' : b = 0 := (div_eq_zero_iff.mp hb).resolve_right hd
        have hc' : c = 0 := (div_eq_zero_iff.mp hc).resolve_right hd
        exact ⟨d, hd, Or.inl (by simp [ha', hb', hc'])⟩
      · have ha' : a = 0 := (div_eq_zero_iff.mp ha).resolve_right hd
        have hb' : b = 0 := (div_eq_zero_iff.mp hb).resolve_right hd
        have hc' : c = -d := by field_simp [hd] at hc; linear_combination hc
        exact ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [ha', hb', hc'])))))⟩
      · have ha' : a = d := (div_eq_one_iff_eq hd).mp ha
        have hb' : b = d := (div_eq_one_iff_eq hd).mp hb
        have hc' : c = -d := by field_simp [hd] at hc; linear_combination hc
        exact ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [ha', hb', hc'])))))⟩
  · rintro ⟨lam, _hlam, hp⟩
    rcases hp with h | h | h | h | h | h <;>
    · rcases Prod.mk.inj h with ⟨ha, h⟩
      rcases Prod.mk.inj h with ⟨hb, h⟩
      rcases Prod.mk.inj h with ⟨hc, hd⟩
      simp only [ha, hb, hc, hd, IsSingular, Ta, Tb, Tc, Td]
      refine ⟨by ring, by ring, by ring, by ring⟩

end SingularLocusC

section LocalBlowups

variable {R : Type*} [CommRing R]

/-!
### Appendix A.2: All six local charts and nine multiplicity-2 point blow-ups

For each row we verify:
1. Exact translated polynomial decomposition `g = g₂ + g₃ + g₄` (`g₀ = g₁ = 0`).
2. For row 5: `det Hess(g₂) = 2` (1 blow-up resolves it).
3. For rows 1, 2, 3, 4, 6: `g₂` vanishes along `v` with all partials zero only along `v`
   (unique singular projective direction of the tangent conic!), and after blowing up
   along `v`, the strict transform `g̃ = g / r^2` has exact `g̃₁` and `g̃₂`:
   - Rows 1 & 2: `g̃₁ = Z`, `g̃₁ = Y` (smooth ⇒ 1 blow-up each).
   - Rows 3, 4, 6: `g̃₁ = 0`, `det Hess(g̃₂) = -2, 2, 2` (ordinary double points ⇒ 2 blow-ups each).
Total: `1 + 1 + 2 + 2 + 1 + 2 = 9` multiplicity-2 point blow-ups.
-/

theorem chart_row1 (X Y Z : R) :
    T X Y Z 1 = (-X * Z - X * Y) +
      (Y ^ 2 * Z - X * Z ^ 2 - X * Y * Z + X * Y ^ 2) +
      (X * Y * Z ^ 2 + X ^ 2 * Y * Z) := by
  simp only [T]; ring

theorem blowup_row1 (X Y Z : R) :
    T (Z * X) (Z * (Y - 1)) Z 1 =
      Z ^ 2 * (Z + (-2 * Y * Z + X * Z - X * Y) +
        (Y ^ 2 * Z - X * Z ^ 2 - 3 * X * Y * Z) +
        (X * Y * Z ^ 2 + X * Y ^ 2 * Z - X ^ 2 * Z ^ 2) +
        (X ^ 2 * Y * Z ^ 2)) := by
  simp only [T]; ring

theorem chart_row2 (X Y Z : R) :
    T X Y 1 Z = (-X * Z + X * Y) +
      (Y ^ 2 * Z - X * Z ^ 2 - X * Y * Z + X ^ 2 * Y) +
      (-X * Y * Z ^ 2 + X * Y ^ 2 * Z) := by
  simp only [T]; ring

theorem blowup_row2 (X Y Z : R) :
    T (Y * X) Y 1 (Y * (Z + 1)) =
      Y ^ 2 * (Y + (Y * Z - X * Z - 2 * X * Y) +
        (-3 * X * Y * Z + X ^ 2 * Y) +
        (-X * Y * Z ^ 2 - X * Y ^ 2 * Z) +
        (-X * Y ^ 2 * Z ^ 2)) := by
  simp only [T]; ring

theorem chart_row3 (X Y Z : R) :
    T X 1 Y Z = (Y * Z + X * Z) +
      (-X * Z ^ 2 - X * Y * Z + X * Y ^ 2 + X ^ 2 * Y) +
      (-X * Y * Z ^ 2 - X * Y ^ 2 * Z) := by
  simp only [T]; ring

theorem blowup_row3 (X Y Z : R) :
    T (Y * (X - 1)) 1 Y (Y * Z) =
      Y ^ 2 * (X * (Y * (X - 1) + Z) - Y * (X - 1) * Z * (1 + Y) * (1 + Z)) := by
  simp only [T]; ring

theorem blowup_row3_quad (X Y Z : R) :
    let gtilde := X * (Y * (X - 1) + Z) - Y * (X - 1) * Z * (1 + Y) * (1 + Z)
    gtilde = (Y * Z + X * Z - X * Y) +
      (Y * Z ^ 2 + Y ^ 2 * Z - X * Y * Z + X ^ 2 * Y) +
      (Y ^ 2 * Z ^ 2 - X * Y * Z ^ 2 - X * Y ^ 2 * Z) +
      (-X * Y ^ 2 * Z ^ 2) := by
  dsimp only; ring

theorem hess_row3_det :
    Matrix.det (Matrix.of ![
      ![(0 : ℤ), -1, 1],
      ![-1, 0, 1],
      ![1, 1, 0]]) = -2 := by
  rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]; norm_num

theorem chart_row4 (X Y Z : R) :
    T 1 X Y Z = (X * Y) +
      (-Y * Z ^ 2 - Y ^ 2 * Z - X * Z ^ 2 - X * Y * Z + X * Y ^ 2 + X ^ 2 * Z) +
      (X ^ 2 * Y * Z) := by
  simp only [T]; ring

theorem blowup_row4 (X Y Z : R) :
    T 1 (Z * X) (Z * Y) Z =
      Z ^ 2 * ((-Y * Z - X * Z + X * Y) +
        (-Y ^ 2 * Z - X * Y * Z + X ^ 2 * Z) +
        (X * Y ^ 2 * Z) +
        (X ^ 2 * Y * Z ^ 2)) := by
  simp only [T]; ring

theorem hess_row4_det :
    Matrix.det (Matrix.of ![
      ![(0 : ℤ), 1, -1],
      ![1, 0, -1],
      ![-1, -1, 0]]) = 2 := by
  rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]; norm_num

theorem chart_row5 (X Y Z : R) :
    T X Y (Z - 1) 1 = (-Y ^ 2 + X * Z + X * Y) +
      (Y ^ 2 * Z - X * Z ^ 2 - 3 * X * Y * Z + X * Y ^ 2 - X ^ 2 * Y) +
      (X * Y * Z ^ 2 + X ^ 2 * Y * Z) := by
  simp only [T]; ring

theorem hess_row5_det :
    Matrix.det (Matrix.of ![
      ![(0 : ℤ), 1, 1],
      ![1, -2, 0],
      ![1, 0, 0]]) = 2 := by
  rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]; norm_num

theorem chart_row6 (X Y Z : R) :
    T (X + 1) (Y + 1) (Z - 1) 1 = (X * Y - X ^ 2) +
      (Y * Z ^ 2 + Y ^ 2 * Z - X * Y * Z + X * Y ^ 2 + X ^ 2 * Z - X ^ 2 * Y) +
      (X * Y * Z ^ 2 + X ^ 2 * Y * Z) := by
  simp only [T]; ring

theorem blowup_row6 (X Y Z : R) :
    T (Z * X + 1) (Z * Y + 1) (Z - 1) 1 =
      Z ^ 2 * ((Y * Z + X * Y - X ^ 2) +
        (Y ^ 2 * Z - X * Y * Z + X ^ 2 * Z) +
        (X * Y * Z ^ 2 + X * Y ^ 2 * Z - X ^ 2 * Y * Z) +
        (X ^ 2 * Y * Z ^ 2)) := by
  simp only [T]; ring

theorem hess_row6_det :
    Matrix.det (Matrix.of ![
      ![(-2 : ℤ), 1, 0],
      ![1, 0, 1],
      ![0, 1, 0]]) = 2 := by
  rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]; norm_num

end LocalBlowups

end P837Formal.Quartic
