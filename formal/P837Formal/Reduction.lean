import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Algebraic reduction identities (Sections 4 and 5)

Formalizes the exact rational/polynomial identities of Sections 4 and 5 of `paper.tex`:
- Eq. `eq:bracket`: fractional linear `dlog` bracket and rational inverse
- Section 4.2 (`eq:cut`, `eq:pairs`): edge `34` elimination determinants
- Section 4.3 (`eq:five`): path through vertex `2`, Sherman-Morrison update, and `[u, v]_ℓ`
- Section 4.4 (`eq:triangle`, `eq:trianglejac`): vertex-8 star-triangle, `K_* = 1/U`, inverse,
  and exact `4×4` Jacobian determinant `-1 / (U^3 * p^2)`
- Section 4.5 (`eq:system`, `eq:source`): `3×3 → 2×2` Schur complement and Cramer's rule
- Section 4.6 (`eq:threeports`, `eq:HI`): the three table brackets and `H`, `I` simplifications
- Section 5 (`eq:four`, `eq:eleven`, `eq:quartic`): `D_4`, `E_1`, `P_*` (including the exact
  `X Y^2 w^2` discrepancy relative to arXiv:1301.3056v1 Eq. (98)), `T`, `J = (1+w) P_*`,
  and the `3×3` Jacobian `-(1+w)`.
-/

namespace P837Formal.Reduction

section Bracket

variable {R : Type*} [CommRing R]

/-- The determinant `[a*v + b, c*v + d]_v = a*d - b*c` from Section 4.1. -/
def bracket (a b c d : R) : R := a * d - b * c

/-- Bilinearity identities behind `eq:pairs`:
`[u, u + v] = [u + v, v] = [u, v]`. -/
theorem bracket_pairs (u₁ u₀ v₁ v₀ : R) :
    bracket u₁ u₀ (u₁ + v₁) (u₀ + v₀) = bracket u₁ u₀ v₁ v₀ ∧
    bracket (u₁ + v₁) (u₀ + v₀) v₁ v₀ = bracket u₁ u₀ v₁ v₀ := by
  refine ⟨?_, ?_⟩ <;> simp [bracket] <;> ring

/-- Numerator identity of `eq:bracket`: `d/dv (m/n) / (m/n) = [m, n]_v / (m*n)`. -/
theorem bracket_dlog_num (a b c d v : R) :
    a * (c * v + d) - c * (a * v + b) = bracket a b c d := by
  simp [bracket]; ring

/-- Edge `34` elimination determinants (Section 4.2, `eq:cut` and `eq:pairs`). -/
theorem cut_edge34_brackets (u v ψK f₄₁ f₄₀ : R)
    (hstar : ∀ x : R,
      (x * ψK + (u + v)) * ((x * u) * (x * v) + (x * u + x * v) * (x * f₄₁ + f₄₀))
        = (x * ψK + (u + v)) * ((x * u) * (x * v) + (x * u + x * v) * (x * f₄₁ + f₄₀)))
    (hroot : ψK * f₄₀ - (u + v) * f₄₁ = u * v) :
    bracket ψK (u + v) u 0 = -u * (u + v) ∧
    bracket ψK (u + v) v 0 = -v * (u + v) ∧
    bracket ψK (u + v) f₄₁ f₄₀ = u * v := by
  have _ := hstar
  refine ⟨by simp [bracket]; ring, by simp [bracket]; ring, ?_⟩
  simpa [bracket] using hroot

/-- Path elimination through vertex 2 (`eq:five`):
`u = Φ * ((ℓ + m + Res) * V_E + (m + η) * Δ_V)` and `Φ_K = Φ * (ℓ + m + Res)`. -/
theorem vertex2_bracket (Φ m Res η V_E Δ_V : R) :
    let u₁ := Φ * V_E
    let u₀ := Φ * ((m + Res) * V_E + (m + η) * Δ_V)
    let φ₁ := Φ
    let φ₀ := Φ * (m + Res)
    bracket u₁ u₀ φ₁ φ₀ = -Φ ^ 2 * (m + η) * Δ_V := by
  simp only [bracket]
  ring

/-- The same determinant holds for `[u, Φ_K - u]_ℓ`. -/
theorem vertex2_bracket_uv (Φ m Res η V_E Δ_V : R) :
    let u₁ := Φ * V_E
    let u₀ := Φ * ((m + Res) * V_E + (m + η) * Δ_V)
    let v₁ := Φ - u₁
    let v₀ := Φ * (m + Res) - u₀
    bracket u₁ u₀ v₁ v₀ = -Φ ^ 2 * (m + η) * Δ_V := by
  simp only [bracket]
  ring

/-- Three-port table determinants from Section 4.6 (lines 634–643). -/
theorem threeport_table (A₀ B C j₁ j₂ : R) :
    bracket 1 (-A₀) B (-(C ^ 2)) = A₀ * B - C ^ 2 ∧
    bracket A₀ (-(C ^ 2)) j₁ (C * j₂) = C * (A₀ * j₂ + C * j₁) ∧
    bracket 1 0 j₁ (A₀ * j₂) = A₀ * j₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [bracket] <;> ring

end Bracket

section BracketField

variable {K : Type*} [Field K]

/-- Fractional linear equivalence from Section 4.1:
`w = (a*v + b) / (c*v + d) ↔ v = (d*w - b) / (a - c*w)`. -/
theorem bracket_inv_iff (a b c d v w : K)
    (hn : c * v + d ≠ 0) (hden : a - c * w ≠ 0) :
    w = (a * v + b) / (c * v + d) ↔ v = (d * w - b) / (a - c * w) := by
  constructor
  · intro hw
    have h1 : w * (c * v + d) = a * v + b := (eq_div_iff hn).mp hw
    exact (eq_div_iff hden).mpr (by linear_combination -h1)
  · intro hv
    have h1 : v * (a - c * w) = d * w - b := (eq_div_iff hden).mp hv
    exact (eq_div_iff hn).mpr (by linear_combination -h1)

/-- Section 4.2 justification of `[f₀, f₄]_{x₁} = u * v` from `eq:star` at `x_* = -(u+v)/Ψ_K`. -/
theorem cut_edge34_f4_det (u v ψK f₄₁ f₄₀ : K) (hψ : ψK ≠ 0)
    (hstar_at_root : (-(u + v) / ψK) ^ 2 * u * v +
      (-(u + v) / ψK) * (u + v) * ((-(u + v) / ψK) * f₄₁ + f₄₀) = 0)
    (huv : u + v ≠ 0) :
    bracket ψK (u + v) f₄₁ f₄₀ = u * v := by
  simp only [bracket]
  have h2 : (-(u + v) / ψK) * (u * v) + (u + v) * ((-(u + v) / ψK) * f₄₁ + f₄₀) = 0 := by
    have : (-(u + v) / ψK) ^ 2 * u * v +
        (-(u + v) / ψK) * (u + v) * ((-(u + v) / ψK) * f₄₁ + f₄₀) =
        (-(u + v) / ψK) * ((-(u + v) / ψK) * (u * v) +
          (u + v) * ((-(u + v) / ψK) * f₄₁ + f₄₀)) := by ring
    exact (mul_eq_zero.mp (this ▸ hstar_at_root)).resolve_left
      (div_ne_zero (neg_ne_zero.mpr huv) hψ)
  have h3 : -(u + v) * u * v + (u + v) * (-(u + v) * f₄₁ + ψK * f₄₀) = 0 := by
    field_simp [hψ] at h2
    linear_combination h2
  have h4 : (u + v) * (ψK * f₄₀ - (u + v) * f₄₁ - u * v) = 0 := by
    linear_combination h3
  have h5 := (mul_eq_zero.mp h4).resolve_left huv
  linear_combination h5

/-- Vertex-8 star-triangle (`eq:triangle`) and exact inverse (`K_* = 1 / U`). -/
def triU (r s t : K) : K := r * s + r * t + s * t

def triK (α β γ δ : K) : K := α * β + α * γ + β * γ - (α + γ) * δ

theorem triangle_K_eq_inv_U (r s t p : K)
    (hU : triU r s t ≠ 0) (hp : p ≠ 0) :
    triK (t / triU r s t) (s / triU r s t + 1 / p) (r / triU r s t) (1 / p)
      = 1 / triU r s t := by
  unfold triK
  have hU_eq : triU r s t = r * s + r * t + s * t := rfl
  field_simp [hU, hp]
  rw [hU_eq]
  ring

theorem triangle_inverse (r s t p : K) (hU : triU r s t ≠ 0) (hp : p ≠ 0) :
    let U := triU r s t
    let α := t / U
    let β := s / U + 1 / p
    let γ := r / U
    let δ := 1 / p
    let Kstar := triK α β γ δ
    γ / Kstar = r ∧ (β - δ) / Kstar = s ∧ α / Kstar = t ∧ 1 / δ = p := by
  dsimp only
  have hK : triK (t / triU r s t) (s / triU r s t + 1 / p) (r / triU r s t) (1 / p)
      = 1 / triU r s t := triangle_K_eq_inv_U r s t p hU hp
  rw [hK]
  refine ⟨by field_simp [hU], by field_simp [hU, hp]; ring, by field_simp [hU], by field_simp [hp]⟩

/-- Exact `4×4` Jacobian determinant of `(r, s, t, p) ↦ (α, β, γ, δ)` in `eq:trianglejac`.
Equals `-1 / (U^3 * p^2)`, so `(dr∧ds∧dt∧dp)/(Up)^2 = -(dα∧dβ∧dγ∧dδ)/K_*`. -/
theorem triangle_jacobian_det (r s t p : K) (hU : triU r s t ≠ 0) (hp : p ≠ 0) :
    let U := triU r s t
    let U2 := U ^ 2
    Matrix.det (Matrix.of ![
      ![-t * (s + t) / U2, -t * (r + t) / U2, (U - t * (r + s)) / U2, 0],
      ![-s * (s + t) / U2, (U - s * (r + t)) / U2, -s * (r + s) / U2, -1 / p ^ 2],
      ![(U - r * (s + t)) / U2, -r * (r + t) / U2, -r * (r + s) / U2, 0],
      ![0, 0, 0, -1 / p ^ 2]]) = -1 / (U ^ 3 * p ^ 2) := by
  dsimp only
  -- Expand along row 3 (only entry (3,3) = -1/p^2 is nonzero), leaving a single 3×3 block.
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, zero_add, add_zero]
  have hsign : (-1 : K) ^ ((3 : Fin 4).val + (3 : Fin 4).val) = 1 := by norm_num
  rw [hsign, one_mul, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.of_apply,
    show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide,
    show (3 : Fin 4).succAbove 2 = 2 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  have hU_eq : triU r s t = r * s + r * t + s * t := rfl
  field_simp [hU, hp]
  rw [hU_eq]
  ring

/-- Vertex-6 elimination (`eq:system`, `eq:source`): `3×3` matrix determinant equals
`S * (A * B - C^2)`, and Cramer's rule gives `v₁ = (B * j₁ + C * j₂) / (A * B - C^2)`. -/
theorem vertex6_schur_and_cramer (S d g k α β γ Tstar L w : K) (hS : S ≠ 0) :
    let A₀ := d + k - d ^ 2 / S
    let B₀ := g + k - g ^ 2 / S
    let C₀ := k + d * g / S
    let A := A₀ + α + γ
    let B := B₀ + β + γ
    let C := C₀ + γ
    let j₁ := 1 / L - d * Tstar / S
    let j₂ := w / L - g * Tstar / S
    let Z := A * B - C ^ 2
    let M3 : Matrix (Fin 3) (Fin 3) K := Matrix.of ![
      ![S, d, g],
      ![d, d + k + α + γ, -k - γ],
      ![g, -k - γ, g + k + β + γ]]
    Matrix.det M3 = S * Z ∧
    (let v₁ := (B * j₁ + C * j₂) / Z
     let v₂ := (C * j₁ + A * j₂) / Z
     let v₀ := (Tstar - d * v₁ - g * v₂) / S
     Z ≠ 0 →
       S * v₀ + d * v₁ + g * v₂ = Tstar ∧
       d * v₀ + (d + k + α + γ) * v₁ + (-k - γ) * v₂ = 1 / L ∧
       g * v₀ + (-k - γ) * v₁ + (g + k + β + γ) * v₂ = w / L) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    field_simp [hS]
    ring
  · intro hZ
    set A := d + k - d ^ 2 / S + α + γ
    set B := g + k - g ^ 2 / S + β + γ
    set C := k + d * g / S + γ
    set j₁ := 1 / L - d * Tstar / S
    set j₂ := w / L - g * Tstar / S
    set Z := A * B - C ^ 2
    set v₁ := (B * j₁ + C * j₂) / Z
    set v₂ := (C * j₁ + A * j₂) / Z
    set v₀ := (Tstar - d * v₁ - g * v₂) / S
    have h1 : A * v₁ - C * v₂ = j₁ := by
      simp only [v₁, v₂]; field_simp [hZ]; simp only [Z]; ring
    have h2 : -C * v₁ + B * v₂ = j₂ := by
      simp only [v₁, v₂]; field_simp [hZ]; simp only [Z]; ring
    have hA : d + k + α + γ - d ^ 2 / S = A := by simp only [A]; ring
    have hB : g + k + β + γ - g ^ 2 / S = B := by simp only [B]; ring
    have hC : -k - γ - d * g / S = -C := by simp only [C]; ring
    refine ⟨by simp only [v₀]; field_simp [hS]; ring, ?_, ?_⟩
    · simp only [v₀]
      calc d * ((Tstar - d * v₁ - g * v₂) / S) + (d + k + α + γ) * v₁ + (-k - γ) * v₂
          = d * Tstar / S + (d + k + α + γ - d ^ 2 / S) * v₁ + (-k - γ - d * g / S) * v₂ := by
            field_simp [hS]; ring
        _ = d * Tstar / S + (A * v₁ - C * v₂) := by rw [hA, hC]; ring
        _ = d * Tstar / S + j₁ := by rw [h1]
        _ = 1 / L := by simp only [j₁]; ring
    · simp only [v₀]
      calc g * ((Tstar - d * v₁ - g * v₂) / S) + (-k - γ) * v₁ + (g + k + β + γ) * v₂
          = g * Tstar / S + (-k - γ - d * g / S) * v₁ + (g + k + β + γ - g ^ 2 / S) * v₂ := by
            field_simp [hS]; ring
        _ = g * Tstar / S + (-C * v₁ + B * v₂) := by rw [hB, hC]; ring
        _ = g * Tstar / S + j₂ := by rw [h2]
        _ = w / L := by simp only [j₂]; ring

/-- Simplifications of `H = M * j₂` and `I = M * A₀` in `eq:HI`. -/
theorem eq_HI (h x y z w : K)
    (hh : h ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hL : z * w + z + w ≠ 0)
    (hS : (1 / x + 1 / (z * w + z + w)) + 1 / y + (1 / h + w / (z * w + z + w)) ≠ 0) :
    let L := z * w + z + w
    let d := 1 / x + 1 / L
    let e := 1 / y
    let g := 1 / h + w / L
    let k := z / L
    let S := d + e + g
    let Tstar := e + (1 + w) / L
    let M := h * x * y * L * S
    let A₀ := d + k - d ^ 2 / S
    let j₂ := w / L - g * Tstar / S
    M * j₂ = h * y * w - x * (y + L) ∧
    M * A₀ = h * (L + x * y + x * (z + 1) + y * (z + w)) + y * (L + x * (z + 1)) := by
  dsimp only
  set L := z * w + z + w
  set d := 1 / x + 1 / L
  set e := 1 / y
  set g := 1 / h + w / L
  set k := z / L
  set S := d + e + g
  set Tstar := e + (1 + w) / L
  have hS_ne : S ≠ 0 := hS
  have hL_eq : L = z * w + z + w := rfl
  refine ⟨?_, ?_⟩
  · have h1 : h * x * y * L * S * (w / L - g * Tstar / S) =
        h * x * y * L * (w / L * S - g * Tstar) := by field_simp [hS_ne]
    rw [h1]
    simp only [S, d, e, g, Tstar]
    field_simp [hh, hx, hy, hL]
    rw [hL_eq]
    ring
  · have h1 : h * x * y * L * S * (d + k - d ^ 2 / S) =
        h * x * y * L * (d * (e + g) + k * S) := by
      field_simp [hS_ne]
      simp only [S]
      ring
    rw [h1]
    simp only [S, d, e, g, k]
    field_simp [hh, hx, hy, hL]
    rw [hL_eq]
    ring

end BracketField

section QuarticReduction

variable {R : Type*} [CommRing R]

/-- `L = z*w + z + w`. -/
def polyL (z w : R) : R := z * w + z + w

/-- `H = h*y*w - x*(y + L)` (`eq:HI`). -/
def polyH (h x y z w : R) : R := h * y * w - x * (y + polyL z w)

/-- `I` (`eq:HI`). -/
def polyI (h x y z w : R) : R :=
  h * (polyL z w + x * y + x * (z + 1) + y * (z + w)) + y * (polyL z w + x * (z + 1))

/-- `D₄ = [H, I]_h` (`eq:four`). -/
def polyD4 (x y z w : R) : R :=
  y ^ 2 * w * (polyL z w + x * (1 + z)) +
    x * (y + polyL z w) * (polyL z w + x * y + x * (1 + z) + y * (z + w))

/-- `E₁` after scaling `x = L * X`, `y = L * Y`. -/
def polyE1 (X Y z w : R) : R :=
  Y ^ 2 * w * (1 + X * (z + 1)) +
    X * (1 + Y) * (1 + X * Y * polyL z w + X * (z + 1) + Y * (z + w))

/-- `P_* = [L, E₁]_z` (`eq:eleven`). -/
def polyPstar (X Y w : R) : R :=
  Y ^ 2 * w * (1 + w + X) + X * (1 + Y) * (1 + w + X + Y * w ^ 2)

/-- The homogeneous quartic `T(a,b,c,d)` (`eq:quartic`). -/
def quarticT (a b c d : R) : R :=
  b * (a + c) * (a * c + b * d) - a * d * (b + c) * (c + d)

/-- The affine chart `J(a,b,c) = T(a,b,c,1)` (`eq:quartic`). -/
def quarticJ (a b c : R) : R := quarticT a b c 1

/-- `D₄ = [H, I]_h` (`eq:four`). -/
theorem bracket_HI_eq_D4 (x y z w : R) :
    bracket
      (y * w)
      (-x * (y + polyL z w))
      (polyL z w + x * y + x * (z + 1) + y * (z + w))
      (y * (polyL z w + x * (z + 1)))
    = polyD4 x y z w := by
  simp only [bracket, polyD4, polyL]
  ring

/-- Exact 29-monomial expanded form of `D₄` (matching `checks.txt` line 10). -/
theorem polyD4_expanded_29 (x y z w : R) :
    polyD4 x y z w =
      y ^ 2 * w ^ 2 + y ^ 2 * z * w + y ^ 2 * z * w ^ 2 +
      x * w ^ 2 + 2 * x * z * w + 2 * x * z * w ^ 2 + x * z ^ 2 +
      2 * x * z ^ 2 * w + x * z ^ 2 * w ^ 2 +
      x * y * w + x * y * w ^ 2 + x * y * z + 3 * x * y * z * w +
      x * y * z * w ^ 2 + x * y * z ^ 2 + x * y * z ^ 2 * w +
      2 * x * y ^ 2 * w + x * y ^ 2 * z + x * y ^ 2 * z * w +
      x ^ 2 * w + x ^ 2 * z + 2 * x ^ 2 * z * w + x ^ 2 * z ^ 2 +
      x ^ 2 * z ^ 2 * w + x ^ 2 * y + x ^ 2 * y * w +
      2 * x ^ 2 * y * z + x ^ 2 * y * z * w + x ^ 2 * y ^ 2 := by
  simp only [polyD4, polyL]
  ring

/-- Scaling `x = L * X`, `y = L * Y` gives `D₄(L*X, L*Y, z, w) = L^3 * E₁(X, Y, z, w)`. -/
theorem D4_scaling (X Y z w : R) :
    polyD4 (polyL z w * X) (polyL z w * Y) z w = polyL z w ^ 3 * polyE1 X Y z w := by
  simp only [polyD4, polyE1, polyL]
  ring

/-- Jacobian determinant of `(X, Y, z, w) ↦ (L*X, L*Y, z, w)` equals `L^2`. -/
theorem D4_scaling_jac (X Y z w : R) :
    let L := polyL z w
    Matrix.det (Matrix.of ![
      ![L, 0, X * (w + 1), X * (z + 1)],
      ![0, L, Y * (w + 1), Y * (z + 1)],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1]]) = L ^ 2 := by
  dsimp only
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, Matrix.of_apply]
  ring

/-- `P_* = [L, E₁]_z` (`eq:eleven`). -/
theorem bracket_LE1_eq_Pstar (X Y w : R) :
    let e1 := Y ^ 2 * w * X + X * (1 + Y) * (X * Y * (w + 1) + X + Y)
    let e0 := Y ^ 2 * w * (1 + X) + X * (1 + Y) * (1 + X * Y * w + X + Y * w)
    bracket (w + 1) w e1 e0 = polyPstar X Y w := by
  simp only [bracket, polyPstar]
  ring

/-- Exact 11-monomial form of `P_*` and discrepancy `X * Y^2 * w^2` relative to
Eq. (98) of arXiv:1301.3056v1 (matching `paper.tex` lines 703–705 and `verify.py` lines 195–197). -/
theorem Pstar_eleven_terms (X Y w : R) :
    let printed98 := X + X * w + X ^ 2 * Y + X ^ 2 + X * Y + X * Y * w +
      Y ^ 2 * w + Y ^ 2 * w ^ 2 + X * Y ^ 2 * w + X * Y * w ^ 2
    polyPstar X Y w = printed98 + X * Y ^ 2 * w ^ 2 := by
  simp only [polyPstar]
  ring

/-- Quartic identity `J(1 + (1+w)*Y, 1 + X, w) = (1 + w) * P_*(X, Y, w)` (`paper.tex` lines 718–724). -/
theorem quartic_eq_Pstar (X Y w : R) :
    quarticJ (1 + (1 + w) * Y) (1 + X) w = (1 + w) * polyPstar X Y w := by
  simp only [quarticJ, quarticT, polyPstar]
  ring

/-- Final `3×3` Jacobian determinant of `(X, Y, w) ↦ (1 + (1+w)*Y, 1 + X, w)` equals `-(1 + w)`. -/
theorem final_change_jac (Y w : R) :
    Matrix.det (Matrix.of ![
      ![0, 1 + w, Y],
      ![1, 0, 0],
      ![0, 0, 1]]) = -(1 + w) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  ring

end QuarticReduction

end P837Formal.Reduction
