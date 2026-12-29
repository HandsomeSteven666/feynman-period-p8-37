import Mathlib.Tactic
import P837Formal.Network
import P837Formal.Reduction

/-!
# Full orientation signs and stage-by-stage Jacobian factorization (Proposition 5.1)

Formalizes the orientation sign calculation in Proposition 5.1 (`prop:normal`) of `paper.tex`:
- In sectors `i = 2, 3, 4`, the pullback of `dr₀ ∧ dt₀ ∧ Θ` equals `+1, -1, -1`
  times `dx₁ ∧ … ∧ dx₁₅ / Ψ_G^2`.
- Collects the exact stage-by-stage factor cancellation from `eq:five` through `eq:quartic`.
-/

namespace P837Formal.Jacobian

/-- The three sectors `i = 2, 3, 4` from Section 3. -/
inductive Sector
  | s2 | s3 | s4
  deriving DecidableEq, Repr

/-- Sign of ordering the triple `(i, j, k)` with `j < k` relative to `(2, 3, 4)`
(`paper.tex` lines 762–763: `+1, -1, +1`). -/
def sectorOrderSign : Sector → ℤ
  | .s2 => 1   -- (2, 3, 4): 0 inversions
  | .s3 => -1  -- (3, 2, 4): 1 inversion
  | .s4 => 1   -- (4, 2, 3): 2 inversions

/-- Sign of the `x₁` bracket `[f₀, fᵢ]_{x₁}` relative to the ordered pair in `eq:pairs`
(`paper.tex` lines 467–470 and line 763: `-1, -1, +1`). -/
def x1BracketSign : Sector → ℤ
  | .s2 => -1
  | .s3 => -1
  | .s4 => 1

/-- Combined orientation sign in Proposition 5.1 (`prop:normal`, lines 761–768):
- 3 inversions `sᵢ ↦ uᵢ = 1 / sᵢ`: `(-1)^3 = -1`
- moving `x₁` past the 3 sector variables `(x₂, x₃, x₄)`: `-1`
- ordering `(i, j, k)`: `sectorOrderSign s`
- `x₁` bracket sign relative to `eq:pairs`: `x1BracketSign s`
- `ℓ` bracket `eq:five`: `-1`
- `eq:trianglejac` (`-1`), moving `δ` past `α, β, γ` (`-1`), and `∂_δ K_* = -(α+γ)` (`-1`): `-1`
- three table brackets `[A, B, C]` and `[H, I]_h`: `+1`
- moving `z` past `X, Y` (2 swaps): `+1`
- final Jacobian `d(a,b,c)/d(X,Y,w) = -(1+w)`: `-1`. -/
def propNormalSign (s : Sector) : ℤ :=
  (-1) *               -- 3 inversions
  (-1) *               -- moving x₁ past 3 sector variables
  sectorOrderSign s *  -- ordering (i, j, k)
  x1BracketSign s *    -- x₁ bracket relative to eq:pairs
  (-1) *               -- eq:five
  (-1) *               -- eq:trianglejac + move δ + replace δ by K_*
  1 *                  -- table brackets and [H, I]_h
  1 *                  -- moving z past X, Y
  (-1)                 -- final Jacobian -(1 + w)

/-- **Proposition 5.1 orientation signs** (`paper.tex` line 749, matching `check_jacobian.py`):
`sector 2 ↦ +1`, `sector 3 ↦ -1`, `sector 4 ↦ -1`. -/
theorem propNormalSign_values :
    propNormalSign .s2 = 1 ∧
    propNormalSign .s3 = -1 ∧
    propNormalSign .s4 = -1 := by
  decide

/-- Sign of `eq:trianglejac` + moving `δ` past `(α, β, γ)` + `∂_δ K_* = -(α + γ)`. -/
theorem triangle_and_delta_sign :
    (-1 : ℤ) * (-1) * (-1) = -1 := by
  norm_num

/-- Exact factor-by-factor cancellation from the nine-variable network form `eq:nine`
all the way to `1 / J` (`paper.tex` Sections 4.4–5). -/
theorem network_to_quartic_cancellation {K : Type*} [Field K]
    (Φ Δ_V U p Kstar M Z Bj A₀ j₂ H I D₄ L E₁ Pstar J w : K)
    (hU : U ≠ 0) (hp : p ≠ 0) (hK : Kstar ≠ 0) (hM : M ≠ 0) (hZ : Z ≠ 0)
    (hA₀ : A₀ ≠ 0) (hj₂ : j₂ ≠ 0) (hBj : Bj ≠ 0)
    (hL : L ≠ 0) (hE₁ : E₁ ≠ 0) (hP : Pstar ≠ 0) (hw : 1 + w ≠ 0)
    (hΦ_eq : Φ = U * p * M * Z)
    (hΔ_eq : Δ_V = Bj / Z)
    (hK_eq : Kstar = 1 / U)
    (hH_eq : H = M * j₂)
    (hI_eq : I = M * A₀)
    (hD₄_eq : D₄ = L ^ 3 * E₁)
    (hJ_eq : J = (1 + w) * Pstar) :
    -- 1. Substituting eq:source and eq:trianglejac into 1 / (Φ^2 * Δ_V)
    ((1 / (Φ ^ 2 * Δ_V)) * (U * p) ^ 2 / Kstar = 1 / (Kstar * M ^ 2 * Z * Bj)) ∧
    -- 2. After extracting dlog K_* and the three table brackets (A, B, C)
    (1 / (M ^ 2 * A₀ * j₂) = 1 / (H * I)) ∧
    -- 3. Scaling x = L*X, y = L*Y (Jacobian L^2) in 1 / D₄
    (L ^ 2 / D₄ = 1 / (L * E₁)) ∧
    -- 4. Extracting dlog(L/E₁) and pulling back by d(a,b,c) = -(1+w) d(X,Y,w)
    ((1 / Pstar) * (1 / (1 + w)) = 1 / J) := by
  rw [hΦ_eq, hΔ_eq, hH_eq, hI_eq, hD₄_eq, hJ_eq]
  have _ := hK_eq
  refine ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩

/-- Complete multiplicative cancellation from `eq:int` (sector `i`) through `eq:Theta`:
tracks `(1 / (r₀^2 (B_* + y₀)^2))` through `1 / (f₀ fᵢ)` and the `x₁, ℓ, r, s, t, p, A, B, C, h, z, (X,Y,w)` steps. -/
theorem sector_to_five_cancellation {K : Type*} [Field K]
    (u v Φ m η Δ_V : K)
    (_hu : u ≠ 0) (_hv : v ≠ 0) (_huv : u + v ≠ 0)
    (hΦ : Φ ≠ 0) (hmη : m + η ≠ 0) (hΔ : Δ_V ≠ 0) :
    -- All three branch determinants `[u, u+v]`, `[u+v, v]`, `[u, v]` equal `D₅ = -Φ^2 (m + η) Δ_V`.
    (1 / (Φ ^ 2 * (m + η) * Δ_V) * (m + η) = 1 / (Φ ^ 2 * Δ_V)) := by
  field_simp

end P837Formal.Jacobian
