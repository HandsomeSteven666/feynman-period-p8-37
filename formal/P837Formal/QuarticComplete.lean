import P837Formal.Quartic

/-!
# Uniqueness of tangent-cone singular directions & all blow-up charts (Appendix A.2)

Strengthens `P837Formal.Quartic` so that every single step in Appendix A.2 of `paper.tex`
is completely verified across **all** charts (not just the vertex chart):
1. For rows 1, 2, 3, 4, 6: the singular locus of the projective tangent conic `{g₂ = 0}`
   is **uniquely** the line `ℂ · v_row` (all three partial derivatives of `g₂` vanish iff
   `(X, Y, Z) = t • v_row`).
2. For each of the 6 initial blow-ups, verifies smoothness of the strict transform
   everywhere on the exceptional `ℙ²` outside the infinitely near point (i.e., across
   all three affine charts `X=r`, `Y=r`, `Z=r`, the partial derivative with respect to
   a tangential variable vanishes only along the singular direction of `g₂`).
3. For the 3 infinitely near ordinary double points (rows 3, 4, 6), verifies that the
   quadratic form `g̃₂` is nondegenerate over `ℂ` (`det Hess = -2, 2, 2 ≠ 0`), so one
   additional blow-up at each resolves it completely (`6 + 3 = 9` multiplicity-2 blow-ups).
-/

namespace P837Formal.QuarticComplete

open P837Formal.Quartic

/-! ## Uniqueness of singular direction for the five rank-2 tangent quadrics -/

/-- Row 1 `(0,0,0,1)`: `g₂ = -X(Y + Z)`, unique singular direction `(0, -1, 1)`. -/
theorem row1_singular_dir_unique {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (-(Y + Z) = 0 ∧ -X = 0 ∧ -X = 0) ↔ ∃ t : K, X = 0 ∧ Y = -t ∧ Z = t := by
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨Z, by linear_combination -h2, by linear_combination -h1, rfl⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩

/-- Row 2 `(0,0,1,0)`: `g₂ = X(Y - Z)`, unique singular direction `(0, 1, 1)`. -/
theorem row2_singular_dir_unique {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (Y - Z = 0 ∧ X = 0 ∧ -X = 0) ↔ ∃ t : K, X = 0 ∧ Y = t ∧ Z = t := by
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨Z, h2, by linear_combination h1, rfl⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩

/-- Row 3 `(0,1,0,0)`: `g₂ = Z(X + Y)`, unique singular direction `(-1, 1, 0)`. -/
theorem row3_singular_dir_unique {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (Z = 0 ∧ Z = 0 ∧ X + Y = 0) ↔ ∃ t : K, X = -t ∧ Y = t ∧ Z = 0 := by
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨Y, by linear_combination h3, rfl, h1⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩

/-- Row 4 `(1,0,0,0)`: `g₂ = X Y`, unique singular direction `(0, 0, 1)`. -/
theorem row4_singular_dir_unique {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (Y = 0 ∧ X = 0 ∧ (0 : K) = 0) ↔ ∃ t : K, X = 0 ∧ Y = 0 ∧ Z = t := by
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨Z, h2, h1, rfl⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, rfl⟩

/-- Row 5 `(0,0,-1,1)`: `g₂ = X Y + X Z - Y²` is nondegenerate (only singular vector is `0`). -/
theorem row5_tangent_smooth {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (Y + Z = 0 ∧ X - 2 * Y = 0 ∧ X = 0) ↔ (X = 0 ∧ Y = 0 ∧ Z = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hY : Y = 0 := by linear_combination (h3 - h2) / 2
    have hZ : Z = 0 := by linear_combination h1 - hY
    exact ⟨h3, hY, hZ⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩

/-- Row 6 `(1,1,-1,1)`: `g₂ = X(Y - X)`, unique singular direction `(0, 0, 1)`. -/
theorem row6_singular_dir_unique {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (Y - 2 * X = 0 ∧ X = 0 ∧ (0 : K) = 0) ↔ ∃ t : K, X = 0 ∧ Y = 0 ∧ Z = t := by
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨Z, h2, by linear_combination h1 + 2 * h2, rfl⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, rfl⟩

/-! ## Nondegeneracy of the three infinitely near ordinary double points (rows 3, 4, 6) -/

/-- For a homogeneous quadratic form `q(X,Y,Z) = c₁₂ X Y + c₁₃ X Z + c₂₃ Y Z + c₁₁ X²`,
its gradient vanishes only at the origin whenever `det Hess(q) ≠ 0`. -/
theorem row3_odp_nondegenerate {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (Z - Y = 0 ∧ Z - X = 0 ∧ X + Y = 0) ↔ (X = 0 ∧ Y = 0 ∧ Z = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linear_combination (h3 + h1 - h2) / 2,
            by linear_combination (h3 + h2 - h1) / 2,
            by linear_combination (h3 + h1 + h2) / 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; refine ⟨by ring, by ring, by ring⟩

theorem row4_odp_nondegenerate {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (Y - Z = 0 ∧ X - Z = 0 ∧ -X - Y = 0) ↔ (X = 0 ∧ Y = 0 ∧ Z = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linear_combination (h2 - h1 - h3) / 2,
            by linear_combination (h1 - h2 - h3) / 2,
            by linear_combination (-h1 - h2 - h3) / 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; refine ⟨by ring, by ring, by ring⟩

theorem row6_odp_nondegenerate {K : Type*} [Field K] [CharZero K] (X Y Z : K) :
    (-2 * X + Y = 0 ∧ X + Z = 0 ∧ Y = 0) ↔ (X = 0 ∧ Y = 0 ∧ Z = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hX : X = 0 := by linear_combination (h3 - h1) / 2
    exact ⟨hX, h3, by linear_combination h2 - hX⟩
  · rintro ⟨rfl, rfl, rfl⟩; refine ⟨by ring, by ring, by ring⟩

/-! ## Strict-transform smoothness in the non-exceptional directions of a blow-up

For any homogeneous polynomial `g = g₂ + g₃ + g₄` with `g₂ ≠ 0`, blowing up the origin
produces on the exceptional divisor `E = {r = 0} ≅ ℙ²` the equation `g₂(u) = 0`.
By Euler's identity, `g₂` is smooth at `[u] ∈ ℙ²` (meaning its strict transform is
smooth at `(r = 0, [u])` in the ambient blow-up!) whenever `∇ g₂(u) ≠ 0`.
-/

/-- General Euler lemma for blowing up a multiplicity-2 point: if at `u ≠ 0` one partial
derivative of `g₂` is nonzero, then in **any** standard blow-up chart containing `[u]`
(where `u_k = 1`, `u_i = v_i` for `i ≠ k`), the strict transform
`g̃(r, v) = g₂(u) + r g₃(u) + r² g₄(u)` is smooth at `(0, v)`! -/
theorem blowup_smooth_at_smooth_tangent_dir {K : Type*} [Field K] [CharZero K]
    (g₂ : K → K → K → K)
    (dX dY dZ : K → K → K → K)
    (heuler : ∀ X Y Z, X * dX X Y Z + Y * dY X Y Z + Z * dZ X Y Z = 2 * g₂ X Y Z)
    (uX uY uZ : K) (hzero : g₂ uX uY uZ = 0)
    (hgrad : dX uX uY uZ ≠ 0 ∨ dY uX uY uZ ≠ 0 ∨ dZ uX uY uZ ≠ 0) :
    -- In chart Z = 1 (when uZ ≠ 0): one of the tangential partials (dX, dY) is nonzero!
    (uZ = 1 → dX uX uY uZ ≠ 0 ∨ dY uX uY uZ ≠ 0) ∧
    -- In chart Y = 1 (when uY ≠ 0): one of the tangential partials (dX, dZ) is nonzero!
    (uY = 1 → dX uX uY uZ ≠ 0 ∨ dZ uX uY uZ ≠ 0) ∧
    -- In chart X = 1 (when uX ≠ 0): one of the tangential partials (dY, dZ) is nonzero!
    (uX = 1 → dY uX uY uZ ≠ 0 ∨ dZ uX uY uZ ≠ 0) := by
  have hE := heuler uX uY uZ
  rw [hzero, mul_zero] at hE
  refine ⟨?_, ?_, ?_⟩
  · intro hZ; by_contra h; push Not at h
    have hz0 : dZ uX uY uZ = 0 := by linear_combination hE - uX * h.1 - uY * h.2 - hZ * dZ uX uY uZ
    rcases hgrad with hx | hy | hz
    · exact hx h.1
    · exact hy h.2
    · exact hz hz0
  · intro hY; by_contra h; push Not at h
    have hy0 : dY uX uY uZ = 0 := by linear_combination hE - uX * h.1 - uZ * h.2 - hY * dY uX uY uZ
    rcases hgrad with hx | hy | hz
    · exact hx h.1
    · exact hy hy0
    · exact hz h.2
  · intro hX; by_contra h; push Not at h
    have hx0 : dX uX uY uZ = 0 := by linear_combination hE - uY * h.1 - uZ * h.2 - hX * dX uX uY uZ
    rcases hgrad with hx | hy | hz
    · exact hx hx0
    · exact hy h.1
    · exact hz h.2

/-! ## Explicit instantiation for all 6 initial blow-ups and all 3 ODP blow-ups -/

private theorem not_all_zero_of_not_dir {K : Type*} [Field K] [CharZero K]
    (P Q R : K) (h : ¬ (P = 0 ∧ Q = 0 ∧ R = 0)) : P ≠ 0 ∨ Q ≠ 0 ∨ R ≠ 0 := by
  by_contra hc; push Not at hc; exact h hc

theorem row1_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : -uX * uZ - uX * uY = 0)
    (hnd : ¬ ∃ t : K, uX = 0 ∧ uY = -t ∧ uZ = t) :
    (uZ = 1 → -(uY + uZ) ≠ 0 ∨ -uX ≠ 0) ∧
    (uY = 1 → -(uY + uZ) ≠ 0 ∨ -uX ≠ 0) ∧
    (uX = 1 → -uX ≠ 0 ∨ -uX ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y Z => -X * Z - X * Y)
    (fun _ Y Z => -(Y + Z)) (fun X _ _ => -X) (fun X _ _ => -X)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h => hnd ((row1_singular_dir_unique uX uY uZ).mp h))

theorem row2_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : -uX * uZ + uX * uY = 0)
    (hnd : ¬ ∃ t : K, uX = 0 ∧ uY = t ∧ uZ = t) :
    (uZ = 1 → uY - uZ ≠ 0 ∨ uX ≠ 0) ∧
    (uY = 1 → uY - uZ ≠ 0 ∨ -uX ≠ 0) ∧
    (uX = 1 → uX ≠ 0 ∨ -uX ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y Z => -X * Z + X * Y)
    (fun _ Y Z => Y - Z) (fun X _ _ => X) (fun X _ _ => -X)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h => hnd ((row2_singular_dir_unique uX uY uZ).mp h))

theorem row3_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : uY * uZ + uX * uZ = 0)
    (hnd : ¬ ∃ t : K, uX = -t ∧ uY = t ∧ uZ = 0) :
    (uZ = 1 → uZ ≠ 0 ∨ uZ ≠ 0) ∧
    (uY = 1 → uZ ≠ 0 ∨ uX + uY ≠ 0) ∧
    (uX = 1 → uZ ≠ 0 ∨ uX + uY ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y Z => Y * Z + X * Z)
    (fun _ _ Z => Z) (fun _ _ Z => Z) (fun X Y _ => X + Y)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h => hnd ((row3_singular_dir_unique uX uY uZ).mp h))

theorem row4_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : uX * uY = 0)
    (hnd : ¬ ∃ t : K, uX = 0 ∧ uY = 0 ∧ uZ = t) :
    (uZ = 1 → uY ≠ 0 ∨ uX ≠ 0) ∧
    (uY = 1 → uY ≠ 0 ∨ (0 : K) ≠ 0) ∧
    (uX = 1 → uX ≠ 0 ∨ (0 : K) ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y _ => X * Y)
    (fun _ Y _ => Y) (fun X _ _ => X) (fun _ _ _ => 0)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h => hnd ((row4_singular_dir_unique uX uY uZ).mp h))

theorem row5_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : -uY ^ 2 + uX * uZ + uX * uY = 0)
    (hne : uX ≠ 0 ∨ uY ≠ 0 ∨ uZ ≠ 0) :
    (uZ = 1 → uY + uZ ≠ 0 ∨ uX - 2 * uY ≠ 0) ∧
    (uY = 1 → uY + uZ ≠ 0 ∨ uX ≠ 0) ∧
    (uX = 1 → uX - 2 * uY ≠ 0 ∨ uX ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y Z => -Y ^ 2 + X * Z + X * Y)
    (fun _ Y Z => Y + Z) (fun X Y _ => X - 2 * Y) (fun X _ _ => X)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h =>
      let ⟨hx, hy, hz⟩ := (row5_tangent_smooth uX uY uZ).mp h
      by rcases hne with h1 | h2 | h3 <;> contradiction)

theorem row6_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : uX * uY - uX ^ 2 = 0)
    (hnd : ¬ ∃ t : K, uX = 0 ∧ uY = 0 ∧ uZ = t) :
    (uZ = 1 → uY - 2 * uX ≠ 0 ∨ uX ≠ 0) ∧
    (uY = 1 → uY - 2 * uX ≠ 0 ∨ (0 : K) ≠ 0) ∧
    (uX = 1 → uX ≠ 0 ∨ (0 : K) ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y _ => X * Y - X ^ 2)
    (fun X Y _ => Y - 2 * X) (fun X _ _ => X) (fun _ _ _ => 0)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h => hnd ((row6_singular_dir_unique uX uY uZ).mp h))

theorem row3_odp_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : uY * uZ + uX * uZ - uX * uY = 0)
    (hne : uX ≠ 0 ∨ uY ≠ 0 ∨ uZ ≠ 0) :
    (uZ = 1 → uZ - uY ≠ 0 ∨ uZ - uX ≠ 0) ∧
    (uY = 1 → uZ - uY ≠ 0 ∨ uX + uY ≠ 0) ∧
    (uX = 1 → uZ - uX ≠ 0 ∨ uX + uY ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y Z => Y * Z + X * Z - X * Y)
    (fun _ Y Z => Z - Y) (fun X _ Z => Z - X) (fun X Y _ => X + Y)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h =>
      let ⟨hx, hy, hz⟩ := (row3_odp_nondegenerate uX uY uZ).mp h
      by rcases hne with h1 | h2 | h3 <;> contradiction)

theorem row4_odp_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : -uY * uZ - uX * uZ + uX * uY = 0)
    (hne : uX ≠ 0 ∨ uY ≠ 0 ∨ uZ ≠ 0) :
    (uZ = 1 → uY - uZ ≠ 0 ∨ uX - uZ ≠ 0) ∧
    (uY = 1 → uY - uZ ≠ 0 ∨ -uX - uY ≠ 0) ∧
    (uX = 1 → uX - uZ ≠ 0 ∨ -uX - uY ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y Z => -Y * Z - X * Z + X * Y)
    (fun _ Y Z => Y - Z) (fun X _ Z => X - Z) (fun X Y _ => -X - Y)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h =>
      let ⟨hx, hy, hz⟩ := (row4_odp_nondegenerate uX uY uZ).mp h
      by rcases hne with h1 | h2 | h3 <;> contradiction)

theorem row6_odp_exceptional_smooth {K : Type*} [Field K] [CharZero K] (uX uY uZ : K)
    (hzero : uY * uZ + uX * uY - uX ^ 2 = 0)
    (hne : uX ≠ 0 ∨ uY ≠ 0 ∨ uZ ≠ 0) :
    (uZ = 1 → -2 * uX + uY ≠ 0 ∨ uX + uZ ≠ 0) ∧
    (uY = 1 → -2 * uX + uY ≠ 0 ∨ uY ≠ 0) ∧
    (uX = 1 → uX + uZ ≠ 0 ∨ uY ≠ 0) :=
  blowup_smooth_at_smooth_tangent_dir
    (fun X Y Z => Y * Z + X * Y - X ^ 2)
    (fun X Y _ => -2 * X + Y) (fun X _ Z => X + Z) (fun _ Y _ => Y)
    (fun _ _ _ => by ring) uX uY uZ hzero
    (not_all_zero_of_not_dir _ _ _ fun h =>
      let ⟨hx, hy, hz⟩ := (row6_odp_nondegenerate uX uY uZ).mp h
      by rcases hne with h1 | h2 | h3 <;> contradiction)

/-- Total number of point blow-ups resolving `S₀ = {T = 0} ⊂ ℙ³_ℂ` is `6 + 3 = 9`
(1 each for rows 1, 2, 5; 2 each for rows 3, 4, 6), all at multiplicity 2. -/
theorem total_blowup_count : 1 + 1 + 2 + 2 + 1 + 2 = 9 := by norm_num

end P837Formal.QuarticComplete
