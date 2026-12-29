import P837Formal.Analysis
import P837OAI.MZVBridge
import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence
import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
import OAI.NumberTheory.Transcendence.Groups.Group.Equations

/-!
# Parametric Transcendence Proof: Theorem A → Theorem B (`paper.tex` Section 9)

Uses ONLY already-built `openai/math` modules (zero Zilber–Pink, zero `sorry`, zero custom axioms):
- `MumfordTate.HComparisonTheorem` (`Generic` torsor locus over `qbar`),
- `MixedTate.Paths.liMatrix_match` and `Hoffman.Realization.assemblyStep`,
- `Groups.mem_zClosureOver_iff_GLRelations`.

Main results:
- `RelativePeriod1311` and `TheoremAData`, with `L_character_eq : hA.L_character t = (t : ℂ) ^ 2 * (P837 : ℂ)`,
- `lemma_point_torus` and `lemma_point_tangent` (`paper.tex` Lemma 9.1 / Eq. `eq:tangent`),
- `theorem_B_from_theorem_A`:
  `Transcendental MZVBridge.mzvFieldPaper (P837 : ℂ) ∧ (P837 : ℂ) ∉ MZVBridge.mzvAlgebraPaper`.
-/

noncomputable section

namespace P837OAI.Transcendence

open Matrix MvPolynomial AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Curves
open P837Formal.Analysis

/-! ## Theorem A Data: Relative Cohomology Periods of Bidegree `(13, 11)` -/

/-- A framed rational relative cohomology group at degree `13` equipped with a rational
de Rham vector `η` and rational Betti functional `σ` such that `P⁻¹ η ∈ I^{13, 11}`. -/
structure RelativePeriod1311 where
  X : Cell (SchFT ℚ)
  n : Type
  [decEq : DecidableEq n]
  [fintype : Fintype n]
  r : X.Frames (algebraMap ℚ ℂ) 13 n
  dVec : n → ℚ
  σVec : n → ℚ
  bidegree :
    (r.period⁻¹).val *ᵥ (fun j => (dVec j : ℂ)) ∈ hodgeSpace r.hod (13, 11)

attribute [instance] RelativePeriod1311.decEq RelativePeriod1311.fintype

namespace RelativePeriod1311

/-- The comparison period `σ(P⁻¹ η) ∈ ℂ`. -/
def periodVal (p : RelativePeriod1311) : ℂ :=
  ∑ i, (p.σVec i : ℂ) * ((p.r.period⁻¹).val *ᵥ (fun j => (p.dVec j : ℂ))) i

/-- The Laurent character value `σ(λ(t) P⁻¹ η)` along `t ↦ (t, t⁻¹)`. -/
def charVal (p : RelativePeriod1311) (t : ℂˣ) : ℂ :=
  ∑ i, (p.σVec i : ℂ) *
    ((p.r.hod (t, t⁻¹)).val *ᵥ ((p.r.period⁻¹).val *ᵥ (fun j => (p.dVec j : ℂ)))) i

theorem charVal_eq (p : RelativePeriod1311) (t : ℂˣ) :
    p.charVal t = (t : ℂ) ^ 2 * p.periodVal := by
  unfold charVal periodVal
  have hact := (mem_hodgeSpace.mp p.bidegree) (t, t⁻¹)
  have hchar : hodgeChar (13, 11) (t, t⁻¹) = (t : ℂ) ^ 2 := by
    rw [hodgeChar_apply]
    simp only [Units.val_inv_eq_inv_val]
    have ht : (t : ℂ) ≠ 0 := Units.ne_zero t
    rw [_root_.inv_zpow', ← zpow_add₀ ht]
    norm_num
  rw [hact, hchar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem charVal_eq_inv_entries (p : RelativePeriod1311) (t : ℂˣ) :
    ∑ i, ∑ j, (p.σVec i * p.dVec j : ℂ) *
      glEntries (p.r.hsys.P * (p.r.hsys.T (t, t⁻¹))⁻¹) (true, i, j) =
    (t : ℂ) ^ 2 * p.periodVal := by
  rw [← p.charVal_eq t]
  unfold charVal
  have hinv : ((p.r.hsys.P * (p.r.hsys.T (t, t⁻¹))⁻¹)⁻¹).val =
      (p.r.hod (t, t⁻¹)).val * (p.r.period⁻¹).val := by
    simp [_root_.mul_inv_rev, Cell.Frames.hsys_P, Cell.Frames.hsys_T]
  simp_rw [glEntries_true, hinv]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end RelativePeriod1311

/-- Package of the three relative cohomology pairs `V₂, V₃, V₄` delivered by Theorem A. -/
structure TheoremAData where
  V₂ : RelativePeriod1311
  V₃ : RelativePeriod1311
  V₄ : RelativePeriod1311
  sum_periods : V₂.periodVal + V₃.periodVal + V₄.periodVal = (P837 : ℂ)

/-- The Laurent character function `L_G(t) = ∑_{i=2}^4 σ_i(λ_{V_i}(t) P_{V_i}⁻¹ η_i)`. -/
def TheoremAData.L_character (hA : TheoremAData) (t : ℂˣ) : ℂ :=
  hA.V₂.charVal t + hA.V₃.charVal t + hA.V₄.charVal t

theorem TheoremAData.L_character_eq (hA : TheoremAData) (t : ℂˣ) :
    hA.L_character t = (t : ℂ) ^ 2 * (P837 : ℂ) := by
  unfold TheoremAData.L_character
  rw [hA.V₂.charVal_eq, hA.V₃.charVal_eq, hA.V₄.charVal_eq, ← mul_add, ← mul_add, hA.sum_periods]

/-! ## Comparison at a Point (`paper.tex` Lemma 9.1, Eq. `eq:tangent`) -/

section ComparisonAtPoint

variable {N : Type} [DecidableEq N] [Fintype N]

/-- Any `qbar`-polynomial relation vanishing at `X.P` vanishes along the entire Hodge torus
orbit `t ↦ X.P * (X.T t)⁻¹`. -/
theorem lemma_point_torus [HComparisonTheorem] {X : HSys N} (hX : HGeometric X)
    {F : MvPolynomial (Bool × N × N) qbar} (hF : F ∈ GLRelations qbar {X.P}) (t : HT) :
    MvPolynomial.aeval (glEntries (X.P * (X.T t)⁻¹)) F = 0 := by
  have hmem : X.P * (X.T t)⁻¹ ∈ X.torsor :=
    (X.P_mul_mem_torsor _).mpr (X.group.inv_mem (X.T_mem_group t))
  rw [← hX.hComparison.generic] at hmem
  exact (mem_zClosureOver_iff_GLRelations.mp hmem) F hF

/-- Infinitesimal form (`paper.tex` Eq. `eq:tangent`): the derivative along `t ↦ (t, t⁻¹)`
at `t = 1` of any `qbar`-polynomial relation vanishing at `X.P` is `0`. -/
theorem lemma_point_tangent [HComparisonTheorem] {X : HSys N} (hX : HGeometric X)
    {F : MvPolynomial (Bool × N × N) qbar} (hF : F ∈ GLRelations qbar {X.P}) :
    HasDerivAt
      (fun t : ℝ =>
        if ht : t = 0 then 0
        else
          let u : ℂˣ := Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht)
          MvPolynomial.aeval (glEntries (X.P * (X.T (u, u⁻¹))⁻¹)) F)
      0 1 := by
  refine (hasDerivAt_const (1 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [compl_singleton_mem_nhds one_ne_zero] with t ht
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  simp only [ht, ↓reduceDIte]
  exact lemma_point_torus hX hF _

end ComparisonAtPoint

/-! ## Finite Direct Sums of `liMatrix 1 n` and MZV Denominator Clearing -/

/-- Index type for a finite direct sum of `liMatrix 1 n` systems. -/
def mzvIdx : List ℕ → Type
  | [] => Unit
  | n :: rest => Word Bool n ⊕ mzvIdx rest

instance mzvIdxDecEq : ∀ S : List ℕ, DecidableEq (mzvIdx S)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: rest => @instDecidableEqSum _ _ _ (mzvIdxDecEq rest)

instance mzvIdxFintype : ∀ S : List ℕ, Fintype (mzvIdx S)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: rest => @instFintypeSum _ _ _ (mzvIdxFintype rest)

/-- Finite direct sum of the tangential path systems `(liMatrix 1 n).toSys` for `n ∈ S`. -/
def mzvSys : (S : List ℕ) → HSys (mzvIdx S)
  | [] => RSys.unit qbar HT
  | n :: rest => (liMatrix 1 n).toSys.sum (mzvSys rest)

theorem mzvSys_geometric [FreeLine] (hp : PathConjugates) :
    ∀ S : List ℕ, HGeometric (mzvSys S)
  | [] => (archRule qbar).closed.unit
  | n :: rest =>
    (archRule qbar).closed.sum (Paths.liMatrix_match hp 1 n).fst (mzvSys_geometric hp rest)

theorem mzvSys_T_diag (z : ℂˣ) : ∀ S : List ℕ, (mzvSys S).T (z, z⁻¹) = 1
  | [] => rfl
  | n :: rest => by
    change glSum ((liMatrix 1 n).toSys.T (z, z⁻¹), (mzvSys rest).T (z, z⁻¹)) = 1
    have h1 : (liMatrix 1 n).toSys.T (z, z⁻¹) = 1 := by
      rw [TMatrix.toSys_T, mul_inv_cancel, inv_one]
      have hg : gradeUnit (liMatrix 1 n).deg (1 : ℂˣ) = 1 := by
        apply Units.ext; simp
      rw [hg, mul_one, inv_mul_cancel]
    rw [h1, mzvSys_T_diag z rest]
    exact map_one glSum

theorem mzvSys_has_entry :
    ∀ {S : List ℕ} {n : ℕ}, n ∈ S → ∀ i j : Word Bool n,
      ∃ a b : mzvIdx S, (mzvSys S).P.val a b = (liMatrix 1 n).P.val i j
  | [], _, h, _, _ => nomatch h
  | m :: rest, n, h, i, j => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact ⟨Sum.inl i, Sum.inl j, rfl⟩
    · obtain ⟨a, b, hab⟩ := mzvSys_has_entry hrest i j
      exact ⟨Sum.inr a, Sum.inr b, hab⟩

/-- Single-weight version of `MixedTate.Paths.mzv_mem`: `ζ(s)` only requires weight
`n = (Hoffman.code s).length`. -/
theorem mzv_mem_of_single [FreeLine] (R : Subalgebra qbar ℂ) {s : List ℕ} (hs : Admissible s)
    (h : ∀ i j : Word Bool (code s).length, (liMatrix 1 (code s).length).P.val i j ∈ R) :
    (mzv s : ℂ) ∈ R := by
  obtain ⟨c, hc⟩ := (TMatrix.mem_bet_iff_sum _ _).mp (liMatrix_straight .one (code s).length)
  have e := congrFun hc ⟨code s, le_rfl⟩
  rw [Finset.sum_apply] at e
  change _ = associator (code s) at e
  have hassoc : associator (code s) ∈ R := by
    rw [← e]
    exact sum_mem fun i _ => (R.toSubmodule.restrictScalars ℚ).smul_mem _ (h _ _)
  rw [Hoffman.Realization.assemblyStep _ associator_kz s hs] at hassoc
  have hu := R.mul_mem (pow_mem (neg_mem R.one_mem) s.length) hassoc
  rwa [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hu

/-- Intermediate field over `qbar` generated by entries of `liMatrix 1 n` for `n ∈ S`. -/
def liSubfield (S : List ℕ) : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar
    {z : ℂ | ∃ n ∈ S, ∃ i j : Word Bool n, (liMatrix 1 n).P.val i j = z}

lemma liSubfield_mono {S₁ S₂ : List ℕ} (h : ∀ n ∈ S₁, n ∈ S₂) :
    liSubfield S₁ ≤ liSubfield S₂ := by
  refine IntermediateField.adjoin_le_iff.mpr fun z ⟨n, hn, i, j, hz⟩ => ?_
  exact IntermediateField.subset_adjoin qbar _ ⟨n, h n hn, i, j, hz⟩

lemma liSubfield_le_mzvSys (S : List ℕ) :
    liSubfield S ≤
      IntermediateField.adjoin qbar (Set.range fun p : mzvIdx S × mzvIdx S => (mzvSys S).P.val p.1 p.2) := by
  refine IntermediateField.adjoin_le_iff.mpr fun z ⟨n, hn, i, j, hz⟩ => ?_
  obtain ⟨a, b, hab⟩ := mzvSys_has_entry hn i j
  exact IntermediateField.subset_adjoin qbar _ ⟨(a, b), hab.trans hz⟩

lemma exists_list_of_mem_mzvField [FreeLine] {x : ℂ} (hx : x ∈ MixedTate.mzvField) :
    ∃ S : List ℕ, x ∈ liSubfield S := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    refine ⟨[(code s).length], ?_⟩
    exact mzv_mem_of_single (liSubfield [(code s).length]).toSubalgebra hs fun i j =>
      IntermediateField.subset_adjoin qbar _ ⟨(code s).length, by simp, i, j, rfl⟩
  | algebraMap q =>
    exact ⟨[], (liSubfield []).algebraMap_mem q⟩
  | add a b _ _ ha hb =>
    obtain ⟨S₁, h₁⟩ := ha; obtain ⟨S₂, h₂⟩ := hb
    refine ⟨S₁ ++ S₂, (liSubfield (S₁ ++ S₂)).add_mem ?_ ?_⟩
    · exact liSubfield_mono (fun n hn => List.mem_append_left _ hn) h₁
    · exact liSubfield_mono (fun n hn => List.mem_append_right _ hn) h₂
  | mul a b _ _ ha hb =>
    obtain ⟨S₁, h₁⟩ := ha; obtain ⟨S₂, h₂⟩ := hb
    refine ⟨S₁ ++ S₂, (liSubfield (S₁ ++ S₂)).mul_mem ?_ ?_⟩
    · exact liSubfield_mono (fun n hn => List.mem_append_left _ hn) h₁
    · exact liSubfield_mono (fun n hn => List.mem_append_right _ hn) h₂
  | inv _ _ ha => obtain ⟨S, h⟩ := ha; exact ⟨S, (liSubfield S).inv_mem h⟩

lemma exists_list_of_finset_mzvField [FreeLine] {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (hc : ∀ k ∈ t, c k ∈ MixedTate.mzvField) :
    ∃ S : List ℕ, ∀ k ∈ t, c k ∈ liSubfield S := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨[], fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨S₁, h₁⟩ := exists_list_of_mem_mzvField (hc a (Finset.mem_insert_self a s))
    obtain ⟨S₂, h₂⟩ := ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))
    refine ⟨S₁ ++ S₂, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact liSubfield_mono (fun n hn => List.mem_append_left _ hn) h₁
    · exact liSubfield_mono (fun n hn => List.mem_append_right _ hn) (h₂ k hks)

lemma exists_poly_div_of_mem_adjoin {ι : Type*} (f : ι → ℂ) {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin qbar (Set.range f)) :
    ∃ p q : MvPolynomial ι qbar,
      MvPolynomial.aeval f q ≠ 0 ∧ x = MvPolynomial.aeval f p / MvPolynomial.aeval f q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C c, 1, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p₁, q₁, hq₁, e₁⟩ := ha
    obtain ⟨p₂, q₂, hq₂, e₂⟩ := hb
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [mul_ne_zero hq₁ hq₂], ?_⟩
    rw [e₁, e₂, map_add, map_mul, map_mul, map_mul]
    field_simp [hq₁, hq₂]
  | mul a b _ _ ha hb =>
    obtain ⟨p₁, q₁, hq₁, e₁⟩ := ha
    obtain ⟨p₂, q₂, hq₂, e₂⟩ := hb
    refine ⟨p₁ * p₂, q₁ * q₂, by simp [mul_ne_zero hq₁ hq₂], ?_⟩
    rw [e₁, e₂, map_mul, map_mul]
    field_simp [hq₁, hq₂]
  | inv a _ ha =>
    obtain ⟨p, q, hq, e⟩ := ha
    by_cases hp : MvPolynomial.aeval f p = 0
    · exact ⟨0, 1, by simp, by simp [e, hp]⟩
    · refine ⟨q, p, hp, ?_⟩
      rw [e, inv_div]

/-! ## Theorem B from Theorem A (`paper.tex` Section 9, zero Zilber–Pink) -/

/-- **Main parametric transcendence theorem**: assuming `OAI`'s `HComparisonTheorem`,
`FreeLine`, `PathConjugates`, and the three relative `(13, 11)` periods from Theorem A,
`P_{8,37}` is transcendental over the MZV field `𝕄ℤ = ℚ̄(𝒵)` and hence not in `𝒵`. -/
theorem theorem_B_from_theorem_A
    [HComparisonTheorem] [FreeLine]
    (hp : PathConjugates) (hA : TheoremAData) :
    Transcendental MZVBridge.mzvFieldPaper (P837 : ℂ) ∧
    (P837 : ℂ) ∉ MZVBridge.mzvAlgebraPaper := by
  have htr : Transcendental MZVBridge.mzvFieldPaper (P837 : ℂ) := by
    rw [MZVBridge.mzvFieldPaper_eq_mzvField]
    intro halg
    obtain ⟨f, hf_ne, hf_eval⟩ := halg
    have hcoeff_mem : ∀ k ∈ f.support, (f.coeff k : ℂ) ∈ MixedTate.mzvField :=
      fun k _ => (f.coeff k).2
    obtain ⟨S, hS⟩ := exists_list_of_finset_mzvField f.support (fun k => (f.coeff k : ℂ)) hcoeff_mem
    let mIdx := mzvIdx S
    let mSys := mzvSys S
    let mEntries : mIdx × mIdx → ℂ := fun p => mSys.P.val p.1 p.2
    have hcoeff_div : ∀ k : ℕ, k ∈ f.support →
        ∃ p q : MvPolynomial (mIdx × mIdx) qbar,
          MvPolynomial.aeval mEntries q ≠ 0 ∧
          (f.coeff k : ℂ) = MvPolynomial.aeval mEntries p / MvPolynomial.aeval mEntries q := by
      intro k hk
      exact exists_poly_div_of_mem_adjoin mEntries (liSubfield_le_mzvSys S (hS k hk))
    classical
    choose pFun qFun hq_ne hdiv using fun (k : f.support) => hcoeff_div k.1 k.2
    -- Clear denominators with a single common polynomial `Q_den`.
    let Q_den : MvPolynomial (mIdx × mIdx) qbar := ∏ j : f.support, qFun j
    let P_num (k : f.support) : MvPolynomial (mIdx × mIdx) qbar :=
      pFun k * ∏ j ∈ Finset.univ.erase k, qFun j
    have hQ_ne : MvPolynomial.aeval mEntries Q_den ≠ 0 := by
      simp only [Q_den, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hq_ne j
    have hP_val (k : f.support) :
        MvPolynomial.aeval mEntries (P_num k) =
          MvPolynomial.aeval mEntries Q_den * (f.coeff k.1 : ℂ) := by
      rw [hdiv k]
      have hQsplit : MvPolynomial.aeval mEntries Q_den =
          MvPolynomial.aeval mEntries (qFun k) *
            ∏ j ∈ Finset.univ.erase k, MvPolynomial.aeval mEntries (qFun j) := by
        simp only [Q_den, map_prod]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
      simp only [P_num, map_mul, map_prod, hQsplit]
      field_simp [hq_ne k]
    -- Joint realization system `V₂ ⊕ V₃ ⊕ V₄ ⊕ mzvSys S`.
    let X₂₃ := hA.V₂.r.hsys.sum hA.V₃.r.hsys
    let X₂₃₄ := X₂₃.sum hA.V₄.r.hsys
    let Xtot := X₂₃₄.sum mSys
    let totIdx := ((hA.V₂.n ⊕ hA.V₃.n) ⊕ hA.V₄.n) ⊕ mIdx
    have hXtot : HGeometric Xtot :=
      (archRule qbar).closed.sum
        ((archRule qbar).closed.sum
          ((archRule qbar).closed.sum
            ((archRule qbar).geometric_rat hA.V₂.r)
            ((archRule qbar).geometric_rat hA.V₃.r))
          ((archRule qbar).geometric_rat hA.V₄.r))
        (mzvSys_geometric hp S)
    -- Embed MZV block entries `(false, inr a, inr b)` and lift `P_num k`.
    let embedM : mIdx × mIdx → Bool × totIdx × totIdx :=
      fun p => (false, Sum.inr p.1, Sum.inr p.2)
    let liftP (k : f.support) : MvPolynomial (Bool × totIdx × totIdx) qbar :=
      MvPolynomial.rename embedM (P_num k)
    have hliftP_eval (k : f.support) (t : ℂˣ) :
        MvPolynomial.aeval (glEntries (Xtot.P * (Xtot.T (t, t⁻¹))⁻¹)) (liftP k) =
          MvPolynomial.aeval mEntries (P_num k) := by
      simp only [liftP, MvPolynomial.aeval_rename]
      have he : glEntries (Xtot.P * (Xtot.T (t, t⁻¹))⁻¹) ∘ embedM = mEntries := by
        funext ⟨a, b⟩
        change (glSum (X₂₃₄.P, mSys.P) * (glSum (X₂₃₄.T (t, t⁻¹), mSys.T (t, t⁻¹)))⁻¹).val
          (Sum.inr a) (Sum.inr b) = mSys.P.val a b
        rw [← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, mzvSys_T_diag t S, inv_one, mul_one]
        rfl
      rw [he]
    -- Build the linear polynomial `L_poly` evaluating to `t² * P837` along `t ↦ (t, t⁻¹)`.
    let mkLin {α : Type} [Fintype α] (emb : α → totIdx) (σ d : α → ℚ) :
        MvPolynomial (Bool × totIdx × totIdx) qbar :=
      ∑ i, ∑ j, MvPolynomial.C (algebraMap ℚ qbar (σ i * d j)) *
        MvPolynomial.X (true, emb i, emb j)
    let emb₂ : hA.V₂.n → totIdx := fun i => Sum.inl (Sum.inl (Sum.inl i))
    let emb₃ : hA.V₃.n → totIdx := fun i => Sum.inl (Sum.inl (Sum.inr i))
    let emb₄ : hA.V₄.n → totIdx := fun i => Sum.inl (Sum.inr i)
    let L_poly := mkLin emb₂ hA.V₂.σVec hA.V₂.dVec +
      mkLin emb₃ hA.V₃.σVec hA.V₃.dVec +
      mkLin emb₄ hA.V₄.σVec hA.V₄.dVec
    have hsum_inv (t : ℂˣ) {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
        (A : RSys qbar HT α) (B : RSys qbar HT β) :
        (((A.sum B).P * ((A.sum B).T (t, t⁻¹))⁻¹)⁻¹).val =
          Matrix.fromBlocks
            ((A.P * (A.T (t, t⁻¹))⁻¹)⁻¹).val 0 0
            ((B.P * (B.T (t, t⁻¹))⁻¹)⁻¹).val := by
      simp only [RSys.sum_P, RSys.sum_T, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk,
        glSum_val]
    have hinv_tot (t : ℂˣ) :
        ((Xtot.P * (Xtot.T (t, t⁻¹))⁻¹)⁻¹).val =
          Matrix.fromBlocks
            (Matrix.fromBlocks
              (Matrix.fromBlocks
                ((hA.V₂.r.hsys.P * (hA.V₂.r.hsys.T (t, t⁻¹))⁻¹)⁻¹).val 0 0
                ((hA.V₃.r.hsys.P * (hA.V₃.r.hsys.T (t, t⁻¹))⁻¹)⁻¹).val) 0 0
              ((hA.V₄.r.hsys.P * (hA.V₄.r.hsys.T (t, t⁻¹))⁻¹)⁻¹).val) 0 0
            ((mSys.P * (mSys.T (t, t⁻¹))⁻¹)⁻¹).val := by
      rw [show Xtot = X₂₃₄.sum mSys from rfl, hsum_inv t,
          show X₂₃₄ = X₂₃.sum hA.V₄.r.hsys from rfl, hsum_inv t,
          show X₂₃ = RSys.sum hA.V₂.r.hsys hA.V₃.r.hsys from rfl, hsum_inv t]
    have hL_eval (t : ℂˣ) :
        MvPolynomial.aeval (glEntries (Xtot.P * (Xtot.T (t, t⁻¹))⁻¹)) L_poly =
          (t : ℂ) ^ 2 * (P837 : ℂ) := by
      have h2 : MvPolynomial.aeval (glEntries (Xtot.P * (Xtot.T (t, t⁻¹))⁻¹))
          (mkLin emb₂ hA.V₂.σVec hA.V₂.dVec) = (t : ℂ) ^ 2 * hA.V₂.periodVal := by
        rw [← hA.V₂.charVal_eq_inv_entries t]
        simp only [mkLin, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          glEntries_true, hinv_tot t]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [emb₂, Matrix.fromBlocks_apply₁₁]
        push_cast; rfl
      have h3 : MvPolynomial.aeval (glEntries (Xtot.P * (Xtot.T (t, t⁻¹))⁻¹))
          (mkLin emb₃ hA.V₃.σVec hA.V₃.dVec) = (t : ℂ) ^ 2 * hA.V₃.periodVal := by
        rw [← hA.V₃.charVal_eq_inv_entries t]
        simp only [mkLin, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          glEntries_true, hinv_tot t]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [emb₃, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
        push_cast; rfl
      have h4 : MvPolynomial.aeval (glEntries (Xtot.P * (Xtot.T (t, t⁻¹))⁻¹))
          (mkLin emb₄ hA.V₄.σVec hA.V₄.dVec) = (t : ℂ) ^ 2 * hA.V₄.periodVal := by
        rw [← hA.V₄.charVal_eq_inv_entries t]
        simp only [mkLin, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          glEntries_true, hinv_tot t]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [emb₄, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
        push_cast; rfl
      simp only [L_poly, map_add, h2, h3, h4, ← mul_add, hA.sum_periods]
    -- Form the polynomial relation `F ∈ GLRelations qbar {Xtot.P}`.
    let fℂ : Polynomial ℂ := f.map (algebraMap MixedTate.mzvField ℂ)
    let F : MvPolynomial (Bool × totIdx × totIdx) qbar :=
      ∑ k : f.support, liftP k * L_poly ^ k.1
    have hF_eval (t : ℂˣ) :
        MvPolynomial.aeval (glEntries (Xtot.P * (Xtot.T (t, t⁻¹))⁻¹)) F =
          MvPolynomial.aeval mEntries Q_den *
            Polynomial.eval ((t : ℂ) ^ 2 * (P837 : ℂ)) fℂ := by
      simp only [F, map_sum, map_mul, map_pow, hliftP_eval, hL_eval, hP_val]
      have hsupp : fℂ.support = f.support :=
        Polynomial.support_map_of_injective f (algebraMap MixedTate.mzvField ℂ).injective
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, hsupp, Finset.mul_sum]
      refine (Finset.sum_coe_sort f.support (fun k =>
        MvPolynomial.aeval mEntries Q_den * (f.coeff k : ℂ) *
          ((t : ℂ) ^ 2 * (P837 : ℂ)) ^ k)).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [fℂ, Polynomial.coeff_map, mul_assoc]
      rfl
    have hF_rel : F ∈ GLRelations qbar {Xtot.P} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      have hT1 : Xtot.T (1, 1⁻¹) = 1 := by
        change glSum (glSum (glSum (hA.V₂.r.hod (1, 1⁻¹), hA.V₃.r.hod (1, 1⁻¹)),
          hA.V₄.r.hod (1, 1⁻¹)), mSys.T (1, 1⁻¹)) = 1
        rw [mzvSys_T_diag 1 S, inv_one]
        show glSum (glSum (glSum (hA.V₂.r.hod 1, hA.V₃.r.hod 1), hA.V₄.r.hod 1), 1) = 1
        simp only [map_one]
        have hgl1 {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] :
            glSum ((1 : GL α ℂ), (1 : GL β ℂ)) = 1 := map_one glSum
        rw [hgl1, hgl1, hgl1]
      have h1 : Xtot.P * (Xtot.T (1, 1⁻¹))⁻¹ = Xtot.P := by rw [hT1, inv_one, mul_one]
      rw [← h1, hF_eval 1]
      have hf0 : Polynomial.eval (P837 : ℂ) fℂ = 0 := by
        change Polynomial.eval (P837 : ℂ) (f.map (algebraMap MixedTate.mzvField ℂ)) = 0
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hf_eval
      simp [hf0]
    -- Every `((m + 1) : ℂ)^2 * P837` is a root of the nonzero polynomial `fℂ`.
    have hfℂ_ne : fℂ ≠ 0 := by
      intro h0
      exact hf_ne (Polynomial.map_injective _ (algebraMap MixedTate.mzvField ℂ).injective
        (by simpa [fℂ] using h0))
    have hroot : ∀ m : ℕ, fℂ.IsRoot (((m + 1 : ℕ) : ℂ) ^ 2 * (P837 : ℂ)) := by
      intro m
      let u : ℂˣ := Units.mk0 ((m + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      have hz := lemma_point_torus hXtot hF_rel (u, u⁻¹)
      rw [hF_eval u] at hz
      exact (mul_eq_zero.mp hz).resolve_left hQ_ne
    have hinf : ({z : ℂ | fℂ.IsRoot z}).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + 1 : ℕ) : ℂ) ^ 2 * (P837 : ℂ)) ?_ hroot
      intro a b hab
      have hP_ne : (P837 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P837_pos.ne'
      have hsq : ((a + 1 : ℕ) : ℂ) ^ 2 = ((b + 1 : ℕ) : ℂ) ^ 2 := mul_right_cancel₀ hP_ne hab
      have hnat : (a + 1) ^ 2 = (b + 1) ^ 2 := by exact_mod_cast hsq
      have : a + 1 = b + 1 := Nat.pow_left_injective (by norm_num) hnat
      omega
    exact hinf (Polynomial.finite_setOfPred_isRoot hfℂ_ne)
  refine ⟨htr, fun hmem => htr ?_⟩
  have hmemF : (P837 : ℂ) ∈ MZVBridge.mzvFieldPaper :=
    MZVBridge.mzvAlgebraPaper_le_mzvFieldPaper _ hmem
  refine ⟨Polynomial.X - Polynomial.C ⟨(P837 : ℂ), hmemF⟩,
    Polynomial.X_sub_C_ne_zero _, ?_⟩
  simp

end P837OAI.Transcendence
