module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
public import OAI.NumberTheory.Transcendence.Geo.Log.Injective
public import OAI.NumberTheory.Transcendence.Geo.Log.FormDegree
public import OAI.NumberTheory.Transcendence.Geo.Log.Compact
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMat
import OAI.NumberTheory.Transcendence.Geo.Topos.GodColumns
import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-!
# Top Hodge Filtration Injectivity (`paper.tex` Eq. `eq:inj`)

Proves injectivity on the top Hodge filtration piece `F^p H^p` for the composite
restriction `H^p(M \ A, B \ A) → H^p(M \ A) → H^p(M \ Δ)`, discharging
`SectorCompactRealization.inj_F13`:

* Half 1 (`cone_pullB_inj_on_top_F`, `pair_pullB_inj_on_top_F`): for ANY morphism
  `f : Y ⟶ X` in `Cell (SchFT K)` with `∀ a, 0 ≤ Y.deg a` (no smoothness assumption on `Y`),
  `pullB (Sp.pt s) ℂ p (Cell.inCone f)` is injective on `(Cell.cone f).F s p p`.
* Half 2 (`sn_open_pullB_inj_on_top_F`): for ANY morphism `φ : X₂ ⟶ X₁` in `SNC K` whose
  open part `φ.U.hom` is a quasi-compact, scheme-theoretically dominant open immersion,
  `pullB (Sp.pt s) ℂ p (Cell.singleMap φ.U)` is injective on `(Cell.single X₁.U).F s p p`.
  Uses `LogSch.strict_from_units` on `ψ := X₂.logJ ≫ φ.log` so `LogFam.Map.sections_injective`
  applies cleanly even though `φ.log` itself need not be strict along the boundary!
* Combined (`eq_inj_betti`, `eq_inj_framed`).
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite Function AlgebraicGeometry Matrix

namespace P837OAI.TopHodgeInj

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.DiffSpace

/-! ## Half 1: Relative-to-open injectivity on top `F^p` -/

section Half1

variable {K : Type} [Field K] [Geo.Mixed]

/-- Half 1 of `eq:inj`: for any cell morphism `f : Y ⟶ X` with `∀ a, 0 ≤ Y.deg a`,
pullback along `Cell.inCone f` is injective on the top Hodge piece `(Cell.cone f).F s p p`.
No smoothness assumption on `Y` is required. -/
theorem cone_pullB_inj_on_top_F
    {Y X : Cell (SchFT K)} (f : Y ⟶ X) (hdeg : ∀ a, 0 ≤ Y.deg a)
    (s : K →+* ℂ) (p : ℤ)
    {u : (Cell.cone f).HB (Sp.pt s) ℂ p}
    (hu : u ∈ (Cell.cone f).F s p p)
    (h0 : pullB (Sp.pt s) ℂ p (Cell.inCone f) u = 0) :
    u = 0 := by
  have hYbot : Y.F s (p - 1) p = ⊥ :=
    Y.F_eq_bot_of_lt s (p - 1) (fun a => by have := hdeg a; omega)
  have hstrict : ((Y.F s (p - 1) p).map (δB (Sp.pt s) ℂ f (sub_add_cancel p 1))) =
      LinearMap.range (δB (Sp.pt s) ℂ f (sub_add_cancel p 1)) ⊓ (Cell.cone f).F s p p :=
    (mapsHodge_δB s f (sub_add_cancel p 1)).map_F p
  rw [hYbot, Submodule.map_bot] at hstrict
  have hmem_range : u ∈ Set.range (δB (Sp.pt s) ℂ f (sub_add_cancel p 1)) := by
    have hex := Cell.exact_δS_pullS (SFT.anFunctor (Sp.pt s)) ℂ f (sub_add_cancel p 1)
    exact (hex u).mp h0
  have hmem_inf : u ∈ LinearMap.range (δB (Sp.pt s) ℂ f (sub_add_cancel p 1)) ⊓
      (Cell.cone f).F s p p :=
    ⟨hmem_range, hu⟩
  rw [← hstrict, Submodule.mem_bot] at hmem_inf
  exact hmem_inf

/-- Specialization of `cone_pullB_inj_on_top_F` to `Cell.pair d = Cell.cone (Cell.singleMap d)`. -/
theorem pair_pullB_inj_on_top_F
    {B A : SchFT K} (d : B ⟶ A) (s : K →+* ℂ) (p : ℤ)
    {u : (Cell.pair d).HB (Sp.pt s) ℂ p}
    (hu : u ∈ (Cell.pair d).F s p p)
    (h0 : pullB (Sp.pt s) ℂ p (Cell.inCone (Cell.singleMap d)) u = 0) :
    u = 0 :=
  cone_pullB_inj_on_top_F (Cell.singleMap d) (fun _ => le_rfl) s p hu h0

end Half1

/-! ## Half 2: Open-restriction injectivity on top `F^p` -/

section Half2

attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar

variable {K : Type} [Field K]

/-- Transfer injectivity on a `K`-subspace `U ≤ V₁` across base-change maps `p₁ : V₁ →ₛₗ[s] W₁`
and `p₂ : V₂ →ₛₗ[s] W₂` with `IsBC s p₁` and `IsBC s p₂`. -/
private lemma inj_on_spanMap_of_isBC {s : K →+* ℂ}
    {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {p₁ : V₁ →ₛₗ[s] W₁} {p₂ : V₂ →ₛₗ[s] W₂}
    (hp₁ : IsBC s p₁) (hp₂ : IsBC s p₂)
    {fD : V₁ →ₗ[K] V₂} {fB : W₁ →ₗ[ℂ] W₂}
    (hcomm : ∀ x, p₂ (fD x) = fB (p₁ x))
    {U : Submodule K V₁}
    (hinj : ∀ x ∈ U, fD x = 0 → x = 0)
    {u : W₁} (hu : u ∈ U.spanMap p₁) (h0 : fB u = 0) :
    u = 0 := by
  let : Algebra K ℂ := s.toAlgebra
  have hbc₁ : IsBC (algebraMap K ℂ) p₁ := hp₁
  have hbc₂ : IsBC (algebraMap K ℂ) p₂ := hp₂
  have hsq : ∀ t : TensorProduct K ℂ V₁,
      fB (hbc₁.equiv t) = hbc₂.equiv (LinearMap.baseChange ℂ fD t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      rw [LinearMap.baseChange_tmul, IsBC.equiv_tmul, IsBC.equiv_tmul, map_smul, hcomm]
    | add x y hx hy => simp [map_add, hx, hy]
  have hrange : U.spanMap p₁ ≤
      LinearMap.range (hbc₁.equiv.toLinearMap.comp (LinearMap.baseChange ℂ U.subtype)) := by
    rw [Submodule.spanMap_le_iff_le_comap]
    intro x hx
    refine ⟨TensorProduct.tmul K (1 : ℂ) ⟨x, hx⟩, ?_⟩
    simp [LinearMap.baseChange_tmul]
  obtain ⟨t, rfl⟩ := hrange hu
  have ht0 : LinearMap.baseChange ℂ (fD.comp U.subtype) t = 0 := by
    apply hbc₂.equiv.injective
    rw [map_zero]
    have hcomp : LinearMap.baseChange ℂ (fD.comp U.subtype) t =
        LinearMap.baseChange ℂ fD (LinearMap.baseChange ℂ U.subtype t) := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    rw [hcomp, ← hsq]
    exact h0
  have hfinj : Function.Injective (fD.comp U.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hinj x.1 x.2 hx)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (fD.comp U.subtype)
    (LinearMap.ker_eq_bot.mpr hfinj)
  have ht_eq : t = 0 := by
    have h1 := congrArg (LinearMap.baseChange ℂ g) ht0
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg,
      LinearMap.baseChange_id, LinearMap.id_apply] at h1
    exact h1
  simp [ht_eq]

private lemma sections_map_cut_H_inj_of_f_inj
    {A B : DiffSpace} (f : A ⟶ B) (p : ℤ)
    (hf : Injective ((DiffSpace.sections.map f).f p)) :
    Injective (((DiffSpace.sectionsF p).map f).H p) := by
  have hsub : Subsingleton (((DiffSpace.sectionsF p).obj A).E (p - 1)) :=
    DiffSpace.sectionsF_isGE A p (p - 1) (by omega)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := ((DiffSpace.sectionsF p).obj B).cl_surj x
  rw [Cx.Hom.H_cl _ hz, Cx.cl_eq_zero (hz.map _)] at hx
  obtain ⟨w, hw⟩ := hx
  have hw0 : w = 0 := hsub.elim w 0
  have hz0 : ((DiffSpace.sectionsF p).map f).f p z = 0 := by
    rw [← hw, hw0, map_zero]
  have hinc_zero : (DiffSpace.sections.map f).f p (((DiffSpace.incΓF p).obj B).f p z) = 0 := by
    have hnat := congrArg (fun g => g.f p z) ((DiffSpace.incΓF p).naturality f)
    change (DiffSpace.sections.map f).f p (((DiffSpace.incΓF p).obj B).f p z) =
      ((DiffSpace.incΓF p).obj A).f p (((DiffSpace.sectionsF p).map f).f p z) at hnat
    rw [hnat, hz0, map_zero]
  have hinc_z : ((DiffSpace.incΓF p).obj B).f p z = 0 :=
    hf (by rw [hinc_zero, map_zero])
  have hz_eq : z = 0 :=
    DiffSpace.incΓF_injective B p p (by rw [hinc_z, map_zero])
  rw [hz_eq, Cx.cl_zero]

private lemma derivedF_map_H_inj_of_sectionsF
    {A B : DiffSpace} (f : A ⟶ B) (p : ℤ)
    (hf : Injective (((DiffSpace.sectionsF p).map f).H p)) :
    Injective (((DiffSpace.derivedF p).map f).H p) := by
  have hgeB : ((DiffSpace.formDegree p).sh.data.obj B).IsGE p :=
    CxSh.cut.isGE
  have hgeA : ((DiffSpace.formDegree p).sh.data.obj A).IsGE p :=
    CxSh.cut.isGE
  have hbijB : Bijective (((DiffSpace.intoF p).obj B).H p) := by
    unfold DiffSpace.intoF DiffSpace.sectionsF DiffSpace.derivedF
      SheafTheory.into SheafTheory.global SheafTheory.hyper
    exact CxSh.intoRsections_bijective_H hgeB
  have hbijA : Bijective (((DiffSpace.intoF p).obj A).H p) := by
    unfold DiffSpace.intoF DiffSpace.sectionsF DiffSpace.derivedF
      SheafTheory.into SheafTheory.global SheafTheory.hyper
    exact CxSh.intoRsections_bijective_H hgeA
  intro x y hxy
  obtain ⟨x', rfl⟩ := hbijB.2 x
  obtain ⟨y', rfl⟩ := hbijB.2 y
  have hnat := (DiffSpace.intoF p).naturality f
  have hsq : ∀ z, ((DiffSpace.derivedF p).map f).H p (((DiffSpace.intoF p).obj B).H p z) =
      ((DiffSpace.intoF p).obj A).H p (((DiffSpace.sectionsF p).map f).H p z) :=
    fun z => Cx.square_H_apply hnat z
  rw [hsq, hsq] at hxy
  rw [hf (hbijA.1 hxy)]

/-- Half 2 of `eq:inj` (de Rham level): if `φ : X₂ ⟶ X₁` in `SNC K` has a quasi-compact,
scheme-theoretically dominant open immersion `φ.U.hom`, then `pullD p (singleMap φ.U)` is
injective on `(single X₁.U).FD p p`. -/
theorem sn_open_pullD_inj_on_top_FD [Geo.HodgeComparison] [LogSch.DivisorFacts]
    {X₁ X₂ : SNC K} (φ : X₂ ⟶ X₁)
    [IsOpenImmersion φ.U.hom] [QuasiCompact φ.U.hom] [IsSchemeTheoreticallyDominant φ.U.hom]
    (s : K →+* ℂ) (p : ℤ)
    {x : (single X₁.U).HD p}
    (hx : x ∈ (single X₁.U).FD p p)
    (h0 : pullD p (singleMap φ.U) x = 0) :
    x = 0 := by
  let ψ : (LogFam.ofSFT (Sp K)).obj X₂.U ⟶ X₁.family := X₂.logJ ≫ φ.log
  have hψ_strict : ψ.hom.IsStrict := LogSch.strict_from_units ψ.hom
  have hψ_hom : ψ.hom.hom = φ.U.hom ≫ X₁.j.hom := φ.comm_hom.symm
  have : IsOpenImmersion ψ.hom.hom := hψ_hom ▸ inferInstance
  have : QuasiCompact ψ.hom.hom := hψ_hom ▸ inferInstance
  have : IsSchemeTheoreticallyDominant ψ.hom.hom := hψ_hom ▸ inferInstance
  have hψ_inj : Injective ((DiffSpace.sections.map ψ.space).f p) :=
    LogFam.Map.sections_injective ψ hψ_strict X₁.boundary.vb p
  have hφ_f_inj : Injective ((DiffSpace.sections.map φ.log.space).f p) := by
    have hψ_space : ψ.space = X₂.logJ.space ≫ φ.log.space := LogFam.Map.space_comp _ _
    have hcomp : DiffSpace.sections.map ψ.space =
        (DiffSpace.sections.map X₂.logJ.space).comp (DiffSpace.sections.map φ.log.space) := by
      rw [hψ_space]
      exact DiffSpace.sections.map_comp _ _
    have hcomp_f : ⇑((DiffSpace.sections.map ψ.space).f p) =
        ⇑((DiffSpace.sections.map X₂.logJ.space).f p) ∘
          ⇑((DiffSpace.sections.map φ.log.space).f p) := by
      rw [hcomp]
      rfl
    rw [hcomp_f] at hψ_inj
    exact hψ_inj.of_comp
  have hsecF_inj : Injective (((DiffSpace.sectionsF p).map φ.log.space).H p) :=
    sections_map_cut_H_inj_of_f_inj φ.log.space p hφ_f_inj
  have hlogF_inj : Injective (((LogF K p).map φ.op).H p) :=
    derivedF_map_H_inj_of_sectionsF φ.log.space p hsecF_inj
  obtain ⟨y, rfl⟩ := (single_mem_FD_iff_alg s p X₁ x).mp hx
  have hpull_eq :
      pullD p (singleMap φ.U) (singleFromLog p X₁ (((Loginc K p).app (op X₁)).H p y)) =
      singleFromLog p X₂ (((Loginc K p).app (op X₂)).H p (((LogF K p).map φ.op).H p y)) := by
    have hnat_inc := Cx.square_H_apply ((Loginc K p).naturality φ.op) y
    rw [pullD_singleFromLog p φ (((Loginc K p).app (op X₁)).H p y), hnat_inc]
  rw [hpull_eq] at h0
  have hy1 : ((Loginc K p).app (op X₂)).H p (((LogF K p).map φ.op).H p y) = 0 :=
    (bijective_singleFromLog s p X₂).1 (by rw [h0, map_zero])
  have hy2 : ((LogF K p).map φ.op).H p y = 0 :=
    injective_Loginc s p p X₂ (by rw [hy1, map_zero])
  have hy0 : y = 0 := hlogF_inj (by rw [hy2, map_zero])
  rw [hy0, map_zero, map_zero]
where
  single_mem_FD_iff_alg (s : K →+* ℂ) (p : ℤ) (B : SNC K) (x) :=
    sn_single_mem_FD s p p B x
  pullD_singleFromLog (p : ℤ) {X₁ X₂ : SNC K} (φ : X₂ ⟶ X₁) (z) :
      pullD p (singleMap φ.U) (singleFromLog p X₁ z) =
        singleFromLog p X₂ (((Log K).map φ.op).H p z) := by
    apply (singleD p X₂.U).injective
    rw [singleD_singleFromLog, singleD_pullD, singleD_singleFromLog]
    exact Cx.square_H_apply ((LogToD K).naturality φ.op) z

/-- Half 2 of `eq:inj` (Betti level): if `φ : X₂ ⟶ X₁` in `SNC K` has a quasi-compact,
scheme-theoretically dominant open immersion `φ.U.hom`, then `pullB (Sp.pt s) ℂ p (singleMap φ.U)`
is injective on `(single X₁.U).F s p p`. -/
theorem sn_open_pullB_inj_on_top_F [Geo.HodgeComparison] [LogSch.DivisorFacts]
    {X₁ X₂ : SNC K} (φ : X₂ ⟶ X₁)
    [IsOpenImmersion φ.U.hom] [QuasiCompact φ.U.hom] [IsSchemeTheoreticallyDominant φ.U.hom]
    (s : K →+* ℂ) (p : ℤ)
    {u : (single X₁.U).HB (Sp.pt s) ℂ p}
    (hu : u ∈ (single X₁.U).F s p p)
    (h0 : pullB (Sp.pt s) ℂ p (singleMap φ.U) u = 0) :
    u = 0 :=
  inj_on_spanMap_of_isBC
    ((single X₁.U).isBC_period s p)
    ((single X₂.U).isBC_period s p)
    (period_pullD s p (singleMap φ.U))
    (fun _ hx h => sn_open_pullD_inj_on_top_FD φ s p hx h)
    hu h0

end Half2

/-! ## Combined `eq:inj` (Betti and Framed Matrix Forms) -/

section Combined

variable {K : Type} [Field K] [Geo.Mixed] [LogSch.DivisorFacts]

/-- Combined `eq:inj` on Betti cohomology: `H^p(cone f) → H^p(X₁.U) → H^p(X₂.U)` is injective
on the top Hodge filtration piece `(cone f).F s p p`. -/
theorem eq_inj_betti
    {Y : Cell (SchFT K)} {X₁ X₂ : SNC K}
    (f : Y ⟶ single X₁.U) (hdeg : ∀ a, 0 ≤ Y.deg a)
    (φ : X₂ ⟶ X₁)
    [IsOpenImmersion φ.U.hom] [QuasiCompact φ.U.hom] [IsSchemeTheoreticallyDominant φ.U.hom]
    (s : K →+* ℂ) (p : ℤ)
    {u : (Cell.cone f).HB (Sp.pt s) ℂ p}
    (hu : u ∈ (Cell.cone f).F s p p)
    (h0 : pullB (Sp.pt s) ℂ p (Cell.singleMap φ.U ≫ Cell.inCone f) u = 0) :
    u = 0 := by
  have hcomp : pullB (Sp.pt s) ℂ p (Cell.singleMap φ.U ≫ Cell.inCone f) u =
      pullB (Sp.pt s) ℂ p (Cell.singleMap φ.U) (pullB (Sp.pt s) ℂ p (Cell.inCone f) u) := by
    change pullS _ _ _ _ u = _
    rw [pullS_comp, LinearMap.comp_apply]
  rw [hcomp] at h0
  have hvF : pullB (Sp.pt s) ℂ p (Cell.inCone f) u ∈ (single X₁.U).F s p p :=
    pullB_mem_F (Cell.inCone f) hu
  have hv0 : pullB (Sp.pt s) ℂ p (Cell.inCone f) u = 0 :=
    sn_open_pullB_inj_on_top_F φ s p hvF h0
  exact cone_pullB_inj_on_top_F f hdeg s p hu hv0

/-- Framed matrix form of `eq:inj`, directly matching `SectorCompactRealization.inj_F13`. -/
theorem eq_inj_framed
    {Y : Cell (SchFT K)} {X₁ X₂ : SNC K}
    (f : Y ⟶ single X₁.U) (hdeg : ∀ a, 0 ≤ Y.deg a)
    (φ : X₂ ⟶ X₁)
    [IsOpenImmersion φ.U.hom] [QuasiCompact φ.U.hom] [IsSchemeTheoreticallyDominant φ.U.hom]
    (s : K →+* ℂ) (p : ℤ)
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (r_rel : (Cell.cone f).Frames s p n)
    (r_open : (single X₂.U).Frames s p m)
    {u : n → ℂ} (hu : u ∈ r_rel.F p)
    (h0 : Cell.pullMat s (Cell.singleMap φ.U ≫ Cell.inCone f) r_rel.b r_open.b *ᵥ u = 0) :
    u = 0 := by
  let ψ := Cell.singleMap φ.U ≫ Cell.inCone f
  have hB_mem : r_rel.B u ∈ (Cell.cone f).F s p p := (r_rel.mem_F u p).mp hu
  have hpull_eq : pullB (Sp.pt s) ℂ p ψ (r_rel.B u) =
      r_open.B (Cell.pullMat s ψ r_rel.b r_open.b *ᵥ u) :=
    (by
      rw [Cell.Frames.B_apply, ← (Cell.Frames.expresses_pull ψ r_rel r_open).mulVec,
        Cell.Frames.B_apply, map_sum]
      simp only [map_smul] :
      r_open.B (Cell.pullMat s ψ r_rel.b r_open.b *ᵥ u) =
        pullB (Sp.pt s) ℂ p ψ (r_rel.B u)).symm
  have hB_zero : pullB (Sp.pt s) ℂ p ψ (r_rel.B u) = 0 := by
    rw [hpull_eq, h0, map_zero]
  have huB0 : r_rel.B u = 0 := eq_inj_betti f hdeg φ s p hB_mem hB_zero
  exact r_rel.bijective_B.injective (by rw [huB0, map_zero])

end Combined

end P837OAI.TopHodgeInj
