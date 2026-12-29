module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLeray
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Integrators
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Fast Assembly of `Geo.HodgeComparison` and `Geo.Mixed`

Replaces upstream `Geo.Deligne.MixedLog` and `Geo.Deligne.MixedAssembly` (which trigger
heavy kernel unfolding of `CxSh.god` and `SnPair.holSpace`) using free-variable `HEq`
transport lemmas and precompiled `SheafTheory.hyper_eval`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite Function AlgebraicGeometry

namespace P837OAI.MixedFast

open OAI.NumberTheory.Transcendence Analytic Deligne DiffSpace SnPair Geo

attribute [local implicit_reducible] openF barF

private lemma natX_heq_of_app {J : Type*} [Category* J]
    {A₁ A₂ B₁ B₂ : J ⥤ Cx.{0}} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f : Cx.NatX A₁ B₁} {g : Cx.NatX A₂ B₂}
    (happ : ∀ i, HEq (f.app i) (g.app i)) : HEq f g := by
  subst hA; subst hB
  exact heq_of_eq (Cx.NatX.ext fun i => eq_of_heq (happ i))

private lemma cxSh_arrow_rg_heq {S₁ S₂ T₁ T₂ : Site.{0}} (hS : S₁ = S₂) (hT : T₁ = T₂)
    {A₁ : CxSh.{0, 0} T₁} {A₂ : CxSh.{0, 0} T₂} {B₁ : CxSh.{0, 0} S₁} {B₂ : CxSh.{0, 0} S₂}
    (hA : HEq A₁ A₂) (hB : HEq B₁ B₂)
    {u₁ : A₁.Arrow B₁} {u₂ : A₂.Arrow B₂} (hu : HEq u₁ u₂) :
    HEq u₁.rg u₂.rg := by
  subst hS; subst hT
  rcases eq_of_heq hA with rfl
  rcases eq_of_heq hB with rfl
  rcases eq_of_heq hu with rfl
  exact HEq.rfl

private lemma cxSh_hom_rg_heq {S₁ S₂ : Site.{0}} (hS : S₁ = S₂)
    {A₁ : CxSh.{0, 0} S₁} {A₂ : CxSh.{0, 0} S₂} {B₁ : CxSh.{0, 0} S₁} {B₂ : CxSh.{0, 0} S₂}
    (hA : HEq A₁ A₂) (hB : HEq B₁ B₂)
    {u₁ : A₁.Hom B₁} {u₂ : A₂.Hom B₂} (hu : HEq u₁ u₂) :
    HEq u₁.rg u₂.rg := by
  subst hS
  rcases eq_of_heq hA with rfl
  rcases eq_of_heq hB with rfl
  rcases eq_of_heq hu with rfl
  exact HEq.rfl

private lemma Rsections_cast {J : Type*} [Category* J] {S₁ S₂ : Sites.{0} J} (h : S₁ = S₂)
    {C₁ : Coeffs.{0, 0} S₁} {C₂ : Coeffs.{0, 0} S₂} (hC : HEq C₁ C₂) :
    C₁.Rsections = C₂.Rsections := by
  subst h; rcases eq_of_heq hC with rfl; rfl

-- Free-variable HEq lemmas: zero kernel unfolding of concrete spaces or CxSh.god.
private lemma arrow_rg_app_heq {J : Type*} [Category* J] {S T : Sites.{0} J}
    {A : Coeffs.{0, 0} T} {B : Coeffs.{0, 0} S} (u : A.Arrow B) (i : Jᵒᵖ) :
    HEq (u.rg.app i) (u.app i.unop).rg := HEq.rfl

private lemma hom_rg_app_heq {J : Type*} [Category* J] {S : Sites.{0} J}
    {A B : Coeffs.{0, 0} S} (u : A.Hom B) (i : Jᵒᵖ) :
    HEq (u.rg.app i) (u.app i.unop).rg := HEq.rfl

private lemma hyper_nat_app_heq (Sh : SheafTheory) {A J : Type*} [Category* A] [Category* J]
    {X : A ⥤ DiffSpace} {Y : J ⥤ DiffSpace} {G : J ⥤ A} (η : G ⋙ X ⟶ Y) (i : Jᵒᵖ) :
    HEq ((show Cx.NatX (Sh.hyper.eval Y) (G.op ⋙ Sh.hyper.eval X) from Sh.hyper.nat η).app i)
      (Sh.data.map (η.app i.unop)).rg := HEq.rfl

private lemma hom_hyper_eval_app_heq {Sh₁ Sh₂ : SheafTheory} (u : Sh₁.Hom Sh₂)
    {J : Type*} [Category* J] (Y : J ⥤ DiffSpace) (i : Jᵒᵖ) :
    HEq ((u.hyper.eval Y).app i) (u.hom.app (Y.obj i.unop)).rg := HEq.rfl

private lemma augment_app_heq {J : Type*} [Category* J] {X : J ⥤ DiffSpace}
    {R : Type} [CommRing R] (sc : Scalars X R) (i : Jᵒᵖ) :
    HEq (sc.augment.app i) (sc.app i.unop).constMap.single.rg := HEq.rfl

private lemma whisker_app_heq {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {A B : J ⥤ Cx.{0}} (a : Cx.NatX A B) (i : I) :
    HEq ((a.whisker F).app i) (a.app (F.obj i)) := HEq.rfl

private lemma plot_co_app_heq (X : PlotCat.{0} .hol) :
    HEq (PlotCat.holConst.single.app X) ((PlotCat.holScalars.app X).constMap.single) :=
  HEq.rfl

private lemma plot_co_rg_app_heq (X : PlotCat.{0} .hol) :
    HEq (PlotCat.holConst.single.app X).rg (PlotCat.holAugment.app (op X)) :=
  (cxSh_hom_rg_heq rfl HEq.rfl HEq.rfl (plot_co_app_heq X)).trans
    (augment_app_heq PlotCat.holScalars (op X)).symm

section OutcomeSection

variable {K : Type} [Field K] (s : K →+* ℂ)

abbrev T := (anSites s).pre (barF _)
abbrev S := (anSites s).pre (openF _)
abbrev B : Coeffs (S s) := (S s).constants ℂ
abbrev j : (S s).Map (T s) := (anSites s).preMap (snOpen _)
abbrev onOpen := openF _ ⋙ SFT.anPlotFunctor (Sp.pt s)

@[implicit_reducible] def L : Coeffs (T s) := deRham.coeffs (logHolSpaces s)
def w : (L s).WFil := weightCoeffs _
@[implicit_reducible] def H : Coeffs (S s) := deRham.coeffs (SnPair.openF _ ⋙ holSpaces s)
@[implicit_reducible] def R : Coeffs (S s) := (PlotCat.smoothCoeffs .hol).pre (onOpen s)
def log : (L s).Arrow (H s) := deRham.nat (spacesOpenHol s)
def u : (H s).Hom (R s) := PlotCat.holToSmooth.cxHom.pre (onOpen s)
def a : (L s).Arrow (R s) := (u s).arrow.comp (log s)
def co : (B s).Hom (H s) := PlotCat.holConst.single.pre (onOpen s)
def b : (B s).Hom (R s) := (PlotCat.smoothConst _).single.pre (onOpen s)
def σ : (R s).Hom (R s) := (PlotCat.smoothBar _).cxHom.pre (onOpen s)
def c : (B s).Hom (B s) := Coeffs.Hom.const _ (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)

lemma log_base : (log s).base = j s := rfl
lemma a_base : (a s).base = j s := (Sites.Map.comp_id (log s).base).trans (log_base s)
lemma invol : (σ s).comp (σ s) = Coeffs.Hom.id _ :=
  congrArg (fun t => (CDGACoeffs.Map.cxHom t).pre (onOpen s)) (PlotCat.smoothBar_twice _)
lemma comm : (σ s).comp (b s) = (b s).comp (c s) := by
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow, Coeffs.Hom.comp_arrow]
  exact congrArg (fun t => Coeffs.Arrow.pre t (onOpen s)) (PlotCat.smoothBar_const _).single
lemma u_co : (u s).comp (co s) = b s := by
  have e : PlotCat.holToSmooth.cxHom.comp PlotCat.holConst.single =
      (PlotCat.smoothConst _).single := by
    apply Coeffs.Hom.arrow_injective
    rw [Coeffs.Hom.comp_arrow]
    refine PlotCat.holToSmooth_const.single.trans ?_
    change Coeffs.Arrow.comp _ (Coeffs.Arrow.const (Sites.Map.id _)
      (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
    rw [Cx.single.map_id, Coeffs.Arrow.const_id, Coeffs.Arrow.comp_id]
  exact congrArg (fun t => Coeffs.Hom.pre t (onOpen s)) e

private lemma sites_T : DiffSpace.sites (logHolSpaces s) = T s := rfl
private lemma sites_S : DiffSpace.sites (SnPair.openF (Sp K) ⋙ holSpaces s) = S s := rfl
private lemma L_heq : HEq (L s) (deRham.coeffs (logHolSpaces s)) := HEq.rfl
private lemma H_heq : HEq (H s) (deRham.coeffs (SnPair.openF (Sp K) ⋙ holSpaces s)) := HEq.rfl
private lemma cut_heq (p : ℤ) :
    HEq ((L s).cut p).cx ((formDegree p).sh.coeffs (logHolSpaces s)) := HEq.rfl

private lemma log_app_heq (i : (SNC K)ᵒᵖ) :
    HEq ((log s).app i.unop) (deRham.data.map ((spacesOpenHol s).app i.unop)) := HEq.rfl

private lemma cut_ι_app_heq (p : ℤ) (i : (SNC K)ᵒᵖ) :
    HEq (((L s).cut p).ι.app i.unop) ((formDegree p).ι.hom.app ((logHolSpaces s).obj i.unop)) := HEq.rfl

private lemma co_app_heq (i : (SNC K)ᵒᵖ) :
    HEq ((co s).app i.unop) (PlotCat.holConst.single.app ((onOpen s).obj i.unop)) := HEq.rfl

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

private lemma L_eq : (L s).Rsections = LogHol s :=
  (Rsections_cast (sites_T s).symm (L_heq s)).trans (deRham.hyper_eval (logHolSpaces s)).symm

private lemma H_eq : (H s).Rsections = (SnPair.openF (Sp K)).op ⋙ Hol s :=
  (Rsections_cast (sites_S s).symm (H_heq s)).trans
    ((deRham.hyper_eval (SnPair.openF (Sp K) ⋙ holSpaces s)).symm.trans
      (DiffSpace.Theory.eval_reindex derived (holSpaces s) (SnPair.openF (Sp K))))

private lemma F_eq (p : ℤ) : ((L s).cut p).cx.Rsections = LogHolF s p :=
  (Rsections_cast (sites_T s).symm (cut_heq s p)).trans
    ((formDegree p).sh.hyper_eval (logHolSpaces s)).symm

private lemma log_rg_heq : HEq (log s).rg (LogHolOpen s) :=
  natX_heq_of_app (L_eq s) (H_eq s) fun i =>
    (arrow_rg_app_heq (log s) i).trans
      ((cxSh_arrow_rg_heq rfl rfl HEq.rfl HEq.rfl (log_app_heq s i)).trans
        (hyper_nat_app_heq deRham (spacesOpenHol s) i).symm)

private lemma inc_rg_heq (p : ℤ) : HEq ((L s).cut p).ι.rg (LogHolinc s p) :=
  natX_heq_of_app (F_eq s p) (L_eq s) fun i =>
    (hom_rg_app_heq ((L s).cut p).ι i).trans
      ((cxSh_hom_rg_heq rfl HEq.rfl HEq.rfl (cut_ι_app_heq s p i)).trans
        (hom_hyper_eval_app_heq (formDegree p).ι (logHolSpaces s) i).symm)

private lemma co_rg_heq : HEq (co s).rg (restrictMap (toHol s)) :=
  natX_heq_of_app rfl (H_eq s) fun i =>
    (hom_rg_app_heq (co s) i).trans
      ((cxSh_hom_rg_heq rfl HEq.rfl HEq.rfl (co_app_heq s i)).trans
        ((plot_co_rg_app_heq ((onOpen s).obj i.unop)).trans
          ((whisker_app_heq (SFT.anPlotFunctor (Sp.pt s)).op PlotCat.holAugment
              ((SnPair.openF (Sp K)).op.obj i)).symm.trans
            (whisker_app_heq (SnPair.openF (Sp K)).op (toHol s) i).symm)))

lemma u_qiso : (u s).rg.Qiso :=
  fun Y => (Form.shOfHol_qiso (Y.unop.U.pt (Sp.pt s))).rg

lemma pure [LogPurity] : Coeffs.Log.PureOpen (w s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := LogPurity.opposed Y (Sp.pt s)

/-- Packaged mixed-Hodge consequences for any integrator on `SNC K`. -/
structure Outcome {J : Type*} [Category* J] (I : Integrator J)
    {L H B : J ⥤ Cx} {F : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (F p) L)
    (co : Cx.NatX B H) (c : Cx.NatX B B) (t : FilTest B) : Prop where
  inj_F (p n) : Injective (I.hmap (inc p) n)
  inj_W (w n) : Injective (I.hmap (t.inc w) n)
  identify {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B) (κ : V → V)
    {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap (t.inc w) n y = I.hmap t.via n (e x))
    (hp : ∀ p x z, I.hmap log n z = I.hmap co n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (inc p) n y = z))
    (hk : ∀ x, I.hmap c n (e x) = e (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q

private lemma outcome_cast {J : Type*} [Category* J] {I : Integrator J}
    {L₁ L₂ H₁ H₂ B₁ B₂ : J ⥤ Cx} {F₁ F₂ : ℤ → J ⥤ Cx}
    (hL : L₁ = L₂) (hH : H₁ = H₂) (hB : B₁ = B₂) (hF : ∀ p, F₁ p = F₂ p)
    {log₁ : Cx.NatX L₁ H₁} {log₂ : Cx.NatX L₂ H₂}
    {inc₁ : ∀ p, Cx.NatX (F₁ p) L₁} {inc₂ : ∀ p, Cx.NatX (F₂ p) L₂}
    {co₁ : Cx.NatX B₁ H₁} {co₂ : Cx.NatX B₂ H₂}
    {c₁ : Cx.NatX B₁ B₁} {c₂ : Cx.NatX B₂ B₂}
    {t₁ : FilTest B₁} {t₂ : FilTest B₂}
    (hlog : HEq log₁ log₂) (hinc : ∀ p, HEq (inc₁ p) (inc₂ p))
    (hco : HEq co₁ co₂) (hc : HEq c₁ c₂) (ht : HEq t₁ t₂)
    (h : Outcome I log₁ inc₁ co₁ c₁ t₁) :
    Outcome I log₂ inc₂ co₂ c₂ t₂ := by
  subst hL; subst hH; subst hB
  obtain rfl : F₁ = F₂ := funext hF
  rcases eq_of_heq hlog with rfl
  obtain rfl : inc₁ = inc₂ := funext fun p => eq_of_heq (hinc p)
  rcases eq_of_heq hco with rfl
  rcases eq_of_heq hc with rfl
  rcases eq_of_heq ht with rfl
  exact h

section
attribute [local irreducible] L H R log u b co σ c

private theorem raw [LogPurity] (I : Integrator (SNC K)ᵒᵖ) :
    Outcome I (log s).rg (fun p => ((L s).cut p).ι.rg)
      (co s).rg (c s).rg ((j s).weightTest (B s)) where
  inj_F := (pure s).injective_cut I
  inj_W := (pure s).injective_weight I
  identify {_} _ _ {n} e κ {_ _ _} hw hp hk hq := by
    refine (pure s).identify I e κ hw ?_ hk hq
    intro p x z g
    refine hp p x z ?_
    have hi : Injective (I.hmap (u s).rg n) := (I.qiso (u_qiso s) n).1
    rw [a, Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow, ← u_co,
      Coeffs.Hom.rg_comp, I.hmap_comp, I.hmap_comp] at g
    exact hi g
end

def conjugate : Cx.NatX ((anSites s).constants ℂ).Rsections
    ((anSites s).constants ℂ).Rsections :=
  (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg

private lemma c_rg : (c s).rg = restrictMap (conjugate s) := rfl
private lemma weight_test :
    (j s).weightTest (B s) = snTest ((anSites s).constants ℂ) := rfl

theorem outcome [LogPurity] (I : Integrator (SNC K)ᵒᵖ) :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (restrictMap (toHol s)) (restrictMap (conjugate s)) (snTest ((anSites s).constants ℂ)) :=
  outcome_cast (L_eq s) (H_eq s) rfl (F_eq s) (log_rg_heq s) (inc_rg_heq s)
    (co_rg_heq s) (heq_of_eq (c_rg s)) (heq_of_eq (weight_test s)) (raw s I)

end OutcomeSection

/-! ## Assembly of `Geo.HodgeComparison` and `Geo.Mixed` -/

section Assembly

variable {K : Type} [Field K]

private lemma descent_of_strict {A B : (SNC K)ᵒᵖ ⥤ Cx} (a : Cx.NatX A B)
    (h : ∀ Y n, Injective ((Integrator.error Y).hmap a n))
    (hB : (unit B).Qiso) :
    (unit A).Qiso := by
  intro Y
  refine (Integrator.error_acyclic Y.unop).mp fun n => ⟨fun _ _ => h Y.unop n ?_⟩
  exact ((Integrator.error_acyclic Y.unop).mpr (hB Y) n).elim ..

private lemma descent_of_qiso {A B : (SNC K)ᵒᵖ ⥤ Cx} {a : Cx.NatX A B} (ha : a.Qiso)
    (hA : (unit A).Qiso) :
    (unit B).Qiso := by
  intro Y
  apply (ha Y).cancel_right
  rw [← Cx.NatX.comp_app, ← unit_naturality]
  exact (extendMap_qiso ha _).comp (hA Y)

attribute [local irreducible]
  derived sections into
  derivedF DiffSpace.sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget
  toHol conjugate
  CxSh.god CxSh.sectionCx CxSh.Hom.rg CxSh.Arrow.rg
  snTest
  Deligne.extend extendMap fullUnit unit
  Cell.coh Cell.cohNat

attribute [local semireducible] holExt holFil holUnit holFilUnit holFilInc
attribute [local implicit_reducible] holExt holFil

variable (s : K →+* ℂ)

private lemma inj [AnalyticFiltered] [LogPurity] (I : Integrator (SNC K)ᵒᵖ) (p n) :
    Injective (I.hmap ((LogHolOpen s).comp (LogHolinc s p)) n) := by
  rw [I.hmap_comp]
  exact (I.qiso (qiso_LogHolOpen s) n).1.comp ((outcome s I).inj_F p n)

theorem hodgeComparison [AnalyticFiltered] [LogPurity] :
    Geo.HodgeComparison where
  inj X s n p := inj s (Integrator.cell X).extended p n
  unitF s p := by
    refine descent_of_strict _ (fun Y => inj s (Integrator.error Y) p) ?_
    rw [← restrict_fullUnit]
    exact fun Y => qiso_holUnit s Y.unop.U

private lemma leray : (basisWeight s ℂ).via.Qiso :=
  snTest_qiso _ (fun _ => ⟨0, fun _ => Cx.single.isGE⟩)

variable [AnalyticFiltered]

private lemma betti : (fullUnit (anGod s ℂ)).Qiso := by
  have h : (restrictMap (toHol s)).Qiso := fun Y => qiso_toHol s Y.unop.U
  intro X
  apply (extendMap_qiso h X).cancel_left
  rw [← Cx.NatX.comp_app, fullUnit_naturality]
  exact qiso_holVia s X

private lemma via : (weightTest s ℂ).via.Qiso :=
  fun X => (extendMap_qiso (leray s) X).comp (betti s X)

private lemma weight [LogPurity] (w) :
    (unit ((basisWeight s ℂ).level w)).Qiso := by
  refine descent_of_strict _ (fun Y => (outcome s (Integrator.error Y)).inj_W w)
    (descent_of_qiso (leray s) ?_)
  rw [← restrict_fullUnit]
  exact fun _ => betti s _

attribute [local irreducible] Cell.betSh Cx.Hom.H

abbrev Icell (X : Cell (SchFT K)) : Integrator.{0} (SNC K)ᵒᵖ :=
  (Integrator.cell X).extended

private def e (X : Cell (SchFT K)) (n : ℤ) :
    X.HB (Sp.pt s) ℂ n ≃+ (Icell X).H n (restrictBasis (anGod s ℂ)) :=
  (ZigComparison.zigs X (Sp.pt s) ℂ n).equiv.trans
    (AddEquiv.ofBijective _ (X.qiso_cohNat (fun _ => betti s _) n))

omit [AnalyticFiltered] in
private lemma mem_extended_iff (X : Cell (SchFT K)) (n : ℤ) {P : (SchFT K)ᵒᵖ ⥤ Cx.{0}}
    (T : FilTest (restrictBasis P)) (w : ℤ) (z : (X.coh P).H n) :
    z ∈ T.extended.onCoh X n w ↔
      ∃ y, (Icell X).hmap (T.inc w) n y =
        (Icell X).hmap T.via n ((X.cohNat (fullUnit P)).H n z) := by
  change z ∈ FilTest.through
    ((X.cohNat ((extendMap T.via).comp (fullUnit P))).H n)
    ((Icell X).hmap (T.inc w) n) ↔ _
  refine FilTest.mem_through.trans ?_
  rw [Cell.cohNat_comp, Cx.Hom.comp_H]
  exact exists_congr fun _ => eq_comm

omit [AnalyticFiltered] in
private lemma trans_ofBijective_apply {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A ≃+ B) (g : B →+ C) (hg : Bijective g) (x : A) :
    (f.trans (AddEquiv.ofBijective g hg)) x = g (f x) := rfl

private lemma e_apply (X : Cell (SchFT K)) (n : ℤ) (x : X.HB (Sp.pt s) ℂ n) :
    e s X n x = (X.cohNat (fullUnit (anGod s ℂ))).H n (X.betSh (SFT.anFunctor (Sp.pt s)) ℂ n x) :=
  (trans_ofBijective_apply (ZigComparison.zigs X (Sp.pt s) ℂ n).equiv
    ((X.cohNat (fullUnit (anGod s ℂ))).H n)
    (X.qiso_cohNat (fun _ => betti s _) n) x).trans
    (congrArg ((X.cohNat (fullUnit (anGod s ℂ))).H n)
      ((ZigComparison.zigs X (Sp.pt s) ℂ n).equiv_apply x))

private lemma W (X : Cell (SchFT K)) (n : ℤ) (w x) :
    x ∈ X.W s ℂ n w ↔ ∃ y, (Icell X).hmap ((basisWeight s ℂ).inc w) n y =
      (Icell X).hmap (basisWeight s ℂ).via n (e s X n x) := by
  refine (Cell.mem_W_iff X s ℂ n w x).trans
    ((mem_extended_iff X n (P := anGod s ℂ) (basisWeight s ℂ) w
      (X.betSh (SFT.anFunctor (Sp.pt s)) ℂ n x)).trans ?_)
  have h := congrArg ((Icell X).hmap (basisWeight s ℂ).via n) (e_apply s X n x)
  exact exists_congr fun _ => ⟨fun g => g.trans h.symm, fun g => g.trans h⟩

private lemma hol (X : Cell (SchFT K)) (n : ℤ) (x) :
    (Icell X).hmap (restrictMap (toHol s)) n (e s X n x) = X.holBet s n x := by
  rw [X.holBet_eq s n ((ZigComparison.zigs X (Sp.pt s) ℂ n).zig_betSh x),
    holVia, holUnit, ← fullUnit_naturality, Cell.cohNat_comp, Cx.Hom.comp_H]
  rfl

private lemma F (X : Cell (SchFT K)) (n : ℤ) (p x z) (h : (Icell X).hmap (LogHolOpen s) n z =
    (Icell X).hmap (restrictMap (toHol s)) n (e s X n x)) :
    x ∈ X.F s n p ↔ ∃ y, (Icell X).hmap (LogHolinc s p) n y = z := by
  rw [X.mem_F_holBet, ← hol, ← h]
  have hi : Injective ((Icell X).hmap (LogHolOpen s) n) :=
    ((Icell X).qiso (qiso_LogHolOpen s) n).1
  refine exists_congr fun y => ?_
  change (Icell X).hmap ((LogHolOpen s).comp (LogHolinc s p)) n y = _ ↔ _
  rw [Integrator.hmap_comp, AddMonoidHom.comp_apply, hi.eq_iff]

attribute [local semireducible] conjugate

private lemma conj (X : Cell (SchFT K)) (n : ℤ) (x) :
    (Icell X).hmap (restrictMap (conjugate s)) n (e s X n x) = e s X n (X.barB s n x) := by
  have h := ZigComparison.zigs X (Sp.pt s) ℂ n
  refine (X.cohNat_H_square (fullUnit_naturality (conjugate s)) n
    (X.betSh (SFT.anFunctor (Sp.pt s)) ℂ n x)).trans ?_
  refine congrArg _ ((h.betSh_eq _ _).mpr ?_).symm
  rw [conjugate, ← Coeffs.Hom.rg_arrow]
  exact (h.zig_betSh x).post (starRingEnd ℂ).toAddMonoidHom

private lemma opposed [LogPurity] (X : Cell (SchFT K)) (n : ℤ) :
    Groups.IsOpposed (X.W s ℂ n) (X.F s n) (X.barF s n) :=
  (outcome s (Icell X)).identify (e s X n) (X.barB s n)
    (W s X n) (F s X n) (conj s X n) (X.mem_barF s n)

end Assembly

theorem mixed [Geo.HodgeComparison] [LogPurity] : Geo.Mixed where
  opposed X s i := opposed s X i
  viaW s := via s
  unitW s := weight s

end P837OAI.MixedFast
