module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Projective
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Basic
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Lowest
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedCross
public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormResolution
public import OAI.NumberTheory.Transcendence.Geo.Log.WeightWords
public import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMixed
import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity
import OAI.NumberTheory.Transcendence.Geo.ModSh.Fallback
import OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk

/-!
# Quartic-Surface Complement Cohomology (`paper.tex` Prop. `prop:quarticclass` & Eq. `eq:absolute`)

Proves the pure-weight-4 `(3,1)` shortcut and the ten-fold `𝔾_m` Künneth `(13,11)` product
without K3 adjunction, Serre duality, or residue nonvanishing:

1. `cohom_odd_subsingleton_PSpace` & `H3_PSpace_subsingleton`: odd Betti cohomology of `ℙ^n`
   vanishes (`Betti.ProjectiveRanks`), and `single_HB_subsingleton_of_cohom_rat` transfers
   rational vanishing to complex `Cell.single` cohomology.
2. `cohom_subsingleton_of_proper_excision` & `isProperExcision_of_blowup`: proper excision
   (`BettiExcision.proper` + `Cx.IsCart.mid_exact`) preserves `H^k = 0` under point blowups.
3. `smooth_divisor_W_eq_bot` & `smooth_divisor_W3_eq_bot`: `Geo.Lowest.sn` gives
   `W_3 H^3(Z \ S) = ⊥` when `H^3(Z) = 0`.
4. `weight_one_of_subsingleton_chart`, `logOpen_weight_one_eq_top`,
   `smooth_divisor_W_succ_eq_top`, & `smooth_divisor_W4_eq_top`: for any `B : SNC K` with
   `[Subsingleton B.Label]`, logarithmic forms have weight `≤ 1`, so `W_{i+1} H^i(B.U) = ⊤`
   (and `W_4 H^3(B.U) = ⊤`).
5. `delignePiece_3_1_of_smooth_divisor`, `framed_bidegree_3_1_of_smooth_divisor`,
   `crossB_delignePiece`, `gm_delignePiece_1_1`, `gm10_U3_delignePiece_13_11`, &
   `gm10_U3_framed_13_11`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory

namespace P837OAI.QuarticCohom

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Groups

/-! ## 1. Projective space vanishing and rational-to-complex transfer -/

section Projective

variable {K : Type} [Field K]

/-- Every odd-degree rational Betti cohomology group of projective space vanishes. -/
theorem cohom_odd_subsingleton_PSpace (hPR : Betti.ProjectiveRanks)
    (s : K →+* ℂ) (ι : Type) [Finite ι] (i : ℤ) (hi : ¬ Even i) :
    Subsingleton (Betti.cohom ℚ ((PSpace.rel ι (Sp K)).pt (Sp.pt s)) i) :=
  (hPR (Sp.pt s)).subsingleton i fun h => hi h.2.1

/-- `H³(ℙ^ι, ℚ) = 0` for any finite coordinate index type `ι` (in particular `ℙ³` and `ℙ²`). -/
theorem H3_PSpace_subsingleton (hPR : Betti.ProjectiveRanks)
    (s : K →+* ℂ) (ι : Type) [Finite ι] :
    Subsingleton (Betti.cohom ℚ ((PSpace.rel ι (Sp K)).pt (Sp.pt s)) 3) :=
  cohom_odd_subsingleton_PSpace hPR s ι 3 (by decide)

/-- Transfer vanishing of rational Betti cohomology to complex `Cell.single` cohomology. -/
theorem single_HB_subsingleton_of_cohom_rat [Cell.HBFinite]
    (X : SchFT K) (s : K →+* ℂ) (i : ℤ)
    (h : Subsingleton (Betti.cohom ℚ (X.pt (Sp.pt s)) i)) :
    Subsingleton ((Cell.single X).HB (Sp.pt s) ℂ i) := by
  have hQ : Subsingleton ((Cell.single X).HB (Sp.pt s) ℚ i) :=
    (Cell.singleB (Sp.pt s) ℚ i X).toEquiv.subsingleton
  have hbc : IsBC (algebraMap ℚ ℂ) ((Cell.single X).coeffB (Sp.pt s) i (algebraMap ℚ ℂ)) :=
    (Cell.single X).isBC_coeffRat ℂ s i
  let e := hbc.equiv
  have : Subsingleton (TensorProduct ℚ ℂ ((Cell.single X).HB (Sp.pt s) ℚ i)) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun t => ?_
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      rw [hQ.elim x 0, TensorProduct.tmul_zero]
    | add x y hx hy =>
      rw [hx, hy, add_zero]
  exact e.symm.toEquiv.subsingleton

end Projective

/-! ## 2. Proper excision and blowup invariance of vanishing cohomology -/

section Excision

variable {K : Type} [Field K]

/-- Proper excision preserves vanishing of `H^k(-, ℚ)`: if `H^k(X) = 0` and `H^k(W) = 0`,
then `H^k(Y) = 0`. -/
theorem cohom_subsingleton_of_proper_excision [BettiExcision]
    {Z X Y W : SchFT K}
    (i : Z ⟶ X) (f : Y ⟶ X) (g : W ⟶ Z) (j : W ⟶ Y) [IsClosedImmersion j.hom]
    (hExc : IsProperExcision i.hom f.hom)
    (hcomm : g ≫ i = j ≫ f)
    (hpre : f.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom)
    (s : K →+* ℂ) (k : ℤ)
    (hX : Subsingleton (Betti.cohom ℚ (X.pt (Sp.pt s)) k))
    (hW : Subsingleton (Betti.cohom ℚ (W.pt (Sp.pt s)) k)) :
    Subsingleton (Betti.cohom ℚ (Y.pt (Sp.pt s)) k) := by
  have hcart := BettiExcision.proper (Sp.pt s) ℚ i f g j hExc hcomm hpre
  refine (subsingleton_iff_forall_eq 0).mpr fun y => ?_
  have heq : (Betti.pull ℚ (g.an (Sp.pt s))).H k 0 =
      (Betti.pull ℚ (j.an (Sp.pt s))).H k y := by
    rw [map_zero]
    exact (hW.elim _ 0).symm
  obtain ⟨z, _, hz⟩ := (hcart.mid_exact (0 : Betti.cohom ℚ (Z.pt (Sp.pt s)) k) y).mp heq
  rw [← hz, hX.elim z 0, map_zero]

/-- A blowup of a finitely generated ideal `I` on a scheme `X` gives a proper excision pair
`(i, p)` for any closed immersion `i : Z ⟶ X` whose range covers `I.support`. -/
theorem isProperExcision_of_blowup
    {Z X Y : Scheme.{0}} (I : X.IdealSheafData) (hfg : I.FG)
    (i : Z ⟶ X) [IsClosedImmersion i]
    (p : Y ⟶ X) (hbu : I.IsBlowup p)
    (hcov : (I.support : Set X) ⊆ Set.range i) :
    IsProperExcision i p where
  closed := inferInstance
  proper := hbu.proper hfg
  lifts := by
    intro L _ x hx
    let U : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
    have hxU : x.hom (IsLocalRing.closedPoint L) ∈ U := by
      intro hmem
      have hmem_range : x.hom (IsLocalRing.closedPoint L) ∈ Set.range i := hcov hmem
      have hle : i.ker ≤ x.hom.ker := by
        rw [Scheme.Hom.le_ker_iff_stalk]
        intro pt
        have hpt : pt = (IsLocalRing.closedPoint L : PrimeSpectrum L) := Subsingleton.elim _ _
        have hxpt : x.hom pt = x.support := congrArg x.hom hpt
        have hne_top : i.ker.stalk (x.hom pt) ≠ ⊤ := by
          rw [hxpt, ← Scheme.IdealSheafData.mem_support_iff_stalk_ne_top]
          exact (i.mem_support_ker x.support).mpr hmem_range
        have hle_max : i.ker.stalk (x.hom pt) ≤ IsLocalRing.maximalIdeal (X.Os (x.hom pt)) :=
          IsLocalRing.le_maximalIdeal hne_top
        intro r hr
        have hrmax : r ∈ IsLocalRing.maximalIdeal (X.Os (x.hom pt)) := hle_max hr
        have hzero : x.hom.mapOs pt r = 0 := by
          by_contra hne
          let pt' : PrimeSpectrum L := pt
          let e := StructureSheaf.stalkIso L pt'
          have hne' : e.symm (x.hom.mapOs pt r) ≠ 0 :=
            fun hz => hne (e.symm.injective (hz.trans (map_zero e.symm).symm))
          have hunit_loc : IsUnit (e.symm (x.hom.mapOs pt r)) := by
            obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj pt'.asIdeal.primeCompl
              (e.symm (x.hom.mapOs pt r))
            have hsu : IsUnit (algebraMap L (Localization.AtPrime pt'.asIdeal) s.val) :=
              (isUnit_iff_ne_zero.mpr (fun h0 => s.2 (by rw [h0]; exact Ideal.zero_mem _))).map _
            have ha0 : a ≠ 0 := by
              intro ha
              apply hne'
              rw [ha, map_zero] at hs
              exact hsu.mul_left_eq_zero.mp hs
            have hau : IsUnit (algebraMap L (Localization.AtPrime pt'.asIdeal) a) :=
              (isUnit_iff_ne_zero.mpr ha0).map _
            exact (IsUnit.mul_iff.mp (hs.symm ▸ hau)).1
          have hunit : IsUnit (x.hom.mapOs pt r) := by
            rw [← e.apply_symm_apply (x.hom.mapOs pt r)]
            exact hunit_loc.map e.toRingHom
          exact hrmax (isUnit_of_map_unit (x.hom.mapOs pt) r hunit)
        exact RingHom.mem_ker.mpr hzero
      let xZ : Z.pt L := ⟨IsClosedImmersion.lift i x.hom hle⟩
      exact hx ⟨xZ, Scheme.pt.ext (IsClosedImmersion.lift_fac i x.hom hle)⟩
    have hrange_U : Set.range x.hom ⊆ Set.range U.ι := by
      intro q hq
      obtain ⟨pt, rfl⟩ := hq
      have hpt : pt = IsLocalRing.closedPoint L := Subsingleton.elim _ _
      rw [hpt]
      exact ⟨⟨_, hxU⟩, rfl⟩
    let xU : U.toScheme.pt L := ⟨IsOpenImmersion.lift U.ι x.hom hrange_U⟩
    have hxU_fac : xU.hom ≫ U.ι = x.hom := IsOpenImmersion.lift_fac _ _ _
    have hIso : IsIso (p ∣_ U) := hbu.isIso_restrict U (fun _ h => h)
    let yU : (p ⁻¹ᵁ U).toScheme.pt L := ⟨xU.hom ≫ inv (p ∣_ U)⟩
    let y : Y.pt L := ⟨yU.hom ≫ (p ⁻¹ᵁ U).ι⟩
    refine ⟨y, ?_, ?_⟩
    · apply Scheme.pt.ext
      change (xU.hom ≫ inv (p ∣_ U)) ≫ (p ⁻¹ᵁ U).ι ≫ p = x.hom
      rw [← (isPullback_morphismRestrict p U).w, Category.assoc, IsIso.inv_hom_id_assoc, hxU_fac]
    · intro y' hy'
      have hy'_hom : y'.hom ≫ p = x.hom := congrArg Scheme.pt.hom hy'
      have hy'_range : Set.range y'.hom ⊆ Set.range (p ⁻¹ᵁ U).ι := by
        intro q hq
        obtain ⟨pt, rfl⟩ := hq
        refine ⟨⟨y'.hom pt, ?_⟩, rfl⟩
        change p (y'.hom pt) ∈ U
        have : p (y'.hom pt) = x.hom pt := congrArg (fun f : Sp L ⟶ X => f pt) hy'_hom
        rw [this]
        have hpt : pt = IsLocalRing.closedPoint L := Subsingleton.elim _ _
        rw [hpt]
        exact hxU
      let y'U : Sp L ⟶ (p ⁻¹ᵁ U).toScheme :=
        IsOpenImmersion.lift (p ⁻¹ᵁ U).ι y'.hom hy'_range
      have hy'U_fac : y'U ≫ (p ⁻¹ᵁ U).ι = y'.hom := IsOpenImmersion.lift_fac _ _ _
      have heq_y'U : y'U ≫ (p ∣_ U) = xU.hom := by
        rw [← cancel_mono U.ι, Category.assoc, (isPullback_morphismRestrict p U).w,
          ← Category.assoc, hy'U_fac, hy'_hom, hxU_fac]
      apply Scheme.pt.ext
      rw [← hy'U_fac]
      change y'U ≫ (p ⁻¹ᵁ U).ι = (xU.hom ≫ inv (p ∣_ U)) ≫ (p ⁻¹ᵁ U).ι
      congr 1
      rw [← heq_y'U, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Excision

/-! ## 3. Lowest weight vanishing (`W_i H^i(B.U) = ⊥`, in particular `W₃ H³ = ⊥`) -/

section LowestWeight

variable {K : Type} [Field K] [Geo.Lowest]

/-- If `H^i(B.bar) = 0`, then `W_i H^i(B.U) = ⊥` via `Geo.Lowest.sn`. -/
theorem smooth_divisor_W_eq_bot (s : K →+* ℂ) (B : SNC K)
    (k : Type) [Field k] [CharZero k] (i : ℤ)
    (h : Subsingleton ((Cell.single B.bar).HB (Sp.pt s) k i)) :
    (Cell.single B.U).W s k i i = ⊥ := by
  rw [Geo.Lowest.sn s B k i]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [h.elim y 0, map_zero]
    exact Submodule.zero_mem ⊥
  · intro hx
    rw [Submodule.mem_bot] at hx
    exact ⟨0, by rw [map_zero, hx]⟩

/-- Specialization to `k = ℂ` and `i = 3`: `H³(B.bar, ℂ) = 0 → W₃ H³(B.U, ℂ) = ⊥`. -/
theorem smooth_divisor_W3_eq_bot (s : K →+* ℂ) (B : SNC K)
    (h : Subsingleton ((Cell.single B.bar).HB (Sp.pt s) ℂ 3)) :
    (Cell.single B.U).W s ℂ 3 3 = ⊥ :=
  smooth_divisor_W_eq_bot s B ℂ 3 h

end LowestWeight

/-! ## 4. Top weight bound for a single smooth divisor (`W_{i+1} H^i(B.U) = ⊤`) -/

section TopWeight

/-- On a prelog ring with a free chart indexed by a `Subsingleton` type, every form of any
weight already has weight `≤ 1`. -/
theorem weight_one_of_subsingleton_chart
    {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)
    {ι : Type*} [Subsingleton ι] {z : ι → P.M}
    (hp : P.IsLog) (hz : P.IsFreeChart z)
    {m : ℤ} {a : D.Forms} (ha : D.Weight m a) :
    D.Weight 1 a := by
  have hws : D.WordSpan z m a := Diff.WordSpan.of_weight hp hz ha
  clear ha
  induction hws with
  | zero => exact .zero
  | add _ _ hx hy => exact hx.add hy
  | @single l b _ hw =>
    by_cases h0 : D.word z l = 0
    · rw [h0, zero_mul]
      exact .zero
    · have hnd : l.Nodup := D.word_nodup z h0
      have hlen : (l.length : ℤ) ≤ 1 := by
        cases l with
        | nil => simp
        | cons x xs =>
          cases xs with
          | nil => simp
          | cons y ys =>
            exfalso
            have hxy : x = y := Subsingleton.elim x y
            rw [hxy] at hnd
            exact (List.nodup_cons.mp hnd).1 (by simp)
      exact ((D.word_weight z l).mul_zero_weight hw).mono hlen

/-- Generic sheaf-level helper: if a prelog stalk at `x` is log and has a free chart indexed by
a `Subsingleton` type, then weight `1` equals `⊤` at `x` in every degree. -/
private lemma weight_one_sh_eq_top
    {S : Site} {A : RingSh S} {P : PrelogSh A} (D : DiffSh P) (x : S.pt) (i : ℤ)
    {ι : Type*} [Subsingleton ι] {z : ι → (P.stalk x).M}
    (hp : (P.stalk x).IsLog) (hz : (P.stalk x).IsFreeChart z) :
    D.weight 1 x i = ⊤ := by
  ext a
  constructor
  · intro _; trivial
  · intro _
    exact weight_one_of_subsingleton_chart (D.stalk x) hp hz ((D.stalk x).weight_mem a.2)

/-- Generic sheaf-level helper for a strict prelog morphism from a `Subsingleton`-charted stalk. -/
private lemma weight_one_sh_eq_top_of_map
    {S₁ S₂ : Site} {A₁ : RingSh S₁} {A₂ : RingSh S₂}
    {P₁ : PrelogSh A₁} {P₂ : PrelogSh A₂}
    {g : Geom S₂ S₁} {r : RingSh.Map g A₁ A₂} (u : P₁.Map P₂ r) (hstrict : u.IsStrict)
    (D : DiffSh P₂) (x : S₂.pt) (i : ℤ)
    {ι : Type*} [Subsingleton ι] {z : ι → (P₁.stalk (g x)).M}
    (hp : (P₂.stalk x).IsLog) (hz : (P₁.stalk (g x)).IsFreeChart z) :
    D.weight 1 x i = ⊤ :=
  weight_one_sh_eq_top D x i hp (hz.map (hstrict x))

/-- For a good pair `B : SNC K` with at most one boundary component (`[Subsingleton B.Label]`),
weight `1` equals the entire holomorphic logarithmic complex at every stalk and degree. -/
theorem logOpen_weight_one_eq_top [LogSch.DivisorFacts]
    {K : Type} [Field K] (B : SNC K) [Subsingleton B.Label] (s : (Sp K).pt ℂ)
    (x : B.bar.pt s) (i : ℤ) :
    Analytic.LogOpen.weight B s 1 x i = ⊤ := by
  let pt := x.val.support
  have hex : ∀ j : Scheme.Hom.active pt B.D,
      ∃ m : B.family.total.M pt, B.family.Generates (B.D j.val) m :=
    fun j => B.boundary.exists_generates pt j.val
  choose z_alg hz_alg using hex
  have hfree_alg : (B.family.log.stalk pt).IsFreeChart z_alg :=
    B.boundary.free_active z_alg hz_alg
  have : Subsingleton (Scheme.Hom.active pt B.D) :=
    ⟨fun u v => Subtype.ext (Subsingleton.elim u.val v.val)⟩
  exact weight_one_sh_eq_top_of_map
    (B.analysis s).unit (B.analysis s).strict ((B.holSpace s).diff) x i
    ((B.analysis s).isLog x) hfree_alg

section SmoothDivisorW

attribute [local irreducible]
  Geom.leray CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
attribute [local implicit_reducible] SnPair.openF

/-- For a good pair `B : SNC K` with a single smooth boundary component (`[Subsingleton B.Label]`),
`W_{i+1} H^i(B.U, ℂ) = ⊤` for all `i : ℤ`. -/
theorem smooth_divisor_W_succ_eq_top
    [Geo.Mixed] [LogSch.DivisorFacts] [Analytic.LogPurity]
    {K : Type} [Field K] (s : K →+* ℂ) (B : SNC K) [Subsingleton B.Label] (i : ℤ) :
    (Cell.single B.U).W s ℂ i (i + 1) = ⊤ := by
  let sp := Sp.pt s
  let hOp := Analytic.LogPurity.opposed B sp
  have hw_qi : (Analytic.LogOpen.weight B sp 1).ι.Qiso := fun x =>
    Cx.Hom.qiso_of_bijective _ fun d =>
      ⟨(Analytic.LogOpen.weight B sp 1).ι_injective x d,
       fun y => ⟨⟨y, by rw [logOpen_weight_one_eq_top B sp x d]; trivial⟩, rfl⟩⟩
  have htrunc_qi : ((B.holSpace sp).cdga.cx.truncLE 1).ι.Qiso :=
    hw_qi.comp (hOp.qi_w 1)
  have hL_hle : ((B.holSpace sp).cdga.cx).IsHLE 1 :=
    (CxSh.truncLE.qiso_iff (X := (B.holSpace sp).cdga.cx) (n := 1)).mp htrunc_qi
  let f : Geom (TopSite (B.U.pt sp)) (TopSite (B.bar.pt sp)) := (anSites s).map B.j
  let C0 : CxSh (TopSite (B.U.pt sp)) := ((anSites s).constants ℂ).obj B.U
  have hR_sh_hle : (f.Rpush (Analytic.Form.sh (B.U.pt sp)).cx).IsHLE 1 := by
    intro p j hj
    have hbij := hOp.qi p j
    have hsub := hL_hle p j hj
    exact (AddEquiv.ofBijective _ hbij).symm.toEquiv.subsingleton
  have hc_qi : ((Analytic.Form.shConst (B.U.pt sp)).single.Rpush f).Qiso :=
    (Analytic.Form.shConst_qiso (B.U.pt sp)).Rpush f
  have hR_hle : (f.Rpush C0).IsHLE 1 := by
    intro p j hj
    have hbij := hc_qi p j
    have hsub := hR_sh_hle p j hj
    exact (AddEquiv.ofBijective _ hbij).toEquiv.subsingleton
  have htrunc_R_qi : ((f.Rpush C0).truncLE 1).ι.Qiso :=
    (CxSh.truncLE.qiso_iff (X := f.Rpush C0) (n := 1)).mpr hR_hle
  have hsurj : Function.Surjective ((((f.Rpush C0).truncLE 1).ι.rg).H i) :=
    (htrunc_R_qi.rg i).2
  apply top_unique
  intro x _
  have hzig := (Cell.zig_single_iff B.U x _).mp
    ((ZigComparison.zigs (Cell.single B.U) sp ℂ i).zig_betSh x)
  refine (Cell.sn_single_mem_W s (RingHom.id ℂ) i (i + 1) B hzig).mpr ?_
  unfold Geom.LerayWeight
  rw [show (i + 1) - i = 1 by omega]
  exact hsurj _

/-- Specialization to `i = 3`: `W_4 H^3(B.U, ℂ) = ⊤` for a single smooth divisor complement. -/
theorem smooth_divisor_W4_eq_top
    [Geo.Mixed] [LogSch.DivisorFacts] [Analytic.LogPurity]
    {K : Type} [Field K] (s : K →+* ℂ) (B : SNC K) [Subsingleton B.Label] :
    (Cell.single B.U).W s ℂ 3 4 = ⊤ :=
  smooth_divisor_W_succ_eq_top s B 3

end SmoothDivisorW

end TopWeight

/-! ## 5. Pure `(3,1)` on `U₃` and Künneth `(13,11)` on `𝔾_m^{10} × U₃` -/

section Bidegrees

variable {K : Type} [Field K]

/-- Abstract pure-weight top-`F` shortcut directly on Deligne pieces of an opposed triple. -/
theorem delignePiece_of_pure_weight_top_F {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W F G : ℤ → Submodule ℂ V} (hOp : IsOpposed W F G)
    {w p : ℤ} {v : V}
    (hW_bot : W (w - 1) = ⊥) (hW_top : W w = ⊤) (hF_bot : F (p + 1) = ⊥)
    (hvF : v ∈ F p) :
    v ∈ delignePiece W F G (p, w - p) := by
  have hI := hOp.internal
  have hproj_zero : ∀ i : ℤ × ℤ, i ≠ (p, w - p) → hI.proj i v = 0 := by
    intro i hi
    have hmem_i : hI.proj i v ∈ delignePiece W F G i := hI.proj_mem i v
    by_cases h1 : i.1 + i.2 ≤ w - 1
    · have hw : hI.proj i v ∈ W (w - 1) := hOp.monoW h1 (delignePiece_le_W W F G i hmem_i)
      rwa [hW_bot, Submodule.mem_bot] at hw
    · by_cases h2 : i.1 + i.2 ≤ w
      · by_cases h3 : p ≤ i.1
        · by_cases h4 : p + 1 ≤ i.1
          · have hf : hI.proj i v ∈ F (p + 1) := hOp.antiF h4 (delignePiece_le_F W F G i hmem_i)
            rwa [hF_bot, Submodule.mem_bot] at hf
          · exact (hi (Prod.ext (by omega) (by omega))).elim
        · have hv_part : v ∈ DirectSum.part (delignePiece W F G) (fun j : ℤ × ℤ => p ≤ j.1) := by
            rwa [← hOp.F_eq_part p]
          exact hI.proj_eq_zero_of_mem_part hv_part h3
      · have hv_top : v ∈ W w := by rw [hW_top]; trivial
        have hv_part : v ∈ DirectSum.part (delignePiece W F G) (fun j : ℤ × ℤ => j.1 + j.2 ≤ w) := by
          rwa [← hOp.W_eq_part w]
        exact hI.proj_eq_zero_of_mem_part hv_part h2
  have hmem_singleton :
      v ∈ DirectSum.part (delignePiece W F G) (fun i : ℤ × ℤ => i = (p, w - p)) :=
    hI.mem_part.mpr fun i hi => hproj_zero i hi
  have hpart_eq :
      DirectSum.part (delignePiece W F G) (fun i : ℤ × ℤ => i = (p, w - p)) =
        delignePiece W F G (p, w - p) := by
    unfold DirectSum.part
    apply le_antisymm
    · refine iSup₂_le fun i hi => ?_
      subst hi; exact le_rfl
    · exact le_iSup₂_of_le (p, w - p) rfl le_rfl
  exact hpart_eq ▸ hmem_singleton

/-- Pullback of Deligne pieces along a bijective linear map. -/
private lemma comap_delignePiece_bijective
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {WW F G : ℤ → Submodule ℂ W} (hOp : IsOpposed WW F G)
    {f : V →ₗ[ℂ] W} (hf : Function.Bijective f) (b : ℤ × ℤ) :
    (delignePiece WW F G b).comap f =
      delignePiece (fun n => (WW n).comap f) (fun p => (F p).comap f) (fun q => (G q).comap f) b :=
  hOp.comap_piece hf.injective
    (by rw [LinearMap.range_eq_top.mpr hf.surjective]; exact .top hOp) b

/-- For a single smooth divisor complement `B.U` with `H³(B.bar, ℚ) = 0`, every class in
`F³ H³(B.U, ℂ)` lies strictly in the Deligne piece `I^{3,1} H³(B.U, ℂ)`. -/
theorem delignePiece_3_1_of_smooth_divisor
    [Geo.Mixed] [Geo.Lowest] [LogSch.DivisorFacts] [Analytic.LogPurity]
    (s : K →+* ℂ) (B : SNC K) [Subsingleton B.Label]
    (hH3 : Subsingleton (Betti.cohom ℚ (B.bar.pt (Sp.pt s)) 3))
    {u : (Cell.single B.U).HB (Sp.pt s) ℂ 3}
    (huF : u ∈ (Cell.single B.U).F s 3 3) :
    u ∈ delignePiece ((Cell.single B.U).W s ℂ 3)
      ((Cell.single B.U).F s 3) ((Cell.single B.U).barF s 3) (3, 1) := by
  have hbarC : Subsingleton ((Cell.single B.bar).HB (Sp.pt s) ℂ 3) :=
    single_HB_subsingleton_of_cohom_rat B.bar s 3 hH3
  have hW3 : (Cell.single B.U).W s ℂ 3 3 = ⊥ := smooth_divisor_W3_eq_bot s B hbarC
  have hW4 : (Cell.single B.U).W s ℂ 3 4 = ⊤ := smooth_divisor_W4_eq_top s B
  have hF4 : (Cell.single B.U).F s 3 4 = ⊥ :=
    (Cell.single B.U).F_eq_bot_of_lt s 3 (fun _ => show (3 : ℤ) - 0 < 4 by omega)
  simpa using delignePiece_of_pure_weight_top_F ((Cell.single B.U).isOpposed s 3)
    (w := 4) (p := 3) hW3 hW4 hF4 huF

/-- Framed corollary of `delignePiece_3_1_of_smooth_divisor`. -/
theorem framed_bidegree_3_1_of_smooth_divisor
    [Geo.Mixed] [Geo.Lowest] [LogSch.DivisorFacts] [Analytic.LogPurity]
    [MumfordTate.FrameMixed]
    (s : K →+* ℂ) (B : SNC K) [Subsingleton B.Label]
    (hH3 : Subsingleton (Betti.cohom ℚ (B.bar.pt (Sp.pt s)) 3))
    {n : Type} [DecidableEq n] [Fintype n]
    (r : (Cell.single B.U).Frames s 3 n) {v : n → ℂ} (hvF : v ∈ r.F 3) :
    v ∈ hodgeSpace r.hod (3, 1) := by
  have hu : r.B v ∈ delignePiece ((Cell.single B.U).W s ℂ 3)
      ((Cell.single B.U).F s 3) ((Cell.single B.U).barF s 3) (3, 1) :=
    delignePiece_3_1_of_smooth_divisor s B hH3 ((r.mem_F v 3).mp hvF)
  rw [← Cell.Frames.mhs_action, r.mhs.hodgeSpace_eq]
  change v ∈ delignePiece r.mhs.W r.mhs.F (fun q => conjSub (r.mhs.F q)) (3, 1)
  rw [r.mhs_W, r.mhs_F]
  have hG : (fun q => conjSub (r.F q)) =
      fun q => ((Cell.single B.U).barF s 3 q).comap r.B :=
    funext r.conjSub_F
  rw [hG]
  change v ∈ delignePiece (fun w => ((Cell.single B.U).W s ℂ 3 w).comap r.B)
    (fun p => ((Cell.single B.U).F s 3 p).comap r.B)
    (fun q => ((Cell.single B.U).barF s 3 q).comap r.B) (3, 1)
  rw [← comap_delignePiece_bijective ((Cell.single B.U).isOpposed s 3) r.bijective_B]
  exact hu

/-- Künneth cross product maps Deligne pieces additively. -/
theorem crossB_delignePiece [Geo.Mixed]
    {X Y : Cell (SchFT K)} (s : K →+* ℂ) {i j k : ℤ} (h : i + j = k)
    {b₁ b₂ : ℤ × ℤ} {x : X.HB (Sp.pt s) ℂ i} {y : Y.HB (Sp.pt s) ℂ j}
    (hx : x ∈ delignePiece (X.W s ℂ i) (X.F s i) (X.barF s i) b₁)
    (hy : y ∈ delignePiece (Y.W s ℂ j) (Y.F s j) (Y.barF s j) b₂) :
    crossB (Sp.pt s) ℂ h x y ∈
      delignePiece ((X ⊗ Y).W s ℂ k) ((X ⊗ Y).F s k) ((X ⊗ Y).barF s k) (b₁ + b₂) :=
  (Cell.tripleBilinear_crossB s h).map_piece ((X ⊗ Y).isOpposed s k).antiG b₁ b₂
    (Submodule.apply_mem_map₂ _ hx hy)

/-- Every class in `H¹(𝔾_m, ℂ)` lies strictly in the Deligne piece `I^{1,1}`. -/
theorem gm_delignePiece_1_1 [Geo.Mixed] [MumfordTate.ArchTateTheory]
    (s : K →+* ℂ) (x : (Cell.single (Gm K)).HB (Sp.pt s) ℂ 1) :
    x ∈ delignePiece ((Cell.single (Gm K)).W s ℂ 1)
      ((Cell.single (Gm K)).F s 1) ((Cell.single (Gm K)).barF s 1) (1, 1) := by
  let r := Gm.frames s
  obtain ⟨v, rfl⟩ := r.bijective_B.2 x
  have hmhs : r.mhs = MHS.step Unit 1 := MumfordTate.gm_frames_mhs s
  have hv_mem : v ∈ hodgeSpace r.hod (1, 1) := by
    rw [← Cell.Frames.mhs_action, hmhs]
    refine mem_hodgeSpace.mpr fun t => ?_
    simp [MHS.step_action, hodgeChar_apply, Matrix.smul_mulVec]
  rw [← Cell.Frames.mhs_action, r.mhs.hodgeSpace_eq] at hv_mem
  change v ∈ delignePiece r.mhs.W r.mhs.F (fun q => conjSub (r.mhs.F q)) (1, 1) at hv_mem
  rw [r.mhs_W, r.mhs_F] at hv_mem
  have hG : (fun q => conjSub (r.F q)) =
      fun q => ((Cell.single (Gm K)).barF s 1 q).comap r.B :=
    funext r.conjSub_F
  rw [hG] at hv_mem
  change v ∈ delignePiece (fun w => ((Cell.single (Gm K)).W s ℂ 1 w).comap r.B)
    (fun p => ((Cell.single (Gm K)).F s 1 p).comap r.B)
    (fun q => ((Cell.single (Gm K)).barF s 1 q).comap r.B) (1, 1) at hv_mem
  rw [← comap_delignePiece_bijective ((Cell.single (Gm K)).isOpposed s 1) r.bijective_B] at hv_mem
  exact hv_mem

/-- Helper: `TripleMap` preserves `delignePiece` under `pullB`. -/
theorem pullB_delignePiece [Geo.Mixed]
    {X Y : Cell (SchFT K)} (s : K →+* ℂ) (i : ℤ) (f : X ⟶ Y) {b : ℤ × ℤ}
    {y : Y.HB (Sp.pt s) ℂ i}
    (hy : y ∈ delignePiece (Y.W s ℂ i) (Y.F s i) (Y.barF s i) b) :
    pullB (Sp.pt s) ℂ i f y ∈
      delignePiece (X.W s ℂ i) (X.F s i) (X.barF s i) b :=
  (Cell.mapsHodge_pullB s i f).map_piece b ⟨y, hy, rfl⟩

/-- `d + k` with definitional base case `degAdd d 0 = d`. -/
abbrev degAdd (d : ℤ) : ℕ → ℤ
  | 0 => d
  | k + 1 => degAdd d k + 1

/-- `k`-fold tensor cell of `𝔾_m` with `X`. -/
abbrev gmPowCell (K : Type) [Field K] (X : Cell (SchFT K)) : ℕ → Cell (SchFT K)
  | 0 => X
  | k + 1 => Cell.single (Gm K) ⊗ gmPowCell K X k

/-- `k`-fold scheme product `𝔾_m^k × U`. -/
abbrev gmPowSch (K : Type) [Field K] (U : SchFT K) : ℕ → SchFT K
  | 0 => U
  | k + 1 => Gm K ⊗ gmPowSch K U k

/-- Canonical isomorphism `single (𝔾_m^k × U) ≅ (single 𝔾_m)^{⊗ k} ⊗ single U`. -/
def gmPowSingleIso (U : SchFT K) :
    ∀ k : ℕ, Cell.single (gmPowSch K U k) ≅ gmPowCell K (Cell.single U) k
  | 0 => Iso.refl _
  | k + 1 =>
    (Cell.tensorSingleIso (MonoidalCategory.tensor (SchFT K)) (Gm K) (gmPowSch K U k)).symm ≪≫
      (Iso.refl (Cell.single (Gm K)) ⊗ᵢ gmPowSingleIso U k)

/-- `k`-fold cross product of `H¹(𝔾_m)` classes with a class on `X` (degree `degAdd d k`). -/
def iterCrossGm (s : K →+* ℂ) {X : Cell (SchFT K)} {d : ℤ} :
    ∀ (k : ℕ), (Fin k → (Cell.single (Gm K)).HB (Sp.pt s) ℂ 1) →
      X.HB (Sp.pt s) ℂ d → (gmPowCell K X k).HB (Sp.pt s) ℂ (degAdd d k)
  | 0, _, u => u
  | k + 1, v, u =>
    crossB (Sp.pt s) ℂ (show (1 : ℤ) + degAdd d k = degAdd d k + 1 by omega)
      (v 0) (iterCrossGm s k (fun j => v j.succ) u)

theorem iterCrossGm_mem_delignePiece [Geo.Mixed] [MumfordTate.ArchTateTheory]
    (s : K →+* ℂ) {X : Cell (SchFT K)} {d : ℤ} {b : ℤ × ℤ} :
    ∀ (k : ℕ) (v : Fin k → (Cell.single (Gm K)).HB (Sp.pt s) ℂ 1)
      {u : X.HB (Sp.pt s) ℂ d},
      u ∈ delignePiece (X.W s ℂ d) (X.F s d) (X.barF s d) b →
      iterCrossGm s k v u ∈
        delignePiece ((gmPowCell K X k).W s ℂ (degAdd d k))
          ((gmPowCell K X k).F s (degAdd d k))
          ((gmPowCell K X k).barF s (degAdd d k))
          (degAdd b.1 k, degAdd b.2 k)
  | 0, _, _, hu => hu
  | k + 1, v, _, hu => by
    have hrest := iterCrossGm_mem_delignePiece s k (fun j => v j.succ) hu
    have h0 := gm_delignePiece_1_1 s (v 0)
    have hprod := crossB_delignePiece s
      (show (1 : ℤ) + degAdd d k = degAdd d k + 1 by omega) h0 hrest
    have hidx : ((1, 1) : ℤ × ℤ) + (degAdd b.1 k, degAdd b.2 k) =
        (degAdd b.1 k + 1, degAdd b.2 k + 1) := by
      ext <;> simp <;> omega
    rwa [hidx] at hprod

/-- Equation `eq:absolute` on `single (𝔾_m^{10} × B.U)`: ten `H¹(𝔾_m)` classes crossed with an
`F³ H³(B.U)` class lie in `I^{13,11} H^{13}(𝔾_m^{10} × B.U, ℂ)`. -/
theorem gm10_U3_delignePiece_13_11
    [Geo.Mixed] [Geo.Lowest] [LogSch.DivisorFacts] [Analytic.LogPurity]
    [MumfordTate.ArchTateTheory]
    (s : K →+* ℂ) (B : SNC K) [Subsingleton B.Label]
    (hH3 : Subsingleton (Betti.cohom ℚ (B.bar.pt (Sp.pt s)) 3))
    (v_gm : Fin 10 → (Cell.single (Gm K)).HB (Sp.pt s) ℂ 1)
    {u : (Cell.single B.U).HB (Sp.pt s) ℂ 3}
    (huF : u ∈ (Cell.single B.U).F s 3 3) :
    pullB (Sp.pt s) ℂ 13 (gmPowSingleIso B.U 10).hom
      (iterCrossGm s 10 v_gm u) ∈
      delignePiece ((Cell.single (gmPowSch K B.U 10)).W s ℂ 13)
        ((Cell.single (gmPowSch K B.U 10)).F s 13)
        ((Cell.single (gmPowSch K B.U 10)).barF s 13) (13, 11) := by
  have hu31 := delignePiece_3_1_of_smooth_divisor s B hH3 huF
  have h10 := iterCrossGm_mem_delignePiece s 10 v_gm hu31
  exact pullB_delignePiece s 13 (gmPowSingleIso B.U 10).hom h10

/-- Framed version of `eq:absolute` for any frame `r` on `single (𝔾_m^{10} × B.U)`. -/
theorem gm10_U3_framed_13_11
    [Geo.Mixed] [Geo.Lowest] [LogSch.DivisorFacts] [Analytic.LogPurity]
    [MumfordTate.ArchTateTheory]
    (s : K →+* ℂ) (B : SNC K) [Subsingleton B.Label]
    (hH3 : Subsingleton (Betti.cohom ℚ (B.bar.pt (Sp.pt s)) 3))
    (v_gm : Fin 10 → (Cell.single (Gm K)).HB (Sp.pt s) ℂ 1)
    {u : (Cell.single B.U).HB (Sp.pt s) ℂ 3}
    (huF : u ∈ (Cell.single B.U).F s 3 3)
    {m : Type} [DecidableEq m] [Fintype m]
    (r : (Cell.single (gmPowSch K B.U 10)).Frames s 13 m) :
    (LinearEquiv.ofBijective r.B r.bijective_B).symm
      (pullB (Sp.pt s) ℂ 13 (gmPowSingleIso B.U 10).hom
        (iterCrossGm s 10 v_gm u)) ∈ hodgeSpace r.hod (13, 11) := by
  have hmem := gm10_U3_delignePiece_13_11 s B hH3 v_gm huF
  rw [← Cell.Frames.mhs_action, r.mhs.hodgeSpace_eq]
  change _ ∈ delignePiece r.mhs.W r.mhs.F (fun q => conjSub (r.mhs.F q)) (13, 11)
  rw [r.mhs_W, r.mhs_F]
  have hG : (fun q => conjSub (r.F q)) =
      fun q => ((Cell.single (gmPowSch K B.U 10)).barF s 13 q).comap r.B :=
    funext r.conjSub_F
  rw [hG]
  change _ ∈ delignePiece (fun w => ((Cell.single (gmPowSch K B.U 10)).W s ℂ 13 w).comap r.B)
    (fun p => ((Cell.single (gmPowSch K B.U 10)).F s 13 p).comap r.B)
    (fun q => ((Cell.single (gmPowSch K B.U 10)).barF s 13 q).comap r.B) (13, 11)
  rw [← comap_delignePiece_bijective ((Cell.single (gmPowSch K B.U 10)).isOpposed s 13)
    r.bijective_B]
  rw [Submodule.mem_comap]
  have happ := (LinearEquiv.ofBijective r.B r.bijective_B).apply_symm_apply
    (pullB (Sp.pt s) ℂ 13 (gmPowSingleIso B.U 10).hom (iterCrossGm s 10 v_gm u))
  change r.B ((LinearEquiv.ofBijective r.B r.bijective_B).symm _) = _ at happ
  rw [happ]
  exact hmem

end Bidegrees

end P837OAI.QuarticCohom
