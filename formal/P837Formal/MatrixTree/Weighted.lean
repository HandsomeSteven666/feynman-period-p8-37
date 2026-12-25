import P837Formal.MatrixTree.Kirchhoff

/-!
# Weighted Matrix-Tree Theorem and Symanzik Polynomials

Extends the Kirchhoff Matrix-Tree Theorem (`P837Formal.MatrixTree.Kirchhoff`, adapted from
`karlesmarin/formalizations`, Apache-2.0) to arbitrary edge conductances `c : Sym2 V → R`,
and derives the complement-convention Symanzik polynomial formula from Section 2.2 of `paper.tex`:

* `SimpleGraph.det_weightedReducedLapMatrix_eq_sum_spanningTrees`:
  `det (N₀ * diagonal c * N₀ᵀ) = ∑ T ∈ spanningTrees G v₀, ∏ e ∈ T, c e`.
* `SimpleGraph.symanzikPoly_eq_prod_mul_det`:
  `(∏ e ∈ E, x e) * det (weightedReducedLapMatrix (fun e => (x e)⁻¹) G v₀) = symanzikPoly G v₀ x`.
* `SimpleGraph.symanzikPoly_pos`: strict positivity when `G` is connected and all `x e > 0`.
* `SimpleGraph.symanzikPoly_homog`: homogeneity of degree `|E| - (|V| - 1)`.
* `SimpleGraph.symanzikPoly_root_indep`: independence of the chosen root `v₀`.
-/

open Finset Matrix Sym2

namespace SimpleGraph

variable {R : Type*} {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

/-- Finite set of spanning trees of `G` (represented as `(card V - 1)`-subsets of `Sym2 V`
contained in `G.edgeSet` whose induced graph is a tree). -/
noncomputable def spanningTrees :
    Finset {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}} :=
  letI := Classical.dec
  Finset.univ.filter fun S =>
    ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree

omit [DecidableRel G.Adj] in
theorem mem_spanningTrees_iff
    {T : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}}} :
    T ∈ G.spanningTrees v₀ ↔ ↑T.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑T.1 : Set (Sym2 V))).IsTree := by
  classical
  simp [spanningTrees]

/-- Weighted reduced Laplacian `N₀ * diagonal c * N₀ᵀ` (conductance `c e` on edge `e`). -/
def weightedReducedLapMatrix [CommRing R] (c : Sym2 V → R) :
    Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} R :=
  G.reducedIncMatrix R v₀ * (Matrix.diagonal c * (G.reducedIncMatrix R v₀)ᵀ)

/-- At unit conductances `c = 1`, the weighted reduced Laplacian equals `reducedLapMatrix`. -/
theorem weightedReducedLapMatrix_one [CommRing R] :
    G.weightedReducedLapMatrix v₀ (fun _ => (1 : R)) = G.reducedLapMatrix R v₀ := by
  simp [weightedReducedLapMatrix, reducedLapMatrix_eq_mul_transpose]

/-- Explicit entry formula for `weightedReducedLapMatrix`: diagonal is sum of incident
conductances, off-diagonal `(u, w)` is `-c s(u, w)` if adjacent and `0` otherwise. -/
theorem weightedReducedLapMatrix_apply [CommRing R] (c : Sym2 V → R)
    (u w : {v : V // v ≠ v₀}) :
    G.weightedReducedLapMatrix v₀ c u w =
      if u = w then
        ∑ e ∈ G.incidenceFinset u.val, c e
      else
        if G.Adj u.val w.val then -c s(u.val, w.val) else 0 := by
  classical
  have hsum :
      G.weightedReducedLapMatrix v₀ c u w =
        ∑ e : Sym2 V,
          G.orientedIncMatrix R u.val e * (c e * G.orientedIncMatrix R w.val e) := by
    simp only [weightedReducedLapMatrix, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, reducedIncMatrix, Matrix.submatrix_apply, id_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he'; simp [he'.symm]
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hsum]
  by_cases huw : u = w
  · subst huw
    rw [ite_eq_left rfl]
    calc ∑ e : Sym2 V,
          G.orientedIncMatrix R u.val e * (c e * G.orientedIncMatrix R u.val e)
        = ∑ e : Sym2 V, c e * G.incMatrix R u.val e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_left_comm, G.orientedIncMatrix_mul_self]
      _ = ∑ e ∈ G.incidenceFinset u.val, c e := by
          rw [← Finset.sum_subset (Finset.subset_univ (G.incidenceFinset u.val))]
          · refine Finset.sum_congr rfl fun e he => ?_
            rw [incMatrix_apply', ite_eq_left (mem_incidenceFinset.mp he), mul_one]
          · intro e _ he
            rw [incMatrix_apply', ite_eq_right (fun h => he (mem_incidenceFinset.mpr h)), mul_zero]
  · rw [ite_eq_right huw]
    have hval_ne : u.val ≠ w.val := fun h => huw (Subtype.ext h)
    by_cases hadj : G.Adj u.val w.val
    · rw [ite_eq_left hadj]
      rw [Finset.sum_eq_single s(u.val, w.val)]
      · rw [mul_left_comm, G.orientedIncMatrix_apply_mul_apply_of_adj hadj]; ring
      · intro e _ he
        rw [mul_left_comm, G.orientedIncMatrix_apply_mul_apply_of_ne hval_ne he, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hadj]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases eq_or_ne e s(u.val, w.val) with rfl | he
      · rw [G.orientedIncMatrix_of_notMem_incidenceSet
          (fun hm => hadj (G.mk'_mem_incidenceSet_left_iff.1 hm)), zero_mul]
      · rw [mul_left_comm, G.orientedIncMatrix_apply_mul_apply_of_ne hval_ne he, mul_zero]

/-- **Weighted Matrix-Tree Theorem** (Kirchhoff, 1847): over any integral domain `R`,
`det (weightedReducedLapMatrix v₀ c) = ∑ T ∈ spanningTrees G v₀, ∏ e ∈ T, c e`. -/
theorem det_weightedReducedLapMatrix_eq_sum_spanningTrees
    [CommRing R] [IsDomain R] (c : Sym2 V → R) :
    (G.weightedReducedLapMatrix v₀ c).det
      = ∑ T ∈ G.spanningTrees v₀, ∏ e ∈ T.1, c e := by
  classical
  rw [weightedReducedLapMatrix, Matrix.det_mul_cauchyBinet]
  have hterm : ∀ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
      ((G.reducedIncMatrix R v₀).submatrix
        (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det *
      ((Matrix.diagonal c * (G.reducedIncMatrix R v₀)ᵀ).submatrix
        (S.1.orderEmbOfFin S.2) (Fintype.equivFin {v : V // v ≠ v₀}).symm).det
      = if ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree
          then ∏ e ∈ S.1, c e else 0 := by
    intro S
    have hsub_eq :
        (Matrix.diagonal c * (G.reducedIncMatrix R v₀)ᵀ).submatrix
          (S.1.orderEmbOfFin S.2) (Fintype.equivFin {v : V // v ≠ v₀}).symm =
        Matrix.diagonal (fun i => c (S.1.orderEmbOfFin S.2 i)) *
          ((G.reducedIncMatrix R v₀).submatrix
            (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2))ᵀ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply]
    rw [hsub_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    have hprod : ∏ i : Fin (Fintype.card {v : V // v ≠ v₀}), c (S.1.orderEmbOfFin S.2 i)
        = ∏ e ∈ S.1, c e := by
      have hmap : S.1 = Finset.univ.image (S.1.orderEmbOfFin S.2) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro he
          have hr : e ∈ Set.range (S.1.orderEmbOfFin S.2) := by
            rw [S.1.range_orderEmbOfFin S.2]; exact he
          exact hr
        · rintro ⟨i, hi⟩
          exact hi ▸ S.1.orderEmbOfFin_mem S.2 i
      conv_rhs => rw [hmap]
      rw [Finset.prod_image (fun i _ j _ h => (S.1.orderEmbOfFin S.2).injective h)]
    rw [hprod]
    have hsq := G.sq_det_minor_eq_ite R v₀ S.1 S.2
    have hmul :
        ((G.reducedIncMatrix R v₀).submatrix
          (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det *
        ((∏ e ∈ S.1, c e) *
          ((G.reducedIncMatrix R v₀).submatrix
            (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det)
        = ((G.reducedIncMatrix R v₀).submatrix
            (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2 *
          ∏ e ∈ S.1, c e := by ring
    rw [hmul, hsq]
    by_cases h1 : ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree
    · have h2 : ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).Connected :=
        ⟨h1.1, h1.2.connected⟩
      rw [ite_eq_left h2, ite_eq_left h1, one_mul]
    · have h2 : ¬ (↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).Connected) :=
        fun h => h1 ⟨h.1, (G.connected_fromEdgeSet_iff_isTree v₀ S.1 S.2 h.1).mp h.2⟩
      rw [ite_eq_right h2, ite_eq_right h1, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}} =>
      ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree) = G.spanningTrees v₀ := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_spanningTrees_iff]
  rw [hfilt]

/-- First Symanzik polynomial `Ψ_G(x) = ∑_{T ∈ spanningTrees} ∏_{e ∈ E(G) \ T} x_e`
(complement convention, matching `paper.tex` Section 2). -/
noncomputable def symanzikPoly [CommSemiring R] (x : Sym2 V → R) : R :=
  letI := Classical.dec
  ∑ T ∈ G.spanningTrees v₀, ∏ e ∈ G.edgeFinset \ T.1, x e

omit [DecidableRel G.Adj] in
/-- Unfolding lemma for `symanzikPoly` independent of `DecidableRel` instance. -/
theorem symanzikPoly_eq_sum [CommSemiring R] [DecidableRel G.Adj] (x : Sym2 V → R) :
    G.symanzikPoly v₀ x =
      ∑ T ∈ G.spanningTrees v₀, ∏ e ∈ G.edgeFinset \ T.1, x e := by
  classical
  unfold symanzikPoly
  refine Finset.sum_congr rfl fun T _ => ?_
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext e; simp [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]

/-- **Symanzik–Kirchhoff identity** (`paper.tex` Section 2.2, one-root case):
`(∏ e ∈ G.edgeFinset, x e) * det Q_{v₀}(x⁻¹) = Ψ_G(x)` whenever all edge variables are nonzero. -/
theorem symanzikPoly_eq_prod_mul_det {K : Type*} [Field K]
    (x : Sym2 V → K) (hx : ∀ e ∈ G.edgeFinset, x e ≠ 0) :
    (∏ e ∈ G.edgeFinset, x e) * (G.weightedReducedLapMatrix v₀ (fun e => (x e)⁻¹)).det
      = G.symanzikPoly v₀ x := by
  classical
  rw [G.det_weightedReducedLapMatrix_eq_sum_spanningTrees v₀ (fun e => (x e)⁻¹),
    Finset.mul_sum, G.symanzikPoly_eq_sum v₀ x]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hsub : T.1 ⊆ G.edgeFinset := by
    have hmem := ((G.mem_spanningTrees_iff v₀).mp hT).1
    intro e he
    exact G.mem_edgeFinset.mpr (hmem he)
  rw [← Finset.prod_sdiff hsub]
  have hcancel : (∏ e ∈ T.1, x e) * (∏ e ∈ T.1, (x e)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e he => mul_inv_cancel₀ (hx e (hsub he))
  calc (∏ e ∈ G.edgeFinset \ T.1, x e) * (∏ e ∈ T.1, x e) * (∏ e ∈ T.1, (x e)⁻¹)
      = (∏ e ∈ G.edgeFinset \ T.1, x e) * ((∏ e ∈ T.1, x e) * (∏ e ∈ T.1, (x e)⁻¹)) := by ring
    _ = ∏ e ∈ G.edgeFinset \ T.1, x e := by rw [hcancel, mul_one]

/-- Strict positivity of `Ψ_G(x)` whenever `G` has at least one spanning tree and `x e > 0`. -/
theorem symanzikPoly_pos [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (hne : (G.spanningTrees v₀).Nonempty)
    (x : Sym2 V → R) (hx : ∀ e ∈ G.edgeFinset, 0 < x e) :
    0 < G.symanzikPoly v₀ x := by
  rw [G.symanzikPoly_eq_sum v₀ x]
  refine Finset.sum_pos (fun T _ => ?_) hne
  exact Finset.prod_pos fun e he => hx e (Finset.mem_sdiff.mp he).1

/-- Homogeneity of `Ψ_G(x)` of degree `h(G) = |E(G)| - (|V(G)| - 1)`. -/
theorem symanzikPoly_homog [CommSemiring R] (t : R) (x : Sym2 V → R) :
    G.symanzikPoly v₀ (fun e => t * x e) =
      t ^ (G.edgeFinset.card - Fintype.card {v : V // v ≠ v₀}) * G.symanzikPoly v₀ x := by
  rw [G.symanzikPoly_eq_sum v₀ _, G.symanzikPoly_eq_sum v₀ x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hsub : T.1 ⊆ G.edgeFinset := by
    have hmem := ((G.mem_spanningTrees_iff v₀).mp hT).1
    intro e he; exact G.mem_edgeFinset.mpr (hmem he)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_sdiff_of_subset hsub, T.2]

/-- `symanzikPoly` is bounded below by each single spanning tree monomial on nonnegative resistances. -/
theorem monomial_le_symanzikPoly [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (x : Sym2 V → R) (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e)
    (T : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}})
    (hT : T ∈ G.spanningTrees v₀) :
    ∏ e ∈ G.edgeFinset \ T.1, x e ≤ G.symanzikPoly v₀ x := by
  rw [G.symanzikPoly_eq_sum v₀ x]
  refine Finset.single_le_sum (f := fun T' => ∏ e ∈ G.edgeFinset \ T'.1, x e) (fun T' _ => ?_) hT
  exact Finset.prod_nonneg fun e he => hx e (Finset.mem_sdiff.mp he).1

omit [DecidableRel G.Adj] in
/-- `symanzikPoly` is independent of the choice of root vertex `v₀`. -/
theorem symanzikPoly_root_indep [CommSemiring R] (v₁ : V) (x : Sym2 V → R) :
    G.symanzikPoly v₀ x = G.symanzikPoly v₁ x := by
  classical
  have hcard : Fintype.card {v : V // v ≠ v₀} = Fintype.card {v : V // v ≠ v₁} := by
    have h0 := card_ne_root_add_one v₀
    have h1 := card_ne_root_add_one v₁
    omega
  unfold symanzikPoly
  refine Finset.sum_bij (fun T _ => ⟨T.1, T.2.trans hcard⟩) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_spanningTrees_iff] at hT ⊢
    exact hT
  · intro T₁ _ T₂ _ he
    exact Subtype.ext (congrArg (fun S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₁}} => S.1) he)
  · intro T hT
    refine ⟨⟨T.1, T.2.trans hcard.symm⟩, ?_, Subtype.ext rfl⟩
    rw [mem_spanningTrees_iff] at hT ⊢
    exact hT
  · intro _ _; rfl

end SimpleGraph
