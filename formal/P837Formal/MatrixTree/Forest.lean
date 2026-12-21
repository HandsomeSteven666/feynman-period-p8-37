import P837Formal.MatrixTree.Weighted
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Rooted-Forest Matrix-Tree Theorem and Harmonic Voltages (`paper.tex` Section 2.2)

Generalizes `P837Formal.MatrixTree.Weighted` from a single root `v₀` to any nonempty root set
`R : Finset V`, and proves:

* `SimpleGraph.det_weightedForestLapMatrix_eq_sum_rootedForests`:
  `det (N_R * diagonal c * N_Rᵀ) = ∑ F ∈ rootedForests G R, ∏ e ∈ F, c e`.
* `SimpleGraph.forestPoly_eq_prod_mul_det`:
  `(∏ e ∈ E, x e) * det Q_R(x⁻¹) = forestPoly G R x`.
* `SimpleGraph.weightedForestLapMatrix_posDef`:
  positive definiteness of `Q_R` when `G` is connected, `R` is nonempty, and all `c e > 0`.
* `SimpleGraph.harmonic_voltage_eq_twoForest` (`eq:voltage`):
  for two distinct roots `a, b` at potentials `0, 1`, the unique harmonic potential `V` satisfies
  `fs_{a,b}(G) * V_v = ∑_{F : v ~ b} ∏_{e ∉ F} x_e`.
-/

open Finset Matrix Sym2

namespace SimpleGraph

variable {k : Type*} {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (R : Finset V)

/-- Predicate: `S` is a spanning forest of `G` with every vertex reaching a unique root in `R`
(equivalently, `|R|` tree components, each containing one root of `R`). -/
def IsRootedForest (S : Finset (Sym2 V)) : Prop :=
  let H := fromEdgeSet (↑S : Set (Sym2 V))
  ↑S ⊆ G.edgeSet ∧
  (∀ v : V, ∃ r ∈ R, H.Reachable v r) ∧
  (∀ r₁ ∈ R, ∀ r₂ ∈ R, H.Reachable r₁ r₂ → r₁ = r₂)

/-- The finite set of rooted spanning forests of `G` with root set `R`. -/
noncomputable def rootedForests :
    Finset {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ∉ R}} :=
  letI := Classical.dec
  Finset.univ.filter fun S => G.IsRootedForest R S.1

/-- Reduced oriented incidence matrix obtained by deleting all rows in `R`. -/
def reducedIncMatrixSet (k : Type*) [Zero k] [One k] [Neg k] :
    Matrix {v : V // v ∉ R} (Sym2 V) k :=
  (G.orientedIncMatrix k).submatrix Subtype.val id

/-- Weighted forest Laplacian `Q_R = N_R * diagonal c * N_Rᵀ`. -/
def weightedForestLapMatrix [CommRing k] (c : Sym2 V → k) :
    Matrix {v : V // v ∉ R} {v : V // v ∉ R} k :=
  G.reducedIncMatrixSet R k * (Matrix.diagonal c * (G.reducedIncMatrixSet R k)ᵀ)

/-- Explicit entry formula for `weightedForestLapMatrix`. -/
theorem weightedForestLapMatrix_apply [CommRing k] (c : Sym2 V → k)
    (u w : {v : V // v ∉ R}) :
    G.weightedForestLapMatrix R c u w =
      if u = w then
        ∑ e ∈ G.incidenceFinset u.val, c e
      else
        if G.Adj u.val w.val then -c s(u.val, w.val) else 0 := by
  classical
  have hsum :
      G.weightedForestLapMatrix R c u w =
        ∑ e : Sym2 V,
          G.orientedIncMatrix k u.val e * (c e * G.orientedIncMatrix k w.val e) := by
    simp only [weightedForestLapMatrix, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, reducedIncMatrixSet, Matrix.submatrix_apply, id_eq]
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
          G.orientedIncMatrix k u.val e * (c e * G.orientedIncMatrix k u.val e)
        = ∑ e : Sym2 V, c e * G.incMatrix k u.val e := by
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

/-- If `S` contains a non-edge, the forest incidence minor has a zero column. -/
private theorem det_forest_minor_eq_zero_of_not_subset [CommRing k]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v : V // v ∉ R})
    (hx : ¬ ↑S ⊆ G.edgeSet) :
    ((G.reducedIncMatrixSet R k).submatrix
      (Fintype.equivFin {v : V // v ∉ R}).symm (S.orderEmbOfFin hS)).det = 0 := by
  obtain ⟨x, hxS, hxE⟩ := Set.not_subset.1 hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, S.orderEmbOfFin hS j₀ = x := by
    have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := (S.range_orderEmbOfFin hS).symm ▸ hxS
    exact hx'
  refine det_eq_zero_of_column_eq_zero j₀ fun i => ?_
  rw [submatrix_apply, hj₀, reducedIncMatrixSet, submatrix_apply]
  exact G.orientedIncMatrix_of_notMem_incidenceSet fun hmem =>
    hxE (G.incidenceSet_subset _ hmem)

/-- If some vertex cannot reach any root in `R`, the rows of its component sum to zero. -/
private theorem det_forest_minor_eq_zero_of_unreached [CommRing k] [IsDomain k]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v : V // v ∉ R})
    (hsub : ↑S ⊆ G.edgeSet)
    (hun : ∃ u₀ : V, ∀ r ∈ R, ¬ (fromEdgeSet (↑S : Set (Sym2 V))).Reachable u₀ r) :
    ((G.reducedIncMatrixSet R k).submatrix
      (Fintype.equivFin {v : V // v ∉ R}).symm (S.orderEmbOfFin hS)).det = 0 := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V))
  obtain ⟨u₀, hu₀⟩ := hun
  have hu₀R : u₀ ∉ R := fun h => hu₀ u₀ h (Reachable.refl u₀)
  set wt : V → k := fun v => if H.Reachable v u₀ then 1 else 0
  have hwt_R : ∀ r ∈ R, wt r = 0 := fun r hr => ite_eq_right fun h => hu₀ r hr h.symm
  have hcol : ∀ x ∈ S, ∑ v, wt v * G.orientedIncMatrix k v x = 0 := by
    intro x hxS
    induction x with | _ a b =>
    have hGadj : G.Adj a b := G.mem_edgeSet.1 (hsub hxS)
    have hHadj : H.Adj a b := by
      rw [show H = fromEdgeSet _ from rfl, fromEdgeSet_adj]; exact ⟨hxS, hGadj.ne⟩
    have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({a, b} : Finset V) →
        wt v * G.orientedIncMatrix k v s(a, b) = 0 := by
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [G.orientedIncMatrix_of_notMem_incidenceSet, mul_zero]
      intro hmem
      rcases (Sym2.mem_iff).1 hmem.2 with rfl | rfl
      · exact hv.1 rfl
      · exact hv.2 rfl
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) hsupp,
      Finset.sum_pair hGadj.ne]
    have hreach : wt a = wt b := by
      simp only [wt]
      by_cases h : H.Reachable a u₀
      · rw [ite_eq_left h, ite_eq_left (hHadj.symm.reachable.trans h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hHadj.reachable.trans h')]
    rw [hreach, ← mul_add, orientedIncMatrix_apply_add_apply_of_adj _ hGadj, mul_zero]
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  set e := Fintype.equivFin {v : V // v ∉ R}
  refine ⟨fun i => wt ↑(e.symm i), ?_, ?_⟩
  · intro hzero
    have h1 : wt ↑(e.symm (e ⟨u₀, hu₀R⟩)) = (0 : k) := congrFun hzero (e ⟨u₀, hu₀R⟩)
    rw [Equiv.symm_apply_apply] at h1
    have : wt u₀ = 1 := ite_eq_left (Reachable.refl u₀)
    rw [this] at h1
    exact one_ne_zero h1
  · funext j
    have hxS : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
    have hsum := hcol _ hxS
    rw [Matrix.vecMul, Pi.zero_apply]
    simp only [dotProduct, submatrix_apply, reducedIncMatrixSet]
    calc ∑ i, wt ↑(e.symm i) * G.orientedIncMatrix k ↑(e.symm i) (S.orderEmbOfFin hS j)
        = ∑ u : {v : V // v ∉ R}, wt ↑u * G.orientedIncMatrix k ↑u (S.orderEmbOfFin hS j) :=
          Fintype.sum_equiv e.symm _ _ fun _ => rfl
      _ = ∑ v ∈ Finset.univ.filter (· ∉ R),
            wt v * G.orientedIncMatrix k v (S.orderEmbOfFin hS j) := by
          exact (Finset.sum_subtype (Finset.univ.filter (· ∉ R))
            (fun x => by simp)
            (fun v => wt v * G.orientedIncMatrix k v (S.orderEmbOfFin hS j))).symm
      _ = ∑ v : V, wt v * G.orientedIncMatrix k v (S.orderEmbOfFin hS j) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
          have hvR : v ∈ R := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv; exact hv
          rw [hwt_R v hvR, zero_mul]
      _ = 0 := hsum

/-- If `H = fromEdgeSet S` contains a cycle, the oriented cycle flow is a nonzero right-kernel
vector of the reduced incidence minor, so `det = 0`. -/
private theorem det_forest_minor_eq_zero_of_cycle [CommRing k] [IsDomain k]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v : V // v ∉ R})
    (hsub : ↑S ⊆ G.edgeSet) (hcyc : ¬ (fromEdgeSet (↑S : Set (Sym2 V))).IsAcyclic) :
    ((G.reducedIncMatrixSet R k).submatrix
      (Fintype.equivFin {v : V // v ∉ R}).symm (S.orderEmbOfFin hS)).det = 0 := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V))
  unfold IsAcyclic at hcyc
  push Not at hcyc
  obtain ⟨v₀, p, hp⟩ := hcyc
  let stepSign (a b : V) : k := if a < b then -1 else 1
  let edgeFlow (e : Sym2 V) : k :=
    ∑ i : Fin p.length,
      if s(p.getVert i.val, p.getVert (i.val + 1)) = e then
        stepSign (p.getVert i.val) (p.getVert (i.val + 1))
      else 0
  have hstep_mem : ∀ i : Fin p.length, s(p.getVert i.val, p.getVert (i.val + 1)) ∈ S := by
    intro i
    have hadj : H.Adj (p.getVert i.val) (p.getVert (i.val + 1)) := p.adj_getVert_succ i.isLt
    change (fromEdgeSet (↑S : Set (Sym2 V))).Adj _ _ at hadj
    rw [fromEdgeSet_adj] at hadj
    exact Finset.mem_coe.mp hadj.1
  have hstep_eq_get : ∀ i : Fin p.length,
      s(p.getVert i.val, p.getVert (i.val + 1)) = p.edges[i.val]'(by rw [Walk.length_edges]; exact i.isLt) := by
    intro i
    exact (Walk.getElem_edges (p := p) (i := i.val) (by rw [Walk.length_edges]; exact i.isLt)).symm
  have hflow_nonzero : ∃ e ∈ S, edgeFlow e ≠ 0 := by
    have hlen : 0 < p.length := by
      have := hp.three_le_length; omega
    let i0 : Fin p.length := ⟨0, hlen⟩
    let e0 := s(p.getVert 0, p.getVert 1)
    refine ⟨e0, hstep_mem i0, ?_⟩
    have hsum : edgeFlow e0 = stepSign (p.getVert 0) (p.getVert 1) := by
      unfold edgeFlow
      rw [Finset.sum_eq_single i0]
      · simp [e0, i0]
      · intro i _ hi
        have hne : s(p.getVert i.val, p.getVert (i.val + 1)) ≠ e0 := by
          intro heq
          have hlt_i : i.val < p.edges.length := by rw [Walk.length_edges]; exact i.isLt
          have hlt_0 : 0 < p.edges.length := by rw [Walk.length_edges]; exact hlen
          have he0 : e0 = p.edges[0]'hlt_0 := hstep_eq_get i0
          rw [hstep_eq_get i, he0] at heq
          have hinj := List.nodup_iff_injective_getElem.mp hp.edges_nodup
            (a₁ := ⟨i.val, hlt_i⟩) (a₂ := ⟨0, hlt_0⟩) heq
          exact hi (Fin.ext (by simpa [i0] using congrArg Fin.val hinj))
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum]
    unfold stepSign
    split_ifs <;> simp
  have hdiv : ∀ v : V, ∑ e ∈ S, G.orientedIncMatrix k v e * edgeFlow e = 0 := by
    intro v
    simp only [edgeFlow, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin p.length,
        ∑ e ∈ S, G.orientedIncMatrix k v e *
          (if s(p.getVert i.val, p.getVert (i.val + 1)) = e then
            stepSign (p.getVert i.val) (p.getVert (i.val + 1)) else 0) =
        (if v = p.getVert i.val then (1 : k) else 0) -
          (if v = p.getVert (i.val + 1) then (1 : k) else 0) := by
      intro i
      let a := p.getVert i.val
      let b := p.getVert (i.val + 1)
      have hmem : s(a, b) ∈ S := hstep_mem i
      have hGadj : G.Adj a b := G.mem_edgeSet.mp (hsub hmem)
      rw [Finset.sum_eq_single s(a, b)]
      · rw [ite_eq_left rfl]
        simp only [stepSign, orientedIncMatrix_apply]
        by_cases hva : v = a
        · rw [hva]
          have hinc : s(a, b) ∈ G.incidenceSet a := G.mk'_mem_incidenceSet_left_iff.2 hGadj
          rw [ite_eq_left hinc, sup_mk]
          rcases lt_or_gt_of_ne hGadj.ne with hlt | hgt
          · have hs : a ⊔ b = b := sup_eq_right.2 hlt.le
            rw [ite_eq_right (fun h => hlt.ne (h.trans hs)), ite_eq_left hlt,
                ite_eq_left rfl, ite_eq_right hGadj.ne]; ring
          · have hs : a ⊔ b = a := sup_eq_left.2 hgt.le
            rw [ite_eq_left hs.symm, ite_eq_right (not_lt.mpr hgt.le),
                ite_eq_left rfl, ite_eq_right hGadj.ne]; ring
        · by_cases hvb : v = b
          · rw [hvb]
            have hinc : s(a, b) ∈ G.incidenceSet b := G.mk'_mem_incidenceSet_right_iff.2 hGadj
            rw [ite_eq_left hinc, sup_mk]
            rcases lt_or_gt_of_ne hGadj.ne with hlt | hgt
            · have hs : a ⊔ b = b := sup_eq_right.2 hlt.le
              rw [ite_eq_left hs.symm, ite_eq_left hlt,
                  ite_eq_right hGadj.ne.symm, ite_eq_left rfl]; ring
            · have hs : a ⊔ b = a := sup_eq_left.2 hgt.le
              rw [ite_eq_right (fun h => hgt.ne (h.trans hs)), ite_eq_right (not_lt.mpr hgt.le),
                  ite_eq_right hGadj.ne.symm, ite_eq_left rfl]; ring
          · have hnot : s(a, b) ∉ G.incidenceSet v := fun hinc => by
              rcases Sym2.mem_iff.mp hinc.2 with rfl | rfl
              · exact hva rfl
              · exact hvb rfl
            rw [ite_eq_right hnot, zero_mul, ite_eq_right hva, ite_eq_right hvb, sub_self]
      · intro e _ he; rw [ite_eq_right he.symm, mul_zero]
      · intro h; exact absurd hmem h
    simp_rw [hinner]
    let f : ℕ → k := fun t => if v = p.getVert t then 1 else 0
    have htel : ∀ n : ℕ, ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have := htel p.length
    rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i + 1))]
    rw [this]
    simp only [f, Walk.getVert_zero, Walk.getVert_length, sub_self]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => edgeFlow (S.orderEmbOfFin hS j), ?_, ?_⟩
  · obtain ⟨e0, he0S, he0ne⟩ := hflow_nonzero
    obtain ⟨j0, hj0⟩ : ∃ j0, S.orderEmbOfFin hS j0 = e0 := by
      have hr : e0 ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [S.range_orderEmbOfFin hS]; exact he0S
      exact hr
    intro hzero
    have := congrFun hzero j0
    rw [hj0] at this
    exact he0ne this
  · funext i
    rw [Matrix.mulVec, Pi.zero_apply]
    simp only [dotProduct, submatrix_apply, reducedIncMatrixSet]
    have hmap : S = Finset.univ.image (S.orderEmbOfFin hS) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro he
        have hr : e ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [S.range_orderEmbOfFin hS]; exact he
        exact hr
      · rintro ⟨j, hj⟩; exact hj ▸ S.orderEmbOfFin_mem hS j
    have := hdiv ((Fintype.equivFin {v : V // v ∉ R}).symm i).val
    rw [hmap, Finset.sum_image (fun a _ b _ h => (S.orderEmbOfFin hS).injective h)] at this
    exact this

/-- If `S` is a rooted spanning forest with root set `R`, the squared minor is `1`. -/
private theorem sq_det_forest_minor_eq_one_of_isRootedForest [CommRing k]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v : V // v ∉ R})
    (hf : G.IsRootedForest R S) :
    ((G.reducedIncMatrixSet R k).submatrix
      (Fintype.equivFin {v : V // v ∉ R}).symm (S.orderEmbOfFin hS)).det ^ 2 = 1 := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V))
  have ⟨hsub, hreach, huniq⟩ := hf
  -- Unique root for each vertex
  let rootOf (v : V) : V := (hreach v).choose
  have hroot_mem (v : V) : rootOf v ∈ R := (hreach v).choose_spec.1
  have hroot_reach (v : V) : H.Reachable v (rootOf v) := (hreach v).choose_spec.2
  have hroot_eq {v w : V} (hr : H.Reachable v w) : rootOf v = rootOf w :=
    huniq _ (hroot_mem v) _ (hroot_mem w) ((hroot_reach v).symm.trans (hr.trans (hroot_reach w)))
  -- For each non-root vertex, pick a neighbor strictly closer to its root
  have hex_parent : ∀ u : {v : V // v ∉ R},
      ∃ w : V, H.Adj u.val w ∧ rootOf w = rootOf u.val ∧
        H.dist w (rootOf u.val) + 1 = H.dist u.val (rootOf u.val) := by
    intro u
    have hne : u.val ≠ rootOf u.val := fun he => u.property (he ▸ hroot_mem u.val)
    obtain ⟨p, hp⟩ := (hroot_reach u.val).exists_walk_length_eq_dist
    have hex_step : ∃ w : V, H.Adj u.val w ∧ H.dist w (rootOf u.val) + 1 = H.dist u.val (rootOf u.val) := by
      have step : ∀ {x y : V} (q : H.Walk x y), x ≠ y → q.length = H.dist x y →
          ∃ w : V, H.Adj x w ∧ H.dist w y + 1 = H.dist x y := by
        intro x y q hxy hq
        cases q with
        | nil => exact absurd rfl hxy
        | @cons _ w _ hadj q' =>
          refine ⟨w, hadj, le_antisymm ?_ ?_⟩
          · have h1 : H.dist w y ≤ q'.length := dist_le q'
            have h2 : q'.length + 1 = H.dist x y := by simpa using hq
            omega
          · obtain ⟨r', hr'⟩ := q'.reachable.exists_walk_length_eq_dist
            have := dist_le (Walk.cons hadj r')
            simpa [hr'] using this
      exact step p hne hp
    obtain ⟨w, hadj, hdist⟩ := hex_step
    exact ⟨w, hadj, (hroot_eq hadj.reachable).symm, hdist⟩
  let parent (u : {v : V // v ∉ R}) : V := (hex_parent u).choose
  have hpar_adj (u) : H.Adj u.val (parent u) := (hex_parent u).choose_spec.1
  have hpar_root (u) : rootOf (parent u) = rootOf u.val := (hex_parent u).choose_spec.2.1
  have hpar_dist (u) : H.dist (parent u) (rootOf u.val) + 1 = H.dist u.val (rootOf u.val) :=
    (hex_parent u).choose_spec.2.2
  let parentEdge (u : {v : V // v ∉ R}) : Sym2 V := s(u.val, parent u)
  have hpe_mem (u) : parentEdge u ∈ S := by
    have ha := hpar_adj u
    rw [show H = fromEdgeSet _ from rfl, fromEdgeSet_adj] at ha
    exact Finset.mem_coe.mp ha.1
  have hpe_inc (u) : parentEdge u ∈ G.incidenceSet u.val :=
    ⟨hsub (hpe_mem u), Sym2.mem_mk_left _ _⟩
  have hpe_inj : Function.Injective parentEdge := by
    intro u u' h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have hr : rootOf u.val = rootOf u'.val :=
        (hpar_root u).symm.trans (congrArg rootOf h2)
      have d1 := hpar_dist u
      have d2 := hpar_dist u'
      rw [h2, hr] at d1
      rw [← h1] at d2
      omega
  set m := Fintype.card {v : V // v ∉ R}
  set e := Fintype.equivFin {v : V // v ∉ R}
  set M := (G.reducedIncMatrixSet R k).submatrix e.symm (S.orderEmbOfFin hS)
  set key : {v : V // v ∉ R} → ℕ ×ₗ V := fun u => toLex (H.dist u.val (rootOf u.val), u.val)
  have hkey_inj : Function.Injective key := fun u u' h => Subtype.ext (congrArg (Prod.snd ∘ ofLex) h)
  have hentry : ∀ u w : {v : V // v ∉ R},
      G.orientedIncMatrix k u.val (parentEdge w) ≠ 0 → u = w ∨ key u < key w := by
    intro u w hne
    have hmem : u.val ∈ parentEdge w := by
      by_contra hm
      exact hne (G.orientedIncMatrix_of_notMem_incidenceSet fun hi => hm hi.2)
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · right
      refine Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
      rw [h2, hpar_root w]
      have := hpar_dist w
      omega
  have hdiag : ∀ u : {v : V // v ∉ R},
      G.orientedIncMatrix k u.val (parentEdge u) ^ 2 = 1 := by
    intro u
    rw [sq, G.orientedIncMatrix_mul_self, G.incMatrix_of_mem_incidenceSet (hpe_inc u)]
  have hbij : Function.Bijective
      (fun u : {v : V // v ∉ R} => (⟨parentEdge u, hpe_mem u⟩ : {x // x ∈ S})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => hpe_inj (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hS]
  set ce : {v : V // v ∉ R} ≃ Fin m :=
    (Equiv.ofBijective _ hbij).trans (S.orderIsoOfFin hS).toEquiv.symm
  have hce_apply : ∀ u, S.orderEmbOfFin hS (ce u) = parentEdge u := by
    intro u
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [ce]
  set T : Matrix {v : V // v ∉ R} {v : V // v ∉ R} k :=
    Matrix.of fun u w => G.orientedIncMatrix k u.val (parentEdge w)
  have hTM : T = M.submatrix e ce := by
    ext u w
    simp [T, M, Matrix.of_apply, submatrix_apply, Equiv.symm_apply_apply,
      reducedIncMatrixSet, hce_apply]
  have hdet_sq : T.det ^ 2 = M.det ^ 2 := by
    have hsplit : T = (M.submatrix e e).submatrix id ⇑(ce.trans e.symm) := by
      rw [hTM]; ext u w
      simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hsplit, det_permute', Matrix.det_submatrix_equiv_self, mul_pow]
    have hsgn : ((Equiv.Perm.sign (ce.trans e.symm) : ℤ) : k) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    rw [hsgn, one_mul]
  have hkeycard : (Finset.univ.image key).card = m := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  have hbij2 : Function.Bijective
      (fun u : {v : V // v ∉ R} =>
        (⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩ :
          {x // x ∈ Finset.univ.image key})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => hkey_inj (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hkeycard]
  set σ : Fin m ≃ {v : V // v ∉ R} :=
    ((Finset.univ.image key).orderIsoOfFin hkeycard).toEquiv.trans
      (Equiv.ofBijective _ hbij2).symm
  have hσ_key : ∀ i, key (σ i) = (Finset.univ.image key).orderEmbOfFin hkeycard i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact Subtype.ext_iff.1 ((Equiv.ofBijective _ hbij2).apply_symm_apply _)
  have hσ_mono : StrictMono fun i => key (σ i) := by
    intro i j hij
    change key (σ i) < key (σ j)
    rw [hσ_key, hσ_key]
    exact ((Finset.univ.image key).orderEmbOfFin hkeycard).strictMono hij
  have htri : (T.submatrix σ σ).BlockTriangular id := by
    intro i j hji
    by_contra hne
    rcases hentry (σ i) (σ j) hne with h | h
    · exact absurd (σ.injective h) (fun h' => absurd (h' ▸ hji) (lt_irrefl _))
    · exact absurd (hσ_mono.lt_iff_lt.1 h) (not_lt.2 hji.le)
  have hdet' : (T.submatrix σ σ).det = T.det := Matrix.det_submatrix_equiv_self σ T
  rw [← hdet_sq, ← hdet', Matrix.det_of_isUpperTriangular htri, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [submatrix_apply]
  exact hdiag (σ i)

omit [DecidableRel G.Adj] in
/-- Every acyclic `(|V| - |R|)`-subset where every vertex reaches `R` is a rooted forest:
distinct roots cannot share a component, by the component edge count. -/
private theorem isRootedForest_of_acyclic_reach
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v : V // v ∉ R})
    (hsub : ↑S ⊆ G.edgeSet)
    (hreach : ∀ v : V, ∃ r ∈ R, (fromEdgeSet (↑S : Set (Sym2 V))).Reachable v r)
    (hacyc : (fromEdgeSet (↑S : Set (Sym2 V))).IsAcyclic) :
    G.IsRootedForest R S := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V))
  refine ⟨hsub, hreach, ?_⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  -- Every component contains at least one root of R
  let rootIn (c : H.ConnectedComponent) : V :=
    (hreach c.nonempty_supp.choose).choose
  have hrootIn_mem (c : H.ConnectedComponent) : rootIn c ∈ R :=
    (hreach c.nonempty_supp.choose).choose_spec.1
  have hrootIn_comp (c : H.ConnectedComponent) : H.connectedComponentMk (rootIn c) = c := by
    have h1 := (hreach c.nonempty_supp.choose).choose_spec.2
    have h2 : H.connectedComponentMk c.nonempty_supp.choose = c := c.nonempty_supp.choose_spec
    exact (ConnectedComponent.eq.mpr h1.symm).trans h2
  -- Edge count of an acyclic graph: |E(H)| + |components| = |V|
  have hno_diag : (↑S : Set (Sym2 V)) \ Sym2.diagSet = ↑S :=
    sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e heS hediag =>
      G.not_isDiag_of_mem_edgeSet (hsub heS) hediag)
  have hcard_edge : S.card = Fintype.card H.edgeSet := by
    have h1 : Nat.card H.edgeSet = S.card := by
      rw [show H = fromEdgeSet _ from rfl, edgeSet_fromEdgeSet, hno_diag,
        Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [← h1, Nat.card_eq_fintype_card]
  have hcard_S_add : S.card + R.card = Fintype.card V := by
    have hcomp : Fintype.card {v : V // v ∉ R} = Fintype.card V - R.card := by
      have := Fintype.card_subtype_compl (fun v : V => v ∈ R)
      simp only [Fintype.card_coe] at this
      exact this
    have hle : R.card ≤ Fintype.card V := Finset.card_le_univ R
    omega
  -- Each component induces a tree on its vertex set, so e(c) + 1 = v(c)
  have hsum_comp : Fintype.card H.edgeSet + Fintype.card H.ConnectedComponent = Fintype.card V := by
    let vSet (c : H.ConnectedComponent) : Finset V := Finset.univ.filter (H.connectedComponentMk · = c)
    let eSet (c : H.ConnectedComponent) : Finset (Sym2 V) :=
      S.filter fun e => ∀ v ∈ e, H.connectedComponentMk v = c
    have hsum_v : ∑ c : H.ConnectedComponent, (vSet c).card = Fintype.card V := by
      have hd : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint vSet := by
        intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun v h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hd]
      have : Finset.univ.biUnion vSet = Finset.univ := by ext v; simp [vSet]
      rw [this, Finset.card_univ]
    have hsum_e : ∑ c : H.ConnectedComponent, (eSet c).card = S.card := by
      have hd : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint eSet := by
        intro c₁ _ c₂ _ hne
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        induction e using Sym2.ind with | _ a b =>
        have ha1 := (Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left _ _)
        have ha2 := (Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left _ _)
        exact hne (ha1.symm.trans ha2)
      rw [← Finset.card_biUnion hd]
      have : Finset.univ.biUnion eSet = S := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, eSet, Finset.mem_filter]
        constructor
        · rintro ⟨_, he, _⟩; exact he
        · intro he
          induction e using Sym2.ind with | _ a b =>
          have hGadj : G.Adj a b := G.mem_edgeSet.mp (hsub he)
          have hHadj : H.Adj a b := by
            rw [show H = fromEdgeSet _ from rfl, fromEdgeSet_adj]; exact ⟨he, hGadj.ne⟩
          refine ⟨H.connectedComponentMk a, he, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · rfl
          · exact ConnectedComponent.eq.mpr hHadj.symm.reachable
      rw [this]
    have htree_c : ∀ c : H.ConnectedComponent, (eSet c).card + 1 = (vSet c).card := by
      intro c
      let Hc : SimpleGraph {v : V // v ∈ vSet c} := H.induce (↑(vSet c) : Set V)
      have hne_c : Nonempty {v : V // v ∈ vSet c} := by
        obtain ⟨v, hv⟩ := c.nonempty_supp
        exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
      have hconn_c : Hc.Connected := by
        refine @SimpleGraph.Connected.mk _ _ ?_ hne_c
        intro u w
        have hu : H.connectedComponentMk u.val = c := (Finset.mem_filter.mp u.property).2
        have hw : H.connectedComponentMk w.val = c := (Finset.mem_filter.mp w.property).2
        obtain ⟨p⟩ := ConnectedComponent.eq.mp (hu.trans hw.symm)
        have hp_in : ∀ v ∈ p.support, v ∈ (↑(vSet c) : Set V) := by
          intro v hv
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          exact (ConnectedComponent.eq.mpr (p.takeUntil v hv).reachable.symm).trans hu
        exact ⟨p.induce _ hp_in⟩
      have hacyc_c : Hc.IsAcyclic := fun v p hp =>
        hacyc (p.map (Embedding.induce (G := H) _).toHom) (hp.map (Embedding.induce (G := H) _).injective)
      have htree : Hc.IsTree := ⟨hconn_c, hacyc_c⟩
      have hcard := htree.card_edgeFinset
      have heq_v : Fintype.card {v : V // v ∈ vSet c} = (vSet c).card := Fintype.card_coe _
      have heq_e : Hc.edgeFinset.card = (eSet c).card := by
        rw [← Finset.card_map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩]
        congr 1
        ext e
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_edgeFinset, eSet, Finset.mem_filter]
        constructor
        · rintro ⟨e', he', rfl⟩
          induction e' using Sym2.ind with | _ a b =>
          have hHadj : H.Adj a.val b.val := he'
          have hS : s(a.val, b.val) ∈ S := by
            rw [show H = fromEdgeSet _ from rfl, fromEdgeSet_adj] at hHadj
            exact Finset.mem_coe.mp hHadj.1
          refine ⟨hS, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact (Finset.mem_filter.mp a.property).2
          · exact (Finset.mem_filter.mp b.property).2
        · rintro ⟨heS, hmem⟩
          induction e using Sym2.ind with | _ a b =>
          have ha : a ∈ vSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem a (Sym2.mem_mk_left _ _)⟩
          have hb : b ∈ vSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem b (Sym2.mem_mk_right _ _)⟩
          have hGadj : G.Adj a b := G.mem_edgeSet.mp (hsub heS)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          show H.Adj a b
          rw [show H = fromEdgeSet _ from rfl, fromEdgeSet_adj]
          exact ⟨heS, hGadj.ne⟩
      rw [heq_v, heq_e] at hcard
      exact hcard
    rw [← hcard_edge, ← hsum_e, ← hsum_v]
    calc (∑ c : H.ConnectedComponent, (eSet c).card) + Fintype.card H.ConnectedComponent
        = ∑ c : H.ConnectedComponent, ((eSet c).card + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ c : H.ConnectedComponent, (vSet c).card := Finset.sum_congr rfl fun c _ => htree_c c
  have hcard_comp_eq : Fintype.card H.ConnectedComponent = R.card := by omega
  let f : {r : V // r ∈ R} → H.ConnectedComponent := fun r => H.connectedComponentMk r.val
  have hsurj : Function.Surjective f := fun c => ⟨⟨rootIn c, hrootIn_mem c⟩, hrootIn_comp c⟩
  have hinj : Function.Injective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, ?_⟩ |>.1
    rw [Fintype.card_coe, hcard_comp_eq]
  intro r₁ hr₁ r₂ hr₂ hrr
  have hfeq : f ⟨r₁, hr₁⟩ = f ⟨r₂, hr₂⟩ := ConnectedComponent.eq.mpr hrr
  exact congrArg Subtype.val (hinj hfeq)

open scoped Classical in
/-- **Rooted-forest minor dichotomy.** -/
theorem sq_det_forest_minor_eq_ite [CommRing k] [IsDomain k]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v : V // v ∉ R}) :
    ((G.reducedIncMatrixSet R k).submatrix
      (Fintype.equivFin {v : V // v ∉ R}).symm (S.orderEmbOfFin hS)).det ^ 2
      = if G.IsRootedForest R S then 1 else 0 := by
  by_cases hsub : (↑S : Set (Sym2 V)) ⊆ G.edgeSet
  · by_cases hreach : ∀ v : V, ∃ r ∈ R, (fromEdgeSet (↑S : Set (Sym2 V))).Reachable v r
    · by_cases hacyc : (fromEdgeSet (↑S : Set (Sym2 V))).IsAcyclic
      · have hf := G.isRootedForest_of_acyclic_reach R S hS hsub hreach hacyc
        rw [ite_eq_left hf]
        exact G.sq_det_forest_minor_eq_one_of_isRootedForest R S hS hf
      · have hnot : ¬ G.IsRootedForest R S := by
          intro hf
          have h1 := G.sq_det_forest_minor_eq_one_of_isRootedForest (k := k) R S hS hf
          have h0 := G.det_forest_minor_eq_zero_of_cycle (k := k) R S hS hsub hacyc
          rw [h0] at h1; norm_num at h1
        rw [ite_eq_right hnot, G.det_forest_minor_eq_zero_of_cycle R S hS hsub hacyc]; ring
    · push Not at hreach
      have hnot : ¬ G.IsRootedForest R S := fun hf => by
        obtain ⟨u, hu⟩ := hreach
        obtain ⟨r, hr, hru⟩ := hf.2.1 u
        exact hu r hr hru
      rw [ite_eq_right hnot, G.det_forest_minor_eq_zero_of_unreached R S hS hsub hreach]; ring
  · have hnot : ¬ G.IsRootedForest R S := fun hf => hsub hf.1
    rw [ite_eq_right hnot, G.det_forest_minor_eq_zero_of_not_subset R S hS hsub]; ring

omit [DecidableRel G.Adj] in
theorem mem_rootedForests_iff
    {F : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ∉ R}}} :
    F ∈ G.rootedForests R ↔ G.IsRootedForest R F.1 := by
  classical
  simp [rootedForests]

/-- **Weighted Rooted-Forest Matrix-Tree Theorem** (`paper.tex` Section 2.2). -/
theorem det_weightedForestLapMatrix_eq_sum_rootedForests
    [CommRing k] [IsDomain k] (c : Sym2 V → k) :
    (G.weightedForestLapMatrix R c).det
      = ∑ F ∈ G.rootedForests R, ∏ e ∈ F.1, c e := by
  classical
  rw [weightedForestLapMatrix, Matrix.det_mul_cauchyBinet]
  have hterm : ∀ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ∉ R}},
      ((G.reducedIncMatrixSet R k).submatrix
        (Fintype.equivFin {v : V // v ∉ R}).symm (S.1.orderEmbOfFin S.2)).det *
      ((Matrix.diagonal c * (G.reducedIncMatrixSet R k)ᵀ).submatrix
        (S.1.orderEmbOfFin S.2) (Fintype.equivFin {v : V // v ∉ R}).symm).det
      = if G.IsRootedForest R S.1 then ∏ e ∈ S.1, c e else 0 := by
    intro S
    have hsub_eq :
        (Matrix.diagonal c * (G.reducedIncMatrixSet R k)ᵀ).submatrix
          (S.1.orderEmbOfFin S.2) (Fintype.equivFin {v : V // v ∉ R}).symm =
        Matrix.diagonal (fun i => c (S.1.orderEmbOfFin S.2 i)) *
          ((G.reducedIncMatrixSet R k).submatrix
            (Fintype.equivFin {v : V // v ∉ R}).symm (S.1.orderEmbOfFin S.2))ᵀ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply]
    rw [hsub_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    have hprod : ∏ i : Fin (Fintype.card {v : V // v ∉ R}), c (S.1.orderEmbOfFin S.2 i)
        = ∏ e ∈ S.1, c e := by
      have hmap : S.1 = Finset.univ.image (S.1.orderEmbOfFin S.2) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro he
          have hr : e ∈ Set.range (S.1.orderEmbOfFin S.2) := by
            rw [S.1.range_orderEmbOfFin S.2]; exact he
          exact hr
        · rintro ⟨i, hi⟩; exact hi ▸ S.1.orderEmbOfFin_mem S.2 i
      conv_rhs => rw [hmap]
      rw [Finset.prod_image (fun i _ j _ h => (S.1.orderEmbOfFin S.2).injective h)]
    rw [hprod]
    have hmul :
        ((G.reducedIncMatrixSet R k).submatrix
          (Fintype.equivFin {v : V // v ∉ R}).symm (S.1.orderEmbOfFin S.2)).det *
        ((∏ e ∈ S.1, c e) *
          ((G.reducedIncMatrixSet R k).submatrix
            (Fintype.equivFin {v : V // v ∉ R}).symm (S.1.orderEmbOfFin S.2)).det)
        = ((G.reducedIncMatrixSet R k).submatrix
            (Fintype.equivFin {v : V // v ∉ R}).symm (S.1.orderEmbOfFin S.2)).det ^ 2 *
          ∏ e ∈ S.1, c e := by ring
    rw [hmul, G.sq_det_forest_minor_eq_ite R (k := k) S.1 S.2]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ∉ R}} =>
      G.IsRootedForest R S.1) = G.rootedForests R := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rootedForests_iff]
  rw [hfilt]

/-- Rooted forest polynomial `𝓕_R(G)(x) = ∑_{F ∈ rootedForests G R} ∏_{e ∈ E(G) \ F} x_e`
(complement convention from `paper.tex` Section 2.2). -/
noncomputable def forestPoly [CommSemiring k] (x : Sym2 V → k) : k :=
  letI := Classical.dec
  ∑ F ∈ G.rootedForests R, ∏ e ∈ G.edgeFinset \ F.1, x e

omit [DecidableRel G.Adj] in
theorem forestPoly_eq_sum [CommSemiring k] [DecidableRel G.Adj] (x : Sym2 V → k) :
    G.forestPoly R x = ∑ F ∈ G.rootedForests R, ∏ e ∈ G.edgeFinset \ F.1, x e := by
  classical
  unfold forestPoly
  refine Finset.sum_congr rfl fun F _ => ?_
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext e; simp [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]

/-- **Symanzik–Kirchhoff rooted-forest identity** (`paper.tex` Section 2.2). -/
theorem forestPoly_eq_prod_mul_det {K : Type*} [Field K]
    (x : Sym2 V → K) (hx : ∀ e ∈ G.edgeFinset, x e ≠ 0) :
    (∏ e ∈ G.edgeFinset, x e) * (G.weightedForestLapMatrix R (fun e => (x e)⁻¹)).det
      = G.forestPoly R x := by
  classical
  rw [G.det_weightedForestLapMatrix_eq_sum_rootedForests R (fun e => (x e)⁻¹),
    Finset.mul_sum, G.forestPoly_eq_sum R x]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hsub : F.1 ⊆ G.edgeFinset := fun e he => G.mem_edgeFinset.mpr (((G.mem_rootedForests_iff R).mp hF).1 he)
  rw [← Finset.prod_sdiff hsub]
  have hcancel : (∏ e ∈ F.1, x e) * (∏ e ∈ F.1, (x e)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e he => mul_inv_cancel₀ (hx e (hsub he))
  calc (∏ e ∈ G.edgeFinset \ F.1, x e) * (∏ e ∈ F.1, x e) * (∏ e ∈ F.1, (x e)⁻¹)
      = (∏ e ∈ G.edgeFinset \ F.1, x e) * ((∏ e ∈ F.1, x e) * (∏ e ∈ F.1, (x e)⁻¹)) := by ring
    _ = ∏ e ∈ G.edgeFinset \ F.1, x e := by rw [hcancel, mul_one]

/-- Positive definiteness of the grounded weighted Laplacian `Q_R` for connected `G`,
nonempty `R`, and positive conductances. -/
theorem weightedForestLapMatrix_quadForm_pos
    (hconn : G.Connected) (hR : R.Nonempty)
    (c : Sym2 V → ℝ) (hc : ∀ e ∈ G.edgeFinset, 0 < c e)
    (v : {u : V // u ∉ R} → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v (G.weightedForestLapMatrix R c *ᵥ v) := by
  classical
  let w : Sym2 V → ℝ := (G.reducedIncMatrixSet R ℝ)ᵀ *ᵥ v
  have hquad : dotProduct v (G.weightedForestLapMatrix R c *ᵥ v) =
      ∑ e : Sym2 V, c e * (w e) ^ 2 := by
    rw [weightedForestLapMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change dotProduct w (Matrix.diagonal c *ᵥ w) = _
    simp [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hquad]
  have hnonneg : ∀ e ∈ (Finset.univ : Finset (Sym2 V)), 0 ≤ c e * (w e) ^ 2 := by
    intro e _
    by_cases he : e ∈ G.edgeFinset
    · exact mul_nonneg (hc e he).le (sq_nonneg _)
    · have hw0 : w e = 0 := by
        simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, reducedIncMatrixSet,
          Matrix.submatrix_apply, id_eq]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [G.orientedIncMatrix_of_notMem_incidenceSet (fun hinc =>
          he (G.mem_edgeFinset.mpr (G.incidenceSet_subset _ hinc))), zero_mul]
      simp [hw0]
  have hpos_ex : ∃ e ∈ (Finset.univ : Finset (Sym2 V)), 0 < c e * (w e) ^ 2 := by
    by_contra hall
    push Not at hall
    have hw_zero : ∀ e ∈ G.edgeFinset, w e = 0 := by
      intro e he
      have hle := hall e (Finset.mem_univ e)
      have hge := mul_nonneg (hc e he).le (sq_nonneg (w e))
      have heq : c e * (w e) ^ 2 = 0 := le_antisymm hle hge
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (hc e he).ne')
    let extV (u : V) : ℝ := if h : u ∉ R then v ⟨u, h⟩ else 0
    have hdiff : ∀ a b : V, G.Adj a b → extV a = extV b := by
      intro a b hadj
      have hwe := hw_zero s(a, b) (G.mem_edgeFinset.mpr hadj)
      have hsum : w s(a, b) = extV a * G.orientedIncMatrix ℝ a s(a, b) +
          extV b * G.orientedIncMatrix ℝ b s(a, b) := by
        simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, reducedIncMatrixSet,
          Matrix.submatrix_apply, id_eq]
        have h1 : ∑ u : {x : V // x ∉ R}, G.orientedIncMatrix ℝ u.val s(a, b) * v u =
            ∑ x : V, extV x * G.orientedIncMatrix ℝ x s(a, b) := by
          have hsub_eq : ∑ u : {x : V // x ∉ R}, G.orientedIncMatrix ℝ u.val s(a, b) * v u =
              ∑ x ∈ Finset.univ.filter (fun x : V => x ∉ R),
                extV x * G.orientedIncMatrix ℝ x s(a, b) := by
            refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
            · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩
            · intro u₁ _ u₂ _ h; exact Subtype.ext h
            · intro x hx
              exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
            · intro u _; simp [extV, u.property]; ring
          rw [hsub_eq]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
          have hxR : ¬ x ∉ R := by simpa using hx
          simp [extV, hxR]
        rw [h1]
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V))]
        · exact Finset.sum_pair hadj.ne
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          rw [G.orientedIncMatrix_of_notMem_incidenceSet, mul_zero]
          intro hinc
          rcases Sym2.mem_iff.mp hinc.2 with rfl | rfl
          · exact hx.1 rfl
          · exact hx.2 rfl
      rw [hsum] at hwe
      have hopp := G.orientedIncMatrix_apply_add_apply_of_adj (R := ℝ) hadj
      have hne0 : G.orientedIncMatrix ℝ a s(a, b) ≠ 0 := by
        rw [orientedIncMatrix_apply, ite_eq_left (G.mk'_mem_incidenceSet_left_iff.mpr hadj)]
        split_ifs <;> norm_num
      have h2 : G.orientedIncMatrix ℝ b s(a, b) = -G.orientedIncMatrix ℝ a s(a, b) := by
        linarith
      rw [h2] at hwe
      have h3 : (extV a - extV b) * G.orientedIncMatrix ℝ a s(a, b) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hne0)
    have hconst : ∀ a b : V, G.Reachable a b → extV a = extV b := by
      intro a b ⟨p⟩
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hdiff _ _ hadj).trans ih
    obtain ⟨r₀, hr₀⟩ := hR
    have hzero : ∀ u : {x : V // x ∉ R}, v u = 0 := by
      intro u
      have := hconst u.val r₀ (hconn u.val r₀)
      simpa [extV, u.property, hr₀] using this
    exact hv (funext hzero)
  exact Finset.sum_pos' hnonneg hpos_ex

/-- Uniqueness of solution to the grounded harmonic equation `Q_R v = b`. -/
theorem weightedForestLapMatrix_mulVec_injective
    (hconn : G.Connected) (hR : R.Nonempty)
    (c : Sym2 V → ℝ) (hc : ∀ e ∈ G.edgeFinset, 0 < c e) :
    Function.Injective (G.weightedForestLapMatrix R c).mulVec := by
  intro x y hxy
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hpos := G.weightedForestLapMatrix_quadForm_pos R hconn hR c hc (x - y) hsub
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Signed edge-incidence sum along a walk `p` at vertex `u`: equals `+1` on the edge
entering `u`, `-1` on the edge leaving `u`, and `0` on all other edges. -/
private def walkEdgeSign [DecidableEq V] {H : SimpleGraph V} (u w : V) :
    ∀ {x y : V}, H.Walk x y → ℝ
  | _, _, .nil => 0
  | x', _, .cons (v := z) _ rest =>
      (if s(u, w) = s(x', z) then (if u = z then (1 : ℝ) else -1) else 0) +
        walkEdgeSign u w rest

private noncomputable def treePath {H : SimpleGraph V} (hT : H.IsTree) (a b : V) : H.Walk a b :=
  (hT.existsUnique_path a b).exists.choose

omit [Fintype V] [LinearOrder V] in
private theorem treePath_isPath {H : SimpleGraph V} (hT : H.IsTree) (a b : V) :
    (treePath hT a b).IsPath :=
  (hT.existsUnique_path a b).exists.choose_spec

omit [Fintype V] [LinearOrder V] in
private theorem walkEdgeSign_eq_zero_of_not_mem [DecidableEq V] {H : SimpleGraph V}
    {u w x y : V} (p : H.Walk x y) (hnot : u ∉ p.support) :
    walkEdgeSign u w p = 0 := by
  induction p with
  | nil => simp [walkEdgeSign]
  | @cons x' z' _ hadj rest ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hnot
    simp only [walkEdgeSign]
    have hne : s(u, w) ≠ s(x', z') := by
      intro h
      rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u w) with rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2 (Walk.start_mem_support rest)
    rw [ite_eq_right hne, zero_add, ih hnot.2]

omit [Fintype V] [LinearOrder V] in
private theorem walkEdgeSign_eq_zero_of_not_mem_edges [DecidableEq V] {H : SimpleGraph V}
    {u w x y : V} (p : H.Walk x y) (hnot : s(u, w) ∉ p.edges) :
    walkEdgeSign u w p = 0 := by
  induction p with
  | nil => simp [walkEdgeSign]
  | cons hadj rest ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    simp only [walkEdgeSign, ite_eq_right hnot.1, zero_add]
    exact ih hnot.2

omit [LinearOrder V] in
/-- Along any simple path `p` from `a` to `b` avoiding `u` at both endpoints, the signed
incidence sum over all neighbors `w` vanishes (each visit to `u` contributes `+1 - 1 = 0`). -/
private theorem sum_walkEdgeSign_eq_zero [DecidableEq V] {H : SimpleGraph V}
    {u a b : V} (p : H.Walk a b) (hp : p.IsPath) (hua : u ≠ a) (hub : u ≠ b) :
    ∑ w : V, walkEdgeSign u w p = 0 := by
  induction p with
  | nil => simp [walkEdgeSign]
  | @cons x' z y' hadj rest ih =>
    have hnodup : (x' :: rest.support).Nodup := by simpa [Walk.support_cons] using hp.support_nodup
    have hrest_path : rest.IsPath := hp.of_cons
    have hsplit : ∑ w : V, walkEdgeSign u w (Walk.cons hadj rest) =
        (∑ w : V, if s(u, w) = s(x', z) then (if u = z then (1 : ℝ) else -1) else 0) +
        ∑ w : V, walkEdgeSign u w rest := by
      simp only [walkEdgeSign, Finset.sum_add_distrib]
    rw [hsplit]
    by_cases huz : u = z
    · subst huz
      have hterm1 : (∑ w : V, if s(u, w) = s(x', u) then (if u = u then (1 : ℝ) else -1) else 0) = 1 := by
        rw [Finset.sum_eq_single x']
        · simp [Sym2.eq_swap]
        · intro w _ hwx
          have hne : s(u, w) ≠ s(x', u) := by
            intro h
            have h1 := (Sym2.eq_iff.mp h)
            rcases h1 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
            · exact hadj.ne rfl
            · exact hwx rfl
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      cases rest with
      | nil => exact absurd rfl hub
      | @cons _ z' _ hadj' rest' =>
        have hnodup' : (u :: rest'.support).Nodup := by
          simpa [Walk.support_cons] using hrest_path.support_nodup
        have hu_not : u ∉ rest'.support := (List.nodup_cons.mp hnodup').1
        have hterm2 : ∑ w : V, walkEdgeSign u w (Walk.cons hadj' rest') = -1 := by
          have hsimp : ∀ w : V, walkEdgeSign u w (Walk.cons hadj' rest') =
              if s(u, w) = s(u, z') then (-1 : ℝ) else 0 := by
            intro w
            simp only [walkEdgeSign, walkEdgeSign_eq_zero_of_not_mem rest' hu_not, add_zero, ite_eq_right hadj'.ne]
          simp_rw [hsimp]
          rw [Finset.sum_eq_single z']
          · simp
          · intro w _ hwz
            have hne : s(u, w) ≠ s(u, z') := by
              intro h
              rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact hwz rfl
              · exact hadj'.ne rfl
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
    · have hterm1 : (∑ w : V, if s(u, w) = s(x', z) then (if u = z then (1 : ℝ) else -1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        have hne : s(u, w) ≠ s(x', z) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hua rfl
          · exact huz rfl
        simp [hne]
      rw [hterm1, zero_add, ih hrest_path huz hub]

omit [Fintype V] [LinearOrder V] in
/-- If `e` is an edge of a simple path `p : H.Walk a b`, deleting `e` leaves `a` reachable
from the left endpoint of `e` and `b` reachable from the right endpoint. -/
private theorem deleteEdges_reach_of_mem_path [DecidableEq V] {H : SimpleGraph V}
    {a b u w : V} (p : H.Walk a b) (hp : p.IsPath)
    (he : s(u, w) ∈ p.edges) :
    let HF := H.deleteEdges {s(u, w)}
    (HF.Reachable u a ∧ HF.Reachable w b) ∨ (HF.Reachable w a ∧ HF.Reachable u b) := by
  induction p with
  | nil => simp at he
  | @cons x' z y' hadj rest ih =>
    have hrest_path : rest.IsPath := hp.of_cons
    have hedge_nodup : (s(x', z) :: rest.edges).Nodup := by
      simpa [Walk.edges_cons] using hp.edges_nodup
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · have hnot_rest : s(u, w) ∉ rest.edges := by
        rw [heq]; exact (List.nodup_cons.mp hedge_nodup).1
      have hreach_z_y : (H.deleteEdges {s(u, w)}).Reachable z y' :=
        ⟨rest.transfer (H.deleteEdges {s(u, w)}) fun e he' => by
          simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨rest.edges_subset_edgeSet he', fun h => hnot_rest (h ▸ he')⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Reachable.refl _, hreach_z_y⟩
      · exact Or.inr ⟨Reachable.refl _, hreach_z_y⟩
    · have hne_head : s(x', z) ≠ s(u, w) := fun h =>
        (List.nodup_cons.mp hedge_nodup).1 (h ▸ hmem)
      have hadj_del : (H.deleteEdges {s(u, w)}).Adj x' z := by
        rw [deleteEdges_adj]; exact ⟨hadj, Set.notMem_singleton_iff.mpr hne_head⟩
      rcases ih hrest_path hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.trans hadj_del.symm.reachable, h2⟩
      · exact Or.inr ⟨h1.trans hadj_del.symm.reachable, h2⟩

omit [Fintype V] [LinearOrder V] in
/-- Exact sign evaluation of `walkEdgeSign u w p`: when `s(u, w) ∈ p.edges` and `u` is not an
endpoint of `p`, removing `s(u, w)` from `H` puts `u` with `b` (and `w` with `a`) iff the edge
enters `u` (sign `+1`), and with `a` (and `w` with `b`) iff it leaves `u` (sign `-1`). -/
private theorem walkEdgeSign_eq_indicator_diff_aux [DecidableEq V] {H : SimpleGraph V}
    {u w a b : V} (p : H.Walk a b) (hp : p.IsPath)
    (hua : u ≠ a) (hub : u ≠ b) (he : s(u, w) ∈ p.edges)
    (hnot_ab : ¬ (H.deleteEdges {s(u, w)}).Reachable a b) :
    let HF := H.deleteEdges {s(u, w)}
    walkEdgeSign u w p =
      (letI := Classical.dec; (if HF.Reachable u b then (1 : ℝ) else 0) -
        (if HF.Reachable w b then 1 else 0)) := by
  classical
  induction p with
  | nil => simp at he
  | @cons x' z y' hadj rest ih =>
    have hrest_path : rest.IsPath := hp.of_cons
    have hedge_nodup : (s(x', z) :: rest.edges).Nodup := by
      simpa [Walk.edges_cons] using hp.edges_nodup
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · have hnot_rest : s(u, w) ∉ rest.edges := by
        rw [heq]; exact (List.nodup_cons.mp hedge_nodup).1
      simp only [walkEdgeSign, ite_eq_left heq, walkEdgeSign_eq_zero_of_not_mem_edges rest hnot_rest,
        add_zero]
      have hreach_z_b : (H.deleteEdges {s(u, w)}).Reachable z y' :=
        ⟨rest.transfer (H.deleteEdges {s(u, w)}) fun e he' => by
          simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨rest.edges_subset_edgeSet he', fun h => hnot_rest (h ▸ he')⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hua
      · have hnot_w_b : ¬ (H.deleteEdges {s(u, w)}).Reachable w y' := hnot_ab
        simp [hreach_z_b, hnot_w_b]
    · have hne_head : s(u, w) ≠ s(x', z) := fun h =>
        (List.nodup_cons.mp hedge_nodup).1 (h ▸ hmem)
      simp only [walkEdgeSign, ite_eq_right hne_head, zero_add]
      have hnot_zy : ¬ (H.deleteEdges {s(u, w)}).Reachable z y' := by
        intro hzy
        have hadj_del : (H.deleteEdges {s(u, w)}).Adj x' z := by
          rw [deleteEdges_adj]; exact ⟨hadj, Set.notMem_singleton_iff.mpr hne_head.symm⟩
        exact hnot_ab (hadj_del.reachable.trans hzy)
      by_cases huz : u = z
      · subst huz
        cases rest with
        | nil => simp at hmem
        | @cons _ z' _ hadj' rest' =>
          have hnodup' : (u :: rest'.support).Nodup := by
            simpa [Walk.support_cons] using hrest_path.support_nodup
          simp only [Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq' | hmem'
          · have hnot_rest' : s(u, w) ∉ rest'.edges := by
              rw [heq']; exact (List.nodup_cons.mp hrest_path.edges_nodup).1
            simp only [walkEdgeSign, ite_eq_left heq',
              walkEdgeSign_eq_zero_of_not_mem_edges rest' hnot_rest', add_zero]
            rcases Sym2.eq_iff.mp heq' with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · have hwb : (H.deleteEdges {s(u, w)}).Reachable w y' :=
                ⟨rest'.transfer _ fun e he' => by
                  simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
                  exact ⟨rest'.edges_subset_edgeSet he', fun h => hnot_rest' (h ▸ he')⟩⟩
              simp [hadj'.ne, hnot_zy, hwb]
            · exact absurd rfl hadj'.ne
          · exact absurd (Walk.fst_mem_support_of_mem_edges rest' hmem') (List.nodup_cons.mp hnodup').1
      · exact ih hrest_path huz hub hmem hnot_zy

omit [Fintype V] [LinearOrder V] in
private theorem walkEdgeSign_eq_indicator_diff [DecidableEq V] {H : SimpleGraph V}
    (hacyc : H.IsAcyclic) {u w a b : V} (p : H.Walk a b) (hp : p.IsPath)
    (hua : u ≠ a) (hub : u ≠ b) (he : s(u, w) ∈ p.edges) :
    let HF := H.deleteEdges {s(u, w)}
    walkEdgeSign u w p =
      (letI := Classical.dec; (if HF.Reachable u b then (1 : ℝ) else 0) -
        (if HF.Reachable w b then 1 else 0)) := by
  have hnot_ab : ¬ (H.deleteEdges {s(u, w)}).Reachable a b := by
    intro ⟨q⟩
    have hq_not : s(u, w) ∉ q.edges := fun hm =>
      (Set.notMem_singleton_iff.mp ((H.edgeSet_deleteEdges {s(u, w)}).subset (q.edges_subset_edgeSet hm)).2) rfl
    let qH : H.Walk a b := q.mapLe (deleteEdges_le _)
    have hqH_not : s(u, w) ∉ qH.edges := by simpa [qH, Walk.mapLe, Walk.edges_map] using hq_not
    let qP : H.Path a b := qH.toPath
    have hqP_not : s(u, w) ∉ qP.1.edges := fun hm =>
      hqH_not (Walk.edges_toPath_subset_edges qH hm)
    have hp_eq : qP = ⟨p, hp⟩ := (IsAcyclic.subsingleton_path hacyc a b).elim qP ⟨p, hp⟩
    exact hqP_not (hp_eq ▸ he)
  exact walkEdgeSign_eq_indicator_diff_aux p hp hua hub he hnot_ab

/-- Two-root forest polynomial numerator for harmonic potential (`paper.tex` Eq. `eq:voltage`):
`∑_{F ∈ rootedForests {a, b}, v ~_F b} ∏_{e ∈ E(G) \ F} x_e`. -/
noncomputable def twoForestToB (a b v : V) (x : Sym2 V → ℝ) : ℝ :=
  let R : Finset V := {a, b}
  letI := Classical.dec
  ∑ F ∈ G.rootedForests R,
    if (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b then
      ∏ e ∈ G.edgeFinset \ F.1, x e
    else 0

/-- For a connected graph and `a ≠ b`, deleting any edge on the unique path of a spanning tree
yields a `{a, b}`-rooted forest, so `forestPoly {a, b} x > 0` when `x > 0`. -/
theorem forestPoly_pair_pos (hconn : G.Connected) {a b : V} (_hab : a ≠ b)
    (x : Sym2 V → ℝ) (hx : ∀ e ∈ G.edgeFinset, 0 < x e) :
    0 < G.forestPoly {a, b} x := by
  classical
  have hQ_pos : 0 < (G.weightedForestLapMatrix {a, b} (fun e => (x e)⁻¹)).det := by
    let Q := G.weightedForestLapMatrix {a, b} (fun e => (x e)⁻¹)
    by_cases hne : Nonempty {v : V // v ∉ ({a, b} : Finset V)}
    · have hposDef : Q.PosDef := by
        refine ⟨?_, fun v hv => ?_⟩
        · ext u w
          simp only [Matrix.conjTranspose_apply, star_trivial, Q, weightedForestLapMatrix_apply]
          by_cases huw : u = w
          · subst huw; simp
          · simp [huw, Ne.symm huw, adj_comm, Sym2.eq_swap]
        · have heq_q : (v.sum fun i xi => v.sum fun j xj => star xi * Q i j * xj) =
              dotProduct (⇑v) (Q *ᵥ ⇑v) := by
            simp only [star_trivial, Finsupp.sum_fintype, mul_zero, zero_mul, Finset.sum_const_zero,
              implies_true, dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [heq_q]
          exact G.weightedForestLapMatrix_quadForm_pos {a, b} hconn ⟨a, by simp⟩
            (fun e => (x e)⁻¹) (fun e he => inv_pos.mpr (hx e he)) v (by simpa using hv)
      exact hposDef.det_pos
    · have : IsEmpty {v : V // v ∉ ({a, b} : Finset V)} := not_nonempty_iff.mp hne
      simp
  have hprod_pos : 0 < ∏ e ∈ G.edgeFinset, x e := Finset.prod_pos hx
  rw [← G.forestPoly_eq_prod_mul_det {a, b} x (fun e he => (hx e he).ne')]
  exact mul_pos hprod_pos hQ_pos

/-- **Harmonic voltage formula (`paper.tex` Eq. `eq:voltage`)**: for two distinct roots
`a, b` grounded at `0, 1` in a connected graph `G` with positive resistances `x`, the unique
harmonic potential `V` satisfies
`𝓕_{a,b}(G)(x) * V v = ∑_{F : v ~_F b} ∏_{e ∈ E(G) \ F} x_e`. -/
theorem harmonic_voltage_eq_twoForest
    (hconn : G.Connected) {a b : V} (hab : a ≠ b)
    (x : Sym2 V → ℝ) (hx : ∀ e ∈ G.edgeFinset, 0 < x e)
    (φ : V → ℝ) (hVa : φ a = 0) (hVb : φ b = 1)
    (hHarm : ∀ u : V, u ≠ a → u ≠ b →
      ∑ w : V, (if G.Adj u w then (x s(u, w))⁻¹ * (φ u - φ w) else 0) = 0)
    (v : V) :
    G.forestPoly {a, b} x * φ v = G.twoForestToB a b v x := by
  have : Nonempty V := ⟨a⟩
  classical
  let : DecidableEq V := LinearOrder.toDecidableEq
  let c : Sym2 V → ℝ := fun e => (x e)⁻¹
  have hc_pos : ∀ e ∈ G.edgeFinset, 0 < c e := fun e he => inv_pos.mpr (hx e he)
  have hfs_pos : 0 < G.forestPoly {a, b} x := G.forestPoly_pair_pos hconn hab x hx
  have hP_pos : 0 < ∏ e ∈ G.edgeFinset, x e := Finset.prod_pos hx
  let W (z : V) : ℝ := G.twoForestToB a b z x / G.forestPoly {a, b} x
  -- Boundary values W a = 0 and W b = 1
  have hWa : W a = 0 := by
    have hnum : G.twoForestToB a b a x = 0 := by
      unfold twoForestToB
      refine Finset.sum_eq_zero fun F hF => ?_
      have huniq := ((G.mem_rootedForests_iff _).mp hF).2.2
      have hnot : ¬ (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable a b := fun hr =>
        hab (huniq a (by simp) b (by simp) hr)
      exact ite_eq_right hnot
    simp [W, hnum]
  have hWb : W b = 1 := by
    have hnum : G.twoForestToB a b b x = G.forestPoly {a, b} x := by
      unfold twoForestToB
      rw [G.forestPoly_eq_sum {a, b} x]
      refine Finset.sum_congr (rfl : G.rootedForests {a, b} = G.rootedForests {a, b}) fun F _ => ?_
      rw [ite_eq_left (SimpleGraph.Reachable.refl b)]
      exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl
    simp [W, hnum, hfs_pos.ne']
  -- Convert complement-weight product to conductance product
  have hcomp_eq (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
      ∏ e ∈ G.edgeFinset \ S, x e = (∏ e ∈ G.edgeFinset, x e) * ∏ e ∈ S, c e := by
    rw [← Finset.prod_sdiff hS]
    have hcancel : (∏ e ∈ S, x e) * (∏ e ∈ S, c e) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun e he => mul_inv_cancel₀ (hx e (hS he)).ne'
    calc ∏ e ∈ G.edgeFinset \ S, x e
        = (∏ e ∈ G.edgeFinset \ S, x e) * ((∏ e ∈ S, x e) * (∏ e ∈ S, c e)) := by rw [hcancel, mul_one]
      _ = (∏ e ∈ G.edgeFinset \ S, x e) * (∏ e ∈ S, x e) * (∏ e ∈ S, c e) := by ring
  -- Harmonicity of W at every interior vertex u ∉ {a, b}
  have hHarmW : ∀ u : V, u ≠ a → u ≠ b →
      ∑ w : V, (if G.Adj u w then c s(u, w) * (W u - W w) else 0) = 0 := by
    intro u hua hub
    have hscale :
        ∑ w : V, (if G.Adj u w then c s(u, w) * (W u - W w) else 0) =
        ((∏ e ∈ G.edgeFinset, x e) / G.forestPoly {a, b} x) *
          ∑ w : V, ∑ F ∈ G.rootedForests {a, b},
            if G.Adj u w then
              c s(u, w) * (∏ e ∈ F.1, c e) *
                ((if (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable u b then (1 : ℝ) else 0) -
                 (if (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable w b then 1 else 0))
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hadj : G.Adj u w
      · simp only [ite_eq_left hadj, W, twoForestToB, ← Finset.sum_sub_distrib,
          Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr (rfl : G.rootedForests {a, b} = G.rootedForests {a, b}) fun F hF => ?_
        have hsub : F.1 ⊆ G.edgeFinset := fun e he =>
          G.mem_edgeFinset.mpr (((G.mem_rootedForests_iff {a, b}).mp hF).1 he)
        have hc := hcomp_eq F.1 hsub
        by_cases hu' : (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable u b <;>
        by_cases hw' : (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable w b <;>
        simp only [hu', hw', ↓reduceIte, mul_zero, zero_mul, sub_zero, zero_sub, sub_self, mul_neg]
        · rw [show (∏ e ∈ G.edgeFinset, x e) * (G.forestPoly {a, b} x)⁻¹ * ((c s(u, w) * ∏ e ∈ F.1, c e) * 1) =
              c s(u, w) * (((∏ e ∈ G.edgeFinset, x e) * ∏ e ∈ F.1, c e) * (G.forestPoly {a, b} x)⁻¹) by ring,
            ← hc]
          congr 2
          exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl
        · rw [show -((∏ e ∈ G.edgeFinset, x e) * (G.forestPoly {a, b} x)⁻¹ * ((c s(u, w) * ∏ e ∈ F.1, c e) * 1)) =
              -(c s(u, w) * (((∏ e ∈ G.edgeFinset, x e) * ∏ e ∈ F.1, c e) * (G.forestPoly {a, b} x)⁻¹)) by ring,
            ← hc]
          congr 3
          exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl
      · simp [hadj]
    rw [hscale]
    suffices hzero :
        ∑ w : V, ∑ F ∈ G.rootedForests {a, b},
          (if G.Adj u w then
            c s(u, w) * (∏ e ∈ F.1, c e) *
              ((if (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable u b then (1 : ℝ) else 0) -
               (if (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable w b then 1 else 0))
          else 0) = 0 by
      rw [hzero, mul_zero]
    -- Re-index nonzero pairs (w, F) into pairs (T, w) with T ∈ spanningTrees G a, s(u, w) ∈ T ∩ path(a, b)
    let termF (p : V × {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)}}) : ℝ :=
      if p.2 ∈ G.rootedForests {a, b} ∧ G.Adj u p.1 ∧
          ((fromEdgeSet (↑p.2.1 : Set (Sym2 V))).Reachable u b ↔
            ¬ (fromEdgeSet (↑p.2.1 : Set (Sym2 V))).Reachable p.1 b) then
        c s(u, p.1) * (∏ e ∈ p.2.1, c e) *
          ((if (fromEdgeSet (↑p.2.1 : Set (Sym2 V))).Reachable u b then (1 : ℝ) else 0) -
           (if (fromEdgeSet (↑p.2.1 : Set (Sym2 V))).Reachable p.1 b then 1 else 0))
      else 0
    have hlhs_eq :
        ∑ w : V, ∑ F ∈ G.rootedForests {a, b},
          (if G.Adj u w then
            c s(u, w) * (∏ e ∈ F.1, c e) *
              ((if (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable u b then (1 : ℝ) else 0) -
               (if (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable w b then 1 else 0))
          else 0) = ∑ p : V × {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)}}, termF p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (G.rootedForests {a, b}))]
      · refine Finset.sum_congr rfl fun F hF => ?_
        unfold termF
        by_cases hadj : G.Adj u w
        · by_cases hu : (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable u b <;>
          by_cases hw : (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable w b <;>
          simp [hF, hadj, hu, hw]
        · simp [hadj]
      · intro F _ hF; simp [termF, hF]
    rw [hlhs_eq]
    -- Helper: cardinality of spanning tree edge sets
    have hcard_pair : Fintype.card {z : V // z ∉ ({a, b} : Finset V)} + 1 = Fintype.card {z : V // z ≠ a} := by
      have h1 : Fintype.card {z : V // z ∉ ({a, b} : Finset V)} = Fintype.card V - 2 := by
        have := Fintype.card_subtype_compl (fun z : V => z ∈ ({a, b} : Finset V))
        simp only [Fintype.card_coe, Finset.card_pair hab] at this
        exact this
      have h2 : Fintype.card {z : V // z ≠ a} = Fintype.card V - 1 := by
        have := Fintype.card_subtype_compl (fun z : V => z = a)
        simp only [Fintype.card_unique] at this
        exact this
      have hge2 : 2 ≤ Fintype.card V := by
        calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
          _ ≤ Fintype.card V := Finset.card_le_univ _
      omega
    -- Define the two finite sets of active pairs
    let src : Finset (V × {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)}}) :=
      Finset.univ.filter fun p => p.2 ∈ G.rootedForests {a, b} ∧ G.Adj u p.1 ∧
        ((fromEdgeSet (↑p.2.1 : Set (Sym2 V))).Reachable u b ↔
          ¬ (fromEdgeSet (↑p.2.1 : Set (Sym2 V))).Reachable p.1 b)
    let tgt : Finset ({s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ≠ a}} × V) :=
      Finset.univ.filter fun q =>
        ∃ hT : q.1 ∈ G.spanningTrees a,
          s(u, q.2) ∈ q.1.1 ∧
          s(u, q.2) ∈ (treePath ((G.mem_spanningTrees_iff a).mp hT).2 a b).edges
    let termT (q : {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ≠ a}} × V) : ℝ :=
      if hT : q.1 ∈ G.spanningTrees a then
        (∏ e ∈ q.1.1, c e) *
          walkEdgeSign u q.2 (treePath ((G.mem_spanningTrees_iff a).mp hT).2 a b)
      else 0
    -- Helper: rootedForest {a, b} is acyclic
    have hF_acyc (F : {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)}})
        (hF : F ∈ G.rootedForests {a, b}) : (fromEdgeSet (↑F.1 : Set (Sym2 V))).IsAcyclic := by
      have hrf := (G.mem_rootedForests_iff {a, b}).mp hF
      let HF := fromEdgeSet (↑F.1 : Set (Sym2 V))
      have hno_diag : (↑F.1 : Set (Sym2 V)) \ Sym2.diagSet = ↑F.1 :=
        sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e heS hed =>
          G.not_isDiag_of_mem_edgeSet (hrf.1 heS) hed)
      have hcard_e : F.1.card = Nat.card HF.edgeSet := by
        rw [show HF = fromEdgeSet _ from rfl, edgeSet_fromEdgeSet, hno_diag,
          Nat.card_coe_set_eq, Set.ncard_coe_finset]
      -- Each vertex reaches either a or b, uniquely, so HF has exactly 2 connected components
      have h2comp : Nat.card HF.ConnectedComponent = 2 := by
        let f : Bool → HF.ConnectedComponent := fun fl => HF.connectedComponentMk (if fl then b else a)
        have hbij : Function.Bijective f := by
          refine ⟨fun b1 b2 h => ?_, fun comp => ?_⟩
          · cases b1 <;> cases b2 <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h ⊢
            · exact absurd (hrf.2.2 a (by simp) b (by simp) (ConnectedComponent.eq.mp h)) hab
            · exact absurd (hrf.2.2 a (by simp) b (by simp) (ConnectedComponent.eq.mp h.symm)) hab
          · obtain ⟨r, hrR, hvr⟩ := hrf.2.1 comp.nonempty_supp.choose
            have hmk : HF.connectedComponentMk r = comp :=
              (ConnectedComponent.eq.mpr hvr.symm).trans comp.nonempty_supp.choose_spec
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrR
            rcases hrR with rfl | rfl
            · exact ⟨false, hmk⟩
            · exact ⟨true, hmk⟩
        have := Nat.card_congr (Equiv.ofBijective f hbij)
        simpa using this.symm
      -- Adding edge s(a, b) produces a connected graph on F.1.card + 1 = |V| - 1 edges, hence a tree!
      have hadd_tree : (fromEdgeSet (insert s(a, b) (↑F.1 : Set (Sym2 V)))).IsTree := by
        let HT := fromEdgeSet (insert s(a, b) (↑F.1 : Set (Sym2 V)))
        have hconnT : HT.Connected := by
          refine Connected.mk fun x y => ?_
          have hle : HF ≤ HT := fromEdgeSet_mono (Set.subset_insert _ _)
          have habT : HT.Adj a b := (fromEdgeSet_adj _).mpr ⟨Or.inl rfl, hab⟩
          have hr_ab : ∀ z : V, HT.Reachable z a := fun z => by
            obtain ⟨r, hrR, hzr⟩ := hrf.2.1 z
            have hzrT := hzr.mono hle
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrR
            rcases hrR with rfl | rfl
            · exact hzrT
            · exact hzrT.trans habT.symm.reachable
          exact (hr_ab x).trans (hr_ab y).symm
        have hcardT : Nat.card HT.edgeSet + 1 = Nat.card V := by
          have hnot_in : s(a, b) ∉ F.1 := fun hm =>
            hab (hrf.2.2 a (by simp) b (by simp) (by
              have hadj : HF.Adj a b := (fromEdgeSet_adj _).mpr ⟨hm, hab⟩
              exact hadj.reachable))
          have hnd : (insert s(a, b) (↑F.1 : Set (Sym2 V))) \ Sym2.diagSet = insert s(a, b) ↑F.1 :=
            sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he hed => by
              rcases he with rfl | hF'
              · exact hab (by simpa [Sym2.diagSet] using hed)
              · exact G.not_isDiag_of_mem_edgeSet (hrf.1 hF') hed)
          rw [show HT = fromEdgeSet _ from rfl, edgeSet_fromEdgeSet, hnd, Nat.card_coe_set_eq,
            show insert s(a, b) (↑F.1 : Set (Sym2 V)) = ↑(insert s(a, b) F.1) from by simp,
            Set.ncard_coe_finset, Finset.card_insert_of_notMem hnot_in, F.2]
          rw [Nat.card_eq_fintype_card]
          have h2 : Fintype.card {z : V // z ≠ a} = Fintype.card V - 1 := by
            have := Fintype.card_subtype_compl (fun z : V => z = a)
            simp only [Fintype.card_unique] at this; exact this
          have hpos : 1 ≤ Fintype.card V := by
            calc 1 ≤ ({a, b} : Finset V).card := by simp [Finset.card_pair hab]
              _ ≤ Fintype.card V := Finset.card_le_univ _
          omega
        exact isTree_iff_connected_and_card.mpr ⟨hconnT, hcardT⟩
      exact hadd_tree.isAcyclic.anti (fromEdgeSet_mono (Set.subset_insert _ _))
    -- Rewrite LHS as sum over `src`, map bijectively to `tgt`, and sum over `tgt`!
    have hsrc_sum :
        ∑ p : V × {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)}}, termF p =
        ∑ p ∈ src, termF p :=
      (Finset.sum_subset (Finset.subset_univ src) fun p _ hp => by
        simp only [src, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ite_eq_right hp).symm
    have htgt_sum : ∑ q ∈ tgt, termT q = 0 := by
      rw [show ∑ q ∈ tgt, termT q = ∑ q : {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ≠ a}} × V, termT q from
        Finset.sum_subset (Finset.subset_univ tgt) fun q _ hq => by
          unfold termT
          split_ifs with hT
          · have hnot : ¬ (s(u, q.2) ∈ q.1.1 ∧
                s(u, q.2) ∈ (treePath ((G.mem_spanningTrees_iff a).mp hT).2 a b).edges) :=
              fun ⟨h1, h2⟩ => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, h1, h2⟩)
            have hne_e : s(u, q.2) ∉ (treePath ((G.mem_spanningTrees_iff a).mp hT).2 a b).edges := by
              intro hm
              apply hnot
              refine ⟨?_, hm⟩
              have hedge := (treePath ((G.mem_spanningTrees_iff a).mp hT).2 a b).edges_subset_edgeSet hm
              exact ((edgeSet_fromEdgeSet _).subset hedge).1
            rw [walkEdgeSign_eq_zero_of_not_mem_edges _ hne_e, mul_zero]
          · rfl]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun T _ => ?_
      unfold termT
      dsimp only
      split_ifs with hT
      · rw [← Finset.mul_sum]
        rw [sum_walkEdgeSign_eq_zero (treePath ((G.mem_spanningTrees_iff a).mp hT).2 a b)
          (treePath_isPath ((G.mem_spanningTrees_iff a).mp hT).2 a b) hua hub, mul_zero]
      · simp
    rw [hsrc_sum, ← htgt_sum]
    have hF0_ne : (G.rootedForests {a, b}).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : G.forestPoly {a, b} x = 0 := by rw [G.forestPoly_eq_sum {a, b} x, hempty, Finset.sum_empty]
      linarith
    let F0 := hF0_ne.choose
    have hF0_mem : F0 ∈ G.rootedForests {a, b} := hF0_ne.choose_spec
    have hF0_not : s(a, b) ∉ F0.1 := fun hm =>
      hab (((G.mem_rootedForests_iff {a, b}).mp hF0_mem).2.2 a (by simp) b (by simp)
        (((fromEdgeSet_adj _).mpr ⟨hm, hab⟩).reachable))
    let T0 : {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ≠ a}} :=
      ⟨insert s(a, b) F0.1, by rw [Finset.card_insert_of_notMem hF0_not, F0.2, hcard_pair]⟩
    refine Finset.sum_nbij'
      (fun p => if hnot : s(u, p.1) ∉ p.2.1 then
        (⟨insert s(u, p.1) p.2.1, by rw [Finset.card_insert_of_notMem hnot, p.2.2, hcard_pair]⟩, p.1)
      else (T0, p.1))
      (fun q => if hmem : s(u, q.2) ∈ q.1.1 then
        (q.2, ⟨q.1.1.erase s(u, q.2), by rw [Finset.card_erase_of_mem hmem, q.1.2]; omega⟩)
      else (q.2, F0))
      ?_ ?_ ?_ ?_ ?_
    · -- Forward map lands in `tgt`
      intro ⟨w, F⟩ hp
      simp only [src, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hF, hadj, hdiff⟩
      have hrf := (G.mem_rootedForests_iff {a, b}).mp hF
      let HF := fromEdgeSet (↑F.1 : Set (Sym2 V))
      have hnot_uw_reach : ¬ HF.Reachable u w := by
        intro hr
        have hiff : HF.Reachable u b ↔ HF.Reachable w b := ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
        tauto
      have hnot_mem : s(u, w) ∉ F.1 := fun hm =>
        hnot_uw_reach ((fromEdgeSet_adj _).mpr ⟨hm, hadj.ne⟩).reachable
      have hcard_ins : (insert s(u, w) F.1).card = Fintype.card {z : V // z ≠ a} := by
        rw [Finset.card_insert_of_notMem hnot_mem, F.2, hcard_pair]
      let T : {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ≠ a}} :=
        ⟨insert s(u, w) F.1, hcard_ins⟩
      have hT_sub : (↑T.1 : Set (Sym2 V)) ⊆ G.edgeSet := by
        intro e he
        dsimp only [T] at he; simp only [Finset.coe_insert, Set.mem_insert_iff] at he
        rcases he with rfl | he'
        · exact hadj
        · exact hrf.1 he'
      have hT_conn : (fromEdgeSet (↑T.1 : Set (Sym2 V))).Connected := by
        let HT := fromEdgeSet (↑T.1 : Set (Sym2 V))
        have hle : HF ≤ HT := fromEdgeSet_mono (by simp [T])
        have hadjT : HT.Adj u w := (fromEdgeSet_adj _).mpr ⟨by simp [T], hadj.ne⟩
        have hr_ab : HT.Reachable a b := by
          have hreach_one (z : V) : HF.Reachable z a ∨ HF.Reachable z b := by
            obtain ⟨r, hrR, hzr⟩ := hrf.2.1 z
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrR
            rcases hrR with rfl | rfl
            · exact Or.inl hzr
            · exact Or.inr hzr
          rcases hreach_one u with hua' | hub' <;> rcases hreach_one w with hwa' | hwb'
          · exact absurd (by
              have := hdiff.mpr (fun hwb =>
                hab (hrf.2.2 a (by simp) b (by simp) (hwa'.symm.trans hwb)))
              exact hab (hrf.2.2 a (by simp) b (by simp) (hua'.symm.trans this))) (by simp)
          · exact (hua'.mono hle).symm.trans (hadjT.reachable.trans (hwb'.mono hle))
          · exact (hwa'.mono hle).symm.trans (hadjT.symm.reachable.trans (hub'.mono hle))
          · exact absurd (hdiff.mp hub' hwb') (by simp)
        refine Connected.mk fun y₁ y₂ => ?_
        have hto_b (y : V) : HT.Reachable y b := by
          obtain ⟨r, hrR, hyr⟩ := hrf.2.1 y
          simp only [Finset.mem_insert, Finset.mem_singleton] at hrR
          rcases hrR with rfl | rfl
          · exact (hyr.mono hle).trans hr_ab
          · exact hyr.mono hle
        exact (hto_b y₁).trans (hto_b y₂).symm
      have hT_card : Nat.card (fromEdgeSet (↑T.1 : Set (Sym2 V))).edgeSet + 1 = Nat.card V := by
        have hnd : (↑T.1 : Set (Sym2 V)) \ Sym2.diagSet = ↑T.1 :=
          sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he hed =>
            G.not_isDiag_of_mem_edgeSet (hT_sub he) hed)
        rw [edgeSet_fromEdgeSet, hnd, Nat.card_coe_set_eq, Set.ncard_coe_finset, T.2,
          Nat.card_eq_fintype_card]
        have h2 : Fintype.card {z : V // z ≠ a} = Fintype.card V - 1 := by
          have := Fintype.card_subtype_compl (fun z : V => z = a)
          simp only [Fintype.card_unique] at this; exact this
        have hpos : 1 ≤ Fintype.card V := by
          calc 1 ≤ ({a, b} : Finset V).card := by simp [Finset.card_pair hab]
            _ ≤ Fintype.card V := Finset.card_le_univ _
        omega
      have hT_tree : (fromEdgeSet (↑T.1 : Set (Sym2 V))).IsTree :=
        isTree_iff_connected_and_card.mpr ⟨hT_conn, by exact_mod_cast hT_card⟩
      have hT_mem : T ∈ G.spanningTrees a := (G.mem_spanningTrees_iff a).mpr ⟨hT_sub, hT_tree⟩
      have he_path : s(u, w) ∈ (treePath ((G.mem_spanningTrees_iff a).mp hT_mem).2 a b).edges := by
        by_contra hnot_p
        let p := treePath ((G.mem_spanningTrees_iff a).mp hT_mem).2 a b
        have hreach_F : HF.Reachable a b := ⟨p.transfer HF fun e he' => by
          have hmemT := ((edgeSet_fromEdgeSet (↑T.1 : Set (Sym2 V))).subset (p.edges_subset_edgeSet he')).1
          have hne_e : e ≠ s(u, w) := fun h => hnot_p (h ▸ he')
          have hmemF : e ∈ F.1 := (Finset.mem_insert.mp hmemT).resolve_left hne_e
          exact (edgeSet_fromEdgeSet (↑F.1 : Set (Sym2 V))).symm ▸ ⟨hmemF, G.not_isDiag_of_mem_edgeSet (hrf.1 hmemF)⟩⟩
        exact hab (hrf.2.2 a (by simp) b (by simp) hreach_F)
      dsimp only
      rw [dite_eq_left hnot_mem]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ∃ hT' : T ∈ G.spanningTrees a, _
      exact ⟨hT_mem, by simp, he_path⟩
    · -- Backward map lands in `src`
      intro ⟨T, w⟩ hq
      simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hT, hmemT, he_path⟩ := hq
      have hT_spec := (G.mem_spanningTrees_iff a).mp hT
      let HT := fromEdgeSet (↑T.1 : Set (Sym2 V))
      have hadjG : G.Adj u w := (G.mem_edgeSet (v := u) (w := w)).mp (hT_spec.1 hmemT)
      have hcard_er : (T.1.erase s(u, w)).card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)} := by
        rw [Finset.card_erase_of_mem hmemT, T.2]; omega
      let F : {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)}} :=
        ⟨T.1.erase s(u, w), hcard_er⟩
      have hHF_eq : fromEdgeSet (↑F.1 : Set (Sym2 V)) = HT.deleteEdges {s(u, w)} := by
        ext y₁ y₂
        simp only [F, HT, Finset.coe_erase, deleteEdges_adj, fromEdgeSet_adj, Set.mem_sdiff,
          Set.mem_singleton_iff]
        tauto
      have hF_sub : (↑F.1 : Set (Sym2 V)) ⊆ G.edgeSet := fun e he =>
        hT_spec.1 (Finset.mem_of_mem_erase he)
      let p := treePath hT_spec.2 a b
      have hp_path : p.IsPath := treePath_isPath hT_spec.2 a b
      have hsplit := deleteEdges_reach_of_mem_path p hp_path he_path
      have hnot_ab : ¬ (HT.deleteEdges {s(u, w)}).Reachable a b := by
        intro ⟨r⟩
        let rH := (r.mapLe (deleteEdges_le _)).toPath
        have hnot_r : s(u, w) ∉ rH.1.edges := fun hm => by
          have := Walk.edges_toPath_subset_edges (r.mapLe (deleteEdges_le _)) hm
          simp only [Walk.mapLe, Walk.edges_map, List.mem_map] at this
          obtain ⟨e, he', heq⟩ := this
          have he_eq : e = s(u, w) := by simpa [Hom.ofLE] using heq
          exact ((HT.edgeSet_deleteEdges {s(u, w)}).subset (r.edges_subset_edgeSet (he_eq ▸ he'))).2 rfl
        have : rH = ⟨p, hp_path⟩ := (IsAcyclic.subsingleton_path hT_spec.2.isAcyclic a b).elim rH ⟨p, hp_path⟩
        exact hnot_r (by simpa [this] using he_path)
      have hreach_F : ∀ z : V, ∃ r ∈ ({a, b} : Finset V), (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable z r := by
        intro z
        rw [hHF_eq]
        obtain ⟨q, hq_path⟩ := (hT_spec.2.connected z a).exists_isPath
        by_cases hm : s(u, w) ∈ q.edges
        · have hsp := deleteEdges_reach_of_mem_path q hq_path hm
          rcases hsplit with ⟨hua', hwb'⟩ | ⟨hwa', hub'⟩ <;> rcases hsp with ⟨huz', _⟩ | ⟨hwz', _⟩
          · exact ⟨a, by simp, (huz'.symm.trans hua')⟩
          · exact ⟨b, by simp, (hwz'.symm.trans hwb')⟩
          · exact ⟨b, by simp, (huz'.symm.trans hub')⟩
          · exact ⟨a, by simp, (hwz'.symm.trans hwa')⟩
        · exact ⟨a, by simp, ⟨q.transfer _ fun e he' => by
            simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨q.edges_subset_edgeSet he', fun h => hm (h ▸ he')⟩⟩⟩
      have hF_rf : G.IsRootedForest {a, b} F.1 :=
        G.isRootedForest_of_acyclic_reach {a, b} F.1 F.2 hF_sub hreach_F
          (hT_spec.2.isAcyclic.anti (hHF_eq ▸ deleteEdges_le _))
      have hF_mem : F ∈ G.rootedForests {a, b} := (G.mem_rootedForests_iff {a, b}).mpr hF_rf
      have hdiff_F : (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable u b ↔
          ¬ (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable w b := by
        rw [hHF_eq]
        rcases hsplit with ⟨hua', hwb'⟩ | ⟨hwa', hub'⟩
        · have hnot_ub : ¬ (HT.deleteEdges {s(u, w)}).Reachable u b := fun hub' =>
            hnot_ab (hua'.symm.trans hub')
          exact ⟨fun h => absurd h hnot_ub, fun h => absurd hwb' h⟩
        · have hnot_wb : ¬ (HT.deleteEdges {s(u, w)}).Reachable w b := fun hwb' =>
            hnot_ab (hwa'.symm.trans hwb')
          exact ⟨fun _ => hnot_wb, fun _ => hub'⟩
      rw [dite_eq_left hmemT]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_mem, hadjG, hdiff_F⟩
    · -- Left inverse
      intro ⟨w, F⟩ hp
      simp only [src, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hF, hadj, hdiff⟩
      have hnot_mem : s(u, w) ∉ F.1 := fun hm => by
        have hiff : (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable u b ↔
            (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable w b := by
          have hr := ((fromEdgeSet_adj _).mpr ⟨hm, hadj.ne⟩).reachable
          exact ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
        tauto
      rw [dite_eq_left hnot_mem]; dsimp only
      rw [dite_eq_left (Finset.mem_insert_self s(u, w) F.1)]
      exact Prod.ext rfl (Subtype.ext (Finset.erase_insert hnot_mem))
    · -- Right inverse
      intro ⟨T, w⟩ hq
      simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [dite_eq_left hq.2.1]; dsimp only
      rw [dite_eq_left (Finset.notMem_erase s(u, w) T.1)]
      exact Prod.ext (Subtype.ext (Finset.insert_erase hq.2.1)) rfl
    · -- Matching term values
      intro ⟨w, F⟩ hp
      simp only [src, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hF, hadj, hdiff⟩
      have hrf := (G.mem_rootedForests_iff {a, b}).mp hF
      have hnot_mem : s(u, w) ∉ F.1 := fun hm => by
        have hr := ((fromEdgeSet_adj _).mpr ⟨hm, hadj.ne⟩).reachable
        have hiff : (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable u b ↔
            (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable w b := ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
        tauto
      have hcard_ins : (insert s(u, w) F.1).card = Fintype.card {z : V // z ≠ a} := by
        rw [Finset.card_insert_of_notMem hnot_mem, F.2, hcard_pair]
      let T : {s : Finset (Sym2 V) // s.card = Fintype.card {z : V // z ≠ a}} :=
        ⟨insert s(u, w) F.1, hcard_ins⟩
      -- Reuse membership in spanning trees from forward proof
      have hT_sub : (↑T.1 : Set (Sym2 V)) ⊆ G.edgeSet := fun e he => by
        dsimp only [T] at he; simp only [Finset.coe_insert, Set.mem_insert_iff] at he
        rcases he with rfl | he'
        · exact hadj
        · exact hrf.1 he'
      have hT_conn : (fromEdgeSet (↑T.1 : Set (Sym2 V))).Connected := by
        let HF := fromEdgeSet (↑F.1 : Set (Sym2 V))
        let HT := fromEdgeSet (↑T.1 : Set (Sym2 V))
        have hle : HF ≤ HT := fromEdgeSet_mono (by simp [T])
        have hadjT : HT.Adj u w := (fromEdgeSet_adj _).mpr ⟨by simp [T], hadj.ne⟩
        have hr_ab : HT.Reachable a b := by
          have hreach_one (z : V) : HF.Reachable z a ∨ HF.Reachable z b := by
            obtain ⟨r, hrR, hzr⟩ := hrf.2.1 z
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrR
            rcases hrR with rfl | rfl
            · exact Or.inl hzr
            · exact Or.inr hzr
          rcases hreach_one u with hua' | hub' <;> rcases hreach_one w with hwa' | hwb'
          · exact absurd (hab (hrf.2.2 a (by simp) b (by simp) (hua'.symm.trans (hdiff.mpr (fun hwb =>
              hab (hrf.2.2 a (by simp) b (by simp) (hwa'.symm.trans hwb))))))) (by simp)
          · exact (hua'.mono hle).symm.trans (hadjT.reachable.trans (hwb'.mono hle))
          · exact (hwa'.mono hle).symm.trans (hadjT.symm.reachable.trans (hub'.mono hle))
          · exact absurd (hdiff.mp hub' hwb') (by simp)
        refine Connected.mk fun y₁ y₂ => ?_
        have hto_b (y : V) : HT.Reachable y b := by
          obtain ⟨r, hrR, hyr⟩ := hrf.2.1 y
          simp only [Finset.mem_insert, Finset.mem_singleton] at hrR
          rcases hrR with rfl | rfl
          · exact (hyr.mono hle).trans hr_ab
          · exact hyr.mono hle
        exact (hto_b y₁).trans (hto_b y₂).symm
      have hT_card : Nat.card (fromEdgeSet (↑T.1 : Set (Sym2 V))).edgeSet + 1 = Nat.card V := by
        have hnd : (↑T.1 : Set (Sym2 V)) \ Sym2.diagSet = ↑T.1 :=
          sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he hed =>
            G.not_isDiag_of_mem_edgeSet (hT_sub he) hed)
        rw [edgeSet_fromEdgeSet, hnd, Nat.card_coe_set_eq, Set.ncard_coe_finset, T.2,
          Nat.card_eq_fintype_card]
        have h2 : Fintype.card {z : V // z ≠ a} = Fintype.card V - 1 := by
          have := Fintype.card_subtype_compl (fun z : V => z = a)
          simp only [Fintype.card_unique] at this; exact this
        have hpos : 1 ≤ Fintype.card V := by
          calc 1 ≤ ({a, b} : Finset V).card := by simp [Finset.card_pair hab]
            _ ≤ Fintype.card V := Finset.card_le_univ _
        omega
      have hT_mem : T ∈ G.spanningTrees a := (G.mem_spanningTrees_iff a).mpr
        ⟨hT_sub, isTree_iff_connected_and_card.mpr ⟨hT_conn, by exact_mod_cast hT_card⟩⟩
      let p := treePath ((G.mem_spanningTrees_iff a).mp hT_mem).2 a b
      have he_path : s(u, w) ∈ p.edges := by
        by_contra hnot_p
        have hreach_F : (fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable a b := ⟨p.transfer _ fun e he' => by
          have hmemT := ((edgeSet_fromEdgeSet (↑T.1 : Set (Sym2 V))).subset (p.edges_subset_edgeSet he')).1
          have hmemF : e ∈ F.1 := (Finset.mem_insert.mp hmemT).resolve_left (fun h => hnot_p (h ▸ he'))
          exact (edgeSet_fromEdgeSet (↑F.1 : Set (Sym2 V))).symm ▸ ⟨hmemF, G.not_isDiag_of_mem_edgeSet (hrf.1 hmemF)⟩⟩
        exact hab (hrf.2.2 a (by simp) b (by simp) hreach_F)
      have hdel_eq : (fromEdgeSet (↑T.1 : Set (Sym2 V))).deleteEdges {s(u, w)} = fromEdgeSet (↑F.1 : Set (Sym2 V)) := by
        ext y₁ y₂
        simp only [T, Finset.coe_insert, deleteEdges_adj, fromEdgeSet_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨heq | h1, hne⟩, hns⟩
          · exact absurd heq hns
          · exact ⟨h1, hne⟩
        · rintro ⟨h1, hne⟩
          exact ⟨⟨Or.inr h1, hne⟩, fun h => hnot_mem (h ▸ h1)⟩
      have hp_path : p.IsPath := treePath_isPath ((G.mem_spanningTrees_iff a).mp hT_mem).2 a b
      have hsign := walkEdgeSign_eq_indicator_diff ((G.mem_spanningTrees_iff a).mp hT_mem).2.isAcyclic
        p hp_path hua hub he_path
      rw [hdel_eq] at hsign
      dsimp only
      rw [dite_eq_left hnot_mem]
      unfold termF termT
      dsimp only
      rw [ite_eq_left ⟨hF, hadj, hdiff⟩]
      change _ = if hT' : T ∈ G.spanningTrees a then (∏ e ∈ T.1, c e) * walkEdgeSign u w (treePath ((G.mem_spanningTrees_iff a).mp hT').2 a b) else 0
      rw [dite_eq_left hT_mem, Finset.prod_insert hnot_mem, hsign]
      convert rfl
  -- Apply uniqueness of grounded harmonic equation Q_{a,b} v = rhs
  let uV : {z : V // z ∉ ({a, b} : Finset V)} → ℝ := fun z => φ z.val
  let uW : {z : V // z ∉ ({a, b} : Finset V)} → ℝ := fun z => W z.val
  have hQeq : G.weightedForestLapMatrix {a, b} c *ᵥ uV = G.weightedForestLapMatrix {a, b} c *ᵥ uW := by
    ext u
    have hu_ne : u.val ≠ a ∧ u.val ≠ b := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using u.property
    have hlap_diff (f : V → ℝ) (hfa : f a = 0) (hfb : f b = 1)
        (hfH : ∑ w : V, (if G.Adj u.val w then c s(u.val, w) * (f u.val - f w) else 0) = 0) :
        (G.weightedForestLapMatrix {a, b} c *ᵥ (fun z : {z : V // z ∉ ({a, b} : Finset V)} => f z.val)) u =
        (if G.Adj u.val b then c s(u.val, b) else 0) := by
      have hsum_eq :
          (G.weightedForestLapMatrix {a, b} c *ᵥ (fun z : {z : V // z ∉ ({a, b} : Finset V)} => f z.val)) u =
          ∑ w : V, (if G.Adj u.val w then c s(u.val, w) * (f u.val - f w) else 0) +
          (if G.Adj u.val a then c s(u.val, a) * f a else 0) +
          (if G.Adj u.val b then c s(u.val, b) * f b else 0) := by
        simp only [Matrix.mulVec, dotProduct, weightedForestLapMatrix_apply]
        have hdiag : (∑ z : {z : V // z ∉ ({a, b} : Finset V)},
            (if u = z then ∑ e ∈ G.incidenceFinset u.val, c e
              else if G.Adj u.val z.val then -c s(u.val, z.val) else 0) * f z.val) =
            (∑ e ∈ G.incidenceFinset u.val, c e) * f u.val -
            ∑ z ∈ Finset.univ.filter (fun w : V => w ∉ ({a, b} : Finset V)),
              (if G.Adj u.val z then c s(u.val, z) * f z else 0) := by
          have hsplit : ∀ z : {z : V // z ∉ ({a, b} : Finset V)},
              (if u = z then ∑ e ∈ G.incidenceFinset u.val, c e
                else if G.Adj u.val z.val then -c s(u.val, z.val) else 0) * f z.val =
              (if u = z then (∑ e ∈ G.incidenceFinset u.val, c e) * f u.val else 0) -
              (if G.Adj u.val z.val then c s(u.val, z.val) * f z.val else 0) := by
            intro z
            by_cases huz : u = z
            · subst huz; simp
            · simp [huz]; split_ifs <;> ring
          simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          congr 1
          refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
          · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩
          · intro z₁ _ z₂ _ h; exact Subtype.ext h
          · intro w hw; exact ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
          · intro z _; rfl
        have hinc : ∑ e ∈ G.incidenceFinset u.val, c e =
            ∑ w : V, (if G.Adj u.val w then c s(u.val, w) else 0) := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_nbij'
            (fun w => s(u.val, w))
            (fun e => if h : ∃ w : V, G.Adj u.val w ∧ e = s(u.val, w) then h.choose else u.val)
            ?_ ?_ ?_ ?_ ?_).symm
          · intro w hw
            exact G.mem_incidenceFinset.mpr
              (G.mk'_mem_incidenceSet_left_iff.mpr (Finset.mem_filter.mp hw).2)
          · intro e he
            have hinc' := G.mem_incidenceFinset.mp he
            obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hinc'.2
            have hadj : G.Adj u.val w := G.mk'_mem_incidenceSet_left_iff.mp (hw ▸ hinc')
            have hex : ∃ w' : V, G.Adj u.val w' ∧ e = s(u.val, w') := ⟨w, hadj, hw⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dite_eq_left hex]; exact hex.choose_spec.1⟩
          · intro w hw
            have hadj := (Finset.mem_filter.mp hw).2
            have hex : ∃ w' : V, G.Adj u.val w' ∧ s(u.val, w) = s(u.val, w') := ⟨w, hadj, rfl⟩
            rw [dite_eq_left hex]
            rcases Sym2.eq_iff.mp hex.choose_spec.2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm
            · exact absurd h1 hex.choose_spec.1.ne
          · intro e he
            have hinc' := G.mem_incidenceFinset.mp he
            obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hinc'.2
            have hadj : G.Adj u.val w := G.mk'_mem_incidenceSet_left_iff.mp (hw ▸ hinc')
            have hex : ∃ w' : V, G.Adj u.val w' ∧ e = s(u.val, w') := ⟨w, hadj, hw⟩
            rw [dite_eq_left hex]
            exact hex.choose_spec.2.symm
          · intro _ _; rfl
        rw [hdiag, hinc]
        have hsub_pair :
            ∑ w : V, (if G.Adj u.val w then c s(u.val, w) * f w else 0) =
            (∑ w ∈ Finset.univ.filter (fun w : V => w ∉ ({a, b} : Finset V)),
              (if G.Adj u.val w then c s(u.val, w) * f w else 0)) +
            (if G.Adj u.val a then c s(u.val, a) * f a else 0) +
            (if G.Adj u.val b then c s(u.val, b) * f b else 0) := by
          have := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun w : V => w ∉ ({a, b} : Finset V))
            (fun w : V => if G.Adj u.val w then c s(u.val, w) * f w else 0)).symm
          rw [this]
          have hpair : Finset.univ.filter (fun w : V => ¬ w ∉ ({a, b} : Finset V)) = {a, b} := by
            ext w; simp; tauto
          rw [hpair, Finset.sum_pair hab, add_assoc]
        have hdist :
            ∑ w : V, (if G.Adj u.val w then c s(u.val, w) * (f u.val - f w) else 0) =
            (∑ w : V, (if G.Adj u.val w then c s(u.val, w) else 0)) * f u.val -
            ∑ w : V, (if G.Adj u.val w then c s(u.val, w) * f w else 0) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
        linarith
      rw [hsum_eq, hfH, hfa, hfb]; simp
    rw [hlap_diff φ hVa hVb (hHarm u.val hu_ne.1 hu_ne.2),
        hlap_diff W hWa hWb (hHarmW u.val hu_ne.1 hu_ne.2)]
  have heq_int := G.weightedForestLapMatrix_mulVec_injective {a, b} hconn ⟨a, by simp⟩ c hc_pos hQeq
  have hVv_eq_Wv : φ v = W v := by
    by_cases hv : v ∈ ({a, b} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [hVa, hWa]
      · rw [hVb, hWb]
    · exact congrFun heq_int ⟨v, hv⟩
  rw [hVv_eq_Wv, mul_div_cancel₀ _ hfs_pos.ne']

end SimpleGraph
