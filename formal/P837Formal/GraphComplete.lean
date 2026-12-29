import P837Formal.Graph
import P837Formal.MatrixTree.Weighted

/-!
# Bridging the concrete graph `G` to Kirchhoff's Matrix-Tree Theorem & `eq:strict`

Connects the explicit 9-vertex, 16-edge graph from `P837Formal.Graph` to Mathlib's
`SimpleGraph (Fin 9)` and `SimpleGraph.spanningTrees`:
- `GSimple : SimpleGraph (Fin 9)` with exact edge list matching `paper.tex` Section 2
- `GSimple_reducedLapMatrix_eq`: matches `Graph.laplacianRed` (deleting vertex `9`, index `8`)
- `card_spanningTrees_G`: **`(GSimple.spanningTrees 8).card = 3785`** (pure Matrix-Tree theorem!)
- `edgeFinset_card_G`: `GSimple.edgeFinset.card = 16`
- `GSimple_connected`: `GSimple.Connected`
- `symanzikPoly_G_homog`: `Ψ_G(t·x) = t^8 · Ψ_G(x)` (8 loops!)
- `strict_power_counting`: **`∀ S ⊆ Fin 16, S.Nonempty → S ≠ univ → S.card < 2 * (9 - compCount S)`**
  (i.e. `|S| > 2 h(S)` for every nonempty proper edge subset `S ⊂neq E(G)`, Eq. `eq:strict`!).
-/

namespace P837Formal.GraphComplete

open P837Formal.Graph

/-- The Brown–Schnetz graph `G` as a Mathlib `SimpleGraph (Fin 9)`. -/
def GSimple : SimpleGraph (Fin 9) where
  Adj u v := adjBool u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun v h => by revert v h; decide⟩

instance : DecidableRel GSimple.Adj := fun u v => inferInstanceAs (Decidable (adjBool u v = true))

/-- The 16 edges as unordered pairs `Sym2 (Fin 9)`. -/
def edgeSym2 (e : Fin 16) : Sym2 (Fin 9) := s((edge e).1, (edge e).2)

theorem edgeSym2_injective : Function.Injective edgeSym2 := by
  decide

theorem mem_edgeSet_iff (e : Sym2 (Fin 9)) :
    e ∈ GSimple.edgeSet ↔ ∃ i : Fin 16, edgeSym2 i = e := by
  induction e using Sym2.ind with
  | _ u v =>
    change adjBool u v = true ↔ ∃ i : Fin 16, s((edge i).1, (edge i).2) = s(u, v)
    revert u v; decide

theorem edgeFinset_card_G : GSimple.edgeFinset.card = 16 := by
  have heq : GSimple.edgeFinset = Finset.univ.image edgeSym2 := by
    ext e
    simp [SimpleGraph.mem_edgeFinset, mem_edgeSet_iff]
  rw [heq, Finset.card_image_of_injective _ edgeSym2_injective, Finset.card_fin]

/-- Equivalence between `{v : Fin 9 // v ≠ 8}` and `Fin 8`. -/
def neEightEquiv : {v : Fin 9 // v ≠ 8} ≃ Fin 8 where
  toFun v := ⟨v.val.val, by
    have := v.val.isLt
    have hne : v.val.val ≠ 8 := fun h => v.property (Fin.ext h)
    omega⟩
  invFun i := ⟨⟨i.val, by omega⟩, fun h => by
    have := congrArg Fin.val h; simp at this; omega⟩
  left_inv v := by apply Subtype.ext; apply Fin.ext; rfl
  right_inv i := by apply Fin.ext; rfl

/-- The reduced Laplacian of `GSimple` (rooted at vertex `9`, index `8`) agrees entrywise
with `P837Formal.Graph.laplacianRed`. -/
theorem GSimple_reducedLapMatrix_eq :
    (GSimple.reducedLapMatrix ℚ 8).submatrix neEightEquiv.symm neEightEquiv.symm =
      laplacianRed := by
  ext i j
  rw [Matrix.submatrix_apply, SimpleGraph.reducedLapMatrix, Matrix.submatrix_apply,
    SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  have hdeg : ∀ k : Fin 8, (GSimple.degree (neEightEquiv.symm k).val : ℤ) =
      (deg k.castSucc : ℤ) := by
    intro k
    have hsum : GSimple.degree (neEightEquiv.symm k).val = deg k.castSucc := by
      fin_cases k <;> decide
    exact congrArg (Nat.cast : ℕ → ℤ) hsum
  rw [laplacianRed_matches_edges]
  by_cases hij : i = j
  · subst hij
    have hnotadj : ¬ GSimple.Adj (neEightEquiv.symm i).val (neEightEquiv.symm i).val :=
      GSimple.loopless.irrefl _
    simp only [Matrix.diagonal_apply_eq, hnotadj, ↓reduceIte, sub_zero,
      SimpleGraph.degree]
    have h1 := hdeg i
    rw [SimpleGraph.degree] at h1
    exact_mod_cast h1
  · have hne : (neEightEquiv.symm i).val ≠ (neEightEquiv.symm j).val :=
      fun h => hij (neEightEquiv.symm.injective (Subtype.ext h))
    simp only [Matrix.diagonal_apply_ne _ hne, hij, ↓reduceIte, zero_sub]
    have hval : (neEightEquiv.symm i).val = i.castSucc ∧ (neEightEquiv.symm j).val = j.castSucc :=
      ⟨Fin.ext rfl, Fin.ext rfl⟩
    rw [hval.1, hval.2]
    change -(if adjBool i.castSucc j.castSucc = true then (1 : ℚ) else 0) =
      if adjBool i.castSucc j.castSucc = true then -1 else 0
    split_ifs <;> ring

/-- **The Brown–Schnetz graph `G` has exactly 3,785 spanning trees.**
Proved by applying Kirchhoff's Matrix-Tree Theorem (`det_reducedLapMatrix_eq_card_spanningTrees`)
to `Graph.det_laplacianRed = 3785` (zero tree enumeration!). -/
theorem card_spanningTrees_G : (GSimple.spanningTrees 8).card = 3785 := by
  classical
  have hdet : (GSimple.reducedLapMatrix ℚ 8).det = 3785 := by
    have := congrArg Matrix.det GSimple_reducedLapMatrix_eq
    rw [Matrix.det_submatrix_equiv_self neEightEquiv.symm] at this
    rw [this, det_laplacianRed]
  have hmt := GSimple.det_reducedLapMatrix_eq_card_spanningTrees ℚ 8
  have hfilt : (GSimple.spanningTrees 8) =
      Finset.univ.filter (fun S : {s : Finset (Sym2 (Fin 9)) // s.card = Fintype.card {v : Fin 9 // v ≠ 8}} =>
        ↑S.1 ⊆ GSimple.edgeSet ∧ (SimpleGraph.fromEdgeSet (↑S.1 : Set (Sym2 (Fin 9)))).IsTree) := by
    ext T
    rw [GSimple.mem_spanningTrees_iff 8, Finset.mem_filter]
    simp
  have hcast : ((GSimple.spanningTrees 8).card : ℚ) = (3785 : ℚ) := by
    rw [hfilt, ← hmt, hdet]
  exact_mod_cast hcast

/-- `G` has at least one spanning tree (indeed 3,785!). -/
theorem spanningTrees_G_nonempty : (GSimple.spanningTrees 8).Nonempty := by
  rw [← Finset.card_pos, card_spanningTrees_G]
  omega

/-- `G` is connected (follows immediately from having a spanning tree!). -/
theorem GSimple_connected : GSimple.Connected := by
  obtain ⟨T, hT⟩ := spanningTrees_G_nonempty
  have ⟨hsub, htree⟩ := (GSimple.mem_spanningTrees_iff 8).mp hT
  exact htree.connected.mono (SimpleGraph.fromEdgeSet_mono hsub |>.trans
    (SimpleGraph.fromEdgeSet_edgeSet GSimple).le)

/-- `Ψ_G(x)` is homogeneous of degree `8` (`16 - (9 - 1) = 8` loops). -/
theorem symanzikPoly_G_homog {R : Type*} [CommSemiring R] (t : R) (x : Sym2 (Fin 9) → R) :
    GSimple.symanzikPoly 8 (fun e => t * x e) = t ^ 8 * GSimple.symanzikPoly 8 x := by
  have h := GSimple.symanzikPoly_homog 8 t x
  have hcard : Fintype.card {v : Fin 9 // v ≠ 8} = 8 := by decide
  rw [edgeFinset_card_G, hcard] at h
  simpa using h

/-- Helper: carry-free addition of disjoint bitmasks agrees with bitwise OR on every bit. -/
private theorem testBit_add_of_and_zero (a b i : ℕ) (h : a &&& b = 0) :
    (a + b).testBit i = (a.testBit i || b.testBit i) := by
  induction i generalizing a b with
  | zero =>
    have h0 := congrArg (fun n => n.testBit 0) h
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    simp only [Nat.testBit_zero] at h0 ⊢
    have hmod : a % 2 = 0 ∨ b % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
    rcases hmod with ha | hb
    · simp [Nat.add_mod, ha]
    · simp [Nat.add_mod, hb]
  | succ i ih =>
    have h0 := congrArg (fun n => n.testBit 0) h
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all <;> omega
    have hdisj' : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have hk := congrArg (fun n => n.testBit (k + 1)) h
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hk
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hk
    rw [Nat.testBit_succ, hdiv, ih (a / 2) (b / 2) hdisj', Nat.testBit_succ, Nat.testBit_succ]

/-- Helper: bit `i` of `∑_{j ∈ s} 2^j` is set iff `i ∈ s`. -/
private theorem testBit_sum_two_pow_finset (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, 2 ^ j).testBit i = decide (i ∈ s) := by
  induction s using Finset.cons_induction generalizing i with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have hdisj : (2 ^ a) &&& (∑ j ∈ s, 2 ^ j) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow, ih k, Nat.zero_testBit]
      by_cases hka : a = k
      · subst hka; simp [ha]
      · simp [hka]
    rw [testBit_add_of_and_zero _ _ i hdisj, Nat.testBit_two_pow, ih i]
    by_cases hia : a = i
    · subst hia; simp [ha]
    · have hne : i ≠ a := Ne.symm hia
      simp [hia, hne]

/-- Helper: `Finset.card (univ.filter p)` equals `(List.finRange n).countP p`. -/
private theorem card_filter_eq_countP_fin {n : ℕ} (p : Fin n → Bool) :
    ((Finset.univ : Finset (Fin n)).filter fun i => p i = true).card =
      (List.finRange n).countP p := by
  have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

/-- **Exact strict power-counting inequality (`paper.tex` Eq. `eq:strict`).**
For every nonempty proper edge subset `S ⊂neq E(G)`, let `C` be the set of connected
components of the spanning subgraph `(Fin 9, S)`. Then `|S| + 2 * |C| < 18`, i.e.,
`|S| > 2 * (|S| + |C| - 9) = 2 * h(S)`! -/
theorem strict_power_counting (S : Finset (Fin 16))
    (hS_ne : S.Nonempty) (hS_prop : S ≠ Finset.univ) :
    let H : SimpleGraph (Fin 9) := SimpleGraph.fromEdgeSet (↑(S.image edgeSym2) : Set (Sym2 (Fin 9)))
    S.card < 2 * (9 - Nat.card H.ConnectedComponent) := by
  classical
  intro H
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let supp (c : H.ConnectedComponent) : Finset (Fin 9) :=
    Finset.univ.filter fun v => H.connectedComponentMk v = c
  have hsum_v : ∑ c : H.ConnectedComponent, (supp c).card = 9 := by
    have hdisj : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint supp := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
      exact (Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2
    rw [← Finset.card_biUnion hdisj]
    have hcov : Finset.univ.biUnion supp = (Finset.univ : Finset (Fin 9)) := by
      ext v; simp [supp]
    rw [hcov, Finset.card_fin]
  let eComp (e : Fin 16) : H.ConnectedComponent := H.connectedComponentMk (edge e).1
  let eSet (c : H.ConnectedComponent) : Finset (Fin 16) := S.filter fun e => eComp e = c
  have hsum_e : ∑ c : H.ConnectedComponent, (eSet c).card = S.card := by
    have hdisj : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint eSet := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ => hne ?_
      exact (Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2
    rw [← Finset.card_biUnion hdisj]
    have hcov : Finset.univ.biUnion eSet = S := by
      ext e; simp [eSet]
    rw [hcov]
  have h_endpoints_same (e : Fin 16) (he : e ∈ S) :
      H.connectedComponentMk (edge e).1 = H.connectedComponentMk (edge e).2 := by
    apply SimpleGraph.ConnectedComponent.eq.mpr
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he, rfl⟩), (edges_ordered e).ne⟩
  have hbit_supp (c : H.ConnectedComponent) (v : Fin 9) :
      (∑ w ∈ supp c, 2 ^ w.val).testBit v.val = true ↔ v ∈ supp c := by
    have hsum_eq : (∑ w ∈ supp c, 2 ^ w.val) = ∑ i ∈ (supp c).image Fin.val, 2 ^ i := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
    rw [hsum_eq, testBit_sum_two_pow_finset]
    simp only [decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hav⟩; rwa [← Fin.ext hav]
    · intro hv; exact ⟨v, hv, rfl⟩
  have h_eSet_le_induced (c : H.ConnectedComponent) :
      (eSet c).card ≤ inducedEdgeCount (∑ v ∈ supp c, 2 ^ v.val) := by
    let m := ∑ v ∈ supp c, 2 ^ v.val
    change (eSet c).card ≤ inducedEdgeCount m
    unfold inducedEdgeCount
    rw [← card_filter_eq_countP_fin]
    have hsub : eSet c ⊆ Finset.univ.filter fun e : Fin 16 =>
        (m.testBit (edge e).1.val && m.testBit (edge e).2.val) = true := by
      intro e he
      have ⟨heS, hec⟩ := Finset.mem_filter.mp he
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Bool.and_eq_true, m, hbit_supp]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hec⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_endpoints_same e heS).symm.trans hec⟩⟩
    exact Finset.card_le_card hsub
  have hcomp_bound (c : H.ConnectedComponent) (hv2 : 2 ≤ (supp c).card) (hv8 : (supp c).card ≤ 8) :
      (eSet c).card + 3 ≤ 2 * (supp c).card := by
    let m := ∑ v ∈ supp c, 2 ^ v.val
    have hm_lt : m < 512 := by
      have hsub : m ≤ ∑ v : Fin 9, 2 ^ v.val :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have htot : (∑ v : Fin 9, 2 ^ v.val) = 511 := by decide
      omega
    have hpop : maskPopCount m = (supp c).card := by
      unfold maskPopCount
      rw [← card_filter_eq_countP_fin]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, m, hbit_supp]
    have hbd := induced_edge_bound_all ⟨m, hm_lt⟩ (by rw [hpop]; exact hv2)
      (by rw [hpop]; exact hv8)
    rw [hpop] at hbd
    have hle : (eSet c).card ≤ inducedEdgeCount m := h_eSet_le_induced c
    change inducedEdgeCount m ≤ 2 * (supp c).card - 3 at hbd
    omega
  rw [Nat.card_eq_fintype_card, ← hsum_e]
  have hcard_eq : 9 - Fintype.card H.ConnectedComponent =
      ∑ c : H.ConnectedComponent, ((supp c).card - 1) := by
    have hpos : ∀ c : H.ConnectedComponent, 1 ≤ (supp c).card := by
      intro c
      obtain ⟨v, hv⟩ := c.nonempty_supp
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have := Finset.sum_tsub_distrib (s := (Finset.univ : Finset H.ConnectedComponent))
      (f := fun c => (supp c).card) (g := fun _ => 1) (fun c _ => hpos c)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum_v] at this
    exact this.symm
  rw [hcard_eq, Finset.mul_sum]
  obtain ⟨e0, he0⟩ := hS_ne
  refine Finset.sum_lt_sum ?_ ⟨eComp e0, Finset.mem_univ _, ?_⟩
  · intro c _
    have hpos : 1 ≤ (supp c).card := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    by_cases hv1 : (supp c).card = 1
    · have hempty : eSet c = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have ⟨heS, hec⟩ := Finset.mem_filter.mp he
        have h1 : (edge e).1 ∈ supp c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hec⟩
        have h2 : (edge e).2 ∈ supp c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_endpoints_same e heS).symm.trans hec⟩
        have : 2 ≤ (supp c).card := Finset.one_lt_card.mpr ⟨_, h1, _, h2, (edges_ordered e).ne⟩
        omega
      rw [hempty]; simp
    · by_cases hv9 : (supp c).card = 9
      · have he_le := proper_full_bound S hS_prop
        have : (eSet c).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      · have hv8 : (supp c).card ≤ 8 := by
          have : (supp c).card ≤ 9 := by
            calc (supp c).card ≤ (Finset.univ : Finset (Fin 9)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = 9 := Finset.card_fin 9
          omega
        have := hcomp_bound c (by omega) hv8
        omega
  · have hv2 : 2 ≤ (supp (eComp e0)).card := by
      have h1 : (edge e0).1 ∈ supp (eComp e0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have h2 : (edge e0).2 ∈ supp (eComp e0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_endpoints_same e0 he0).symm⟩
      exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, (edges_ordered e0).ne⟩
    by_cases hv9 : (supp (eComp e0)).card = 9
    · have he_le := proper_full_bound S hS_prop
      have : (eSet (eComp e0)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    · have hv8 : (supp (eComp e0)).card ≤ 8 := by
        have : (supp (eComp e0)).card ≤ 9 := by
          calc (supp (eComp e0)).card ≤ (Finset.univ : Finset (Fin 9)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = 9 := Finset.card_fin 9
        omega
      have := hcomp_bound (eComp e0) hv2 hv8
      omega

end P837Formal.GraphComplete
