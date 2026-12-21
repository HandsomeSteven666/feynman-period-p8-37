import P837Formal.GraphComplete

/-!
# Greedy Kruskal Spanning Forest Monomials (`paper.tex` Section 2.1)

For every ordering `σ : Equiv.Perm (Fin 16)` of the 16 edges of `G`, builds the greedy
forest `greedy σ k` on the first `k` edges `S_k = {σ 0, …, σ (k-1)}`:
- `greedy_isAcyclic`: every `greedy σ k` is acyclic.
- `greedy_reachable_iff`: `greedy σ k` has the same connected components as `S_k`.
- `greedyTree_mem_spanningTrees`: `T_σ := greedy σ 16` is a spanning tree of `G`!
- `greedy_exponent_bound`: for every `j : Fin 15`,
  `2 * (S_{j+1} \ T_σ).card ≤ j` (by `GraphComplete.strict_power_counting`, Eq. `eq:strict`!),
  so on `(0, 1)^{15}` the factor `∏_{j=0}^{14} t_j^{j - 2 * h(S_{j+1})}` is bounded above by `1`!
-/

namespace P837Formal.GreedyForest

open P837Formal.Graph P837Formal.GraphComplete SimpleGraph

/-- The subgraph of `Fin 9` formed by a finset of edge indices `E : Finset (Fin 16)`. -/
def subG (E : Finset (Fin 16)) : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet (↑(E.image edgeSym2) : Set (Sym2 (Fin 9)))

/-- First `k` edges under ordering `σ : Equiv.Perm (Fin 16)`. -/
def prefixEdges (σ : Equiv.Perm (Fin 16)) (k : ℕ) : Finset (Fin 16) :=
  Finset.univ.filter fun e => (σ.symm e).val < k

/-- Greedy Kruskal forest on the first `k` edges under ordering `σ`. -/
noncomputable def greedy (σ : Equiv.Perm (Fin 16)) : ℕ → Finset (Fin 16)
  | 0 => ∅
  | k + 1 =>
    if hk : k < 16 then
      @ite _ ((subG (greedy σ k)).Reachable (Graph.edge (σ ⟨k, hk⟩)).1 (Graph.edge (σ ⟨k, hk⟩)).2)
        (Classical.propDecidable _) (greedy σ k) (insert (σ ⟨k, hk⟩) (greedy σ k))
    else greedy σ k

theorem greedy_succ_of_reach (σ : Equiv.Perm (Fin 16)) {k : ℕ} (hk : k < 16)
    (hr : (subG (greedy σ k)).Reachable (Graph.edge (σ ⟨k, hk⟩)).1 (Graph.edge (σ ⟨k, hk⟩)).2) :
    greedy σ (k + 1) = greedy σ k := by
  simp only [greedy, dite_eq_left hk]
  exact ite_eq_left hr

theorem greedy_succ_of_not_reach (σ : Equiv.Perm (Fin 16)) {k : ℕ} (hk : k < 16)
    (hr : ¬ (subG (greedy σ k)).Reachable (Graph.edge (σ ⟨k, hk⟩)).1 (Graph.edge (σ ⟨k, hk⟩)).2) :
    greedy σ (k + 1) = insert (σ ⟨k, hk⟩) (greedy σ k) := by
  simp only [greedy, dite_eq_left hk]
  exact ite_eq_right hr

theorem greedy_succ_of_ge (σ : Equiv.Perm (Fin 16)) {k : ℕ} (hk : ¬ k < 16) :
    greedy σ (k + 1) = greedy σ k := by
  simp only [greedy, dite_eq_right hk]

theorem greedy_subset_prefix (σ : Equiv.Perm (Fin 16)) (k : ℕ) :
    greedy σ k ⊆ prefixEdges σ k := by
  induction k with
  | zero => simp [greedy, prefixEdges]
  | succ k ih =>
    by_cases hk : k < 16
    · by_cases hr : (subG (greedy σ k)).Reachable (Graph.edge (σ ⟨k, hk⟩)).1 (Graph.edge (σ ⟨k, hk⟩)).2
      · rw [greedy_succ_of_reach σ hk hr]
        intro x hx; have := ih hx
        simp only [prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; omega
      · rw [greedy_succ_of_not_reach σ hk hr]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxf
        · simp only [prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]; omega
        · have := ih hxf
          simp only [prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; omega
    · rw [greedy_succ_of_ge σ hk]
      intro x hx; have := ih hx
      simp only [prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; omega

theorem greedy_mono (σ : Equiv.Perm (Fin 16)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    greedy σ k₁ ⊆ greedy σ k₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    by_cases hm : m < 16
    · by_cases hr : (subG (greedy σ m)).Reachable (Graph.edge (σ ⟨m, hm⟩)).1 (Graph.edge (σ ⟨m, hm⟩)).2
      · rw [greedy_succ_of_reach σ hm hr]; exact ih
      · rw [greedy_succ_of_not_reach σ hm hr]; exact ih.trans (Finset.subset_insert _ _)
    · rw [greedy_succ_of_ge σ hm]; exact ih

/-- Any edge added after step `k` lies outside `prefixEdges σ k`, so `greedy m ∩ prefix k = greedy k`. -/
theorem greedy_inter_prefix (σ : Equiv.Perm (Fin 16)) {k m : ℕ} (hkm : k ≤ m) :
    greedy σ m ∩ prefixEdges σ k = greedy σ k := by
  induction hkm with
  | refl =>
    exact Finset.inter_eq_left.mpr (greedy_subset_prefix σ k)
  | @step n hkn ih =>
    by_cases hn : n < 16
    · by_cases hr : (subG (greedy σ n)).Reachable (Graph.edge (σ ⟨n, hn⟩)).1 (Graph.edge (σ ⟨n, hn⟩)).2
      · rw [greedy_succ_of_reach σ hn hr, ih]
      · rw [greedy_succ_of_not_reach σ hn hr]
        have hnot : σ ⟨n, hn⟩ ∉ prefixEdges σ k := by
          simp only [prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact Nat.not_lt.mpr hkn
        rw [Finset.insert_inter_of_notMem hnot, ih]
    · rw [greedy_succ_of_ge σ hn, ih]

/-- If `e₀ ∈ p.edges` and `p.edges.Nodup`, then `p` splits as `p₁.append (.cons hadj p₂)`
with `s(x, y) = e₀` and `e₀ ∉ p₁.edges` and `e₀ ∉ p₂.edges`. -/
private theorem split_walk_at_edge {V : Type*} {H' : SimpleGraph V} {e₀ : Sym2 V}
    {u w : V} (p : H'.Walk u w) (hnd : p.edges.Nodup) (hmem : e₀ ∈ p.edges) :
    ∃ (x y : V) (_ : H'.Adj x y) (p₁ : H'.Walk u x) (p₂ : H'.Walk y w),
      s(x, y) = e₀ ∧ e₀ ∉ p₁.edges ∧ e₀ ∉ p₂.edges := by
  induction p with
  | nil => simp at hmem
  | @cons u₁ u₂ u₃ hadj₁ rest ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with he | hrest
    · exact ⟨u₁, u₂, hadj₁, .nil, rest, he.symm, by simp, he ▸ hnd.1⟩
    · obtain ⟨x, y, hadj, p₁, p₂, hxy, h1, h2⟩ := ih hnd.2 hrest
      have hne : e₀ ≠ s(u₁, u₂) := fun h => hnd.1 (h ▸ hrest)
      refine ⟨x, y, hadj, .cons hadj₁ p₁, p₂, hxy, ?_, h2⟩
      simp [hne, h1]

/-- Adding an edge between two vertices in distinct connected components preserves acyclicity. -/
private theorem isAcyclic_sup_edge {V : Type*} (H : SimpleGraph V) (hH : H.IsAcyclic)
    {a b : V} (hnot : ¬ H.Reachable a b) :
    (SimpleGraph.fromEdgeSet (H.edgeSet ∪ {s(a, b)})).IsAcyclic := by
  let H' := SimpleGraph.fromEdgeSet (H.edgeSet ∪ {s(a, b)})
  have reach_of_avoid : ∀ {u w : V} (r : H'.Walk u w),
      s(a, b) ∉ r.edges → H.Reachable u w := by
    intro u w r hr
    induction r with
    | nil => exact Reachable.refl _
    | @cons u₁ u₂ u₃ hadj₁ r₁ ih =>
      have hne : s(u₁, u₂) ≠ s(a, b) := fun h => hr (by simp [h])
      have h1 : s(u₁, u₂) ∈ H'.edgeSet := hadj₁
      rw [show H' = fromEdgeSet _ from rfl, edgeSet_fromEdgeSet] at h1
      have hmemH : H.Adj u₁ u₂ := h1.1.resolve_right hne
      exact hmemH.reachable.trans (ih fun h => hr (by simp [h]))
  intro v p hp
  by_cases hmem : s(a, b) ∈ p.edges
  · obtain ⟨x, y, _, p₁, p₂, hxy, h1, h2⟩ := split_walk_at_edge p hp.edges_nodup hmem
    have hrx : H.Reachable v x := reach_of_avoid p₁ h1
    have hry : H.Reachable y v := reach_of_avoid p₂ h2
    have hreach_yx : H.Reachable y x := hry.trans hrx
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hreach_yx.symm
    · exact hnot hreach_yx
  · have hlift : ∀ {u w : V} (r : H'.Walk u w), s(a, b) ∉ r.edges →
        ∃ r₀ : H.Walk u w, r₀.edges = r.edges ∧ r₀.support = r.support := by
      intro u w r hr
      induction r with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | @cons u₁ u₂ u₃ _ r₁ ih =>
        have hne : s(u₁, u₂) ≠ s(a, b) := fun h => hr (by simp [h])
        have h1 : s(u₁, u₂) ∈ H'.edgeSet := ‹H'.Adj u₁ u₂›
        rw [show H' = fromEdgeSet _ from rfl, edgeSet_fromEdgeSet] at h1
        have hmemH : H.Adj u₁ u₂ := h1.1.resolve_right hne
        obtain ⟨r₀, he, hs⟩ := ih fun h => hr (by simp [h])
        exact ⟨.cons hmemH r₀, by simp [he], by simp [hs]⟩
    obtain ⟨p₀, he, hs⟩ := hlift p hmem
    refine hH p₀ ⟨⟨⟨by rw [he]; exact hp.edges_nodup⟩, ?_⟩, ?_⟩
    · intro hnil
      have hlen := congrArg List.length he
      rw [hnil, Walk.edges_nil, List.length_nil] at hlen
      have := hp.three_le_length
      rw [Walk.length_edges] at hlen
      omega
    · rw [show p₀.support.tail = p.support.tail from congrArg List.tail hs]
      exact hp.support_nodup

private theorem subG_insert_eq (E : Finset (Fin 16)) (e : Fin 16) :
    subG (insert e E) = SimpleGraph.fromEdgeSet ((subG E).edgeSet ∪ {edgeSym2 e}) := by
  ext u v
  simp only [subG, fromEdgeSet_adj, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
    Finset.image_insert, Finset.coe_insert, Set.mem_insert_iff, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, hne⟩
    refine ⟨?_, hne⟩
    rcases h1 with heq | hE
    · exact Or.inr heq
    · refine Or.inl ⟨hE, ?_⟩
      simp [hne]
  · rintro ⟨h1, hne⟩
    refine ⟨?_, hne⟩
    rcases h1 with ⟨hE, _⟩ | heq
    · exact Or.inr hE
    · exact Or.inl heq

theorem greedy_isAcyclic (σ : Equiv.Perm (Fin 16)) (k : ℕ) :
    (subG (greedy σ k)).IsAcyclic := by
  induction k with
  | zero =>
    intro v p hp
    have hlen := hp.three_le_length
    cases p with
    | nil => simp at hlen
    | cons hadj _ =>
      change (fromEdgeSet (↑((∅ : Finset (Fin 16)).image edgeSym2) : Set (Sym2 (Fin 9)))).Adj _ _ at hadj
      rw [fromEdgeSet_adj] at hadj
      simp at hadj
  | succ k ih =>
    by_cases hk : k < 16
    · by_cases hr : (subG (greedy σ k)).Reachable (Graph.edge (σ ⟨k, hk⟩)).1 (Graph.edge (σ ⟨k, hk⟩)).2
      · rw [greedy_succ_of_reach σ hk hr]; exact ih
      · rw [greedy_succ_of_not_reach σ hk hr, subG_insert_eq]
        exact isAcyclic_sup_edge (subG (greedy σ k)) ih hr
    · rw [greedy_succ_of_ge σ hk]; exact ih

theorem greedy_reachable_iff (σ : Equiv.Perm (Fin 16)) (k : ℕ) (u v : Fin 9) :
    (subG (greedy σ k)).Reachable u v ↔ (subG (prefixEdges σ k)).Reachable u v := by
  constructor
  · intro hr
    refine hr.mono ?_
    refine SimpleGraph.fromEdgeSet_mono ?_
    exact Finset.coe_subset.mpr (Finset.image_subset_image (greedy_subset_prefix σ k))
  · induction k generalizing u v with
    | zero =>
      have : prefixEdges σ 0 = ∅ := by ext e; simp [prefixEdges]
      rw [this, greedy]; exact id
    | succ k ih =>
      intro hr
      by_cases hk : k < 16
      · let e := σ ⟨k, hk⟩
        have hpref : prefixEdges σ (k + 1) = insert e (prefixEdges σ k) := by
          ext x
          simp only [prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, e]
          constructor
          · intro hx
            by_cases heq : (σ.symm x).val = k
            · left
              have hfx : σ.symm x = ⟨k, hk⟩ := Fin.ext heq
              have := congrArg σ hfx
              simpa using this
            · right; omega
          · rintro (rfl | hx)
            · simp
            · omega
        have h_adj_in : (subG (greedy σ (k + 1))).Reachable (Graph.edge e).1 (Graph.edge e).2 := by
          by_cases hreach : (subG (greedy σ k)).Reachable (Graph.edge e).1 (Graph.edge e).2
          · rw [greedy_succ_of_reach σ hk hreach]; exact hreach
          · rw [greedy_succ_of_not_reach σ hk hreach]
            refine SimpleGraph.Adj.reachable ?_
            change (fromEdgeSet _).Adj _ _
            rw [fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, Finset.mem_insert_self _ _, rfl⟩),
              (edges_ordered e).ne⟩
        have h_sub_reach : ∀ a b : Fin 9, (subG (prefixEdges σ k)).Reachable a b →
            (subG (greedy σ (k + 1))).Reachable a b := fun a b h =>
          (ih a b h).mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr
            (Finset.image_subset_image (greedy_mono σ (Nat.le_succ k)))))
        rw [hpref] at hr
        obtain ⟨p⟩ := hr
        induction p with
        | nil => exact Reachable.refl _
        | @cons a b c hadj _ ihp =>
          have hstep : (subG (greedy σ (k + 1))).Reachable a b := by
            rw [subG_insert_eq, fromEdgeSet_adj] at hadj
            rcases hadj.1 with hold | hnew
            · exact h_sub_reach a b (SimpleGraph.Adj.reachable hold)
            · have hnew' : s(a, b) = edgeSym2 e := Set.mem_singleton_iff.mp hnew
              rw [edgeSym2, Sym2.eq_iff] at hnew'
              rcases hnew' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h_adj_in
              · exact h_adj_in.symm
          exact hstep.trans ihp
      · have hpref : prefixEdges σ (k + 1) = prefixEdges σ k := by
          ext x
          simp only [prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          have := (σ.symm x).isLt
          omega
        rw [hpref] at hr
        rw [greedy_succ_of_ge σ hk]
        exact ih u v hr

/-- Helper: an acyclic subgraph `F` on `Fin 9` satisfies `F.card + |components(F)| = 9`. -/
theorem acyclic_card_add_components (F : Finset (Fin 16)) (hacyc : (subG F).IsAcyclic) :
    F.card + Nat.card (subG F).ConnectedComponent = 9 := by
  classical
  let H := subG F
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let vSet (c : H.ConnectedComponent) : Finset (Fin 9) := Finset.univ.filter (H.connectedComponentMk · = c)
  let eSet (c : H.ConnectedComponent) : Finset (Fin 16) :=
    F.filter fun e => H.connectedComponentMk (Graph.edge e).1 = c
  have h_end (e : Fin 16) (he : e ∈ F) :
      H.connectedComponentMk (Graph.edge e).1 = H.connectedComponentMk (Graph.edge e).2 := by
    refine ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable ?_)
    change (fromEdgeSet _).Adj _ _
    rw [fromEdgeSet_adj]
    exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he, rfl⟩), (edges_ordered e).ne⟩
  have hsum_v : ∑ c : H.ConnectedComponent, (vSet c).card = 9 := by
    have hd : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint vSet := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun v h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hd]
    have : Finset.univ.biUnion vSet = Finset.univ := by ext v; simp [vSet]
    rw [this, Finset.card_fin]
  have hsum_e : ∑ c : H.ConnectedComponent, (eSet c).card = F.card := by
    have hd : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint eSet := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun e h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hd]
    have : Finset.univ.biUnion eSet = F := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, eSet, Finset.mem_filter]
      exact ⟨fun ⟨_, he, _⟩ => he, fun he => ⟨_, he, rfl⟩⟩
    rw [this]
  have htree_c : ∀ c : H.ConnectedComponent, (eSet c).card + 1 = (vSet c).card := by
    intro c
    let Hc : SimpleGraph {v : Fin 9 // v ∈ vSet c} := H.induce (↑(vSet c) : Set (Fin 9))
    have hne_c : Nonempty {v : Fin 9 // v ∈ vSet c} := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
    have hconn_c : Hc.Connected := by
      refine @SimpleGraph.Connected.mk _ _ ?_ hne_c
      intro u w
      have hu := (Finset.mem_filter.mp u.property).2
      have hw := (Finset.mem_filter.mp w.property).2
      obtain ⟨p⟩ := ConnectedComponent.eq.mp (hu.trans hw.symm)
      have hp_in : ∀ v ∈ p.support, v ∈ (↑(vSet c) : Set (Fin 9)) := by
        intro v hv
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (ConnectedComponent.eq.mpr (p.takeUntil v hv).reachable.symm).trans hu⟩
      exact ⟨p.induce _ hp_in⟩
    have hacyc_c : Hc.IsAcyclic := fun v p hp =>
      hacyc (p.map (Embedding.induce (G := H) _).toHom) (hp.map (Embedding.induce (G := H) _).injective)
    have hcard := (SimpleGraph.IsTree.mk hconn_c hacyc_c).card_edgeFinset
    have heq_v : Fintype.card {v : Fin 9 // v ∈ vSet c} = (vSet c).card := Fintype.card_coe _
    have heq_e : Hc.edgeFinset.card = (eSet c).card := by
      have hinj : Function.Injective (fun e : Fin 16 => edgeSym2 e) := edgeSym2_injective
      rw [← Finset.card_map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩]
      rw [← Finset.card_image_of_injective (eSet c) hinj]
      congr 1
      ext s
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_edgeFinset,
        Finset.mem_image, eSet, Finset.mem_filter]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ a b =>
        have hHadj : H.Adj a.val b.val := he'
        change (fromEdgeSet _).Adj _ _ at hHadj
        rw [fromEdgeSet_adj] at hHadj
        obtain ⟨e, heF, heeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hHadj.1)
        refine ⟨e, ⟨heF, ?_⟩, heeq⟩
        have ha := (Finset.mem_filter.mp a.property).2
        have hmem1 : (Graph.edge e).1 ∈ s(a.val, b.val) := by
          rw [← heeq]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem1 with h1 | h2
        · rw [h1]; exact ha
        · rw [h2]; exact (Finset.mem_filter.mp b.property).2
      · rintro ⟨e, ⟨heF, hec⟩, rfl⟩
        have h1 : (Graph.edge e).1 ∈ vSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hec⟩
        have h2 : (Graph.edge e).2 ∈ vSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_end e heF).symm.trans hec⟩
        refine ⟨s(⟨(Graph.edge e).1, h1⟩, ⟨(Graph.edge e).2, h2⟩), ?_, rfl⟩
        show H.Adj (Graph.edge e).1 (Graph.edge e).2
        change (fromEdgeSet _).Adj _ _
        rw [fromEdgeSet_adj]
        exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, heF, rfl⟩), (edges_ordered e).ne⟩
    rw [heq_v, heq_e] at hcard
    exact hcard
  have hsum_eq : (∑ c : H.ConnectedComponent, (eSet c).card) + Fintype.card H.ConnectedComponent =
      ∑ c : H.ConnectedComponent, (vSet c).card := by
    calc (∑ c : H.ConnectedComponent, (eSet c).card) + Fintype.card H.ConnectedComponent
        = ∑ c : H.ConnectedComponent, ((eSet c).card + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ c : H.ConnectedComponent, (vSet c).card := Finset.sum_congr rfl fun c _ => htree_c c
  rw [Nat.card_eq_fintype_card]
  change F.card + Fintype.card H.ConnectedComponent = 9
  omega

/-- Component counts agree for graphs with the same reachability relation. -/
private theorem card_components_eq_of_reachable_iff {V : Type*} {H₁ H₂ : SimpleGraph V}
    (h : ∀ u v, H₁.Reachable u v ↔ H₂.Reachable u v) :
    Nat.card H₁.ConnectedComponent = Nat.card H₂.ConnectedComponent := by
  let f : H₁.ConnectedComponent → H₂.ConnectedComponent :=
    Quot.lift H₂.connectedComponentMk (fun u v h1 => ConnectedComponent.eq.mpr ((h u v).mp h1))
  let g : H₂.ConnectedComponent → H₁.ConnectedComponent :=
    Quot.lift H₁.connectedComponentMk (fun u v h2 => ConnectedComponent.eq.mpr ((h u v).mpr h2))
  refine Nat.card_congr ⟨f, g, ?_, ?_⟩
  · intro c; induction c using Quot.ind; rfl
  · intro c; induction c using Quot.ind; rfl

/-- `greedy σ 16` yields a genuine spanning tree of `GSimple`! -/
theorem greedy_final_isTree (σ : Equiv.Perm (Fin 16)) :
    (subG (greedy σ 16)).IsTree := by
  have hreach := greedy_reachable_iff σ 16
  have hpref : prefixEdges σ 16 = Finset.univ := by
    ext e; simp [prefixEdges]
  rw [hpref] at hreach
  have hsubG_univ : subG Finset.univ = GSimple := by
    ext u v
    simp only [subG, fromEdgeSet_adj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [show Set.range edgeSym2 = GSimple.edgeSet by
      ext e; simp [mem_edgeSet_iff]]
    exact ⟨fun ⟨h, _⟩ => GSimple.mem_edgeSet.mp h, fun h => ⟨GSimple.mem_edgeSet.mpr h, h.ne⟩⟩
  rw [hsubG_univ] at hreach
  refine ⟨?_, greedy_isAcyclic σ 16⟩
  exact @SimpleGraph.Connected.mk _ _ (fun u v => (hreach u v).mpr (GSimple_connected u v)) ⟨0⟩

/-- Cardinality of `greedy σ 16` is `8`. -/
theorem greedy_final_card (σ : Equiv.Perm (Fin 16)) :
    (greedy σ 16).card = 8 := by
  have htree := greedy_final_isTree σ
  have hcard := acyclic_card_add_components (greedy σ 16) htree.isAcyclic
  have hcomp : Nat.card (subG (greedy σ 16)).ConnectedComponent = 1 := by
    have : Unique (subG (greedy σ 16)).ConnectedComponent :=
      ⟨⟨(subG (greedy σ 16)).connectedComponentMk 0⟩, fun c => by
        obtain ⟨v, hv⟩ := c.nonempty_supp
        rw [← hv]
        exact ConnectedComponent.eq.mpr (htree.connected v 0)⟩
    exact Nat.card_unique
  omega

/-- The final greedy tree packaged as an element of `GSimple.spanningTrees 8`. -/
noncomputable def greedyTree (σ : Equiv.Perm (Fin 16)) :
    {s : Finset (Sym2 (Fin 9)) // s.card = Fintype.card {v : Fin 9 // v ≠ 8}} :=
  ⟨(greedy σ 16).image edgeSym2, by
    rw [Finset.card_image_of_injective _ edgeSym2_injective, greedy_final_card σ]
    decide⟩

theorem greedyTree_mem_spanningTrees (σ : Equiv.Perm (Fin 16)) :
    greedyTree σ ∈ GSimple.spanningTrees 8 := by
  rw [GSimple.mem_spanningTrees_iff 8]
  refine ⟨?_, greedy_final_isTree σ⟩
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
  exact (mem_edgeSet_iff _).mpr ⟨i, rfl⟩

/-- **Exact greedy-forest exponent bound (`paper.tex` Section 2.1, Eq. `eq:strict`).**
For every `σ : Equiv.Perm (Fin 16)` and every `j : Fin 15`, let `S = prefixEdges σ (j + 1)`
and `T = greedy σ 16`. Then `2 * (S \ T).card ≤ j`, so the monomial ratio
`∏_{j=0}^{14} t_j^{j - 2 * |(S_{j+1} \ T)|} ≤ 1` on `(0, 1)^{15}`! -/
theorem greedy_exponent_bound (σ : Equiv.Perm (Fin 16)) (j : Fin 15) :
    2 * (prefixEdges σ (j.val + 1) \ greedy σ 16).card ≤ j.val := by
  have hS_card : (prefixEdges σ (j.val + 1)).card = j.val + 1 := by
    have : prefixEdges σ (j.val + 1) = (Finset.univ.filter fun i : Fin 16 => i.val < j.val + 1).image σ := by
      ext e
      simp only [prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨σ.symm e, h, σ.apply_symm_apply e⟩
      · rintro ⟨i, hi, rfl⟩; simpa using hi
    rw [this, Finset.card_image_of_injective _ σ.injective]
    have : (Finset.univ.filter fun i : Fin 16 => i.val < j.val + 1) =
        (Finset.range (j.val + 1)).attach.image (fun x => ⟨x.val, by
          have := Finset.mem_range.mp x.property; omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨i.val, h, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ => by simpa [← h] using ha⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hS_ne : (prefixEdges σ (j.val + 1)).Nonempty := by
    rw [← Finset.card_pos, hS_card]; omega
  have hS_prop : prefixEdges σ (j.val + 1) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [hS_card, Finset.card_fin] at this
    omega
  have hstrict : (prefixEdges σ (j.val + 1)).card <
      2 * (9 - Nat.card (subG (prefixEdges σ (j.val + 1))).ConnectedComponent) :=
    strict_power_counting (prefixEdges σ (j.val + 1)) hS_ne hS_prop
  have hcomp_eq : Nat.card (subG (greedy σ (j.val + 1))).ConnectedComponent =
      Nat.card (subG (prefixEdges σ (j.val + 1))).ConnectedComponent :=
    card_components_eq_of_reachable_iff (greedy_reachable_iff σ (j.val + 1))
  have hacyc_card := acyclic_card_add_components (greedy σ (j.val + 1)) (greedy_isAcyclic σ (j.val + 1))
  have hinter : greedy σ 16 ∩ prefixEdges σ (j.val + 1) = greedy σ (j.val + 1) :=
    greedy_inter_prefix σ (by omega : j.val + 1 ≤ 16)
  have hsdiff : (prefixEdges σ (j.val + 1) \ greedy σ 16).card =
      (prefixEdges σ (j.val + 1)).card - (greedy σ (j.val + 1)).card := by
    rw [Finset.card_sdiff, hinter]
  rw [hS_card] at hstrict hsdiff
  rw [← hcomp_eq] at hstrict
  omega

end P837Formal.GreedyForest
