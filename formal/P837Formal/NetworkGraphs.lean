import P837Formal.GraphComplete
import P837Formal.MatrixTree.Forest
import P837Formal.Network
import P837Formal.Reduction
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Concrete Network Reductions on the Brown–Schnetz Graph `G` (`paper.tex` Sections 3–5)

Connects the actual graph `GSimple : SimpleGraph (Fin 9)` and its subnetworks
`NSimple = G \ {1}`, `KSimple = N \ {34}`, and `N0Simple = K \ {2}` directly to:
- `star_identity_graph_G` (`lem:star`, `eq:star`): exact trivalent identity and `f₀ * q = ∑ fᵢ fⱼ`.
- Positivity of `f₀, f₂, f₃, f₄, q` via explicit witness trees/forests (`paper.tex` Section 3).
- `eq_cut_graph_G` (`eq:cut`): `f₂ = x₁ u`, `f₃ = x₁ v`, `f₀ = x₁ Ψ_K + u + v`.
- `vertex2_path_reduction` (`eq:five`): `Φ_K = Φ (ℓ + m + Res)`, `u = Φ ((ℓ + m + Res) V_E + (m + η) Δ_V)`.
- `network_N0_source` (`eq:source`): `Φ = U p M Z_*` and `Δ_V = (B j₁ + C j₂) / Z_*` directly from
  the exact grounded 5×5 Laplacian of `N0Simple` via Schur complements at vertices `8`, `6`, and `E`.
-/

namespace P837Formal.NetworkComplete

open Finset Matrix Sym2 P837Formal.Graph P837Formal.GraphComplete

/-- Edge list of `N = G \ {1}` on `Fin 8` (vertices `0..7` correspond to `paper.tex` `2..9`,
i.e. `Fin.succ : Fin 8 → Fin 9`). The 13 edges correspond to `x₁, x₅, …, x₁₆`. -/
def edgeN : Fin 13 → Fin 8 × Fin 8 :=
  ![(1, 2), (0, 5), (0, 3), (3, 6), (5, 6), (6, 7), (3, 7),
    (2, 7), (2, 5), (1, 3), (1, 4), (4, 5), (4, 7)]

def NSimple : SimpleGraph (Fin 8) where
  Adj u v := ∃ e : Fin 13, (edgeN e = (u, v)) ∨ (edgeN e = (v, u))
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun u ⟨e, h⟩ => by
    have hlt : ∀ e : Fin 13, (edgeN e).1 < (edgeN e).2 := by decide
    rcases h with h | h <;> have := hlt e <;> simp [h] at this⟩

instance : DecidableRel NSimple.Adj := fun _ _ =>
  Fintype.decidableExistsFintype

/-- Edge list of `K = N \ {34}` on `Fin 8` (the 12 edges `x₅, …, x₁₆`). -/
def edgeK : Fin 12 → Fin 8 × Fin 8 :=
  ![(0, 5), (0, 3), (3, 6), (5, 6), (6, 7), (3, 7),
    (2, 7), (2, 5), (1, 3), (1, 4), (4, 5), (4, 7)]

def KSimple : SimpleGraph (Fin 8) where
  Adj u v := ∃ e : Fin 12, (edgeK e = (u, v)) ∨ (edgeK e = (v, u))
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun u ⟨e, h⟩ => by
    have hlt : ∀ e : Fin 12, (edgeK e).1 < (edgeK e).2 := by decide
    rcases h with h | h <;> have := hlt e <;> simp [h] at this⟩

instance : DecidableRel KSimple.Adj := fun _ _ =>
  Fintype.decidableExistsFintype

/-- Edge list of `N₀ = K \ {2}` on `Fin 7` (vertices `0..6` correspond to `paper.tex` `3..9`:
`0 = 3, 1 = 4, 2 = E(5), 3 = 6, 4 = D(7), 5 = 8, 6 = F(9)`). The 10 edges are `x₇, …, x₁₆`. -/
def edgeN0 : Fin 10 → Fin 7 × Fin 7 :=
  ![(2, 5), (4, 5), (5, 6), (2, 6), (1, 6), (1, 4), (0, 2), (0, 3), (3, 4), (3, 6)]

def N0Simple : SimpleGraph (Fin 7) where
  Adj u v := ∃ e : Fin 10, (edgeN0 e = (u, v)) ∨ (edgeN0 e = (v, u))
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun u ⟨e, h⟩ => by
    have hlt : ∀ e : Fin 10, (edgeN0 e).1 < (edgeN0 e).2 := by decide
    rcases h with h | h <;> have := hlt e <;> simp [h] at this⟩

instance : DecidableRel N0Simple.Adj := fun _ _ =>
  Fintype.decidableExistsFintype

def edgeIdxN : Fin 13 → Fin 16 := ![0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def edgeIdxN0 : Fin 10 → Fin 12 := ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

lemma edge_edgeIdxN (k : Fin 13) :
    edge (edgeIdxN k) = ((edgeN k).1.succ, (edgeN k).2.succ) := by
  fin_cases k <;> rfl

lemma edgeK_edgeIdxN0 (k : Fin 10) :
    edgeK (edgeIdxN0 k) = ((edgeN0 k).1.succ, (edgeN0 k).2.succ) := by
  fin_cases k <;> rfl

lemma G_adj_succ_iff_N (a b : Fin 8) :
    GSimple.Adj a.succ b.succ ↔ NSimple.Adj a b := by
  revert a b; decide +kernel

lemma K_adj_succ_iff_N0 (a b : Fin 7) :
    KSimple.Adj a.succ b.succ ↔ N0Simple.Adj a b := by
  revert a b; decide +kernel

lemma K_adj_zero_iff (a : Fin 7) :
    KSimple.Adj a.succ 0 ↔ a = 4 ∨ a = 2 := by
  revert a; decide +kernel

lemma G_adj_zero_mem (v : Fin 8) :
    GSimple.Adj 0 v.succ → v ∈ ({0, 1, 2} : Finset (Fin 8)) := by
  revert v; decide +kernel

/-- Assign edge resistances from `y : Fin 16 → ℝ` to `NSimple`, `KSimple`, `N0Simple`. -/
noncomputable def resist16 (y : Fin 16 → ℝ) (e : Sym2 (Fin 9)) : ℝ :=
  if h : ∃ i : Fin 16, edgeSym2 i = e then y h.choose else 0

theorem resist16_edgeSym2 (y : Fin 16 → ℝ) (i : Fin 16) :
    resist16 y (edgeSym2 i) = y i := by
  unfold resist16
  have hex : ∃ j : Fin 16, edgeSym2 j = edgeSym2 i := ⟨i, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg y (edgeSym2_injective hex.choose_spec)

/-- Pull back a weight function on `Sym2 (Fin 9)` along `Fin.succ : Fin 8 → Fin 9`. -/
def pullN (w : Sym2 (Fin 9) → ℝ) (e : Sym2 (Fin 8)) : ℝ := w (Sym2.map Fin.succ e)

/-- Pull back a weight function on `Sym2 (Fin 9)` along `v ↦ v + 2 : Fin 7 → Fin 9`. -/
def pullN0 (w : Sym2 (Fin 9) → ℝ) (e : Sym2 (Fin 7)) : ℝ :=
  w (Sym2.map (fun v : Fin 7 => v.succ.succ) e)

/-- Concrete forest polynomials of `paper.tex` Section 3:
`a₂ = 4` (`2 : Fin 8`), `a₃ = 3` (`1 : Fin 8`), `a₄ = 2` (`0 : Fin 8`). -/
noncomputable def f0 (y : Fin 16 → ℝ) : ℝ := NSimple.symanzikPoly 2 (pullN (resist16 y))
noncomputable def qPoly (y : Fin 16 → ℝ) : ℝ := NSimple.forestPoly {0, 1, 2} (pullN (resist16 y))
noncomputable def f2 (y : Fin 16 → ℝ) : ℝ := NSimple.twoForestToB 2 1 0 (pullN (resist16 y))
noncomputable def f3 (y : Fin 16 → ℝ) : ℝ := NSimple.twoForestToB 1 2 0 (pullN (resist16 y))
noncomputable def f4 (y : Fin 16 → ℝ) : ℝ := NSimple.twoForestToB 0 2 1 (pullN (resist16 y))

/-- Concrete network polynomials of `paper.tex` Sections 4.2–4.3. -/
noncomputable def uK (y : Fin 16 → ℝ) : ℝ := KSimple.twoForestToB 2 1 0 (pullN (resist16 y))
noncomputable def vK (y : Fin 16 → ℝ) : ℝ := KSimple.twoForestToB 1 2 0 (pullN (resist16 y))
noncomputable def psiK (y : Fin 16 → ℝ) : ℝ := KSimple.symanzikPoly 2 (pullN (resist16 y))
noncomputable def phiK (y : Fin 16 → ℝ) : ℝ := KSimple.forestPoly {1, 2} (pullN (resist16 y))
noncomputable def phiN0 (y : Fin 16 → ℝ) : ℝ := N0Simple.forestPoly {0, 1} (pullN0 (resist16 y))

theorem NSimple_connected : NSimple.Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hto0 : ∀ w : Fin 8, NSimple.Reachable w 0 := by
    intro w
    fin_cases w
    · exact .refl _
    · exact (show NSimple.Adj 1 3 from ⟨9, Or.inl rfl⟩).reachable.trans
        (show NSimple.Adj 3 0 from ⟨2, Or.inr rfl⟩).reachable
    · exact (show NSimple.Adj 2 5 from ⟨8, Or.inl rfl⟩).reachable.trans
        (show NSimple.Adj 5 0 from ⟨1, Or.inr rfl⟩).reachable
    · exact (show NSimple.Adj 3 0 from ⟨2, Or.inr rfl⟩).reachable
    · exact (show NSimple.Adj 4 5 from ⟨11, Or.inl rfl⟩).reachable.trans
        (show NSimple.Adj 5 0 from ⟨1, Or.inr rfl⟩).reachable
    · exact (show NSimple.Adj 5 0 from ⟨1, Or.inr rfl⟩).reachable
    · exact (show NSimple.Adj 6 5 from ⟨4, Or.inr rfl⟩).reachable.trans
        (show NSimple.Adj 5 0 from ⟨1, Or.inr rfl⟩).reachable
    · exact (show NSimple.Adj 7 3 from ⟨6, Or.inr rfl⟩).reachable.trans
        (show NSimple.Adj 3 0 from ⟨2, Or.inr rfl⟩).reachable
  exact (hto0 u).trans (hto0 v).symm

theorem KSimple_connected : KSimple.Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hto0 : ∀ w : Fin 8, KSimple.Reachable w 0 := by
    intro w
    fin_cases w
    · exact .refl _
    · exact (show KSimple.Adj 1 3 from ⟨8, Or.inl rfl⟩).reachable.trans
        (show KSimple.Adj 3 0 from ⟨1, Or.inr rfl⟩).reachable
    · exact (show KSimple.Adj 2 5 from ⟨7, Or.inl rfl⟩).reachable.trans
        (show KSimple.Adj 5 0 from ⟨0, Or.inr rfl⟩).reachable
    · exact (show KSimple.Adj 3 0 from ⟨1, Or.inr rfl⟩).reachable
    · exact (show KSimple.Adj 4 5 from ⟨10, Or.inl rfl⟩).reachable.trans
        (show KSimple.Adj 5 0 from ⟨0, Or.inr rfl⟩).reachable
    · exact (show KSimple.Adj 5 0 from ⟨0, Or.inr rfl⟩).reachable
    · exact (show KSimple.Adj 6 5 from ⟨3, Or.inr rfl⟩).reachable.trans
        (show KSimple.Adj 5 0 from ⟨0, Or.inr rfl⟩).reachable
    · exact (show KSimple.Adj 7 3 from ⟨5, Or.inr rfl⟩).reachable.trans
        (show KSimple.Adj 3 0 from ⟨1, Or.inr rfl⟩).reachable
  exact (hto0 u).trans (hto0 v).symm

theorem N0Simple_connected : N0Simple.Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hto0 : ∀ w : Fin 7, N0Simple.Reachable w 0 := by
    intro w
    fin_cases w
    · exact .refl _
    · exact (show N0Simple.Adj 1 4 from ⟨5, Or.inl rfl⟩).reachable.trans
        ((show N0Simple.Adj 4 3 from ⟨8, Or.inr rfl⟩).reachable.trans
          (show N0Simple.Adj 3 0 from ⟨7, Or.inr rfl⟩).reachable)
    · exact (show N0Simple.Adj 2 0 from ⟨6, Or.inr rfl⟩).reachable
    · exact (show N0Simple.Adj 3 0 from ⟨7, Or.inr rfl⟩).reachable
    · exact (show N0Simple.Adj 4 3 from ⟨8, Or.inr rfl⟩).reachable.trans
        (show N0Simple.Adj 3 0 from ⟨7, Or.inr rfl⟩).reachable
    · exact (show N0Simple.Adj 5 4 from ⟨1, Or.inr rfl⟩).reachable.trans
        ((show N0Simple.Adj 4 3 from ⟨8, Or.inr rfl⟩).reachable.trans
          (show N0Simple.Adj 3 0 from ⟨7, Or.inr rfl⟩).reachable)
    · exact (show N0Simple.Adj 6 3 from ⟨9, Or.inr rfl⟩).reachable.trans
        (show N0Simple.Adj 3 0 from ⟨7, Or.inr rfl⟩).reachable
  exact (hto0 u).trans (hto0 v).symm

/-- `GSimple.symanzikPoly 3 (resist16 y)` agrees with `symanzikG16 y` (root independence). -/
theorem symanzikG16_eq_root3 (y : Fin 16 → ℝ) :
    GSimple.symanzikPoly 3 (resist16 y) = GSimple.symanzikPoly 8 (resist16 y) :=
  GSimple.symanzikPoly_root_indep 3 8 (resist16 y)

/-- Explicit positivity of `f₀, q, f₂, f₃, f₄` on positive resistances (`paper.tex` Section 3). -/
theorem pullN_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    ∀ e ∈ NSimple.edgeFinset, 0 < pullN (resist16 y) e := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨k, hk⟩ := NSimple.mem_edgeFinset.mp he
    have hi : edgeSym2 (edgeIdxN k) = s(a.succ, b.succ) := by
      simp only [edgeSym2, edge_edgeIdxN]
      rcases hk with hk | hk <;> (rw [hk]; try simp)
    rw [pullN, show Sym2.map Fin.succ s(a, b) = edgeSym2 (edgeIdxN k) from hi.symm, resist16_edgeSym2]
    exact hy (edgeIdxN k)

theorem pullN0_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    ∀ e ∈ N0Simple.edgeFinset, 0 < pullN0 (resist16 y) e := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨k, hk⟩ := N0Simple.mem_edgeFinset.mp he
    let idx := edgeIdxN ⟨k.val + 3, by omega⟩
    have hidx : edge idx = (a.succ.succ, b.succ.succ) ∨ edge idx = (b.succ.succ, a.succ.succ) := by
      fin_cases k <;> rcases hk with hk | hk <;>
        (simp only [edgeN0, Fin.isValue] at hk;
         rcases hk with ⟨rfl, rfl⟩; simp [idx, edgeIdxN, edge])
    have hi : edgeSym2 idx = s(a.succ.succ, b.succ.succ) := by
      simp only [edgeSym2]
      rcases hidx with h | h <;> (rw [h]; try simp)
    rw [pullN0, show Sym2.map (fun v : Fin 7 => v.succ.succ) s(a, b) = edgeSym2 idx from hi.symm,
      resist16_edgeSym2]
    exact hy idx

/-! ## Helper lemmas on weighted forest Laplacians and two-forests -/

lemma sum_incidenceFinset_eq_sum_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (f : Sym2 V → ℝ) :
    ∑ e ∈ G.incidenceFinset u, f e = ∑ w : V, if G.Adj u w then f s(u, w) else 0 := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun w => s(u, w))
    (fun w hw => G.mem_incidenceFinset.mpr
      ⟨G.mem_edgeSet.mpr (Finset.mem_filter.mp hw).2, Sym2.mem_mk_left u w⟩)
    (fun w₁ hw₁ w₂ hw₂ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (Finset.mem_filter.mp hw₂).2.ne)
    (fun e he => by
      induction e using Sym2.ind with | _ a b =>
      have hm := G.mem_incidenceFinset.mp he
      rcases Sym2.mem_iff.mp hm.2 with rfl | rfl
      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_edgeSet.mp hm.1⟩, rfl⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_edgeSet.mp hm.1).symm⟩, Sym2.eq_swap⟩)
    (fun _ _ => rfl)).symm

lemma sym2_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  change s(f a, f b) = s(f c, f d) at h
  simp only [Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

theorem weightedForestLapMatrix_posDef {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V}
    (hconn : G.Connected) (hR : R.Nonempty)
    (c : Sym2 V → ℝ) (hc : ∀ e ∈ G.edgeFinset, 0 < c e) :
    (G.weightedForestLapMatrix R c).PosDef := by
  classical
  refine ⟨?_, fun v hv => ?_⟩
  · ext u w
    simp only [Matrix.conjTranspose_apply, star_trivial, SimpleGraph.weightedForestLapMatrix_apply]
    by_cases huw : u = w
    · subst huw; simp
    · simp [huw, Ne.symm huw, G.adj_comm, Sym2.eq_swap]
  · have heq_q : (v.sum fun i xi => v.sum fun j xj =>
        star xi * G.weightedForestLapMatrix R c i j * xj) =
        dotProduct (⇑v) (G.weightedForestLapMatrix R c *ᵥ ⇑v) := by
      simp only [star_trivial, Finsupp.sum_fintype, mul_zero, zero_mul, Finset.sum_const_zero,
        implies_true, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq_q]
    exact G.weightedForestLapMatrix_quadForm_pos R hconn hR c hc v (by simpa using hv)

theorem forestPoly_pos_of_conn {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V}
    (hconn : G.Connected) (hR : R.Nonempty)
    (x : Sym2 V → ℝ) (hx : ∀ e ∈ G.edgeFinset, 0 < x e) :
    0 < G.forestPoly R x := by
  rw [← G.forestPoly_eq_prod_mul_det R x (fun e he => (hx e he).ne')]
  have hP : 0 < ∏ e ∈ G.edgeFinset, x e := Finset.prod_pos hx
  have hdet : 0 < (G.weightedForestLapMatrix R (fun e => (x e)⁻¹)).det :=
    (weightedForestLapMatrix_posDef G hconn hR _ (fun e he => inv_pos.mpr (hx e he))).det_pos
  exact mul_pos hP hdet

lemma forestPoly_pair_eq_add_twoForestToB {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : a ≠ b) (v : V) (x : Sym2 V → ℝ) :
    G.forestPoly {a, b} x = G.twoForestToB a b v x + G.twoForestToB b a v x := by
  classical
  rw [G.forestPoly_eq_sum {a, b} x]
  unfold SimpleGraph.twoForestToB
  have hset : ({b, a} : Finset V) = {a, b} := Finset.pair_comm b a
  have hsum_comm :
      ∑ F ∈ G.rootedForests {b, a},
        (if (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a then
          ∏ e ∈ G.edgeFinset \ F.1, x e else 0) =
      ∑ F ∈ G.rootedForests {a, b},
        (if (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a then
          ∏ e ∈ G.edgeFinset \ F.1, x e else 0) := by
    have hcard_eq : Fintype.card {z : V // z ∉ ({b, a} : Finset V)} =
        Fintype.card {z : V // z ∉ ({a, b} : Finset V)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun z => by simp [hset])
    refine Finset.sum_bij (fun F _ => ⟨F.1, F.2.trans hcard_eq⟩)
      (fun F hF => by
        rw [G.mem_rootedForests_iff] at hF ⊢
        simpa [hset] using hF)
      (fun F₁ _ F₂ _ h => Subtype.ext (by injection h))
      (fun F hF => ⟨⟨F.1, F.2.trans hcard_eq.symm⟩, by
        rw [G.mem_rootedForests_iff] at hF ⊢
        simpa [hset] using hF, Subtype.ext rfl⟩)
      (fun F _ => by
        by_cases h : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a <;>
        simp [h])
  dsimp only
  trans ((∑ F ∈ G.rootedForests {a, b},
        if (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b then
          ∏ e ∈ G.edgeFinset \ F.1, x e else 0) +
      (∑ F ∈ G.rootedForests {b, a},
        if (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a then
          ∏ e ∈ G.edgeFinset \ F.1, x e else 0))
  swap
  · congr 1
    · refine Finset.sum_congr rfl fun F _ => ?_
      by_cases h : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b
      · rw [ite_eq_left h, ite_eq_left h]; exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl
      · rw [ite_eq_right h, ite_eq_right h]
    · refine Finset.sum_congr rfl fun F _ => ?_
      by_cases h : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a
      · rw [ite_eq_left h, ite_eq_left h]; exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl
      · rw [ite_eq_right h, ite_eq_right h]
  rw [hsum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (rfl : G.rootedForests {a, b} = G.rootedForests {a, b}) fun F hF => ?_
  have hrf := (G.mem_rootedForests_iff {a, b}).mp hF
  have hreach := hrf.2.1 v
  have huniq := hrf.2.2
  rcases hreach with ⟨r, hr, hvr⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with hr' | hr'
  · have hva : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a := hr' ▸ hvr
    have hnb : ¬ (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b := fun hvb =>
      hab (huniq a (by simp) b (by simp) (hva.symm.trans hvb))
    simp only [hva, hnb, ↓reduceIte, zero_add]
  · have hvb : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b := hr' ▸ hvr
    have hna : ¬ (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a := fun hva =>
      hab (huniq a (by simp) b (by simp) (hva.symm.trans hvb))
    simp only [hvb, hna, ↓reduceIte, add_zero]

lemma twoForestToB_swap_partition {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (_hbc : b ≠ c) (x : Sym2 V → ℝ) :
    G.twoForestToB a b c x = G.twoForestToB a c b x := by
  classical
  have hcard : Fintype.card {v : V // v ∉ ({a, b} : Finset V)} =
      Fintype.card {v : V // v ∉ ({a, c} : Finset V)} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_pair hab, Finset.card_pair hac]
  unfold SimpleGraph.twoForestToB
  refine Finset.sum_bij_ne_zero (fun F _ _ => ⟨F.1, F.2.trans hcard⟩) ?_ ?_ ?_ ?_
  · intro F hF hne
    have hcb : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable c b := by
      by_contra hn; exact hne (ite_eq_right hn)
    rw [G.mem_rootedForests_iff] at hF ⊢
    refine ⟨hF.1, fun v => ?_, fun r₁ hr₁ r₂ hr₂ hr => ?_⟩
    · obtain ⟨r, hr, hvr⟩ := hF.2.1 v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr' | hr'
      · exact ⟨a, by simp, hr' ▸ hvr⟩
      · exact ⟨c, by simp, (hr' ▸ hvr).trans hcb.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
      rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
      · rw [h1, h2]
      · exact absurd (hF.2.2 a (by simp) b (by simp) ((h1 ▸ h2 ▸ hr).trans hcb)) hab
      · exact absurd (hF.2.2 a (by simp) b (by simp) ((h1 ▸ h2 ▸ hr).symm.trans hcb)) hab
      · rw [h1, h2]
  · intro F₁ _ _ F₂ _ _ h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · intro F hF hne
    have hbc_r : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable b c := by
      by_contra hn; exact hne (ite_eq_right hn)
    refine ⟨⟨F.1, F.2.trans hcard.symm⟩, ?_, ?_, Subtype.ext rfl⟩
    · rw [G.mem_rootedForests_iff] at hF ⊢
      refine ⟨hF.1, fun v => ?_, fun r₁ hr₁ r₂ hr₂ hr => ?_⟩
      · obtain ⟨r, hr, hvr⟩ := hF.2.1 v
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with hr' | hr'
        · exact ⟨a, by simp, hr' ▸ hvr⟩
        · exact ⟨b, by simp, (hr' ▸ hvr).trans hbc_r.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
        rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
        · rw [h1, h2]
        · exact absurd (hF.2.2 a (by simp) c (by simp) ((h1 ▸ h2 ▸ hr).trans hbc_r)) hac
        · exact absurd (hF.2.2 a (by simp) c (by simp) ((h1 ▸ h2 ▸ hr).symm.trans hbc_r)) hac
        · rw [h1, h2]
    · rw [ite_eq_left hbc_r.symm]
      rw [ite_eq_left hbc_r] at hne
      simpa using hne
  · intro F _ hne
    have hcb : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable c b := by
      by_contra hn; exact hne (ite_eq_right hn)
    rw [ite_eq_left hcb, ite_eq_left hcb.symm]

lemma not_reachable_of_isolated {V : Type*} [DecidableEq V]
    {S : Finset (Sym2 V)} {a b : V} (hab : a ≠ b)
    (hiso : ∀ e ∈ S, a ∉ e) :
    ¬ (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable a b := by
  intro ⟨p⟩
  cases p with
  | nil => exact hab rfl
  | @cons _ w _ hadj _ =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact hiso s(a, w) hadj.1 (Sym2.mem_mk_left a w)

lemma twoForestToB_pos_of_witness {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b v : V} (hab : a ≠ b)
    (x : Sym2 V → ℝ) (hx : ∀ e ∈ G.edgeFinset, 0 < x e)
    (S : Finset (Sym2 V)) (hcard : S.card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)})
    (hsub : ∀ e ∈ S, e ∈ G.edgeFinset)
    (hreach : ∀ z : V, (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable z a ∨
      (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable z b)
    (hnot_ab : ¬ (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable a b)
    (hvb : (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable v b) :
    0 < G.twoForestToB a b v x := by
  unfold SimpleGraph.twoForestToB
  dsimp only
  have hmem : (⟨S, hcard⟩ : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ∉ ({a, b} : Finset V)}}) ∈
      G.rootedForests {a, b} := by
    rw [G.mem_rootedForests_iff]
    refine ⟨fun e he => G.mem_edgeFinset.mp (hsub e he), fun z => ?_, fun r₁ hr₁ r₂ hr₂ hr => ?_⟩
    · rcases hreach z with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
      rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
      · rfl
      · exact absurd hr hnot_ab
      · exact absurd hr.symm hnot_ab
      · rfl
  have hterm_pos : 0 < (@ite ℝ ((SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable v b)
      (Classical.propDecidable _) (∏ e ∈ G.edgeFinset \ S, x e) 0) := by
    rw [ite_eq_left hvb]
    exact Finset.prod_pos fun e he => hx e (Finset.mem_sdiff.mp he).1
  have hle := Finset.single_le_sum
    (f := fun F : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ∉ ({a, b} : Finset V)}} =>
      @ite ℝ ((SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b)
        (Classical.propDecidable _) (∏ e ∈ G.edgeFinset \ F.1, x e) 0)
    (fun F _ => by
      by_cases h : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b
      · rw [ite_eq_left h]; exact Finset.prod_nonneg fun e he => (hx e (Finset.mem_sdiff.mp he).1).le
      · rw [ite_eq_right h])
    hmem
  refine lt_of_lt_of_le hterm_pos (le_trans hle (le_of_eq ?_))
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b
  · rw [ite_eq_left h, ite_eq_left h]; exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-! ## Positivity of `f₀, q, f₂, f₃, f₄` (`paper.tex` Section 3) -/

theorem f0_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < f0 y := by
  have hx := pullN_pos hy
  have hne : ∀ e ∈ NSimple.edgeFinset, pullN (resist16 y) e ≠ 0 := fun e he => (hx e he).ne'
  rw [f0, ← NSimple.symanzikPoly_eq_prod_mul_det 2 _ hne]
  refine mul_pos (Finset.prod_pos hx) ?_
  have hg_pos : ∀ e ∈ NSimple.edgeFinset, 0 < (pullN (resist16 y) e)⁻¹ := fun e he => inv_pos.mpr (hx e he)
  let e : {v : Fin 8 // v ≠ 2} ≃ {v : Fin 8 // v ∉ ({2} : Finset (Fin 8))} :=
    Equiv.subtypeEquivRight fun v => by simp
  have hmat : (NSimple.weightedReducedLapMatrix 2 (fun e => (pullN (resist16 y) e)⁻¹)).submatrix e.symm e.symm =
      NSimple.weightedForestLapMatrix {2} (fun e => (pullN (resist16 y) e)⁻¹) := by
    ext u w
    simp only [Matrix.submatrix_apply, SimpleGraph.weightedReducedLapMatrix_apply,
      SimpleGraph.weightedForestLapMatrix_apply]
    by_cases huw : u = w
    · subst huw
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact Finset.sum_congr (by ext f; simp [e]) fun _ _ => rfl
    · have he_ne : e.symm u ≠ e.symm w := fun h => huw (e.symm.injective h)
      rw [ite_eq_right he_ne, ite_eq_right huw]
      rfl
  rw [← Matrix.det_submatrix_equiv_self e.symm, hmat]
  exact (weightedForestLapMatrix_posDef NSimple NSimple_connected ⟨2, by simp⟩ _ hg_pos).det_pos

theorem qPoly_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < qPoly y :=
  forestPoly_pos_of_conn NSimple NSimple_connected ⟨0, by simp⟩ _ (pullN_pos hy)

theorem f2_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < f2 y := by
  let S : Finset (Sym2 (Fin 8)) := {s(0, 3), s(1, 3), s(3, 6), s(5, 6), s(6, 7), s(4, 5)}
  have hS_adj : ∀ {u w : Fin 8}, s(u, w) ∈ S →
      (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin 8)))).Adj u w := by
    intro u w hm
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨hm, ?_⟩
    have : ∀ a b : Fin 8, s(a, b) ∈ S → a ≠ b := by decide
    exact this u w hm
  have h01 : (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin 8)))).Reachable 0 1 :=
    (hS_adj (u := 0) (w := 3) (by decide)).reachable.trans
      (hS_adj (u := 3) (w := 1) (by decide)).reachable
  refine twoForestToB_pos_of_witness NSimple (by decide) _ (pullN_pos hy) S (by decide)
    (by decide) ?_ (not_reachable_of_isolated (by decide) (by decide)) h01
  intro z
  fin_cases z
  · exact Or.inr h01
  · exact Or.inr (.refl 1)
  · exact Or.inl (.refl 2)
  · exact Or.inr (hS_adj (u := 3) (w := 1) (by decide)).reachable
  · exact Or.inr ((hS_adj (u := 4) (w := 5) (by decide)).reachable.trans
      ((hS_adj (u := 5) (w := 6) (by decide)).reachable.trans
        ((hS_adj (u := 6) (w := 3) (by decide)).reachable.trans
          (hS_adj (u := 3) (w := 1) (by decide)).reachable)))
  · exact Or.inr ((hS_adj (u := 5) (w := 6) (by decide)).reachable.trans
      ((hS_adj (u := 6) (w := 3) (by decide)).reachable.trans
        (hS_adj (u := 3) (w := 1) (by decide)).reachable))
  · exact Or.inr ((hS_adj (u := 6) (w := 3) (by decide)).reachable.trans
      (hS_adj (u := 3) (w := 1) (by decide)).reachable)
  · exact Or.inr ((hS_adj (u := 7) (w := 6) (by decide)).reachable.trans
      ((hS_adj (u := 6) (w := 3) (by decide)).reachable.trans
        (hS_adj (u := 3) (w := 1) (by decide)).reachable))

theorem f3_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < f3 y := by
  let S : Finset (Sym2 (Fin 8)) := {s(0, 5), s(2, 5), s(0, 3), s(4, 5), s(5, 6), s(6, 7)}
  have hS_adj : ∀ {u w : Fin 8}, s(u, w) ∈ S →
      (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin 8)))).Adj u w := by
    intro u w hm
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨hm, ?_⟩
    have : ∀ a b : Fin 8, s(a, b) ∈ S → a ≠ b := by decide
    exact this u w hm
  have h02 : (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin 8)))).Reachable 0 2 :=
    (hS_adj (u := 0) (w := 5) (by decide)).reachable.trans
      (hS_adj (u := 5) (w := 2) (by decide)).reachable
  refine twoForestToB_pos_of_witness NSimple (by decide) _ (pullN_pos hy) S (by decide)
    (by decide) ?_ (not_reachable_of_isolated (by decide) (by decide)) h02
  intro z
  fin_cases z
  · exact Or.inr h02
  · exact Or.inl (.refl 1)
  · exact Or.inr (.refl 2)
  · exact Or.inr ((hS_adj (u := 3) (w := 0) (by decide)).reachable.trans h02)
  · exact Or.inr ((hS_adj (u := 4) (w := 5) (by decide)).reachable.trans
      (hS_adj (u := 5) (w := 2) (by decide)).reachable)
  · exact Or.inr (hS_adj (u := 5) (w := 2) (by decide)).reachable
  · exact Or.inr ((hS_adj (u := 6) (w := 5) (by decide)).reachable.trans
      (hS_adj (u := 5) (w := 2) (by decide)).reachable)
  · exact Or.inr ((hS_adj (u := 7) (w := 6) (by decide)).reachable.trans
      ((hS_adj (u := 6) (w := 5) (by decide)).reachable.trans
        (hS_adj (u := 5) (w := 2) (by decide)).reachable))

theorem f4_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < f4 y := by
  let S : Finset (Sym2 (Fin 8)) := {s(1, 2), s(1, 3), s(1, 4), s(4, 5), s(5, 6), s(6, 7)}
  have hS_adj : ∀ {u w : Fin 8}, s(u, w) ∈ S →
      (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin 8)))).Adj u w := by
    intro u w hm
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨hm, ?_⟩
    have : ∀ a b : Fin 8, s(a, b) ∈ S → a ≠ b := by decide
    exact this u w hm
  have h12 : (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin 8)))).Reachable 1 2 :=
    (hS_adj (u := 1) (w := 2) (by decide)).reachable
  refine twoForestToB_pos_of_witness NSimple (by decide) _ (pullN_pos hy) S (by decide)
    (by decide) ?_ (not_reachable_of_isolated (by decide) (by decide)) h12
  intro z
  fin_cases z
  · exact Or.inl (.refl 0)
  · exact Or.inr h12
  · exact Or.inr (.refl 2)
  · exact Or.inr ((hS_adj (u := 3) (w := 1) (by decide)).reachable.trans h12)
  · exact Or.inr ((hS_adj (u := 4) (w := 1) (by decide)).reachable.trans h12)
  · exact Or.inr ((hS_adj (u := 5) (w := 4) (by decide)).reachable.trans
      ((hS_adj (u := 4) (w := 1) (by decide)).reachable.trans h12))
  · exact Or.inr ((hS_adj (u := 6) (w := 5) (by decide)).reachable.trans
      ((hS_adj (u := 5) (w := 4) (by decide)).reachable.trans
        ((hS_adj (u := 4) (w := 1) (by decide)).reachable.trans h12)))
  · exact Or.inr ((hS_adj (u := 7) (w := 6) (by decide)).reachable.trans
      ((hS_adj (u := 6) (w := 5) (by decide)).reachable.trans
        ((hS_adj (u := 5) (w := 4) (by decide)).reachable.trans
          ((hS_adj (u := 4) (w := 1) (by decide)).reachable.trans h12))))

/-! ## Edge-set decompositions for `G ⊃ N ⊃ K ⊃ N₀` -/

theorem edgeFinset_G_eq_insert_N :
    GSimple.edgeFinset =
      insert (edgeSym2 1) (insert (edgeSym2 2) (insert (edgeSym2 3)
        (NSimple.edgeFinset.image (Sym2.map Fin.succ)))) := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeFinset, mem_edgeSet_iff, Finset.mem_insert, Finset.mem_image]
  have h : ∀ x y : Fin 9,
      (∃ i : Fin 16, edgeSym2 i = s(x, y)) ↔
        s(x, y) = edgeSym2 1 ∨ s(x, y) = edgeSym2 2 ∨ s(x, y) = edgeSym2 3 ∨
        ∃ e' : Sym2 (Fin 8), e' ∈ NSimple.edgeSet ∧ Sym2.map Fin.succ e' = s(x, y) := by
    intro x y
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      all_goals try exact Or.inl hi.symm
      all_goals try exact Or.inr (Or.inl hi.symm)
      all_goals try exact Or.inr (Or.inr (Or.inl hi.symm))
      all_goals refine Or.inr (Or.inr (Or.inr ?_))
      · exact ⟨s(1, 2), NSimple.mem_edgeSet.mpr ⟨0, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(0, 5), NSimple.mem_edgeSet.mpr ⟨1, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(0, 3), NSimple.mem_edgeSet.mpr ⟨2, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(3, 6), NSimple.mem_edgeSet.mpr ⟨3, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(5, 6), NSimple.mem_edgeSet.mpr ⟨4, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(6, 7), NSimple.mem_edgeSet.mpr ⟨5, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(3, 7), NSimple.mem_edgeSet.mpr ⟨6, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(2, 7), NSimple.mem_edgeSet.mpr ⟨7, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(2, 5), NSimple.mem_edgeSet.mpr ⟨8, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(1, 3), NSimple.mem_edgeSet.mpr ⟨9, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(1, 4), NSimple.mem_edgeSet.mpr ⟨10, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(4, 5), NSimple.mem_edgeSet.mpr ⟨11, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(4, 7), NSimple.mem_edgeSet.mpr ⟨12, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
    · rintro (h | h | h | ⟨e', he', hmap⟩)
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
      · induction e' using Sym2.ind with | _ u w =>
        obtain ⟨k, hk⟩ := NSimple.mem_edgeSet.mp he'
        have hi : edgeSym2 (edgeIdxN k) = s(u.succ, w.succ) := by
          simp only [edgeSym2, edge_edgeIdxN]
          rcases hk with hk | hk <;> (rw [hk]; try simp)
        exact ⟨edgeIdxN k, hi.trans hmap⟩
  exact h a b

theorem prod_edgeFinset_G (y : Fin 16 → ℝ) :
    ∏ e ∈ GSimple.edgeFinset, resist16 y e =
      y 1 * y 2 * y 3 * ∏ e ∈ NSimple.edgeFinset, pullN (resist16 y) e := by
  rw [edgeFinset_G_eq_insert_N]
  have h1 : edgeSym2 1 ∉ insert (edgeSym2 2) (insert (edgeSym2 3) (NSimple.edgeFinset.image (Sym2.map Fin.succ))) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨by decide, by decide, fun e _ hm => ?_⟩
    induction e using Sym2.ind with | _ u w =>
    have : ∀ a b : Fin 8, Sym2.map Fin.succ s(a, b) ≠ edgeSym2 1 := by decide
    exact this u w hm
  have h2 : edgeSym2 2 ∉ insert (edgeSym2 3) (NSimple.edgeFinset.image (Sym2.map Fin.succ)) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨by decide, fun e _ hm => ?_⟩
    induction e using Sym2.ind with | _ u w =>
    have : ∀ a b : Fin 8, Sym2.map Fin.succ s(a, b) ≠ edgeSym2 2 := by decide
    exact this u w hm
  have h3 : edgeSym2 3 ∉ NSimple.edgeFinset.image (Sym2.map Fin.succ) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro e _ hm
    induction e using Sym2.ind with | _ u w =>
    have : ∀ a b : Fin 8, Sym2.map Fin.succ s(a, b) ≠ edgeSym2 3 := by decide
    exact this u w hm
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
    Finset.prod_image (fun e₁ _ e₂ _ h => sym2_map_inj (Fin.succ_injective _) h),
    resist16_edgeSym2, resist16_edgeSym2, resist16_edgeSym2]
  change y 1 * (y 2 * (y 3 * ∏ e ∈ NSimple.edgeFinset, pullN (resist16 y) e)) = _
  ring

theorem edgeFinset_N_eq_insert_K :
    NSimple.edgeFinset = insert s(1, 2) KSimple.edgeFinset := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert]
  have h : ∀ x y : Fin 8,
      (∃ k : Fin 13, edgeN k = (x, y) ∨ edgeN k = (y, x)) ↔
        s(x, y) = s(1, 2) ∨ ∃ k : Fin 12, edgeK k = (x, y) ∨ edgeK k = (y, x) := by decide
  exact h a b

theorem prod_edgeFinset_N (y : Fin 16 → ℝ) :
    ∏ e ∈ NSimple.edgeFinset, pullN (resist16 y) e =
      y 0 * ∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e := by
  rw [edgeFinset_N_eq_insert_K]
  have hnot : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; decide
  rw [Finset.prod_insert hnot]
  have hval : pullN (resist16 y) s(1, 2) = y 0 := by
    change resist16 y (edgeSym2 0) = y 0
    exact resist16_edgeSym2 y 0
  rw [hval]

theorem edgeFinset_K_eq_insert_N0 :
    KSimple.edgeFinset =
      insert s(0, 5) (insert s(0, 3) (N0Simple.edgeFinset.image (Sym2.map Fin.succ))) := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · rcases hk with hk | hk <;> cases hk <;> exact Or.inl (by simp [Sym2.eq_swap])
    · rcases hk with hk | hk <;> cases hk <;> exact Or.inr (Or.inl (by simp [Sym2.eq_swap]))
    all_goals refine Or.inr (Or.inr ?_)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(2, 5), ⟨0, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(4, 5), ⟨1, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(5, 6), ⟨2, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(2, 6), ⟨3, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(1, 6), ⟨4, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(1, 4), ⟨5, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(0, 2), ⟨6, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(0, 3), ⟨7, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(3, 4), ⟨8, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(3, 6), ⟨9, Or.inl rfl⟩, by simp [Sym2.eq_swap]⟩)
  · rintro (h | h | ⟨e', he', hmap⟩)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl⟩
    · induction e' using Sym2.ind with | _ u w =>
      obtain ⟨k, hk⟩ := N0Simple.mem_edgeSet.mp he'
      have hk' : edgeK (edgeIdxN0 k) = (u.succ, w.succ) ∨ edgeK (edgeIdxN0 k) = (w.succ, u.succ) := by
        rw [edgeK_edgeIdxN0]
        rcases hk with hk | hk <;> [exact Or.inl (by rw [hk]); exact Or.inr (by rw [hk])]
      let k' := edgeIdxN0 k
      change s(u.succ, w.succ) = s(_, _) at hmap
      rw [Sym2.eq_iff] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k', hk'⟩
      · exact ⟨k', hk'.symm⟩

theorem prod_edgeFinset_K (y : Fin 16 → ℝ) :
    ∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e =
      y 4 * y 5 * ∏ e ∈ N0Simple.edgeFinset, pullN0 (resist16 y) e := by
  rw [edgeFinset_K_eq_insert_N0]
  have h1 : (s(0, 5) : Sym2 (Fin 8)) ∉ insert s(0, 3) (N0Simple.edgeFinset.image (Sym2.map Fin.succ)) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨by decide, fun e _ hm => ?_⟩
    induction e using Sym2.ind with | _ u w =>
    have : ∀ x y : Fin 7, Sym2.map Fin.succ s(x, y) ≠ s(0, 5) := by decide
    exact this u w hm
  have h2 : (s(0, 3) : Sym2 (Fin 8)) ∉ N0Simple.edgeFinset.image (Sym2.map Fin.succ) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro e _ hm
    induction e using Sym2.ind with | _ u w =>
    have : ∀ x y : Fin 7, Sym2.map Fin.succ s(x, y) ≠ s(0, 3) := by decide
    exact this u w hm
  rw [Finset.prod_insert h1, Finset.prod_insert h2,
    Finset.prod_image (fun e₁ _ e₂ _ h => sym2_map_inj (Fin.succ_injective _) h)]
  have hv1 : pullN (resist16 y) s(0, 5) = y 4 := by
    change resist16 y (edgeSym2 4) = y 4
    exact resist16_edgeSym2 y 4
  have hv2 : pullN (resist16 y) s(0, 3) = y 5 := by
    change resist16 y (edgeSym2 5) = y 5
    exact resist16_edgeSym2 y 5
  rw [hv1, hv2]
  have hpull : ∀ e : Sym2 (Fin 7), pullN (resist16 y) (Sym2.map Fin.succ e) = pullN0 (resist16 y) e := by
    intro e; induction e using Sym2.ind with | _ u w => rfl
  simp_rw [hpull]
  ring


end P837Formal.NetworkComplete
