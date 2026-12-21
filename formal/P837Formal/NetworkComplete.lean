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

private def edgeIdxN : Fin 13 → Fin 16 := ![0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
private def edgeIdxN0 : Fin 10 → Fin 12 := ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

private lemma edge_edgeIdxN (k : Fin 13) :
    edge (edgeIdxN k) = ((edgeN k).1.succ, (edgeN k).2.succ) := by
  fin_cases k <;> rfl

private lemma edgeK_edgeIdxN0 (k : Fin 10) :
    edgeK (edgeIdxN0 k) = ((edgeN0 k).1.succ, (edgeN0 k).2.succ) := by
  fin_cases k <;> rfl

private lemma G_adj_succ_iff_N (a b : Fin 8) :
    GSimple.Adj a.succ b.succ ↔ NSimple.Adj a b := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (mem_edgeSet_iff s(a.succ, b.succ)).mp h
    have he : s((edge i).1, (edge i).2) = s(a.succ, b.succ) := hi
    rw [Sym2.eq_iff] at he
    fin_cases i <;>
      simp only [edge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two] at he
    all_goals first
      | omega
      | (rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
         · first
           | exact ⟨0, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨1, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨2, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨3, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨4, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨5, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨6, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨7, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨8, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨9, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨10, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨11, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨12, Or.inl (by ext <;> simp [edgeN] <;> omega)⟩
         · first
           | exact ⟨0, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨1, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨2, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨3, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨4, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨5, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨6, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨7, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨8, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨9, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨10, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨11, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩
           | exact ⟨12, Or.inr (by ext <;> simp [edgeN] <;> omega)⟩)
  · rintro ⟨k, hk⟩
    refine (mem_edgeSet_iff s(a.succ, b.succ)).mpr ⟨edgeIdxN k, ?_⟩
    simp only [edgeSym2, edge_edgeIdxN]
    rcases hk with hk | hk <;> rw [hk] <;> simp [Sym2.eq_swap]

private lemma K_adj_succ_iff_N0 (a b : Fin 7) :
    KSimple.Adj a.succ b.succ ↔ N0Simple.Adj a b := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases hk with hk | hk <;>
      simp only [edgeK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two] at hk
    all_goals first
      | omega
      | exact ⟨0, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨0, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨1, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨1, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨2, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨2, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨3, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨3, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨4, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨4, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨5, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨5, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨6, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨6, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨7, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨7, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨8, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨8, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨9, Or.inl (by ext <;> simp [edgeN0] <;> omega)⟩
      | exact ⟨9, Or.inr (by ext <;> simp [edgeN0] <;> omega)⟩
  · rintro ⟨k, hk⟩
    refine ⟨edgeIdxN0 k, ?_⟩
    rw [edgeK_edgeIdxN0]
    rcases hk with hk | hk <;> [exact Or.inl (by rw [hk]); exact Or.inr (by rw [hk])]

private lemma K_adj_zero_iff (a : Fin 7) :
    KSimple.Adj a.succ 0 ↔ a = 4 ∨ a = 2 := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases hk with hk | hk <;>
      simp only [edgeK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two] at hk <;>
      omega
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨1, Or.inr rfl⟩

private lemma G_adj_zero_mem (v : Fin 8) :
    GSimple.Adj 0 v.succ → v ∈ ({0, 1, 2} : Finset (Fin 8)) := by
  intro h
  obtain ⟨i, hi⟩ := (mem_edgeSet_iff s(0, v.succ)).mp h
  have he : s((edge i).1, (edge i).2) = s(0, v.succ) := hi
  rw [Sym2.eq_iff] at he
  fin_cases i <;>
    simp only [edge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two] at he <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Fin.val_two] <;>
    omega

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
      rcases hk with hk | hk <;> rw [hk] <;> simp [Sym2.eq_swap]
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
        (simp only [edgeN0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue, Prod.mk.injEq] at hk;
         rcases hk with ⟨rfl, rfl⟩; simp [idx, edgeIdxN, edge])
    have hi : edgeSym2 idx = s(a.succ.succ, b.succ.succ) := by
      simp only [edgeSym2]
      rcases hidx with h | h <;> rw [h] <;> simp [Sym2.eq_swap]
    rw [pullN0, show Sym2.map (fun v : Fin 7 => v.succ.succ) s(a, b) = edgeSym2 idx from hi.symm,
      resist16_edgeSym2]
    exact hy idx

/-- General exact formula for the `5×5` grounded Laplacian of `N₀` (`paper.tex` Eq. `eq:system`),
expressed directly in terms of `(r, s, t, p, h, x, y, z, w, 1) = (y₆, …, y₁₅)`. -/
def N0Lap5 (c : Fin 10 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  -- Interior vertices of N0: 0 ↦ E(2), 1 ↦ v6(3), 2 ↦ D(4), 3 ↦ v8(5), 4 ↦ F(6)
  -- Edges: 0:r(E-v8), 1:s(D-v8), 2:t(v8-F), 3:p(E-F), 4:h(4-F), 5:x(4-D), 6:y(3-E), 7:z(3-v6), 8:w(v6-D), 9:1(v6-F)
  let r := c 0; let s := c 1; let t := c 2; let p := c 3; let h := c 4
  let x := c 5; let y := c 6; let z := c 7; let w := c 8; let c16 := c 9
  Matrix.of ![
    ![r + p + y, 0,         0,         -r,        -p],
    ![0,         z + w + c16, -w,      0,         -c16],
    ![0,         -w,        s + x + w, -s,        0],
    ![-r,        0,         -s,        r + s + t, -t],
    ![-p,        -c16,      0,         -t,        t + p + h + c16]
  ]

/-- Exact determinant of `N0Lap5` equals `Φ(N₀) / (r s t p h x y z w)` via `eq:source`! -/
theorem det_N0Lap5_eq_source (r s t p h x y z w : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hp : p ≠ 0)
    (hh : h ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hU : Reduction.triU r s t ≠ 0) (hL : Reduction.polyL z w ≠ 0)
    (hS : (1 / x + 1 / Reduction.polyL z w) + 1 / y + (1 / h + w / Reduction.polyL z w) ≠ 0) :
    let U := Reduction.triU r s t
    let L := Reduction.polyL z w
    let α := t / U; let β := s / U + 1 / p; let γ := r / U
    let d := 1 / x + 1 / L; let e := 1 / y; let g := 1 / h + w / L; let k := z / L
    let S := d + e + g; let M := h * x * y * L * S
    let A := (d + k - d ^ 2 / S) + α + γ
    let B := (g + k - g ^ 2 / S) + β + γ
    let C := (k + d * g / S) + γ
    (r * s * t * p * h * x * y * z * w) * (N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, y⁻¹, z⁻¹, w⁻¹, 1]).det
      = U * p * M * (A * B - C ^ 2) := by
  dsimp only
  -- Reorder (E, v6, D, v8, F) -> (v8, v6, E, D, F) and apply two successive Schur complements!
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![3, 1, 0, 2, 4] (by decide)
  rw [← Matrix.det_submatrix_equiv_self σ]
  have hU_eq : Reduction.triU r s t = r * s + r * t + s * t := rfl
  have hL_eq : Reduction.polyL z w = z * w + z + w := rfl
  set M5 := (N0Lap5 ![r⁻¹, s⁻¹, t⁻¹, p⁻¹, h⁻¹, x⁻¹, y⁻¹, z⁻¹, w⁻¹, 1]).submatrix σ σ
  let A11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => M5 (Fin.castAdd 3 i) (Fin.castAdd 3 j)
  let A12 : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j => M5 (Fin.castAdd 3 i) (Fin.natAdd 2 j)
  let A21 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j => M5 (Fin.natAdd 2 i) (Fin.castAdd 3 j)
  let A22 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => M5 (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hblk : M5.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A11 A12 A21 A22 := by
    ext (i | i) (j | j) <;> rfl
  have hdet_blk : M5.det = (Matrix.fromBlocks A11 A12 A21 A22).det := by
    rw [← hblk]
    exact (Matrix.det_reindex_self finSumFinEquiv.symm M5).symm
  rw [hdet_blk]
  have hg8 : r⁻¹ + s⁻¹ + t⁻¹ = Reduction.triU r s t / (r * s * t) := by
    rw [hU_eq]; field_simp [hr, hs, ht]; ring
  have hg6 : z⁻¹ + w⁻¹ + 1 = Reduction.polyL z w / (z * w) := by
    rw [hL_eq]; field_simp [hz, hw]; ring
  have hg8_ne : r⁻¹ + s⁻¹ + t⁻¹ ≠ 0 := by
    rw [hg8]; exact div_ne_zero hU (mul_ne_zero (mul_ne_zero hr hs) ht)
  have hg6_ne : z⁻¹ + w⁻¹ + 1 ≠ 0 := by
    rw [hg6]; exact div_ne_zero hL (mul_ne_zero hz hw)
  haveI : Invertible A11 := by
    refine Matrix.invertibleOfIsUnitDet A11 ?_
    have hdetA : A11.det = (r⁻¹ + s⁻¹ + t⁻¹) * (z⁻¹ + w⁻¹ + 1) := by
      rw [Matrix.det_fin_two]
      simp [A11, M5, N0Lap5, σ]
    rw [hdetA]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hg8_ne hg6_ne)
  rw [Matrix.det_fromBlocks₁₁ A11 A12 A21 A22]
  have hdetA11 : A11.det = (Reduction.triU r s t / (r * s * t)) * (Reduction.polyL z w / (z * w)) := by
    rw [Matrix.det_fin_two]
    simp [A11, M5, N0Lap5, σ]
    rw [← hg8, ← hg6]
  -- Explicit inverse of the diagonal 2×2 pivot block A11
  have hinvA11 : A11⁻¹ = Matrix.diagonal ![(r⁻¹ + s⁻¹ + t⁻¹)⁻¹, (z⁻¹ + w⁻¹ + 1)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A11, M5, N0Lap5, σ, Matrix.mul_apply, Fin.sum_univ_two, hg8_ne, hg6_ne]
  -- Congruence to (v₀, v₀ + v₁, v₀ + v₂) matches eq:system identically!
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![1, 0, 0],
    ![1, 1, 0],
    ![1, 0, 1]
  ]
  have hdetP : P.det = 1 := by
    rw [Matrix.det_fin_three]; simp [P]
  set S3 := A22 - A21 * A11⁻¹ * A12
  have hcong : Pᵀ * S3 * P = Matrix.of ![
    ![(1 / x + 1 / Reduction.polyL z w) + 1 / y + (1 / h + w / Reduction.polyL z w),
      1 / x + 1 / Reduction.polyL z w,
      1 / h + w / Reduction.polyL z w],
    ![1 / x + 1 / Reduction.polyL z w,
      (1 / x + 1 / Reduction.polyL z w) + z / Reduction.polyL z w + t / Reduction.triU r s t + r / Reduction.triU r s t,
      -(z / Reduction.polyL z w) - r / Reduction.triU r s t],
    ![1 / h + w / Reduction.polyL z w,
      -(z / Reduction.polyL z w) - r / Reduction.triU r s t,
      (1 / h + w / Reduction.polyL z w) + z / Reduction.polyL z w + (s / Reduction.triU r s t + 1 / p) + r / Reduction.triU r s t]
  ] := by
    ext i j
    simp only [S3]
    rw [hinvA11]
    fin_cases i <;> fin_cases j <;>
      simp [P, S3, A22, A21, A12, M5, N0Lap5, σ, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_three, hg8, hg6] <;>
      (field_simp [hr, hs, ht, hp, hh, hx, hy, hz, hw, hU, hL]; rw [hU_eq, hL_eq]; ring)
  have hdetS3 : S3.det = (Pᵀ * S3 * P).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetP]; ring
  rw [hdetA11, Matrix.invOf_eq_nonsing_inv, show (A22 - A21 * A11⁻¹ * A12).det = S3.det from rfl, hdetS3, hcong]
  have hschur := (Reduction.vertex6_schur_and_cramer
    ((1 / x + 1 / Reduction.polyL z w) + 1 / y + (1 / h + w / Reduction.polyL z w))
    (1 / x + 1 / Reduction.polyL z w)
    (1 / h + w / Reduction.polyL z w)
    (z / Reduction.polyL z w)
    (t / Reduction.triU r s t)
    (s / Reduction.triU r s t + 1 / p)
    (r / Reduction.triU r s t)
    (1 / y + (1 + w) / Reduction.polyL z w)
    (Reduction.polyL z w) w hS).1
  rw [hschur]
  field_simp [hr, hs, ht, hp, hh, hx, hy, hz, hw, hU, hL]

/-! ## Helper lemmas on weighted forest Laplacians and two-forests -/

private lemma sum_incidenceFinset_eq_sum_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (f : Sym2 V → ℝ) :
    ∑ e ∈ G.incidenceFinset u, f e = ∑ w : V, if G.Adj u w then f s(u, w) else 0 := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun w => s(u, w))
    (fun w hw => (G.mem_incidenceFinset u).mpr
      ⟨G.mem_edgeSet.mpr (Finset.mem_filter.mp hw).2, Sym2.mem_mk_left u w⟩)
    (fun w₁ hw₁ w₂ hw₂ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1.symm (Finset.mem_filter.mp hw₁).2.ne)
    (fun e he => by
      induction e using Sym2.ind with | _ a b =>
      have hm := (G.mem_incidenceFinset u).mp he
      rcases Sym2.mem_iff.mp hm.2 with rfl | rfl
      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_edgeSet.mp hm.1⟩, rfl⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_edgeSet.mp hm.1).symm⟩, Sym2.eq_swap⟩)
    (fun _ _ => rfl)).symm

private lemma sym2_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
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

private lemma forestPoly_pair_eq_add_twoForestToB {V : Type*} [Fintype V] [LinearOrder V]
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
    refine Finset.sum_nbij (fun F => ⟨F.1, F.2.trans hcard_eq⟩)
      (fun F hF => by
        rw [G.mem_rootedForests_iff] at hF ⊢
        simpa [hset] using hF)
      (fun F₁ _ F₂ _ h => Subtype.ext (congrArg Subtype.val h))
      (fun F hF => ⟨⟨F.1, F.2.trans hcard_eq.symm⟩, by
        rw [G.mem_rootedForests_iff] at hF ⊢
        simpa [hset] using hF, Subtype.ext rfl⟩)
      (fun F _ => by
        by_cases h : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a <;>
        simp [h])
  rw [hsum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (rfl : G.rootedForests {a, b} = G.rootedForests {a, b}) fun F hF => ?_
  have hrf := (G.mem_rootedForests_iff {a, b}).mp hF
  have hreach := hrf.2.1 v
  have huniq := hrf.2.2
  rcases hreach with ⟨r, hr, hvr⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · have hnb : ¬ (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v b := fun hvb =>
      hab (huniq a (by simp) b (by simp) (hvr.symm.trans hvb))
    simp only [hvr, hnb, ↓reduceIte, zero_add]
    exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl
  · have hna : ¬ (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 V))).Reachable v a := fun hva =>
      hab (huniq a (by simp) b (by simp) (hva.symm.trans hvr))
    simp only [hvr, hna, ↓reduceIte, add_zero]
    exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl

private lemma twoForestToB_swap_partition {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Sym2 V → ℝ) :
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
    exact Subtype.ext (congrArg Subtype.val h)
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
    exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl

private lemma not_reachable_of_isolated {V : Type*} [DecidableEq V]
    {S : Finset (Sym2 V)} {a b : V} (hab : a ≠ b)
    (hiso : ∀ e ∈ S, a ∉ e) :
    ¬ (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable a b := by
  intro ⟨p⟩
  cases p with
  | nil => exact hab rfl
  | @cons _ w _ hadj _ =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact hiso s(a, w) hadj.1 (Sym2.mem_mk_left a w)

private lemma twoForestToB_pos_of_witness {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b v : V} (hab : a ≠ b)
    (x : Sym2 V → ℝ) (hx : ∀ e ∈ G.edgeFinset, 0 < x e)
    (S : Finset (Sym2 V)) (hcard : S.card = Fintype.card {z : V // z ∉ ({a, b} : Finset V)})
    (hsub : ∀ e ∈ S, e ∈ G.edgeFinset)
    (hreach : ∀ z : V, (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable z a ∨
      (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable z b)
    (hnot_ab : ¬ (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable a b)
    (hvb : (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable v b) :
    0 < G.twoForestToB a b v x := by
  classical
  unfold SimpleGraph.twoForestToB
  have hmem : (⟨S, hcard⟩ : {s : Finset (Sym2 V) // _}) ∈ G.rootedForests {a, b} := by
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
  have hterm_pos : 0 < (if (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).Reachable v b
      then ∏ e ∈ G.edgeFinset \ S, x e else 0) := by
    rw [ite_eq_left hvb]
    exact Finset.prod_pos fun e he => hx e (Finset.mem_sdiff.mp he).1
  refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun F _ => ?_) hmem)
  split_ifs
  · exact Finset.prod_nonneg fun e he => (hx e (Finset.mem_sdiff.mp he).1).le
  · exact le_rfl

/-! ## Positivity of `f₀, q, f₂, f₃, f₄` (`paper.tex` Section 3) -/

theorem f0_pos {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) : 0 < f0 y :=
  NSimple.symanzikPoly_pos 2 NSimple_connected _ (pullN_pos hy)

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
        ∃ e' : Sym2 (Fin 8), e' ∈ NSimple.edgeFinset ∧ Sym2.map Fin.succ e' = s(x, y) := by
    intro x y
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      all_goals try exact Or.inl hi.symm
      all_goals try exact Or.inr (Or.inl hi.symm)
      all_goals try exact Or.inr (Or.inr (Or.inl hi.symm))
      all_goals refine Or.inr (Or.inr (Or.inr ?_))
      · exact ⟨s(1, 2), NSimple.mem_edgeFinset.mpr ⟨0, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(0, 5), NSimple.mem_edgeFinset.mpr ⟨1, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(0, 3), NSimple.mem_edgeFinset.mpr ⟨2, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(3, 6), NSimple.mem_edgeFinset.mpr ⟨3, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(5, 6), NSimple.mem_edgeFinset.mpr ⟨4, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(6, 7), NSimple.mem_edgeFinset.mpr ⟨5, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(3, 7), NSimple.mem_edgeFinset.mpr ⟨6, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(2, 7), NSimple.mem_edgeFinset.mpr ⟨7, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(2, 5), NSimple.mem_edgeFinset.mpr ⟨8, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(1, 3), NSimple.mem_edgeFinset.mpr ⟨9, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(1, 4), NSimple.mem_edgeFinset.mpr ⟨10, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(4, 5), NSimple.mem_edgeFinset.mpr ⟨11, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
      · exact ⟨s(4, 7), NSimple.mem_edgeFinset.mpr ⟨12, Or.inl rfl⟩, by simpa [edgeSym2, edge] using hi⟩
    · rintro (h | h | h | ⟨e', he', hmap⟩)
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
      · induction e' using Sym2.ind with | _ u w =>
        obtain ⟨k, hk⟩ := NSimple.mem_edgeFinset.mp he'
        have hi : edgeSym2 (edgeIdxN k) = s(u.succ, w.succ) := by
          simp only [edgeSym2, edge_edgeIdxN]
          rcases hk with hk | hk <;> rw [hk] <;> simp [Sym2.eq_swap]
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
    · rcases hk with hk | hk <;> cases hk <;> exact Or.inl (by simp [edgeK, Sym2.eq_swap])
    · rcases hk with hk | hk <;> cases hk <;> exact Or.inr (Or.inl (by simp [edgeK, Sym2.eq_swap]))
    all_goals refine Or.inr (Or.inr ?_)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(2, 5), N0Simple.mem_edgeFinset.mpr ⟨0, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(4, 5), N0Simple.mem_edgeFinset.mpr ⟨1, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(5, 6), N0Simple.mem_edgeFinset.mpr ⟨2, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(2, 6), N0Simple.mem_edgeFinset.mpr ⟨3, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(1, 6), N0Simple.mem_edgeFinset.mpr ⟨4, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(1, 4), N0Simple.mem_edgeFinset.mpr ⟨5, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(0, 2), N0Simple.mem_edgeFinset.mpr ⟨6, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(0, 3), N0Simple.mem_edgeFinset.mpr ⟨7, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(3, 4), N0Simple.mem_edgeFinset.mpr ⟨8, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
    · rcases hk with hk | hk <;> (cases hk; exact ⟨s(3, 6), N0Simple.mem_edgeFinset.mpr ⟨9, Or.inl rfl⟩, by simp [edgeK, Sym2.eq_swap]⟩)
  · rintro (h | h | ⟨e', he', hmap⟩)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl⟩
    · induction e' using Sym2.ind with | _ u w =>
      obtain ⟨k, hk⟩ := N0Simple.mem_edgeFinset.mp he'
      have hk' : edgeK (edgeIdxN0 k) = (u.succ, w.succ) ∨ edgeK (edgeIdxN0 k) = (w.succ, u.succ) := by
        rw [edgeK_edgeIdxN0]
        rcases hk with hk | hk <;> [exact Or.inl (by rw [hk]); exact Or.inr (by rw [hk])]
      let k' := edgeIdxN0 k
      simp only [Sym2.eq_iff] at hmap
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

/-! ## Lemma 3.1 (`lem:star`, `eq:star`) on the actual graphs `GSimple` and `NSimple` -/

/-- Schur complement proof of both identities of `paper.tex` Lemma 3.1 (`eq:star`). -/
theorem star_identity_graph_G {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    GSimple.symanzikPoly 3 (resist16 y) =
      f0 y * (y 1 * y 2 + y 1 * y 3 + y 2 * y 3) +
      (f3 y + f4 y) * y 1 + (f2 y + f4 y) * y 2 + (f2 y + f3 y) * y 3 + qPoly y ∧
    f0 y * qPoly y = f2 y * f3 y + f2 y * f4 y + f3 y * f4 y := by
  classical
  let g : Sym2 (Fin 8) → ℝ := fun e => (pullN (resist16 y) e)⁻¹
  let gG : Sym2 (Fin 9) → ℝ := fun e => (resist16 y e)⁻¹
  have hg_pos : ∀ e ∈ NSimple.edgeFinset, 0 < g e := fun e he => inv_pos.mpr (pullN_pos hy e he)
  let R3 : Finset (Fin 8) := {0, 1, 2}
  let Q0 : Matrix {v : Fin 8 // v ∉ R3} {v : Fin 8 // v ∉ R3} ℝ :=
    NSimple.weightedForestLapMatrix R3 g
  have hQ0_pd : Q0.PosDef := weightedForestLapMatrix_posDef NSimple NSimple_connected ⟨0, by simp [R3]⟩ g hg_pos
  haveI : Invertible Q0 := Matrix.invertibleOfIsUnitDet Q0 (isUnit_iff_ne_zero.mpr hQ0_pd.det_pos.ne')
  -- Full 8×8 weighted Laplacian of NSimple
  let LN : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun u w =>
    if u = w then ∑ e ∈ NSimple.incidenceFinset u, g e
    else if NSimple.Adj u w then -g s(u, w) else 0
  have hLN_symm : LNᵀ = LN := by
    ext u w
    simp only [LN, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : u = w
    · subst h; simp
    · simp [h, Ne.symm h, NSimple.adj_comm, Sym2.eq_swap]
  have hLN_rowSum : ∀ u : Fin 8, ∑ w : Fin 8, LN u w = 0 := by
    intro u
    have hdiag : ∑ e ∈ NSimple.incidenceFinset u, g e =
        ∑ w : Fin 8, if NSimple.Adj u w then g s(u, w) else 0 := sum_incidenceFinset_eq_sum_adj NSimple u g
    calc ∑ w : Fin 8, LN u w
        = LN u u + ∑ w ∈ Finset.univ.erase u, LN u w := (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
      _ = (∑ w : Fin 8, if NSimple.Adj u w then g s(u, w) else 0) +
            ∑ w ∈ Finset.univ.erase u, (if NSimple.Adj u w then -g s(u, w) else 0) := by
          simp [LN, hdiag, Finset.sum_congr]
      _ = 0 := by
          rw [← Finset.add_sum_erase _ (fun w => if NSimple.Adj u w then g s(u, w) else 0) (Finset.mem_univ u)]
          simp [NSimple.loopless.irrefl u, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun w _ => by split_ifs <;> ring
  let eInt : Fin 5 ≃ {v : Fin 8 // v ∉ R3} :=
    { toFun := fun i => ⟨⟨i.val + 3, by omega⟩, by simp [R3, Fin.ext_iff]; omega⟩
      invFun := fun v => ⟨v.1.val - 3, by
        have h := v.2; simp only [R3, Finset.mem_insert, Finset.mem_singleton, not_or] at h
        have h0 : v.1.val ≠ 0 := fun e => h.1 (Fin.ext e)
        have h1 : v.1.val ≠ 1 := fun e => h.2.1 (Fin.ext e)
        have h2 : v.1.val ≠ 2 := fun e => h.2.2 (Fin.ext e)
        omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun v => by
        have h := v.2; simp only [R3, Finset.mem_insert, Finset.mem_singleton, not_or] at h
        have h0 : v.1.val ≠ 0 := fun e => h.1 (Fin.ext e)
        have h1 : v.1.val ≠ 1 := fun e => h.2.1 (Fin.ext e)
        have h2 : v.1.val ≠ 2 := fun e => h.2.2 (Fin.ext e)
        ext; dsimp; omega }
  let B3 : Matrix {v : Fin 8 // v ∉ R3} (Fin 3) ℝ := Matrix.of fun u t => LN u.1 ⟨t.val, by omega⟩
  let D3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun s t => LN ⟨s.val, by omega⟩ ⟨t.val, by omega⟩
  let S3 : Matrix (Fin 3) (Fin 3) ℝ := D3 - B3ᵀ * Q0⁻¹ * B3
  have hS3_symm : S3ᵀ = S3 := by
    have hD : D3ᵀ = D3 := by ext s t; exact congrFun (congrFun hLN_symm _) _
    have hQ : (Q0⁻¹)ᵀ = Q0⁻¹ := by
      have hQs : Q0ᵀ = Q0 := by
        ext u w; exact (SimpleGraph.weightedForestLapMatrix_apply NSimple R3 g w.1 u.1).symm ▸ by
          simp [SimpleGraph.weightedForestLapMatrix_apply, eq_comm, NSimple.adj_comm, Sym2.eq_swap]
      rw [← Matrix.transpose_inv, hQs]
    simp [S3, hD, hQ, Matrix.transpose_mul, Matrix.mul_assoc]
  have hR3_split (f : Fin 8 → ℝ) :
      ∑ w : Fin 8, f w = (∑ t : Fin 3, f ⟨t.val, by omega⟩) + ∑ u : {v : Fin 8 // v ∉ R3}, f u.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin 8 => w ∈ R3)]
    congr 1
    · refine (Finset.sum_nbij (fun t : Fin 3 => (⟨t.val, by omega⟩ : Fin 8))
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by fin_cases t <;> simp [R3]⟩)
        (fun t₁ _ t₂ _ h => by ext; simpa using congrArg Fin.val h)
        (fun w hw => by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [R3, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact ⟨0, Finset.mem_univ _, rfl⟩
          · exact ⟨1, Finset.mem_univ _, rfl⟩
          · exact ⟨2, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    · exact (Finset.sum_subtype _ (fun w => by simp [R3]) f).symm
  have hS3_rowSum : ∀ s : Fin 3, S3 s 0 + S3 s 1 + S3 s 2 = 0 := by
    intro s
    have h1Q : Q0 *ᵥ (fun _ => (1 : ℝ)) + B3 *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      ext u
      have hr := hLN_rowSum u.1
      rw [hR3_split] at hr
      change (Q0 *ᵥ fun _ => 1) u + (B3 *ᵥ fun _ => 1) u = 0
      simp only [Matrix.mulVec, dotProduct, mul_one, B3, Matrix.of_apply]
      have hQ_eq : ∑ w : {v : Fin 8 // v ∉ R3}, Q0 u w =
          ∑ w : {v : Fin 8 // v ∉ R3}, LN u.1 w.1 :=
        Finset.sum_congr rfl fun w _ => by
          simp [Q0, SimpleGraph.weightedForestLapMatrix_apply, LN, Subtype.ext_iff]
      rw [hQ_eq]; linarith
    have h1D : B3ᵀ *ᵥ (fun _ => (1 : ℝ)) + D3 *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      ext t
      have hr := hLN_rowSum ⟨t.val, by omega⟩
      rw [hR3_split] at hr
      change (B3ᵀ *ᵥ fun _ => 1) t + (D3 *ᵥ fun _ => 1) t = 0
      simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply, B3, D3, Matrix.of_apply]
      have hB_eq : ∑ u : {v : Fin 8 // v ∉ R3}, LN u.1 ⟨t.val, by omega⟩ =
          ∑ u : {v : Fin 8 // v ∉ R3}, LN ⟨t.val, by omega⟩ u.1 :=
        Finset.sum_congr rfl fun u _ => congrFun (congrFun hLN_symm _) _
      rw [hB_eq]; linarith
    have hmul : S3 *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      have hinv : Q0⁻¹ *ᵥ (B3 *ᵥ fun _ => (1 : ℝ)) = fun _ => (-1 : ℝ) := by
        have : B3 *ᵥ (fun _ => (1 : ℝ)) = -(Q0 *ᵥ fun _ => (1 : ℝ)) := eq_neg_of_add_eq_zero_right h1Q
        rw [this, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ0_pd.det_pos.ne'), Matrix.one_mulVec]
      calc S3 *ᵥ (fun _ => (1 : ℝ))
          = D3 *ᵥ (fun _ => 1) - B3ᵀ *ᵥ (Q0⁻¹ *ᵥ (B3 *ᵥ fun _ => 1)) := by
            simp [S3, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = D3 *ᵥ (fun _ => 1) + B3ᵀ *ᵥ (fun _ => 1) := by
            rw [hinv, Matrix.mulVec_neg]; abel
        _ = 0 := by rw [add_comm]; exact h1D
    have := congrFun hmul s
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  let c01 : ℝ := -S3 0 1
  let c02 : ℝ := -S3 0 2
  let c12 : ℝ := -S3 1 2
  have hS01 : S3 0 1 = -c01 := by simp [c01]
  have hS10 : S3 1 0 = -c01 := by rw [← hS3_symm]; exact hS01
  have hS02 : S3 0 2 = -c02 := by simp [c02]
  have hS20 : S3 2 0 = -c02 := by rw [← hS3_symm]; exact hS02
  have hS12 : S3 1 2 = -c12 := by simp [c12]
  have hS21 : S3 2 1 = -c12 := by rw [← hS3_symm]; exact hS12
  have hS00 : S3 0 0 = c01 + c02 := by linarith [hS3_rowSum 0, hS01, hS02]
  have hS11 : S3 1 1 = c01 + c12 := by linarith [hS3_rowSum 1, hS10, hS12]
  have hS22 : S3 2 2 = c02 + c12 := by linarith [hS3_rowSum 2, hS20, hS21]
  set PN := ∏ e ∈ NSimple.edgeFinset, pullN (resist16 y) e
  have hq_eq : qPoly y = PN * Q0.det :=
    (NSimple.forestPoly_eq_prod_mul_det R3 (pullN (resist16 y)) (fun e he => (pullN_pos hy e he).ne')).symm
  have hq_ne : qPoly y ≠ 0 := (qPoly_pos hy).ne'
  -- Express pairwise forest polynomials via 1×1 Schur complements of Q0
  have hpair_det : ∀ (t : Fin 3),
      (NSimple.weightedForestLapMatrix (R3.erase ⟨t.val, by omega⟩) g).det = Q0.det * S3 t t := by
    intro t
    let tv : Fin 8 := ⟨t.val, by omega⟩
    let Rt := R3.erase tv
    let e : ({v : Fin 8 // v ∉ R3} ⊕ Unit) ≃ {v : Fin 8 // v ∉ Rt} :=
      { toFun := Sum.elim (fun u => ⟨u.1, fun hm => u.2 (Finset.mem_of_mem_erase hm)⟩)
          (fun _ => ⟨tv, Finset.notMem_erase tv R3⟩)
        invFun := fun u => if h : u.1 = tv then Sum.inr () else
          Sum.inl ⟨u.1, fun hm => h (by
            have hn := u.2; simp only [Rt, Finset.mem_erase, not_and] at hn
            by_contra hne; exact hn hne hm)⟩
        left_inv := fun s => by
          rcases s with u | ⟨⟩
          · have hne : u.1 ≠ tv := fun h => u.2 (by rw [h]; fin_cases t <;> simp [tv, R3])
            simp [hne]
          · simp
        right_inv := fun u => by
          by_cases h : u.1 = tv
          · ext; simp [h]
          · ext; simp [h] }
    let B1 : Matrix {v : Fin 8 // v ∉ R3} Unit ℝ := Matrix.of fun u _ => B3 u t
    let D1 : Matrix Unit Unit ℝ := Matrix.of fun _ _ => D3 t t
    have hblk : (NSimple.weightedForestLapMatrix Rt g).submatrix e e =
        Matrix.fromBlocks Q0 B1 B1ᵀ D1 := by
      ext (u | ⟨⟩) (w | ⟨⟩)
      · simp [e, Q0, SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff]
      · simp [e, B1, B3, LN, SimpleGraph.weightedForestLapMatrix_apply,
          show u.1 ≠ tv from fun h => u.2 (by rw [h]; fin_cases t <;> simp [tv, R3])]
      · simp [e, B1, B3, LN, SimpleGraph.weightedForestLapMatrix_apply,
          show tv ≠ w.1 from fun h => w.2 (by rw [← h]; fin_cases t <;> simp [tv, R3]),
          NSimple.adj_comm, Sym2.eq_swap]
      · simp [e, D1, D3, LN, SimpleGraph.weightedForestLapMatrix_apply]
    rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks₁₁ Q0 B1 B1ᵀ D1]
    congr 1
    simp [Matrix.det_unique, S3, D1, B1, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
  have hF12 : f2 y + f3 y = qPoly y * (c01 + c02) := by
    have he1 : R3.erase 0 = ({1, 2} : Finset (Fin 8)) := by decide
    have hsum := (forestPoly_pair_eq_add_twoForestToB NSimple (a := 2) (b := 1) (by decide) 0 (pullN (resist16 y)))
    have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
    rw [hpc] at hsum
    rw [← show f2 y = NSimple.twoForestToB 2 1 0 (pullN (resist16 y)) from rfl,
        ← show f3 y = NSimple.twoForestToB 1 2 0 (pullN (resist16 y)) from rfl] at hsum
    rw [← hsum, ← NSimple.forestPoly_eq_prod_mul_det {1, 2} (pullN (resist16 y))
      (fun e he => (pullN_pos hy e he).ne'), ← he1, hpair_det 0, hS00, hq_eq]
    ring
  have hF02 : f2 y + f4 y = qPoly y * (c01 + c12) := by
    have he1 : R3.erase 1 = ({0, 2} : Finset (Fin 8)) := by decide
    have hsum := forestPoly_pair_eq_add_twoForestToB NSimple (a := 2) (b := 0) (by decide) 1 (pullN (resist16 y))
    have hpc : ({2, 0} : Finset (Fin 8)) = {0, 2} := by decide
    rw [hpc, twoForestToB_swap_partition NSimple (by decide) (by decide) (by decide)] at hsum
    rw [← show f2 y = NSimple.twoForestToB 2 1 0 (pullN (resist16 y)) from rfl,
        ← show f4 y = NSimple.twoForestToB 0 2 1 (pullN (resist16 y)) from rfl] at hsum
    rw [← hsum, ← NSimple.forestPoly_eq_prod_mul_det {0, 2} (pullN (resist16 y))
      (fun e he => (pullN_pos hy e he).ne'), ← he1, hpair_det 1, hS11, hq_eq]
    ring
  have hF01 : f3 y + f4 y = qPoly y * (c02 + c12) := by
    have he1 : R3.erase 2 = ({0, 1} : Finset (Fin 8)) := by decide
    have hsum := forestPoly_pair_eq_add_twoForestToB NSimple (a := 1) (b := 0) (by decide) 2 (pullN (resist16 y))
    have hpc : ({1, 0} : Finset (Fin 8)) = {0, 1} := by decide
    rw [hpc, twoForestToB_swap_partition NSimple (by decide) (by decide) (by decide),
      twoForestToB_swap_partition NSimple (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)] at hsum
    rw [← show f3 y = NSimple.twoForestToB 1 2 0 (pullN (resist16 y)) from rfl,
        ← show f4 y = NSimple.twoForestToB 0 2 1 (pullN (resist16 y)) from rfl] at hsum
    rw [← hsum, ← NSimple.forestPoly_eq_prod_mul_det {0, 1} (pullN (resist16 y))
      (fun e he => (pullN_pos hy e he).ne'), ← he1, hpair_det 2, hS22, hq_eq]
    ring
  have hrec := Network.recover_two_forest (f2 y) (f3 y) (f4 y)
    (qPoly y * (c02 + c12)) (qPoly y * (c01 + c12)) (qPoly y * (c01 + c02))
    (by linarith [hF01]) (by linarith [hF02]) (by linarith [hF12])
  have hf2_eq' : f2 y = qPoly y * c01 := by linarith [hrec.1]
  have hf3_eq' : f3 y = qPoly y * c02 := by linarith [hrec.2.1]
  have hf4_eq' : f4 y = qPoly y * c12 := by linarith [hrec.2.2]
  -- Express f0 = PN * det(Q0) * det(S3_{01})
  have hf0_eq : f0 y = qPoly y * (c01 * c02 + c01 * c12 + c02 * c12) := by
    let e : ({v : Fin 8 // v ∉ R3} ⊕ Fin 2) ≃ {v : Fin 8 // v ≠ (2 : Fin 8)} :=
      { toFun := Sum.elim (fun u => ⟨u.1, fun h => u.2 (by simp [R3, h])⟩)
          (fun t => ⟨⟨t.val, by omega⟩, by fin_cases t <;> decide⟩)
        invFun := fun u =>
          if h0 : u.1 = 0 then Sum.inr 0
          else if h1 : u.1 = 1 then Sum.inr 1
          else Sum.inl ⟨u.1, by simp [R3, h0, h1, u.2]⟩
        left_inv := fun s => by
          rcases s with u | t
          · have h0 : u.1 ≠ 0 := fun h => u.2 (by simp [R3, h])
            have h1 : u.1 ≠ 1 := fun h => u.2 (by simp [R3, h])
            simp [h0, h1]
          · fin_cases t <;> simp
        right_inv := fun u => by
          by_cases h0 : u.1 = 0
          · ext; simp [h0]
          · by_cases h1 : u.1 = 1
            · ext; simp [h1]
            · ext; simp [h0, h1] }
    let B2 : Matrix {v : Fin 8 // v ∉ R3} (Fin 2) ℝ := Matrix.of fun u t => B3 u (Fin.castSucc t)
    let D2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s t => D3 (Fin.castSucc s) (Fin.castSucc t)
    have hblk : (NSimple.weightedReducedLapMatrix 2 g).submatrix e e =
        Matrix.fromBlocks Q0 B2 B2ᵀ D2 := by
      ext (u | s) (w | t)
      · simp [e, Q0, SimpleGraph.weightedReducedLapMatrix_apply,
          SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff]
      · simp [e, B2, B3, LN, SimpleGraph.weightedReducedLapMatrix_apply,
          show u.1 ≠ ⟨t.val, by omega⟩ from fun h => u.2 (by rw [h]; fin_cases t <;> simp [R3])]
      · simp [e, B2, B3, LN, SimpleGraph.weightedReducedLapMatrix_apply,
          show (⟨s.val, by omega⟩ : Fin 8) ≠ w.1 from fun h => w.2 (by rw [← h]; fin_cases s <;> simp [R3]),
          NSimple.adj_comm, Sym2.eq_swap]
      · simp [e, D2, D3, LN, SimpleGraph.weightedReducedLapMatrix_apply, Fin.ext_iff]
    have hdet : (NSimple.weightedReducedLapMatrix 2 g).det =
        Q0.det * (c01 * c02 + c01 * c12 + c02 * c12) := by
      rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks₁₁ Q0 B2 B2ᵀ D2]
      congr 1
      have hsch : (D2 - B2ᵀ * Q0⁻¹ * B2) = Matrix.of ![![S3 0 0, S3 0 1], ![S3 1 0, S3 1 1]] := by
        ext s t; fin_cases s <;> fin_cases t <;>
          simp [S3, D2, B2, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Matrix.invOf_eq_nonsing_inv, hsch, Matrix.det_fin_two]
      simp [hS00, hS01, hS10, hS11]; ring
    rw [show f0 y = NSimple.symanzikPoly 2 (pullN (resist16 y)) from rfl,
      ← NSimple.symanzikPoly_eq_prod_mul_det 2 (pullN (resist16 y))
        (fun e he => (pullN_pos hy e he).ne'), hdet, hq_eq]
    ring
  refine ⟨?_, Network.star_from_conductances (f0 y) (f2 y) (f3 y) (f4 y) (qPoly y)
    c12 c02 c01 hf2_eq' hf3_eq' hf4_eq' (by rw [hf0_eq]; ring)⟩
  -- Part 1: Schur complement of Q0 in GSimple.weightedReducedLapMatrix 3 gG
  let g2 : ℝ := (y 1)⁻¹; let g3 : ℝ := (y 2)⁻¹; let g4 : ℝ := (y 3)⁻¹
  let eG : ({v : Fin 8 // v ∉ R3} ⊕ Fin 3) ≃ {v : Fin 9 // v ≠ (3 : Fin 9)} :=
    { toFun := Sum.elim (fun u => ⟨u.1.succ, fun h => u.2 (by
          have : u.1 = 2 := Fin.succ_injective _ h; simp [R3, this])⟩)
        (fun t => ⟨⟨t.val, by omega⟩, by fin_cases t <;> decide⟩)
      invFun := fun u =>
        if h0 : u.1 = 0 then Sum.inr 0
        else if h1 : u.1 = 1 then Sum.inr 1
        else if h2 : u.1 = 2 then Sum.inr 2
        else Sum.inl ⟨u.1.pred h0, by
          simp only [R3, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => h1 (by have := congrArg Fin.succ h; simpa using this),
            fun h => h2 (by have := congrArg Fin.succ h; simpa using this),
            fun h => u.2 (by have := congrArg Fin.succ h; simpa using this)⟩⟩
      left_inv := fun s => by
        rcases s with u | t
        · have h0 : u.1.succ ≠ 0 := Fin.succ_ne_zero _
          have h1 : u.1.succ ≠ 1 := fun h => u.2 (by
            have : u.1 = 0 := Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm); simp [R3, this])
          have h2 : u.1.succ ≠ 2 := fun h => u.2 (by
            have : u.1 = 1 := Fin.succ_injective _ (h.trans Fin.succ_one_eq_two.symm); simp [R3, this])
          simp [h0, h1, h2]
        · fin_cases t <;> simp
      right_inv := fun u => by
        by_cases h0 : u.1 = 0
        · ext; simp [h0]
        · by_cases h1 : u.1 = 1
          · ext; simp [h1]
          · by_cases h2 : u.1 = 2
            · ext; simp [h2]
            · ext; simp [h0, h1, h2] }
  let BG : Matrix {v : Fin 8 // v ∉ R3} (Fin 3) ℝ :=
    Matrix.of fun u t => if t = 0 then 0 else if t = 1 then B3 u 0 else B3 u 1
  let DG : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![g2 + g3 + g4, -g4,       -g3],
    ![-g4,          D3 0 0 + g4, D3 0 1],
    ![-g3,          D3 1 0,    D3 1 1 + g3]
  ]
  have hblkG : (GSimple.weightedReducedLapMatrix 3 gG).submatrix eG eG =
      Matrix.fromBlocks Q0 BG BGᵀ DG := by
    ext (u | s) (w | t)
    · -- Non-terminal to non-terminal: GSimple matches NSimple identically!
      simp only [eG, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Q0, SimpleGraph.weightedReducedLapMatrix_apply,
        SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff, Fin.succ_inj]
      by_cases huw : u.1 = w.1
      · subst huw; simp [g, gG, pullN]
        refine Finset.sum_nbij (Sym2.map Fin.succ) ?_ ?_ ?_ ?_
        · intro e he
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet] at he ⊢
          refine ⟨?_, Sym2.mem_map_of_mem Fin.succ he.2⟩
          have hmem : Sym2.map Fin.succ e ∈ GSimple.edgeFinset := by
            rw [edgeFinset_G_eq_insert_N]; simp [Finset.mem_image, NSimple.mem_edgeFinset.mpr he.1]
          exact GSimple.mem_edgeFinset.mp hmem
        · intro e₁ _ e₂ _ h; exact sym2_map_inj (Fin.succ_injective _) h
        · intro e he
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet] at he
          have hmem : e ∈ GSimple.edgeFinset := GSimple.mem_edgeFinset.mpr he.1
          rw [edgeFinset_G_eq_insert_N] at hmem
          simp only [Finset.mem_insert, Finset.mem_image] at hmem
          have hnot0 : (0 : Fin 9) ∉ e := fun h0 => by
            induction e using Sym2.ind with | _ a b =>
            have : a = 0 ∨ b = 0 := Sym2.mem_iff.mp h0
            have hne : u.1.succ ≠ 0 := Fin.succ_ne_zero _
            have h_in : u.1.succ = a ∨ u.1.succ = b := Sym2.mem_iff.mp he.2
            have := he.1; simp only [mem_edgeSet_iff] at this
            rcases this with ⟨i, hi⟩
            rcases h_in with rfl | rfl <;> rcases h0 with h0' | h0'
            · simp at h0'
            · exact u.2 (by
                exact G_adj_zero_mem u.1 (by rw [← mem_edgeSet_iff, ← hi]; simp [h0']))
            · exact u.2 (by
                exact G_adj_zero_mem u.1 (by rw [← mem_edgeSet_iff, ← hi, Sym2.eq_swap]; simp [h0']))
            · simp at h0'
          rcases hmem with h1 | h2 | h3 | ⟨e', he', rfl⟩
          · exact absurd (by rw [h1]; decide : (0 : Fin 9) ∈ e) hnot0
          · exact absurd (by rw [h2]; decide : (0 : Fin 9) ∈ e) hnot0
          · exact absurd (by rw [h3]; decide : (0 : Fin 9) ∈ e) hnot0
          · refine ⟨e', (NSimple.mem_incidenceFinset u.1).mpr ⟨NSimple.mem_edgeFinset.mp he', ?_⟩, rfl⟩
            rcases (Sym2.mem_map.mp he.2) with ⟨x, hx, hx_eq⟩
            rwa [Fin.succ_injective _ hx_eq] at hx
        · intro e _; rfl
      · simp only [huw, ↓reduceIte]
        have hadj_iff : GSimple.Adj u.1.succ w.1.succ ↔ NSimple.Adj u.1 w.1 :=
          G_adj_succ_iff_N u.1 w.1
        simp [hadj_iff, g, gG, pullN]
    · -- Non-terminal to {0, 1, 2}
      fin_cases t <;> simp [eG, BG, B3, LN, g, gG, pullN, SimpleGraph.weightedReducedLapMatrix_apply]
      · have hnot : ¬ GSimple.Adj u.1.succ 0 := fun h => u.2 (G_adj_zero_mem u.1 h.symm)
        simp [hnot, Fin.succ_ne_zero]
      · have hadj : GSimple.Adj u.1.succ 1 ↔ NSimple.Adj u.1 0 := G_adj_succ_iff_N u.1 0
        have hne : u.1 ≠ 0 := fun h => u.2 (by simp [R3, h])
        simp [hadj, hne, show u.1.succ ≠ (1 : Fin 9) from fun h => hne (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))]
      · have hadj : GSimple.Adj u.1.succ 2 ↔ NSimple.Adj u.1 1 := G_adj_succ_iff_N u.1 1
        have hne : u.1 ≠ 1 := fun h => u.2 (by simp [R3, h])
        simp [hadj, hne, show u.1.succ ≠ (2 : Fin 9) from fun h => hne (Fin.succ_injective _ (h.trans Fin.succ_one_eq_two.symm))]
    · -- {0, 1, 2} to non-terminal (transpose)
      fin_cases s <;> simp [eG, BG, B3, LN, g, gG, pullN, SimpleGraph.weightedReducedLapMatrix_apply]
      · have hnot : ¬ GSimple.Adj 0 w.1.succ := fun h => w.2 (G_adj_zero_mem w.1 h)
        simp [hnot, (Fin.succ_ne_zero _).symm]
      · have hadj : GSimple.Adj 1 w.1.succ ↔ NSimple.Adj 0 w.1 := G_adj_succ_iff_N 0 w.1
        have hne : w.1 ≠ 0 := fun h => w.2 (by simp [R3, h])
        simp [hadj, hne.symm, show (1 : Fin 9) ≠ w.1.succ from fun h => hne (Fin.succ_injective _ (h.symm.trans Fin.succ_zero_eq_one.symm)),
          Sym2.eq_swap]
      · have hadj : GSimple.Adj 2 w.1.succ ↔ NSimple.Adj 1 w.1 := G_adj_succ_iff_N 1 w.1
        have hne : w.1 ≠ 1 := fun h => w.2 (by simp [R3, h])
        simp [hadj, hne.symm, show (2 : Fin 9) ≠ w.1.succ from fun h => hne (Fin.succ_injective _ (h.symm.trans Fin.succ_one_eq_two.symm)),
          Sym2.eq_swap]
    · -- {0, 1, 2} to {0, 1, 2}: explicit 3×3 block
      have hG_inc (u : Fin 9) : ∑ e ∈ GSimple.incidenceFinset u, gG e =
          ∑ w : Fin 9, if GSimple.Adj u w then gG s(u, w) else 0 := sum_incidenceFinset_eq_sum_adj GSimple u gG
      have hN_inc (u : Fin 8) : ∑ e ∈ NSimple.incidenceFinset u, g e =
          ∑ w : Fin 8, if NSimple.Adj u w then g s(u, w) else 0 := sum_incidenceFinset_eq_sum_adj NSimple u g
      have hG_edge (i : Fin 16) : gG (edgeSym2 i) = (y i)⁻¹ := by
        simp only [gG, resist16_edgeSym2]
      have hG_adj_eval : ∀ a b : Fin 9, GSimple.Adj a b ↔ ∃ i : Fin 16, edgeSym2 i = s(a, b) :=
        fun a b => mem_edgeSet_iff s(a, b)
      fin_cases s <;> fin_cases t <;>
        simp only [eG, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₂, DG, D3, LN, Matrix.of_apply,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          SimpleGraph.weightedReducedLapMatrix_apply, Subtype.ext_iff,
          Fin.ext_iff, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff]
      · rw [hG_inc, Fin.sum_univ_nine]
        have h0 : ¬ GSimple.Adj 0 0 := by decide
        have h1 : GSimple.Adj 0 1 := by decide
        have h2 : GSimple.Adj 0 2 := by decide
        have h3 : GSimple.Adj 0 3 := by decide
        have h4 : ¬ GSimple.Adj 0 4 := by decide
        have h5 : ¬ GSimple.Adj 0 5 := by decide
        have h6 : ¬ GSimple.Adj 0 6 := by decide
        have h7 : ¬ GSimple.Adj 0 7 := by decide
        have h8 : ¬ GSimple.Adj 0 8 := by decide
        simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, add_zero, zero_add]
        rw [show s(0, 1) = edgeSym2 3 from by decide,
          show s(0, 2) = edgeSym2 2 from by decide,
          show s(0, 3) = edgeSym2 1 from by decide,
          hG_edge, hG_edge, hG_edge]
        simp [g2, g3, g4]; ring
      · rw [ite_eq_left (by decide : GSimple.Adj 0 1),
          show s(0, 1) = edgeSym2 3 from by decide, hG_edge]
      · rw [ite_eq_left (by decide : GSimple.Adj 0 2),
          show s(0, 2) = edgeSym2 2 from by decide, hG_edge]
      · rw [ite_eq_left (by decide : GSimple.Adj 1 0),
          show s(1, 0) = edgeSym2 3 from by decide, hG_edge]
      · rw [hG_inc, hN_inc, Fin.sum_univ_nine, Fin.sum_univ_eight]
        have h10 : GSimple.Adj 1 0 := by decide
        have h1s : ∀ w : Fin 8, GSimple.Adj 1 w.succ ↔ NSimple.Adj 0 w := G_adj_succ_iff_N 0
        simp only [h10, ↓reduceIte, h1s]
        rw [show s(1, 0) = edgeSym2 3 from by decide, hG_edge]
        simp only [g, gG, pullN, Fin.succ_zero_eq_one, g4]
        ring
      · have h12 : GSimple.Adj 1 2 ↔ NSimple.Adj 0 1 := G_adj_succ_iff_N 0 1
        simp only [h12, g, gG, pullN, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      · rw [ite_eq_left (by decide : GSimple.Adj 2 0),
          show s(2, 0) = edgeSym2 2 from by decide, hG_edge]
      · have h21 : GSimple.Adj 2 1 ↔ NSimple.Adj 1 0 := G_adj_succ_iff_N 1 0
        simp only [h21, g, gG, pullN, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      · rw [hG_inc, hN_inc, Fin.sum_univ_nine, Fin.sum_univ_eight]
        have h20 : GSimple.Adj 2 0 := by decide
        have h2s : ∀ w : Fin 8, GSimple.Adj 2 w.succ ↔ NSimple.Adj 1 w := G_adj_succ_iff_N 1
        simp only [h20, ↓reduceIte, h2s]
        rw [show s(2, 0) = edgeSym2 2 from by decide, hG_edge]
        simp only [g, gG, pullN, Fin.succ_one_eq_two, g3]
        ring
  have hdetG : (GSimple.weightedReducedLapMatrix 3 gG).det =
      Q0.det * (Matrix.of ![
        ![g2 + g3 + g4, -g4, -g3],
        ![-g4, S3 0 0 + g4, S3 0 1],
        ![-g3, S3 1 0, S3 1 1 + g3]
      ]).det := by
    rw [← Matrix.det_submatrix_equiv_self eG, hblkG, Matrix.det_fromBlocks₁₁ Q0 BG BGᵀ DG,
      Matrix.invOf_eq_nonsing_inv]
    congr 1
    ext s t; fin_cases s <;> fin_cases t <;>
      simp [S3, DG, BG, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← GSimple.symanzikPoly_eq_prod_mul_det 3 (resist16 y)
      (fun e he => by
        obtain ⟨i, hi⟩ := (mem_edgeSet_iff _).mp (GSimple.mem_edgeFinset.mp he)
        rw [← hi, resist16_edgeSym2]; exact (hy i).ne'),
    prod_edgeFinset_G, hdetG]
  have hdet3 : (Matrix.of ![
      ![g2 + g3 + g4, -g4, -g3],
      ![-g4, S3 0 0 + g4, S3 0 1],
      ![-g3, S3 1 0, S3 1 1 + g3]
    ]).det =
      g2 * g3 * g4 + (c01 + c02) * g2 * g3 + (c01 + c12) * g2 * g4 + (c02 + c12) * g3 * g4 +
        (c01 * c02 + c01 * c12 + c02 * c12) * (g2 + g3 + g4) := by
    rw [Matrix.det_fin_three]
    simp [hS00, hS01, hS10, hS11]
    ring
  rw [hdet3]
  have h1 : y 1 * y 2 * y 3 * PN * Q0.det = y 1 * y 2 * y 3 * qPoly y := by rw [hq_eq]; ring
  rw [← mul_assoc, h1]
  simp only [g2, g3, g4]
  have hy1 := (hy 1).ne'; have hy2 := (hy 2).ne'; have hy3 := (hy 3).ne'
  rw [hf0_eq, hf2_eq', hf3_eq', hf4_eq']
  field_simp [hy1, hy2, hy3]
  ring

/-! ## Edge `34` cut (`eq:cut`) and vertex-`2` path reduction (`eq:five`) -/

theorem eq_cut_graph_G {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    f2 y = y 0 * uK y ∧ f3 y = y 0 * vK y ∧ f0 y = y 0 * psiK y + uK y + vK y := by
  classical
  have hN_pos := pullN_pos hy
  have hK_pos : ∀ e ∈ KSimple.edgeFinset, 0 < pullN (resist16 y) e := fun e he =>
    hN_pos e (by rw [edgeFinset_N_eq_insert_K]; exact Finset.mem_insert_of_mem he)
  -- Helper: any {1,2}-rooted forest of NSimple avoids edge s(1,2)
  have hbij_12 : ∀ (b a v : Fin 8), ({a, b} : Finset (Fin 8)) = {1, 2} →
      NSimple.twoForestToB a b v (pullN (resist16 y)) =
        y 0 * KSimple.twoForestToB a b v (pullN (resist16 y)) := by
    intro b a v hpair
    have hcard : Fintype.card {z : Fin 8 // z ∉ ({a, b} : Finset (Fin 8))} =
        Fintype.card {z : Fin 8 // z ∉ ({a, b} : Finset (Fin 8))} := rfl
    unfold SimpleGraph.twoForestToB
    rw [Finset.mul_sum]
    refine Finset.sum_nbij id ?_ (fun _ _ _ _ h => h) ?_ ?_
    · intro F hF
      rw [NSimple.mem_rootedForests_iff] at hF
      rw [KSimple.mem_rootedForests_iff]
      refine ⟨fun e he => ?_, hF.2.1, hF.2.2⟩
      have hne : e ≠ s(1, 2) := by
        intro heq; subst heq
        have hadj : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 (Fin 8)))).Adj 1 2 := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, by decide⟩
        have h12 := hF.2.2 1 (by rw [hpair]; simp) 2 (by rw [hpair]; simp) hadj.reachable
        exact absurd h12 (by decide)
      have hm := NSimple.mem_edgeFinset.mpr (hF.1 he)
      rw [edgeFinset_N_eq_insert_K, Finset.mem_insert] at hm
      exact KSimple.mem_edgeFinset.mp (hm.resolve_left hne)
    · intro F hF
      rw [KSimple.mem_rootedForests_iff] at hF
      refine ⟨F, (NSimple.mem_rootedForests_iff _).mpr ⟨fun e he => ?_, hF.2.1, hF.2.2⟩, rfl⟩
      exact NSimple.mem_edgeFinset.mp (by
        rw [edgeFinset_N_eq_insert_K]
        exact Finset.mem_insert_of_mem (KSimple.mem_edgeFinset.mpr (hF.1 he)))
    · intro F hF
      by_cases hvb : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 (Fin 8)))).Reachable v b
      · rw [ite_eq_left hvb, ite_eq_left hvb]
        have hnot12 : (s(1, 2) : Sym2 (Fin 8)) ∉ F.1 := fun hm => by
          have hrf := (NSimple.mem_rootedForests_iff _).mp hF
          have hadj : (SimpleGraph.fromEdgeSet (↑F.1 : Set (Sym2 (Fin 8)))).Adj 1 2 := by
            rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hm, by decide⟩
          exact absurd (hrf.2.2 1 (by rw [hpair]; simp) 2 (by rw [hpair]; simp) hadj.reachable) (by decide)
        have hsdiff : NSimple.edgeFinset \ F.1 = insert s(1, 2) (KSimple.edgeFinset \ F.1) := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_insert, edgeFinset_N_eq_insert_K]
          constructor
          · rintro ⟨rfl | hK, hF'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hK, hF'⟩
          · rintro (rfl | ⟨hK, hF'⟩)
            · exact ⟨Or.inl rfl, hnot12⟩
            · exact ⟨Or.inr hK, hF'⟩
        have hnot_s : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.edgeFinset \ F.1 := fun hm =>
          (by rw [KSimple.mem_edgeFinset]; decide : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.edgeFinset)
            (Finset.mem_sdiff.mp hm).1
        rw [show (∏ e ∈ NSimple.edgeFinset \ F.1, pullN (resist16 y) e) =
            ∏ e ∈ insert s(1, 2) (KSimple.edgeFinset \ F.1), pullN (resist16 y) e from
          Finset.prod_congr (by ext e; simp [hsdiff]) fun _ _ => rfl,
          Finset.prod_insert hnot_s]
        have h0 : pullN (resist16 y) s(1, 2) = y 0 := resist16_edgeSym2 y 0
        rw [h0]
        exact congrArg (y 0 * ·) (Finset.prod_congr (by ext e; simp) fun _ _ => rfl)
      · rw [ite_eq_right hvb, ite_eq_right hvb, mul_zero]
  refine ⟨hbij_12 1 2 0 (by decide), hbij_12 2 1 0 (by decide), ?_⟩
  -- Part 3: f0 = y0 * psiK + uK + vK via rank-1 update LN2 = LK2 + (y0)⁻¹ e₁ e₁ᵀ
  let g : Sym2 (Fin 8) → ℝ := fun e => (pullN (resist16 y) e)⁻¹
  let LN2 := NSimple.weightedReducedLapMatrix 2 g
  let LK2 := KSimple.weightedReducedLapMatrix 2 g
  let e : ({v : Fin 8 // v ∉ ({1, 2} : Finset (Fin 8))} ⊕ Unit) ≃ {v : Fin 8 // v ≠ (2 : Fin 8)} :=
    { toFun := Sum.elim (fun u => ⟨u.1, fun h => u.2 (by simp [h])⟩) (fun _ => ⟨1, by decide⟩)
      invFun := fun u => if h : u.1 = 1 then Sum.inr () else Sum.inl ⟨u.1, by simp [h, u.2]⟩
      left_inv := fun s => by
        rcases s with u | ⟨⟩
        · simp [show u.1 ≠ 1 from fun h => u.2 (by simp [h])]
        · simp
      right_inv := fun u => by
        by_cases h : u.1 = 1
        · ext; simp [h]
        · ext; simp [h] }
  let Q12 := KSimple.weightedForestLapMatrix {1, 2} g
  let b1 : Matrix {v : Fin 8 // v ∉ ({1, 2} : Finset (Fin 8))} Unit ℝ :=
    Matrix.of fun u _ => LK2 ⟨u.1, fun h => u.2 (by simp [h])⟩ ⟨1, by decide⟩
  let d1 : ℝ := LK2 ⟨1, by decide⟩ ⟨1, by decide⟩
  have hLK_blk : LK2.submatrix e e = Matrix.fromBlocks Q12 b1 b1ᵀ (Matrix.of fun _ _ => d1) := by
    ext (u | ⟨⟩) (w | ⟨⟩) <;>
      simp [e, LK2, Q12, b1, d1, SimpleGraph.weightedReducedLapMatrix_apply,
        SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff]
    · have : ∀ a b : Fin 8, KSimple.Adj a b → a ≠ b := fun _ _ h => h.ne
      simp [KSimple.adj_comm, Sym2.eq_swap]
  have hLN_blk : LN2.submatrix e e = Matrix.fromBlocks Q12 b1 b1ᵀ (Matrix.of fun _ _ => d1 + (y 0)⁻¹) := by
    ext (u | ⟨⟩) (w | ⟨⟩)
    · simp only [e, LN2, Q12, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, SimpleGraph.weightedReducedLapMatrix_apply,
        SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff]
      by_cases huw : u.1 = w.1
      · subst huw; simp only [↓reduceIte]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e'; simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet,
          ← SimpleGraph.mem_edgeFinset, edgeFinset_N_eq_insert_K, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hK, hmem⟩
          · exfalso; rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> exact u.2 (by simp)
          · exact ⟨hK, hmem⟩
        · rintro ⟨hK, hmem⟩; exact ⟨Or.inr hK, hmem⟩
      · simp only [huw, ↓reduceIte]
        have hadj : NSimple.Adj u.1 w.1 ↔ KSimple.Adj u.1 w.1 := by
          simp only [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
            edgeFinset_N_eq_insert_K, Finset.mem_insert]
          constructor
          · rintro (heq | hK)
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact u.2 (by simp)
            · exact hK
          · exact Or.inr
        simp [hadj]
    · simp only [e, LN2, b1, LK2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        SimpleGraph.weightedReducedLapMatrix_apply, Subtype.ext_iff,
        show u.1 ≠ 1 from fun h => u.2 (by simp [h]), ↓reduceIte]
      have hadj : NSimple.Adj u.1 1 ↔ KSimple.Adj u.1 1 := by
        simp only [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
          edgeFinset_N_eq_insert_K, Finset.mem_insert]
        constructor
        · rintro (heq | hK)
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact u.2 (by simp)
          · exact hK
        · exact Or.inr
      simp [hadj]
    · simp only [e, LN2, b1, LK2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply,
        SimpleGraph.weightedReducedLapMatrix_apply, Subtype.ext_iff,
        show (1 : Fin 8) ≠ w.1 from fun h => w.2 (by simp [← h]), ↓reduceIte]
      have hadj : NSimple.Adj 1 w.1 ↔ KSimple.Adj w.1 1 := by
        rw [KSimple.adj_comm]
        simp only [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
          edgeFinset_N_eq_insert_K, Finset.mem_insert]
        constructor
        · rintro (heq | hK)
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact w.2 (by simp)
          · exact hK
        · exact Or.inr
      simp [hadj, Sym2.eq_swap]
    · simp only [e, LN2, d1, LK2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        SimpleGraph.weightedReducedLapMatrix_apply, ↓reduceIte]
      have hinc : NSimple.incidenceFinset 1 = insert s(1, 2) (KSimple.incidenceFinset 1) := by
        ext e'; simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet,
          Finset.mem_insert, ← SimpleGraph.mem_edgeFinset, edgeFinset_N_eq_insert_K]
        constructor
        · rintro ⟨rfl | hK, hm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hK, hm⟩
        · rintro (rfl | ⟨hK, hm⟩)
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr hK, hm⟩
      have hnot : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.incidenceFinset 1 := fun hm =>
        (by rw [KSimple.mem_edgeFinset]; decide : (s(1, 2) : Sym2 (Fin 8)) ∉ KSimple.edgeFinset)
          (KSimple.mem_edgeFinset.mpr ((KSimple.mem_incidenceFinset 1).mp hm).1)
      rw [hinc, Finset.sum_insert hnot]
      have hval : g s(1, 2) = (y 0)⁻¹ := by
        show (resist16 y (edgeSym2 0))⁻¹ = (y 0)⁻¹
        rw [resist16_edgeSym2]
      rw [hval]; ring
  have hQ12_pd : Q12.PosDef := weightedForestLapMatrix_posDef KSimple KSimple_connected ⟨1, by simp⟩ g
    (fun e he => inv_pos.mpr (hK_pos e he))
  haveI : Invertible Q12 := Matrix.invertibleOfIsUnitDet Q12 (isUnit_iff_ne_zero.mpr hQ12_pd.det_pos.ne')
  have hdet_rel : LN2.det = LK2.det + (y 0)⁻¹ * Q12.det := by
    rw [← Matrix.det_submatrix_equiv_self e, hLN_blk,
      ← Matrix.det_submatrix_equiv_self e, hLK_blk,
      Matrix.det_fromBlocks₁₁ Q12 b1 b1ᵀ (Matrix.of fun _ _ => d1 + (y 0)⁻¹),
      Matrix.det_fromBlocks₁₁ Q12 b1 b1ᵀ (Matrix.of fun _ _ => d1)]
    simp only [Matrix.det_unique, Matrix.sub_apply, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero]
    ring
  rw [show f0 y = NSimple.symanzikPoly 2 (pullN (resist16 y)) from rfl,
    ← NSimple.symanzikPoly_eq_prod_mul_det 2 (pullN (resist16 y)) (fun e he => (hN_pos e he).ne'),
    prod_edgeFinset_N, hdet_rel]
  have hpsi : (∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * LK2.det = psiK y :=
    KSimple.symanzikPoly_eq_prod_mul_det 2 (pullN (resist16 y)) (fun e he => (hK_pos e he).ne')
  have hphi : (∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * Q12.det = phiK y :=
    KSimple.forestPoly_eq_prod_mul_det {1, 2} (pullN (resist16 y)) (fun e he => (hK_pos e he).ne')
  have hphi_uv : phiK y = uK y + vK y := by
    have hsum := forestPoly_pair_eq_add_twoForestToB KSimple (a := 2) (b := 1) (by decide) 0 (pullN (resist16 y))
    have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
    rw [hpc] at hsum; exact hsum
  have hy0 := (hy 0).ne'
  calc y 0 * (∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * (LK2.det + (y 0)⁻¹ * Q12.det)
      = y 0 * ((∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * LK2.det) +
          (y 0 * (y 0)⁻¹) * ((∏ e ∈ KSimple.edgeFinset, pullN (resist16 y) e) * Q12.det) := by ring
    _ = y 0 * psiK y + 1 * phiK y := by rw [hpsi, hphi, mul_inv_cancel₀ hy0]
    _ = y 0 * psiK y + uK y + vK y := by rw [hphi_uv]; ring

/-! ## Concrete `N₀` Laplacian identification (`eq:source`) -/

theorem N0_weightedForestLapMatrix_eq_N0Lap5 {y : Fin 16 → ℝ} (hy15 : y 15 = 1) :
    let e5 : Fin 5 ≃ {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} :=
      { toFun := fun i => ⟨⟨i.val + 2, by omega⟩, by simp [Fin.ext_iff]; omega⟩
        invFun := fun v => ⟨v.1.val - 2, by
          have h := v.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
          have h0 : v.1.val ≠ 0 := fun e => h.1 (Fin.ext e)
          have h1 : v.1.val ≠ 1 := fun e => h.2 (Fin.ext e)
          omega⟩
        left_inv := fun i => by ext; simp
        right_inv := fun v => by
          have h := v.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
          have h0 : v.1.val ≠ 0 := fun e => h.1 (Fin.ext e)
          have h1 : v.1.val ≠ 1 := fun e => h.2 (Fin.ext e)
          ext; dsimp; omega }
    (N0Simple.weightedForestLapMatrix {0, 1} (fun e => (pullN0 (resist16 y) e)⁻¹)).submatrix e5 e5 =
      N0Lap5 ![(y 6)⁻¹, (y 7)⁻¹, (y 8)⁻¹, (y 9)⁻¹, (y 10)⁻¹,
               (y 11)⁻¹, (y 12)⁻¹, (y 13)⁻¹, (y 14)⁻¹, 1] := by
  intro e5
  have hinc_eq_adj : ∀ (u : Fin 7) (f : Sym2 (Fin 7) → ℝ),
      ∑ e ∈ N0Simple.incidenceFinset u, f e = ∑ w : Fin 7, if N0Simple.Adj u w then f s(u, w) else 0 := by
    intro u f
    rw [← Finset.sum_filter]
    refine (Finset.sum_nbij (fun w => s(u, w))
      (fun w hw => (N0Simple.mem_incidenceFinset u).mpr
        ⟨N0Simple.mem_edgeSet.mpr (Finset.mem_filter.mp hw).2, Sym2.mem_mk_left u w⟩)
      (fun w₁ hw₁ w₂ hw₂ h => by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd h1.symm (Finset.mem_filter.mp hw₁).2.ne)
      (fun e he => by
        induction e using Sym2.ind with | _ a b =>
        have hm := (N0Simple.mem_incidenceFinset u).mp he
        rcases Sym2.mem_iff.mp hm.2 with rfl | rfl
        · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, N0Simple.mem_edgeSet.mp hm.1⟩, rfl⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (N0Simple.mem_edgeSet.mp hm.1).symm⟩, Sym2.eq_swap⟩)
      (fun _ _ => rfl)).symm
  have he_inv (u w : Fin 7) (i : Fin 16) (h : s(u.succ.succ, w.succ.succ) = edgeSym2 i) :
      (pullN0 (resist16 y) s(u, w))⁻¹ = (y i)⁻¹ := by
    change (resist16 y s(u.succ.succ, w.succ.succ))⁻¹ = (y i)⁻¹
    rw [h, resist16_edgeSym2]
  have hAdj_row (u : Fin 7) :
      ∀ w : Fin 7, N0Simple.Adj u w ↔
        match u.val, w.val with
        | 2, 0 | 2, 5 | 2, 6 => True
        | 3, 0 | 3, 4 | 3, 6 => True
        | 4, 1 | 4, 3 | 4, 5 => True
        | 5, 2 | 5, 4 | 5, 6 => True
        | 6, 1 | 6, 2 | 6, 3 | 6, 5 => True
        | 0, 2 | 0, 3 | 1, 4 | 1, 6 => True
        | _, _ => False := by
    intro w
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k <;> rcases hk with hk | hk <;>
        (simp only [edgeN0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue, Prod.mk.injEq] at hk;
         rcases hk with ⟨rfl, rfl⟩; simp)
    · fin_cases u <;> fin_cases w <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] <;>
        intro h
      all_goals try exact h.elim
      · exact ⟨6, Or.inl rfl⟩
      · exact ⟨7, Or.inl rfl⟩
      · exact ⟨5, Or.inl rfl⟩
      · exact ⟨4, Or.inl rfl⟩
      · exact ⟨6, Or.inr rfl⟩
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨3, Or.inl rfl⟩
      · exact ⟨7, Or.inr rfl⟩
      · exact ⟨8, Or.inl rfl⟩
      · exact ⟨9, Or.inl rfl⟩
      · exact ⟨5, Or.inr rfl⟩
      · exact ⟨8, Or.inr rfl⟩
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
      · exact ⟨1, Or.inr rfl⟩
      · exact ⟨2, Or.inl rfl⟩
      · exact ⟨4, Or.inr rfl⟩
      · exact ⟨3, Or.inr rfl⟩
      · exact ⟨9, Or.inr rfl⟩
      · exact ⟨2, Or.inr rfl⟩
  ext i j
  simp only [Matrix.submatrix_apply, SimpleGraph.weightedForestLapMatrix_apply, N0Lap5, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [e5, Equiv.coe_fn_mk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      Subtype.ext_iff, Fin.ext_iff, Nat.reduceAdd, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff]
  all_goals try (rw [hinc_eq_adj, Fin.sum_univ_seven])
  all_goals simp only [hAdj_row, ite_true, ite_false, add_zero, zero_add]
  all_goals first
    | rfl
    | (rw [he_inv 2 5 6 (by simp [edgeSym2, edge]), he_inv 2 6 9 (by simp [edgeSym2, edge]),
           he_inv 2 0 12 (by simp [edgeSym2, edge, Sym2.eq_swap])]; ring)
    | (rw [he_inv 3 0 13 (by simp [edgeSym2, edge, Sym2.eq_swap]), he_inv 3 4 14 (by simp [edgeSym2, edge]),
           he_inv 3 6 15 (by simp [edgeSym2, edge]), hy15, inv_one]; ring)
    | (rw [he_inv 4 5 7 (by simp [edgeSym2, edge]), he_inv 4 1 11 (by simp [edgeSym2, edge, Sym2.eq_swap]),
           he_inv 4 3 14 (by simp [edgeSym2, edge, Sym2.eq_swap])]; ring)
    | (rw [he_inv 5 2 6 (by simp [edgeSym2, edge, Sym2.eq_swap]), he_inv 5 4 7 (by simp [edgeSym2, edge, Sym2.eq_swap]),
           he_inv 5 6 8 (by simp [edgeSym2, edge])]; ring)
    | (rw [he_inv 6 5 8 (by simp [edgeSym2, edge, Sym2.eq_swap]), he_inv 6 2 9 (by simp [edgeSym2, edge, Sym2.eq_swap]),
           he_inv 6 1 10 (by simp [edgeSym2, edge, Sym2.eq_swap]), he_inv 6 3 15 (by simp [edgeSym2, edge, Sym2.eq_swap]),
           hy15, inv_one]; ring)
    | (simp only [neg_inj]; first
        | exact he_inv 2 5 6 (by simp [edgeSym2, edge])
        | exact he_inv 5 2 6 (by simp [edgeSym2, edge, Sym2.eq_swap])
        | exact he_inv 4 5 7 (by simp [edgeSym2, edge])
        | exact he_inv 5 4 7 (by simp [edgeSym2, edge, Sym2.eq_swap])
        | exact he_inv 5 6 8 (by simp [edgeSym2, edge])
        | exact he_inv 6 5 8 (by simp [edgeSym2, edge, Sym2.eq_swap])
        | exact he_inv 2 6 9 (by simp [edgeSym2, edge])
        | exact he_inv 6 2 9 (by simp [edgeSym2, edge, Sym2.eq_swap])
        | exact he_inv 3 4 14 (by simp [edgeSym2, edge])
        | exact he_inv 4 3 14 (by simp [edgeSym2, edge, Sym2.eq_swap])
        | (rw [he_inv 3 6 15 (by simp [edgeSym2, edge]), hy15, inv_one])
        | (rw [he_inv 6 3 15 (by simp [edgeSym2, edge, Sym2.eq_swap]), hy15, inv_one]))

/-! ## Vertex-`2` path reduction (`eq:five`) and `N₀` source voltage (`eq:source`) -/

/-- Exact vertex-`2` path reduction (`paper.tex` Section 4.3, Eq. `eq:five`). -/
theorem vertex2_path_reduction {y : Fin 16 → ℝ} (hy : ∀ i, 0 < y i) :
    let g0 : Sym2 (Fin 7) → ℝ := fun e => (pullN0 (resist16 y) e)⁻¹
    let Q := N0Simple.weightedForestLapMatrix {0, 1} g0
    let eD : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} := ⟨4, by decide⟩
    let eE : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} := ⟨2, by decide⟩
    let b : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} → ℝ :=
      Pi.single eD 1 - Pi.single eE 1
    let Rres := dotProduct b (Q⁻¹ *ᵥ b)
    let η := -(Q⁻¹ *ᵥ b) eE
    let rhs : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} → ℝ :=
      fun u => if N0Simple.Adj u.1 0 then g0 s(u.1, 0) else 0
    let V0 := Q⁻¹ *ᵥ rhs
    let VE := V0 eE
    let ΔV := V0 eD - V0 eE
    phiK y = phiN0 y * (y 4 + y 5 + Rres) ∧
    uK y = phiN0 y * ((y 4 + y 5 + Rres) * VE + (y 5 + η) * ΔV) ∧
    vK y = phiK y - uK y := by
  classical
  intro g0 Q eD eE b Rres η rhs V0 VE ΔV
  have hN0_pos := pullN0_pos hy
  have hg0_pos : ∀ e ∈ N0Simple.edgeFinset, 0 < g0 e := fun e he => inv_pos.mpr (hN0_pos e he)
  have hK_pos : ∀ e ∈ KSimple.edgeFinset, 0 < pullN (resist16 y) e := fun e he =>
    pullN_pos hy e (by rw [edgeFinset_N_eq_insert_K]; exact Finset.mem_insert_of_mem he)
  let g : Sym2 (Fin 8) → ℝ := fun e => (pullN (resist16 y) e)⁻¹
  have hQ_pd : Q.PosDef := weightedForestLapMatrix_posDef N0Simple N0Simple_connected ⟨0, by simp⟩ g0 hg0_pos
  haveI : Invertible Q := Matrix.invertibleOfIsUnitDet Q (isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne')
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_unit
  have hRres_nonneg : 0 ≤ Rres := by
    have hinv_pd : (Q⁻¹).PosDef := hQ_pd.inv
    have hq := hinv_pd.2 (Finsupp.equivFunOnFinite.symm b)
    by_cases hb0 : b = 0
    · simp [Rres, hb0]
    · have hne : Finsupp.equivFunOnFinite.symm b ≠ 0 := by
        intro h; exact hb0 (by simpa using congrArg Finsupp.equivFunOnFinite h)
      have hpos := hq hne
      have heq : ((Finsupp.equivFunOnFinite.symm b).sum fun i xi =>
          (Finsupp.equivFunOnFinite.symm b).sum fun j xj => star xi * Q⁻¹ i j * xj) = Rres := by
        simp only [Rres, star_trivial, Finsupp.sum_fintype, mul_zero, zero_mul, Finset.sum_const_zero,
          implies_true, Finsupp.equivFunOnFinite_symm_apply_toFun, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
  have hℓ : 0 < y 4 := hy 4
  have hm : 0 < y 5 := hy 5
  have hden_pos : 0 < y 4 + y 5 + Rres := by linarith
  -- Part 1: phiK = phiN0 * (y 4 + y 5 + Rres) via Schur complement at vertex 0 (paper 2)
  have hphiK_eq : phiK y = phiN0 y * (y 4 + y 5 + Rres) := by
    let eK : ({v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} ⊕ Unit) ≃
        {v : Fin 8 // v ∉ ({1, 2} : Finset (Fin 8))} :=
      { toFun := Sum.elim
          (fun u => ⟨u.1.succ, by
            have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu ⊢
            exact ⟨fun h => hu.1 (Fin.succ_injective _ h), fun h => hu.2 (Fin.succ_injective _ h)⟩⟩)
          (fun _ => ⟨0, by decide⟩)
        invFun := fun u =>
          if h0 : u.1 = 0 then Sum.inr ()
          else Sum.inl ⟨u.1.pred h0, by
            have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu ⊢
            exact ⟨fun h => hu.1 (by have := congrArg Fin.succ h; simpa using this),
              fun h => hu.2 (by have := congrArg Fin.succ h; simpa using this)⟩⟩
        left_inv := fun s => by
          rcases s with u | ⟨⟩
          · simp [Fin.succ_ne_zero]
          · simp
        right_inv := fun u => by
          by_cases h0 : u.1 = 0
          · ext; simp [h0]
          · ext; simp [h0] }
    let LK12 := KSimple.weightedForestLapMatrix {1, 2} g
    let piv : ℝ := (y 4)⁻¹ + (y 5)⁻¹
    have hpiv_eq : piv = (y 4 + y 5) / (y 4 * y 5) := by
      simp only [piv]; field_simp [hℓ.ne', hm.ne']; ring
    have hpiv_ne : piv ≠ 0 := by rw [hpiv_eq]; exact div_ne_zero (add_pos hℓ hm).ne' (mul_pos hℓ hm).ne'
    let A11 : Matrix {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))}
        {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} ℝ :=
      Q + Matrix.diagonal (fun u => if u = eD then (y 4)⁻¹ else if u = eE then (y 5)⁻¹ else 0)
    let c1 : Matrix {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} Unit ℝ :=
      Matrix.of fun u _ => -(if u = eD then (y 4)⁻¹ else if u = eE then (y 5)⁻¹ else 0)
    let A22 : Matrix Unit Unit ℝ := Matrix.of fun _ _ => piv
    have hK_inc (u : Fin 8) : ∑ e ∈ KSimple.incidenceFinset u, g e =
        ∑ w : Fin 8, if KSimple.Adj u w then g s(u, w) else 0 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_nbij (fun w => s(u, w))
        (fun w hw => (KSimple.mem_incidenceFinset u).mpr
          ⟨KSimple.mem_edgeSet.mpr (Finset.mem_filter.mp hw).2, Sym2.mem_mk_left u w⟩)
        (fun w₁ hw₁ w₂ hw₂ h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1.symm (Finset.mem_filter.mp hw₁).2.ne)
        (fun e he => by
          induction e using Sym2.ind with | _ a b =>
          have hm' := (KSimple.mem_incidenceFinset u).mp he
          rcases Sym2.mem_iff.mp hm'.2 with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, KSimple.mem_edgeSet.mp hm'.1⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (KSimple.mem_edgeSet.mp hm'.1).symm⟩, Sym2.eq_swap⟩)
        (fun _ _ => rfl)).symm
    have hN0_inc (u : Fin 7) : ∑ e ∈ N0Simple.incidenceFinset u, g0 e =
        ∑ w : Fin 7, if N0Simple.Adj u w then g0 s(u, w) else 0 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_nbij (fun w => s(u, w))
        (fun w hw => (N0Simple.mem_incidenceFinset u).mpr
          ⟨N0Simple.mem_edgeSet.mpr (Finset.mem_filter.mp hw).2, Sym2.mem_mk_left u w⟩)
        (fun w₁ hw₁ w₂ hw₂ h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1.symm (Finset.mem_filter.mp hw₁).2.ne)
        (fun e he => by
          induction e using Sym2.ind with | _ a b =>
          have hm' := (N0Simple.mem_incidenceFinset u).mp he
          rcases Sym2.mem_iff.mp hm'.2 with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, N0Simple.mem_edgeSet.mp hm'.1⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (N0Simple.mem_edgeSet.mp hm'.1).symm⟩, Sym2.eq_swap⟩)
        (fun _ _ => rfl)).symm
    have hK_adj_succ : ∀ a b : Fin 7, KSimple.Adj a.succ b.succ ↔ N0Simple.Adj a b := K_adj_succ_iff_N0
    have hK_adj_zero : ∀ a : Fin 7, KSimple.Adj a.succ 0 ↔ (a = 4 ∨ a = 2) := K_adj_zero_iff
    have hblk : LK12.submatrix eK eK = Matrix.fromBlocks A11 c1 c1ᵀ A22 := by
      ext (u | ⟨⟩) (w | ⟨⟩)
      · simp only [eK, LK12, A11, Q, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.diagonal_apply,
          SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff, Fin.succ_inj]
        by_cases huw : u.1 = w.1
        · have heq_sub : u = w := Subtype.ext huw
          subst heq_sub
          simp only [↓reduceIte]
          rw [hK_inc u.1.succ, hN0_inc u.1]
          have h0 : (if KSimple.Adj u.1.succ 0 then g s(u.1.succ, 0) else 0) =
              (if u = eD then (y 4)⁻¹ else if u = eE then (y 5)⁻¹ else 0) := by
            rw [hK_adj_zero]
            by_cases hD : u = eD
            · subst hD; simp [eD, g, pullN, show s((5 : Fin 8), 0) = s(0, 5) from Sym2.eq_swap]
              exact congrArg Inv.inv (resist16_edgeSym2 y 4)
            · by_cases hE : u = eE
              · subst hE; simp [eE, g, pullN, show s((3 : Fin 8), 0) = s(0, 3) from Sym2.eq_swap]
                exact congrArg Inv.inv (resist16_edgeSym2 y 5)
              · have h4 : u.1 ≠ 4 := fun h => hD (Subtype.ext h)
                have h2 : u.1 ≠ 2 := fun h => hE (Subtype.ext h)
                simp [hD, hE, h4, h2]
          have hsplit8 : (∑ w : Fin 8, if KSimple.Adj u.1.succ w then g s(u.1.succ, w) else 0) =
              (if KSimple.Adj u.1.succ 0 then g s(u.1.succ, 0) else 0) +
              ∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) else 0 := by
            rw [Fin.sum_univ_succ]; congr 1
            exact Finset.sum_congr rfl fun v _ => by simp [hK_adj_succ]; rfl
          rw [hsplit8, h0]; ring
        · have hne : u ≠ w := fun h => huw (congrArg Subtype.val h)
          simp only [huw, hne, ↓reduceIte, hK_adj_succ, add_zero]
          rfl
      · simp only [eK, LK12, c1, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₁₂, Matrix.of_apply, SimpleGraph.weightedForestLapMatrix_apply,
          Subtype.ext_iff, Fin.succ_ne_zero, ↓reduceIte, hK_adj_zero]
        by_cases hD : u = eD
        · subst hD; simp [eD, g, pullN, show s((5 : Fin 8), 0) = s(0, 5) from Sym2.eq_swap]
          exact congrArg Inv.inv (resist16_edgeSym2 y 4)
        · by_cases hE : u = eE
          · subst hE; simp [eE, g, pullN, show s((3 : Fin 8), 0) = s(0, 3) from Sym2.eq_swap]
            exact congrArg Inv.inv (resist16_edgeSym2 y 5)
          · have h4 : u.1 ≠ 4 := fun h => hD (Subtype.ext h)
            have h2 : u.1 ≠ 2 := fun h => hE (Subtype.ext h)
            simp [hD, hE, h4, h2]
      · simp only [eK, LK12, c1, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply,
          SimpleGraph.weightedForestLapMatrix_apply, Subtype.ext_iff,
          (Fin.succ_ne_zero _).symm, ↓reduceIte, KSimple.adj_comm, hK_adj_zero, Sym2.eq_swap]
        by_cases hD : w = eD
        · subst hD; simp [eD, g, pullN, show s((5 : Fin 8), 0) = s(0, 5) from Sym2.eq_swap]
          exact congrArg Inv.inv (resist16_edgeSym2 y 4)
        · by_cases hE : w = eE
          · subst hE; simp [eE, g, pullN, show s((3 : Fin 8), 0) = s(0, 3) from Sym2.eq_swap]
            exact congrArg Inv.inv (resist16_edgeSym2 y 5)
          · have h4 : w.1 ≠ 4 := fun h => hD (Subtype.ext h)
            have h2 : w.1 ≠ 2 := fun h => hE (Subtype.ext h)
            simp [hD, hE, h4, h2]
      · simp only [eK, LK12, A22, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, SimpleGraph.weightedForestLapMatrix_apply, ↓reduceIte]
        rw [hK_inc 0, Fin.sum_univ_eight]
        have h0a : ∀ w : Fin 8, KSimple.Adj 0 w ↔ (w = 5 ∨ w = 3) := by decide
        simp only [h0a, piv]
        have h5 : g s(0, 5) = (y 4)⁻¹ := congrArg Inv.inv (resist16_edgeSym2 y 4)
        have h3 : g s(0, 3) = (y 5)⁻¹ := congrArg Inv.inv (resist16_edgeSym2 y 5)
        simp [h5, h3]
    haveI : Invertible A22 := Matrix.invertibleOfIsUnitDet A22 (by
      simp [A22, Matrix.det_unique, hpiv_ne])
    have hdetLK : LK12.det = piv * (Q + (y 4 + y 5)⁻¹ • Matrix.vecMulVec b b).det := by
      rw [← Matrix.det_submatrix_equiv_self eK, hblk, Matrix.det_fromBlocks₂₂ A11 c1 c1ᵀ A22]
      have hdet22 : A22.det = piv := by simp [A22, Matrix.det_unique]
      have hinv22 : A22⁻¹ = Matrix.of fun _ _ => piv⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        ext ⟨⟩ ⟨⟩; simp [A22, Matrix.mul_apply, hpiv_ne]
      rw [hdet22, hinv22]
      congr 2
      ext u w
      simp only [A11, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, b, Pi.sub_apply, Pi.single_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have hDE : eD ≠ eE := by decide
      rw [hpiv_eq]
      by_cases huD : u = eD <;> by_cases huE : u = eE <;>
      by_cases hwD : w = eD <;> by_cases hwE : w = eE <;>
      simp_all <;> field_simp [hℓ.ne', hm.ne', (add_pos hℓ hm).ne'] <;> ring
    have hdet_rank1 : (Q + (y 4 + y 5)⁻¹ • Matrix.vecMulVec b b).det =
        Q.det * (1 + (y 4 + y 5)⁻¹ * Rres) := by
      have hfac : Q + (y 4 + y 5)⁻¹ • Matrix.vecMulVec b b =
          Q * (1 + Matrix.vecMulVec ((y 4 + y 5)⁻¹ • (Q⁻¹ *ᵥ b)) b) := by
        rw [Matrix.mul_add, Matrix.mul_one]
        congr 1; ext u w
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Pi.smul_apply,
          smul_eq_mul]
        calc (y 4 + y 5)⁻¹ * (b u * b w)
            = (y 4 + y 5)⁻¹ * ((Q *ᵥ (Q⁻¹ *ᵥ b)) u * b w) := by
                rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
          _ = ∑ k, Q u k * ((y 4 + y 5)⁻¹ * (Q⁻¹ *ᵥ b) k * b w) := by
                simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, Matrix.det_mul]
      congr 1
      -- Matrix determinant lemma: det (1 + vecMulVec u v) = 1 + dotProduct v u
      rw [show (1 + Matrix.vecMulVec ((y 4 + y 5)⁻¹ • (Q⁻¹ *ᵥ b)) b) =
          1 + Matrix.replicateCol (Fin 1) ((y 4 + y 5)⁻¹ • (Q⁻¹ *ᵥ b)) *
            Matrix.replicateRow (Fin 1) b by
        ext u w; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]]
      rw [Matrix.det_one_add_mul_comm, Matrix.det_unique]
      simp [Rres, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [show phiK y = KSimple.forestPoly {1, 2} (pullN (resist16 y)) from rfl,
      show phiN0 y = N0Simple.forestPoly {0, 1} (pullN0 (resist16 y)) from rfl,
      ← KSimple.forestPoly_eq_prod_mul_det {1, 2} (pullN (resist16 y)) (fun e he => (hK_pos e he).ne'),
      ← N0Simple.forestPoly_eq_prod_mul_det {0, 1} (pullN0 (resist16 y)) (fun e he => (hN0_pos e he).ne'),
      prod_edgeFinset_K, hdetLK, hdet_rank1, hpiv_eq]
    field_simp [hℓ.ne', hm.ne', (add_pos hℓ hm).ne']
    ring
  -- Part 2: harmonic voltage formula eq:five via KSimple.harmonic_voltage_eq_twoForest
  have huK_eq : uK y = phiN0 y * ((y 4 + y 5 + Rres) * VE + (y 5 + η) * ΔV) := by
    let Istar : ℝ := ΔV / (y 4 + y 5 + Rres)
    let V' : Fin 8 → ℝ := fun z =>
      if z = 2 then 0
      else if z = 1 then 1
      else if z = 0 then VE + (y 5 + η) * Istar
      else
        let w : Fin 7 := z.pred (by intro h; simp [h] at *)
        if hw : w ∈ ({0, 1} : Finset (Fin 7)) then 0
        else V0 ⟨w, hw⟩ - Istar * (Q⁻¹ *ᵥ b) ⟨w, hw⟩
    have hV2 : V' 2 = 0 := by simp [V']
    have hV1 : V' 1 = 1 := by simp [V']
    have hV0 : V' 0 = VE + (y 5 + η) * Istar := by simp [V']
    have hV_int : ∀ u : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))},
        V' u.1.succ = V0 u - Istar * (Q⁻¹ *ᵥ b) u := by
      intro u
      have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have hne2 : u.1.succ ≠ 2 := fun h => hu.2 (Fin.succ_injective _ h)
      have hne1 : u.1.succ ≠ 1 := fun h => hu.1 (Fin.succ_injective _ h)
      have hne0 : u.1.succ ≠ 0 := Fin.succ_ne_zero _
      simp [V', hne2, hne1, hne0, u.2]
    have hV_D : V' 5 = V0 eD - Istar * (Q⁻¹ *ᵥ b) eD := hV_int eD
    have hV_E : V' 3 = VE + Istar * η := by
      have := hV_int eE; simp only [VE, η] at this ⊢; linarith
    have hRres_diff : (Q⁻¹ *ᵥ b) eD - (Q⁻¹ *ᵥ b) eE = Rres := by
      simp [Rres, b, dotProduct, Pi.single_apply]
    have hDE_diff : V' 5 - V' 3 = (y 4 + y 5) * Istar := by
      have hmul : (y 4 + y 5 + Rres) * Istar = ΔV := mul_div_cancel₀ ΔV hden_pos.ne'
      simp only [hV_D, hV_E, VE, η, ΔV] at *
      linarith [hRres_diff, hmul]
    have hHarm : ∀ z : Fin 8, z ≠ 2 → z ≠ 1 →
        ∑ w : Fin 8, (if KSimple.Adj z w then g s(z, w) * (V' z - V' w) else 0) = 0 := by
      intro z hz2 hz1
      by_cases hz0 : z = 0
      · subst hz0
        rw [Fin.sum_univ_eight]
        have h0a : ∀ w : Fin 8, KSimple.Adj 0 w ↔ (w = 5 ∨ w = 3) := by decide
        simp only [h0a]
        have h5 : g s(0, 5) = (y 4)⁻¹ := congrArg Inv.inv (resist16_edgeSym2 y 4)
        have h3 : g s(0, 3) = (y 5)⁻¹ := congrArg Inv.inv (resist16_edgeSym2 y 5)
        simp only [show (5 : Fin 8) = 5 from rfl, show (3 : Fin 8) = 3 from rfl,
          ite_true, ite_false, or_true, true_or, h5, h3, add_zero, zero_add]
        have h0E : V' 0 - V' 3 = y 5 * Istar := by linarith [hV0, hV_E]
        have h0D : V' 0 - V' 5 = -(y 4 * Istar) := by linarith [h0E, hDE_diff]
        rw [h0E, h0D]
        field_simp [hℓ.ne', hm.ne']; ring
      · let w0 : Fin 7 := z.pred hz0
        have hw0_eq : w0.succ = z := Fin.succ_pred z hz0
        have hw0_not : w0 ∉ ({0, 1} : Finset (Fin 7)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hz1 (by rw [← hw0_eq, h]; rfl), fun h => hz2 (by rw [← hw0_eq, h]; rfl)⟩
        let u : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} := ⟨w0, hw0_not⟩
        rw [← hw0_eq, Fin.sum_univ_succ]
        have hK0 : KSimple.Adj u.1.succ 0 ↔ (u = eD ∨ u = eE) := by
          simpa [eD, eE, Subtype.ext_iff] using K_adj_zero_iff u.1
        have hK_succ : ∀ v : Fin 7, KSimple.Adj u.1.succ v.succ ↔ N0Simple.Adj u.1 v :=
          K_adj_succ_iff_N0 u.1
        have hpath_term : (if KSimple.Adj u.1.succ 0 then g s(u.1.succ, 0) * (V' u.1.succ - V' 0) else 0) =
            Istar * b u := by
          rw [hK0]
          by_cases hD : u = eD
          · subst hD
            have h5 : g s((5 : Fin 8), 0) = (y 4)⁻¹ := by
              rw [Sym2.eq_swap]; exact congrArg Inv.inv (resist16_edgeSym2 y 4)
            have h5D : V' 5 - V' 0 = y 4 * Istar := by linarith [hV0, hV_E, hDE_diff]
            simp only [eD, b, Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne (by decide : eD ≠ eE), sub_zero, mul_one,
              true_or, ↓reduceIte, h5, h5D]
            field_simp [hℓ.ne']
          · by_cases hE : u = eE
            · subst hE
              have h3 : g s((3 : Fin 8), 0) = (y 5)⁻¹ := by
                rw [Sym2.eq_swap]; exact congrArg Inv.inv (resist16_edgeSym2 y 5)
              have h3E : V' 3 - V' 0 = -(y 5 * Istar) := by linarith [hV0, hV_E]
              simp only [eE, b, Pi.sub_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne (by decide : eE ≠ eD), zero_sub, mul_neg, mul_one,
                or_true, ↓reduceIte, h3, h3E]
              field_simp [hm.ne']
            · simp [hD, hE, b, Pi.single_eq_of_ne hD, Pi.single_eq_of_ne hE]
        have hN0_sum :
            ∑ v : Fin 7, (if KSimple.Adj u.1.succ v.succ then g s(u.1.succ, v.succ) * (V' u.1.succ - V' v.succ) else 0) =
            (Q *ᵥ (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t)) u - rhs u := by
          have hinc_u : ∑ e ∈ N0Simple.incidenceFinset u.1, g0 e =
              ∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) else 0 := by
            rw [← Finset.sum_filter]
            refine (Finset.sum_nbij (fun v => s(u.1, v))
              (fun v hv => (N0Simple.mem_incidenceFinset u.1).mpr
                ⟨N0Simple.mem_edgeSet.mpr (Finset.mem_filter.mp hv).2, Sym2.mem_mk_left u.1 v⟩)
              (fun v₁ hv₁ v₂ hv₂ h => by
                rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact h2
                · exact absurd h1.symm (Finset.mem_filter.mp hv₁).2.ne)
              (fun e he => by
                induction e using Sym2.ind with | _ a b =>
                have hm' := (N0Simple.mem_incidenceFinset u.1).mp he
                rcases Sym2.mem_iff.mp hm'.2 with rfl | rfl
                · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, N0Simple.mem_edgeSet.mp hm'.1⟩, rfl⟩
                · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (N0Simple.mem_edgeSet.mp hm'.1).symm⟩, Sym2.eq_swap⟩)
              (fun _ _ => rfl)).symm
          have hL :
              (∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) * (V' u.1.succ - V' v.succ) else 0) =
              (∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) else 0) * V' u.1.succ -
              ∑ v : Fin 7, if N0Simple.Adj u.1 v then g0 s(u.1, v) * V' v.succ else 0 := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
          simp only [hK_succ, show ∀ v : Fin 7, g s(u.1.succ, v.succ) = g0 s(u.1, v) from fun _ => rfl]
          rw [hL, ← hinc_u]
          have hsplit7 :
              ∑ v : Fin 7, (if N0Simple.Adj u.1 v then g0 s(u.1, v) * V' v.succ else 0) =
              rhs u + ∑ t : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))},
                (if N0Simple.Adj u.1 t.1 then g0 s(u.1, t.1) * V' t.1.succ else 0) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin 7 => v ∈ ({0, 1} : Finset (Fin 7)))]
            congr 1
            · rw [show Finset.univ.filter (fun v : Fin 7 => v ∈ ({0, 1} : Finset (Fin 7))) = {0, 1} by decide,
                Finset.sum_pair (by decide)]
              simp [rhs, hV1, hV2]
            · exact (Finset.sum_subtype _ (fun v => by simp) _).symm
          rw [hsplit7]
          have hQ_row : (Q *ᵥ (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t)) u =
              (∑ e ∈ N0Simple.incidenceFinset u.1, g0 e) * V' u.1.succ -
              ∑ t : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))},
                (if N0Simple.Adj u.1 t.1 then g0 s(u.1, t.1) * V' t.1.succ else 0) := by
            simp only [Matrix.mulVec, dotProduct, Q, SimpleGraph.weightedForestLapMatrix_apply,
              ← hV_int]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
            simp only [↓reduceIte]
            have hrest : ∑ t ∈ Finset.univ.erase u,
                (if u = t then ∑ e ∈ N0Simple.incidenceFinset u.1, g0 e
                 else if N0Simple.Adj u.1 t.1 then -g0 s(u.1, t.1) else 0) * V' t.1.succ =
                -(∑ t ∈ Finset.univ.erase u,
                  if N0Simple.Adj u.1 t.1 then g0 s(u.1, t.1) * V' t.1.succ else 0) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun t ht => ?_
              have hne : u ≠ t := (Finset.mem_erase.mp ht).1.symm
              simp only [hne, ↓reduceIte]; split_ifs <;> ring
            rw [hrest, ← Finset.add_sum_erase _
              (fun t : {v : Fin 7 // v ∉ ({0, 1} : Finset (Fin 7))} =>
                if N0Simple.Adj u.1 t.1 then g0 s(u.1, t.1) * V' t.1.succ else 0) (Finset.mem_univ u)]
            simp [N0Simple.loopless.irrefl u.1]; ring
          linarith
        have hQ_eq : (Q *ᵥ (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t)) u - rhs u = -(Istar * b u) := by
          have hlin : Q *ᵥ (fun t => V0 t - Istar * (Q⁻¹ *ᵥ b) t) =
              Q *ᵥ V0 - Istar • (Q *ᵥ (Q⁻¹ *ᵥ b)) := by
            ext k; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hlin, show Q *ᵥ V0 = rhs by simp [V0, Matrix.mulVec_mulVec, hQQinv],
            show Q *ᵥ (Q⁻¹ *ᵥ b) = b by rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]]
          simp
        rw [hpath_term, hN0_sum, hQ_eq]; ring
    have hvolt := KSimple.harmonic_voltage_eq_twoForest KSimple_connected (by decide)
      (pullN (resist16 y)) hK_pos V' hV2 hV1 hHarm 0
    have hphi_eq : KSimple.forestPoly {2, 1} (pullN (resist16 y)) = phiK y := by
      have : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
      rw [this]; rfl
    rw [hphi_eq] at hvolt
    change KSimple.twoForestToB 2 1 0 (pullN (resist16 y)) = _
    rw [← hvolt, hphiK_eq, hV0]
    have hmul : (y 4 + y 5 + Rres) * Istar = ΔV := mul_div_cancel₀ ΔV hden_pos.ne'
    calc phiN0 y * (y 4 + y 5 + Rres) * (VE + (y 5 + η) * Istar)
        = phiN0 y * ((y 4 + y 5 + Rres) * VE + (y 5 + η) * ((y 4 + y 5 + Rres) * Istar)) := by ring
      _ = phiN0 y * ((y 4 + y 5 + Rres) * VE + (y 5 + η) * ΔV) := by rw [hmul]
  refine ⟨hphiK_eq, huK_eq, ?_⟩
  have hsum := forestPoly_pair_eq_add_twoForestToB KSimple (a := 2) (b := 1) (by decide) 0 (pullN (resist16 y))
  have hpc : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
  rw [hpc] at hsum
  change phiK y = uK y + vK y at hsum
  linarith

end P837Formal.NetworkComplete
