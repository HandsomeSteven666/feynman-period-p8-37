import P837Formal.NormalFormMap

/-!
# Normal-Form Coordinate Formulas and Explicit Birational Inverse

Factored out of `NormalFormIntegral.lean` so each stage elaborates cleanly without
`whnf` or kernel timeouts:
- `coords_stage_w4d`, `coords_stage_w5c`, `coords_stage_w9`, `normalCoordMap_coords`
- Per-step inverse lemmas `inv_st10_st10` .. `inv_st1_st1`
- `normalCoordInv_leftInv` and `normalCoordMap_injOn`
-/

namespace P837Formal.NormalFormIntegral

open Set Matrix P837Formal.NetworkComplete P837Formal.NormalForm
open P837Formal.NormalFormHelpers P837Formal.NormalFormJac P837Formal.Reduction

/-! ## Small permutation and tail-preservation helpers -/

lemma permRSTP_eq_self_of_ge8 {k : Fin 13} (hk : 8 ≤ k.val) : permRSTP k = k := by
  fin_cases k <;> first | exact absurd hk (by decide) | rfl

lemma permRSTP_eq_self_of_lt4 {k : Fin 13} (hk : k.val < 4) : permRSTP k = k := by
  fin_cases k <;> first | rfl | exact absurd hk (by decide)

lemma st4d_chain_ge8 (w : Fin 13 → ℝ) {k : Fin 13} (hk : 8 ≤ k.val) :
    st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p w))))))) k = w k := by
  have h1 : st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p w))))))) k =
      st4c (st4b (st4K (st4perm (st4s (st4t (st4p w)))))) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h2 : st4c (st4b (st4K (st4perm (st4s (st4t (st4p w)))))) k =
      st4b (st4K (st4perm (st4s (st4t (st4p w))))) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h3 : st4b (st4K (st4perm (st4s (st4t (st4p w))))) k =
      st4K (st4perm (st4s (st4t (st4p w)))) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h4 : st4K (st4perm (st4s (st4t (st4p w)))) k =
      st4perm (st4s (st4t (st4p w))) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h5 : st4perm (st4s (st4t (st4p w))) k = st4s (st4t (st4p w)) k := by
    change st4s (st4t (st4p w)) (permRSTP k) = _; rw [permRSTP_eq_self_of_ge8 hk]
  have h6 : st4s (st4t (st4p w)) k = st4t (st4p w) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h7 : st4t (st4p w) k = st4p w k := by
    simp only [st4t, Function.update_of_ne (show k ≠ 6 by intro h; subst h; omega),
      Function.update_of_ne (show k ≠ 5 by intro h; subst h; omega),
      Function.update_of_ne (show k ≠ 4 by intro h; subst h; omega)]
  have h8 : st4p w k = w k := Function.update_of_ne (by intro h; subst h; omega) _ _
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

lemma st4d_chain_lt4 (w : Fin 13 → ℝ) {k : Fin 13} (hk : k.val < 4) :
    st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p w))))))) k = w k := by
  have h1 : st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p w))))))) k =
      st4c (st4b (st4K (st4perm (st4s (st4t (st4p w)))))) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h2 : st4c (st4b (st4K (st4perm (st4s (st4t (st4p w)))))) k =
      st4b (st4K (st4perm (st4s (st4t (st4p w))))) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h3 : st4b (st4K (st4perm (st4s (st4t (st4p w))))) k =
      st4K (st4perm (st4s (st4t (st4p w)))) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h4 : st4K (st4perm (st4s (st4t (st4p w)))) k =
      st4perm (st4s (st4t (st4p w))) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h5 : st4perm (st4s (st4t (st4p w))) k = st4s (st4t (st4p w)) k := by
    change st4s (st4t (st4p w)) (permRSTP k) = _; rw [permRSTP_eq_self_of_lt4 hk]
  have h6 : st4s (st4t (st4p w)) k = st4t (st4p w) k :=
    Function.update_of_ne (by intro h; subst h; omega) _ _
  have h7 : st4t (st4p w) k = st4p w k := by
    simp only [st4t, Function.update_of_ne (show k ≠ 6 by intro h; subst h; omega),
      Function.update_of_ne (show k ≠ 5 by intro h; subst h; omega),
      Function.update_of_ne (show k ≠ 4 by intro h; subst h; omega)]
  have h8 : st4p w k = w k := Function.update_of_ne (by intro h; subst h; omega) _ _
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

/-! ## Staged coordinate evaluation of `normalCoordMap i` -/

lemma coords_stage_w4d (w : Fin 13 → ℝ) (hU : n0U w ≠ 0) (hp : w 7 ≠ 0) :
    let w4d := st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p w)))))))
    w4d 4 = 1 / n0U w ∧ w4d 5 = n0A w ∧ w4d 6 = n0B w ∧ w4d 7 = n0C w ∧
    (∀ k : Fin 13, 8 ≤ k.val → w4d k = w k) ∧
    (∀ k : Fin 13, k.val < 4 → w4d k = w k) := by
  intro w4d
  set wp := st4p w; set wt := st4t wp; set ws := st4s wt
  set wpm := st4perm ws; set wK := st4K wpm; set wb := st4b wK; set wc := st4c wb
  have hwp4 : wp 4 = w 4 := Function.update_of_ne (by decide) _ w
  have hwp5 : wp 5 = w 5 := Function.update_of_ne (by decide) _ w
  have hwp6 : wp 6 = w 6 := Function.update_of_ne (by decide) _ w
  have hwp7 : wp 7 = (w 7)⁻¹ := Function.update_self 7 _ w
  have hUwp : n0U wp = n0U w := by simp only [n0U, hwp4, hwp5, hwp6]
  have hwt4 : wt 4 = n0α w := by
    simp only [wt, st4t, Function.update_of_ne (by decide : (4 : Fin 13) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 13) ≠ 5), Function.update_self, hwp6, hUwp, n0α]
  have hwt5 : wt 5 = w 5 / n0U w := by
    simp only [wt, st4t, Function.update_of_ne (by decide : (5 : Fin 13) ≠ 6),
      Function.update_self, hwp5, hUwp]
  have hwt6 : wt 6 = n0γ w := by
    simp only [wt, st4t, Function.update_self, hwp4, hUwp, n0γ]
  have hwt7 : wt 7 = (w 7)⁻¹ := by
    simp only [wt, st4t, Function.update_of_ne (by decide : (7 : Fin 13) ≠ 6),
      Function.update_of_ne (by decide : (7 : Fin 13) ≠ 5),
      Function.update_of_ne (by decide : (7 : Fin 13) ≠ 4), hwp7]
  have hws4 : ws 4 = n0α w := (Function.update_of_ne (by decide) _ wt).trans hwt4
  have hws5 : ws 5 = n0β w := by
    rw [show ws 5 = wt 5 + wt 7 from Function.update_self 5 _ wt, hwt5, hwt7, n0β, one_div]
  have hws6 : ws 6 = n0γ w := (Function.update_of_ne (by decide) _ wt).trans hwt6
  have hws7 : ws 7 = (w 7)⁻¹ := (Function.update_of_ne (by decide) _ wt).trans hwt7
  have hwpm4 : wpm 4 = (w 7)⁻¹ := hws7
  have hwpm5 : wpm 5 = n0α w := hws4
  have hwpm6 : wpm 6 = n0β w := hws5
  have hwpm7 : wpm 7 = n0γ w := hws6
  have hge8 : ∀ k : Fin 13, 8 ≤ k.val → w4d k = w k := fun k hk => st4d_chain_ge8 w hk
  have hwK4 : wK 4 = 1 / n0U w := by
    rw [show wK 4 = triK (wpm 5) (wpm 6) (wpm 7) (wpm 4) from Function.update_self 4 _ wpm,
      hwpm4, hwpm5, hwpm6, hwpm7]
    simpa only [n0U, n0α, n0β, n0γ, one_div] using
      triangle_K_eq_inv_U (w 4) (w 5) (w 6) (w 7) hU hp
  have hwK5 : wK 5 = n0α w := (Function.update_of_ne (by decide) _ wpm).trans hwpm5
  have hwK6 : wK 6 = n0β w := (Function.update_of_ne (by decide) _ wpm).trans hwpm6
  have hwK7 : wK 7 = n0γ w := (Function.update_of_ne (by decide) _ wpm).trans hwpm7
  have hwK_ge8 : ∀ k : Fin 13, 8 ≤ k.val → wK k = w k := fun k hk => by
    have h1 : wK k = wpm k := Function.update_of_ne (by intro h; subst h; omega) _ wpm
    have h2 : wpm k = ws k := by change ws (permRSTP k) = _; rw [permRSTP_eq_self_of_ge8 hk]
    have h3 : ws k = wt k := Function.update_of_ne (by intro h; subst h; omega) _ wt
    have h4 : wt k = wp k := by
      simp only [wt, st4t, Function.update_of_ne (show k ≠ 6 by intro h; subst h; omega),
        Function.update_of_ne (show k ≠ 5 by intro h; subst h; omega),
        Function.update_of_ne (show k ≠ 4 by intro h; subst h; omega)]
    have h5 : wp k = w k := Function.update_of_ne (by intro h; subst h; omega) _ w
    rw [h1, h2, h3, h4, h5]
  have htK := n0_tail_congr hwK_ge8
  have hwb5 : wb 5 = n0A w := by
    rw [show wb 5 = n0A0 wK + wK 5 + wK 7 from Function.update_self 5 _ wK,
      htK.2.2.2.2.2.2.2.2.1, hwK5, hwK7]
  have hwb6 : wb 6 = n0β w := (Function.update_of_ne (by decide) _ wK).trans hwK6
  have hwb7 : wb 7 = n0γ w := (Function.update_of_ne (by decide) _ wK).trans hwK7
  have hwb_ge8 : ∀ k : Fin 13, 8 ≤ k.val → wb k = w k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ wK).trans (hwK_ge8 k hk)
  have htB := n0_tail_congr hwb_ge8
  have hwc6 : wc 6 = n0B w := by
    rw [show wc 6 = n0B0 wb + wb 6 + wb 7 from Function.update_self 6 _ wb,
      htB.2.2.2.2.2.2.2.2.2.1, hwb6, hwb7]
  have hwc7 : wc 7 = n0γ w := (Function.update_of_ne (by decide) _ wb).trans hwb7
  have hwc_ge8 : ∀ k : Fin 13, 8 ≤ k.val → wc k = w k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ wb).trans (hwb_ge8 k hk)
  have htC := n0_tail_congr hwc_ge8
  have hwd4 : w4d 4 = 1 / n0U w :=
    (Function.update_of_ne (by decide) _ wc).trans
      ((Function.update_of_ne (by decide) _ wb).trans
        ((Function.update_of_ne (by decide) _ wK).trans hwK4))
  have hwd5 : w4d 5 = n0A w :=
    (Function.update_of_ne (by decide) _ wc).trans
      ((Function.update_of_ne (by decide) _ wb).trans hwb5)
  have hwd6 : w4d 6 = n0B w := (Function.update_of_ne (by decide) _ wc).trans hwc6
  have hwd7 : w4d 7 = n0C w := by
    rw [show w4d 7 = n0C0 wc + wc 7 from Function.update_self 7 _ wc,
      htC.2.2.2.2.2.2.2.2.2.2.1, hwc7]
  exact ⟨hwd4, hwd5, hwd6, hwd7, hge8, fun k hk => st4d_chain_lt4 w hk⟩

lemma coords_stage_w5c (w : Fin 13 → ℝ) :
    let w5c := st5c (st5b (st5a w))
    w5c 5 = (w 5 - n0A0 w) / (w 5 * w 6 - (w 7) ^ 2) ∧
    w5c 6 = (n0A0 w * w 6 - (w 7) ^ 2) / (w 6 * n0j1 w + w 7 * n0j2 w) ∧
    w5c 7 = w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) ∧
    (∀ k : Fin 13, 8 ≤ k.val → w5c k = w k) ∧
    (∀ k : Fin 13, k.val < 5 → w5c k = w k) := by
  intro w5c
  set wa := st5a w; set wb := st5b wa
  have hwa5 : wa 5 = (w 5 - n0A0 w) / (w 5 * w 6 - (w 7) ^ 2) := Function.update_self 5 _ w
  have hwa6 : wa 6 = w 6 := Function.update_of_ne (by decide) _ w
  have hwa7 : wa 7 = w 7 := Function.update_of_ne (by decide) _ w
  have hwa_ge8 : ∀ k : Fin 13, 8 ≤ k.val → wa k = w k := fun k hk =>
    Function.update_of_ne (by intro h; subst h; omega) _ w
  have htA := n0_tail_congr hwa_ge8
  have hwb5 : wb 5 = (w 5 - n0A0 w) / (w 5 * w 6 - (w 7) ^ 2) :=
    (Function.update_of_ne (by decide) _ wa).trans hwa5
  have hwb6 : wb 6 = (n0A0 w * w 6 - (w 7) ^ 2) / (w 6 * n0j1 w + w 7 * n0j2 w) := by
    rw [show wb 6 = (n0A0 wa * wa 6 - (wa 7) ^ 2) / (wa 6 * n0j1 wa + wa 7 * n0j2 wa) from
      Function.update_self 6 _ wa,
      htA.2.2.2.2.2.2.2.2.1, htA.2.2.2.2.2.2.2.2.2.2.2.1, htA.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hwa6, hwa7]
  have hwb7 : wb 7 = w 7 := (Function.update_of_ne (by decide) _ wa).trans hwa7
  have hwb_ge8 : ∀ k : Fin 13, 8 ≤ k.val → wb k = w k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ wa).trans (hwa_ge8 k hk)
  have htB := n0_tail_congr hwb_ge8
  have hwc5 : w5c 5 = (w 5 - n0A0 w) / (w 5 * w 6 - (w 7) ^ 2) :=
    (Function.update_of_ne (by decide) _ wb).trans hwb5
  have hwc6 : w5c 6 = (n0A0 w * w 6 - (w 7) ^ 2) / (w 6 * n0j1 w + w 7 * n0j2 w) :=
    (Function.update_of_ne (by decide) _ wb).trans hwb6
  have hwc7 : w5c 7 = w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) := by
    rw [show w5c 7 = wb 7 / (n0A0 wb * n0j2 wb + wb 7 * n0j1 wb) from Function.update_self 7 _ wb,
      htB.2.2.2.2.2.2.2.2.1, htB.2.2.2.2.2.2.2.2.2.2.2.1, htB.2.2.2.2.2.2.2.2.2.2.2.2.1, hwb7]
  have hwc_ge8 : ∀ k : Fin 13, 8 ≤ k.val → w5c k = w k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ wb).trans (hwb_ge8 k hk)
  have hwc_lt5 : ∀ k : Fin 13, k.val < 5 → w5c k = w k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ wb).trans
      ((Function.update_of_ne (by intro h; subst h; omega) _ wa).trans
        (Function.update_of_ne (by intro h; subst h; omega) _ w))
  exact ⟨hwc5, hwc6, hwc7, hwc_ge8, hwc_lt5⟩

lemma coords_stage_w9 (w : Fin 13 → ℝ) :
    let w9 := st9 (st8 (st7b (st7a (st6 w))))
    w9 8 = n0H w / n0I w ∧
    w9 9 = 1 + (1 + w 12) * (w 10 / n0L w) ∧
    w9 10 = 1 + w 9 / n0L w ∧
    w9 11 = n0L w / polyE1 (w 9 / n0L w) (w 10 / n0L w) (w 11) (w 12) ∧
    w9 12 = w 12 ∧
    (∀ k : Fin 13, k.val < 8 → w9 k = w k) := by
  intro w9
  set w6 := st6 w; set w7a := st7a w6; set w7b := st7b w7a; set w8 := st8 w7b
  have hw6_8 : w6 8 = n0H w / n0I w := Function.update_self 8 _ w
  have hw6_ge9 : ∀ k : Fin 13, 9 ≤ k.val → w6 k = w k := fun k hk =>
    Function.update_of_ne (by intro h; subst h; omega) _ w
  have hw6_lt8 : ∀ k : Fin 13, k.val < 8 → w6 k = w k := fun k hk =>
    Function.update_of_ne (by intro h; subst h; omega) _ w
  have hLw6 : n0L w6 = n0L w := by simp only [n0L, hw6_ge9 11 (by decide), hw6_ge9 12 (by decide)]
  have hw7a_9 : w7a 9 = w 9 / n0L w := by
    rw [show w7a 9 = w6 9 / n0L w6 from Function.update_self 9 _ w6, hw6_ge9 9 (by decide), hLw6]
  have hw7a_10 : w7a 10 = w 10 :=
    (Function.update_of_ne (by decide) _ w6).trans (hw6_ge9 10 (by decide))
  have hw7a_11 : w7a 11 = w 11 :=
    (Function.update_of_ne (by decide) _ w6).trans (hw6_ge9 11 (by decide))
  have hw7a_12 : w7a 12 = w 12 :=
    (Function.update_of_ne (by decide) _ w6).trans (hw6_ge9 12 (by decide))
  have hLw7a : n0L w7a = n0L w := by simp only [n0L, hw7a_11, hw7a_12]
  have hw7b_9 : w7b 9 = w 9 / n0L w := (Function.update_of_ne (by decide) _ w7a).trans hw7a_9
  have hw7b_10 : w7b 10 = w 10 / n0L w := by
    rw [show w7b 10 = w7a 10 / n0L w7a from Function.update_self 10 _ w7a, hw7a_10, hLw7a]
  have hw7b_11 : w7b 11 = w 11 := (Function.update_of_ne (by decide) _ w7a).trans hw7a_11
  have hw7b_12 : w7b 12 = w 12 := (Function.update_of_ne (by decide) _ w7a).trans hw7a_12
  have hw7b_lt9 : ∀ k : Fin 13, k.val < 9 → w7b k = w6 k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w7a).trans
      (Function.update_of_ne (by intro h; subst h; omega) _ w6)
  have hLw7b : n0L w7b = n0L w := by simp only [n0L, hw7b_11, hw7b_12]
  have hw8_9 : w8 9 = w 9 / n0L w := (Function.update_of_ne (by decide) _ w7b).trans hw7b_9
  have hw8_10 : w8 10 = w 10 / n0L w := (Function.update_of_ne (by decide) _ w7b).trans hw7b_10
  have hw8_11 : w8 11 = n0L w / polyE1 (w 9 / n0L w) (w 10 / n0L w) (w 11) (w 12) := by
    rw [show w8 11 = n0L w7b / polyE1 (w7b 9) (w7b 10) (w7b 11) (w7b 12) from
      Function.update_self 11 _ w7b, hLw7b, hw7b_9, hw7b_10, hw7b_11, hw7b_12]
  have hw8_12 : w8 12 = w 12 := (Function.update_of_ne (by decide) _ w7b).trans hw7b_12
  have hw8_lt9 : ∀ k : Fin 13, k.val < 9 → w8 k = w6 k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w7b).trans (hw7b_lt9 k hk)
  have hw9_eq : w9 = st9 w8 := rfl
  have hw9_9 : w9 9 = 1 + (1 + w 12) * (w 10 / n0L w) := by
    rw [hw9_eq]; simp only [st9, Function.update_of_ne (by decide : (9 : Fin 13) ≠ 12),
      Function.update_of_ne (by decide : (9 : Fin 13) ≠ 10), Function.update_self, hw8_12, hw8_10]
  have hw9_10 : w9 10 = 1 + w 9 / n0L w := by
    rw [hw9_eq]; simp only [st9, Function.update_of_ne (by decide : (10 : Fin 13) ≠ 12),
      Function.update_self, hw8_9]
  have hw9_11 : w9 11 = n0L w / polyE1 (w 9 / n0L w) (w 10 / n0L w) (w 11) (w 12) := by
    rw [hw9_eq]; simp only [st9, Function.update_of_ne (by decide : (11 : Fin 13) ≠ 12),
      Function.update_of_ne (by decide : (11 : Fin 13) ≠ 10),
      Function.update_of_ne (by decide : (11 : Fin 13) ≠ 9), hw8_11]
  have hw9_12 : w9 12 = w 12 := by rw [hw9_eq]; simp only [st9, Function.update_self, hw8_12]
  have hw9_lt9 : ∀ k : Fin 13, k.val < 9 → w9 k = w6 k := fun k hk => by
    rw [hw9_eq]; simp only [st9, Function.update_of_ne (show k ≠ 12 by intro h; subst h; omega),
      Function.update_of_ne (show k ≠ 10 by intro h; subst h; omega),
      Function.update_of_ne (show k ≠ 9 by intro h; subst h; omega), hw8_lt9 k hk]
  exact ⟨(hw9_lt9 8 (by decide)).trans hw6_8, hw9_9, hw9_10, hw9_11, hw9_12,
    fun k hk => (hw9_lt9 k (by omega)).trans (hw6_lt8 k hk)⟩

lemma normalCoordMap_coords (i : Fin 3) {v : Fin 13 → ℝ} (hξ : ∀ j : Fin 12, 0 < v j.succ) :
    let y := normalCoordMap i v
    y 0 = v 0 ∧
    y 1 = f0 (extend13 v) / fVec13 v i ∧
    y 2 = sectorR' i (uK (extend13 v)) (vK (extend13 v)) ∧
    y 3 = v 3 + n0η v ∧
    y 4 = 1 / n0U v ∧
    y 5 = (n0α v + n0γ v) / n0Z v ∧
    y 6 = (n0A0 v * n0B v - (n0C v) ^ 2) / (n0B v * n0j1 v + n0C v * n0j2 v) ∧
    y 7 = n0C v / (n0A0 v * n0j2 v + n0C v * n0j1 v) ∧
    y 8 = n0H v / n0I v ∧
    y 9 = n0L v / polyE1 (v 9 / n0L v) (v 10 / n0L v) (v 11) (v 12) ∧
    y 10 = 1 + (1 + v 12) * (v 10 / n0L v) ∧
    y 11 = 1 + v 9 / n0L v ∧
    y 12 = v 12 := by
  intro y
  have hU : 0 < n0U v := (n0_pos_facts hξ).1
  set w1 := st1 i v; set w2 := st2 i w1; set w3 := st3 w2
  set w4d := st4d (st4c (st4b (st4K (st4perm (st4s (st4t (st4p w3)))))))
  set w5c := st5c (st5b (st5a w4d))
  set w9 := st9 (st8 (st7b (st7a (st6 w5c))))
  have hw1_ge2 : ∀ k : Fin 13, 2 ≤ k.val → w1 k = v k := fun k hk =>
    Function.update_of_ne (by intro h; subst h; omega) _ v
  have hw2_ge3 : ∀ k : Fin 13, 3 ≤ k.val → w2 k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w1).trans (hw1_ge2 k (by omega))
  have hw3_ge4 : ∀ k : Fin 13, 4 ≤ k.val → w3 k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w2).trans (hw2_ge3 k (by omega))
  have hf3 := n0_full_congr hw3_ge4
  have ht3 := n0_tail_congr fun k hk => hw3_ge4 k (by omega)
  have h4 := coords_stage_w4d w3 (by rw [hf3.1]; exact hU.ne') (by rw [hw3_ge4 7 (by decide)]; exact (hξ 6).ne'); dsimp only at h4
  have h4_4 : w4d 4 = 1 / n0U v := h4.1.trans (by rw [hf3.1])
  have h4_5 : w4d 5 = n0A v := h4.2.1.trans hf3.2.2.2.2.1
  have h4_6 : w4d 6 = n0B v := h4.2.2.1.trans hf3.2.2.2.2.2.1
  have h4_7 : w4d 7 = n0C v := h4.2.2.2.1.trans hf3.2.2.2.2.2.2.1
  have h4_ge8 : ∀ k : Fin 13, 8 ≤ k.val → w4d k = v k := fun k hk =>
    (h4.2.2.2.2.1 k hk).trans (hw3_ge4 k (by omega))
  have h4_lt4 : ∀ k : Fin 13, k.val < 4 → w4d k = w3 k := h4.2.2.2.2.2
  have ht4 := n0_tail_congr h4_ge8
  have h5 := coords_stage_w5c w4d; dsimp only at h5
  have h5_5 : w5c 5 = (n0α v + n0γ v) / n0Z v := by
    rw [show w5c 5 = _ from h5.1, h4_5, h4_6, h4_7, ht4.2.2.2.2.2.2.2.2.1]
    congr 1; dsimp [n0A]; ring
  have h5_6 : w5c 6 = (n0A0 v * n0B v - (n0C v) ^ 2) / (n0B v * n0j1 v + n0C v * n0j2 v) := by
    rw [show w5c 6 = _ from h5.2.1, h4_6, h4_7, ht4.2.2.2.2.2.2.2.2.1,
      ht4.2.2.2.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have h5_7 : w5c 7 = n0C v / (n0A0 v * n0j2 v + n0C v * n0j1 v) := by
    rw [show w5c 7 = _ from h5.2.2.1, h4_7, ht4.2.2.2.2.2.2.2.2.1,
      ht4.2.2.2.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have h5_ge8 : ∀ k : Fin 13, 8 ≤ k.val → w5c k = v k := fun k hk =>
    (h5.2.2.2.1 k hk).trans (h4_ge8 k hk)
  have h5_lt5 : ∀ k : Fin 13, k.val < 5 → w5c k = w4d k := h5.2.2.2.2
  have ht5 := n0_tail_congr h5_ge8
  have h9 := coords_stage_w9 w5c; dsimp only at h9
  have h9_lt8 : ∀ k : Fin 13, k.val < 8 → w9 k = w5c k := h9.2.2.2.2.2
  have hw3_0 : w3 0 = v 0 := by
    have a : w3 0 = w2 0 := Function.update_of_ne (by decide) _ w2
    have b : w2 0 = w1 0 := Function.update_of_ne (by decide) _ w1
    have c : w1 0 = v 0 := Function.update_of_ne (by decide) _ v
    rw [a, b, c]
  have hw3_1 : w3 1 = f0 (extend13 v) / fVec13 v i := by
    have a : w3 1 = w2 1 := Function.update_of_ne (by decide) _ w2
    have b : w2 1 = w1 1 := Function.update_of_ne (by decide) _ w1
    have c : w1 1 = f0 (extend13 v) / fVec13 v i := Function.update_self 1 _ v
    rw [a, b, c]
  have hw3_2 : w3 2 = sectorR' i (uK (extend13 v)) (vK (extend13 v)) := by
    have a : w3 2 = w2 2 := Function.update_of_ne (by decide) _ w2
    have hk : ∀ k : Fin 16, 4 ≤ k.val → extend13 w1 k = extend13 v k :=
      extend13_update_K v 1 (by decide) (f0 (extend13 v) / fVec13 v i)
    have b : w2 2 = sectorR' i (uK (extend13 w1)) (vK (extend13 w1)) := Function.update_self 2 _ w1
    rw [a, b, uK_congr hk, vK_congr hk]
  have hw3_3 : w3 3 = v 3 + n0η v := by
    have hη := (n0_full_congr (a := w2) (b := v) fun k hk => hw2_ge3 k (by omega)).2.2.2.2.2.2.2.2.2.1
    rw [show w3 3 = w2 3 + n0η w2 from Function.update_self 3 _ w2, hw2_ge3 3 (by decide), hη]
  have hy_eq : ∀ k : Fin 13, y k = w9 (permABC k) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy_eq 0]; change w9 0 = _; rw [h9_lt8 0 (by decide), h5_lt5 0 (by decide), h4_lt4 0 (by decide), hw3_0]
  · rw [hy_eq 1]; change w9 1 = _; rw [h9_lt8 1 (by decide), h5_lt5 1 (by decide), h4_lt4 1 (by decide), hw3_1]
  · rw [hy_eq 2]; change w9 2 = _; rw [h9_lt8 2 (by decide), h5_lt5 2 (by decide), h4_lt4 2 (by decide), hw3_2]
  · rw [hy_eq 3]; change w9 3 = _; rw [h9_lt8 3 (by decide), h5_lt5 3 (by decide), h4_lt4 3 (by decide), hw3_3]
  · rw [hy_eq 4]; change w9 4 = _; rw [h9_lt8 4 (by decide), h5_lt5 4 (by decide), h4_4]
  · rw [hy_eq 5]; change w9 5 = _; rw [h9_lt8 5 (by decide), h5_5]
  · rw [hy_eq 6]; change w9 6 = _; rw [h9_lt8 6 (by decide), h5_6]
  · rw [hy_eq 7]; change w9 7 = _; rw [h9_lt8 7 (by decide), h5_7]
  · rw [hy_eq 8]; change w9 8 = _
    rw [show w9 8 = _ from h9.1, ht5.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ht5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [hy_eq 9]; change w9 11 = _
    rw [show w9 11 = _ from h9.2.2.2.1, ht5.1, h5_ge8 9 (by decide), h5_ge8 10 (by decide), h5_ge8 11 (by decide), h5_ge8 12 (by decide)]
  · rw [hy_eq 10]; change w9 9 = _
    rw [show w9 9 = _ from h9.2.1, ht5.1, h5_ge8 10 (by decide), h5_ge8 12 (by decide)]
  · rw [hy_eq 11]; change w9 10 = _
    rw [show w9 10 = _ from h9.2.2.1, ht5.1, h5_ge8 9 (by decide)]
  · rw [hy_eq 12]; change w9 12 = _
    rw [show w9 12 = _ from h9.2.2.2.2.1, h5_ge8 12 (by decide)]

/-! ## Standalone per-step left-inverse lemmas -/

lemma inv_st10_st10 (w : Fin 13 → ℝ) : inv_st10 (st10 w) = w := by
  ext k; change w (permABC (permABC.symm k)) = w k; simp

lemma inv_st9_st9 (w : Fin 13 → ℝ) (h1w : 1 + w 12 ≠ 0) : inv_st9 (st9 w) = w := by
  have h9 : st9 w 9 = 1 + (1 + w 12) * w 10 := by
    simp only [st9, Function.update_of_ne (by decide : (9 : Fin 13) ≠ 12),
      Function.update_of_ne (by decide : (9 : Fin 13) ≠ 10), Function.update_self]
  have h10 : st9 w 10 = 1 + w 9 := by
    simp only [st9, Function.update_of_ne (by decide : (10 : Fin 13) ≠ 12), Function.update_self]
  have h12 : st9 w 12 = w 12 := by simp only [st9, Function.update_self]
  ext k
  by_cases hk10 : k = 10
  · subst hk10
    simp only [inv_st9, Function.update_self, h9, h12]
    field_simp [h1w]; ring
  · by_cases hk9 : k = 9
    · subst hk9
      simp only [inv_st9, Function.update_of_ne (by decide : (9 : Fin 13) ≠ 10),
        Function.update_self, h10]
      ring
    · by_cases hk12 : k = 12
      · subst hk12
        simp only [inv_st9, Function.update_of_ne (by decide : (12 : Fin 13) ≠ 10),
          Function.update_of_ne (by decide : (12 : Fin 13) ≠ 9), h12]
      · simp only [inv_st9, st9, Function.update_of_ne hk10, Function.update_of_ne hk9,
          Function.update_of_ne hk12]

lemma inv_st8_st8 (w : Fin 13 → ℝ) (h : ℝ)
    (hI : polyI h (w 9 * n0L w) (w 10 * n0L w) (w 11) (w 12) ≠ 0)
    (hE1 : polyE1 (w 9) (w 10) (w 11) (w 12) ≠ 0)
    (hD4 : polyD4 (w 9 * n0L w) (w 10 * n0L w) (w 11) (w 12) ≠ 0)
    (hPstar : polyPstar (w 9) (w 10) (w 12) ≠ 0)
    (hL : n0L w ≠ 0) :
    inv_st8 (st8 w) = w := by
  have hρ := rho9_rho10_inverse h (w 9 * n0L w) (w 10 * n0L w) (w 11) (w 12) hI
    (by simpa only [n0L, mul_div_cancel_right₀ _ hL] using hE1) hD4
    (by simpa only [n0L, mul_div_cancel_right₀ _ hL] using hPstar)
  ext k; by_cases hk : k = 11
  · subst hk
    simp only [inv_st8, st8, Function.update_self,
      Function.update_of_ne (by decide : (9 : Fin 13) ≠ 11),
      Function.update_of_ne (by decide : (10 : Fin 13) ≠ 11),
      Function.update_of_ne (by decide : (12 : Fin 13) ≠ 11)]
    simpa only [n0L, mul_div_cancel_right₀ _ hL] using hρ.2
  · exact Function.update_of_ne hk _ (st8 w) |>.trans (Function.update_of_ne hk _ w)

lemma inv_st7b_st7b (w : Fin 13 → ℝ) (hL : n0L w ≠ 0) : inv_st7b (st7b w) = w := by
  have hL' : n0L (st7b w) = n0L w := by
    simp only [n0L, st7b, Function.update_of_ne (by decide : (11 : Fin 13) ≠ 10),
      Function.update_of_ne (by decide : (12 : Fin 13) ≠ 10)]
  ext k; by_cases hk : k = 10
  · subst hk
    simp only [inv_st7b, Function.update_self, hL', show st7b w 10 = w 10 / n0L w from Function.update_self 10 _ w]
    exact div_mul_cancel₀ (w 10) hL
  · exact (Function.update_of_ne hk _ (st7b w)).trans (Function.update_of_ne hk _ w)

lemma inv_st7a_st7a (w : Fin 13 → ℝ) (hL : n0L w ≠ 0) : inv_st7a (st7a w) = w := by
  have hL' : n0L (st7a w) = n0L w := by
    simp only [n0L, st7a, Function.update_of_ne (by decide : (11 : Fin 13) ≠ 9),
      Function.update_of_ne (by decide : (12 : Fin 13) ≠ 9)]
  ext k; by_cases hk : k = 9
  · subst hk
    simp only [inv_st7a, Function.update_self, hL', show st7a w 9 = w 9 / n0L w from Function.update_self 9 _ w]
    exact div_mul_cancel₀ (w 9) hL
  · exact (Function.update_of_ne hk _ (st7a w)).trans (Function.update_of_ne hk _ w)

lemma inv_st6_st6 (w : Fin 13 → ℝ)
    (hI : n0I w ≠ 0)
    (hE1 : polyE1 (w 9 / n0L w) (w 10 / n0L w) (w 11) (w 12) ≠ 0)
    (hD4 : n0D4 w ≠ 0)
    (hPstar : polyPstar (w 9 / n0L w) (w 10 / n0L w) (w 12) ≠ 0) :
    inv_st6 (st6 w) = w := by
  have hρ := rho9_rho10_inverse (w 8) (w 9) (w 10) (w 11) (w 12) hI hE1 hD4 hPstar
  ext k; by_cases hk : k = 8
  · subst hk
    simp only [inv_st6, st6, Function.update_self,
      Function.update_of_ne (by decide : (9 : Fin 13) ≠ 8),
      Function.update_of_ne (by decide : (10 : Fin 13) ≠ 8),
      Function.update_of_ne (by decide : (11 : Fin 13) ≠ 8),
      Function.update_of_ne (by decide : (12 : Fin 13) ≠ 8)]
    exact hρ.1
  · exact (Function.update_of_ne hk _ (st6 w)).trans (Function.update_of_ne hk _ w)

lemma inv_st5_st5 (w : Fin 13 → ℝ)
    (hZ : w 5 * w 6 - (w 7) ^ 2 ≠ 0)
    (hD7 : w 6 * n0j1 w + w 7 * n0j2 w ≠ 0)
    (hD8 : n0A0 w * n0j2 w + w 7 * n0j1 w ≠ 0)
    (hρ7 : (n0A0 w * w 6 - (w 7) ^ 2) / (w 6 * n0j1 w + w 7 * n0j2 w) ≠ 0)
    (hρ8 : w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) ≠ 0)
    (hA0 : n0A0 w ≠ 0) (hj2 : n0j2 w ≠ 0) :
    inv_st5a (inv_st5b (inv_st5c (st5c (st5b (st5a w))))) = w := by
  have hC1 : 1 - w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) * n0j1 w ≠ 0 := by
    have heq : 1 - w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) * n0j1 w =
        n0A0 w * n0j2 w / (n0A0 w * n0j2 w + w 7 * n0j1 w) := by
      rw [div_mul_eq_mul_div, one_sub_div hD8]; congr 1; ring
    rw [heq]; exact div_ne_zero (mul_ne_zero hA0 hj2) hD8
  have hρ := rho678_inverse (n0A0 w) (n0j1 w) (n0j2 w) (w 5) (w 6) (w 7) hZ hD7 hD8 hρ7 hρ8 hC1
  have hc := coords_stage_w5c w
  set w5c := st5c (st5b (st5a w))
  have ht5c := n0_tail_congr hc.2.2.2.1
  set u7 := inv_st5c w5c
  have hu7_7 : u7 7 = w 7 := by
    rw [show u7 7 = w5c 7 * n0A0 w5c * n0j2 w5c / (1 - w5c 7 * n0j1 w5c) from Function.update_self 7 _ w5c,
      hc.2.2.1, ht5c.2.2.2.2.2.2.2.2.1, ht5c.2.2.2.2.2.2.2.2.2.2.2.1,
      ht5c.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hρ.1
  have hu7_5 : u7 5 = w5c 5 := Function.update_of_ne (by decide) _ w5c
  have hu7_6 : u7 6 = w5c 6 := Function.update_of_ne (by decide) _ w5c
  have hu7_ge8 : ∀ k : Fin 13, 8 ≤ k.val → u7 k = w k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w5c).trans (hc.2.2.2.1 k hk)
  have htu7 := n0_tail_congr hu7_ge8
  have hB' : (w5c 6 * w 7 * n0j2 w + (w 7) ^ 2) / (n0A0 w - w5c 6 * n0j1 w) = w 6 := by
    rw [hc.2.1]; simpa only [hρ.1] using hρ.2.1
  set u6 := inv_st5b u7
  have hu6_6 : u6 6 = w 6 := by
    rw [show u6 6 = (u7 6 * u7 7 * n0j2 u7 + (u7 7) ^ 2) / (n0A0 u7 - u7 6 * n0j1 u7) from
      Function.update_self 6 _ u7,
      hu7_6, hu7_7, htu7.2.2.2.2.2.2.2.2.1, htu7.2.2.2.2.2.2.2.2.2.2.2.1,
      htu7.2.2.2.2.2.2.2.2.2.2.2.2.1, hB']
  have hu6_5 : u6 5 = w5c 5 := (Function.update_of_ne (by decide) _ u7).trans hu7_5
  have hu6_7 : u6 7 = w 7 := (Function.update_of_ne (by decide) _ u7).trans hu7_7
  have hu6_ge8 : ∀ k : Fin 13, 8 ≤ k.val → u6 k = w k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ u7).trans (hu7_ge8 k hk)
  have htu6 := n0_tail_congr hu6_ge8
  have hB'_raw : (((n0A0 w * w 6 - (w 7) ^ 2) / (w 6 * n0j1 w + w 7 * n0j2 w)) *
      (w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) * n0A0 w * n0j2 w /
        (1 - w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) * n0j1 w)) * n0j2 w +
      (w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) * n0A0 w * n0j2 w /
        (1 - w 7 / (n0A0 w * n0j2 w + w 7 * n0j1 w) * n0j1 w)) ^ 2) /
      (n0A0 w - (n0A0 w * w 6 - (w 7) ^ 2) / (w 6 * n0j1 w + w 7 * n0j2 w) * n0j1 w) = w 6 := hρ.2.1
  have hA' : (n0A0 w - w5c 5 * (w 7) ^ 2) / (1 - w5c 5 * w 6) = w 5 := by
    rw [hc.1]
    have := hρ.2.2
    rw [hB'_raw, hρ.1] at this
    exact this
  ext k
  by_cases hk5 : k = 5
  · subst hk5
    rw [show inv_st5a u6 5 = (n0A0 u6 - u6 5 * (u6 7) ^ 2) / (1 - u6 5 * u6 6) from Function.update_self 5 _ u6,
      htu6.2.2.2.2.2.2.2.2.1, hu6_5, hu6_6, hu6_7, hA']
  · by_cases hk6 : k = 6
    · subst hk6; exact (Function.update_of_ne (by decide) _ u6).trans hu6_6
    · by_cases hk7 : k = 7
      · subst hk7; exact (Function.update_of_ne (by decide) _ u6).trans hu6_7
      · have h1 : inv_st5a u6 k = u6 k := Function.update_of_ne hk5 _ u6
        have h2 : u6 k = u7 k := Function.update_of_ne hk6 _ u7
        have h3 : u7 k = w5c k := Function.update_of_ne hk7 _ w5c
        rw [h1, h2, h3]
        by_cases hlt : k.val < 5
        · exact hc.2.2.2.2 k hlt
        · exact hc.2.2.2.1 k (by omega)

lemma inv_st4d_st4d (w : Fin 13 → ℝ) : inv_st4d (st4d w) = w := by
  have hC0 : n0C0 (st4d w) = n0C0 w :=
    (n0_tail_congr fun k hk => Function.update_of_ne (by intro h; subst h; omega) _ w).2.2.2.2.2.2.2.2.2.2.1
  ext k; by_cases hk : k = 7
  · subst hk
    rw [show inv_st4d (st4d w) 7 = st4d w 7 - n0C0 (st4d w) from Function.update_self 7 _ (st4d w),
      show st4d w 7 = n0C0 w + w 7 from Function.update_self 7 _ w, hC0]; ring
  · exact (Function.update_of_ne hk _ (st4d w)).trans (Function.update_of_ne hk _ w)

lemma inv_st4c_st4c (w : Fin 13 → ℝ) : inv_st4c (st4c w) = w := by
  have hB0 : n0B0 (st4c w) = n0B0 w :=
    (n0_tail_congr fun k hk => Function.update_of_ne (by intro h; subst h; omega) _ w).2.2.2.2.2.2.2.2.2.1
  have h7 : st4c w 7 = w 7 := Function.update_of_ne (by decide) _ w
  ext k; by_cases hk : k = 6
  · subst hk
    rw [show inv_st4c (st4c w) 6 = st4c w 6 - n0B0 (st4c w) - st4c w 7 from Function.update_self 6 _ (st4c w),
      show st4c w 6 = n0B0 w + w 6 + w 7 from Function.update_self 6 _ w, hB0, h7]; ring
  · exact (Function.update_of_ne hk _ (st4c w)).trans (Function.update_of_ne hk _ w)

lemma inv_st4b_st4b (w : Fin 13 → ℝ) : inv_st4b (st4b w) = w := by
  have hA0 : n0A0 (st4b w) = n0A0 w :=
    (n0_tail_congr fun k hk => Function.update_of_ne (by intro h; subst h; omega) _ w).2.2.2.2.2.2.2.2.1
  have h7 : st4b w 7 = w 7 := Function.update_of_ne (by decide) _ w
  ext k; by_cases hk : k = 5
  · subst hk
    rw [show inv_st4b (st4b w) 5 = st4b w 5 - n0A0 (st4b w) - st4b w 7 from Function.update_self 5 _ (st4b w),
      show st4b w 5 = n0A0 w + w 5 + w 7 from Function.update_self 5 _ w, hA0, h7]; ring
  · exact (Function.update_of_ne hk _ (st4b w)).trans (Function.update_of_ne hk _ w)

lemma inv_st4K_st4K (w : Fin 13 → ℝ) (h : w 5 + w 7 ≠ 0) : inv_st4K (st4K w) = w := by
  ext k; by_cases hk : k = 4
  · subst hk
    simp only [inv_st4K, st4K, Function.update_self,
      Function.update_of_ne (by decide : (5 : Fin 13) ≠ 4),
      Function.update_of_ne (by decide : (6 : Fin 13) ≠ 4),
      Function.update_of_ne (by decide : (7 : Fin 13) ≠ 4), triK]
    rw [div_eq_iff h]; ring
  · exact (Function.update_of_ne hk _ (st4K w)).trans (Function.update_of_ne hk _ w)

lemma inv_st4perm_st4perm (w : Fin 13 → ℝ) : inv_st4perm (st4perm w) = w := by
  ext k; change w (permRSTP (permRSTP.symm k)) = w k; simp

lemma inv_st4s_st4s (w : Fin 13 → ℝ) : inv_st4s (st4s w) = w := by
  have h7 : st4s w 7 = w 7 := Function.update_of_ne (by decide) _ w
  ext k; by_cases hk : k = 5
  · subst hk
    rw [show inv_st4s (st4s w) 5 = st4s w 5 - st4s w 7 from Function.update_self 5 _ (st4s w),
      show st4s w 5 = w 5 + w 7 from Function.update_self 5 _ w, h7]; ring
  · exact (Function.update_of_ne hk _ (st4s w)).trans (Function.update_of_ne hk _ w)

lemma inv_st4t_st4t (w : Fin 13 → ℝ) (hU : n0U w ≠ 0) : inv_st4t (st4t w) = w := by
  have h4 : st4t w 4 = w 6 / n0U w := by
    simp only [st4t, Function.update_of_ne (by decide : (4 : Fin 13) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 13) ≠ 5), Function.update_self]
  have h5 : st4t w 5 = w 5 / n0U w := by
    simp only [st4t, Function.update_of_ne (by decide : (5 : Fin 13) ≠ 6), Function.update_self]
  have h6 : st4t w 6 = w 4 / n0U w := by simp only [st4t, Function.update_self]
  have hK : st4t w 4 * st4t w 5 + st4t w 4 * st4t w 6 + st4t w 5 * st4t w 6 = 1 / n0U w := by
    rw [h4, h5, h6]
    have hd : n0U w = w 4 * w 5 + w 4 * w 6 + w 5 * w 6 := rfl
    field_simp [hU]; rw [hd]; ring
  ext k
  by_cases hk4 : k = 4
  · subst hk4
    simp only [inv_st4t, Function.update_of_ne (by decide : (4 : Fin 13) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 13) ≠ 5), Function.update_self]
    rw [hK, h6]; field_simp [hU]
  · by_cases hk5 : k = 5
    · subst hk5
      simp only [inv_st4t, Function.update_of_ne (by decide : (5 : Fin 13) ≠ 6),
        Function.update_self]
      rw [hK, h5]; field_simp [hU]
    · by_cases hk6 : k = 6
      · subst hk6
        simp only [inv_st4t, Function.update_self]
        rw [hK, h4]; field_simp [hU]
      · simp only [inv_st4t, st4t, Function.update_of_ne hk6, Function.update_of_ne hk5,
          Function.update_of_ne hk4]

lemma inv_st4p_st4p (w : Fin 13 → ℝ) : inv_st4p (st4p w) = w := by
  ext k; by_cases hk : k = 7
  · subst hk; simp only [inv_st4p, st4p, Function.update_self, inv_inv]
  · exact (Function.update_of_ne hk _ (st4p w)).trans (Function.update_of_ne hk _ w)

lemma inv_st3_st3 (w : Fin 13 → ℝ) : inv_st3 (st3 w) = w := by
  have hη : n0η (st3 w) = n0η w :=
    (n0_full_congr (a := st3 w) (b := w) fun k hk =>
      Function.update_of_ne (by intro h; subst h; omega) _ w).2.2.2.2.2.2.2.2.2.1
  ext k; by_cases hk : k = 3
  · subst hk
    rw [show inv_st3 (st3 w) 3 = st3 w 3 - n0η (st3 w) from Function.update_self 3 _ (st3 w),
      show st3 w 3 = w 3 + n0η w from Function.update_self 3 _ w, hη]; ring
  · exact (Function.update_of_ne hk _ (st3 w)).trans (Function.update_of_ne hk _ w)

private lemma inv_st2_alg (i : Fin 3) (φ0 R η VE ΔV m l u w : ℝ)
    (hφ0 : φ0 ≠ 0) (hmη : m + η ≠ 0) (hΔV : ΔV ≠ 0)
    (huv : u + w ≠ 0) (hw : w ≠ 0)
    (hu : u = (φ0 * VE) * l + φ0 * ((m + R) * VE + (m + η) * ΔV))
    (hp : u + w = φ0 * l + φ0 * (m + R)) :
    let a_u := φ0 * VE
    let b_u := φ0 * ((m + R) * VE + (m + η) * ΔV)
    let a_p := φ0
    let b_p := φ0 * (m + R)
    let ρ := sectorR' i u w
    (match i with
     | 0 => (b_p * ρ - b_u) / (a_u - a_p * ρ)
     | 1 => ((b_p - b_u) * ρ - b_p) / (a_p - (a_p - a_u) * ρ)
     | 2 => ((b_p - b_u) * ρ - b_u) / (a_u - (a_p - a_u) * ρ)) = l := by
  intro a_u b_u a_p b_p ρ
  have hv : w = (a_p - a_u) * l + (b_p - b_u) := by linarith
  have hbr : -φ0 ^ 2 * (m + η) * ΔV ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hφ0)) hmη) hΔV
  have hdet_up : a_u * b_p - b_u * a_p = -φ0 ^ 2 * (m + η) * ΔV := by
    have := vertex2_bracket φ0 m R η VE ΔV
    simpa only [bracket, a_u, b_u, a_p, b_p] using this
  have hdet_pv : a_p * (b_p - b_u) - b_p * (a_p - a_u) = -φ0 ^ 2 * (m + η) * ΔV := by
    calc a_p * (b_p - b_u) - b_p * (a_p - a_u) = a_u * b_p - b_u * a_p := by ring
      _ = -φ0 ^ 2 * (m + η) * ΔV := hdet_up
  have hdet_uv : a_u * (b_p - b_u) - b_u * (a_p - a_u) = -φ0 ^ 2 * (m + η) * ΔV := by
    calc a_u * (b_p - b_u) - b_u * (a_p - a_u) = a_u * b_p - b_u * a_p := by ring
      _ = -φ0 ^ 2 * (m + η) * ΔV := hdet_up
  have hp_ne : a_p * l + b_p ≠ 0 := by rwa [← hp]
  have hw_ne : (a_p - a_u) * l + (b_p - b_u) ≠ 0 := by rwa [← hv]
  fin_cases i
  · change (b_p * (u / (u + w)) - b_u) / (a_u - a_p * (u / (u + w))) = l
    have hden : a_u - a_p * (u / (u + w)) ≠ 0 := by
      rw [hp, hu]
      have : a_u - a_p * ((a_u * l + b_u) / (a_p * l + b_p)) =
          (a_u * b_p - b_u * a_p) / (a_p * l + b_p) := by
        rw [eq_div_iff hp_ne, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hp_ne]; ring
      rw [this, hdet_up]; exact div_ne_zero hbr hp_ne
    exact ((bracket_inv_iff a_u b_u a_p b_p l (u / (u + w)) hp_ne hden).mp (by rw [hp, hu])).symm
  · change ((b_p - b_u) * ((u + w) / w) - b_p) / (a_p - (a_p - a_u) * ((u + w) / w)) = l
    have hden : a_p - (a_p - a_u) * ((u + w) / w) ≠ 0 := by
      rw [hp, hv]
      have : a_p - (a_p - a_u) * ((a_p * l + b_p) / ((a_p - a_u) * l + (b_p - b_u))) =
          (a_p * (b_p - b_u) - b_p * (a_p - a_u)) / ((a_p - a_u) * l + (b_p - b_u)) := by
        rw [eq_div_iff hw_ne, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hw_ne]; ring
      rw [this, hdet_pv]; exact div_ne_zero hbr hw_ne
    exact ((bracket_inv_iff a_p b_p (a_p - a_u) (b_p - b_u) l ((u + w) / w) hw_ne hden).mp (by rw [hp, hv])).symm
  · change ((b_p - b_u) * (u / w) - b_u) / (a_u - (a_p - a_u) * (u / w)) = l
    have hden : a_u - (a_p - a_u) * (u / w) ≠ 0 := by
      rw [hu, hv]
      have : a_u - (a_p - a_u) * ((a_u * l + b_u) / ((a_p - a_u) * l + (b_p - b_u))) =
          (a_u * (b_p - b_u) - b_u * (a_p - a_u)) / ((a_p - a_u) * l + (b_p - b_u)) := by
        rw [eq_div_iff hw_ne, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hw_ne]; ring
      rw [this, hdet_uv]; exact div_ne_zero hbr hw_ne
    exact ((bracket_inv_iff a_u b_u (a_p - a_u) (b_p - b_u) l (u / w) hw_ne hden).mp (by rw [hu, hv])).symm

lemma inv_st2_st2 (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    inv_st2 i (st2 i (st1 i v)) = st1 i v := by
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have hy := extend13_pos hξ
  have ⟨_, _, _, _, _, _, _, _, _, _, hZ, hη, _, _, _, _, _, _⟩ := n0_pos_facts hξ
  have hD7_ne := hv.2.2.2.1
  set w1 := st1 i v; set w2 := st2 i w1
  have hv_tail : ∀ k : Fin 16, 4 ≤ k.val → extend13 w1 k = extend13 v k :=
    extend13_update_K v 1 (by decide) (f0 (extend13 v) / fVec13 v i)
  have hN0_w1 : ∀ k : Fin 16, 6 ≤ k.val → extend13 w1 k = extend13 v k :=
    extend13_update_N0 v 1 (by decide) (f0 (extend13 v) / fVec13 v i)
  have hN0_eq : ∀ k : Fin 16, 6 ≤ k.val → extend13 w2 k = extend13 v k := fun k hk =>
    (extend13_update_N0 w1 2 (by decide) _ k hk).trans (hN0_w1 k hk)
  have hge4_w2 : ∀ k : Fin 13, 4 ≤ k.val → w2 k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w1).trans
      (Function.update_of_ne (by intro h; subst h; omega) _ v)
  have hfn_w2 := n0_full_congr hge4_w2
  have ⟨hphi_eq, huK_eq, _⟩ := vertex2_path_reduction hy
  have ⟨_, hRres_eq, hη_eq, hVE_eq, hΔV_eq⟩ := network_N0_all hy (extend13_fifteen v)
  simp only [extend13_four, extend13_five, extend13_six, extend13_seven, extend13_eight,
    extend13_nine, extend13_ten, extend13_eleven, extend13_twelve, extend13_thirteen,
    extend13_fourteen] at hphi_eq huK_eq hRres_eq hη_eq hVE_eq hΔV_eq
  have hφ0_pos : 0 < phiN0 (extend13 v) :=
    forestPoly_pos_of_conn N0Simple N0Simple_connected ⟨0, by simp⟩ _ (pullN0_pos hy)
  have hΔV_ne : n0ΔV v ≠ 0 := div_ne_zero hD7_ne hZ.ne'
  have hmη_pos : 0 < v 3 + n0η v := add_pos (hξ 2) hη
  have hv_pos : 0 < vK (extend13 v) := vK_pos hy
  have hφ_pos : 0 < phiK (extend13 v) := phiK_pos hy
  have hφ_sum : phiK (extend13 v) = uK (extend13 v) + vK (extend13 v) := phiK_eq_add_uv _
  have hu_lin : uK (extend13 v) = (phiN0 (extend13 v) * n0VE v) * v 2 +
      phiN0 (extend13 v) * ((v 3 + n0Rres v) * n0VE v + (v 3 + n0η v) * n0ΔV v) := by
    rw [huK_eq, hRres_eq, hη_eq, hΔV_eq, hVE_eq]; ring
  have hp_lin : uK (extend13 v) + vK (extend13 v) =
      phiN0 (extend13 v) * v 2 + phiN0 (extend13 v) * (v 3 + n0Rres v) := by
    rw [← hφ_sum, hphi_eq, hRres_eq]; ring
  ext k; by_cases hk : k = 2
  · subst hk
    have hw2_2 : w2 2 = sectorR' i (uK (extend13 v)) (vK (extend13 v)) := by
      rw [show w2 2 = sectorR' i (uK (extend13 w1)) (vK (extend13 w1)) from Function.update_self 2 _ w1,
        uK_congr hv_tail, vK_congr hv_tail]
    have hw1_2 : w1 2 = v 2 := Function.update_of_ne (by decide) _ v
    have hw2_3 : w2 3 = v 3 :=
      (Function.update_of_ne (by decide) _ w1).trans (Function.update_of_ne (by decide) _ v)
    have hφ_w2 : phiN0 (extend13 w2) = phiN0 (extend13 v) := phiN0_congr hN0_eq
    have hR_w2 : n0Rres w2 = n0Rres v := hfn_w2.2.2.2.2.2.2.2.2.1
    have hη_w2 : n0η w2 = n0η v := hfn_w2.2.2.2.2.2.2.2.2.2.1
    have hΔ_w2 : n0ΔV w2 = n0ΔV v := hfn_w2.2.2.2.2.2.2.2.2.2.2.1
    have hVE_w2 : n0VE w2 = n0VE v := hfn_w2.2.2.2.2.2.2.2.2.2.2.2
    simp only [inv_st2, Function.update_self, hw2_2, hw1_2, hw2_3, hφ_w2, hR_w2, hη_w2, hVE_w2, hΔ_w2]
    exact inv_st2_alg i (phiN0 (extend13 v)) (n0Rres v) (n0η v) (n0VE v) (n0ΔV v) (v 3) (v 2)
      (uK (extend13 v)) (vK (extend13 v)) hφ0_pos.ne' hmη_pos.ne' hΔV_ne
      (hφ_sum ▸ hφ_pos.ne') hv_pos.ne' hu_lin hp_lin
  · exact (Function.update_of_ne hk _ w2).trans (Function.update_of_ne hk _ w1)

lemma inv_st1_st1 (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    inv_st1 i (st1 i v) = v := by
  have hy := extend13_pos (tail_pos_of_mem_sectorDomain13 hv.1)
  have ⟨hf2_cut, hf3_cut, hf0_cut⟩ := eq_cut_graph_G hy
  have hf4_cut := eq_f4_cut hy
  have hf2_pos := f2_pos hy; have hf3_pos := f3_pos hy; have hf4_pos := f4_pos hy
  have hu_pos := uK_pos hy; have hv_pos := vK_pos hy; have hφ_pos := phiK_pos hy
  have hφ_sum := phiK_eq_add_uv (extend13 v)
  have hK_eq : ∀ k : Fin 16, 4 ≤ k.val → extend13 (st1 i v) k = extend13 v k :=
    extend13_update_K v 1 (by decide) (f0 (extend13 v) / fVec13 v i)
  ext k; by_cases hk : k = 1
  · subst hk
    simp only [inv_st1, Function.update_self, uK_congr hK_eq, vK_congr hK_eq, psiK_congr hK_eq,
      qK_congr hK_eq, f4Coeff_congr hK_eq, show st1 i v 1 = f0 (extend13 v) / fVec13 v i from Function.update_self 1 _ v]
    fin_cases i
    · change (uK (extend13 v) + vK (extend13 v)) / (uK (extend13 v) * (f0 (extend13 v) / f2 (extend13 v)) - psiK (extend13 v)) = v 1
      have hden2 : uK (extend13 v) * v 1 + 0 ≠ 0 := by
        have h : uK (extend13 v) * v 1 + 0 = f2 (extend13 v) := by rw [add_zero, mul_comm, ← extend13_zero v]; exact hf2_cut.symm
        rw [h]; exact hf2_pos.ne'
      have hden : psiK (extend13 v) - uK (extend13 v) * (f0 (extend13 v) / f2 (extend13 v)) ≠ 0 := by
        have : psiK (extend13 v) - uK (extend13 v) * (f0 (extend13 v) / f2 (extend13 v)) =
            -(uK (extend13 v) * (uK (extend13 v) + vK (extend13 v))) / f2 (extend13 v) := by
          rw [eq_div_iff hf2_pos.ne', sub_mul, mul_div_assoc', div_mul_cancel₀ _ hf2_pos.ne', hf0_cut, hf2_cut]; ring
        rw [this]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hu_pos.ne' (hφ_sum ▸ hφ_pos.ne'))) hf2_pos.ne'
      have hinv := (bracket_inv_iff (psiK (extend13 v)) (uK (extend13 v) + vK (extend13 v))
        (uK (extend13 v)) 0 (v 1) (f0 (extend13 v) / f2 (extend13 v)) hden2 hden).mp
        (by rw [hf0_cut, hf2_cut, extend13_zero]; ring)
      rw [hinv, show uK (extend13 v) * (f0 (extend13 v) / f2 (extend13 v)) - psiK (extend13 v) =
          -(psiK (extend13 v) - uK (extend13 v) * (f0 (extend13 v) / f2 (extend13 v))) by ring,
        div_neg, ← neg_div]
      congr 1; ring
    · change (uK (extend13 v) + vK (extend13 v)) / (vK (extend13 v) * (f0 (extend13 v) / f3 (extend13 v)) - psiK (extend13 v)) = v 1
      have hden3 : vK (extend13 v) * v 1 + 0 ≠ 0 := by
        have h : vK (extend13 v) * v 1 + 0 = f3 (extend13 v) := by rw [add_zero, mul_comm, ← extend13_zero v]; exact hf3_cut.symm
        rw [h]; exact hf3_pos.ne'
      have hden : psiK (extend13 v) - vK (extend13 v) * (f0 (extend13 v) / f3 (extend13 v)) ≠ 0 := by
        have : psiK (extend13 v) - vK (extend13 v) * (f0 (extend13 v) / f3 (extend13 v)) =
            -(vK (extend13 v) * (uK (extend13 v) + vK (extend13 v))) / f3 (extend13 v) := by
          rw [eq_div_iff hf3_pos.ne', sub_mul, mul_div_assoc', div_mul_cancel₀ _ hf3_pos.ne', hf0_cut, hf3_cut]; ring
        rw [this]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hv_pos.ne' (hφ_sum ▸ hφ_pos.ne'))) hf3_pos.ne'
      have hinv := (bracket_inv_iff (psiK (extend13 v)) (uK (extend13 v) + vK (extend13 v))
        (vK (extend13 v)) 0 (v 1) (f0 (extend13 v) / f3 (extend13 v)) hden3 hden).mp
        (by rw [hf0_cut, hf3_cut, extend13_zero]; ring)
      rw [hinv, show vK (extend13 v) * (f0 (extend13 v) / f3 (extend13 v)) - psiK (extend13 v) =
          -(psiK (extend13 v) - vK (extend13 v) * (f0 (extend13 v) / f3 (extend13 v))) by ring,
        div_neg, ← neg_div]
      congr 1; ring
    · change (qK (extend13 v) * (f0 (extend13 v) / f4 (extend13 v)) - (uK (extend13 v) + vK (extend13 v))) /
          (psiK (extend13 v) - f4Coeff (extend13 v) * (f0 (extend13 v) / f4 (extend13 v))) = v 1
      have hbr4 := bracket_f0_f4 hy
      have hden4 : f4Coeff (extend13 v) * v 1 + qK (extend13 v) ≠ 0 := by
        have h : f4Coeff (extend13 v) * v 1 + qK (extend13 v) = f4 (extend13 v) := by
          rw [mul_comm, ← extend13_zero v]; exact hf4_cut.symm
        rw [h]; exact hf4_pos.ne'
      have hden : psiK (extend13 v) - f4Coeff (extend13 v) * (f0 (extend13 v) / f4 (extend13 v)) ≠ 0 := by
        have : psiK (extend13 v) - f4Coeff (extend13 v) * (f0 (extend13 v) / f4 (extend13 v)) =
            (uK (extend13 v) * vK (extend13 v)) / f4 (extend13 v) := by
          rw [eq_div_iff hf4_pos.ne', sub_mul, mul_div_assoc', div_mul_cancel₀ _ hf4_pos.ne', hf0_cut, hf4_cut, ← hbr4]; ring
        rw [this]; exact div_ne_zero (mul_ne_zero hu_pos.ne' hv_pos.ne') hf4_pos.ne'
      exact ((bracket_inv_iff (psiK (extend13 v)) (uK (extend13 v) + vK (extend13 v))
        (f4Coeff (extend13 v)) (qK (extend13 v)) (v 1) (f0 (extend13 v) / f4 (extend13 v)) hden4 hden).mp
        (by rw [hf0_cut, hf4_cut, extend13_zero]; ring)).symm
  · exact (Function.update_of_ne hk _ (st1 i v)).trans (Function.update_of_ne hk _ v)

/-! ## Left-inverse & injectivity on `sectorGoodDomain13 i` -/

theorem normalCoordInv_leftInv (i : Fin 3) {v : Fin 13 → ℝ} (hv : v ∈ sectorGoodDomain13 i) :
    normalCoordInv i (normalCoordMap i v) = v := by
  have hξ := tail_pos_of_mem_sectorDomain13 hv.1
  have ⟨hU, hL, hS, hM, hA0, _, _, _, _, hC, hZ, _, hI, hD4, hPstar, hE1, hαγ, h1w⟩ := n0_pos_facts hξ
  have hH_ne := hv.2.1; have hD8_ne := hv.2.2.1; have hD7_ne := hv.2.2.2.1; have hA0B_ne := hv.2.2.2.2
  have hHI := eq_HI (v 8) (v 9) (v 10) (v 11) (v 12) (hξ 7).ne' (hξ 8).ne' (hξ 9).ne' hL.ne' hS.ne'
  have hj2_ne : n0j2 v ≠ 0 := fun hz => hH_ne (by
    have hm : n0M v * n0j2 v = n0H v := hHI.1; rw [hz, mul_zero] at hm; exact hm.symm)
  set w1 := st1 i v; set w2 := st2 i w1; set w3 := st3 w2
  set w4p := st4p w3; set w4t := st4t w4p; set w4s := st4s w4t
  set w4pm := st4perm w4s; set w4K := st4K w4pm
  set w4b := st4b w4K; set w4c := st4c w4b; set w4d := st4d w4c
  set w5a := st5a w4d; set w5b := st5b w5a; set w5c := st5c w5b
  set w6 := st6 w5c; set w7a := st7a w6; set w7b := st7b w7a; set w8 := st8 w7b
  have hw3_ge4 : ∀ k : Fin 13, 4 ≤ k.val → w3 k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w2).trans
      ((Function.update_of_ne (by intro h; subst h; omega) _ w1).trans
        (Function.update_of_ne (by intro h; subst h; omega) _ v))
  have hf3 := n0_full_congr hw3_ge4
  have h4 := coords_stage_w4d w3 (by rw [hf3.1]; exact hU.ne') (by rw [hw3_ge4 7 (by decide)]; exact (hξ 6).ne'); dsimp only at h4
  have h4_5 : w4d 5 = n0A v := h4.2.1.trans hf3.2.2.2.2.1
  have h4_6 : w4d 6 = n0B v := h4.2.2.1.trans hf3.2.2.2.2.2.1
  have h4_7 : w4d 7 = n0C v := h4.2.2.2.1.trans hf3.2.2.2.2.2.2.1
  have h4_ge8 : ∀ k : Fin 13, 8 ≤ k.val → w4d k = v k := fun k hk =>
    (h4.2.2.2.2.1 k hk).trans (hw3_ge4 k (by omega))
  have ht4 := n0_tail_congr h4_ge8
  have h5 := coords_stage_w5c w4d; dsimp only at h5
  have h5_ge8 : ∀ k : Fin 13, 8 ≤ k.val → w5c k = v k := fun k hk =>
    (h5.2.2.2.1 k hk).trans (h4_ge8 k hk)
  have ht5 := n0_tail_congr h5_ge8
  have h6_ge9 : ∀ k : Fin 13, 9 ≤ k.val → w6 k = v k := fun k hk =>
    (Function.update_of_ne (by intro h; subst h; omega) _ w5c).trans (h5_ge8 k (by omega))
  have hLw6 : n0L w6 = n0L v := by simp only [n0L, h6_ge9 11 (by decide), h6_ge9 12 (by decide)]
  have hw7a_9 : w7a 9 = v 9 / n0L v := by
    rw [show w7a 9 = w6 9 / n0L w6 from Function.update_self 9 _ w6, h6_ge9 9 (by decide), hLw6]
  have hw7a_10 : w7a 10 = v 10 :=
    (Function.update_of_ne (by decide) _ w6).trans (h6_ge9 10 (by decide))
  have hw7a_11 : w7a 11 = v 11 :=
    (Function.update_of_ne (by decide) _ w6).trans (h6_ge9 11 (by decide))
  have hw7a_12 : w7a 12 = v 12 :=
    (Function.update_of_ne (by decide) _ w6).trans (h6_ge9 12 (by decide))
  have hLw7a : n0L w7a = n0L v := by simp only [n0L, hw7a_11, hw7a_12]
  have hw7b_9 : w7b 9 = v 9 / n0L v := (Function.update_of_ne (by decide) _ w7a).trans hw7a_9
  have hw7b_10 : w7b 10 = v 10 / n0L v := by
    rw [show w7b 10 = w7a 10 / n0L w7a from Function.update_self 10 _ w7a, hw7a_10, hLw7a]
  have hw7b_11 : w7b 11 = v 11 := (Function.update_of_ne (by decide) _ w7a).trans hw7a_11
  have hw7b_12 : w7b 12 = v 12 := (Function.update_of_ne (by decide) _ w7a).trans hw7a_12
  have hLw7b : n0L w7b = n0L v := by simp only [n0L, hw7b_11, hw7b_12]
  have hw8_12 : w8 12 = v 12 := (Function.update_of_ne (by decide) _ w7b).trans hw7b_12
  have hw4pm_57 : w4pm 5 + w4pm 7 ≠ 0 := by
    have hwp4 : w4p 4 = v 4 := (Function.update_of_ne (by decide) _ w3).trans (hw3_ge4 4 (by decide))
    have hwp5 : w4p 5 = v 5 := (Function.update_of_ne (by decide) _ w3).trans (hw3_ge4 5 (by decide))
    have hwp6 : w4p 6 = v 6 := (Function.update_of_ne (by decide) _ w3).trans (hw3_ge4 6 (by decide))
    have hUwp : n0U w4p = n0U v := by simp only [n0U, hwp4, hwp5, hwp6]
    have hwt4 : w4t 4 = n0α v := by
      simp only [w4t, st4t, Function.update_of_ne (by decide : (4 : Fin 13) ≠ 6),
        Function.update_of_ne (by decide : (4 : Fin 13) ≠ 5), Function.update_self, hwp6, hUwp, n0α]
    have hwt6 : w4t 6 = n0γ v := by
      simp only [w4t, st4t, Function.update_self, hwp4, hUwp, n0γ]
    have h5' : w4pm 5 = n0α v := by
      change w4s 4 = n0α v; exact (Function.update_of_ne (by decide) _ w4t).trans hwt4
    have h7' : w4pm 7 = n0γ v := by
      change w4s 6 = n0γ v; exact (Function.update_of_ne (by decide) _ w4t).trans hwt6
    rw [h5', h7']; exact hαγ.ne'
  have hU_w4p : n0U w4p ≠ 0 := by
    have h4' : w4p 4 = v 4 := (Function.update_of_ne (by decide) _ w3).trans (hw3_ge4 4 (by decide))
    have h5' : w4p 5 = v 5 := (Function.update_of_ne (by decide) _ w3).trans (hw3_ge4 5 (by decide))
    have h6' : w4p 6 = v 6 := (Function.update_of_ne (by decide) _ w3).trans (hw3_ge4 6 (by decide))
    rw [show n0U w4p = n0U v by simp only [n0U, h4', h5', h6']]; exact hU.ne'
  unfold normalCoordInv normalCoordMap
  change inv_st1 i (inv_st2 i (inv_st3 (inv_st4p (inv_st4t (inv_st4s (inv_st4perm (inv_st4K
    (inv_st4b (inv_st4c (inv_st4d (inv_st5a (inv_st5b (inv_st5c (inv_st6
      (inv_st7a (inv_st7b (inv_st8 (inv_st9 (inv_st10 (st10 (st9 w8))))))))))))))))))))) = v
  rw [inv_st10_st10,
      inv_st9_st9 w8 (by rw [hw8_12]; exact h1w.ne'),
      inv_st8_st8 w7b (v 8)
        (by rw [hLw7b, hw7b_9, hw7b_10, hw7b_11, hw7b_12, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne']; exact hI.ne')
        (by rw [hw7b_9, hw7b_10, hw7b_11, hw7b_12]; exact hE1.ne')
        (by rw [hLw7b, hw7b_9, hw7b_10, hw7b_11, hw7b_12, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne']; exact hD4.ne')
        (by rw [hw7b_9, hw7b_10, hw7b_12]; exact hPstar.ne')
        (by rw [hLw7b]; exact hL.ne'),
      inv_st7b_st7b w7a (by rw [hLw7a]; exact hL.ne'),
      inv_st7a_st7a w6 (by rw [hLw6]; exact hL.ne'),
      inv_st6_st6 w5c
        (by rw [ht5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hI.ne')
        (by rw [ht5.1, h5_ge8 9 (by decide), h5_ge8 10 (by decide), h5_ge8 11 (by decide), h5_ge8 12 (by decide)]; exact hE1.ne')
        (by rw [ht5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hD4.ne')
        (by rw [ht5.1, h5_ge8 9 (by decide), h5_ge8 10 (by decide), h5_ge8 12 (by decide)]; exact hPstar.ne'),
      inv_st5_st5 w4d
        (by rw [h4_5, h4_6, h4_7]; exact hZ.ne')
        (by rw [h4_6, h4_7, ht4.2.2.2.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hD7_ne)
        (by rw [h4_7, ht4.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hD8_ne)
        (by rw [h4_6, h4_7, ht4.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact div_ne_zero hA0B_ne hD7_ne)
        (by rw [h4_7, ht4.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.1, ht4.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact div_ne_zero hC.ne' hD8_ne)
        (by rw [ht4.2.2.2.2.2.2.2.2.1]; exact hA0.ne')
        (by rw [ht4.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hj2_ne),
      inv_st4d_st4d, inv_st4c_st4c, inv_st4b_st4b,
      inv_st4K_st4K w4pm hw4pm_57,
      inv_st4perm_st4perm, inv_st4s_st4s,
      inv_st4t_st4t w4p hU_w4p,
      inv_st4p_st4p, inv_st3_st3,
      inv_st2_st2 i hv, inv_st1_st1 i hv]

theorem normalCoordMap_injOn (i : Fin 3) : InjOn (normalCoordMap i) (sectorGoodDomain13 i) :=
  fun v₁ hv₁ v₂ hv₂ heq => by
    have := congrArg (normalCoordInv i) heq
    rwa [normalCoordInv_leftInv i hv₁, normalCoordInv_leftInv i hv₂] at this

end P837Formal.NormalFormIntegral
