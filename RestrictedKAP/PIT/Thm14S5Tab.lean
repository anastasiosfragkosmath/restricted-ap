module

public import RestrictedKAP.PIT.Thm14S5Shift1
public import RestrictedKAP.PIT.RanThree2Stage

/-!
# (S5) at arity four: the table-level shift (item 2 of §8 of `Thm14S5.lean`)

The averaging of §2 of `Thm14S5.lean` ("Averaging", recursion (H)), for a table of rows.

* `Tab5 T Cok Tok 𝒰 X₀ R`: a table of rows (§1 of `Thm14S5.lean`): for the labels `h` with
  `has h`, coefficients `c h`, `θ h` (satisfying the membership predicates `Cok`, `Tok`: for the
  fixed list `Φ` these are `CoefIn Φ` and `Tern4.In Φ.𝒯1 …`; they are predicates because a shift
  of type 1 enlarges the ternary space of the shifted slot), an error `E h` which is a sum of
  `k2 h`, `k3 h`, `k4 h` binary-binary products, boxes `N h`, `K h` with (ROW) = `Holds` on the
  fixed box `X₀`, and the cap `R` of the kernel boxes.  `Tab5.cost h = cd(X₀, N_h) + m_h`.
* `OneShift`: **the shape of a one-label shift lemma** (`shift3_slot1`, `shift2_slot1`,
  `shift1_slot1`, and their versions at the slots `2, 3, 4`), as a proposition with parameters:
  the families, the membership predicates before and after, the two fixed boxes, the condition
  `Anc` on the row of the anchor, the new kernel box `Kop K_h K_a K_b`, the gap `g(K_h, K_b)`,
  and the constants `C_R`, `A` (products per cut and per unit of `n`), `γ` (codimension per unit
  of `n`).  `oneShift3_slot1`, `oneShift2_slot1`, `oneShift1_slot1`: the three proved lemmas at
  the slot `1` have this shape.
* `Tab5.shift`: **the deterministic part**: from `OneShift`, the table, the anchor: the shifted
  table (cap `3R`, kernel boxes `Kop`), satisfying the numerical specification `ShiftSpec5`.
* `train_slot` (= `train_tuple` of `RanThree2Stage.lean` in a slot), `exists_anchor` (reused
  unchanged), and `Tab5.shift_mean`: **the quantitative part, (H)**: a training tuple and an
  anchor in `𝒦` such that every table satisfying the specification on a fixed box whose shifted
  slot is `(X₀)_i ⊓ ⨅_k (K_{t_k})_i` has
  `∑ r' ≤ 3 (2 + B C_R) ∑ r + |𝒦| (β R + B C_R (cd(Y, X₀) + 12 R)/L)`, `B = 3A + 2γ`
  (`B = 8, 7, 5` for the types 3, 2, 1; the constant `3 (4 + 10 C_R)` of §2 is an upper bound).
  The slot is a projection `π : Box4 → Submodule`; `Tab5.shift_mean1`, …, `4` are the four slots.
* `Tab5.shift_stage`: the two parts together.
* The fixed boxes: `trainBox1..4` (type 1: the training kernels in the slot `i`),
  `shiftBox1..4` (types 2, 3: moreover the kernel box of the anchor in the other slots), with
  `cd(Y, X₀') ≤ cd(Y, X₀) + n R`, resp. `+ (n + 3) R` (`n = ⌈1/β⌉ + 1` training labels).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section LA

variable {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The codimension of the triangle space `N_h ⊓ N_a ⊓ N_b ⊓ X ⊓ (K_h ⊓ K_a ⊓ K_b)` in `Y`. -/
theorem cdim_tri7 (Y X Nh Na Nb Kh Ka Kb : Submodule F E) :
    cdim Y (Nh ⊓ Na ⊓ Nb ⊓ X ⊓ (Kh ⊓ Ka ⊓ Kb)) ≤
      cdim Y X + cdim X Nh + cdim X Na + cdim X Nb + cdim X Kh + cdim X Ka + cdim X Kb := by
  have h0 : Nh ⊓ Na ⊓ Nb ⊓ (Kh ⊓ Ka ⊓ Kb) ⊓ X ≤ Nh ⊓ Na ⊓ Nb ⊓ X ⊓ (Kh ⊓ Ka ⊓ Kb) :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (inf_le_left.trans inf_le_right)
  have h1 := cdim_anti Y h0
  have h2 := cdim_chain Y X (Nh ⊓ Na ⊓ Nb ⊓ (Kh ⊓ Ka ⊓ Kb))
  have h3 := cdim_inf_le X (Nh ⊓ Na ⊓ Nb) (Kh ⊓ Ka ⊓ Kb)
  have h4 := cdim_inf_le X (Nh ⊓ Na) Nb
  have h5 := cdim_inf_le X Nh Na
  have h6 := cdim_inf_le X (Kh ⊓ Ka) Kb
  have h7 := cdim_inf_le X Kh Ka
  omega

/-- The cap of the new kernel boxes: `R' = 3R`. -/
theorem cdim_cap3 {X' X A B C D : Submodule F E} (hX : X' ≤ X) (hD : A ⊓ B ⊓ C ≤ D) {R : ℕ}
    (ha : cdim X A ≤ R) (hb : cdim X B ≤ R) (hc : cdim X C ≤ R) : cdim X' D ≤ 3 * R := by
  have h1 := cdim_anti X' hD
  have h2 := cdim_mono_left hX (A ⊓ B ⊓ C)
  have h3 := cdim_inf_le X (A ⊓ B) C
  have h4 := cdim_inf_le X A B
  omega

/-- A cut by `V` costs `cdim X V`. -/
theorem cdim_cut_le (Y X V : Submodule F E) : cdim Y (X ⊓ V) ≤ cdim Y X + cdim X V := by
  rw [inf_comm]
  exact cdim_chain Y X V

/-- `cdim_iInf_le` of `RanThree2Abs.lean`, without the finiteness of the field. -/
theorem cdim_iInf_le' (V : Submodule F E) {n : ℕ} (f : Fin n → Submodule F E) :
    cdim V (⨅ k, f k) ≤ ∑ k, cdim V (f k) := by
  classical
  have key : ∀ s : Finset (Fin n), cdim V (s.inf f) ≤ ∑ k ∈ s, cdim V (f k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [cdim_top]
    | insert a s ha ih =>
      rw [Finset.inf_insert, Finset.sum_insert ha]
      exact (cdim_inf_le V _ _).trans (Nat.add_le_add_left ih _)
  have := key Finset.univ
  rwa [Finset.inf_univ_eq_iInf] at this

/-- A cut by `n` kernels of codimension `≤ R` costs `n R`. -/
theorem cdim_train_le (Y X : Submodule F E) {n : ℕ} (f : Fin n → Submodule F E) (R : ℕ)
    (hf : ∀ k, cdim X (f k) ≤ R) : cdim Y (X ⊓ ⨅ k, f k) ≤ cdim Y X + n * R := by
  have h1 := cdim_cut_le Y X (⨅ k, f k)
  have h2 := cdim_iInf_le' X f
  have h3 : ∑ k, cdim X (f k) ≤ ∑ _k : Fin n, R := Finset.sum_le_sum fun k _ => hf k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  omega

end LA

section Tab

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {Λ : Type} [AddCommGroup Λ]

/-- The cap of a kernel box: every slot of `K` has codimension `≤ R` in the slot of `X`. -/
def Cap (X K : Box4 F X1 X2 X3 X4) (R : ℕ) : Prop :=
  cdim X.s1 K.s1 ≤ R ∧ cdim X.s2 K.s2 ≤ R ∧ cdim X.s3 K.s3 ≤ R ∧ cdim X.s4 K.s4 ≤ R

/-- `cd(Y, N ⊓ K) ≤ cd(Y, X₀) + cd(X₀, N_h) + cd(X₀, N_a) + cd(X₀, N_b) + 12 R` for the triangle
boxes `N = N_h ⊓ N_a ⊓ N_b ⊓ X₀`, `K = K_h ⊓ K_a ⊓ K_b` (§2, "cost of a shift"). -/
theorem cd4_tri_le (Y X₀ Nh Na Nb Kh Ka Kb : Box4 F X1 X2 X3 X4) {R : ℕ} (hh : Cap X₀ Kh R)
    (ha : Cap X₀ Ka R) (hb : Cap X₀ Kb R) :
    cd4 Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb)) ≤
      cd4 Y X₀ + cd4 X₀ Nh + cd4 X₀ Na + cd4 X₀ Nb + 12 * R := by
  have t1 := cdim_tri7 Y.s1 X₀.s1 Nh.s1 Na.s1 Nb.s1 Kh.s1 Ka.s1 Kb.s1
  have t2 := cdim_tri7 Y.s2 X₀.s2 Nh.s2 Na.s2 Nb.s2 Kh.s2 Ka.s2 Kb.s2
  have t3 := cdim_tri7 Y.s3 X₀.s3 Nh.s3 Na.s3 Nb.s3 Kh.s3 Ka.s3 Kb.s3
  have t4 := cdim_tri7 Y.s4 X₀.s4 Nh.s4 Na.s4 Nb.s4 Kh.s4 Ka.s4 Kb.s4
  obtain ⟨a1, a2, a3, a4⟩ := hh
  obtain ⟨b1, b2, b3, b4⟩ := ha
  obtain ⟨c1, c2, c3, c4⟩ := hb
  show cdim Y.s1 (Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1 ⊓ (Kh.s1 ⊓ Ka.s1 ⊓ Kb.s1)) +
      cdim Y.s2 (Nh.s2 ⊓ Na.s2 ⊓ Nb.s2 ⊓ X₀.s2 ⊓ (Kh.s2 ⊓ Ka.s2 ⊓ Kb.s2)) +
      cdim Y.s3 (Nh.s3 ⊓ Na.s3 ⊓ Nb.s3 ⊓ X₀.s3 ⊓ (Kh.s3 ⊓ Ka.s3 ⊓ Kb.s3)) +
      cdim Y.s4 (Nh.s4 ⊓ Na.s4 ⊓ Nb.s4 ⊓ X₀.s4 ⊓ (Kh.s4 ⊓ Ka.s4 ⊓ Kb.s4)) ≤
    (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 + cdim Y.s4 X₀.s4) +
      (cdim X₀.s1 Nh.s1 + cdim X₀.s2 Nh.s2 + cdim X₀.s3 Nh.s3 + cdim X₀.s4 Nh.s4) +
      (cdim X₀.s1 Na.s1 + cdim X₀.s2 Na.s2 + cdim X₀.s3 Na.s3 + cdim X₀.s4 Na.s4) +
      (cdim X₀.s1 Nb.s1 + cdim X₀.s2 Nb.s2 + cdim X₀.s3 Nb.s3 + cdim X₀.s4 Nb.s4) + 12 * R
  omega

/-- The cap of the new kernel boxes is `3R` (for `K_h ⊓ K_b` and for `K_h ⊓ K_a ⊓ K_b`). -/
theorem Cap.three {X₀ X₀' Kh Ka Kb K' : Box4 F X1 X2 X3 X4} {R : ℕ} (hX : X₀'.le X₀)
    (hK : (binf (binf Kh Ka) Kb).le K') (hh : Cap X₀ Kh R) (ha : Cap X₀ Ka R)
    (hb : Cap X₀ Kb R) : Cap X₀' K' (3 * R) :=
  ⟨cdim_cap3 hX.1 hK.1 hh.1 ha.1 hb.1, cdim_cap3 hX.2.1 hK.2.1 hh.2.1 ha.2.1 hb.2.1,
    cdim_cap3 hX.2.2.1 hK.2.2.1 hh.2.2.1 ha.2.2.1 hb.2.2.1,
    cdim_cap3 hX.2.2.2 hK.2.2.2 hh.2.2.2 ha.2.2.2 hb.2.2.2⟩

/-- **A table of rows** (§1 of `Thm14S5.lean`).  `Cok`, `Tok` are the membership conditions of
the coefficients (`CoefIn Φ` and `Tern4.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4` for a fixed list `Φ`). -/
structure Tab5 (T : Λ → Ten F X1 X2 X3 X4) (Cok : Coef4 F X1 X2 X3 X4 → Prop)
    (Tok : Tern4 F X1 X2 X3 X4 → Prop) (𝒰 : Prop → Prop → Prop → Prop → Prop)
    (X₀ : Box4 F X1 X2 X3 X4) (R : ℕ) where
  has : Λ → Prop
  c : Λ → Coef4 F X1 X2 X3 X4
  θ : Λ → Tern4 F X1 X2 X3 X4
  E : Λ → X1 → X2 → X3 → X4 → F
  N : Λ → Box4 F X1 X2 X3 X4
  K : Λ → Box4 F X1 X2 X3 X4
  k2 : Λ → ℕ
  k3 : Λ → ℕ
  k4 : Λ → ℕ
  hc : ∀ h, has h → Cok (c h)
  hθ : ∀ h, has h → Tok (θ h)
  hE : ∀ h, has h → BB (E h) (k2 h) (k3 h) (k4 h)
  row : ∀ h, has h → Holds (T h) (c h) (θ h) (E h) (N h) (K h) X₀ 𝒰
  hK : ∀ h, has h → Cap X₀ (K h) R

/-- The cost of a row: `r(h) = cd(X₀, N_h) + m_h`. -/
def Tab5.cost {T : Λ → Ten F X1 X2 X3 X4} {Cok : Coef4 F X1 X2 X3 X4 → Prop}
    {Tok : Tern4 F X1 X2 X3 X4 → Prop} {𝒰 : Prop → Prop → Prop → Prop → Prop}
    {X₀ : Box4 F X1 X2 X3 X4} {R : ℕ} (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R) (h : Λ) : ℕ :=
  cd4 X₀ (𝔗.N h) + (𝔗.k2 h + 𝔗.k3 h + 𝔗.k4 h)

/-- **The shape of a one-label shift lemma** (`shift3_slot1`, `shift2_slot1`, `shift1_slot1` and
their versions at the other slots).  `L`, `Y`: the threshold and the box of the fixed list;
`𝒰`, `𝒰'`: the families before and after; `Cok`, `Tok`, `Cok'`, `Tok'`: the membership conditions
of the coefficients before and after; `X₀`, `X₀'`: the fixed boxes; `Anc`: the condition on the
row of the anchor (types 2, 3: the slots `≠ i` of `X₀'` lie in `K_a`; type 1: the anchor
expansion `anchor_row`); `Kop`: the new kernel box; `gap`: the cost `g(K_h, K_b)` of the splitting
of the shifted slot; `CR`: the constant of Lemma R; the new error has
`2 m_h + m_a + m_b + A n` products on each cut and the new free box has codimension
`≤ 2 (cd N_h + cd N_a + cd N_b + γ n) + g`. -/
def OneShift (L : ℕ) (Y : Box4 F X1 X2 X3 X4) (𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop)
    (Cok : Coef4 F X1 X2 X3 X4 → Prop) (Tok : Tern4 F X1 X2 X3 X4 → Prop)
    (Cok' : Coef4 F X1 X2 X3 X4 → Prop) (Tok' : Tern4 F X1 X2 X3 X4 → Prop)
    (X₀ X₀' : Box4 F X1 X2 X3 X4)
    (Anc : Ten F X1 X2 X3 X4 → Coef4 F X1 X2 X3 X4 → Tern4 F X1 X2 X3 X4 →
      (X1 → X2 → X3 → X4 → F) → Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → Prop)
    (Kop : Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4)
    (gap : Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → ℕ) (CR A γ : ℕ) : Prop :=
  ∀ (Th Ta Tb : Ten F X1 X2 X3 X4), Tb = Th + Ta →
  ∀ (ch ca cb : Coef4 F X1 X2 X3 X4) (θh θa θb : Tern4 F X1 X2 X3 X4),
    Cok ch → Cok ca → Cok cb → Tok θh → Tok θa → Tok θb →
  ∀ (Eh Ea Eb : X1 → X2 → X3 → X4 → F) (kh2 kh3 kh4 ka2 ka3 ka4 kb2 kb3 kb4 : ℕ),
    BB Eh kh2 kh3 kh4 → BB Ea ka2 ka3 ka4 → BB Eb kb2 kb3 kb4 →
  ∀ (Nh Na Nb Kh Ka Kb : Box4 F X1 X2 X3 X4),
    Holds Th ch θh Eh Nh Kh X₀ 𝒰 → Holds Ta ca θa Ea Na Ka X₀ 𝒰 →
    Holds Tb cb θb Eb Nb Kb X₀ 𝒰 → Anc Ta ca θa Ea Na Ka →
    ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (c' : Coef4 F X1 X2 X3 X4)
      (θ' : Tern4 F X1 X2 X3 X4) (E' : X1 → X2 → X3 → X4 → F),
      Cok' c' ∧ Tok' θ' ∧ Holds Th c' θ' E' N' (Kop Kh Ka Kb) X₀' 𝒰' ∧
      BB E' (2 * kh2 + ka2 + kb2 + A * n) (2 * kh3 + ka3 + kb3 + A * n)
        (2 * kh4 + ka4 + kb4 + A * n) ∧
      L * n ≤ CR * (L * ((kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4)) +
        cd4 Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))) ∧
      cd4 X₀' N' ≤ 2 * (cd4 X₀ Nh + cd4 X₀ Na + cd4 X₀ Nb + γ * n) + gap Kh Kb

/-- The cost of the splitting of the slot `π` inside the fixed box `X'`:
`g(K_h, K_b) = cdim V ((K_h ⊓ V) ⊔ (K_b ⊓ V))`, `V = π X'`. -/
def slotGap {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (π : Box4 F X1 X2 X3 X4 → Submodule F E) (X' Kh Kb : Box4 F X1 X2 X3 X4) : ℕ :=
  cdim (π X') ((π Kh ⊓ π X') ⊔ (π Kb ⊓ π X'))

/-- **The specification of the table after a shift** with the anchor `a` (the numerical content
of `OneShift` for the rows of the tables). -/
def ShiftSpec5 {T : Λ → Ten F X1 X2 X3 X4} {Cok Cok' : Coef4 F X1 X2 X3 X4 → Prop}
    {Tok Tok' : Tern4 F X1 X2 X3 X4 → Prop} {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop}
    {X₀ X₀' : Box4 F X1 X2 X3 X4} {R R' : ℕ} (L : ℕ) (Y : Box4 F X1 X2 X3 X4)
    (gap : Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → ℕ) (CR A γ : ℕ) (a : Λ)
    (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R) (𝔗' : Tab5 T Cok' Tok' 𝒰' X₀' R') : Prop :=
  (∀ h, 𝔗'.has h ↔ (𝔗.has h ∧ 𝔗.has a ∧ 𝔗.has (h + a))) ∧
    ∀ h, 𝔗.has h → 𝔗.has a → 𝔗.has (h + a) → ∃ n : ℕ,
      𝔗'.k2 h ≤ 2 * 𝔗.k2 h + 𝔗.k2 a + 𝔗.k2 (h + a) + A * n ∧
      𝔗'.k3 h ≤ 2 * 𝔗.k3 h + 𝔗.k3 a + 𝔗.k3 (h + a) + A * n ∧
      𝔗'.k4 h ≤ 2 * 𝔗.k4 h + 𝔗.k4 a + 𝔗.k4 (h + a) + A * n ∧
      L * n ≤ CR * (L * ((𝔗.k2 h + 𝔗.k2 a + 𝔗.k2 (h + a)) + (𝔗.k3 h + 𝔗.k3 a + 𝔗.k3 (h + a)) +
          (𝔗.k4 h + 𝔗.k4 a + 𝔗.k4 (h + a))) +
        cd4 Y (binf (binf (binf (binf (𝔗.N h) (𝔗.N a)) (𝔗.N (h + a))) X₀)
          (binf (binf (𝔗.K h) (𝔗.K a)) (𝔗.K (h + a))))) ∧
      cd4 X₀' (𝔗'.N h) ≤ 2 * (cd4 X₀ (𝔗.N h) + cd4 X₀ (𝔗.N a) + cd4 X₀ (𝔗.N (h + a)) + γ * n) +
        gap (𝔗.K h) (𝔗.K (h + a))

/-- **The table-level shift, deterministic part**: from a one-label shift lemma (`OneShift`), a
table and an anchor `a` whose row satisfies the anchor condition: the shifted table on `X₀'`,
with the kernel boxes `Kop K_h K_a K_{h+a}`, the cap `3R`, and the specification `ShiftSpec5`.
The new table has a row for `h` iff the old one has rows for `h`, `a`, `h + a`. -/
theorem Tab5.shift {T : Λ → Ten F X1 X2 X3 X4} (hT : ∀ h a, T (h + a) = T h + T a)
    {L : ℕ} {Y : Box4 F X1 X2 X3 X4} {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop}
    {Cok Cok' : Coef4 F X1 X2 X3 X4 → Prop} {Tok Tok' : Tern4 F X1 X2 X3 X4 → Prop}
    {X₀ X₀' : Box4 F X1 X2 X3 X4}
    {Anc : Ten F X1 X2 X3 X4 → Coef4 F X1 X2 X3 X4 → Tern4 F X1 X2 X3 X4 →
      (X1 → X2 → X3 → X4 → F) → Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → Prop}
    {Kop : Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4}
    {gap : Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → ℕ} {CR A γ : ℕ}
    (hs : OneShift L Y 𝒰 𝒰' Cok Tok Cok' Tok' X₀ X₀' Anc Kop gap CR A γ)
    (hKop : ∀ Kh Ka Kb, (binf (binf Kh Ka) Kb).le (Kop Kh Ka Kb)) (hX₀' : X₀'.le X₀) {R : ℕ}
    (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R) (a : Λ)
    (hanc : 𝔗.has a → Anc (T a) (𝔗.c a) (𝔗.θ a) (𝔗.E a) (𝔗.N a) (𝔗.K a)) :
    ∃ 𝔗' : Tab5 T Cok' Tok' 𝒰' X₀' (3 * R),
      (∀ h, 𝔗'.K h = Kop (𝔗.K h) (𝔗.K a) (𝔗.K (h + a))) ∧
        ShiftSpec5 L Y gap CR A γ a 𝔗 𝔗' := by
  classical
  haveI : Nonempty (Box4 F X1 X2 X3 X4) := ⟨⟨⊤, ⊤, ⊤, ⊤⟩⟩
  haveI : Nonempty (Coef4 F X1 X2 X3 X4) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
  haveI : Nonempty (Tern4 F X1 X2 X3 X4) := ⟨⟨0, 0, 0, 0⟩⟩
  have key : ∀ h, 𝔗.has h ∧ 𝔗.has a ∧ 𝔗.has (h + a) →
      ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (c' : Coef4 F X1 X2 X3 X4)
        (θ' : Tern4 F X1 X2 X3 X4) (E' : X1 → X2 → X3 → X4 → F),
        Cok' c' ∧ Tok' θ' ∧
        Holds (T h) c' θ' E' N' (Kop (𝔗.K h) (𝔗.K a) (𝔗.K (h + a))) X₀' 𝒰' ∧
        BB E' (2 * 𝔗.k2 h + 𝔗.k2 a + 𝔗.k2 (h + a) + A * n)
          (2 * 𝔗.k3 h + 𝔗.k3 a + 𝔗.k3 (h + a) + A * n)
          (2 * 𝔗.k4 h + 𝔗.k4 a + 𝔗.k4 (h + a) + A * n) ∧
        L * n ≤ CR * (L * ((𝔗.k2 h + 𝔗.k2 a + 𝔗.k2 (h + a)) +
            (𝔗.k3 h + 𝔗.k3 a + 𝔗.k3 (h + a)) + (𝔗.k4 h + 𝔗.k4 a + 𝔗.k4 (h + a))) +
          cd4 Y (binf (binf (binf (binf (𝔗.N h) (𝔗.N a)) (𝔗.N (h + a))) X₀)
            (binf (binf (𝔗.K h) (𝔗.K a)) (𝔗.K (h + a))))) ∧
        cd4 X₀' N' ≤ 2 * (cd4 X₀ (𝔗.N h) + cd4 X₀ (𝔗.N a) + cd4 X₀ (𝔗.N (h + a)) + γ * n) +
          gap (𝔗.K h) (𝔗.K (h + a)) := by
    rintro h ⟨hh, ha, hb⟩
    exact hs (T h) (T a) (T (h + a)) (hT h a) (𝔗.c h) (𝔗.c a) (𝔗.c (h + a)) (𝔗.θ h) (𝔗.θ a)
      (𝔗.θ (h + a)) (𝔗.hc h hh) (𝔗.hc a ha) (𝔗.hc _ hb) (𝔗.hθ h hh) (𝔗.hθ a ha) (𝔗.hθ _ hb)
      (𝔗.E h) (𝔗.E a) (𝔗.E (h + a)) _ _ _ _ _ _ _ _ _ (𝔗.hE h hh) (𝔗.hE a ha) (𝔗.hE _ hb)
      (𝔗.N h) (𝔗.N a) (𝔗.N (h + a)) (𝔗.K h) (𝔗.K a) (𝔗.K (h + a)) (𝔗.row h hh) (𝔗.row a ha)
      (𝔗.row _ hb) (hanc ha)
  choose! nf Nf cf θf Ef h1 h2 h3 h4 h5 h6 using key
  refine ⟨{ has := fun h => 𝔗.has h ∧ 𝔗.has a ∧ 𝔗.has (h + a)
            c := cf
            θ := θf
            E := Ef
            N := Nf
            K := fun h => Kop (𝔗.K h) (𝔗.K a) (𝔗.K (h + a))
            k2 := fun h => 2 * 𝔗.k2 h + 𝔗.k2 a + 𝔗.k2 (h + a) + A * nf h
            k3 := fun h => 2 * 𝔗.k3 h + 𝔗.k3 a + 𝔗.k3 (h + a) + A * nf h
            k4 := fun h => 2 * 𝔗.k4 h + 𝔗.k4 a + 𝔗.k4 (h + a) + A * nf h
            hc := h1
            hθ := h2
            hE := h4
            row := h3
            hK := fun h hh => Cap.three hX₀' (hKop _ _ _) (𝔗.hK h hh.1) (𝔗.hK a hh.2.1)
              (𝔗.hK _ hh.2.2) }, fun h => rfl, fun h => Iff.rfl, fun h hh ha hb => ?_⟩
  exact ⟨nf h, le_rfl, le_rfl, le_rfl, h5 h ⟨hh, ha, hb⟩, h6 h ⟨hh, ha, hb⟩⟩

/-! ### Training tuple, anchor, and the mean recursion (H) -/

/-- **The training tuple in a slot** (`train_tuple` of `RanThree2Stage.lean` for the kernels
`π (K h)` of a table): `⌈1/β⌉ + 1` labels `t k ∈ 𝒦` with
`∑_{h, h'} g(h, h') ≤ β R |𝒦|²` for `V₀ = π X₀ ⊓ ⨅ k, π (K (t k))`. -/
theorem train_slot [Module F Λ] {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (π : Box4 F X1 X2 X3 X4 → Submodule F E) (X₀ : Box4 F X1 X2 X3 X4)
    (K : Λ → Box4 F X1 X2 X3 X4) (𝒦 : Submodule F Λ) [Fintype 𝒦] (R : ℕ)
    (hR : ∀ h ∈ 𝒦, cdim (π X₀) (π (K h)) ≤ R) (β : ℝ) (hβ : 0 < β) :
    ∃ t : Fin (⌈1 / β⌉₊ + 1) → Λ, (∀ k, t k ∈ 𝒦) ∧
      ∑ h : 𝒦, ∑ h' : 𝒦, (cdim (π X₀ ⊓ ⨅ k, π (K (t k)))
        ((π (K h) ⊓ (π X₀ ⊓ ⨅ k, π (K (t k)))) ⊔ (π (K h') ⊓ (π X₀ ⊓ ⨅ k, π (K (t k))))) : ℝ) ≤
        β * R * (Fintype.card 𝒦 : ℝ) ^ 2 :=
  train_tuple 𝒦 (fun h => π (K h)) (π X₀) R hR β hβ

/-- The numerical core of (H) for one label: from the bounds of the specification,
`r' ≤ (2 + B C_R)(r_h + r_a + r_b) + g + B C_R (c₀ + 12R)/L`, `B = 3A + 2γ`. -/
theorem shift_num {L CR A γ n m' cN' mh ma mb cNh cNa cNb g cdY c₀ R : ℕ} (hL : 1 ≤ L)
    (hm : m' ≤ 2 * mh + ma + mb + 3 * (A * n))
    (hN : cN' ≤ 2 * (cNh + cNa + cNb + γ * n) + g)
    (hn : L * n ≤ CR * (L * (mh + ma + mb) + cdY))
    (hY : cdY ≤ c₀ + cNh + cNa + cNb + 12 * R) :
    ((cN' + m' : ℕ) : ℝ) ≤ (2 + (3 * (A : ℝ) + 2 * γ) * CR) *
        (((cNh + mh : ℕ) : ℝ) + ((cNa + ma : ℕ) : ℝ) + ((cNb + mb : ℕ) : ℝ)) + g +
      (3 * (A : ℝ) + 2 * γ) * CR * (((c₀ : ℝ) + 12 * R) / L) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set D : ℝ := ((c₀ : ℝ) + 12 * R) / L with hD
  have hDL : (L : ℝ) * D = (c₀ : ℝ) + 12 * R := by
    rw [hD]; field_simp
  set S : ℝ := ((cNh + mh : ℕ) : ℝ) + ((cNa + ma : ℕ) : ℝ) + ((cNb + mb : ℕ) : ℝ) with hS
  have hSe : S = (cNh : ℝ) + cNa + cNb + (mh + ma + mb) := by
    rw [hS]; push_cast; ring
  have hm' : (m' : ℝ) ≤ 2 * mh + ma + mb + 3 * (A * n) := by exact_mod_cast hm
  have hN' : (cN' : ℝ) ≤ 2 * (cNh + cNa + cNb + γ * n) + g := by exact_mod_cast hN
  have hn' : (L : ℝ) * n ≤ CR * (L * (mh + ma + mb) + cdY) := by exact_mod_cast hn
  have hY' : (cdY : ℝ) ≤ c₀ + cNh + cNa + cNb + 12 * R := by exact_mod_cast hY
  have c1 : (0 : ℝ) ≤ (cNh : ℝ) + cNa + cNb := by positivity
  have c2 : (cNh : ℝ) + cNa + cNb ≤ L * ((cNh : ℝ) + cNa + cNb) := by nlinarith
  have s1 : (L : ℝ) * (mh + ma + mb) + cdY ≤ L * S + L * D := by
    rw [hDL, hSe]
    have : (L : ℝ) * ((cNh : ℝ) + cNa + cNb + (mh + ma + mb)) =
        L * ((cNh : ℝ) + cNa + cNb) + L * (mh + ma + mb) := by ring
    rw [this]
    linarith
  have s2 : (L : ℝ) * n ≤ L * (CR * S + CR * D) := by
    have := mul_le_mul_of_nonneg_left s1 (Nat.cast_nonneg CR : (0 : ℝ) ≤ CR)
    calc (L : ℝ) * n ≤ CR * (L * (mh + ma + mb) + cdY) := hn'
      _ ≤ CR * (L * S + L * D) := this
      _ = L * (CR * S + CR * D) := by ring
  have s3 : (n : ℝ) ≤ CR * S + CR * D := le_of_mul_le_mul_left s2 hLpos
  have hB : (0 : ℝ) ≤ 3 * (A : ℝ) + 2 * γ := by positivity
  have s4 := mul_le_mul_of_nonneg_left s3 hB
  have hmh : (0 : ℝ) ≤ ma := Nat.cast_nonneg _
  have hmb : (0 : ℝ) ≤ mb := Nat.cast_nonneg _
  have e1 : ((cN' + m' : ℕ) : ℝ) ≤ 2 * S + (3 * (A : ℝ) + 2 * γ) * n + g := by
    rw [hSe]; push_cast
    nlinarith
  calc ((cN' + m' : ℕ) : ℝ) ≤ 2 * S + (3 * (A : ℝ) + 2 * γ) * n + g := e1
    _ ≤ 2 * S + (3 * (A : ℝ) + 2 * γ) * (CR * S + CR * D) + g := by linarith
    _ = _ := by ring

/-- **The table-level shift, quantitative part: the mean recursion (H) of §2.**  `π` is the
shifted slot.  There are a training tuple `t` of `⌈1/β⌉ + 1` labels of `𝒦` and an anchor `a ∈ 𝒦`
such that for every fixed box `X₀'` whose slot `π` is `π X₀ ⊓ ⨅ k, π (K (t k))` (the other slots
are arbitrary: they may be cut by the kernel box of the anchor) and every table `𝔗'` on `X₀'`
satisfying the specification of the shift with the anchor `a`,

  `∑ r' ≤ 3 (2 + B C_R) ∑ r + |𝒦| (β R + B C_R (cd(Y, X₀) + 12 R)/L)`,  `B = 3A + 2γ`. -/
theorem Tab5.shift_mean [Module F Λ] {E : Type} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (π : Box4 F X1 X2 X3 X4 → Submodule F E)
    {T : Λ → Ten F X1 X2 X3 X4} {Cok : Coef4 F X1 X2 X3 X4 → Prop}
    {Tok : Tern4 F X1 X2 X3 X4 → Prop} {𝒰 : Prop → Prop → Prop → Prop → Prop}
    {X₀ : Box4 F X1 X2 X3 X4} {R : ℕ} (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R)
    (Y : Box4 F X1 X2 X3 X4) {L : ℕ} (hL : 1 ≤ L) (CR A γ : ℕ)
    (𝒦 : Submodule F Λ) [Fintype 𝒦] (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h)
    (hπ : ∀ h ∈ 𝒦, cdim (π X₀) (π (𝔗.K h)) ≤ R) (β : ℝ) (hβ : 0 < β) :
    ∃ (t : Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧
      ∀ (X₀' : Box4 F X1 X2 X3 X4), π X₀' = π X₀ ⊓ ⨅ k, π (𝔗.K (t k)) →
      ∀ (Cok' : Coef4 F X1 X2 X3 X4 → Prop) (Tok' : Tern4 F X1 X2 X3 X4 → Prop)
        (𝒰' : Prop → Prop → Prop → Prop → Prop) (R' : ℕ) (𝔗' : Tab5 T Cok' Tok' 𝒰' X₀' R'),
        ShiftSpec5 L Y (slotGap π X₀') CR A γ a 𝔗 𝔗' →
        ∑ h : 𝒦, ((𝔗'.cost h : ℕ) : ℝ) ≤
          3 * (2 + (3 * (A : ℝ) + 2 * γ) * CR) * ∑ h : 𝒦, ((𝔗.cost h : ℕ) : ℝ) +
            Fintype.card 𝒦 * (β * R +
              (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L)) := by
  classical
  obtain ⟨t, ht, htsum⟩ := train_slot π X₀ 𝔗.K 𝒦 R hπ β hβ
  set V : Submodule F E := π X₀ ⊓ ⨅ k, π (𝔗.K (t k)) with hV
  set κ : ℝ := 2 + (3 * (A : ℝ) + 2 * γ) * CR with hκ
  obtain ⟨a, ha, hasum⟩ := exists_anchor 𝒦 (fun h => κ * ((𝔗.cost h : ℕ) : ℝ))
    (fun h h' => (cdim V ((π (𝔗.K h) ⊓ V) ⊔ (π (𝔗.K h') ⊓ V)) : ℝ)) (β * R) htsum
  refine ⟨t, a, ht, ha, fun X₀' hX₀' Cok' Tok' 𝒰' R' 𝔗' hspec => ?_⟩
  have hone : ∀ h : 𝒦, ((𝔗'.cost h : ℕ) : ℝ) ≤ κ * ((𝔗.cost h : ℕ) : ℝ) +
      (κ * ((𝔗.cost a : ℕ) : ℝ) + κ * ((𝔗.cost ((h : Λ) + a) : ℕ) : ℝ) +
        (cdim V ((π (𝔗.K h) ⊓ V) ⊔ (π (𝔗.K ((h : Λ) + a)) ⊓ V)) : ℝ)) +
      (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L) := by
    intro h
    have hh := h𝒦 h h.2
    have haa := h𝒦 a ha
    have hb := h𝒦 _ (𝒦.add_mem h.2 ha)
    obtain ⟨n, e2, e3, e4, eL, eN⟩ := hspec.2 h hh haa hb
    have eg : slotGap π X₀' (𝔗.K h) (𝔗.K ((h : Λ) + a)) =
        cdim V ((π (𝔗.K h) ⊓ V) ⊔ (π (𝔗.K ((h : Λ) + a)) ⊓ V)) := by
      unfold slotGap; rw [hX₀']
    rw [eg] at eN
    have hY := cd4_tri_le Y X₀ (𝔗.N h) (𝔗.N a) (𝔗.N ((h : Λ) + a)) (𝔗.K h) (𝔗.K a)
      (𝔗.K ((h : Λ) + a)) (𝔗.hK h hh) (𝔗.hK a haa) (𝔗.hK _ hb)
    have key := shift_num (A := A) (γ := γ) (CR := CR) (n := n)
      (m' := 𝔗'.k2 h + 𝔗'.k3 h + 𝔗'.k4 h) (cN' := cd4 X₀' (𝔗'.N h))
      (mh := 𝔗.k2 h + 𝔗.k3 h + 𝔗.k4 h) (ma := 𝔗.k2 a + 𝔗.k3 a + 𝔗.k4 a)
      (mb := 𝔗.k2 ((h : Λ) + a) + 𝔗.k3 ((h : Λ) + a) + 𝔗.k4 ((h : Λ) + a))
      (cNh := cd4 X₀ (𝔗.N h)) (cNa := cd4 X₀ (𝔗.N a)) (cNb := cd4 X₀ (𝔗.N ((h : Λ) + a)))
      (g := cdim V ((π (𝔗.K h) ⊓ V) ⊔ (π (𝔗.K ((h : Λ) + a)) ⊓ V))) (c₀ := cd4 Y X₀) (R := R)
      hL (by omega) eN
      (le_trans eL (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (by omega)) _)))
      (by omega)
    have hk : ((𝔗'.cost h : ℕ) : ℝ) ≤ κ * (((𝔗.cost h : ℕ) : ℝ) + ((𝔗.cost a : ℕ) : ℝ) +
        ((𝔗.cost ((h : Λ) + a) : ℕ) : ℝ)) +
        (cdim V ((π (𝔗.K h) ⊓ V) ⊔ (π (𝔗.K ((h : Λ) + a)) ⊓ V)) : ℝ) +
        (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L) := key
    linarith
  calc ∑ h : 𝒦, ((𝔗'.cost h : ℕ) : ℝ)
      ≤ ∑ h : 𝒦, (κ * ((𝔗.cost h : ℕ) : ℝ) +
          (κ * ((𝔗.cost a : ℕ) : ℝ) + κ * ((𝔗.cost ((h : Λ) + a) : ℕ) : ℝ) +
            (cdim V ((π (𝔗.K h) ⊓ V) ⊔ (π (𝔗.K ((h : Λ) + a)) ⊓ V)) : ℝ)) +
          (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L)) :=
        Finset.sum_le_sum fun h _ => hone h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum] at hasum
      linarith

/-- (H) at the slot `1`. -/
theorem Tab5.shift_mean1 [Module F Λ] {T : Λ → Ten F X1 X2 X3 X4}
    {Cok : Coef4 F X1 X2 X3 X4 → Prop} {Tok : Tern4 F X1 X2 X3 X4 → Prop}
    {𝒰 : Prop → Prop → Prop → Prop → Prop} {X₀ : Box4 F X1 X2 X3 X4} {R : ℕ}
    (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R) (Y : Box4 F X1 X2 X3 X4) {L : ℕ} (hL : 1 ≤ L) (CR A γ : ℕ)
    (𝒦 : Submodule F Λ) [Fintype 𝒦] (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) (β : ℝ) (hβ : 0 < β) :
    ∃ (t : Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧
      ∀ (X₀' : Box4 F X1 X2 X3 X4), X₀'.s1 = X₀.s1 ⊓ ⨅ k, (𝔗.K (t k)).s1 →
      ∀ (Cok' : Coef4 F X1 X2 X3 X4 → Prop) (Tok' : Tern4 F X1 X2 X3 X4 → Prop)
        (𝒰' : Prop → Prop → Prop → Prop → Prop) (R' : ℕ) (𝔗' : Tab5 T Cok' Tok' 𝒰' X₀' R'),
        ShiftSpec5 L Y (slotGap Box4.s1 X₀') CR A γ a 𝔗 𝔗' →
        ∑ h : 𝒦, ((𝔗'.cost h : ℕ) : ℝ) ≤
          3 * (2 + (3 * (A : ℝ) + 2 * γ) * CR) * ∑ h : 𝒦, ((𝔗.cost h : ℕ) : ℝ) +
            Fintype.card 𝒦 * (β * R +
              (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L)) :=
  Tab5.shift_mean Box4.s1 𝔗 Y hL CR A γ 𝒦 h𝒦 (fun h hh => (𝔗.hK h (h𝒦 h hh)).1) β hβ

/-- (H) at the slot `2`. -/
theorem Tab5.shift_mean2 [Module F Λ] {T : Λ → Ten F X1 X2 X3 X4}
    {Cok : Coef4 F X1 X2 X3 X4 → Prop} {Tok : Tern4 F X1 X2 X3 X4 → Prop}
    {𝒰 : Prop → Prop → Prop → Prop → Prop} {X₀ : Box4 F X1 X2 X3 X4} {R : ℕ}
    (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R) (Y : Box4 F X1 X2 X3 X4) {L : ℕ} (hL : 1 ≤ L) (CR A γ : ℕ)
    (𝒦 : Submodule F Λ) [Fintype 𝒦] (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) (β : ℝ) (hβ : 0 < β) :
    ∃ (t : Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧
      ∀ (X₀' : Box4 F X1 X2 X3 X4), X₀'.s2 = X₀.s2 ⊓ ⨅ k, (𝔗.K (t k)).s2 →
      ∀ (Cok' : Coef4 F X1 X2 X3 X4 → Prop) (Tok' : Tern4 F X1 X2 X3 X4 → Prop)
        (𝒰' : Prop → Prop → Prop → Prop → Prop) (R' : ℕ) (𝔗' : Tab5 T Cok' Tok' 𝒰' X₀' R'),
        ShiftSpec5 L Y (slotGap Box4.s2 X₀') CR A γ a 𝔗 𝔗' →
        ∑ h : 𝒦, ((𝔗'.cost h : ℕ) : ℝ) ≤
          3 * (2 + (3 * (A : ℝ) + 2 * γ) * CR) * ∑ h : 𝒦, ((𝔗.cost h : ℕ) : ℝ) +
            Fintype.card 𝒦 * (β * R +
              (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L)) :=
  Tab5.shift_mean Box4.s2 𝔗 Y hL CR A γ 𝒦 h𝒦 (fun h hh => (𝔗.hK h (h𝒦 h hh)).2.1) β hβ

/-- (H) at the slot `3`. -/
theorem Tab5.shift_mean3 [Module F Λ] {T : Λ → Ten F X1 X2 X3 X4}
    {Cok : Coef4 F X1 X2 X3 X4 → Prop} {Tok : Tern4 F X1 X2 X3 X4 → Prop}
    {𝒰 : Prop → Prop → Prop → Prop → Prop} {X₀ : Box4 F X1 X2 X3 X4} {R : ℕ}
    (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R) (Y : Box4 F X1 X2 X3 X4) {L : ℕ} (hL : 1 ≤ L) (CR A γ : ℕ)
    (𝒦 : Submodule F Λ) [Fintype 𝒦] (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) (β : ℝ) (hβ : 0 < β) :
    ∃ (t : Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧
      ∀ (X₀' : Box4 F X1 X2 X3 X4), X₀'.s3 = X₀.s3 ⊓ ⨅ k, (𝔗.K (t k)).s3 →
      ∀ (Cok' : Coef4 F X1 X2 X3 X4 → Prop) (Tok' : Tern4 F X1 X2 X3 X4 → Prop)
        (𝒰' : Prop → Prop → Prop → Prop → Prop) (R' : ℕ) (𝔗' : Tab5 T Cok' Tok' 𝒰' X₀' R'),
        ShiftSpec5 L Y (slotGap Box4.s3 X₀') CR A γ a 𝔗 𝔗' →
        ∑ h : 𝒦, ((𝔗'.cost h : ℕ) : ℝ) ≤
          3 * (2 + (3 * (A : ℝ) + 2 * γ) * CR) * ∑ h : 𝒦, ((𝔗.cost h : ℕ) : ℝ) +
            Fintype.card 𝒦 * (β * R +
              (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L)) :=
  Tab5.shift_mean Box4.s3 𝔗 Y hL CR A γ 𝒦 h𝒦 (fun h hh => (𝔗.hK h (h𝒦 h hh)).2.2.1) β hβ

/-- (H) at the slot `4`. -/
theorem Tab5.shift_mean4 [Module F Λ] {T : Λ → Ten F X1 X2 X3 X4}
    {Cok : Coef4 F X1 X2 X3 X4 → Prop} {Tok : Tern4 F X1 X2 X3 X4 → Prop}
    {𝒰 : Prop → Prop → Prop → Prop → Prop} {X₀ : Box4 F X1 X2 X3 X4} {R : ℕ}
    (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R) (Y : Box4 F X1 X2 X3 X4) {L : ℕ} (hL : 1 ≤ L) (CR A γ : ℕ)
    (𝒦 : Submodule F Λ) [Fintype 𝒦] (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) (β : ℝ) (hβ : 0 < β) :
    ∃ (t : Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧
      ∀ (X₀' : Box4 F X1 X2 X3 X4), X₀'.s4 = X₀.s4 ⊓ ⨅ k, (𝔗.K (t k)).s4 →
      ∀ (Cok' : Coef4 F X1 X2 X3 X4 → Prop) (Tok' : Tern4 F X1 X2 X3 X4 → Prop)
        (𝒰' : Prop → Prop → Prop → Prop → Prop) (R' : ℕ) (𝔗' : Tab5 T Cok' Tok' 𝒰' X₀' R'),
        ShiftSpec5 L Y (slotGap Box4.s4 X₀') CR A γ a 𝔗 𝔗' →
        ∑ h : 𝒦, ((𝔗'.cost h : ℕ) : ℝ) ≤
          3 * (2 + (3 * (A : ℝ) + 2 * γ) * CR) * ∑ h : 𝒦, ((𝔗.cost h : ℕ) : ℝ) +
            Fintype.card 𝒦 * (β * R +
              (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L)) :=
  Tab5.shift_mean Box4.s4 𝔗 Y hL CR A γ 𝒦 h𝒦 (fun h hh => (𝔗.hK h (h𝒦 h hh)).2.2.2) β hβ

/-- **The table-level shift: (H) of §2 of `Thm14S5.lean`.**  For a table `𝔗` with rows on `𝒦`
and a slot `π`: a training tuple and an anchor in `𝒦` such that, for every fixed box
`X₀' ≤ X₀` whose slot `π` is `π X₀ ⊓ ⨅ k, π (K (t k))` and every one-label shift lemma
(`OneShift`) from `X₀` to `X₀'` with the gap of the slot `π` whose anchor condition holds for the
row of `a`, there is a table on `X₀'` with rows on `𝒦`, the cap `R' = 3R`, the kernel boxes
`Kop K_h K_a K_{h+a}`, and

  `∑ r' ≤ 3 (2 + B C_R) ∑ r + |𝒦| (β R + B C_R (cd(Y, X₀) + 12 R)/L)`,  `B = 3A + 2γ`. -/
theorem Tab5.shift_stage [Module F Λ] {E : Type} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (π : Box4 F X1 X2 X3 X4 → Submodule F E)
    {T : Λ → Ten F X1 X2 X3 X4} (hT : ∀ h a, T (h + a) = T h + T a)
    {Cok : Coef4 F X1 X2 X3 X4 → Prop}
    {Tok : Tern4 F X1 X2 X3 X4 → Prop} {𝒰 : Prop → Prop → Prop → Prop → Prop}
    {X₀ : Box4 F X1 X2 X3 X4} {R : ℕ} (𝔗 : Tab5 T Cok Tok 𝒰 X₀ R)
    (Y : Box4 F X1 X2 X3 X4) {L : ℕ} (hL : 1 ≤ L) (CR A γ : ℕ)
    (𝒦 : Submodule F Λ) [Fintype 𝒦] (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h)
    (hπ : ∀ h ∈ 𝒦, cdim (π X₀) (π (𝔗.K h)) ≤ R) (β : ℝ) (hβ : 0 < β) :
    ∃ (t : Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧
      ∀ (X₀' : Box4 F X1 X2 X3 X4), X₀'.le X₀ → π X₀' = π X₀ ⊓ ⨅ k, π (𝔗.K (t k)) →
      ∀ (Cok' : Coef4 F X1 X2 X3 X4 → Prop) (Tok' : Tern4 F X1 X2 X3 X4 → Prop)
        (𝒰' : Prop → Prop → Prop → Prop → Prop)
        (Anc : Ten F X1 X2 X3 X4 → Coef4 F X1 X2 X3 X4 → Tern4 F X1 X2 X3 X4 →
          (X1 → X2 → X3 → X4 → F) → Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → Prop)
        (Kop : Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 → Box4 F X1 X2 X3 X4 →
          Box4 F X1 X2 X3 X4),
        OneShift L Y 𝒰 𝒰' Cok Tok Cok' Tok' X₀ X₀' Anc Kop (slotGap π X₀') CR A γ →
        (∀ Kh Ka Kb, (binf (binf Kh Ka) Kb).le (Kop Kh Ka Kb)) →
        Anc (T a) (𝔗.c a) (𝔗.θ a) (𝔗.E a) (𝔗.N a) (𝔗.K a) →
        ∃ 𝔗' : Tab5 T Cok' Tok' 𝒰' X₀' (3 * R), (∀ h ∈ 𝒦, 𝔗'.has h) ∧
          (∀ h, 𝔗'.K h = Kop (𝔗.K h) (𝔗.K a) (𝔗.K (h + a))) ∧
          ∑ h : 𝒦, ((𝔗'.cost h : ℕ) : ℝ) ≤
            3 * (2 + (3 * (A : ℝ) + 2 * γ) * CR) * ∑ h : 𝒦, ((𝔗.cost h : ℕ) : ℝ) +
              Fintype.card 𝒦 * (β * R +
                (3 * (A : ℝ) + 2 * γ) * CR * (((cd4 Y X₀ : ℝ) + 12 * R) / L)) := by
  obtain ⟨t, a, ht, ha, hmean⟩ := Tab5.shift_mean π 𝔗 Y hL CR A γ 𝒦 h𝒦 hπ β hβ
  refine ⟨t, a, ht, ha, fun X₀' hle hX₀' Cok' Tok' 𝒰' Anc Kop hs hKop hanc => ?_⟩
  obtain ⟨𝔗', hK', hspec⟩ := Tab5.shift hT hs hKop hle 𝔗 a (fun _ => hanc)
  exact ⟨𝔗', fun h hh => (hspec.1 h).2 ⟨h𝒦 h hh, h𝒦 a ha, h𝒦 _ (𝒦.add_mem hh ha)⟩, hK',
    hmean X₀' hX₀' Cok' Tok' 𝒰' _ 𝔗' hspec⟩

/-! ### The fixed boxes after a shift, and `cd(Y, X₀') ≤ cd(Y, X₀) + (⌈1/β⌉ + 4) R` -/

/-- The fixed box of a shift of type 1 at the slot `1`: `X₀` cut by the training kernels. -/
def trainBox1 (X₀ : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ) :
    Box4 F X1 X2 X3 X4 :=
  ⟨X₀.s1 ⊓ ⨅ k, (K (t k)).s1, X₀.s2, X₀.s3, X₀.s4⟩

/-- Slot `2`. -/
def trainBox2 (X₀ : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ) :
    Box4 F X1 X2 X3 X4 :=
  ⟨X₀.s1, X₀.s2 ⊓ ⨅ k, (K (t k)).s2, X₀.s3, X₀.s4⟩

/-- Slot `3`. -/
def trainBox3 (X₀ : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ) :
    Box4 F X1 X2 X3 X4 :=
  ⟨X₀.s1, X₀.s2, X₀.s3 ⊓ ⨅ k, (K (t k)).s3, X₀.s4⟩

/-- Slot `4`. -/
def trainBox4 (X₀ : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ) :
    Box4 F X1 X2 X3 X4 :=
  ⟨X₀.s1, X₀.s2, X₀.s3, X₀.s4 ⊓ ⨅ k, (K (t k)).s4⟩

/-- The fixed box of a shift of type 2 or 3 at the slot `1`: the training kernels in the slot
`1`, the kernel box of the anchor in the slots `2, 3, 4`. -/
def shiftBox1 (X₀ : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ)
    (a : Λ) : Box4 F X1 X2 X3 X4 :=
  ⟨X₀.s1 ⊓ ⨅ k, (K (t k)).s1, X₀.s2 ⊓ (K a).s2, X₀.s3 ⊓ (K a).s3, X₀.s4 ⊓ (K a).s4⟩

/-- Slot `2`. -/
def shiftBox2 (X₀ : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ)
    (a : Λ) : Box4 F X1 X2 X3 X4 :=
  ⟨X₀.s1 ⊓ (K a).s1, X₀.s2 ⊓ ⨅ k, (K (t k)).s2, X₀.s3 ⊓ (K a).s3, X₀.s4 ⊓ (K a).s4⟩

/-- Slot `3`. -/
def shiftBox3 (X₀ : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ)
    (a : Λ) : Box4 F X1 X2 X3 X4 :=
  ⟨X₀.s1 ⊓ (K a).s1, X₀.s2 ⊓ (K a).s2, X₀.s3 ⊓ ⨅ k, (K (t k)).s3, X₀.s4 ⊓ (K a).s4⟩

/-- Slot `4`. -/
def shiftBox4 (X₀ : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ)
    (a : Λ) : Box4 F X1 X2 X3 X4 :=
  ⟨X₀.s1 ⊓ (K a).s1, X₀.s2 ⊓ (K a).s2, X₀.s3 ⊓ (K a).s3, X₀.s4 ⊓ ⨅ k, (K (t k)).s4⟩

variable (X₀ Y : Box4 F X1 X2 X3 X4) (K : Λ → Box4 F X1 X2 X3 X4) {n : ℕ} (t : Fin n → Λ)
  (a : Λ) (R : ℕ)

theorem trainBox1_le : (trainBox1 X₀ K t).le X₀ := ⟨inf_le_left, le_rfl, le_rfl, le_rfl⟩
theorem trainBox2_le : (trainBox2 X₀ K t).le X₀ := ⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩
theorem trainBox3_le : (trainBox3 X₀ K t).le X₀ := ⟨le_rfl, le_rfl, inf_le_left, le_rfl⟩
theorem trainBox4_le : (trainBox4 X₀ K t).le X₀ := ⟨le_rfl, le_rfl, le_rfl, inf_le_left⟩
theorem shiftBox1_le : (shiftBox1 X₀ K t a).le X₀ :=
  ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩
theorem shiftBox2_le : (shiftBox2 X₀ K t a).le X₀ :=
  ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩
theorem shiftBox3_le : (shiftBox3 X₀ K t a).le X₀ :=
  ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩
theorem shiftBox4_le : (shiftBox4 X₀ K t a).le X₀ :=
  ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩

/-- The anchor condition of the types 2, 3 holds for the box `shiftBox1`. -/
theorem shiftBox1_anchor : (shiftBox1 X₀ K t a).s2 ≤ (K a).s2 ∧
    (shiftBox1 X₀ K t a).s3 ≤ (K a).s3 ∧ (shiftBox1 X₀ K t a).s4 ≤ (K a).s4 :=
  ⟨inf_le_right, inf_le_right, inf_le_right⟩

theorem cd4_trainBox1 (ht : ∀ k, Cap X₀ (K (t k)) R) :
    cd4 Y (trainBox1 X₀ K t) ≤ cd4 Y X₀ + n * R := by
  have h := cdim_train_le Y.s1 X₀.s1 (fun k => (K (t k)).s1) R (fun k => (ht k).1)
  show cdim Y.s1 (X₀.s1 ⊓ ⨅ k, (K (t k)).s1) + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 +
    cdim Y.s4 X₀.s4 ≤ (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 +
      cdim Y.s4 X₀.s4) + n * R
  omega

theorem cd4_trainBox2 (ht : ∀ k, Cap X₀ (K (t k)) R) :
    cd4 Y (trainBox2 X₀ K t) ≤ cd4 Y X₀ + n * R := by
  have h := cdim_train_le Y.s2 X₀.s2 (fun k => (K (t k)).s2) R (fun k => (ht k).2.1)
  show cdim Y.s1 X₀.s1 + cdim Y.s2 (X₀.s2 ⊓ ⨅ k, (K (t k)).s2) + cdim Y.s3 X₀.s3 +
    cdim Y.s4 X₀.s4 ≤ (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 +
      cdim Y.s4 X₀.s4) + n * R
  omega

theorem cd4_trainBox3 (ht : ∀ k, Cap X₀ (K (t k)) R) :
    cd4 Y (trainBox3 X₀ K t) ≤ cd4 Y X₀ + n * R := by
  have h := cdim_train_le Y.s3 X₀.s3 (fun k => (K (t k)).s3) R (fun k => (ht k).2.2.1)
  show cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 (X₀.s3 ⊓ ⨅ k, (K (t k)).s3) +
    cdim Y.s4 X₀.s4 ≤ (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 +
      cdim Y.s4 X₀.s4) + n * R
  omega

theorem cd4_trainBox4 (ht : ∀ k, Cap X₀ (K (t k)) R) :
    cd4 Y (trainBox4 X₀ K t) ≤ cd4 Y X₀ + n * R := by
  have h := cdim_train_le Y.s4 X₀.s4 (fun k => (K (t k)).s4) R (fun k => (ht k).2.2.2)
  show cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 +
    cdim Y.s4 (X₀.s4 ⊓ ⨅ k, (K (t k)).s4) ≤ (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 +
      cdim Y.s3 X₀.s3 + cdim Y.s4 X₀.s4) + n * R
  omega

/-- `cd(Y, X₀') ≤ cd(Y, X₀) + (n + 3) R` (with `n = ⌈1/β⌉ + 1`: `(⌈1/β⌉ + 4) R`), slot `1`. -/
theorem cd4_shiftBox1 (ht : ∀ k, Cap X₀ (K (t k)) R) (ha : Cap X₀ (K a) R) :
    cd4 Y (shiftBox1 X₀ K t a) ≤ cd4 Y X₀ + (n + 3) * R := by
  have h1 := cdim_train_le Y.s1 X₀.s1 (fun k => (K (t k)).s1) R (fun k => (ht k).1)
  have h2 := cdim_cut_le Y.s2 X₀.s2 (K a).s2
  have h3 := cdim_cut_le Y.s3 X₀.s3 (K a).s3
  have h4 := cdim_cut_le Y.s4 X₀.s4 (K a).s4
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have e : (n + 3) * R = n * R + 3 * R := by ring
  show cdim Y.s1 (X₀.s1 ⊓ ⨅ k, (K (t k)).s1) + cdim Y.s2 (X₀.s2 ⊓ (K a).s2) +
    cdim Y.s3 (X₀.s3 ⊓ (K a).s3) + cdim Y.s4 (X₀.s4 ⊓ (K a).s4) ≤
    (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 + cdim Y.s4 X₀.s4) + (n + 3) * R
  omega

theorem cd4_shiftBox2 (ht : ∀ k, Cap X₀ (K (t k)) R) (ha : Cap X₀ (K a) R) :
    cd4 Y (shiftBox2 X₀ K t a) ≤ cd4 Y X₀ + (n + 3) * R := by
  have h1 := cdim_train_le Y.s2 X₀.s2 (fun k => (K (t k)).s2) R (fun k => (ht k).2.1)
  have h2 := cdim_cut_le Y.s1 X₀.s1 (K a).s1
  have h3 := cdim_cut_le Y.s3 X₀.s3 (K a).s3
  have h4 := cdim_cut_le Y.s4 X₀.s4 (K a).s4
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have e : (n + 3) * R = n * R + 3 * R := by ring
  show cdim Y.s1 (X₀.s1 ⊓ (K a).s1) + cdim Y.s2 (X₀.s2 ⊓ ⨅ k, (K (t k)).s2) +
    cdim Y.s3 (X₀.s3 ⊓ (K a).s3) + cdim Y.s4 (X₀.s4 ⊓ (K a).s4) ≤
    (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 + cdim Y.s4 X₀.s4) + (n + 3) * R
  omega

theorem cd4_shiftBox3 (ht : ∀ k, Cap X₀ (K (t k)) R) (ha : Cap X₀ (K a) R) :
    cd4 Y (shiftBox3 X₀ K t a) ≤ cd4 Y X₀ + (n + 3) * R := by
  have h1 := cdim_train_le Y.s3 X₀.s3 (fun k => (K (t k)).s3) R (fun k => (ht k).2.2.1)
  have h2 := cdim_cut_le Y.s1 X₀.s1 (K a).s1
  have h3 := cdim_cut_le Y.s2 X₀.s2 (K a).s2
  have h4 := cdim_cut_le Y.s4 X₀.s4 (K a).s4
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have e : (n + 3) * R = n * R + 3 * R := by ring
  show cdim Y.s1 (X₀.s1 ⊓ (K a).s1) + cdim Y.s2 (X₀.s2 ⊓ (K a).s2) +
    cdim Y.s3 (X₀.s3 ⊓ ⨅ k, (K (t k)).s3) + cdim Y.s4 (X₀.s4 ⊓ (K a).s4) ≤
    (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 + cdim Y.s4 X₀.s4) + (n + 3) * R
  omega

theorem cd4_shiftBox4 (ht : ∀ k, Cap X₀ (K (t k)) R) (ha : Cap X₀ (K a) R) :
    cd4 Y (shiftBox4 X₀ K t a) ≤ cd4 Y X₀ + (n + 3) * R := by
  have h1 := cdim_train_le Y.s4 X₀.s4 (fun k => (K (t k)).s4) R (fun k => (ht k).2.2.2)
  have h2 := cdim_cut_le Y.s1 X₀.s1 (K a).s1
  have h3 := cdim_cut_le Y.s2 X₀.s2 (K a).s2
  have h4 := cdim_cut_le Y.s3 X₀.s3 (K a).s3
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have e : (n + 3) * R = n * R + 3 * R := by ring
  show cdim Y.s1 (X₀.s1 ⊓ (K a).s1) + cdim Y.s2 (X₀.s2 ⊓ (K a).s2) +
    cdim Y.s3 (X₀.s3 ⊓ (K a).s3) + cdim Y.s4 (X₀.s4 ⊓ ⨅ k, (K (t k)).s4) ≤
    (cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 + cdim Y.s4 X₀.s4) + (n + 3) * R
  omega

end Tab

/-! ### The three proved one-label shifts at the slot `1` have the shape `OneShift` -/

section Inst

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- `shift3_slot1` in the form `OneShift` (`A = 2`, `γ = 1`, so `B = 8`). -/
theorem oneShift3_slot1 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h2 : ∀ a b c d : Prop, Pat2 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 True b c d)
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) X₀ X₀'
      (fun _ _ _ _ _ Ka => X₀'.s2 ≤ Ka.s2 ∧ X₀'.s3 ≤ Ka.s3 ∧ X₀'.s4 ≤ Ka.s4)
      (fun Kh _ Kb => binf Kh Kb) (slotGap Box4.s1 X₀') 7130043161695288268 2 1 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hKa
  obtain ⟨n, N', E', r', bb, hn, hcd⟩ := shift3_slot1 hF Φ hL hmono h2 h𝒰' Th Ta Tb hadd ch ca cb
    θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb Kh Ka Kb X₀ X₀' hX₀ hX₀'
    hKa rh ra rb
  exact ⟨n, N', ch, θh, E', hch, hθh, r', bb, hn, le_trans hcd (by unfold slotGap; omega)⟩

/-- `shift2_slot1` in the form `OneShift` (`A = 1`, `γ = 2`, so `B = 7`). -/
theorem oneShift2_slot1 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 True b c d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ a → (c ∨ d) ∧ (b ∨ d) ∧ (b ∨ c))
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) X₀ X₀'
      (fun _ _ _ _ _ Ka => X₀'.s2 ≤ Ka.s2 ∧ X₀'.s3 ≤ Ka.s3 ∧ X₀'.s4 ≤ Ka.s4)
      (fun Kh _ Kb => binf Kh Kb) (slotGap Box4.s1 X₀') 23224896292167062 1 2 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hKa
  obtain ⟨n, N', c', E', hc', r', bb, hn, hcd⟩ := shift2_slot1 hF Φ hL hmono h3 h𝒰' hbt Th Ta Tb
    hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb Kh Ka Kb X₀ X₀'
    hX₀ hX₀' hKa rh ra rb
  exact ⟨n, N', c', θh, E', hc', hθh, r', bb.mono (by omega) (by omega) (by omega), hn,
    le_trans hcd (by unfold slotGap; omega)⟩

/-- `shift1_slot1` in the form `OneShift` (`A = 1`, `γ = 1`, so `B = 5`).  The anchor condition
is the anchor expansion (`anchor_row`) with the linear forms `ℓ` and the new ternary factors `c`;
the new ternary coefficients take their values in `𝒯₁ + span(c)`, `𝒯₂`, `𝒯₃`, `𝒯₄`. -/
theorem oneShift1_slot1 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (a ∧ 𝒰 a b c d) ∨ (b ∧ c ∧ d))
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    {r : ℕ} (ℓ : Fin r → X1 →ₗ[F] F) (c : Fin r → Tri F X2 X3 X4) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In (Φ.𝒯1 ⊔ Submodule.span F (Set.range c)) Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) X₀ X₀'
      (fun Ta ca θa Ea Na Ka => ∀ z ∈ Na.s1 ⊓ X₀.s1, ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2,
        ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
          Ta z x2 x3 x4 = phi ca θa z x2 x3 x4 + Ea z x2 x3 x4 + ∑ k, ℓ k z * c k x2 x3 x4)
      (fun Kh Ka Kb => binf (binf Kh Ka) Kb) (slotGap Box4.s1 X₀') 36923523516958 1 1 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hanc
  obtain ⟨n, N', c', θ', E', hc', t1, t2, t3, t4, r', bb, hn, hcd⟩ := shift1_slot1 hF Φ hL hmono
    h4 h𝒰' Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb
    Kh Ka Kb X₀ X₀' hX₀ hX₀' rh ra rb ℓ c hanc
  refine ⟨n, N', c', θ', E', hc', ⟨t1, ?_, ?_, ?_⟩, r', bb.mono (by omega) (by omega) (by omega),
    hn, le_trans hcd (by unfold slotGap; omega)⟩
  · rw [t2]; exact hθh.2.1
  · rw [t3]; exact hθh.2.2.1
  · rw [t4]; exact hθh.2.2.2

end Inst

end RestrictedKAP.PIT.Thm14.S5
