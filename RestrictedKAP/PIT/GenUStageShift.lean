module

public import RestrictedKAP.PIT.GenUStageLin

/-!
# The unary stage at general arity, part 2: the native shift for one label

[U] = `halving_UH.tex`.  No `sorry`.  This is [U, Proposition 6.1], Steps 1-7, for one label, at
every arity `d` and for every type `P` (any number of blocks, any block `A ∈ P`).

* `MAtom`, `mval`, `mwt` : the atoms of the moving ideals of [U, §6.1] for the block `A`:
  the fixed ideal `(𝔏)_A`, the forms vanishing on a box (`I_A(N)`), and the spaces
  `n · W_{A ∖ J}` of a form `n` on `J ⊊ A`, `|J| ≥ 2`.  A moving ideal is a sum of atoms
  (`atomSup`); its cost is the weight of the atoms (`codim(N ≤ Y)`, resp. `1`).
* `TriCert` : **the certificate of a triangle** `h, a, b` ([U, Proposition 5.1], in the form in
  which the stage uses it): a box `K ≤ B_h`, new forms `φN` on blocks, and a presentation, on
  `K`, of the triangle `δα^P = α_h^P + α_a^P - α_b^P` of the terms of type `P`:

  `δα^P = κ + θ + ∑_{e < n} f_e f'_e`,

  with `κ ∈ 𝔪 ⊗ W_{A^c}` (`𝔪` the moving ideal of the triangle: `(𝔏)_A`, `I_A(K)`, and the new
  forms on strict subsets of `A`), `θ ∈ W_A ⊗ Θ` (`Θ`: the fixed ideal `(𝔏)_{A^c}` and the factors
  outside `A` of the terms of the live types `P'' ≠ P`, `A ∈ P''`, with the new forms), and
  `n ≤ C_c (m_h + m_a + m_b + R / L)` products `f_e f'_e` which do not split `A`; and
  `codim(K ≤ Y) + #φN ≤ D₁ R`.
* `shift_row` : **the new row** ([U, Proposition 6.1]).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.US
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.Gen
open RestrictedKAP.PIT.Thm14S16 (yBox)
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_top)

/-! ### The atoms of the moving ideals -/

section Atoms

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The atoms of the moving ideals of a block ([U, §6.1]). -/
inductive MAtom (p : ℕ) {d : ℕ} (G : Fin d → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] : Type where
  | base : MAtom p G
  | box (N : Box p G) : MAtom p G
  | low (J : Finset (Fin d)) (n : (∀ i, G i) → ZMod p) : MAtom p G

/-- A form on a strict subset `J` of the block `A`, `|J| ≥ 2`. -/
def LowOK (p : ℕ) {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
    (A J : Finset (Fin d)) (n : (∀ i, G i) → ZMod p) : Prop :=
  J ⊂ A ∧ 2 ≤ J.card ∧ IsFormOn p J n

open Classical in
/-- `n · W_{A ∖ J}`. -/
def lowAt (p : ℕ) [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
    (A J : Finset (Fin d)) (n : (∀ i, G i) → ZMod p) :
    Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
  if LowOK p A J n then Submodule.span (ZMod p) {n} * formsOn p (A \ J) else ⊥

/-- The subspace of an atom. -/
def mval (I₀ : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) (A : Finset (Fin d)) :
    MAtom p G → Submodule (ZMod p) ((∀ i, G i) → ZMod p)
  | .base => I₀
  | .box N => vanA p A N
  | .low J n => lowAt p A J n

/-- The weight of an atom. -/
def mwt (Y : Box p G) : MAtom p G → ℕ
  | .base => 0
  | .box N => bcodimIn N Y
  | .low _ _ => 1

/-- The box of an atom. -/
def atomBox : MAtom p G → Box p G
  | .box N => N
  | _ => fun _ => ⊤

/-- The intersection of the boxes of a list of atoms. -/
def boxOf : List (MAtom p G) → Box p G
  | [] => fun _ => ⊤
  | a :: l => atomBox a ⊓ boxOf l

open Classical in
/-- The form of an atom on the support `J`. -/
def atomLow (A J : Finset (Fin d)) : MAtom p G → Submodule (ZMod p) ((∀ i, G i) → ZMod p)
  | .low J' n => if J' = J ∧ LowOK p A J' n then Submodule.span (ZMod p) {n} else ⊥
  | _ => ⊥

theorem lowAt_le_formsOn (A J : Finset (Fin d)) (n : (∀ i, G i) → ZMod p) :
    lowAt p A J n ≤ formsOn p A := by
  classical
  unfold lowAt
  split_ifs with h
  · refine Submodule.mul_le.2 fun v hv w hw => ?_
    have hv' : IsFormOn p J v := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      exact Gen14.fo_smul c h.2.2
    exact Gen14.fo_mul Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h.1.subset) hv' hw
  · exact bot_le

theorem mval_le_formsOn {I₀ : Submodule (ZMod p) ((∀ i, G i) → ZMod p)} {A : Finset (Fin d)}
    (hI : I₀ ≤ formsOn p A) (a : MAtom p G) : mval I₀ A a ≤ formsOn p A := by
  cases a with
  | base => exact hI
  | box N => exact vanA_le_formsOn A N
  | low J n => exact lowAt_le_formsOn A J n

theorem atomSup_le_formsOn {I₀ : Submodule (ZMod p) ((∀ i, G i) → ZMod p)} {A : Finset (Fin d)}
    (hI : I₀ ≤ formsOn p A) (l : List (MAtom p G)) : atomSup (mval I₀ A) l ≤ formsOn p A :=
  atomSup_le _ fun a _ => mval_le_formsOn hI a

theorem boxOf_le_of_mem {l : List (MAtom p G)} {N : Box p G} (h : MAtom.box N ∈ l) :
    boxOf l ≤ N := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · exact inf_le_left
    · exact inf_le_right.trans (ih h')

theorem bcodimIn_top (Y : Box p G) : bcodimIn (fun _ => ⊤ : Box p G) Y = 0 := by
  have : ∀ i, FiniteDimensional (ZMod p) (G i) := fun i => Module.Finite.of_finite
  rw [bcodimIn_eq]
  exact Finset.sum_eq_zero fun i _ => cdim_top (Y i)

theorem bcodimIn_boxOf (Y : Box p G) (l : List (MAtom p G)) :
    bcodimIn (boxOf l) Y ≤ atomWt (mwt Y) l := by
  induction l with
  | nil => exact (bcodimIn_top Y).le
  | cons a l ih =>
    refine (bcodimIn_inf_le _ _ Y).trans (Nat.add_le_add ?_ ih)
    cases a with
    | base => exact (bcodimIn_top Y).le
    | box N => exact le_rfl
    | low J n => exact (bcodimIn_top Y).le.trans (Nat.zero_le _)

open Classical in
theorem atomLow_low (A J J' : Finset (Fin d)) (n : (∀ i, G i) → ZMod p) :
    atomLow (p := p) A J (MAtom.low J' n) =
      if J' = J ∧ LowOK p A J' n then Submodule.span (ZMod p) {n} else ⊥ := rfl

theorem finrank_lowSp_le (Y : Box p G) (A J : Finset (Fin d)) (l : List (MAtom p G)) :
    finrank (ZMod p) (atomSup (atomLow (p := p) A J) l) ≤ atomWt (mwt Y) l := by
  classical
  induction l with
  | nil =>
    show finrank (ZMod p) (⊥ : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) ≤ 0
    rw [finrank_bot]
  | cons a l ih =>
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add ?_ ih)
    cases a with
    | base =>
      show finrank (ZMod p) (⊥ : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) ≤ _
      rw [finrank_bot]
      exact Nat.zero_le _
    | box N =>
      show finrank (ZMod p) (⊥ : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) ≤ _
      rw [finrank_bot]
      exact Nat.zero_le _
    | low J' n =>
      show finrank (ZMod p) (atomLow (p := p) A J (MAtom.low J' n)) ≤ 1
      rw [atomLow_low]
      by_cases hc : J' = J ∧ LowOK p A J' n
      · rw [if_pos hc]
        have := finrank_span_finset_le_card (R := ZMod p) ({n} : Finset ((∀ i, G i) → ZMod p))
        rw [Finset.coe_singleton, Finset.card_singleton] at this
        exact this
      · rw [if_neg hc, finrank_bot]
        exact Nat.zero_le _

theorem mem_lowSp {A J : Finset (Fin d)} {n : (∀ i, G i) → ZMod p} {l : List (MAtom p G)}
    (h : MAtom.low J n ∈ l) (hok : LowOK p A J n) :
    n ∈ atomSup (atomLow (p := p) A J) l := by
  classical
  refine le_atomSup _ h ?_
  rw [atomLow_low, if_pos ⟨rfl, hok⟩]
  exact Submodule.subset_span rfl

theorem lowSp_le_formsOn (A J : Finset (Fin d)) (l : List (MAtom p G)) :
    atomSup (atomLow (p := p) A J) l ≤ formsOn p J := by
  classical
  refine atomSup_le _ fun a _ => ?_
  cases a with
  | base => exact bot_le
  | box N => exact bot_le
  | low J' n =>
    rw [atomLow_low]
    split_ifs with h
    · refine Submodule.span_le.2 ?_
      rintro _ rfl
      exact h.1 ▸ h.2.2.2
    · exact bot_le

/-- The atoms of the moving ideal of a triangle: the fixed ideal, the box and the new forms. -/
def triList (K : Box p G) {nN : ℕ} (JN : Fin nN → Finset (Fin d))
    (φN : Fin nN → (∀ i, G i) → ZMod p) : List (MAtom p G) :=
  MAtom.base :: MAtom.box K :: List.ofFn fun k => MAtom.low (JN k) (φN k)

theorem atomWt_low (Y : Box p G) (l : List (MAtom p G))
    (h : ∀ a ∈ l, ∃ J n, a = MAtom.low J n) : atomWt (mwt Y) l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨J, n, rfl⟩ := h a (by simp)
    show 1 + atomWt (mwt Y) l = (l.length + 1)
    rw [ih fun b hb => h b (by simp [hb])]
    omega

theorem atomWt_triList (Y K : Box p G) {nN : ℕ} (JN : Fin nN → Finset (Fin d))
    (φN : Fin nN → (∀ i, G i) → ZMod p) :
    atomWt (mwt Y) (triList K JN φN) = bcodimIn K Y + nN := by
  show 0 + (bcodimIn K Y + atomWt (mwt Y) (List.ofFn fun k => MAtom.low (JN k) (φN k))) = _
  rw [atomWt_low Y _ fun a ha => by
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    exact ⟨_, _, rfl⟩, List.length_ofFn]
  omega

theorem mem_triList {K : Box p G} {nN : ℕ} {JN : Fin nN → Finset (Fin d)}
    {φN : Fin nN → (∀ i, G i) → ZMod p} {a : MAtom p G} (h : a ∈ triList K JN φN) :
    a = MAtom.base ∨ a = MAtom.box K ∨ ∃ k, a = MAtom.low (JN k) (φN k) := by
  rcases List.mem_cons.1 h with rfl | h
  · exact Or.inl rfl
  rcases List.mem_cons.1 h with rfl | h
  · exact Or.inr (Or.inl rfl)
  · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 h
    exact Or.inr (Or.inr ⟨k, rfl⟩)

/-- The span of the new forms with support `J`. -/
def UNsp {nN : ℕ} (JN : Fin nN → Finset (Fin d)) (φN : Fin nN → (∀ i, G i) → ZMod p)
    (J : Finset (Fin d)) : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
  Submodule.span (ZMod p) (φN '' {k | JN k = J})

theorem finrank_UNsp_le {nN : ℕ} (JN : Fin nN → Finset (Fin d))
    (φN : Fin nN → (∀ i, G i) → ZMod p) (J : Finset (Fin d)) :
    finrank (ZMod p) (UNsp JN φN J) ≤ nN := by
  classical
  have e : φN '' {k | JN k = J} =
      (((Finset.univ.filter fun k => JN k = J).image φN : Finset _) : Set _) := by
    ext f
    simp
  unfold UNsp
  rw [e]
  refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
  exact (Finset.card_filter_le _ _).trans (by simp)

end Atoms

/-! ### Types obtained by shrinking a block -/

section Types

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem low_type {P : Finset (Finset (Fin d))} (hP : IsType d P) {A : Finset (Fin d)}
    (hA : A ∈ P) {J : Finset (Fin d)} (hJA : J ⊂ A) (hJ2 : 2 ≤ J.card) :
    IsType d (insert J (P.erase A)) ∧ Shrinks P (insert J (P.erase A)) ∧
      insert J (P.erase A) ≠ P ∧ J ∉ P.erase A ∧
      (A \ J) ∪ rest P = rest (insert J (P.erase A)) ∧ Disjoint (A \ J) (rest P) := by
  classical
  have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
  have hdisj : ∀ X ∈ P, X ≠ A → Disjoint J X := fun X hX hne =>
    Finset.disjoint_of_subset_left hJA.subset (hP.2.2 hA hX (Ne.symm hne))
  have hnot : J ∉ P.erase A := by
    intro h
    obtain ⟨hne, hJP⟩ := Finset.mem_erase.1 h
    have := hdisj J hJP hne
    rw [disjoint_self] at this
    exact hJne.ne_empty this
  refine ⟨⟨⟨J, Finset.mem_insert_self _ _⟩, ?_, ?_⟩, ?_, ?_, hnot, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.1 hX with rfl | hX
    · have h1 := Finset.card_lt_card hJA
      have h2 := (hP.2.1 A hA).2
      exact ⟨hJ2, by omega⟩
    · exact hP.2.1 X (Finset.mem_of_mem_erase hX)
  · intro X hX Y hY hXY
    simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_diff,
      Finset.mem_coe, Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | ⟨hXP, hXA⟩
    · rcases hY with rfl | ⟨hYP, hYA⟩
      · exact absurd rfl hXY
      · exact hdisj Y hYP hYA
    · rcases hY with rfl | ⟨hYP, hYA⟩
      · exact (hdisj X hXP hXA).symm
      · exact hP.2.2 hXP hYP hXY
  · refine ⟨fun X => if X = A then J else X, ?_, fun X hX => ?_⟩
    · intro X hX Y hY hXY
      simp only at hXY
      by_cases hXA : X = A
      · by_cases hYA : Y = A
        · rw [hXA, hYA]
        · rw [if_pos hXA, if_neg hYA] at hXY
          have := hdisj Y hY hYA
          rw [hXY, disjoint_self] at this
          exact absurd (hXY ▸ hJne.ne_empty) (by rw [this]; simp)
      · by_cases hYA : Y = A
        · rw [if_neg hXA, if_pos hYA] at hXY
          have := hdisj X hX hXA
          rw [← hXY, disjoint_self] at this
          exact absurd (hXY ▸ this) hJne.ne_empty
        · rw [if_neg hXA, if_neg hYA] at hXY
          exact hXY
    · by_cases hXA : X = A
      · simp only [hXA, if_true]
        exact ⟨Finset.mem_insert_self _ _, hJA.subset⟩
      · simp only [hXA, if_false]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hXA, hX⟩), subset_rfl⟩
  · intro e
    have hAin : A ∈ insert J (P.erase A) := by
      rw [e]
      exact hA
    rcases Finset.mem_insert.1 hAin with h | h
    · rw [← h] at hJA
      exact ssubset_irrefl A hJA
    · exact (Finset.mem_erase.1 h).1 rfl
  · ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, rest, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase, id]
    constructor
    · rintro (⟨hiA, hiJ⟩ | hno)
      · rintro ⟨X, rfl | ⟨hXA, hXP⟩, hiX⟩
        · exact hiJ hiX
        · exact Finset.disjoint_left.1 (hP.2.2 hA hXP (Ne.symm hXA)) hiA hiX
      · rintro ⟨X, rfl | ⟨hXA, hXP⟩, hiX⟩
        · exact hno ⟨A, hA, hJA.subset hiX⟩
        · exact hno ⟨X, hXP, hiX⟩
    · intro hno
      by_cases hiA : i ∈ A
      · exact Or.inl ⟨hiA, fun hiJ => hno ⟨J, Or.inl rfl, hiJ⟩⟩
      · refine Or.inr ?_
        rintro ⟨X, hXP, hiX⟩
        by_cases hXA : X = A
        · exact hiA (hXA ▸ hiX)
        · exact hno ⟨X, Or.inr ⟨hXA, hXP⟩, hiX⟩
  · rw [Finset.disjoint_left]
    intro i hi hr
    exact (Finset.mem_sdiff.1 hr).2 (Finset.mem_biUnion.2 ⟨A, hA, (Finset.mem_sdiff.1 hi).1⟩)

/-- A term `n w ρ` (`n` on `J ⊊ A`, `w` on `A ∖ J`, `ρ` the factors outside `A` of a term of
type `P`) is a term of the type `(P ∖ {A}) ∪ {J}`. -/
theorem low_mov {P : Finset (Finset (Fin d))} (hP : IsType d P) {A : Finset (Fin d)}
    (hA : A ∈ P) {J : Finset (Fin d)} (hJA : J ⊂ A) (hJ2 : 2 ≤ J.card)
    {U U' : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p)}
    (hU : ∀ X ∈ P.erase A, U X ≤ U' X) {n w ρ : (∀ i, G i) → ZMod p} (hn : n ∈ U' J)
    (hw : IsFormOn p (A \ J) w) (hρ : ρ ∈ coSpan p A P U) :
    n * w * ρ ∈ movSpan p (insert J (P.erase A)) U' := by
  classical
  obtain ⟨-, -, -, hnot, hrest, hdis⟩ := low_type hP hA hJA hJ2
  have key : coSpan p A P U ≤
      (movSpan p (insert J (P.erase A)) U').comap (LinearMap.mulLeft (ZMod p) (n * w)) := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨u, c, hu, hc, rfl⟩
    show n * w * _ ∈ movSpan p (insert J (P.erase A)) U'
    refine Submodule.subset_span ⟨fun X => if X = J then n else u X, fun x => w x * c x,
      fun X hX => ?_, Gen14.fo_mul hdis hrest hw hc, ?_⟩
    · by_cases hXJ : X = J
      · subst hXJ
        simpa using hn
      · simp only [hXJ, if_false]
        have hX' : X ∈ P.erase A := (Finset.mem_insert.1 hX).resolve_left hXJ
        exact hU X hX' (hu X hX')
    · funext x
      show n x * w x * ((∏ X ∈ P.erase A, u X x) * c x) =
        (∏ X ∈ insert J (P.erase A), (if X = J then n else u X) x) * (w x * c x)
      rw [Finset.prod_insert hnot, if_pos rfl]
      have : ∏ X ∈ P.erase A, (if X = J then n else u X) x = ∏ X ∈ P.erase A, u X x :=
        Finset.prod_congr rfl fun X hX => by
          rw [if_neg (by rintro rfl; exact hnot hX)]
      rw [this]
      ring
  exact key hρ

end Types

/-! ### The certificate and the new row -/

section Shift

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}

open Classical in
/-- The factors outside the block `A` which are allowed in the triangle: the fixed ideal on
`A^c`, and the factors outside `A` of the terms of the live types `P'' ≠ P`, `A ∈ P''`, built
from the new forms. -/
def thetaSp (S : UState T J₀ φ₀ L) (P : Finset (Finset (Fin d))) (A : Finset (Fin d))
    {nN : ℕ} (JN : Fin nN → Finset (Fin d)) (φN : Fin nN → (∀ i, G i) → ZMod p) :
    Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
  idl p (gens S.J S.φ) Aᶜ ⊔
    ⨆ P'' ∈ (S.live.erase P).filter (fun P'' => A ∈ P''), coSpan p A P'' (UNsp JN φN)

/-- **The certificate of the triangle `h, a, b`** for the type `P` and the block `A ∈ P`
([U, Proposition 5.1]; see the file docstring). -/
structure TriCert (S : UState T J₀ φ₀ L) (P : Finset (Finset (Fin d))) (A : Finset (Fin d))
    (h a b : Λ) (Cc D₁ : ℝ) where
  /-- the box of the triangle -/
  K : Box p G
  /-- the new forms -/
  nN : ℕ
  JN : Fin nN → Finset (Fin d)
  φN : Fin nN → (∀ i, G i) → ZMod p
  /-- the error products -/
  n : ℕ
  C : Fin n → Finset (Fin d)
  f : Fin n → (∀ i, G i) → ZMod p
  f' : Fin n → (∀ i, G i) → ZMod p
  κ : (∀ i, G i) → ZMod p
  θ : (∀ i, G i) → ZMod p
  hK : K ≤ S.B h
  hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k)
  hsize : (bcodimIn K (yBox S.J S.φ) : ℝ) + nN ≤ D₁ * S.cap
  hn : (n : ℝ) ≤ Cc * ((S.cost h : ℝ) + S.cost a + S.cost b + S.cap / L)
  hf : ∀ e, A ⊆ C e ∧ (C e)ᶜ.Nonempty ∧ IsFormOn p (C e) (f e) ∧ IsFormOn p (C e)ᶜ (f' e)
  hκ : κ ∈ atomSup (mval (idl p (gens S.J S.φ) A) A) (triList K JN φN) * formsOn p Aᶜ
  hθ : θ ∈ formsOn p A * thetaSp S P A JN φN
  hrel : ∀ x, InBox K x →
    S.α h P x + S.α a P x - S.α b P x = κ x + θ x + ∑ e, f e x * f' e x

/-- The allowed space of [U, Proposition 6.1, Step 3]: the ideal of the list, the terms of the
types of `𝒯` with the supports `U'`, and the functions vanishing on the box `B'`. -/
def allow (p : ℕ) [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m' : ℕ} (J' : Fin m' → Finset (Fin d))
    (φ' : Fin m' → (∀ i, G i) → ZMod p) (𝒯 : Finset (Finset (Finset (Fin d))))
    (U' : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p)) (B' : Box p G) :
    Submodule (ZMod p) ((∀ i, G i) → ZMod p) where
  carrier := {g | ∃ F ∈ idl p (gens J' φ') Finset.univ,
    ∃ α : Finset (Finset (Fin d)) → (∀ i, G i) → ZMod p,
      (∀ P'' ∈ 𝒯, α P'' ∈ movSpan p P'' U') ∧
      ∃ v : (∀ i, G i) → ZMod p, (∀ x, InBox B' x → v x = 0) ∧ g = F + ∑ P'' ∈ 𝒯, α P'' + v}
  add_mem' := by
    rintro _ _ ⟨F, hF, α, hα, v, hv, rfl⟩ ⟨F', hF', α', hα', v', hv', rfl⟩
    refine ⟨F + F', Submodule.add_mem _ hF hF', fun Q => α Q + α' Q,
      fun Q hQ => Submodule.add_mem _ (hα Q hQ) (hα' Q hQ), v + v',
      fun x hx => by simp [hv x hx, hv' x hx], ?_⟩
    rw [Finset.sum_add_distrib]
    abel
  zero_mem' := ⟨0, Submodule.zero_mem _, fun _ => 0, fun _ _ => Submodule.zero_mem _, 0,
    fun _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro c _ ⟨F, hF, α, hα, v, hv, rfl⟩
    refine ⟨c • F, Submodule.smul_mem _ _ hF, fun Q => c • α Q,
      fun Q hQ => Submodule.smul_mem _ _ (hα Q hQ), c • v, fun x hx => by simp [hv x hx], ?_⟩
    rw [smul_add, smul_add, Finset.smul_sum]

section AllowLemmas

variable {m' : ℕ} {J' : Fin m' → Finset (Fin d)} {φ' : Fin m' → (∀ i, G i) → ZMod p}
  {𝒯 : Finset (Finset (Finset (Fin d)))}
  {U' : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p)} {B' : Box p G}

theorem allow_idl {F : (∀ i, G i) → ZMod p} (hF : F ∈ idl p (gens J' φ') Finset.univ) :
    F ∈ allow p J' φ' 𝒯 U' B' :=
  ⟨F, hF, fun _ => 0, fun _ _ => Submodule.zero_mem _, 0, fun _ _ => rfl, by simp⟩

theorem allow_van {v : (∀ i, G i) → ZMod p} (hv : ∀ x, InBox B' x → v x = 0) :
    v ∈ allow p J' φ' 𝒯 U' B' :=
  ⟨0, Submodule.zero_mem _, fun _ => 0, fun _ _ => Submodule.zero_mem _, v, hv, by simp⟩

theorem allow_mov {P'' : Finset (Finset (Fin d))} (hP'' : P'' ∈ 𝒯) {g : (∀ i, G i) → ZMod p}
    (hg : g ∈ movSpan p P'' U') : g ∈ allow p J' φ' 𝒯 U' B' := by
  classical
  refine ⟨0, Submodule.zero_mem _, fun Q => if Q = P'' then g else 0, fun Q hQ => ?_, 0,
    fun _ _ => rfl, ?_⟩
  · by_cases h : Q = P''
    · subst h
      simpa using hg
    · simp only [h, if_false]
      exact Submodule.zero_mem _
  · rw [Finset.sum_ite_eq' 𝒯 P'' fun _ => g, if_pos hP'']
    simp

end AllowLemmas

/-- **The new row of one label** ([U, Proposition 6.1], Steps 1-7).

`S` is a state, `P` a live type which is `⊴`-minimal upwards closed (`hup`), `A ∈ P` the shift
block, `h, a, b` labels of the domain (`b = h + a` in the application), `c` the certificate of
the triangle, `lh` a list of atoms (the minimizer `𝔪_h` of the training), `Z` the training span,
`(J', φ')` a list containing `𝔏`, the training forms (`hZ`) and the anchor forms (`VD`, `hVD`,
`hanc`: `α_a^P ∈ W_A ⊗ VD`).  With `I = Z + 𝔪_h + 𝔪_{h,b}` (`𝔪_{h,b}` the moving ideal of the
triangle), the term `α_h^P` is removed on the box `B' = K ∩ N_h` at the cost of
`n + dim (Ū_h ∩ Ū_b)` products, the bars denoting the images modulo `I`. -/
theorem shift_row (S : UState T J₀ φ₀ L) {P : Finset (Finset (Fin d))} {A : Finset (Fin d)}
    (hPl : P ∈ S.live) (hA : A ∈ P) (htypes : ∀ P' ∈ S.live, IsType d P')
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live)
    {h a b : Λ} (hh : S.has h) (ha : S.has a) (hb : S.has b) {Cc D₁ : ℝ}
    (c : TriCert S P A h a b Cc D₁) (lh : List (MAtom p G))
    (Z : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) {m' : ℕ} (J' : Fin m' → Finset (Fin d))
    (φ' : Fin m' → (∀ i, G i) → ZMod p) (hle : GenLE p (gens S.J S.φ) (gens J' φ'))
    (hZ : Z ≤ idl p (gens J' φ') A) (VD : Submodule (ZMod p) ((∀ i, G i) → ZMod p))
    (hVDf : VD ≤ formsOn p Aᶜ)
    (hVD : ∀ u, IsFormOn p A u → ∀ v ∈ VD, u * v ∈ idl p (gens J' φ') Finset.univ)
    (hanc : S.α a P ∈ formsOn p A * VD) :
    ∃ (B' : Box p G) (U' : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p))
      (F' E' : (∀ i, G i) → ZMod p) (α' : Finset (Finset (Fin d)) → (∀ i, G i) → ZMod p)
      (m1 : ℕ),
      B' ≤ S.B h ∧
      bcodimIn B' (yBox S.J S.φ) ≤
        atomWt (mwt (yBox S.J S.φ)) lh + bcodimIn c.K (yBox S.J S.φ) ∧
      (∀ J, IsBlock d J → (∀ u ∈ U' J, IsFormOn p J u) ∧
        finrank (ZMod p) (U' J) ≤
          finrank (ZMod p) (S.U h J) + c.nN + atomWt (mwt (yBox S.J S.φ)) lh) ∧
      F' ∈ idl p (gens J' φ') Finset.univ ∧ PartitionRankLE p E' m1 ∧
      m1 + finrank (ZMod p) ↥(Z ⊔ atomSup (mval (idl p (gens S.J S.φ) A) A) lh ⊔
          atomSup (mval (idl p (gens S.J S.φ) A) A) (triList c.K c.JN c.φN)) ≤
        S.cost h + c.n + finrank (ZMod p) ↥((S.U h A ⊔ (Z ⊔
            atomSup (mval (idl p (gens S.J S.φ) A) A) lh ⊔
            atomSup (mval (idl p (gens S.J S.φ) A) A) (triList c.K c.JN c.φN))) ⊓
          (S.U b A ⊔ (Z ⊔ atomSup (mval (idl p (gens S.J S.φ) A) A) lh ⊔
            atomSup (mval (idl p (gens S.J S.φ) A) A) (triList c.K c.JN c.φN)))) ∧
      (∀ P'' ∈ S.live.erase P, α' P'' ∈ movSpan p P'' U') ∧
      ∀ x, InBox B' x → T h x = F' x + E' x + ∑ P'' ∈ S.live.erase P, α' P'' x := by
  classical
  have hPt : IsType d P := htypes P hPl
  have hAb : IsBlock d A := hPt.2.1 A hA
  have hAne : A.Nonempty := Finset.card_pos.1 (by have := hAb.1; omega)
  have hAcne : Aᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    have := hAb.2
    omega
  set Y : Box p G := yBox S.J S.φ with hY
  set I₀ : Submodule (ZMod p) ((∀ i, G i) → ZMod p) := idl p (gens S.J S.φ) A with hI₀
  set tri : List (MAtom p G) := triList c.K c.JN c.φN with htri
  set Uh := S.U h A with hUh
  set Ub := S.U b A with hUb
  set I : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    Z ⊔ atomSup (mval I₀ A) lh ⊔ atomSup (mval I₀ A) tri with hI
  have hI₀f : I₀ ≤ formsOn p A := idl_le_formsOn S.hs.1 A
  -- forms
  have hUf : ∀ (x : Λ), S.has x → ∀ J ∈ P, S.U x J ≤ formsOn p J := fun x hx J hJ u hu =>
    (S.hU x hx J (hPt.2.1 J hJ)).1 u hu
  have hUhf : Uh ≤ formsOn p A := hUf h hh A hA
  have hcoS : ∀ (x : Λ), S.has x → coSpan p A P (S.U x) ≤ formsOn p Aᶜ := fun x hx =>
    coSpan_le_formsOn hA hPt.2.2 fun J hJ => hUf x hx J (Finset.mem_of_mem_erase hJ)
  -- the shift map
  obtain ⟨M, ξ, Ξ, hΞ, hMI, hMb, hMh, hξ, hres, hdim⟩ :=
    RestrictedKAP.PIT.Thm14.exists_native_shift I Uh Ub
  have hMf : ∀ v, IsFormOn p A (M v) := fun v => hUhf (hMh v)
  -- the new box and the new supports
  set B' : Box p G := boxOf lh ⊓ c.K with hB'
  set U' : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p) := fun J =>
    S.U h J ⊔ UNsp c.JN c.φN J ⊔ atomSup (atomLow (p := p) A J) lh with hU'
  set 𝒯 := S.live.erase P with h𝒯
  have hUU' : ∀ J, S.U h J ≤ U' J := fun J => le_sup_left.trans le_sup_left
  have hNU' : ∀ J, UNsp c.JN c.φN J ≤ U' J := fun J => le_sup_right.trans le_sup_left
  have hLU' : ∀ J, atomSup (atomLow (p := p) A J) lh ≤ U' J := fun J => le_sup_right
  -- the terms
  have hαh : S.α h P ∈ Uh * coSpan p A P (S.U h) := movSpan_le_mul hA _ (S.hα h hh P hPl)
  have hαb : S.α b P ∈ Ub * coSpan p A P (S.U b) := movSpan_le_mul hA _ (S.hα b hb P hPl)
  have hb0 : MA A M (S.α b P) = 0 := by
    have h1 := MA_mulSp A M (V' := ⊥) (hUf b hb A hA) (hcoS b hb)
      (fun v hv => by rw [hMb v hv]; exact Submodule.zero_mem _) hαb
    rw [Submodule.bot_mul] at h1
    exact (Submodule.mem_bot _).1 h1
  have hg1 : MA A (LinearMap.id - M - ξ) (S.α h P) ∈ I * coSpan p A P (S.U h) :=
    MA_mulSp A _ hUhf (hcoS h hh) (fun v hv => by
      have := hres v hv
      simpa using this) hαh
  have hg2 : MA A ξ (S.α h P) ∈ Ξ * coSpan p A P (S.U h) :=
    MA_mulSp A _ hUhf (hcoS h hh) (fun v _ => hξ v) hαh
  have hg3 : MA A M (S.α a P) ∈ idl p (gens J' φ') Finset.univ := by
    have h1 : MA A M (S.α a P) ∈ Uh * VD :=
      MA_mulSp A M le_rfl hVDf (fun v _ => hMh v) hanc
    exact (Submodule.mul_le.2 fun u hu v hv => hVD u (hUhf hu) v hv) h1
  -- the triangle
  set Ee : (∀ i, G i) → ZMod p := ∑ e, c.f e * c.f' e with hEe
  set δ : (∀ i, G i) → ZMod p := S.α h P + S.α a P - S.α b P with hδ
  set r : (∀ i, G i) → ZMod p := δ - c.κ - c.θ - Ee with hr
  have hmovf : ∀ x : Λ, S.has x → IsFormOn p Finset.univ (S.α x P) := fun x hx =>
    movSpan_le_formsOn hPt.2.2 (hUf x hx) (S.hα x hx P hPl)
  have hmulf : ∀ {VA WA : Submodule (ZMod p) ((∀ i, G i) → ZMod p)}, VA ≤ formsOn p A →
      WA ≤ formsOn p Aᶜ → VA * WA ≤ formsOn p Finset.univ := fun hVA hWA =>
    Submodule.mul_le.2 fun v hv w hw =>
      Gen14.fo_mul disjoint_compl_right (Finset.union_compl A) (hVA hv) (hWA hw)
  have hNf : ∀ J, UNsp c.JN c.φN J ≤ formsOn p J := fun J => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact (show c.JN k = J from hk) ▸ (c.hN k).2
  have hθS : thetaSp S P A c.JN c.φN ≤ formsOn p Aᶜ := by
    refine sup_le (idl_le_formsOn S.hs.1 _) (iSup₂_le fun P'' hP'' => ?_)
    obtain ⟨hP''l, hAP''⟩ := Finset.mem_filter.1 hP''
    exact coSpan_le_formsOn hAP'' (htypes P'' (Finset.mem_of_mem_erase hP''l)).2.2
      fun J _ => hNf J
  have hκf : IsFormOn p Finset.univ c.κ :=
    hmulf (atomSup_le_formsOn hI₀f _) le_rfl c.hκ
  have hθf : IsFormOn p Finset.univ c.θ := hmulf le_rfl hθS c.hθ
  have hEf : IsFormOn p Finset.univ Ee := by
    have : IsFormOn p Finset.univ (fun x => ∑ e ∈ Finset.univ, (c.f e * c.f' e) x) :=
      Gen14.fo_sum Finset.univ (fun e => c.f e * c.f' e) fun e _ =>
        Gen14.fo_mul disjoint_compl_right (Finset.union_compl _) (c.hf e).2.2.1 (c.hf e).2.2.2
    refine Gen14.fo_ext this fun x => ?_
    simp [hEe, Finset.sum_apply]
  have hrf : IsFormOn p Finset.univ r :=
    Gen14.fo_sub (Gen14.fo_sub (Gen14.fo_sub (Gen14.fo_sub (Gen14.fo_add (hmovf h hh)
      (hmovf a ha)) (hmovf b hb)) hκf) hθf) hEf
  have hrv : ∀ x, InBox c.K x → r x = 0 := fun x hx => by
    have := c.hrel x hx
    simp only [hr, hδ, hEe, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
    rw [this]
    ring
  have htriI : atomSup (mval I₀ A) tri ≤ I := le_sup_right
  have hKtri : vanA p A c.K ≤ atomSup (mval I₀ A) tri :=
    le_atomSup (mval I₀ A) (a := MAtom.box c.K) (by simp [htri, triList])
  have hMr : ∀ x, InBox c.K x → MA A M r x = 0 := fun x hx =>
    MA_van A M (fun v hv => hMI v (htriI (hKtri hv))) hrf hrv hx
  have hMκ : MA A M c.κ = 0 := by
    have h1 := MA_mulSp A M (V' := ⊥) (atomSup_le_formsOn hI₀f _) le_rfl
      (fun v hv => by rw [hMI v (htriI hv)]; exact Submodule.zero_mem _) c.hκ
    rw [Submodule.bot_mul] at h1
    exact (Submodule.mem_bot _).1 h1
  have hg4 : MA A M c.θ ∈ Uh * thetaSp S P A c.JN c.φN :=
    MA_mulSp A M le_rfl hθS (fun v _ => hMh v) c.hθ
  have hg5e : MA A M Ee = ∑ e, MA A M (c.f e) * c.f' e := by
    rw [hEe, map_sum]
    exact Finset.sum_congr rfl fun e _ => MA_mul_right A M _ (c.hf e).1 (c.hf e).2.2.2
  have hg5 : PartitionRankLE p (MA A M Ee) c.n := by
    refine ⟨c.n, le_rfl, c.C, fun e => MA A M (c.f e), c.f', fun e =>
      ⟨hAne.mono (c.hf e).1, (c.hf e).2.1, MA_form (c.hf e).1 M hMf (c.hf e).2.2.1,
        (c.hf e).2.2.2⟩, fun x => ?_⟩
    rw [hg5e]
    simp [Finset.sum_apply]
  -- the decomposition of `α_h^P`
  have hδe : δ = r + c.κ + c.θ + Ee := by rw [hr]; abel
  have hMδ : MA A M δ = MA A M r + MA A M c.θ + MA A M Ee := by
    rw [hδe, map_add, map_add, map_add, hMκ, add_zero]
  have hid : S.α h P = MA A (LinearMap.id - M - ξ) (S.α h P) + MA A ξ (S.α h P) +
      MA A M δ - MA A M (S.α a P) := by
    have e1 : MA A M δ = MA A M (S.α h P) + MA A M (S.α a P) := by
      rw [hδ, map_sub, map_add, hb0, sub_zero]
    rw [MA_sub, MA_sub, MA_id, e1]
    abel
  -- the allowed space
  have hBK : B' ≤ c.K := inf_le_right
  have hBl : B' ≤ boxOf lh := inf_le_left
  have hatom : ∀ a' : MAtom p G, (∀ N, a' = MAtom.box N → B' ≤ N) →
      (∀ J n, a' = MAtom.low J n → LowOK p A J n → n ∈ U' J) →
      ∀ v ∈ mval I₀ A a', ∀ ρ ∈ coSpan p A P (S.U h), v * ρ ∈ allow p J' φ' 𝒯 U' B' := by
    intro a' hbox hlow v hv ρ hρ
    cases a' with
    | base =>
      refine allow_idl (idl_le_of_genLE hle _ ?_)
      have := mul_mem_idl (I := Finset.univ) (Finset.subset_univ A) (show v ∈ idl p _ A from hv)
        (ψ := ρ) (by
          have := hcoS h hh hρ
          rwa [← Finset.compl_eq_univ_sdiff])
      exact this
    | box N =>
      refine allow_van fun x hx => ?_
      have hv' : v ∈ vanA p A N := hv
      show v x * ρ x = 0
      rw [hv'.2 x fun i _ => hbox N rfl i (hx i), zero_mul]
    | low J n =>
      have hv' : v ∈ lowAt p A J n := hv
      unfold lowAt at hv'
      by_cases hok : LowOK p A J n
      · rw [if_pos hok] at hv'
        have hnU : n ∈ U' J := hlow J n rfl hok
        obtain ⟨ht, hs, hne, -, -, -⟩ := low_type hPt hA hok.1 hok.2.1
        have hin : insert J (P.erase A) ∈ 𝒯 :=
          Finset.mem_erase.2 ⟨hne, hup _ ht hs⟩
        have key : Submodule.span (ZMod p) {n} * formsOn p (A \ J) ≤
            (allow p J' φ' 𝒯 U' B').comap (LinearMap.mulRight (ZMod p) ρ) := by
          refine Submodule.mul_le.2 fun n' hn' w hw => ?_
          show n' * w * ρ ∈ allow p J' φ' 𝒯 U' B'
          have hn'U : n' ∈ U' J := by
            obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hn'
            exact Submodule.smul_mem _ _ hnU
          exact allow_mov hin (low_mov hPt hA hok.1 hok.2.1
            (fun X _ => hUU' X) hn'U hw hρ)
        exact key hv'
      · rw [if_neg hok] at hv'
        rw [(Submodule.mem_bot _).1 hv', zero_mul]
        exact Submodule.zero_mem _
  have hlist : ∀ l : List (MAtom p G), (∀ N, MAtom.box N ∈ l → B' ≤ N) →
      (∀ J n, MAtom.low J n ∈ l → LowOK p A J n → n ∈ U' J) →
      ∀ ρ ∈ coSpan p A P (S.U h),
        atomSup (mval I₀ A) l ≤ (allow p J' φ' 𝒯 U' B').comap (LinearMap.mulRight (ZMod p) ρ) :=
    fun l hbox hlow ρ hρ => atomSup_le _ fun a' ha' v hv =>
      hatom a' (fun N e => hbox N (e ▸ ha')) (fun J n e => hlow J n (e ▸ ha')) v hv ρ hρ
  have hIallow : I * coSpan p A P (S.U h) ≤ allow p J' φ' 𝒯 U' B' := by
    refine Submodule.mul_le.2 fun v hv ρ hρ => ?_
    have key : I ≤ (allow p J' φ' 𝒯 U' B').comap (LinearMap.mulRight (ZMod p) ρ) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · intro z hz
        show z * ρ ∈ allow p J' φ' 𝒯 U' B'
        refine allow_idl ?_
        exact mul_mem_idl (I := Finset.univ) (Finset.subset_univ A) (hZ hz) (ψ := ρ) (by
          have := hcoS h hh hρ
          rwa [← Finset.compl_eq_univ_sdiff])
      · exact hlist lh (fun N hN => hBl.trans (boxOf_le_of_mem hN))
          (fun J n hn hok => hLU' J (mem_lowSp hn hok)) ρ hρ
      · refine hlist tri (fun N hN => ?_) (fun J n hn hok => ?_) ρ hρ
        · rcases mem_triList hN with h1 | h1 | ⟨k, h1⟩
          · cases h1
          · cases h1
            exact hBK
          · cases h1
        · rcases mem_triList hn with h1 | h1 | ⟨k, h1⟩
          · cases h1
          · cases h1
          · cases h1
            exact hNU' _ (Submodule.subset_span ⟨k, rfl, rfl⟩)
    exact key hv
  have hθallow : Uh * thetaSp S P A c.JN c.φN ≤ allow p J' φ' 𝒯 U' B' := by
    refine Submodule.mul_le.2 fun u hu θ hθ => ?_
    have key : thetaSp S P A c.JN c.φN ≤
        (allow p J' φ' 𝒯 U' B').comap (LinearMap.mulLeft (ZMod p) u) := by
      refine sup_le ?_ (iSup₂_le fun P'' hP'' => ?_)
      · intro t ht
        show u * t ∈ allow p J' φ' 𝒯 U' B'
        refine allow_idl (idl_le_of_genLE hle _ ?_)
        have := mul_mem_idl (I := Finset.univ) (Finset.subset_univ Aᶜ) ht (ψ := u) (by
          have h1 : (Finset.univ : Finset (Fin d)) \ Aᶜ = A := by
            rw [← Finset.compl_eq_univ_sdiff, compl_compl]
          rw [h1]
          exact hUhf hu)
        have e : u * t = fun x => t x * u x := by
          funext x
          exact mul_comm _ _
        rw [e]
        exact this
      · obtain ⟨hP''l, hAP''⟩ := Finset.mem_filter.1 hP''
        intro t ht
        exact allow_mov hP''l (mul_coSpan_mem hAP'' (fun J _ => hNU' J) (hUU' A hu) ht)
    exact key hθ
  have hgall : MA A (LinearMap.id - M - ξ) (S.α h P) + MA A M c.θ - MA A M (S.α a P) ∈
      allow p J' φ' 𝒯 U' B' :=
    Submodule.sub_mem _ (Submodule.add_mem _ (hIallow hg1) (hθallow hg4)) (allow_idl hg3)
  obtain ⟨F1, hF1, α1, hα1, v1, hv1, hg⟩ := hgall
  have hprΞ : PartitionRankLE p (MA A ξ (S.α h P)) (finrank (ZMod p) Ξ) :=
    pr_of_mul hAne hAcne (hΞ.trans hUhf) (hcoS h hh) hg2
  refine ⟨B', U', S.F h + F1, S.E h + (MA A ξ (S.α h P) + MA A M Ee),
    fun Q => S.α h Q + α1 Q, S.cost h + (finrank (ZMod p) Ξ + c.n), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hBK.trans c.hK
  · exact (bcodimIn_inf_le _ _ Y).trans (Nat.add_le_add (bcodimIn_boxOf Y lh) le_rfl)
  · intro J hJ
    refine ⟨fun u hu => ?_, ?_⟩
    · have : U' J ≤ formsOn p J :=
        sup_le (sup_le (fun u hu => (S.hU h hh J hJ).1 u hu) (hNf J)) (lowSp_le_formsOn A J lh)
      exact this hu
    · have h1 := Submodule.finrank_add_le_finrank_add_finrank
        (S.U h J ⊔ UNsp c.JN c.φN J) (atomSup (atomLow (p := p) A J) lh)
      have h2 := Submodule.finrank_add_le_finrank_add_finrank (S.U h J) (UNsp c.JN c.φN J)
      have h3 := finrank_UNsp_le c.JN c.φN J
      have h4 := finrank_lowSp_le Y A J lh
      show finrank (ZMod p) ↥(S.U h J ⊔ UNsp c.JN c.φN J ⊔ atomSup (atomLow (p := p) A J) lh) ≤ _
      omega
  · exact Submodule.add_mem _ (idl_le_of_genLE hle _
      ((inIdealOf_iff_mem_idl _ _ _).1 (S.hF h hh))) hF1
  · exact pr_add (S.hE h hh) (pr_add hprΞ hg5)
  · have := hdim
    show S.cost h + (finrank (ZMod p) Ξ + c.n) + finrank (ZMod p) I ≤
      S.cost h + c.n + finrank (ZMod p) ↥((Uh ⊔ I) ⊓ (Ub ⊔ I))
    omega
  · intro Q hQ
    exact Submodule.add_mem _ (movSpan_mono Q (fun J _ => hUU' J)
      (S.hα h hh Q (Finset.mem_of_mem_erase hQ))) (hα1 Q hQ)
  · intro x hx
    have hxK : InBox c.K x := fun i => hBK i (hx i)
    have hrow := S.row h hh x fun i => (hBK.trans c.hK) i (hx i)
    rw [← Finset.add_sum_erase S.live (fun Q => S.α h Q x) hPl] at hrow
    have e1 : S.α h P x = MA A (LinearMap.id - M - ξ) (S.α h P) x + MA A ξ (S.α h P) x +
        (MA A M c.θ x + MA A M Ee x) - MA A M (S.α a P) x := by
      have h1 := congrFun hid x
      have h2 := congrFun hMδ x
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
      rw [hMr x hxK, zero_add] at h2
      rw [h2] at h1
      exact h1
    have e2 : MA A (LinearMap.id - M - ξ) (S.α h P) x + MA A M c.θ x - MA A M (S.α a P) x =
        F1 x + ∑ Q ∈ 𝒯, α1 Q x := by
      have h1 := congrFun hg x
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at h1
      rw [hv1 x hx, add_zero] at h1
      exact h1
    rw [hrow, e1]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    linear_combination e2

end Shift

end RestrictedKAP.PIT.Gen.US
