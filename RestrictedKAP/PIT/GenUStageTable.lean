module

public import RestrictedKAP.PIT.GenUStageShift

/-!
# The unary stage at general arity, part 3: the averaged stage ([U, Corollary 6.2])

[U] = `halving_UH.tex`, [H] = `halving_general.tex`.  No `sorry`.

* `Gen.UCertStmt p d` : **the certificate statement** ([U, Proposition 5.1]): constants
  `C_c, L_c ≥ 1`, `D₁ ≥ 0` such that for every state at a threshold `L ≥ L_c`, every live type `P`
  which is `⊴`-minimal with all larger types live, every block `A ∈ P` and every triangle
  `h, a, b = h + a` of the domain there is a certificate `US.TriCert S P A h a b C_c D₁`.
* `Gen.uStageStmt_of_cert` : `UCertStmt p d → UStageStmt p d`  ([U, Proposition 6.1] and
  [U, Corollary 6.2]: the native shift, the training modulo the moving ideals, the anchor, the
  fixed forms, the ledger and the decoder), with `A₁ = 1 + 3 C_c`.

The proof: `US.stage_state` builds the state of a training datum `(q, t)` and an anchor `a`
(the fixed forms are bases of the moving supports `U^A_{t_k}` and forms `v_k` on `A^c` with
`α_a^P = ∑ u_k v_k`; the ledger `RegOK` regularizes the extended list; the rows are those of
`US.shift_row`, on the box `B' ∩ Y(𝔏'')`).  The decoder is total: for a transcript outside the
domain it returns the state with the empty domain.  The transcript has `q_β` training labels
and the anchor, and the discrete component is the number `q ≤ q_β` of training labels used.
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
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply yBox_spec)
open RestrictedKAP.PIT.RanSteps.Three (cdim exists_anchor)
open RestrictedKAP.PIT.Thm14 (aSet aMin)

section Aux

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- `Y(𝔏') ≤ Y(𝔏)` for `𝔏 ⪯ 𝔏'`. -/
theorem yBox_le_of_genLE' {m m' : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} {J' : Fin m' → Finset (Fin d)}
    {φ' : Fin m' → (∀ i, G i) → ZMod p} (hP : ProperFactors p J φ)
    (hP' : ProperFactors p J' φ') (hle : GenLE p (gens J φ) (gens J' φ')) :
    yBox J' φ' ≤ yBox J φ := by
  intro u y hy
  have key : ∀ f ∈ idl p (gens J' φ') {u}, ∀ x : ∀ i, G i, x u ∈ yBox J' φ' u → f x = 0 := by
    intro f hf x hx
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, ⟨k, rfl⟩, hgI, ψ, hψ, rfl⟩ := hf
      have hk : J' k = {u} := (Finset.Nonempty.subset_singleton_iff (hP' k).1).1 hgI
      show φ' k x * ψ x = 0
      rw [yBox_spec hP' hk hx, zero_mul]
    | zero => rfl
    | add f g _ _ ihf ihg =>
      show f x + g x = 0
      rw [ihf, ihg, add_zero]
    | smul c f _ ih =>
      show c * f x = 0
      rw [ih, mul_zero]
  show unMap J φ u y = 0
  funext j
  have h1 := unMap_apply hP u (Function.update (0 : ∀ i, G i) u y) j
  rw [Function.update_self] at h1
  rw [h1]
  split_ifs with hj
  · have h2 : φ j ∈ idl p (gens J' φ') {u} := hj ▸ hle (J j, φ j) ⟨j, rfl⟩
    exact key _ h2 _ (by rw [Function.update_self]; exact hy)
  · rfl

theorem le_of_finBasis (U X : Submodule (ZMod p) ((∀ i, G i) → ZMod p))
    (h : ∀ k, ((Module.finBasis (ZMod p) U k : U) : (∀ i, G i) → ZMod p) ∈ X) : U ≤ X := by
  intro u hu
  have h1 := (Module.finBasis (ZMod p) U).sum_repr ⟨u, hu⟩
  have h3 := congrArg U.subtype h1
  rw [map_sum] at h3
  simp only [map_smul, Submodule.subtype_apply] at h3
  rw [← h3]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h k)

end Aux

/-! ### Transcripts -/

section Code

variable {p : ℕ} [Fact p.Prime] {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]

/-- The training labels of a transcript. -/
def trOf {N : ℕ} (c : (Fin (N + 1) → Λ) × Fin (N + 1)) : Fin c.2.val → Λ :=
  fun k => c.1 ⟨k.val, k.2.trans c.2.2⟩

/-- The anchor of a transcript. -/
def anOf {N : ℕ} (c : (Fin (N + 1) → Λ) × Fin (N + 1)) : Λ := c.1 (Fin.last N)

/-- A transcript with a given set of training labels and a given anchor. -/
theorem exists_code {α : Type} [CompleteLattice α] (U : Λ → α) (N : ℕ)
    (𝒦 : Submodule (ZMod p) Λ) (s : Finset 𝒦) (hs : s.card ≤ N) (a : Λ) :
    ∃ c : (Fin (N + 1) → Λ) × Fin (N + 1), anOf c = a ∧ c.2.val = s.card ∧
      (∀ k, trOf c k ∈ 𝒦) ∧ (⨆ k, U (trOf c k)) = ⨆ i ∈ s, U (i : Λ) := by
  classical
  have e := s.equivFin
  set t : Fin (N + 1) → Λ := fun k => if k = Fin.last N then a else
    if h : k.val < s.card then ((e.symm ⟨k.val, h⟩ : s) : Λ) else 0 with ht
  have htr : ∀ k : Fin s.card,
      trOf ((t, ⟨s.card, Nat.lt_succ_of_le hs⟩) : (Fin (N + 1) → Λ) × Fin (N + 1)) k =
        ((e.symm k : s) : Λ) := by
    intro k
    have hne : (⟨k.val, k.2.trans (Nat.lt_succ_of_le hs)⟩ : Fin (N + 1)) ≠ Fin.last N := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_last] at this
      have := k.2
      omega
    show t ⟨k.val, _⟩ = _
    simp only [ht, hne, if_false, k.2, dif_pos, Fin.eta]
  refine ⟨(t, ⟨s.card, Nat.lt_succ_of_le hs⟩), ?_, rfl, fun k => ?_, ?_⟩
  · show t (Fin.last N) = a
    simp [ht]
  · have := htr k
    rw [this]
    exact (e.symm k).1.2
  · apply le_antisymm
    · refine iSup_le fun k => ?_
      have := htr k
      rw [this]
      exact le_iSup₂ (f := fun (i : 𝒦) (_ : i ∈ s) => U (i : Λ)) (e.symm k).1 (e.symm k).2
    · refine iSup₂_le fun i hi => ?_
      have := htr (e ⟨i, hi⟩)
      rw [Equiv.symm_apply_apply] at this
      exact le_iSup_of_le (e ⟨i, hi⟩) (le_of_eq (by rw [this]))

end Code

/-! ### The state of a training datum and an anchor -/

section Stage

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}

open Classical in
/-- The atoms of the moving ideal of the triangle `h, h' - h, h'`. -/
def triL (S : UState T J₀ φ₀ L) {P : Finset (Finset (Fin d))} {A : Finset (Fin d)}
    {Cc D₁ : ℝ}
    (pc : ∀ h h', S.has h → S.has (h' - h) → S.has h' → TriCert S P A h (h' - h) h' Cc D₁)
    (h h' : Λ) : List (MAtom p G) :=
  if hyp : S.has h ∧ S.has (h' - h) ∧ S.has h' then
    triList (pc h h' hyp.1 hyp.2.1 hyp.2.2).K (pc h h' hyp.1 hyp.2.1 hyp.2.2).JN
      (pc h h' hyp.1 hyp.2.1 hyp.2.2).φN
  else []

/-- The ideal `Z + 𝔪_h + 𝔪_{h,h'}` of the shift of the pair `h, h'`. -/
def gI (S : UState T J₀ φ₀ L) {P : Finset (Finset (Fin d))} (A : Finset (Fin d)) {Cc D₁ : ℝ}
    (pc : ∀ h h', S.has h → S.has (h' - h) → S.has h' → TriCert S P A h (h' - h) h' Cc D₁)
    (Zc : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) (lm : Λ → List (MAtom p G)) (h h' : Λ) :
    Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
  Zc ⊔ atomSup (mval (idl p (gens S.J S.φ) A) A) (lm h) ⊔
    atomSup (mval (idl p (gens S.J S.φ) A) A) (triL S pc h h')

/-- `𝔤(h, h') = dim (Ū_h ∩ Ū_{h'})` modulo `Z + 𝔪_h + 𝔪_{h,h'}` ([U, Proposition 6.1]). -/
def gG (S : UState T J₀ φ₀ L) {P : Finset (Finset (Fin d))} (A : Finset (Fin d)) {Cc D₁ : ℝ}
    (pc : ∀ h h', S.has h → S.has (h' - h) → S.has h' → TriCert S P A h (h' - h) h' Cc D₁)
    (Zc : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) (lm : Λ → List (MAtom p G)) (h h' : Λ) : ℕ :=
  finrank (ZMod p) ↥((S.U h A ⊔ gI S A pc Zc lm h h') ⊓ (S.U h' A ⊔ gI S A pc Zc lm h h')) -
    finrank (ZMod p) ↥(gI S A pc Zc lm h h')

theorem atomWt_triL_le (S : UState T J₀ φ₀ L) {P : Finset (Finset (Fin d))}
    {A : Finset (Fin d)} {Cc D₁ : ℝ} (hD₁ : 0 ≤ D₁) (hR : 0 ≤ S.cap)
    (pc : ∀ h h', S.has h → S.has (h' - h) → S.has h' → TriCert S P A h (h' - h) h' Cc D₁)
    (h h' : Λ) : atomWt (mwt (yBox S.J S.φ)) (triL S pc h h') ≤ ⌊D₁ * S.cap⌋₊ := by
  classical
  unfold triL
  split_ifs with hyp
  · rw [atomWt_triList]
    refine Nat.le_floor ?_
    have := (pc h h' hyp.1 hyp.2.1 hyp.2.2).hsize
    push_cast
    exact this
  · exact Nat.zero_le _

/-- The index type of the fixed forms of a stage. -/
abbrev DIdx (S : UState T J₀ φ₀ L) (A : Finset (Fin d)) {q : ℕ} (tr : Fin q → Λ) (a : Λ) :
    Type :=
  (Σ k : Fin q, Fin (finrank (ZMod p) (S.U (tr k) A))) ⊕ Fin (finrank (ZMod p) (S.U a A))

/-- The supports of the fixed forms of a stage. -/
def dJ (S : UState T J₀ φ₀ L) (A : Finset (Fin d)) {q : ℕ} (tr : Fin q → Λ) (a : Λ) :
    DIdx S A tr a → Finset (Fin d) :=
  Sum.elim (fun _ => A) (fun _ => Aᶜ)

/-- The fixed forms of a stage: bases of the moving supports of the training labels on the
block `A`, and the anchor forms on `A^c`. -/
def dφ (S : UState T J₀ φ₀ L) (A : Finset (Fin d)) {q : ℕ} (tr : Fin q → Λ) (a : Λ)
    (v : Fin (finrank (ZMod p) (S.U a A)) → (∀ i, G i) → ZMod p) :
    DIdx S A tr a → (∀ i, G i) → ZMod p :=
  Sum.elim (fun x => ((Module.finBasis (ZMod p) (S.U (tr x.1) A) x.2 : S.U (tr x.1) A) :
    (∀ i, G i) → ZMod p)) v

/-- **The state of a training datum `(q, t)` and an anchor `a`** ([U, Proposition 6.1] for all
labels, followed by the ledger, [U, Corollary 6.2]). -/
theorem stage_state {ω : ℝ} (hreg : RegOK p d L ω) (hω : 1 ≤ ω) (S : UState T J₀ φ₀ L)
    {P : Finset (Finset (Fin d))} {A : Finset (Fin d)} (hPl : P ∈ S.live) (hA : A ∈ P)
    (htypes : ∀ P' ∈ S.live, IsType d P')
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live) (hR : 0 ≤ S.cap) {Cc D₁ : ℝ}
    (hD₁ : 0 ≤ D₁)
    (pc : ∀ h h', S.has h → S.has (h' - h) → S.has h' → TriCert S P A h (h' - h) h' Cc D₁)
    (qβ : ℕ) {q : ℕ} (hq : q ≤ qβ) (tr : Fin q → Λ) (a : Λ) (htr : ∀ k, S.has (tr k))
    (ha : S.has a) (lm : Λ → List (MAtom p G))
    (hlm : ∀ h, atomWt (mwt (yBox S.J S.φ)) (lm h) ≤ q * ⌊D₁ * S.cap⌋₊) :
    ∃ S' : UState T J₀ φ₀ L, S'.live = S.live.erase P ∧
      S'.cap = (1 + ((qβ : ℝ) + 1) * D₁) * S.cap ∧
      (∀ h, S'.has h ↔ (S.has h ∧ S.has (h + a))) ∧
      wlen ω S'.J ≤ wlen ω S.J + ((qβ : ℝ) + 1) * S.cap * ω ^ (d - 2) ∧
      ∀ h, S.has h → S.has (h + a) →
        (S'.cost h : ℝ) ≤ S.cost h + Cc * (S.cost h + S.cost a + S.cost (h + a) + S.cap / L) +
          gG S A pc (⨆ k, S.U (tr k) A) lm h (h + a) := by
  classical
  have hPt : IsType d P := htypes P hPl
  have hAb : IsBlock d A := hPt.2.1 A hA
  have hAne : A.Nonempty := Finset.card_pos.1 (by have := hAb.1; omega)
  have hAcc : Aᶜ.card = d - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hAcne : Aᶜ.Nonempty := by
    rw [← Finset.card_pos, hAcc]
    have := hAb.2
    omega
  set Zc : Submodule (ZMod p) ((∀ i, G i) → ZMod p) := ⨆ k, S.U (tr k) A with hZc
  have hUf : ∀ (x : Λ), S.has x → ∀ J ∈ P, S.U x J ≤ formsOn p J := fun x hx J hJ u hu =>
    (S.hU x hx J (hPt.2.1 J hJ)).1 u hu
  have hcoSa : coSpan p A P (S.U a) ≤ formsOn p Aᶜ :=
    coSpan_le_formsOn hA hPt.2.2 fun J hJ => hUf a ha J (Finset.mem_of_mem_erase hJ)
  -- the anchor forms
  obtain ⟨v, hv, hαa⟩ := exists_mul_expand (S.U a A) (coSpan p A P (S.U a))
    (movSpan_le_mul hA _ (S.hα a ha P hPl))
  -- the fixed forms and the ledger
  have hD : ∀ k : DIdx S A tr a, (dJ S A tr a k).Nonempty ∧ (dJ S A tr a k)ᶜ.Nonempty ∧
      IsFormOn p (dJ S A tr a k) (dφ S A tr a v k) := by
    rintro (x | k)
    · exact ⟨hAne, hAcne, hUf _ (htr x.1) A hA (Subtype.coe_prop _)⟩
    · refine ⟨hAcne, ?_, hcoSa (hv k)⟩
      show (Aᶜ)ᶜ.Nonempty
      rw [compl_compl]
      exact hAne
  obtain ⟨m', J', φ', hs', hG, hw⟩ := hreg G _ (extJ S.J (dJ S A tr a))
    (extφ S.φ (dφ S A tr a v)) (proper_ext S.hs.1 hD)
  have hleS : GenLE p (gens S.J S.φ) (gens J' φ') := genLE_trans (genLE_ext _ _) hG
  have hZ : Zc ≤ idl p (gens J' φ') A := by
    refine iSup_le fun k => le_of_finBasis _ _ fun e => ?_
    have h1 := gens_ext_new (J := S.J) (φ := S.φ) (dJ S A tr a) (dφ S A tr a v)
      (Sum.inl ⟨k, e⟩)
    exact idl_le_of_genLE hG A (gen_mem (S := gens _ _) (g := (dJ S A tr a (Sum.inl ⟨k, e⟩),
      dφ S A tr a v (Sum.inl ⟨k, e⟩))) h1)
  set VD : Submodule (ZMod p) ((∀ i, G i) → ZMod p) := Submodule.span (ZMod p) (Set.range v)
    with hVDdef
  have hVDf : VD ≤ formsOn p Aᶜ := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact hcoSa (hv k))
  have hVD : ∀ u, IsFormOn p A u → ∀ w ∈ VD, u * w ∈ idl p (gens J' φ') Finset.univ := by
    intro u hu w hw
    have key : VD ≤ (idl p (gens J' φ') Finset.univ).comap (LinearMap.mulLeft (ZMod p) u) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      show u * v k ∈ idl p (gens J' φ') Finset.univ
      have h1 := gens_ext_new (J := S.J) (φ := S.φ) (dJ S A tr a) (dφ S A tr a v) (Sum.inr k)
      have h2 : v k ∈ idl p (gens (extJ S.J (dJ S A tr a)) (extφ S.φ (dφ S A tr a v))) Aᶜ :=
        gen_mem (S := gens _ _) (g := (dJ S A tr a (Sum.inr k), dφ S A tr a v (Sum.inr k))) h1
      have h3 := mul_mem_idl (I := Finset.univ) (Finset.subset_univ Aᶜ) h2 (ψ := u) (by
        have e1 : (Finset.univ : Finset (Fin d)) \ Aᶜ = A := by
          rw [← Finset.compl_eq_univ_sdiff, compl_compl]
        rw [e1]
        exact hu)
      have e : u * v k = fun x => v k x * u x := by
        funext x
        exact mul_comm _ _
      rw [e]
      exact idl_le_of_genLE hG _ h3
    exact key hw
  have hancA : S.α a P ∈ formsOn p A * VD := by
    rw [hαa]
    exact Submodule.sum_mem _ fun k _ => Submodule.mul_mem_mul
      (hUf a ha A hA (Subtype.coe_prop _)) (Submodule.subset_span ⟨k, rfl⟩)
  -- the rows
  have hDfl : ((⌊D₁ * S.cap⌋₊ : ℕ) : ℝ) ≤ D₁ * S.cap := Nat.floor_le (mul_nonneg hD₁ hR)
  have hqr : (q : ℝ) ≤ qβ := by exact_mod_cast hq
  have rows : ∀ h : Λ, ∃ (B' : Box p G)
      (U' : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p))
      (F' E' : (∀ i, G i) → ZMod p) (α' : Finset (Finset (Fin d)) → (∀ i, G i) → ZMod p)
      (m1 : ℕ), S.has h ∧ S.has (h + a) →
      (B' ≤ S.B h ∧ (bcodimIn B' (yBox S.J S.φ) : ℝ) ≤ ((qβ : ℝ) * D₁ + D₁) * S.cap ∧
        (∀ J, IsBlock d J → (∀ u ∈ U' J, IsFormOn p J u) ∧
          (finrank (ZMod p) (U' J) : ℝ) ≤ (1 + ((qβ : ℝ) + 1) * D₁) * S.cap) ∧
        F' ∈ idl p (gens J' φ') Finset.univ ∧ PartitionRankLE p E' m1 ∧
        (m1 : ℝ) ≤ S.cost h + Cc * (S.cost h + S.cost a + S.cost (h + a) + S.cap / L) +
          gG S A pc Zc lm h (h + a) ∧
        (∀ P'' ∈ S.live.erase P, α' P'' ∈ movSpan p P'' U') ∧
        ∀ x, InBox B' x → T h x = F' x + E' x + ∑ P'' ∈ S.live.erase P, α' P'' x) := by
    intro h
    by_cases hyp : S.has h ∧ S.has (h + a)
    · obtain ⟨hh, hb⟩ := hyp
      have e : h + a - h = a := add_sub_cancel_left h a
      have ha' : S.has (h + a - h) := by rw [e]; exact ha
      have hanc' : S.α (h + a - h) P ∈ formsOn p A * VD := by rw [e]; exact hancA
      have ecost : S.cost (h + a - h) = S.cost a := by rw [e]
      obtain ⟨B', U', F', E', α', m1, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        shift_row S hPl hA htypes hup hh ha' hb (pc h (h + a) hh ha' hb) (lm h) Zc J' φ' hleS hZ
          VD hVDf hVD hanc'
      have hsz := (pc h (h + a) hh ha' hb).hsize
      have hn := (pc h (h + a) hh ha' hb).hn
      rw [ecost] at hn
      have hlmr : ((atomWt (mwt (yBox S.J S.φ)) (lm h) : ℕ) : ℝ) ≤ (qβ : ℝ) * (D₁ * S.cap) := by
        have h9 : ((atomWt (mwt (yBox S.J S.φ)) (lm h) : ℕ) : ℝ) ≤
            (q : ℝ) * ((⌊D₁ * S.cap⌋₊ : ℕ) : ℝ) := by exact_mod_cast hlm h
        have h10 : (q : ℝ) * ((⌊D₁ * S.cap⌋₊ : ℕ) : ℝ) ≤ (qβ : ℝ) * (D₁ * S.cap) :=
          mul_le_mul hqr hDfl (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      have hbc0 : (0 : ℝ) ≤ (bcodimIn (pc h (h + a) hh ha' hb).K (yBox S.J S.φ) : ℝ) :=
        Nat.cast_nonneg _
      have hnN0 : (0 : ℝ) ≤ ((pc h (h + a) hh ha' hb).nN : ℝ) := Nat.cast_nonneg _
      refine ⟨B', U', F', E', α', m1, fun _ => ⟨h1, ?_, fun J hJ => ⟨(h3 J hJ).1, ?_⟩, h4, h5,
        ?_, h7, h8⟩⟩
      · have h2' : (bcodimIn B' (yBox S.J S.φ) : ℝ) ≤
            (atomWt (mwt (yBox S.J S.φ)) (lm h) : ℝ) +
              (bcodimIn (pc h (h + a) hh ha' hb).K (yBox S.J S.φ) : ℝ) := by exact_mod_cast h2
        nlinarith
      · have h3' : (finrank (ZMod p) (U' J) : ℝ) ≤ (finrank (ZMod p) (S.U h J) : ℝ) +
            ((pc h (h + a) hh ha' hb).nN : ℝ) + (atomWt (mwt (yBox S.J S.φ)) (lm h) : ℝ) := by
          exact_mod_cast (h3 J hJ).2
        have h11 := (S.hU h hh J hJ).2
        nlinarith
      · have etri : triL S pc h (h + a) = triList (pc h (h + a) hh ha' hb).K
            (pc h (h + a) hh ha' hb).JN (pc h (h + a) hh ha' hb).φN := by
          unfold triL
          rw [dif_pos ⟨hh, ha', hb⟩]
        have h6' : m1 ≤ S.cost h + (pc h (h + a) hh ha' hb).n + gG S A pc Zc lm h (h + a) := by
          unfold gG gI
          rw [etri]
          omega
        have h6r : (m1 : ℝ) ≤ (S.cost h : ℝ) + ((pc h (h + a) hh ha' hb).n : ℝ) +
            (gG S A pc Zc lm h (h + a) : ℝ) := by exact_mod_cast h6'
        linarith
    · exact ⟨fun _ => ⊤, fun _ => ⊥, 0, 0, fun _ => 0, 0, fun h' => absurd h' hyp⟩
  choose Bn Un Fn En αn mn hrow using rows
  have hYY : yBox J' φ' ≤ yBox S.J S.φ := yBox_le_of_genLE' S.hs.1 hs'.1 hleS
  have hcapeq : (1 + ((qβ : ℝ) + 1) * D₁) * S.cap = S.cap + ((qβ : ℝ) * D₁ + D₁) * S.cap := by
    ring
  refine ⟨{ m := m', J := J', φ := φ', hs := hs', hle := genLE_trans S.hle hleS,
            live := S.live.erase P, cap := (1 + ((qβ : ℝ) + 1) * D₁) * S.cap,
            has := fun h => S.has h ∧ S.has (h + a),
            B := fun h => Bn h ⊓ yBox J' φ', U := Un, F := Fn, E := En, α := αn, cost := mn,
            hB := ?_, hU := ?_, hF := ?_, hE := ?_, hα := ?_, row := ?_ },
    rfl, rfl, fun h => Iff.rfl, ?_, ?_⟩
  · intro h hh
    obtain ⟨h1, h2, -⟩ := hrow h hh
    refine ⟨inf_le_right, ?_⟩
    have h3 : ((bcodimIn (Bn h ⊓ yBox J' φ') (yBox J' φ') : ℕ) : ℝ) ≤
        (bcodimIn (Bn h) (yBox S.J S.φ) : ℝ) := by
      exact_mod_cast bcodimIn_transfer (Bn h) hYY
    rw [hcapeq]
    linarith
  · intro h hh J hJ
    exact (hrow h hh).2.2.1 J hJ
  · intro h hh
    exact (inIdealOf_iff_mem_idl _ _ _).2 (hrow h hh).2.2.2.1
  · intro h hh
    exact (hrow h hh).2.2.2.2.1
  · intro h hh P'' hP''
    exact (hrow h hh).2.2.2.2.2.2.1 P'' hP''
  · intro h hh x hx
    exact (hrow h hh).2.2.2.2.2.2.2 x fun i => (hx i).1
  · show wlen ω J' ≤ _
    refine hw.trans ?_
    rw [wlen_ext]
    have h1 : ∑ k : DIdx S A tr a, ω ^ ((dJ S A tr a k).card - 1) ≤
        ∑ _k : DIdx S A tr a, ω ^ (d - 2) := by
      refine Finset.sum_le_sum fun k _ => pow_le_pow_right₀ hω ?_
      rcases k with x | k
      · show A.card - 1 ≤ d - 2
        have := hAb.2
        omega
      · show Aᶜ.card - 1 ≤ d - 2
        rw [hAcc]
        have := hAb.1
        omega
    have h2 : (Fintype.card (DIdx S A tr a) : ℝ) ≤ ((qβ : ℝ) + 1) * S.cap := by
      have e1 : Fintype.card (DIdx S A tr a) =
          ∑ k : Fin q, finrank (ZMod p) (S.U (tr k) A) + finrank (ZMod p) (S.U a A) := by
        simp [DIdx, Fintype.card_sum, Fintype.card_sigma]
      rw [e1]
      push_cast
      have h3 : ∑ k : Fin q, (finrank (ZMod p) (S.U (tr k) A) : ℝ) ≤ ∑ _k : Fin q, S.cap :=
        Finset.sum_le_sum fun k _ => (S.hU (tr k) (htr k) A hAb).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 := (S.hU a ha A hAb).2
      nlinarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h5 : (0 : ℝ) ≤ ω ^ (d - 2) := by positivity
    nlinarith
  · intro h hh hb
    exact (hrow h ⟨hh, hb⟩).2.2.2.2.2.1

end Stage

end RestrictedKAP.PIT.Gen.US

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.Gen.US
open RestrictedKAP.PIT.Thm14S16 (yBox)
open RestrictedKAP.PIT.RanSteps.Three (cdim exists_anchor)
open RestrictedKAP.PIT.Thm14 (aSet aMin)

/-- **The certificate statement** ([U, Proposition 5.1], in the form used by the stage; see
`US.TriCert`).  Constants `C_c, L_c ≥ 1`, `D₁ ≥ 0` depending on `p, d` only. -/
def UCertStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ Cc Lc D₁ : ℝ, 1 ≤ Cc ∧ 1 ≤ Lc ∧ 0 ≤ D₁ ∧
    ∀ L : ℝ, Lc ≤ L →
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
        (S : UState T J₀ φ₀ L) (P : Finset (Finset (Fin d))),
        (∀ P' ∈ S.live, IsType d P') → P ∈ S.live →
        (∀ P' ∈ S.live, Shrinks P' P → P' = P) →
        (∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live) → 0 ≤ S.cap →
        ∀ A ∈ P, ∀ h a b : Λ, S.has h → S.has a → S.has b → b = h + a →
          Nonempty (TriCert S P A h a b Cc D₁)

/-- **[U, Corollary 6.2] from the certificate** ([U, Proposition 5.1]). -/
theorem uStageStmt_of_cert {p d : ℕ} [Fact p.Prime] (hcert : UCertStmt p d) :
    UStageStmt p d := by
  classical
  obtain ⟨Cc, Lc, D₁, hCc, hLc, hD₁, hcert⟩ := hcert
  refine ⟨1 + 3 * Cc, Cc, Lc, D₁, by linarith, by linarith, hLc, hD₁, ?_⟩
  intro β hβ hβ1 L ω hL hω hreg G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ S P htypes hPl hmin hup hR
  have hPt : IsType d P := htypes P hPl
  obtain ⟨A, hA⟩ := hPt.1
  have hAb : IsBlock d A := hPt.2.1 A hA
  have pc : ∀ h h', S.has h → S.has (h' - h) → S.has h' → TriCert S P A h (h' - h) h' Cc D₁ :=
    fun h h' h1 h2 h3 => Classical.choice (hcert L hL G Λ T hT m₀ J₀ φ₀ S P htypes hPl hmin hup
      hR A hA h (h' - h) h' h1 h2 h3 (by abel))
  set qβ : ℕ := ⌈1 / β⌉₊ with hqβ
  set I₀ : Submodule (ZMod p) ((∀ i, G i) → ZMod p) := idl p (gens S.J S.φ) A with hI₀
  set D : ℕ := ⌊D₁ * S.cap⌋₊ with hDdef
  set R₀ : ℕ := ⌊S.cap⌋₊ with hR₀
  -- the minimizers of the training
  have hmin_ex : ∀ (Zc : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) (u : ℕ) (h : Λ),
      ∃ l : List (MAtom p G),
        atomCost (mval I₀ A) (mwt (yBox S.J S.φ)) (atomSup (mval I₀ A) l) ≤ u ∧
        atomWt (mwt (yBox S.J S.φ)) l ≤ u ∧
        cdim (S.U h A) (Zc ⊔ atomSup (mval I₀ A) l) =
          aMin (atomFam (mval I₀ A)) (atomCost (mval I₀ A) (mwt (yBox S.J S.φ))) u (S.U h A)
            Zc := by
    intro Zc u h
    obtain ⟨m, hm, hbm, hcm⟩ := exists_minimizer (atomFam (mval I₀ A))
      (atomCost (mval I₀ A) (mwt (yBox S.J S.φ))) (atomFam_bot _) (atomCost_bot _ _) u
      (S.U h A) Zc
    obtain ⟨l, rfl, hl⟩ := atomFam_spec (mval I₀ A) (mwt (yBox S.J S.φ)) hm
    exact ⟨l, hbm, by rw [hl]; exact hbm, hcm⟩
  choose lmin hlmin1 hlmin2 hlmin3 using hmin_ex
  -- the decoder
  have hdec : ∀ c : (Fin (qβ + 1) → Λ) × Fin (qβ + 1), ∃ S' : UState T J₀ φ₀ L,
      S'.live = S.live.erase P ∧ S'.cap = (1 + ((qβ : ℝ) + 1) * D₁) * S.cap ∧
      ((∀ k, S.has (trOf c k)) → S.has (anOf c) →
        (∀ h, S'.has h ↔ (S.has h ∧ S.has (h + anOf c))) ∧
        wlen ω S'.J ≤ wlen ω S.J + ((qβ : ℝ) + 1) * S.cap * ω ^ (d - 2) ∧
        ∀ h, S.has h → S.has (h + anOf c) →
          (S'.cost h : ℝ) ≤ S.cost h +
            Cc * (S.cost h + S.cost (anOf c) + S.cost (h + anOf c) + S.cap / L) +
            gG S A pc (⨆ k, S.U (trOf c k) A)
              (lmin (⨆ k, S.U (trOf c k) A) (c.2.val * D)) h (h + anOf c)) := by
    intro c
    by_cases hok : (∀ k, S.has (trOf c k)) ∧ S.has (anOf c)
    · obtain ⟨S', h1, h2, h3, h4, h5⟩ := stage_state hreg hω S hPl hA htypes hup hR hD₁ pc qβ
        (Nat.lt_succ_iff.1 c.2.2) (trOf c) (anOf c) hok.1 hok.2
        (lmin (⨆ k, S.U (trOf c k) A) (c.2.val * D)) (fun h => hlmin2 _ _ h)
      exact ⟨S', h1, h2, fun _ _ => ⟨h3, h4, h5⟩⟩
    · exact ⟨{ S with live := S.live.erase P, cap := (1 + ((qβ : ℝ) + 1) * D₁) * S.cap,
                      has := fun _ => False, hB := fun _ h => h.elim, hU := fun _ h => h.elim,
                      hF := fun _ h => h.elim, hE := fun _ h => h.elim,
                      hα := fun _ h => h.elim, row := fun _ h => h.elim },
        rfl, rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hok⟩
  choose nxt hnl hnc hnx using hdec
  refine ⟨nxt, fun c => ⟨hnl c, hnc c⟩, ?_⟩
  intro 𝒦 _ h𝒦
  -- training
  have hUR : ∀ i : 𝒦, finrank (ZMod p) (S.U (i : Λ) A) ≤ R₀ := fun i =>
    Nat.le_floor (S.hU i (h𝒦 i i.2) A hAb).2
  obtain ⟨s, hscard, htrain⟩ := train_ideals' (atomFam (mval I₀ A))
    (atomCost (mval I₀ A) (mwt (yBox S.J S.φ))) (atomFam_bot _) (atomCost_bot _ _)
    (fun m hm m' hm' => atomFam_sup _ _ hm hm') (fun i : 𝒦 => S.U (i : Λ) A) R₀ hUR β hβ D
  set Zs : Submodule (ZMod p) ((∀ i, G i) → ZMod p) := ⨆ k ∈ s, S.U (k : Λ) A with hZs
  set lm : Λ → List (MAtom p G) := lmin Zs (s.card * D) with hlm
  have hg : ∑ h : 𝒦, ∑ h' : 𝒦, (gG S A pc Zs lm h h' : ℝ) ≤
      β * R₀ * (Fintype.card 𝒦 : ℝ) ^ 2 :=
    htrain (fun i => atomSup (mval I₀ A) (lm i))
      (fun i => ⟨atomFam_mem _ _, hlmin1 Zs _ i, hlmin3 Zs _ i⟩)
      (fun i j => atomSup (mval I₀ A) (triL S pc i j))
      (fun i j => ⟨atomFam_mem _ _, (atomCost_le _ _ _).trans (atomWt_triL_le S hD₁ hR pc i j)⟩)
  -- the anchor
  obtain ⟨a, ha𝒦, hanch⟩ := exists_anchor (F := ZMod p) 𝒦 (fun h => Cc * (S.cost h : ℝ))
    (fun h h' => (gG S A pc Zs lm h h' : ℝ)) (β * R₀) hg
  -- the transcript
  obtain ⟨c, hca, hcq, hctr, hcZ⟩ := exists_code (p := p) (fun x : Λ => S.U x A) qβ 𝒦 s hscard a
  have key := hnx c (fun k => h𝒦 _ (hctr k)) (by rw [hca]; exact h𝒦 a ha𝒦)
  rw [hcZ, hcq, hca] at key
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨c, fun h hh => (k1 h).2 ⟨h𝒦 h hh, h𝒦 _ (𝒦.add_mem hh ha𝒦)⟩, k2, ?_⟩
  have hsum : ∑ h : 𝒦, ((nxt c).cost h : ℝ) ≤ ∑ h : 𝒦, ((1 + Cc) * (S.cost h : ℝ) +
      (Cc * (S.cost a : ℝ) + Cc * (S.cost ((h : Λ) + a) : ℝ) +
        (gG S A pc Zs lm h ((h : Λ) + a) : ℝ)) + Cc * (S.cap / L)) := by
    refine Finset.sum_le_sum fun h _ => ?_
    have := k3 h (h𝒦 h h.2) (h𝒦 _ (𝒦.add_mem h.2 ha𝒦))
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum] at hanch
  have hR₀le : (R₀ : ℝ) ≤ S.cap := Nat.floor_le hR
  have hcard0 : (0 : ℝ) ≤ (Fintype.card 𝒦 : ℝ) := Nat.cast_nonneg _
  have h1 : β * (R₀ : ℝ) * (Fintype.card 𝒦 : ℝ) ≤ β * S.cap * (Fintype.card 𝒦 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₀le hβ.le) hcard0
  have e2 : Cc * S.cap / L = Cc * (S.cap / L) := mul_div_assoc _ _ _
  rw [e2]
  linarith

end RestrictedKAP.PIT.Gen
