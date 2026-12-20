module

public import RestrictedKAP.PIT.GenCoreLin

/-!
# `CoreStmt`: capture in the internal language, and the states of the cleaning

Reference: [G] = `thm14_general.tex`, §7 (Hypothesis 7.1, Definition 7.2, Proposition 7.3).

* more ideal calculus: `idl_smul`, `idl_sub`, `idl_gen`, `idl_reindex`, `idl_of_gens`, and the
  sets `Mid` ("a combination of the generators `T` plus an element of an ideal");
* `CapI p ι q L C` : **[G, Hypothesis 7.1] (`Cap_q`, adjoining form) in the language of
  `GenThm14Elem.lean`**, for a support `A` of size `q` of a list on the slots `ι`: a finite family
  of forms on `A` all of whose combinations have relative rank `≤ r` modulo the strictly lower
  ideal (slopes `≥ L` at the supports `A' ⊊ A`) lies, on a sub-box `K'` (changed only in the
  slots of `A`), in the strictly lower ideal enlarged by `m` new forms on supports `⊊ A` of size
  `≥ 2`; `codim + m ≤ C r`;
* `CSt` : a state of the cleaning algorithm: a box `K`, the set `So` of surviving old generators
  (a *subset* of the old list: the complements of [G] are chosen as coordinate subspaces, see
  `exists_pivots`), and a list of new forms with the active ones `Sn`;
* `Good` : the invariants (c2), (c3), (c4) of [G, Definition 7.2] and the ledger, in the form
  of a potential: `codim(K ≤ Y) + ∑_{new} b^{|support|} ≤ b^M (N + #lost)`, `b = 1 + C L`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim)

section IdealMore

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ κ' : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}
  {J' : κ' → Finset ι} {g' : κ' → (∀ i, G i) → ZMod p} {S' : Finset κ'} {A : Finset ι}
  {Y Y' : Bx p G}

theorem idl_smul {α : (∀ i, G i) → ZMod p} (c : ZMod p) (h : α ∈ Idl J g S A Y) :
    (fun x => c * α x) ∈ Idl J g S A Y := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine ⟨fun k x => c * ψ k x, fun k hk hkA => fo_smul c (hψ k hk hkA), fun x hx => ?_⟩
  beta_reduce
  rw [hα x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem idl_sub {α α' : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y)
    (h' : α' ∈ Idl J g S A Y) : (fun x => α x - α' x) ∈ Idl J g S A Y :=
  idl_congr (idl_add h (idl_smul (-1) h')) fun x _ => by ring

/-- A generator lies in the ideal in its own degree. -/
theorem idl_gen {k : κ} (hk : k ∈ S) : g k ∈ Idl J g S (J k) Y :=
  idl_congr (idl_term (ψ := fun _ => 1) hk (Finset.Subset.refl _)
    (fo_congr (Finset.sdiff_self _).symm (fo_const 1))) fun x _ => by ring

/-- Re-indexing of the generators. -/
theorem idl_reindex (e : κ → κ')
    (he : ∀ k ∈ S, J k ⊆ A → e k ∈ S' ∧ J' (e k) = J k ∧ g' (e k) = g k)
    (hY : ∀ i, Y' i ≤ Y i) {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y) :
    α ∈ Idl J' g' S' A Y' := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine idl_of_finset (S.filter (fun k => J k ⊆ A)) e ψ (fun k hk => ?_) (fun x hx => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h3, h4, h5⟩ := he k h1 h2
    exact ⟨h3, h4 ▸ h2, h4 ▸ hψ k h1 h2⟩
  · rw [hα x (hx.mono (Finset.Subset.refl _) hY)]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    rw [(he k h1 h2).2.2]

/-- If the generators of a list lie in the ideal of another list, so does its ideal. -/
theorem idl_of_gens (hgen : ∀ k ∈ S, J k ⊆ A → g k ∈ Idl J' g' S' (J k) Y')
    (hY : ∀ i, Y' i ≤ Y i) {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y) :
    α ∈ Idl J' g' S' A Y' := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine idl_congr (idl_sum (S.filter (fun k => J k ⊆ A)) (fun k x => g k x * ψ k x)
    fun k hk => ?_) fun x hx => hα x (hx.mono (Finset.Subset.refl _) hY)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  exact idl_mul (hgen k h1 h2) (hψ k h1 h2) Finset.disjoint_sdiff
    (Finset.union_sdiff_of_subset h2) (fun _ hk' _ => hk') (fun _ => le_rfl)

/-- A linear combination of the generators `T` plus an element of the set `I`. -/
def Mid (g : κ → (∀ i, G i) → ZMod p) (T : Finset κ) (I : Set ((∀ i, G i) → ZMod p)) :
    Set ((∀ i, G i) → ZMod p) :=
  {α | ∃ c : κ → ZMod p, (fun x => α x - ∑ l ∈ T, c l * g l x) ∈ I}

variable {T : Finset κ}

theorem mid_of_idl {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J' g' S' A Y') :
    α ∈ Mid g T (Idl J' g' S' A Y') :=
  ⟨fun _ => 0, idl_congr h fun x _ => by simp⟩

theorem mid_gen [DecidableEq κ] {l : κ} (hl : l ∈ T) : g l ∈ Mid g T (Idl J' g' S' A Y') := by
  refine ⟨fun l' => if l' = l then 1 else 0, idl_congr idl_zero fun x _ => ?_⟩
  show g l x - ∑ l' ∈ T, (if l' = l then (1 : ZMod p) else 0) * g l' x = 0
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hl, if_true, sub_self]

theorem mid_add {α α' : (∀ i, G i) → ZMod p} (h : α ∈ Mid g T (Idl J' g' S' A Y'))
    (h' : α' ∈ Mid g T (Idl J' g' S' A Y')) :
    (fun x => α x + α' x) ∈ Mid g T (Idl J' g' S' A Y') := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨fun l => c l + c' l, idl_congr (idl_add hc hc') fun x _ => ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem mid_smul {α : (∀ i, G i) → ZMod p} (a : ZMod p)
    (h : α ∈ Mid g T (Idl J' g' S' A Y')) :
    (fun x => a * α x) ∈ Mid g T (Idl J' g' S' A Y') := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun l => a * c l, idl_congr (idl_smul a hc) fun x _ => ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem mid_zero : (fun _ : (∀ i, G i) => (0 : ZMod p)) ∈ Mid g T (Idl J' g' S' A Y') :=
  mid_of_idl idl_zero

theorem mid_sum {θ : Type} (s : Finset θ) (α : θ → (∀ i, G i) → ZMod p)
    (h : ∀ q ∈ s, α q ∈ Mid g T (Idl J' g' S' A Y')) :
    (fun x => ∑ q ∈ s, α q x) ∈ Mid g T (Idl J' g' S' A Y') := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mid_zero
  | insert a s ha ih =>
    have h1 := mid_add (h a (Finset.mem_insert_self _ _))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))
    have e : (fun x => ∑ q ∈ insert a s, α q x) = fun x => α a x + ∑ q ∈ s, α q x := by
      funext x
      rw [Finset.sum_insert ha]
    rw [e]
    exact h1

theorem mid_congr {α α' : (∀ i, G i) → ZMod p} (h : α ∈ Mid g T (Idl J' g' S' A Y'))
    (he : ∀ x, OnS A Y' x → α' x = α x) : α' ∈ Mid g T (Idl J' g' S' A Y') := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, idl_congr hc fun x hx => by rw [he x hx]⟩

theorem mid_mono {T' : Finset κ} {I I' : Set ((∀ i, G i) → ZMod p)} [DecidableEq κ]
    (hI : ∀ α, α ∈ I → α ∈ I') {α : (∀ i, G i) → ZMod p} (hT : T = T') (h : α ∈ Mid g T I) :
    α ∈ Mid g T' I' := by
  subst hT
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hI _ hc⟩

end IdealMore

/-! ### Capture, internal language -/

/-- **[G, Hypothesis 7.1] (`Cap_q`, adjoining form), internal language.**  See the header. -/
def CapI (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] (q : ℕ) (L C : ℝ) : Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (θ : Type) [Fintype θ] (J : θ → Finset ι) (g : θ → (∀ i, G i) → ZMod p) (S : Finset θ)
    (K : Bx p G) (A : Finset ι), A.card = q →
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, 2 ≤ (J k).card) →
    (∀ A', A' ⊂ A → 2 ≤ A'.card → Slope J g S A' K L) →
    ∀ (t : ℕ) (f : Fin t → (∀ i, G i) → ZMod p) (r : ℕ), (∀ s, IsFormOn p A (f s)) →
    (∀ c : Fin t → ZMod p, RelLE J g S A K (fun x => ∑ s, c s * f s x) r) →
    ∃ (K' : Bx p G) (m : ℕ) (Jm : Fin m → Finset ι) (gm : Fin m → (∀ i, G i) → ZMod p),
      (∀ i, K' i ≤ K i) ∧ (∀ i, i ∉ A → K' i = K i) ∧
      (∀ s, Jm s ⊂ A ∧ 2 ≤ (Jm s).card ∧ IsFormOn p (Jm s) (gm s)) ∧
      ((∑ i ∈ A, cdim (K i) (K' i) : ℕ) : ℝ) + m ≤ C * r ∧
      ∀ s, f s ∈ Idl (Sum.elim J Jm) (Sum.elim g gm)
        ((S.filter fun k => J k ⊂ A).disjSum Finset.univ) A K'

/-! ### States of the cleaning -/

/-- A state of the cleaning: the box `K`, the surviving old generators `So`, the new forms
`(Jn, gn)` and the active ones `Sn`. -/
structure CSt (p : ℕ) {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] (κ : Type) where
  ν : Type
  [fν : Fintype ν]
  Jn : ν → Finset ι
  gn : ν → (∀ i, G i) → ZMod p
  K : Bx p G
  So : Finset κ
  Sn : Finset ν

attribute [instance] CSt.fν

section States

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}

/-- Supports of the list of a state. -/
def CSt.J (st : CSt p G κ) (J : κ → Finset ι) : κ ⊕ st.ν → Finset ι := Sum.elim J st.Jn

/-- Forms of the list of a state. -/
def CSt.g (st : CSt p G κ) (g : κ → (∀ i, G i) → ZMod p) : κ ⊕ st.ν → (∀ i, G i) → ZMod p :=
  Sum.elim g st.gn

/-- Active generators of a state. -/
def CSt.act (st : CSt p G κ) : Finset (κ ⊕ st.ν) := st.So.disjSum st.Sn

/-- Number of active generators of degree `q`. -/
def CSt.cnt (st : CSt p G κ) (J : κ → Finset ι) (q : ℕ) : ℕ :=
  (st.So.filter fun k => (J k).card = q).card + (st.Sn.filter fun l => (st.Jn l).card = q).card

/-- Slope `≥ L` of the list of a state at `A`, on its box. -/
def CSt.SlopeAt [Fintype κ] (st : CSt p G κ) (J : κ → Finset ι)
    (g : κ → (∀ i, G i) → ZMod p) (A : Finset ι) (L : ℝ) : Prop :=
  Slope (st.J J) (st.g g) st.act A st.K L

/-- The strictly lower ideal of a state at `B`. -/
def CSt.Low (st : CSt p G κ) (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p)
    (B : Finset ι) : Set ((∀ i, G i) → ZMod p) :=
  Idl (st.J J) (st.g g) (st.act.filter fun l => st.J J l ⊂ B) B st.K

/-- The invariants of the cleaning ([G, Definition 7.2 (c2), (c3), (c4)] and the ledger). -/
structure Good [Fintype ι] [DecidableEq κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (Y : Bx p G) {N : ℕ} (Jn0 : Fin N → Finset ι) (gn0 : Fin N → (∀ i, G i) → ZMod p)
    (b : ℝ) (M : ℕ) (st : CSt p G κ) : Prop where
  KY : ∀ i, st.K i ≤ Y i
  SoS : st.So ⊆ S
  new : ∀ l ∈ st.Sn, 2 ≤ (st.Jn l).card ∧ IsFormOn p (st.Jn l) (st.gn l) ∧
    ((∃ t, st.Jn l ⊆ Jn0 t) ∨ ∃ k ∈ S, st.Jn l ⊂ J k)
  c2 : ∀ k ∈ S, g k ∈ Idl (st.J J) (st.g g) st.act (J k) st.K
  c2n : ∀ t, gn0 t ∈ Idl (st.J J) (st.g g) st.act (Jn0 t) st.K
  c3 : ∀ k ∈ S, k ∉ st.So →
    g k ∈ Mid g (st.So.filter fun l => J l = J k) (st.Low J g (J k))
  pot : ((∑ i, cdim (Y i) (st.K i) : ℕ) : ℝ) + ∑ l ∈ st.Sn, b ^ (st.Jn l).card ≤
    b ^ M * (N + ((S \ st.So).card : ℝ))

end States

end RestrictedKAP.PIT.Gen14
