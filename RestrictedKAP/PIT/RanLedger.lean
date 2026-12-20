module

public import RestrictedKAP.PIT.RanHigh

/-!
# The regularization ledger of [PIT26, L1006-L1031] and the reduction of the ledger halving

Target: `RestrictedKAP.PIT.RanSteps.High.HalvingHighWStmt` ([PIT26, §4.1-§4.4], ledger form).

`HalvingHighWStmt p` is **not proved** here.  What is proved (no `sorry`):

* the **regularization ledger** `regularize`: given the relative capture on proper supports
  `RelCapOn p d L C` (the relative form of [PIT26, Theorem 1.3] on a support `I ⊊ [d]`, i.e. at the
  smaller arity `|I|`), every list of proper factors can be replaced by a list that is *strong at
  `L`*, whose ideal contains the old ideal (generator by generator, on the generator's own
  support: `GenLE`), and whose weighted length `wlen ω` has not increased, for `ω ≥ C L + 1`.
  The loop is the one of the paper: a dependent unary is dropped; a failed `t`-plane of a grade
  `I` of minimal size is captured as a whole by `≤ C L t` generators on strict subgrades of `I`
  and `t` pivot generators of the plane are dropped ("each charged direction is permanently lost at
  most once; its replacements are strictly smaller in degree"); each move lowers `wlen ω` by `≥ 1`.
* `transcriptHalvingW_of_raw`: the ledger halving `TranscriptHalvingW p d L ω (C₀ ω^(d-2)) N`
  from `RelCapOn p d L C` and the **raw halving** `RawHalving p d L₀ C₀ N`: the transcript halving
  in which the decoded list is the old (strong) list followed by `≤ C₀ ρ` arbitrary proper
  factors -- no strength of the new list is asked.
* `commonFactorsRan_of_raw`: `CommonFactorsRan p d` from these two statements;
  `halvingHighW_of_raw`: `HalvingHighWStmt p` from them at every arity `3 ≤ d < p`.
* `relative_capture_ledger`: the deterministic relative form of [PIT26, Theorem 1.3] at arity `d`
  in ledger form (from the same two statements).

So the remaining content of [PIT26, §4.1-§4.3] is exactly `RawHalving` (relative capture with a
decodable transcript modulo a strong list, by adjoining `O(ρ)` generators) at arity `d`, and
`RelCapOn` (deterministic relative capture at arities `< d`, on supports).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Ledger
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedKAP.PIT.RanSteps.High
  RestrictedAPInverse Module

/-! ### Forms -/

section Forms

variable {p : ℕ} {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

theorem isFormOn_one :
    IsFormOn p (∅ : Finset (Fin d)) (fun _ : (∀ i, G i) => (1 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩

theorem isFormOn_zero (I : Finset (Fin d)) :
    IsFormOn p I (fun _ : (∀ i, G i) => (0 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

theorem isFormOn_add {I : Finset (Fin d)} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x + g x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h, hg.1 x y h], fun i hi x a b => by
    beta_reduce; rw [hf.2 i hi, hg.2 i hi]; ring⟩

theorem isFormOn_smul {I : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (c : ZMod p)
    (hf : IsFormOn p I f) : IsFormOn p I (fun x => c * f x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h], fun i hi x a b => by
    beta_reduce; rw [hf.2 i hi]; ring⟩

theorem isFormOn_sum {I : Finset (Fin d)} {α : Type} (s : Finset α)
    (f : α → (∀ i, G i) → ZMod p) (h : ∀ a ∈ s, IsFormOn p I (f a)) :
    IsFormOn p I (fun x => ∑ a ∈ s, f a x) :=
  ⟨fun x y hxy => Finset.sum_congr rfl fun a ha => (h a ha).1 x y hxy, fun i hi x a b => by
    beta_reduce
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a' ha => (h a' ha).2 i hi x a b⟩

/-- The product of forms on disjoint supports is a form on the union. -/
theorem isFormOn_mul {A B : Finset (Fin d)} (hAB : Disjoint A B) {f g : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p A f) (hg : IsFormOn p B g) : IsFormOn p (A ∪ B) (fun x => f x * g x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · beta_reduce
    rw [hf.1 x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      hg.1 x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  · beta_reduce
    rcases Finset.mem_union.1 hi with hA | hB
    · have hiB : i ∉ B := Finset.disjoint_left.1 hAB hA
      have e : ∀ c : G i, g (Function.update x i c) = g x := fun c =>
        hg.1 _ _ (fun j hj => Function.update_of_ne (by rintro rfl; exact hiB hj) _ _)
      rw [e, e, e, hf.2 i hA]; ring
    · have hiA : i ∉ A := Finset.disjoint_right.1 hAB hB
      have e : ∀ c : G i, f (Function.update x i c) = f x := fun c =>
        hf.1 _ _ (fun j hj => Function.update_of_ne (by rintro rfl; exact hiA hj) _ _)
      rw [e, e, e, hg.2 i hB]; ring

end Forms

/-! ### Ideals of sets of generators -/

section Ideals

variable {p : ℕ} {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The ideal on the support `I` of a set of generators `(support, form)`: the span of the products
of a generator whose support lies in `I` with a form on the complementary slots of `I`. -/
def idl (p : ℕ) (S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))) (I : Finset (Fin d)) :
    Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
  Submodule.span (ZMod p)
    {f | ∃ g ∈ S, g.1 ⊆ I ∧ ∃ ψ, IsFormOn p (I \ g.1) ψ ∧ f = fun x => g.2 x * ψ x}

/-- The generators of a list. -/
def gens {m : ℕ} (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p) :
    Set (Finset (Fin d) × ((∀ i, G i) → ZMod p)) :=
  Set.range fun j => (J j, φ j)

variable {S S' S'' : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))}

theorem gen_mem {g : Finset (Fin d) × ((∀ i, G i) → ZMod p)} (hg : g ∈ S) :
    g.2 ∈ idl p S g.1 := by
  refine Submodule.subset_span ⟨g, hg, subset_rfl, fun _ => 1, ?_, by funext x; simp⟩
  rw [Finset.sdiff_self]
  exact isFormOn_one

theorem idl_mono (h : S ⊆ S') (I : Finset (Fin d)) : idl p S I ≤ idl p S' I :=
  Submodule.span_mono (fun f ⟨g, hg, r⟩ => ⟨g, h hg, r⟩)

theorem mul_mem_idl {K I : Finset (Fin d)} (hKI : K ⊆ I) {f : (∀ i, G i) → ZMod p}
    (hf : f ∈ idl p S K) {ψ : (∀ i, G i) → ZMod p} (hψ : IsFormOn p (I \ K) ψ) :
    (fun x => f x * ψ x) ∈ idl p S I := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, hg, hgK, ψ', hψ', rfl⟩ := hf
    refine Submodule.subset_span ⟨g, hg, hgK.trans hKI, fun x => ψ' x * ψ x, ?_,
      funext fun x => mul_assoc _ _ _⟩
    have hdis : Disjoint (K \ g.1) (I \ K) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_sdiff.1 ha).1
    have e : (K \ g.1) ∪ (I \ K) = I \ g.1 := by
      ext a
      have h1 := @hgK a
      have h2 := @hKI a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [← e]
    exact isFormOn_mul hdis hψ' hψ
  | zero =>
    have : (fun x => (0 : (∀ i, G i) → ZMod p) x * ψ x) = 0 := by funext x; simp
    rw [this]
    exact Submodule.zero_mem _
  | add f g _ _ ihf ihg =>
    have : (fun x => (f + g) x * ψ x) = (fun x => f x * ψ x) + (fun x => g x * ψ x) := by
      funext x; simp [add_mul]
    rw [this]
    exact Submodule.add_mem _ ihf ihg
  | smul c f _ ih =>
    have : (fun x => (c • f) x * ψ x) = c • (fun x => f x * ψ x) := by
      funext x; simp [mul_assoc]
    rw [this]
    exact Submodule.smul_mem _ _ ih

/-- Every generator of `S` lies in the ideal of `S'` on its own support. -/
def GenLE (p : ℕ) (S S' : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))) : Prop :=
  ∀ g ∈ S, g.2 ∈ idl p S' g.1

theorem idl_le_of_genLE (h : GenLE p S S') (I : Finset (Fin d)) : idl p S I ≤ idl p S' I :=
  Submodule.span_le.2 (by
    rintro f ⟨g, hg, hgI, ψ, hψ, rfl⟩
    exact mul_mem_idl hgI (h g hg) hψ)

theorem genLE_refl (S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))) : GenLE p S S :=
  fun _ hg => gen_mem hg

theorem genLE_trans (h : GenLE p S S') (h' : GenLE p S' S'') : GenLE p S S'' :=
  fun g hg => idl_le_of_genLE h' _ (h g hg)

theorem mem_idl_of_inIdealOn {I : Finset (Fin d)} {m : ℕ} {s : Finset (Fin m)}
    {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p} {α : (∀ i, G i) → ZMod p}
    (hs : ∀ j ∈ s, J j ⊆ I ∧ (J j, φ j) ∈ S) (h : InIdealOn p I s J φ α) : α ∈ idl p S I := by
  obtain ⟨ψ, hψ, he⟩ := h
  have : α = ∑ j ∈ s, fun x => φ j x * ψ j x := by
    funext x; rw [he x, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.subset_span ⟨(J j, φ j), (hs j hj).2, (hs j hj).1, ψ j, hψ j hj, rfl⟩

theorem inIdealOn_of_mem {I : Finset (Fin d)} {m : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} {α : (∀ i, G i) → ZMod p}
    (h : α ∈ idl p (gens J φ) I) : InIdealOn p I Finset.univ J φ α := by
  classical
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, ⟨j₀, rfl⟩, hgI, ψ, hψ, rfl⟩ := hf
    refine ⟨fun j x => if j = j₀ then ψ x else 0, fun j _ => ?_, fun x => ?_⟩
    · by_cases h : j = j₀
      · subst h; simpa using hψ
      · simpa [h] using isFormOn_zero (p := p) (G := G) (I \ J j)
    · simp
  | zero => exact ⟨fun _ _ => 0, fun j _ => isFormOn_zero _, fun x => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨ψ₁, h₁, e₁⟩ := ihf
    obtain ⟨ψ₂, h₂, e₂⟩ := ihg
    exact ⟨fun j x => ψ₁ j x + ψ₂ j x, fun j hj => isFormOn_add (h₁ j hj) (h₂ j hj), fun x => by
      simp [e₁ x, e₂ x, mul_add, Finset.sum_add_distrib]⟩
  | smul c f _ ih =>
    obtain ⟨ψ, h₁, e₁⟩ := ih
    exact ⟨fun j x => c * ψ j x, fun j hj => isFormOn_smul c (h₁ j hj), fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, e₁ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring⟩

theorem relRankLE_of_genLE {m m' : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} {J' : Fin m' → Finset (Fin d)}
    {φ' : Fin m' → (∀ i, G i) → ZMod p} (h : GenLE p (gens J φ) (gens J' φ'))
    {α : (∀ i, G i) → ZMod p} {k : ℕ} (hα : RelRankLE p J φ α k) : RelRankLE p J' φ' α k := by
  obtain ⟨E, hE, hI⟩ := hα
  exact ⟨E, hE, inIdealOn_of_mem (idl_le_of_genLE h _
    (mem_idl_of_inIdealOn (fun j _ => ⟨Finset.subset_univ _, ⟨j, rfl⟩⟩) hI))⟩

end Ideals

/-! ### Pivots of a subspace of labels -/

theorem exists_pivots {p : ℕ} [Fact p.Prime] {m : ℕ} :
    ∀ (t : ℕ) (W : Submodule (ZMod p) (Fin m → ZMod p)), t ≤ finrank (ZMod p) W →
      ∃ R : Finset (Fin m), R.card = t ∧
        ∀ j ∈ R, ∃ c ∈ W, c j = 1 ∧ ∀ j' ∈ R, j' ≠ j → c j' = 0 := by
  intro t
  induction t with
  | zero => intro W _; exact ⟨∅, rfl, by simp⟩
  | succ t ih =>
    intro W hW
    have hne : W ≠ ⊥ := by
      rintro rfl
      simp at hW
    obtain ⟨c, hcW, hc0⟩ := (Submodule.ne_bot_iff W).1 hne
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h
      push Not at h
      exact hc0 (funext h)
    let f : ↥W →ₗ[ZMod p] ZMod p := (LinearMap.proj j).comp W.subtype
    have hmem : ∀ w ∈ (LinearMap.ker f).map W.subtype, w ∈ W ∧ w j = 0 := by
      rintro w ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa [f] using hy⟩
    have hfin : t ≤ finrank (ZMod p) ((LinearMap.ker f).map W.subtype) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker f
      have h2 : finrank (ZMod p) (LinearMap.range f) ≤ 1 := by
        have := Submodule.finrank_le (LinearMap.range f)
        simpa using this
      have h3 : finrank (ZMod p) ((LinearMap.ker f).map W.subtype) =
          finrank (ZMod p) (LinearMap.ker f) := Submodule.finrank_map_subtype_eq W _
      omega
    obtain ⟨R', hcard, hpiv⟩ := ih _ hfin
    choose! w hw using hpiv
    have hjR : j ∉ R' := fun hjR => by
      have h1 := (hw j hjR).2.1
      have h2 := (hmem _ (hw j hjR).1).2
      rw [h1] at h2
      exact one_ne_zero h2
    refine ⟨insert j R', by rw [Finset.card_insert_of_notMem hjR, hcard], ?_⟩
    intro j₁ hj₁
    by_cases hj₁j : j₁ = j
    · subst hj₁j
      refine ⟨(c j₁)⁻¹ • c - ∑ j' ∈ R', ((c j₁)⁻¹ * c j') • w j', ?_, ?_, ?_⟩
      · exact W.sub_mem (W.smul_mem _ hcW)
          (W.sum_mem fun j' hj' => W.smul_mem _ (hmem _ (hw j' hj').1).1)
      · have h0 : ∑ j' ∈ R', ((c j₁)⁻¹ * c j') * w j' j₁ = 0 :=
          Finset.sum_eq_zero fun j' hj' => by rw [(hmem _ (hw j' hj').1).2, mul_zero]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [h0, sub_zero, inv_mul_cancel₀ hj]
      · intro j₂ hj₂ hne
        have hj₂' : j₂ ∈ R' := (Finset.mem_insert.1 hj₂).resolve_left hne
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [Finset.sum_eq_single j₂]
        · rw [(hw j₂ hj₂').2.1]; ring
        · intro b hb hbne
          rw [(hw b hb).2.2 j₂ hj₂' hbne.symm]; ring
        · intro h; exact absurd hj₂' h
    · have hj₁' : j₁ ∈ R' := (Finset.mem_insert.1 hj₁).resolve_left hj₁j
      refine ⟨w j₁, (hmem _ (hw j₁ hj₁').1).1, (hw j₁ hj₁').2.1, ?_⟩
      intro j₂ hj₂ hne
      rcases Finset.mem_insert.1 hj₂ with h | hj₂'
      · rw [h]; exact (hmem _ (hw j₁ hj₁').1).2
      · exact (hw j₁ hj₁').2.2 j₂ hj₂' hne

/-! ### The statements -/

/-- **Relative capture on a proper support** (the relative form of [PIT26, Theorem 1.3] at the
arity `|I| < d`, stated inside the `d` slots): if the sublist of generators on strict subgrades of
`I` is strong at `L` (independent unaries, slopes on every `I' ⊊ I`), a pencil of forms on `I` of
maximum relative rank `≤ r` on `I` modulo that sublist is captured by adjoining `≤ C r` forms on
nonempty strict subsets of `I`. -/
def RelCapOn (p d : ℕ) [Fact p.Prime] (L C : ℝ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p), ProperFactors p J₀ φ₀ → UnaryIndependent p J₀ φ₀ →
    ∀ I : Finset (Fin d), 2 ≤ I.card → I ⊂ Finset.univ →
    (∀ I' : Finset (Fin d), 2 ≤ I'.card → I' ⊂ I → HasSlope p J₀ φ₀ I' L) →
    ∀ (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), (∀ a b x, T (a + b) x = T a x + T b x) →
      (∀ a, IsFormOn p I (T a)) →
      ∀ r : ℕ, (∀ a, RelRankOnLE p I (Finset.univ.filter fun j => J₀ j ⊂ I) J₀ φ₀ (T a) r) →
      ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
        (m₁ : ℝ) ≤ C * r ∧ (∀ k, (J₁ k).Nonempty ∧ J₁ k ⊂ I ∧ IsFormOn p (J₁ k) (φ₁ k)) ∧
        ∀ a, InIdealOn p I (Finset.univ.filter fun j => Fin.append J₀ J₁ j ⊂ I)
          (Fin.append J₀ J₁) (Fin.append φ₀ φ₁) (T a)

/-- **The raw halving with a decodable transcript** ([PIT26, §4.1-§4.3] without regularization):
as `TranscriptHalving`, but the decoded list is the old strong list followed by `≤ C ρ` proper
factors, and no strength of the new list is asked. -/
def RawHalving (p d : ℕ) [Fact p.Prime] (L C : ℝ) (N : ℕ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ (n : (Fin N → Λ) × Fin N → ℕ) (Jn : ∀ t, Fin (n t) → Finset (Fin d))
        (φn : ∀ t, Fin (n t) → (∀ i, G i) → ZMod p),
        ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
          ∃ t, (n t : ℝ) ≤ C * ρ ∧ ProperFactors p (Jn t) (φn t) ∧
            ∀ a ∈ K, RelRankLE p (Fin.append J₀ (Jn t)) (Fin.append φ₀ (φn t)) (T a) ⌊ρ / 2⌋₊

section Mono

variable {p : ℕ} {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

theorem hasSlope_anti {L L' : ℝ} (h : L ≤ L') {m : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} {I : Finset (Fin d)} (hs : HasSlope p J φ I L') :
    HasSlope p J φ I L := fun W hW ht => by
  obtain ⟨c, hc, hk⟩ := hs W hW ht
  exact ⟨c, hc, fun k hkL =>
    hk k (hkL.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))⟩

theorem strongList_anti {L L' : ℝ} (h : L ≤ L') {m : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} (hs : StrongList p L' J φ) : StrongList p L J φ :=
  ⟨hs.1, hs.2.1, fun I h2 hI => hasSlope_anti h (hs.2.2 I h2 hI)⟩

end Mono

theorem relCapOn_mono {p d : ℕ} [Fact p.Prime] {L L' C : ℝ} (h : L ≤ L')
    (hcap : RelCapOn p d L C) : RelCapOn p d L' C := by
  intro G _ _ _ m₀ J₀ φ₀ hP hU I h2 hI hlow
  exact hcap G m₀ J₀ φ₀ hP hU I h2 hI (fun I' h2' hI' => hasSlope_anti h (hlow I' h2' hI'))

theorem rawHalving_mono {p d : ℕ} [Fact p.Prime] {L L' C : ℝ} {N : ℕ} (h : L ≤ L')
    (hraw : RawHalving p d L C N) : RawHalving p d L' C N := by
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs
  exact hraw G Λ T hT m₀ J₀ φ₀ (strongList_anti h hs)

/-! ### The regularization ledger -/

section Reg

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem wlen_nonneg {ω : ℝ} (hω : 0 ≤ ω) {m : ℕ} (J : Fin m → Finset (Fin d)) : 0 ≤ wlen ω J :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hω _

theorem wlen_append (ω : ℝ) {m n : ℕ} (J : Fin m → Finset (Fin d)) (J' : Fin n → Finset (Fin d)) :
    wlen ω (Fin.append J J') = wlen ω J + wlen ω J' := by
  unfold wlen
  rw [Fin.sum_univ_add]
  simp

/-- A list all of whose supports have at most `q - 1 ≥ 1` elements has `wlen ≤ m ω^(q-2)`. -/
theorem wlen_le_of_card {ω : ℝ} (hω : 1 ≤ ω) {m : ℕ} (J : Fin m → Finset (Fin d)) {q : ℕ}
    (h : ∀ k, (J k).card < q) : wlen ω J ≤ m * ω ^ (q - 2) := by
  have h1 : wlen ω J ≤ ∑ _k : Fin m, ω ^ (q - 2) :=
    Finset.sum_le_sum fun k _ => pow_le_pow_right₀ hω (by have := h k; omega)
  simpa using h1

/-- A combination of generators with a nonzero coefficient at `j₀`, lying in an ideal that contains
the other generators of the combination, puts the generator `j₀` in that ideal. -/
theorem mem_of_combo {S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))} {I : Finset (Fin d)}
    {m : ℕ} {φ : Fin m → (∀ i, G i) → ZMod p} (c : Fin m → ZMod p) (j₀ : Fin m)
    (hc : c j₀ ≠ 0) {F : (∀ i, G i) → ZMod p} (hF : F ∈ idl p S I)
    (hsum : ∀ x, ∑ j, c j * φ j x = F x)
    (hmem : ∀ j, j ≠ j₀ → c j ≠ 0 → φ j ∈ idl p S I) : φ j₀ ∈ idl p S I := by
  have e : φ j₀ = (c j₀)⁻¹ • (F - ∑ j ∈ Finset.univ.erase j₀, c j • φ j) := by
    funext x
    have h := hsum x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
    rw [← h, add_sub_cancel_right, inv_mul_cancel_left₀ hc]
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ hF (Submodule.sum_mem _ fun j hj => ?_))
  by_cases h0 : c j = 0
  · rw [h0, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hmem j (Finset.ne_of_mem_erase hj) h0)

/-- The generators after dropping the indices of `R` and adjoining a second list. -/
def newGens {m m₁ : ℕ} (R : Finset (Fin m)) (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) (J₁ : Fin m₁ → Finset (Fin d))
    (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p) : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p)) :=
  {g | (∃ j, j ∉ R ∧ g = (J j, φ j)) ∨ ∃ k, g = (J₁ k, φ₁ k)}

/-- Dropping the generators of `R` (which lie in the new ideal) and adjoining a list. -/
theorem remove_step {m : ℕ} (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p)
    (hP : ProperFactors p J φ) (R : Finset (Fin m)) {m₁ : ℕ} (J₁ : Fin m₁ → Finset (Fin d))
    (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p) (hP₁ : ProperFactors p J₁ φ₁)
    (hR : ∀ j ∈ R, φ j ∈ idl p (newGens R J φ J₁ φ₁) (J j)) (ω : ℝ) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
      ProperFactors p J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧
      wlen ω J' + ∑ j ∈ R, ω ^ ((J j).card - 1) = wlen ω J + wlen ω J₁ := by
  classical
  let α : Type := ↥(Rᶜ) ⊕ Fin m₁
  let Jα : α → Finset (Fin d) := Sum.elim (fun j => J j.1) J₁
  let φα : α → (∀ i, G i) → ZMod p := Sum.elim (fun j => φ j.1) φ₁
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hsub : newGens R J φ J₁ φ₁ ⊆ gens (fun i => Jα (e i)) (fun i => φα (e i)) := by
    rintro g (⟨j, hj, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨e.symm (Sum.inl ⟨j, Finset.mem_compl.2 hj⟩), by simp [Jα, φα]⟩
    · exact ⟨e.symm (Sum.inr k), by simp [Jα, φα]⟩
  have hPα : ∀ a : α, (Jα a).Nonempty ∧ (Jα a)ᶜ.Nonempty ∧ IsFormOn p (Jα a) (φα a) := by
    rintro (a | k)
    · exact hP a.1
    · exact hP₁ k
  refine ⟨Fintype.card α, fun i => Jα (e i), fun i => φα (e i), fun i => hPα (e i), ?_, ?_⟩
  · rintro g ⟨j, rfl⟩
    by_cases hj : j ∈ R
    · exact idl_mono hsub _ (hR j hj)
    · exact gen_mem (g := (J j, φ j)) (hsub (Or.inl ⟨j, hj, rfl⟩))
  · have h1 : wlen ω (fun i => Jα (e i)) = ∑ a : α, ω ^ ((Jα a).card - 1) :=
      Equiv.sum_comp e (fun a => ω ^ ((Jα a).card - 1))
    rw [h1, Fintype.sum_sum_type]
    have h2 : ∑ a : ↥(Rᶜ), ω ^ ((Jα (Sum.inl a)).card - 1) =
        ∑ j ∈ Rᶜ, ω ^ ((J j).card - 1) :=
      Finset.sum_coe_sort Rᶜ (fun j => ω ^ ((J j).card - 1))
    have h3 : ∑ k : Fin m₁, ω ^ ((Jα (Sum.inr k)).card - 1) = wlen ω J₁ := rfl
    have h4 := Finset.sum_compl_add_sum R (fun j => ω ^ ((J j).card - 1))
    rw [h2, h3]
    unfold wlen at h4 ⊢
    linarith

/-- A dependent unary is dropped. -/
theorem unary_step {m : ℕ} (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p)
    (hP : ProperFactors p J φ) (hnU : ¬ UnaryIndependent p J φ) (ω : ℝ) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
      ProperFactors p J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧ wlen ω J' + 1 ≤ wlen ω J := by
  classical
  unfold UnaryIndependent at hnU
  push Not at hnU
  obtain ⟨i, c, hc, hsum, j₀, hj₀⟩ := hnU
  obtain ⟨m', J', φ', hP', hG, hw⟩ := remove_step J φ hP {j₀}
    (fun k : Fin 0 => k.elim0) (fun k : Fin 0 => k.elim0) (fun k => k.elim0) (by
      intro j hj
      obtain rfl := Finset.mem_singleton.1 hj
      refine mem_of_combo c j hj₀ (Submodule.zero_mem _) (fun x => by simpa using hsum x) ?_
      intro j' hne hcj'
      have h1 : J j' = J j := by rw [hc j' hcj', hc j hj₀]
      rw [← h1]
      exact gen_mem (g := (J j', φ j')) (Or.inl ⟨j', by simpa using hne, rfl⟩)) ω
  refine ⟨m', J', φ', hP', hG, ?_⟩
  have h1 : wlen ω (fun k : Fin 0 => (k.elim0 : Finset (Fin d))) = 0 := wlen_empty ω _
  rw [h1, Finset.sum_singleton, hc j₀ hj₀] at hw
  simp at hw
  linarith

/-- A failed plane of a grade of minimal size is captured by lower generators, and as many pivot
generators as its dimension are dropped. -/
theorem slope_step {L C ω : ℝ} (hcap : RelCapOn p d L C) (hC : 0 < C)
    (hω : C * L + 1 ≤ ω) {m : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) (hP : ProperFactors p J φ)
    (hU : UnaryIndependent p J φ)
    (hfail : ∃ I : Finset (Fin d), 2 ≤ I.card ∧ I ⊂ Finset.univ ∧ ¬ HasSlope p J φ I L) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
      ProperFactors p J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧ wlen ω J' + 1 ≤ wlen ω J := by
  classical
  let F : Finset (Finset (Fin d)) := Finset.univ.filter
    (fun I => 2 ≤ I.card ∧ I ⊂ Finset.univ ∧ ¬ HasSlope p J φ I L)
  have hF : F.Nonempty := by
    obtain ⟨I, h⟩ := hfail
    exact ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨I, hIF, hmin⟩ := Finset.exists_min_image F Finset.card hF
  obtain ⟨-, hI2, hIu, hns⟩ := Finset.mem_filter.1 hIF
  have hlow : ∀ I' : Finset (Fin d), 2 ≤ I'.card → I' ⊂ I → HasSlope p J φ I' L := by
    intro I' h2 hI'
    by_contra hn
    have := hmin I' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, hI'.trans hIu, hn⟩)
    exact absurd (Finset.card_lt_card hI') (not_lt.2 this)
  unfold HasSlope at hns
  push Not at hns
  obtain ⟨W, hsupp, ht, hW⟩ := hns
  have : Fintype W := Fintype.ofFinite _
  have hLt : 0 ≤ L * (finrank (ZMod p) W : ℝ) := by
    obtain ⟨k, hk, -⟩ := hW 0 W.zero_mem
    exact le_trans (Nat.cast_nonneg k) hk
  obtain ⟨m₁, J₁, φ₁, hm₁, hP₁, hin⟩ := hcap G m J φ hP hU I hI2 hIu hlow W
    (fun c x => ∑ j, c.1 j * φ j x)
    (fun a b x => by simp [Finset.sum_add_distrib, add_mul])
    (fun c => isFormOn_sum Finset.univ (fun j x => c.1 j * φ j x) (fun j _ => by
      by_cases h : c.1 j = 0
      · simpa [h] using isFormOn_zero (p := p) (G := G) I
      · have := hsupp c.1 c.2 j h
        rw [← this]
        exact isFormOn_smul _ (hP j).2.2))
    ⌊L * (finrank (ZMod p) W : ℝ)⌋₊
    (fun c => by
      obtain ⟨k, hk, hrel⟩ := hW c.1 c.2
      obtain ⟨E, ⟨r', hr', rest⟩, hI⟩ := hrel
      exact ⟨E, ⟨r', hr'.trans (Nat.le_floor hk), rest⟩, hI⟩)
  obtain ⟨R, hRcard, hpiv⟩ := exists_pivots (finrank (ZMod p) W) W le_rfl
  have hRI : ∀ j ∈ R, J j = I := fun j hj => by
    obtain ⟨c, hc, h1, -⟩ := hpiv j hj
    exact hsupp c hc j (by rw [h1]; exact one_ne_zero)
  have hP₁' : ProperFactors p J₁ φ₁ := fun k => by
    obtain ⟨a, -, hak⟩ := Finset.exists_of_ssubset (hP₁ k).2.1
    exact ⟨(hP₁ k).1, ⟨a, Finset.mem_compl.2 hak⟩, (hP₁ k).2.2⟩
  obtain ⟨m', J', φ', hP', hG, hw⟩ := remove_step J φ hP R J₁ φ₁ hP₁' (by
    intro j hj
    obtain ⟨c, hc, h1, h0⟩ := hpiv j hj
    rw [hRI j hj]
    refine mem_of_combo c j (by rw [h1]; exact one_ne_zero)
      (F := fun x => ∑ j, c j * φ j x) ?_ (fun x => rfl) ?_
    · refine mem_idl_of_inIdealOn ?_ (hin ⟨c, hc⟩)
      intro k hk
      have hk' := (Finset.mem_filter.1 hk).2
      refine ⟨hk'.subset, ?_⟩
      induction k using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left] at hk' ⊢
        refine Or.inl ⟨j', fun hjR => ?_, rfl⟩
        rw [hRI j' hjR] at hk'
        exact ssubset_irrefl _ hk'
      | right k' =>
        simp only [Fin.append_right]
        exact Or.inr ⟨k', rfl⟩
    · intro j' hne hcj'
      have hj'R : j' ∉ R := fun hj'R => hcj' (h0 j' hj'R hne)
      have h2 : J j' = I := hsupp c hc j' hcj'
      rw [← h2]
      exact gen_mem (g := (J j', φ j')) (Or.inl ⟨j', hj'R, rfl⟩)) ω
  refine ⟨m', J', φ', hP', hG, ?_⟩
  -- the ledger
  set t : ℝ := (finrank (ZMod p) W : ℝ) with htdef
  have ht1 : (1 : ℝ) ≤ t := by
    rw [htdef]; exact_mod_cast ht
  have hL0 : 0 ≤ L := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) (lt_of_lt_of_le one_pos ht1)
    linarith
  have hω1 : 1 ≤ ω := by nlinarith [mul_nonneg hC.le hL0]
  set A : ℝ := ω ^ (I.card - 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ hω1
  have hsumR : ∑ j ∈ R, ω ^ ((J j).card - 1) = t * (A * ω) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hRI j hj])]
    rw [Finset.sum_const, hRcard, nsmul_eq_mul, hA, ← pow_succ]
    congr 2
    omega
  have hw₁ : wlen ω J₁ ≤ m₁ * A :=
    wlen_le_of_card hω1 J₁ (fun k => Finset.card_lt_card (hP₁ k).2.1)
  have hm₁' : (m₁ : ℝ) ≤ C * (L * t) :=
    hm₁.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hLt) hC.le)
  have h5 : (m₁ : ℝ) * A ≤ C * (L * t) * A :=
    mul_le_mul_of_nonneg_right hm₁' (by linarith)
  have h6 : 1 ≤ t * A := one_le_mul_of_one_le_of_one_le ht1 hA1
  have h7 : t * A * 1 ≤ t * A * (ω - C * L) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [hsumR] at hw
  nlinarith

/-- **The regularization ledger** ([PIT26, L1006-L1031]). -/
theorem regularize {L C ω : ℝ} (hcap : RelCapOn p d L C) (hL : 0 ≤ L) (hC : 0 < C)
    (hω : C * L + 1 ≤ ω) :
    ∀ (n : ℕ) (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
      ProperFactors p J φ → wlen ω J ≤ n →
      ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
        StrongList p L J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧ wlen ω J' ≤ wlen ω J := by
  have hω0 : 0 ≤ ω := by nlinarith [mul_nonneg hC.le hL]
  have step : ∀ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
      ProperFactors p J φ → ¬ StrongList p L J φ →
      ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
        ProperFactors p J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧
          wlen ω J' + 1 ≤ wlen ω J := by
    intro m J φ hP hns
    by_cases hU : UnaryIndependent p J φ
    · apply slope_step hcap hC hω J φ hP hU
      by_contra hno
      push Not at hno
      exact hns ⟨hP, hU, fun I h2 hI => hno I h2 hI⟩
    · exact unary_step J φ hP hU ω
  intro n
  induction n with
  | zero =>
    intro m J φ hP hw
    by_cases hs : StrongList p L J φ
    · exact ⟨m, J, φ, hs, genLE_refl _, le_rfl⟩
    · obtain ⟨m', J', φ', hP', hG, hw'⟩ := step m J φ hP hs
      have := wlen_nonneg hω0 J'
      push_cast at hw
      linarith
  | succ n ih =>
    intro m J φ hP hw
    by_cases hs : StrongList p L J φ
    · exact ⟨m, J, φ, hs, genLE_refl _, le_rfl⟩
    · obtain ⟨m', J', φ', hP', hG, hw'⟩ := step m J φ hP hs
      obtain ⟨m'', J'', φ'', hs'', hG'', hw''⟩ := ih m' J' φ' hP' (by
        push_cast at hw
        linarith)
      exact ⟨m'', J'', φ'', hs'', genLE_trans hG hG'', by linarith⟩

end Reg

/-! ### The ledger halving from the raw halving -/

/-- The ledger halving, with the additional information that the ideal of the new list contains the
old generators (`GenLE`). -/
theorem halving_core {p d : ℕ} [Fact p.Prime] {L C C₀ ω : ℝ} {N : ℕ}
    (hraw : RawHalving p d L C₀ N) (hcap : RelCapOn p d L C) (hL : 0 ≤ L) (hC : 0 < C)
    (hC₀ : 0 ≤ C₀) (hω : C * L + 1 ≤ ω)
    (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p) (hT : IsTensorPencil p T)
    (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (hs : StrongList p L J₀ φ₀) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ (m₁ : (Fin N → Λ) × Fin N → ℕ) (J₁ : ∀ t, Fin (m₁ t) → Finset (Fin d))
      (φ₁ : ∀ t, Fin (m₁ t) → (∀ i, G i) → ZMod p),
      ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
        ∃ t, StrongList p L (J₁ t) (φ₁ t) ∧ GenLE p (gens J₀ φ₀) (gens (J₁ t) (φ₁ t)) ∧
          wlen ω (J₁ t) ≤ wlen ω J₀ + C₀ * ω ^ (d - 2) * ρ ∧
          ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊ := by
  have hω1 : 1 ≤ ω := by nlinarith [mul_nonneg hC.le hL]
  obtain ⟨n, Jn, φn, hdec⟩ := hraw G Λ T hT m₀ J₀ φ₀ hs ρ hρ
  have Q : ∀ t, ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d))
      (φ' : Fin m' → (∀ i, G i) → ZMod p), ProperFactors p (Jn t) (φn t) →
        (StrongList p L J' φ' ∧
          GenLE p (gens (Fin.append J₀ (Jn t)) (Fin.append φ₀ (φn t))) (gens J' φ') ∧
          wlen ω J' ≤ wlen ω (Fin.append J₀ (Jn t))) := by
    intro t
    by_cases hP : ProperFactors p (Jn t) (φn t)
    · have hPa : ProperFactors p (Fin.append J₀ (Jn t)) (Fin.append φ₀ (φn t)) := by
        intro k
        induction k using Fin.addCases with
        | left j => simpa using hs.1 j
        | right j => simpa using hP j
      obtain ⟨m', J', φ', h⟩ := regularize hcap hL hC hω
        ⌈wlen ω (Fin.append J₀ (Jn t))⌉₊ _ _ _ hPa (Nat.le_ceil _)
      exact ⟨m', J', φ', fun _ => h⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h => absurd h hP⟩
  choose m₁ J₁ φ₁ hQ using Q
  refine ⟨m₁, J₁, φ₁, fun K hK => ?_⟩
  obtain ⟨t, hnt, hPt, hrel⟩ := hdec K hK
  obtain ⟨h1, h2, h3⟩ := hQ t hPt
  refine ⟨t, h1, ?_, ?_, fun a ha => relRankLE_of_genLE h2 (hrel a ha)⟩
  · refine genLE_trans (fun g hg => ?_) h2
    obtain ⟨j, rfl⟩ := hg
    exact gen_mem (g := (J₀ j, φ₀ j)) ⟨Fin.castAdd _ j, by simp⟩
  rw [wlen_append] at h3
  have h4 : wlen ω (Jn t) ≤ (n t : ℝ) * ω ^ (d - 2) := by
    apply wlen_le_of_card hω1
    intro k
    have e := Finset.card_add_card_compl (Jn t k)
    have e' := (hPt k).2.1.card_pos
    simp only [Fintype.card_fin] at e
    omega
  have h5 : (n t : ℝ) * ω ^ (d - 2) ≤ C₀ * ρ * ω ^ (d - 2) :=
    mul_le_mul_of_nonneg_right hnt (by positivity)
  linarith

/-- **The ledger halving from the raw halving and the relative capture on proper supports.** -/
theorem transcriptHalvingW_of_raw {p d : ℕ} [Fact p.Prime] {L C C₀ ω : ℝ} {N : ℕ}
    (hraw : RawHalving p d L C₀ N) (hcap : RelCapOn p d L C) (hL : 0 ≤ L) (hC : 0 < C)
    (hC₀ : 0 ≤ C₀) (hω : C * L + 1 ≤ ω) :
    TranscriptHalvingW p d L ω (C₀ * ω ^ (d - 2)) N := by
  rw [transcriptHalvingW_iff]
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  obtain ⟨m₁, J₁, φ₁, h⟩ := halving_core hraw hcap hL hC hC₀ hω G Λ T hT m₀ J₀ φ₀ hs ρ hρ
  refine ⟨m₁, J₁, φ₁, fun K hK => ?_⟩
  obtain ⟨t, h1, -, h3, h4⟩ := h K hK
  exact ⟨t, h1, h3, h4⟩

/-- **The relative form of [PIT26, Theorem 1.3] at arity `d`, ledger form** (deterministic): from
the raw halving at arity `d` and the relative capture on proper supports, a pencil of maximum
relative rank `≤ r` modulo a strong list is captured by a strong list whose ideal contains the old
generators and whose weighted length has grown by `≤ 2 C₀ ω^(d-2) r`. -/
theorem relative_capture_ledger {p d : ℕ} [Fact p.Prime] {L C C₀ ω : ℝ} {N : ℕ}
    (hraw : RawHalving p d L C₀ N) (hcap : RelCapOn p d L C) (hL : 0 ≤ L) (hC : 0 < C)
    (hC₀ : 0 ≤ C₀) (hω : C * L + 1 ≤ ω)
    (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p) (hT : IsTensorPencil p T)
    (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (hs : StrongList p L J₀ φ₀) (r : ℕ) (hr : ∀ a, RelRankLE p J₀ φ₀ (T a) r) :
    ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
      StrongList p L J₁ φ₁ ∧ GenLE p (gens J₀ φ₀) (gens J₁ φ₁) ∧
      wlen ω J₁ ≤ wlen ω J₀ + 2 * (C₀ * ω ^ (d - 2)) * r ∧ ∀ a, InIdealOf p J₁ φ₁ (T a) := by
  have hω1 : 1 ≤ ω := by nlinarith [mul_nonneg hC.le hL]
  have hC' : 0 ≤ C₀ * ω ^ (d - 2) := by positivity
  have key : ∀ (k : ℕ) (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d))
      (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p), StrongList p L J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
      ρ < 2 ^ k → (∀ a, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
      ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
        StrongList p L J₁ φ₁ ∧ GenLE p (gens J₀ φ₀) (gens J₁ φ₁) ∧
        wlen ω J₁ ≤ wlen ω J₀ + 2 * (C₀ * ω ^ (d - 2)) * ρ ∧
        ∀ a, RelRankLE p J₁ φ₁ (T a) 0 := by
    intro k
    induction k with
    | zero =>
      intro m₀ J₀ φ₀ hs ρ hρ hρ1 hr
      have h0 : ⌊ρ⌋₊ = 0 := Nat.floor_eq_zero.2 (by simpa using hρ1)
      refine ⟨m₀, J₀, φ₀, hs, genLE_refl _, ?_, fun a => by simpa [h0] using hr a⟩
      nlinarith
    | succ k ih =>
      intro m₀ J₀ φ₀ hs ρ hρ hρ1 hr
      obtain ⟨m₁, J₁, φ₁, h⟩ :=
        halving_core hraw hcap hL hC hC₀ hω G Λ T hT m₀ J₀ φ₀ hs ρ hρ
      obtain ⟨t, h1, h2, h3, h4⟩ := h ⊤ (fun a _ => hr a)
      obtain ⟨m₂, J₂, φ₂, g1, g2, g3, g4⟩ := ih (m₁ t) (J₁ t) (φ₁ t) h1 (ρ / 2) (by positivity)
        (by rw [pow_succ] at hρ1; linarith) (fun a => h4 a Submodule.mem_top)
      exact ⟨m₂, J₂, φ₂, g1, genLE_trans h2 g2, by linarith, g4⟩
  obtain ⟨m₁, J₁, φ₁, h1, h2, h3, h4⟩ := key r m₀ J₀ φ₀ hs r (Nat.cast_nonneg r)
    (by exact_mod_cast Nat.lt_two_pow_self) (fun a => by simpa using hr a)
  exact ⟨m₁, J₁, φ₁, h1, h2, h3, fun a => inIdealOf_of_relRankLE_zero (h4 a)⟩

/-- **`Ran_d` from the raw halving at arity `d` and the relative capture on proper supports.** -/
theorem ran_of_raw {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (hraw : ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalving p d L₀ C₀ N)
    (hcap : ∃ L C : ℝ, 0 < C ∧ RelCapOn p d L C) :
    ∃ (L ω C : ℝ) (N : ℕ), 1 ≤ ω ∧ 0 < C ∧ (N : ℝ) ≤ C ∧ TranscriptHalvingW p d L ω C N := by
  obtain ⟨L₀, C₀, N, hC₀, hN, hraw⟩ := hraw
  obtain ⟨L₁, C, hC, hcap⟩ := hcap
  set L : ℝ := max (max L₀ L₁) 0 with hLdef
  have hL : 0 ≤ L := le_max_right _ _
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL₁ : L₁ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hω1 : (1 : ℝ) ≤ C * L + 1 := by nlinarith [mul_nonneg hC.le hL]
  have hA : (1 : ℝ) ≤ (C * L + 1) ^ (d - 2) := one_le_pow₀ hω1
  refine ⟨L, C * L + 1, C₀ * (C * L + 1) ^ (d - 2), N, hω1, by positivity, ?_,
    transcriptHalvingW_of_raw (rawHalving_mono hL₀ hraw) (relCapOn_mono hL₁ hcap) hL hC hC₀.le
      le_rfl⟩
  nlinarith

/-- `Ran_d` from the two remaining statements at arity `d`. -/
theorem commonFactorsRan_of_raw {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (hraw : ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalving p d L₀ C₀ N)
    (hcap : ∃ L C : ℝ, 0 < C ∧ RelCapOn p d L C) : CommonFactorsRan p d := by
  obtain ⟨L, ω, C, N, hω, hC, hN, hT⟩ := ran_of_raw hd hraw hcap
  exact ran_of_transcriptW hd hω hC hN hT

/-- The ledger statement `HalvingHighWStmt p` from the two remaining statements at every arity
`3 ≤ d < p` (each allowed to use `Ran_q` for `2 ≤ q < d`). -/
theorem halvingHighW_of_raw (p : ℕ) [Fact p.Prime]
    (h : ∀ d : ℕ, 3 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → CommonFactorsRan p q) →
      (∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalving p d L₀ C₀ N) ∧
      ∃ L C : ℝ, 0 < C ∧ RelCapOn p d L C) :
    HalvingHighWStmt p := by
  intro d hd hdp hlow
  obtain ⟨hraw, hcap⟩ := h d hd hdp hlow
  exact ran_of_raw (by omega) hraw hcap

end RestrictedKAP.PIT.RanSteps.Ledger
