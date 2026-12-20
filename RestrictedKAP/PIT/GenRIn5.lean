module

public import RestrictedKAP.PIT.GenRIn4

/-!
# The reinsertion step: coefficient comparison for a list with an active set; what remains

References: [R] = `thm14_reinsertion.tex`, Lemma 4.3 (S4), Lemma 3.5; [G] =
`thm14_general.tex`, Lemma 4.4(3).

* `coeff_compare_S` : **[G, Lemma 4.4(3)]** (the comparison (S4) of [R, Lemma 4.3] for the
  components) for a list `(J, g, S)` with the regular-sequence property (`reg_exists`):
  `S = Bq ⊔ Bs`; if `∑_{K ∈ 𝒦} g_K c_K = q + ∑_t g_{K_t} c'_t` with `q ∈ (Bq)_A`, the `K ∈ 𝒦`
  selections of `ℓ` members of `Bs` and the `K_t` selections of at least `ℓ + 1` members of
  `Bs`, then every `c_K` lies in `(S)_{A ∖ ⋃ K}`.
* `ParamSlot p ι h L C` : the **statement** of [R, Lemma 3.5] (the quantitative theorem with a
  parameter slot) in the internal language.  It is *not proved* here; it is recorded as the next
  step of the proof of [R, Theorem 5.1] (see the report of this pass).

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenRIn
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree

section Compare

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {S : Finset κ}

/-- **Coefficient comparison** ([G, Lemma 4.4(3)]; [R, Lemma 4.3 (S4)]) for a list with an
active set `S`. -/
theorem coeff_compare_S (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (hne : ∀ k ∈ S, (J k).Nonempty)
    (hreg : ∀ T, T ⊆ S → T.Nonempty → ∃ k ∈ T, Reg J g T k) {Bq Bs : Finset κ}
    (hBq : Bq ⊆ S) (hBs : Bs ⊆ S) (hdisj : Disjoint Bq Bs)
    (hcov : ∀ k ∈ S, k ∈ Bq ∨ k ∈ Bs) {A : Finset ι} {ℓ : ℕ}
    (c : Finset κ → (∀ i, G i) → ZMod p) (𝒦 : Finset (Finset κ))
    (h𝒦 : ∀ K ∈ 𝒦, K ⊆ Bs ∧ K.card = ℓ ∧ Sel J A K ∧ IsFormOn p (A \ K.biUnion J) (c K))
    {q : (∀ i, G i) → ZMod p} (hq : q ∈ Idl J g Bq A (tb p G))
    {τ : Type} [Fintype τ] (Kt : τ → Finset κ) (ct : τ → (∀ i, G i) → ZMod p)
    (hKt : ∀ t, Kt t ⊆ Bs ∧ ℓ + 1 ≤ (Kt t).card ∧ Sel J A (Kt t) ∧
      IsFormOn p (A \ (Kt t).biUnion J) (ct t))
    (hrel : ∀ x, ∑ K ∈ 𝒦, (∏ k ∈ K, g k x) * c K x =
      q x + ∑ t, (∏ k ∈ Kt t, g k x) * ct t x) :
    ∀ K ∈ 𝒦, c K ∈ Idl J g S (A \ K.biUnion J) (tb p G) := by
  classical
  have hg' : ∀ k : {k // k ∈ S}, IsFormOn p (Js J S k) (gs g S k) := fun k => hg k.1 k.2
  have hne' : ∀ k : {k // k ∈ S}, (Js J S k).Nonempty := fun k => hne k.1 k.2
  obtain ⟨Rp, hR⟩ := exists_isReps hg'
  have hI := indep_of_reg hR hg' (reg_sub hreg)
  set sub : Finset κ → Finset {k // k ∈ S} := fun K => K.subtype (· ∈ S) with hsub
  have hmapsub : ∀ K, K ⊆ S → (sub K).map (Function.Embedding.subtype _) = K :=
    fun K hK => map_subtype_of_subset hK
  have hprod : ∀ K, K ⊆ S → ∀ x, ∏ k' ∈ sub K, gs g S k' x = ∏ k ∈ K, g k x :=
    fun K hK x => Finset.prod_subtype_of_mem (fun k => g k x) hK
  have hbi : ∀ K, K ⊆ S → (sub K).biUnion (Js J S) = K.biUnion J := by
    intro K hK
    ext i
    simp only [hsub, Finset.mem_biUnion, Finset.mem_subtype]
    constructor
    · rintro ⟨k', hk', hi⟩
      exact ⟨k'.1, hk', hi⟩
    · rintro ⟨k, hk, hi⟩
      exact ⟨⟨k, hK hk⟩, hk, hi⟩
  have hsel : ∀ K, K ⊆ S → Sel J A K → Sel (Js J S) A (sub K) := by
    intro K hK hs
    refine ⟨fun a ha b hb hab => ?_, by rw [hbi K hK]; exact hs.2⟩
    exact hs.1 (Finset.mem_coe.2 (Finset.mem_subtype.1 (Finset.mem_coe.1 ha)))
      (Finset.mem_coe.2 (Finset.mem_subtype.1 (Finset.mem_coe.1 hb)))
      (fun h => hab (Subtype.ext h))
  have hcardsub : ∀ K, K ⊆ S → (sub K).card = K.card := by
    intro K hK
    rw [hsub]
    simp only
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun k hk => hK hk)]
  have hsubmono : ∀ K B : Finset κ, K ⊆ B → sub K ⊆ sub B := fun K B h k hk =>
    Finset.mem_subtype.2 (h (Finset.mem_subtype.1 hk))
  have h𝒦S : ∀ K ∈ 𝒦, K ⊆ S := fun K hK => (h𝒦 K hK).1.trans hBs
  have hinj : Set.InjOn sub (𝒦 : Set (Finset κ)) := by
    intro K hK K2 hK2 h
    rw [← hmapsub K (h𝒦S K (Finset.mem_coe.1 hK)),
      ← hmapsub K2 (h𝒦S K2 (Finset.mem_coe.1 hK2)), h]
  set c' : Finset {k // k ∈ S} → (∀ i, G i) → ZMod p :=
    fun K' => c (K'.map (Function.Embedding.subtype _)) with hc'def
  have hc' : ∀ K ∈ 𝒦, c' (sub K) = c K := fun K hK => by
    rw [hc'def]
    simp only
    rw [hmapsub K (h𝒦S K hK)]
  have hdisj' : Disjoint (sub Bq) (sub Bs) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact Finset.disjoint_left.1 hdisj (Finset.mem_subtype.1 hk) (Finset.mem_subtype.1 hk')
  have hcov' : ∀ k' : {k // k ∈ S}, k' ∈ sub Bq ∨ k' ∈ sub Bs := fun k' =>
    (hcov k'.1 k'.2).imp Finset.mem_subtype.2 Finset.mem_subtype.2
  have h𝒦' : ∀ K' ∈ 𝒦.image sub, K' ⊆ sub Bs ∧ K'.card = ℓ ∧ Sel (Js J S) A K' ∧
      IsFormOn p (A \ K'.biUnion (Js J S)) (c' K') := by
    intro K' hK'
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hK'
    obtain ⟨h1, h2, h3, h4⟩ := h𝒦 K hK
    refine ⟨hsubmono _ _ h1, by rw [hcardsub K (h𝒦S K hK)]; exact h2, hsel K (h𝒦S K hK) h3, ?_⟩
    rw [hc' K hK, hbi K (h𝒦S K hK)]
    exact h4
  have hrel' : Mon (Js J S) (gs g S) Rp (Fpred (sub Bq) (sub Bs) (ℓ + 1)) A
      (fun x => ∑ K' ∈ 𝒦.image sub, (∏ k' ∈ K', gs g S k' x) * c' K' x) := by
    have m1 : Mon (Js J S) (gs g S) Rp (Fpred (sub Bq) (sub Bs) (ℓ + 1)) A q :=
      ff_of_idl hR hne' ((idl_subtype_iff hBq).2 hq)
    have m2 : Mon (Js J S) (gs g S) Rp (Fpred (sub Bq) (sub Bs) (ℓ + 1)) A
        (fun x => ∑ t, (∏ k' ∈ sub (Kt t), gs g S k' x) * ct t x) := by
      refine mon_sum hR Finset.univ _ fun t _ => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hKt t
      have hS' := h1.trans hBs
      refine ff_of_prod hR hne' (hsubmono _ _ h1) (by rw [hcardsub _ hS']; exact h2)
        (hsel _ hS' h3) ?_
      rw [hbi _ hS']
      exact h4
    refine (m1.add hR m2).congr fun x => ?_
    rw [Finset.sum_image hinj]
    have e1 : ∑ K ∈ 𝒦, (∏ k' ∈ sub K, gs g S k' x) * c' (sub K) x =
        ∑ K ∈ 𝒦, (∏ k ∈ K, g k x) * c K x :=
      Finset.sum_congr rfl fun K hK => by rw [hprod K (h𝒦S K hK) x, hc' K hK]
    have e2 : ∑ t, (∏ k' ∈ sub (Kt t), gs g S k' x) * ct t x =
        ∑ t, (∏ k ∈ Kt t, g k x) * ct t x :=
      Finset.sum_congr rfl fun t _ => by rw [hprod _ ((hKt t).1.trans hBs) x]
    rw [e1, hrel x, e2]
  have key := coeff_compare hR hI hne' hdisj' hcov' c' (𝒦.image sub) h𝒦' hrel'
  intro K hK
  have h1 := key (sub K) (Finset.mem_image_of_mem sub hK)
  rw [hc' K hK, hbi K (h𝒦S K hK)] at h1
  have h2 := idl_sub_iff.1 h1
  have huniv : (Finset.univ : Finset {k // k ∈ S}).map (Function.Embedding.subtype _) = S := by
    rw [Finset.univ_eq_attach]
    exact Finset.attach_map_val
  rwa [huniv] at h2

end Compare

/-- **[R, Lemma 3.5] (the quantitative theorem with a parameter slot), statement only.**
`𝔅 = (J, g, S)` a proper list on the whole spaces with independent unaries and slopes `≥ L`; the
marked degrees (slot `j`) are `≤ h`; some slot `i₀ ≠ j` lies in no support; `P k` (`k ∈ H`, the
marked generators of degree `h`) forms on `J_k^c` and `pr E ≤ w` with
`∑_{k ∈ H} g_k P_k - E ∈ (𝔅 ∖ H)_{[d]}`.  Then the tuples `(P_k)_{J_k = I}` have tuple ranks
`r I` for `𝔅` with `∑_I r I ≤ C w`.

This is the zero-codimension case of `M(d, h)` for lists with a generator-free slot.  It is
**not proved** in this development. -/
def ParamSlot (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (h : ℕ)
    (L C : ℝ) : Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (j i₀ : ι) (P : κ → (∀ i, G i) → ZMod p) (E : (∀ i, G i) → ZMod p) (w : ℕ),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
    UnInd J g S (fun _ => ⊤) → (∀ A, 2 ≤ A.card → Slope J g S A (fun _ => ⊤) L) →
    (∀ k ∈ S, j ∈ J k → (J k).card ≤ h) → i₀ ≠ j → (∀ k ∈ S, i₀ ∉ J k) →
    (∀ k ∈ S, j ∈ J k → (J k).card = h → IsFormOn p (J k)ᶜ (P k)) →
    PartitionRankLE p E w →
    (fun x => ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * P k x - E x) ∈
      Idl J g (S.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) Finset.univ (fun _ => ⊤) →
    ∃ r : Finset ι → ℕ,
      (∀ I, j ∈ I → I.card = h →
        TrkLE J g S I (fun _ => ⊤) (S.filter fun k => J k = I) P (r I)) ∧
      ((∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J, r I : ℕ) : ℝ) ≤ C * w

end RestrictedKAP.PIT.GenRIn
