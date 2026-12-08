module

public import RestrictedAPInverse.Mil26E.StrFmultTransport
public import RestrictedAPInverse.Mil26E.PassStepQPL

/-!
# [Mil26] §2.3: the face-agreement lemma FL

Step `second-part-formula` of `mlmaps-pass-step-proposition` (arXiv:2609.33733v2/multihom2.tex L730-L735), with a corrected
argument. The printed last sentence
("apply Theorem 4 for lower arities") does not follow from marginal agreement sets; the correction is the following lemma, proved by
*successive restriction of the ambient dense set*, one face at a time.

* `face_agreement` — **Lemma FL**. Assume Theorem 4 for the arities `1 ≤ n ≤ k` (`hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n`,
  the strong induction hypothesis, a source premise). For `φ` a Freiman multihomomorphism on `A ⊆ G_{[0,k]}`, `s ∈ G_{[k]}` and
  `R ⊆ G_0 × G_{[k]}` of density `ρ` with `(x, K.piecewise w s) ∈ A` for all `(x, w) ∈ R`, all `K ⊆ [k]` (★), there are
  `R' ⊆ R` of density `qpLower C e ρ` and multiaffine `Ψ_K` (`K ⊊ [k]`) with `φ(x, K.piecewise w s) = Ψ_K(x, w)` on `R'`. The
  constants `C, e` depend on `p, k` (through `hIH`) only and are chosen before the spaces.
* `face_step` — one face `K ⊊ [k]`: Theorem 4 for the `|K| + 1 ≤ k` spaces `G_0, G_K` is applied (via the transport
  `StrFmultTransport`, the index type is `Option ↥K`) to `F_K(x, v) = φ(x, v ⊔ s_{K^c})` on the popular projection of `R`.
* `popular_projection` — the finite counting of FL(a): the projection `D` of a dense `R` to `G_0 × G_K` consisting of the points
  with at least `(ρ/2)|G_{K^c}|` fibre points has density `ρ/2`, and every `E ⊆ D` has a cylinder of `|E| (ρ/2) |G_{K^c}|` points.
* `face_iterate` — induction over a finite set of proper faces; the density map is `faceDens C A ρ = (ρ/2) qpLower C A (ρ/2)`
  and the iterate `faceDens^[2^k - 1]` is quasipolynomial (`QPL_faceDens_iter`, with `QPL.comp`, `QPL.min`).

The maps `Ψ_K` are returned as multiaffine maps on all of `G_{[0,k]}` (`Ψ_K(x, w) := Ψ'_K(x, w_K)` with `Ψ'_K` multiaffine on the
face space `G_0 × G_K`); this is all that the formula `ψ(x, y) = ∑_K (-1)^{k-|K|} Ψ_K(x, y + t)` needs.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Mil26E

section Face

variable {k : ℕ} {G : Fin (k + 1) → Type}

/-- The face space `G_0 × G_K`, indexed by `Option ↥K` (`none ↦ G_0`, `some i ↦ G_{i+1}`). -/
abbrev FaceTy (G : Fin (k + 1) → Type) (K : Finset (Fin k)) : Option {i // i ∈ K} → Type
  | none => G 0
  | some i => G i.1.succ

instance faceAddCommGroup [∀ i, AddCommGroup (G i)] (K : Finset (Fin k)) : ∀ o, AddCommGroup (FaceTy G K o)
  | none => inferInstanceAs (AddCommGroup (G 0))
  | some i => inferInstanceAs (AddCommGroup (G i.1.succ))

instance faceModule {p : ℕ} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] (K : Finset (Fin k)) :
    ∀ o, Module (ZMod p) (FaceTy G K o)
  | none => inferInstanceAs (Module (ZMod p) (G 0))
  | some i => inferInstanceAs (Module (ZMod p) (G i.1.succ))

instance faceFintype [∀ i, Fintype (G i)] (K : Finset (Fin k)) : ∀ o, Fintype (FaceTy G K o)
  | none => inferInstanceAs (Fintype (G 0))
  | some i => inferInstanceAs (Fintype (G i.1.succ))

/-- The restriction of a point of `G_{[0,k]}` to the coordinates `{0} ∪ K`. -/
def restrFace (K : Finset (Fin k)) (z : ∀ i, G i) : ∀ o, FaceTy G K o
  | none => z 0
  | some i => z i.1.succ

/-- The embedding `G_0 × G_K → G_{[0,k]}` filling the coordinates outside `K` with `s`. -/
def embedFace (K : Finset (Fin k)) (s : ∀ i : Fin k, G i.succ) (v : ∀ o, FaceTy G K o) : ∀ i, G i :=
  Fin.cons (α := G) (v none) (fun i => if h : i ∈ K then v (some ⟨i, h⟩) else s i)

lemma embedFace_restrFace (K : Finset (Fin k)) (s : ∀ i : Fin k, G i.succ) (x : G 0) (w : ∀ i : Fin k, G i.succ) :
    embedFace K s (restrFace K (Fin.cons (α := G) x w)) = Fin.cons x (K.piecewise w s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [embedFace, restrFace]
  · by_cases h : j ∈ K
    · simp [embedFace, restrFace, h]
    · simp [embedFace, restrFace, h]

lemma embedFace_update_none (K : Finset (Fin k)) (s : ∀ i : Fin k, G i.succ) (v : ∀ o, FaceTy G K o)
    (a : G 0) :
    embedFace K s (Function.update v none a) = Function.update (embedFace K s v) 0 a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [embedFace]
  · by_cases h : j ∈ K
    · simp [embedFace, h]
    · simp [embedFace, h]

lemma embedFace_update_some (K : Finset (Fin k)) (s : ∀ i : Fin k, G i.succ) (v : ∀ o, FaceTy G K o)
    (j : {i // i ∈ K}) (a : G j.1.succ) :
    embedFace K s (Function.update v (some j) a) = Function.update (embedFace K s v) j.1.succ a := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [embedFace, Function.update_of_ne (Fin.succ_ne_zero _).symm]
  · by_cases h : l ∈ K
    · by_cases hlj : l = j.1
      · obtain ⟨j, hj⟩ := j
        subst hlj
        simp [embedFace, hj]
      · have h1 : (some ⟨l, h⟩ : Option {i // i ∈ K}) ≠ some j := fun e =>
          hlj (by simpa using congrArg Subtype.val (Option.some.inj e))
        have h2 : l.succ ≠ j.1.succ := fun e => hlj (Fin.succ_injective _ e)
        simp [embedFace, h, Function.update_of_ne h1, Function.update_of_ne h2]
    · have hlj : l ≠ j.1 := fun e => h (e ▸ j.2)
      have h2 : l.succ ≠ j.1.succ := fun e => hlj (Fin.succ_injective _ e)
      simp [embedFace, h, Function.update_of_ne h2]

lemma restrFace_update_zero (K : Finset (Fin k)) (z : ∀ i, G i) (a : G 0) :
    restrFace K (Function.update z 0 a) = Function.update (restrFace K z) none a := by
  funext o
  cases o with
  | none => simp [restrFace]
  | some i => simp [restrFace]

lemma restrFace_update_succ_mem (K : Finset (Fin k)) (z : ∀ i, G i) (j : Fin k) (hj : j ∈ K) (a : G j.succ) :
    restrFace K (Function.update z j.succ a) = Function.update (restrFace K z) (some ⟨j, hj⟩) a := by
  funext o
  cases o with
  | none => simp [restrFace, Function.update_of_ne (Fin.succ_ne_zero _).symm]
  | some i =>
    by_cases hij : i.1 = j
    · obtain ⟨i, hi⟩ := i
      subst hij
      simp [restrFace]
    · have h1 : i.1.succ ≠ j.succ := fun e => hij (Fin.succ_injective _ e)
      have h2 : (some i : Option {i // i ∈ K}) ≠ some ⟨j, hj⟩ := fun e =>
        hij (congrArg Subtype.val (Option.some.inj e))
      simp [restrFace, Function.update_of_ne h1, Function.update_of_ne h2]

lemma restrFace_update_succ_notMem (K : Finset (Fin k)) (z : ∀ i, G i) (j : Fin k) (hj : j ∉ K) (a : G j.succ) :
    restrFace K (Function.update z j.succ a) = restrFace K z := by
  funext o
  cases o with
  | none => simp [restrFace, Function.update_of_ne (Fin.succ_ne_zero _).symm]
  | some i =>
    have hij : i.1 ≠ j := fun e => hj (e ▸ i.2)
    have h1 : i.1.succ ≠ j.succ := fun e => hij (Fin.succ_injective _ e)
    simp [restrFace, Function.update_of_ne h1]

end Face

section Pop

variable {X P : Type} [Fintype X] [Fintype P] [DecidableEq P]

/-- **Popular projection** (Lemma FL, (a)): if `R ⊆ X` has density `ρ` and `π : X → P` has all fibres of size at most `M`,
with `|P| M ≤ |X|`, then the set `D` of `v ∈ P` whose fibre in `R` has at least `(ρ/2) M` points has `|D| ≥ (ρ/2)|P|`, and for
every `E ⊆ D` the cylinder `{q ∈ R : π q ∈ E}` has at least `|E| (ρ/2) M` points. -/
lemma popular_projection (π : X → P) (M : ℕ) (hM : 0 < M) (R : Finset X)
    (hfib : ∀ v, (R.filter (fun q => π q = v)).card ≤ M) (hcard : Fintype.card P * M ≤ Fintype.card X)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hR : ρ * Fintype.card X ≤ R.card) :
    ρ / 2 * Fintype.card P ≤
        ((Finset.univ.filter fun v => ρ / 2 * M ≤ ((R.filter fun q => π q = v).card : ℝ)).card : ℝ) ∧
      ∀ E : Finset P, (∀ v ∈ E, ρ / 2 * M ≤ ((R.filter fun q => π q = v).card : ℝ)) →
        (E.card : ℝ) * (ρ / 2 * M) ≤ ((R.filter fun q => π q ∈ E).card : ℝ) := by
  set D : Finset P := Finset.univ.filter fun v => ρ / 2 * M ≤ ((R.filter fun q => π q = v).card : ℝ) with hD
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · have hsum : (R.card : ℝ) = ∑ v, ((R.filter fun q => π q = v).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (s := R) (t := (Finset.univ : Finset P)) (f := π)
        (fun _ _ => Finset.mem_univ _)
      exact_mod_cast this
    have hle : ∀ v, ((R.filter fun q => π q = v).card : ℝ) ≤
        (if v ∈ D then (M : ℝ) else 0) + ρ / 2 * M := by
      intro v
      by_cases hv : v ∈ D
      · rw [if_pos hv]
        have : ((R.filter fun q => π q = v).card : ℝ) ≤ M := by exact_mod_cast hfib v
        have : 0 ≤ ρ / 2 * (M : ℝ) := by positivity
        linarith
      · rw [if_neg hv, zero_add]
        simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
        exact hv.le
    have h2 : (R.card : ℝ) ≤ D.card * M + Fintype.card P * (ρ / 2 * M) := by
      rw [hsum]
      refine (Finset.sum_le_sum fun v _ => hle v).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ]
    have h3 : ρ * ((Fintype.card P : ℝ) * M) ≤ ρ * Fintype.card X :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hρ
    have h4 : ρ / 2 * Fintype.card P * M ≤ D.card * M := by nlinarith
    exact le_of_mul_le_mul_right h4 hMr
  · intro E hE
    have hsum : ((R.filter fun q => π q ∈ E).card : ℝ) = ∑ v ∈ E, ((R.filter fun q => π q = v).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (s := R.filter fun q => π q ∈ E) (t := E) (f := π)
        (fun q hq => (Finset.mem_filter.1 hq).2)
      have e : ∀ v ∈ E, ((R.filter fun q => π q ∈ E).filter fun q => π q = v) = R.filter fun q => π q = v := by
        intro v hv
        ext q
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hv⟩, h3⟩
      rw [Finset.sum_congr rfl fun v hv => by rw [e v hv]] at this
      exact_mod_cast this
    rw [hsum]
    calc (E.card : ℝ) * (ρ / 2 * M) = ∑ _v ∈ E, ρ / 2 * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hE

end Pop

section Step

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

set_option linter.unusedSectionVars false

lemma card_face_mul (K : Finset (Fin k)) :
    Fintype.card (∀ o, FaceTy G K o) * Fintype.card (∀ i : {i // i ∉ K}, G i.1.succ) =
      Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) := by
  rw [Fintype.card_pi, Fintype.card_pi, Fintype.card_pi, Fintype.prod_option, mul_assoc]
  congr 1
  have := Fintype.prod_subtype_mul_prod_subtype (fun i : Fin k => i ∈ K) (fun i => Fintype.card (G i.succ))
  rw [← this]
  convert rfl

/-- **Lemma FL, one face** (`face_step`): for a proper face `K ⊊ [k]`, apply Theorem 4 for the `|K|+1 ≤ k` spaces `G_0, G_K`
to `F_K(x, v) = φ(x, v ⊔ s_{K^c})` on the popular projection of `R` to `G_0 × G_K`, and restrict `R` to the cylinder over the
agreement set. -/
theorem face_step {C A : ℝ} (hStr : ∀ n, 1 ≤ n → n ≤ k → StrOn p n C A) (K : Finset (Fin k))
    (hK : K ≠ Finset.univ) (Aset : Finset (∀ i, G i)) (φ : (∀ i, G i) → H)
    (hφ : IsFreimanMultihom (Aset : Set (∀ i, G i)) φ) (s : ∀ i : Fin k, G i.succ) (ρ : ℝ) (hρ : 0 < ρ)
    (R : Finset (G 0 × ∀ i : Fin k, G i.succ))
    (hR : ρ * (Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ R.card)
    (hstar : ∀ q ∈ R, (Fin.cons q.1 (K.piecewise q.2 s) : ∀ i, G i) ∈ Aset) :
    ∃ R₁ : Finset (G 0 × ∀ i : Fin k, G i.succ), R₁ ⊆ R ∧ ∃ Ψ : (∀ i, G i) → H, IsMultiaffine Ψ ∧
      ρ / 2 * qpLower C A (ρ / 2) * (Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ R₁.card ∧
      ∀ q ∈ R₁, φ (Fin.cons q.1 (K.piecewise q.2 s)) = Ψ (Fin.cons q.1 q.2) := by
  set M : ℕ := Fintype.card (∀ i : {i // i ∉ K}, G i.1.succ) with hMdef
  have hM : 0 < M := Fintype.card_pos
  have hcardEq := card_face_mul (G := G) K
  set π : (G 0 × ∀ i : Fin k, G i.succ) → (∀ o, FaceTy G K o) := fun q => restrFace K (Fin.cons q.1 q.2) with hπ
  have hXcard : Fintype.card (G 0 × ∀ i : Fin k, G i.succ) =
      Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) := Fintype.card_prod _ _
  -- fibres have at most `M` points
  have hfib : ∀ v, (R.filter fun q => π q = v).card ≤ M := by
    intro v
    rw [hMdef, ← Finset.card_univ (α := ∀ i : {i // i ∉ K}, G i.1.succ)]
    refine Finset.card_le_card_of_injOn (fun q i => q.2 i.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro q hq q' hq' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq hq'
    have e1 : π q = π q' := hq.2.trans hq'.2.symm
    have e0 : q.1 = q'.1 := by
      have := congrFun e1 none
      simpa [hπ, restrFace] using this
    have e2 : ∀ i : Fin k, i ∈ K → q.2 i = q'.2 i := by
      intro i hi
      have := congrFun e1 (some ⟨i, hi⟩)
      simpa [hπ, restrFace] using this
    refine Prod.ext e0 (funext fun i => ?_)
    by_cases hi : i ∈ K
    · exact e2 i hi
    · exact congrFun h ⟨i, hi⟩
  obtain ⟨hDcard, hcyl⟩ := popular_projection π M hM R hfib (by rw [hXcard, ← hcardEq]) ρ hρ.le
    (by rw [hXcard]; exact_mod_cast hR)
  set D : Finset (∀ o, FaceTy G K o) :=
    Finset.univ.filter fun v => ρ / 2 * M ≤ ((R.filter fun q => π q = v).card : ℝ) with hD
  -- `D` lies in the preimage of `A`
  have hDA : ∀ v ∈ D, embedFace K s v ∈ Aset := by
    intro v hv
    have hv' : ρ / 2 * M ≤ ((R.filter fun q => π q = v).card : ℝ) := (Finset.mem_filter.1 hv).2
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hpos : 0 < ((R.filter fun q => π q = v).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hv'
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
    obtain ⟨hqR, hqv⟩ := Finset.mem_filter.1 hq
    have : embedFace K s v = Fin.cons q.1 (K.piecewise q.2 s) := by
      rw [← hqv, hπ]
      exact embedFace_restrFace K s q.1 q.2
    rw [this]
    exact hstar q hqR
  -- `F_K` is a Freiman multihomomorphism on `D`
  have hF : IsFreimanMultihom (G := FaceTy G K) (D : Set (∀ o, FaceTy G K o)) (fun v => φ (embedFace K s v)) := by
    intro d v a₁ a₂ a₃ a₄ hq h1 h2 h3 h4
    have h1' := hDA _ (Finset.mem_coe.1 h1)
    have h2' := hDA _ (Finset.mem_coe.1 h2)
    have h3' := hDA _ (Finset.mem_coe.1 h3)
    have h4' := hDA _ (Finset.mem_coe.1 h4)
    cases d with
    | none =>
      simp only [embedFace_update_none] at h1' h2' h3' h4' ⊢
      exact hφ 0 (embedFace K s v) a₁ a₂ a₃ a₄ hq h1' h2' h3' h4'
    | some j =>
      simp only [embedFace_update_some] at h1' h2' h3' h4' ⊢
      exact hφ j.1.succ (embedFace K s v) a₁ a₂ a₃ a₄ hq h1' h2' h3' h4'
  have hKcard : K.card + 1 ≤ k := by
    have : K.card < k := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hK)
      simpa using this
    omega
  obtain ⟨Ψ', hΨ', hcnt⟩ := hStr (K.card + 1) (by omega) hKcard (Option {i // i ∈ K})
    (by simp) (FaceTy G K) H D (ρ / 2) (by positivity)
    hDcard (fun v => φ (embedFace K s v)) hF
  set E : Finset (∀ o, FaceTy G K o) := D.filter fun v => φ (embedFace K s v) = Ψ' v with hE
  refine ⟨R.filter fun q => π q ∈ E, Finset.filter_subset _ _, fun z => Ψ' (restrFace K z), ?_, ?_, ?_⟩
  · intro d
    induction d using Fin.cases with
    | zero =>
      intro z a b c
      simp only [restrFace_update_zero K z]
      exact hΨ' none _ a b c
    | succ j =>
      intro z a b c
      by_cases hj : j ∈ K
      · simp only [restrFace_update_succ_mem K z j hj]
        exact hΨ' (some ⟨j, hj⟩) _ a b c
      · simp only [restrFace_update_succ_notMem K z j hj]
        abel
  · have h1 := hcyl E (fun v hv => (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2)
    have hcE : qpLower C A (ρ / 2) * Fintype.card (∀ o, FaceTy G K o) ≤ (E.card : ℝ) := hcnt
    have hce : ((Fintype.card (∀ o, FaceTy G K o) : ℝ)) * M =
        (Fintype.card (G 0) : ℝ) * Fintype.card (∀ i : Fin k, G i.succ) := by
      exact_mod_cast hcardEq
    have hq0 : 0 ≤ ρ / 2 * (M : ℝ) := by positivity
    calc ρ / 2 * qpLower C A (ρ / 2) * ((Fintype.card (G 0) : ℝ) * Fintype.card (∀ i : Fin k, G i.succ))
        = (qpLower C A (ρ / 2) * Fintype.card (∀ o, FaceTy G K o)) * (ρ / 2 * M) := by rw [← hce]; ring
      _ ≤ (E.card : ℝ) * (ρ / 2 * M) := mul_le_mul_of_nonneg_right hcE hq0
      _ ≤ _ := h1
  · intro q hq
    obtain ⟨_, hqE⟩ := Finset.mem_filter.1 hq
    obtain ⟨_, hF'⟩ := Finset.mem_filter.1 hqE
    have e : embedFace K s (π q) = Fin.cons q.1 (K.piecewise q.2 s) := embedFace_restrFace K s q.1 q.2
    rw [← e]
    exact hF'

end Step

section Iterate

lemma QPL.id : QPL (fun c : ℝ => c) :=
  ⟨1, 1, one_pos, one_pos, fun _ hc _ => by rw [qpLower_one_one hc]; linarith⟩

/-- Composition of quasipolynomial lower bounds. -/
lemma QPL.comp {f g : ℝ → ℝ} (hf : QPL f) (hg : QPL g) (hf1 : ∀ c, 0 < c → c ≤ 1 → f c ≤ 1) :
    QPL (fun c => g (f c)) := by
  obtain ⟨C, A, hC, hA, hf'⟩ := hf
  obtain ⟨C', A', hC', hA', hg'⟩ := hg
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < C + Real.log 2 ^ (1 - A) := add_pos hC (Real.rpow_pos_of_pos hl2 _)
  refine ⟨C' * (C + Real.log 2 ^ (1 - A)) ^ A', A' * A, mul_pos hC' (Real.rpow_pos_of_pos hK _),
    mul_pos hA' hA, fun c hc hc1 => ?_⟩
  have h1 := qpLower_comp hC'.le hA'.le hC.le hA.le hc hc1
  have h2 : qpLower C A c ≤ f c := hf' c hc hc1
  have h3 : qpLower C' A' (qpLower C A c) ≤ qpLower C' A' (f c) :=
    qpLower_mono_c hC'.le hA'.le (qpLower_pos _ _ _) h2 (hf1 c hc hc1)
  exact h1.trans (h3.trans (hg' (f c) ((qpLower_pos _ _ _).trans_le h2) (hf1 c hc hc1)))

lemma QPL.min {f g : ℝ → ℝ} (hf : QPL f) (hg : QPL g) : QPL (fun c => min (f c) (g c)) := by
  obtain ⟨C, A, hC, hA, hf'⟩ := hf
  obtain ⟨C', A', hC', hA', hg'⟩ := hg
  obtain ⟨C₂, A₂, hC₂, hA₂, hb⟩ := exists_qpLower_le_both hC hA hC'
  exact ⟨C₂, A₂, hC₂, hA₂, fun c hc hc1 =>
    le_min ((hb c hc hc1).1.trans (hf' c hc hc1)) ((hb c hc hc1).2.trans (hg' c hc hc1))⟩

/-- The density map of one face step: `ρ ↦ (ρ/2) qpLower C A (ρ/2)`. -/
def faceDens (C A : ℝ) (ρ : ℝ) : ℝ := ρ / 2 * qpLower C A (ρ / 2)

lemma faceDens_pos {C A ρ : ℝ} (hρ : 0 < ρ) : 0 < faceDens C A ρ := by
  unfold faceDens
  have := qpLower_pos C A (ρ / 2)
  positivity

lemma faceDens_le_one {C A ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : faceDens C A ρ ≤ 1 := by
  unfold faceDens
  have h1 : qpLower C A (ρ / 2) ≤ 1 := qpLower_le_one hC (by positivity) (by linarith)
  have h2 := qpLower_pos C A (ρ / 2)
  nlinarith

lemma faceDens_iter_bound {C A : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → 0 < (faceDens C A)^[m] ρ ∧ (faceDens C A)^[m] ρ ≤ 1 := by
  induction m with
  | zero => intro ρ h0 h1; exact ⟨h0, h1⟩
  | succ m ih =>
    intro ρ h0 h1
    rw [Function.iterate_succ_apply]
    exact ih _ (faceDens_pos h0) (faceDens_le_one hC h0 h1)

lemma QPL_faceDens {C A : ℝ} (hC : 0 < C) (hA : 0 < A) : QPL (faceDens C A) :=
  QPL.half.mul (QPL.half_arg ⟨C, A, hC, hA, fun _ _ _ => le_rfl⟩)

lemma QPL_faceDens_iter {C A : ℝ} (hC : 0 < C) (hA : 0 < A) (m : ℕ) : QPL ((faceDens C A)^[m]) := by
  induction m with
  | zero =>
    have e : (faceDens C A)^[0] = fun c => c := by funext c; rfl
    rw [e]; exact QPL.id
  | succ m ih =>
    have := (QPL_faceDens hC hA).comp ih (fun c hc hc1 => (faceDens_iter_bound hC.le 1 c hc hc1).2)
    have e : (faceDens C A)^[m + 1] = fun c => (faceDens C A)^[m] (faceDens C A c) := by
      funext c; exact Function.iterate_succ_apply _ _ _
    rw [e]; exact this

end Iterate

section Agreement

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

/-- Lemma FL, iteration over a finite set of proper faces. -/
theorem face_iterate {C A : ℝ} (hStr : ∀ n, 1 ≤ n → n ≤ k → StrOn p n C A) (Aset : Finset (∀ i, G i))
    (φ : (∀ i, G i) → H) (hφ : IsFreimanMultihom (Aset : Set (∀ i, G i)) φ) (s : ∀ i : Fin k, G i.succ)
    (F : Finset (Finset (Fin k))) (hF : ∀ K ∈ F, K ≠ Finset.univ) :
    ∀ (ρ : ℝ), 0 < ρ → ∀ (R : Finset (G 0 × ∀ i : Fin k, G i.succ)),
      ρ * (Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ R.card →
      (∀ q ∈ R, ∀ K ∈ F, (Fin.cons q.1 (K.piecewise q.2 s) : ∀ i, G i) ∈ Aset) →
      ∃ R' : Finset (G 0 × ∀ i : Fin k, G i.succ), R' ⊆ R ∧
        (faceDens C A)^[F.card] ρ * (Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ R'.card ∧
        ∃ Ψ : Finset (Fin k) → (∀ i, G i) → H, (∀ K ∈ F, IsMultiaffine (Ψ K)) ∧
          ∀ q ∈ R', ∀ K ∈ F, φ (Fin.cons q.1 (K.piecewise q.2 s)) = Ψ K (Fin.cons q.1 q.2) := by
  induction F using Finset.induction_on with
  | empty =>
    intro ρ _ R hR _
    exact ⟨R, subset_rfl, by simpa using hR, fun _ _ => 0, by simp, by simp⟩
  | insert K F hKF ih =>
    intro ρ hρ R hR hstar
    obtain ⟨R₁, hR₁, Ψ₁, hΨ₁, hcard₁, hagr₁⟩ := face_step hStr K (hF K (Finset.mem_insert_self _ _)) Aset φ hφ s ρ
      hρ R hR (fun q hq => hstar q hq K (Finset.mem_insert_self _ _))
    obtain ⟨R', hR', hcard', Ψ, hΨ, hagr⟩ := ih (fun K' hK' => hF K' (Finset.mem_insert_of_mem hK'))
      (faceDens C A ρ) (faceDens_pos hρ) R₁ hcard₁
      (fun q hq K' hK' => hstar q (hR₁ hq) K' (Finset.mem_insert_of_mem hK'))
    refine ⟨R', hR'.trans hR₁, ?_, fun K' => if K' = K then Ψ₁ else Ψ K', ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hKF, Function.iterate_succ_apply]
      exact hcard'
    · intro K' hK'
      by_cases h : K' = K
      · simp only [h, if_true]; exact hΨ₁
      · simp only [h, if_false]
        exact hΨ K' ((Finset.mem_insert.1 hK').resolve_left h)
    · intro q hq K' hK'
      by_cases h : K' = K
      · subst h
        simp only [if_true]
        exact hagr₁ q (hR' hq)
      · simp only [h, if_false]
        exact hagr q hq K' ((Finset.mem_insert.1 hK').resolve_left h)

/-- **Lemma FL (face agreement)** ([Mil26] `second-part-formula`, corrected argument).
Assume Theorem 4 for the arities `1 ≤ n ≤ k` (`hIH`). There are constants `C, e > 0`, depending only on `p, k` (and `hIH`),
such that: for `φ` a Freiman multihomomorphism on `A ⊆ G_{[0,k]}`, a point `s ∈ G_{[k]}`, and `R ⊆ G_0 × G_{[k]}` of density `ρ`
such that `(x, K.piecewise w s) ∈ A` for all `(x, w) ∈ R` and all `K ⊆ [k]` (condition (★)), there are `R' ⊆ R` of density
`qpLower C e ρ` and multiaffine maps `Ψ_K` (`K ⊊ [k]`; extended to all of `G_{[0,k]}`, constant in the coordinates outside
`{0} ∪ K`, a fact that is not needed) with `φ(x, K.piecewise w s) = Ψ_K(x, w)` on `R'`. -/
theorem face_agreement (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (Aset : Finset (∀ i, G i)) (φ : (∀ i, G i) → H), IsFreimanMultihom (Aset : Set (∀ i, G i)) φ →
        ∀ (s : ∀ i : Fin k, G i.succ) (ρ : ℝ), 0 < ρ → ∀ (R : Finset (G 0 × ∀ i : Fin k, G i.succ)),
          ρ * (Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ R.card →
          (∀ q ∈ R, ∀ K : Finset (Fin k), (Fin.cons q.1 (K.piecewise q.2 s) : ∀ i, G i) ∈ Aset) →
          ∃ R' : Finset (G 0 × ∀ i : Fin k, G i.succ), R' ⊆ R ∧
            qpLower C e ρ * (Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ R'.card ∧
            ∃ Ψ : Finset (Fin k) → (∀ i, G i) → H, (∀ K, K ≠ Finset.univ → IsMultiaffine (Ψ K)) ∧
              ∀ q ∈ R', ∀ K, K ≠ Finset.univ → φ (Fin.cons q.1 (K.piecewise q.2 s)) = Ψ K (Fin.cons q.1 q.2) := by
  obtain ⟨C₀, A₀, hC₀, hA₀, hStr⟩ := exists_strOn_uniform k hIH
  set F : Finset (Finset (Fin k)) := (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ with hFdef
  obtain ⟨C, e, hC, he, hb⟩ := QPL_faceDens_iter hC₀ hA₀ F.card
  refine ⟨C, e, hC, he, ?_⟩
  intro G _ _ _ H _ _ _ Aset φ hφ s ρ hρ R hR hstar
  have hNN : (0 : ℝ) < Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) := by positivity
  have hρ1 : ρ ≤ 1 := by
    have h1 : (R.card : ℝ) ≤ Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) := by
      have := Finset.card_le_univ R
      rw [Fintype.card_prod] at this
      exact_mod_cast this
    by_contra hcon
    have := not_le.1 hcon
    nlinarith
  obtain ⟨R', hR', hcard, Ψ, hΨ, hagr⟩ := face_iterate hStr Aset φ hφ s F
    (fun K hK => (Finset.mem_erase.1 hK).1) ρ hρ R hR (fun q hq K _ => hstar q hq K)
  refine ⟨R', hR', le_trans (mul_le_mul_of_nonneg_right (hb ρ hρ hρ1) hNN.le) hcard, Ψ,
    fun K hK => hΨ K (Finset.mem_erase.2 ⟨hK, Finset.mem_univ _⟩), fun q hq K hK =>
      hagr q hq K (Finset.mem_erase.2 ⟨hK, Finset.mem_univ _⟩)⟩

end Agreement

end RestrictedAPInverse.Mil26E
