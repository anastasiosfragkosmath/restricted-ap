module

public import RestrictedKAP.PIT.ChenYeE1c
public import RestrictedKAP.PIT.WeakInvE

/-!
# Chen-Ye over an arbitrary finite field `E`: `prop_fibers` (part e)

Milicevic's theorem over `E` (`Fq.weakinverseE`) in `MixedLinearMapE` form, and the `E`-version of
`prop_fibers` (`ChenYeFibers`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

universe u v w

namespace RestrictedKAP.PIT.ChenYe.E

open RestrictedKAP.PIT.ChenYe.Small RestrictedKAP.PIT.ChenYe.Fq
open RestrictedKAP.PIT.ChenYe.Partial (baseSet yIdx zIdx)
open scoped BigOperators Classical

section Mixed

variable {E : Type w} [Field E] {ι : Type v} [DecidableEq ι] {G : ι → Type u}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

/-- A system (finite set of forms on nonempty subsets of `S`) is the zero set of a homogeneous
`MixedLinearMapE` with `|Φ|` components. -/
lemma exists_mixed_of_isSysE {S : Finset ι} {Φ : Set ((∀ i, G i) → E)} (hΦ : IsSysE E S Φ) :
    ∃ γ : MixedLinearMapE E G Φ.ncard, (∀ j, γ.supp j ⊆ S) ∧ γ.IsHomogeneous ∧
      γ.zeroSet = zeroOfE E Φ := by
  obtain ⟨n, f, hf⟩ := hΦ.1.fin_embedding
  have hn : Φ.ncard = n := by
    rw [← hf, ← Set.image_univ, Set.ncard_image_of_injective _ f.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  subst hn
  have hmem : ∀ j, f j ∈ Φ := fun j => hf.subset (Set.mem_range_self j)
  refine ⟨⟨fun j => Classical.choose (hΦ.2 (f j) (hmem j)), f,
    fun j => (Classical.choose_spec (hΦ.2 (f j) (hmem j))).2.2⟩, ?_, ?_, ?_⟩
  · intro j
    exact (Classical.choose_spec (hΦ.2 (f j) (hmem j))).1
  · intro j
    exact (Classical.choose_spec (hΦ.2 (f j) (hmem j))).2.1
  · ext x
    simp only [MixedLinearMapE.zeroSet, Set.mem_setOf_eq, mem_zeroOfE]
    constructor
    · intro h g hg
      obtain ⟨j, rfl⟩ := hf.ge hg
      exact h j
    · intro h j
      exact h _ (hmem j)

end Mixed

section Weak

variable {ι : Type v} [DecidableEq ι] [Fintype ι]

/-- **Milicevic's theorem over an arbitrary finite field** (`E`-version of
`LowCodim.weakinverse`), in the `MixedLinearMapE` form. -/
theorem weakinverseE_mixed (n : ℕ) : ∃ K : ℕ, 0 < K ∧ (Fintype.card ι = n →
    ∀ (E : Type w) [Field E] [Fintype E] (G : ι → Type u) [∀ i, AddCommGroup (G i)]
      [∀ i, Module E (G i)] [∀ i, Fintype (G i)] {r : ℕ} (β : MixedLinearMapE E G r) (c : ℝ),
      0 < c → c * (Fintype.card (∀ i, G i) : ℝ) ≤
        ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) →
      ∃ (R : ℕ) (γ : MixedLinearMapE E G R), γ.IsHomogeneous ∧
        (R : ℝ) ≤ K * (Real.logb (Fintype.card E) c⁻¹ + 1) ∧ γ.zeroSet ⊆ β.zeroSet) := by
  obtain ⟨K, hK, hW⟩ := weakinverseE.{u, v, w} (ι := ι) n
  refine ⟨K, hK, ?_⟩
  intro hι E _ _ G _ _ _ r β c hc hV
  let Ψ : Set ((∀ i, G i) → E) := Set.range β.comp
  have hΨ : IsFormSetE E Finset.univ Ψ :=
    ⟨Set.finite_range _, by
      rintro _ ⟨j, rfl⟩
      exact ⟨β.supp j, Finset.subset_univ _, β.isFormOn j⟩⟩
  have hzero : zeroOfE E Ψ = β.zeroSet := by
    ext x
    simp only [mem_zeroOfE, MixedLinearMapE.zeroSet, Set.mem_setOf_eq, Ψ]
    constructor
    · intro h j; exact h _ ⟨j, rfl⟩
    · rintro h _ ⟨j, rfl⟩; exact h j
  have hV' : c * (RestrictedAPInverse.Rank.slab Finset.univ (fun i => (0 : G i))).card ≤
      ((RestrictedAPInverse.Rank.slab Finset.univ (fun i => (0 : G i))).filter
        (· ∈ zeroOfE E Ψ)).card := by
    rw [RestrictedAPInverse.Rank.slab_univ, hzero]
    simpa using hV
  obtain ⟨Φ, hΦ, hΦr, hΦsub⟩ := hW E G Finset.univ
    (by rw [Finset.card_univ, hι]) (fun _ => 0) Ψ hΨ c hc hV'
  obtain ⟨γ, -, hγh, hγz⟩ := exists_mixed_of_isSysE hΦ
  refine ⟨Φ.ncard, γ, hγh, hΦr, ?_⟩
  rw [hγz, ← hzero]
  exact hΦsub

end Weak

section Aux

variable {E : Type*} [Field E] {k : ℕ} {G : Fin (k + 1 + 1) → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module E (G i)]

/-- Pull a form on the first `k+1` coordinates back to the first `k+2` coordinates. -/
lemma isFormOnE_castSucc {I : Finset (Fin (k + 1))}
    {f : (∀ i : Fin (k + 1), G i.castSucc) → E}
    (hf : IsFormOnE E I (H := fun i : Fin (k + 1) => G i.castSucc) f) :
    IsFormOnE E (I.map Fin.castSuccEmb) (fun x : ∀ i, G i => f (fun m => x m.castSucc)) := by
  have e : ∀ (x : ∀ i, G i) (i0 : Fin (k + 1)) (c : G (Fin.castSuccEmb i0)),
      (fun m : Fin (k + 1) => (Function.update x (Fin.castSuccEmb i0) c) m.castSucc) =
        Function.update (fun m => x m.castSucc) i0 c :=
    fun x i0 c => Function.update_comp_eq_of_injective' x (Fin.castSucc_injective _) i0 c
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x a b => ?_, fun i hi x c a => ?_⟩
  · exact h _ (Finset.mem_map_of_mem _ hi)
  · obtain ⟨i0, hi0, rfl⟩ := Finset.mem_map.1 hi
    simp only [e]
    exact hf.2.1 i0 hi0 _ a b
  · obtain ⟨i0, hi0, rfl⟩ := Finset.mem_map.1 hi
    simp only [e]
    exact hf.2.2 i0 hi0 _ c a

lemma upd_eqE (x : ∀ i, G i) (y : G (Fin.castSucc (Fin.last k))) (z : G (Fin.last (k + 1))) :
    Function.update (Function.update x (Fin.castSucc (Fin.last k)) y) (Fin.last (k + 1)) z =
      Fin.snoc (α := G) (Function.update (fun i : Fin (k + 1) => x i.castSucc) (Fin.last k) y) z := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · have : Fin.castSucc (Fin.castSucc i) ≠ Fin.last (k + 1) := Fin.castSucc_lt_last _ |>.ne
      have h2 : i.castSucc ≠ Fin.last k := Fin.castSucc_lt_last _ |>.ne
      simp [Function.update_of_ne this, Function.update_of_ne h2]

end Aux

theorem fibers_coreE (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E]
      (G : Fin (k + 1 + 1) → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module E (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → E),
      IsFormOnE E Finset.univ T →
        ∃ (s : ℕ) (Γ : MixedLinearMapE E G s) (β : ℕ), Γ.IsHomogeneous ∧
          (∀ j, Γ.supp j ⊆ baseSet (k + 1 + 1)) ∧
          (∀ x ∈ Γ.zeroSet, fiberRank E (by omega) T x ≤ β) ∧
          (s : ℝ) + β ≤ C * (arankE p E T + 1) := by
  classical
  obtain ⟨K, hK, hKall⟩ := weakinverseE_mixed.{0, 0, 0} (ι := Fin (k + 1)) (k + 1)
  refine ⟨K, by exact_mod_cast hK, ?_⟩
  intro p _ E _ _ _ G _ _ _ T hT
  -- the variety `{lastForm = 0}`
  let r := Fintype.card (G (Fin.last (k + 1)))
  let e : G (Fin.last (k + 1)) ≃ Fin r := Fintype.equivFin _
  let β : MixedLinearMapE E (fun i : Fin (k + 1) => G i.castSucc) r :=
    { supp := fun _ => Finset.univ
      comp := fun j x' => T (Fin.snoc (α := G) x' (e.symm j))
      isFormOn := fun j => by
        refine ⟨fun x y h => ?_, fun i _ x a b => ?_, fun i _ x c a => ?_⟩
        · have : x = y := funext fun i => h i (Finset.mem_univ i)
          rw [this]
        · simp only [Fin.snoc_update]
          exact hT.2.1 i.castSucc (Finset.mem_univ _) _ a b
        · simp only [Fin.snoc_update]
          exact hT.2.2 i.castSucc (Finset.mem_univ _) _ c a }
  have hβ : ∀ x', x' ∈ β.zeroSet ↔ ∀ y : G (Fin.last (k + 1)), T (Fin.snoc (α := G) x' y) = 0 := by
    intro x'
    constructor
    · intro h y
      have := h (e y)
      simpa [β] using this
    · intro h j
      simpa [β] using h (e.symm j)
  set Nn : ℝ := (Fintype.card (∀ i : Fin (k + 1), G i.castSucc) : ℝ) with hNn
  have hNpos : 0 < Nn := by
    rw [hNn]; exact_mod_cast Fintype.card_pos
  set F : Finset (∀ i : Fin (k + 1), G i.castSucc) :=
    Finset.univ.filter fun x' => ∀ y : G (Fin.last (k + 1)), T (Fin.snoc (α := G) x' y) = 0
    with hF
  have h0 : (0 : ∀ i : Fin (k + 1), G i.castSucc) ∈ F := by
    rw [hF, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun y => ?_⟩
    have h := isFormOnE_map_update_zero hT (Finset.mem_univ (Fin.castSucc (0 : Fin (k + 1))))
      (Fin.snoc (α := G) (0 : ∀ i : Fin (k + 1), G i.castSucc) y)
    have e2 : Function.update (Fin.snoc (α := G) (0 : ∀ i : Fin (k + 1), G i.castSucc) y)
        (Fin.castSucc (0 : Fin (k + 1))) 0 =
          Fin.snoc (α := G) (0 : ∀ i : Fin (k + 1), G i.castSucc) y := by
      exact Function.update_eq_self_iff.2 (by rw [Fin.snoc_castSucc]; rfl)
    rw [e2] at h
    exact h
  set c : ℝ := (F.card : ℝ) / Nn with hc
  have hcpos : 0 < c := by
    rw [hc]; exact div_pos (by exact_mod_cast Finset.card_pos.2 ⟨_, h0⟩) hNpos
  have hbias : biasE p E T = ((c : ℝ) : ℂ) := by
    rw [biasE_eq_density T hT, hc, hNn]; push_cast; rfl
  have har : arankE p E T = Real.logb (Fintype.card E) c⁻¹ := by
    rw [arankE, hbias, Complex.ofReal_re, Real.logb_inv]
  have hV : c * (Fintype.card (∀ i : Fin (k + 1), G i.castSucc) : ℝ) ≤
      ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) := by
    have : (Finset.univ.filter fun y => y ∈ β.zeroSet) = F := by
      ext x'; simp [hF, hβ]
    rw [this, hc, ← hNn, div_mul_cancel₀ _ hNpos.ne']
  obtain ⟨R, γ, hγh, hR, hsub⟩ := hKall (by simp) E (fun i => G i.castSucc) β c hcpos hV
  rw [← har] at hR
  -- split the equations of `γ`
  let ℓ : Fin (k + 1) := Fin.last k
  let S : Finset (Fin R) := Finset.univ.filter fun j => ℓ ∉ γ.supp j
  let emb := S.orderEmbOfFin rfl
  have hembS : ∀ i, emb i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have hSemb : ∀ j ∈ S, ∃ i, emb i = j := by
    intro j hj
    have : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact this
  let Γ : MixedLinearMapE E G S.card :=
    { supp := fun i => (γ.supp (emb i)).map Fin.castSuccEmb
      comp := fun i x => γ.comp (emb i) (fun m => x m.castSucc)
      isFormOn := fun i => isFormOnE_castSucc (γ.isFormOn (emb i)) }
  have hsR : S.card ≤ R := by simpa using Finset.card_le_univ S
  refine ⟨S.card, Γ, R - S.card, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hγh (emb i)).map
  · intro i m hm
    obtain ⟨m0, hm0, rfl⟩ := Finset.mem_map.1 hm
    have hne : m0 ≠ ℓ := fun h => (Finset.mem_filter.1 (hembS i)).2 (h ▸ hm0)
    have : m0.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 m0.2) (fun h => hne (Fin.ext h))
    simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSuccEmb,
      Fin.val_castSucc]
    omega
  · intro x hx
    set x' : ∀ i : Fin (k + 1), G i.castSucc := fun m => x m.castSucc with hx'
    have hx2 : ∀ i, γ.comp (emb i) x' = 0 := fun i => hx i
    let Sc : Finset (Fin R) := Sᶜ
    have hSc : ∀ j ∈ Sc, ℓ ∈ γ.supp j := by
      intro j hj
      by_contra h
      exact (Finset.mem_compl.1 hj) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    let N : G (Fin.castSucc ℓ) →ₗ[E] (Sc → E) :=
      { toFun := fun y j => γ.comp j (Function.update x' ℓ y)
        map_add' := fun a b => funext fun j => (γ.isFormOn j).2.1 ℓ (hSc j j.2) x' a b
        map_smul' := fun c a => funext fun j => (γ.isFormOn j).2.2 ℓ (hSc j j.2) x' c a }
    let M : G (Fin.castSucc ℓ) →ₗ[E] (G (Fin.last (k + 1)) → E) :=
      { toFun := fun y z => T (Fin.snoc (α := G) (Function.update x' ℓ y) z)
        map_add' := fun a b => funext fun z => by
          simp only [Pi.add_apply, Fin.snoc_update]
          exact hT.2.1 (Fin.castSucc ℓ) (Finset.mem_univ _) (Fin.snoc (α := G) x' z) a b
        map_smul' := fun c a => funext fun z => by
          simp only [Pi.smul_apply, Fin.snoc_update, smul_eq_mul, RingHom.id_apply]
          exact hT.2.2 (Fin.castSucc ℓ) (Finset.mem_univ _) (Fin.snoc (α := G) x' z) c a }
    have hker : LinearMap.ker N ≤ LinearMap.ker M := by
      intro y hy
      have hy' : ∀ j ∈ Sc, γ.comp j (Function.update x' ℓ y) = 0 := fun j hj =>
        congrFun (LinearMap.mem_ker.1 hy) ⟨j, hj⟩
      have hmem : Function.update x' ℓ y ∈ γ.zeroSet := by
        intro j
        by_cases hj : ℓ ∈ γ.supp j
        · exact hy' j (by simpa [Sc, S] using hj)
        · have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
          obtain ⟨i, rfl⟩ := hSemb j hjS
          rw [← hx2 i]
          exact (γ.isFormOn (emb i)).1 _ _ fun m hm => by
            have : m ≠ ℓ := fun h => hj (h ▸ hm)
            exact Function.update_of_ne this _ _
      have hb := (hβ _).1 (hsub hmem)
      refine LinearMap.mem_ker.2 (funext fun z => ?_)
      exact hb z
    have hrange : Submodule.span E (Set.range fun y : G (yIdx (by omega : 2 ≤ k + 1 + 1)) =>
        fun z : G (zIdx (by omega : 2 ≤ k + 1 + 1)) =>
          T (Function.update (Function.update x (yIdx (by omega : 2 ≤ k + 1 + 1)) y)
            (zIdx (by omega : 2 ≤ k + 1 + 1)) z)) = LinearMap.range M := by
      have : (Set.range fun y : G (yIdx (by omega : 2 ≤ k + 1 + 1)) =>
          fun z : G (zIdx (by omega : 2 ≤ k + 1 + 1)) =>
            T (Function.update (Function.update x (yIdx (by omega : 2 ≤ k + 1 + 1)) y)
              (zIdx (by omega : 2 ≤ k + 1 + 1)) z)) =
          ((LinearMap.range M : Submodule E (G (Fin.last (k + 1)) → E)) :
            Set (G (Fin.last (k + 1)) → E)) := by
        ext f
        simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range]
        constructor <;> rintro ⟨y, rfl⟩ <;> refine ⟨y, funext fun z => ?_⟩
        · exact (congrArg T (upd_eqE x y z)).symm
        · exact congrArg T (upd_eqE x y z)
      rw [this, Submodule.span_eq]
    have hMN := LinearMap.finrank_range_add_finrank_ker M
    have hNN := LinearMap.finrank_range_add_finrank_ker N
    have hk := Submodule.finrank_mono hker
    have hle : Module.finrank E (LinearMap.range N) ≤ R - S.card := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl]
      simp
    have hfin := congrArg (fun W : Submodule E (G (Fin.last (k + 1)) → E) =>
      Module.finrank E W) hrange
    unfold fiberRank
    refine le_trans (le_of_eq hfin) ?_
    omega
  · have h1 : ((R - S.card : ℕ) : ℝ) = R - S.card := Nat.cast_sub hsR
    rw [h1]
    have := hR
    linarith

theorem prop_fibersE (a : ℕ) (ha : 3 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E]
        (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module E (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → E),
        IsFormOnE E Finset.univ T →
          ∃ (s : ℕ) (Γ : MixedLinearMapE E G s) (β : ℕ), Γ.IsHomogeneous ∧
            (∀ j, Γ.supp j ⊆ baseSet a) ∧
            (∀ x ∈ Γ.zeroSet, fiberRank E (by omega) T x ≤ β) ∧
            (s : ℝ) + β ≤ C * (arankE p E T + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 + 1 := ⟨a - 2, by omega⟩
  exact fibers_coreE k

end RestrictedKAP.PIT.ChenYe.E
