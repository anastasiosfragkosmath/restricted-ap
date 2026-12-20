module

public import RestrictedKAP.PIT.ChenYePartial

/-!
# `prop_fibers` (Chen–Ye, Prop `prop:fibers`) from Milićević's `thm:weak`
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.Fibers

open RestrictedAPInverse RestrictedKAP.PIT.ChenYe RestrictedKAP.PIT.ChenYe.Partial
open RestrictedAPInverse.Rank

section Aux

variable {p : ℕ} {k : ℕ} {G : Fin (k + 1 + 1) → Type} [∀ i, AddCommGroup (G i)]

/-- Pull a form on the first `k+1` coordinates back to the first `k+2` coordinates. -/
lemma isFormOn_castSucc {I : Finset (Fin (k + 1))}
    {f : (∀ i : Fin (k + 1), G i.castSucc) → ZMod p}
    (hf : IsFormOn p I (G := fun i : Fin (k + 1) => G i.castSucc) f) :
    IsFormOn p (I.map Fin.castSuccEmb) (fun x : ∀ i, G i => f (fun m => x m.castSucc)) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x a b => ?_⟩
  · exact h _ (Finset.mem_map_of_mem _ hi)
  · obtain ⟨i0, hi0, rfl⟩ := Finset.mem_map.1 hi
    have e : ∀ c : G (Fin.castSuccEmb i0), (fun m : Fin (k + 1) =>
        (Function.update x (Fin.castSuccEmb i0) c) m.castSucc) = Function.update (fun m => x m.castSucc) i0 c :=
      fun c => Function.update_comp_eq_of_injective' x (Fin.castSucc_injective _) i0 c
    simp only [e]
    exact hf.2 i0 hi0 _ a b

lemma upd_eq (x : ∀ i, G i) (y : G (Fin.castSucc (Fin.last k))) (z : G (Fin.last (k + 1))) :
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


theorem fibers_core (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1 + 1) → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
      IsFormOn p Finset.univ T →
        ∃ (s : ℕ) (Γ : MixedLinearMap p G s) (β : ℕ), Γ.IsHomogeneous ∧
          (∀ j, Γ.supp j ⊆ baseSet (k + 1 + 1)) ∧
          (∀ x ∈ Γ.zeroSet, fiberRank p (by omega) T x ≤ β) ∧
          (s : ℝ) + β ≤ C * (arank p T + 1) := by
  classical
  obtain ⟨K, hK, hKall⟩ := LowCodim.weakinverse.{0, 0} (k + 1)
  refine ⟨K, by exact_mod_cast hK, ?_⟩
  intro p _ G _ _ _ T hT
  -- the variety `{lastForm = 0}`
  let r := Fintype.card (G (Fin.last (k + 1)))
  let e : G (Fin.last (k + 1)) ≃ Fin r := Fintype.equivFin _
  let β : MixedLinearMap p (fun i : Fin (k + 1) => G i.castSucc) r :=
    { supp := fun _ => Finset.univ
      comp := fun j x' => T (Fin.snoc (α := G) x' (e.symm j))
      isFormOn := fun j => by
        refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
        · have : x = y := funext fun i => h i (Finset.mem_univ i)
          rw [this]
        · simp only [Fin.snoc_update]
          exact hT.2 i.castSucc (Finset.mem_univ _) _ a b }
  have hβ : ∀ x', x' ∈ β.zeroSet ↔ lastForm T hT x' = 0 := by
    intro x'
    constructor
    · intro h
      refine LinearMap.ext fun y => ?_
      have := h (e y)
      simpa [β, lastForm_apply] using this
    · intro h j
      have := congrArg (fun f => f (e.symm j)) h
      simpa [β, lastForm_apply] using this
  set Nn : ℝ := (Fintype.card (∀ i : Fin (k + 1), G i.castSucc) : ℝ) with hNn
  have hNpos : 0 < Nn := by
    rw [hNn]; exact_mod_cast Fintype.card_pos
  set F : Finset (∀ i : Fin (k + 1), G i.castSucc) :=
    Finset.univ.filter fun x' => lastForm T hT x' = 0 with hF
  have h0 : (0 : ∀ i : Fin (k + 1), G i.castSucc) ∈ F := by
    rw [hF, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, LinearMap.ext fun y => ?_⟩
    rw [lastForm_apply]
    have h := hT.map_update_zero (Finset.mem_univ (Fin.castSucc (0 : Fin (k + 1))))
      (Fin.snoc (α := G) (0 : ∀ i : Fin (k + 1), G i.castSucc) y)
    have e2 : Function.update (Fin.snoc (α := G) (0 : ∀ i : Fin (k + 1), G i.castSucc) y)
        (Fin.castSucc (0 : Fin (k + 1))) 0 = Fin.snoc (α := G) (0 : ∀ i : Fin (k + 1), G i.castSucc) y := by
      exact Function.update_eq_self_iff.2 (by rw [Fin.snoc_castSucc]; rfl)
    rw [e2] at h
    simpa using h
  set c : ℝ := (F.card : ℝ) / Nn with hc
  have hcpos : 0 < c := by
    rw [hc]; exact div_pos (by exact_mod_cast Finset.card_pos.2 ⟨_, h0⟩) hNpos
  have hbias : bias p T = ((c : ℝ) : ℂ) := by
    rw [bias_eq_density T hT, hc, hNn]; push_cast; rfl
  have har : arank p T = Real.logb p c⁻¹ := by
    rw [arank, hbias, Complex.ofReal_re, Real.logb_inv]
  have hV : c * (Fintype.card (∀ i : Fin (k + 1), G i.castSucc) : ℝ) ≤
      ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) := by
    have : (Finset.univ.filter fun y => y ∈ β.zeroSet) = F := by
      ext x'; simp [hF, hβ]
    rw [this, hc, ← hNn, div_mul_cancel₀ _ hNpos.ne']
  obtain ⟨R, γ, hγh, hR, hsub⟩ := hKall (Fin (k + 1)) (by simp) p (fun i => G i.castSucc) β c hcpos hV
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
  let Γ : MixedLinearMap p G S.card :=
    { supp := fun i => (γ.supp (emb i)).map Fin.castSuccEmb
      comp := fun i x => γ.comp (emb i) (fun m => x m.castSucc)
      isFormOn := fun i => isFormOn_castSucc (γ.isFormOn (emb i)) }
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
    let N : G (Fin.castSucc ℓ) →ₗ[ZMod p] (Sc → ZMod p) :=
      AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk'
        (fun y j => γ.comp j (Function.update x' ℓ y))
        (fun a b => funext fun j => (γ.isFormOn j).2 ℓ (hSc j j.2) x' a b))
    let M : G (Fin.castSucc ℓ) →ₗ[ZMod p] (G (Fin.last (k + 1)) → ZMod p) :=
      AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk'
        (fun y z => T (Fin.snoc (α := G) (Function.update x' ℓ y) z))
        (fun a b => funext fun z => by
          simp only [Pi.add_apply, Fin.snoc_update]
          exact hT.2 (Fin.castSucc ℓ) (Finset.mem_univ _) (Fin.snoc (α := G) x' z) a b))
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
      have hb := hsub hmem
      refine LinearMap.mem_ker.2 (funext fun z => ?_)
      have := hb (e z)
      show T (Fin.snoc (α := G) (Function.update x' ℓ y) z) = 0
      simpa [β] using this
    have hrange : Submodule.span (ZMod p) (Set.range fun y : G (yIdx (by omega : 2 ≤ k + 1 + 1)) =>
        fun z : G (zIdx (by omega : 2 ≤ k + 1 + 1)) =>
          T (Function.update (Function.update x (yIdx (by omega : 2 ≤ k + 1 + 1)) y)
            (zIdx (by omega : 2 ≤ k + 1 + 1)) z)) = LinearMap.range M := by
      have : (Set.range fun y : G (yIdx (by omega : 2 ≤ k + 1 + 1)) =>
          fun z : G (zIdx (by omega : 2 ≤ k + 1 + 1)) =>
            T (Function.update (Function.update x (yIdx (by omega : 2 ≤ k + 1 + 1)) y)
              (zIdx (by omega : 2 ≤ k + 1 + 1)) z)) = ((LinearMap.range M : Submodule (ZMod p) (G (Fin.last (k + 1)) → ZMod p)) :
            Set (G (Fin.last (k + 1)) → ZMod p)) := by
        ext f
        simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range]
        constructor <;> rintro ⟨y, rfl⟩ <;> refine ⟨y, funext fun z => ?_⟩
        · exact (congrArg T (upd_eq x y z)).symm
        · exact congrArg T (upd_eq x y z)
      rw [this, Submodule.span_eq]
    have hMN := LinearMap.finrank_range_add_finrank_ker M
    have hNN := LinearMap.finrank_range_add_finrank_ker N
    have hk := Submodule.finrank_mono hker
    have hle : Module.finrank (ZMod p) (LinearMap.range N) ≤ R - S.card := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl]
      simp
    have hfin := congrArg (fun W : Submodule (ZMod p) (G (Fin.last (k + 1)) → ZMod p) =>
      Module.finrank (ZMod p) W) hrange
    unfold fiberRank
    refine le_trans (le_of_eq hfin) ?_
    omega
  · have h1 : ((R - S.card : ℕ) : ℝ) = R - S.card := Nat.cast_sub hsR
    rw [h1]
    have := hR
    linarith

theorem prop_fibers_proof (a : ℕ) (ha : 3 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ T →
          ∃ (s : ℕ) (Γ : MixedLinearMap p G s) (β : ℕ), Γ.IsHomogeneous ∧
            (∀ j, Γ.supp j ⊆ baseSet a) ∧
            (∀ x ∈ Γ.zeroSet, fiberRank p (by omega) T x ≤ β) ∧
            (s : ℝ) + β ≤ C * (arank p T + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 + 1 := ⟨a - 2, by omega⟩
  exact fibers_core k


end RestrictedKAP.PIT.ChenYe.Fibers
