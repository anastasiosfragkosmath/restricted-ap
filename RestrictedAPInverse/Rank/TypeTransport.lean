module

public import RestrictedAPInverse.Rank.Mono

/-!
# Applying `Strong(j+1)` to a form on an arbitrary finite index type

`StrongWith j C D` is stated for a family `G : Fin (j+1) → Type`. The proof of `Strong ⇒ Inner`
([LukaRank] L511-L516) applies Strong to the multilinear form `(x_{I_0}, h) ↦ (∑ λ_j Ψ_j(x_{I_0})) · h` on the product
`G_{I_0} × H`, whose index type is `Option ↥I_0` with the last variable `none` (the coordinate `H`).
`strongWith_on_type` transports `StrongWith j C D` along an equivalence `Fin (j+1) ≃ κ` that sends the last index to
a chosen `s0 : κ` (the generalisation of `exists_equiv_last` and `weak_on_slab` of `Transport.lean` from slabs to
arbitrary index types).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

lemma exists_equiv_last_type {κ : Type*} [Fintype κ] {j : ℕ} (hκ : Fintype.card κ = j + 1) (s0 : κ) :
    ∃ e : Fin (j + 1) ≃ κ, e (Fin.last j) = s0 := by
  let e0 : Fin (j + 1) ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  refine ⟨(Equiv.swap (Fin.last j) (e0.symm s0)).trans e0, ?_⟩
  simp

section OnType

variable {p : ℕ} [Fact p.Prime]

/-- **`Strong(j+1)` on an arbitrary index type `κ` of cardinality `j+1`, with a chosen last coordinate `s0`.** The supports
`I t` are non-empty subsets of `κ` not containing `s0`; `β t` is a form on `I t`, `γ t` a form on the complement. -/
theorem strongWith_on_type {j : ℕ} {C D : ℝ} (hS : StrongWith j C D) {κ : Type} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = j + 1) (s0 : κ) (G : κ → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α)
    {c : ℝ} (hc : 0 < c) (hcb : c ≤ (bias p α).re) :
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
      ∃ (I : Fin r → Finset κ) (β γ : Fin r → (∀ i, G i) → ZMod p),
        (∀ t, (I t).Nonempty ∧ s0 ∉ I t ∧ IsFormOn p (I t) (β t) ∧ IsFormOn p (I t)ᶜ (γ t)) ∧
        ∀ x, α x = ∑ t, β t x * γ t x := by
  obtain ⟨e, he⟩ := exists_equiv_last_type hκ s0
  let P : (∀ a : Fin (j + 1), G (e a)) ≃ ∀ b, G b := Equiv.piCongrLeft G e
  let Q : (∀ b, G b) → (∀ a : Fin (j + 1), G (e a)) := fun x a => x (e a)
  have hPe : ∀ y a, P y (e a) = y a := fun y a => Equiv.piCongrLeft_apply_apply G e y a
  have hQP : ∀ y, Q (P y) = y := fun y => funext fun a => hPe y a
  have hPQ : ∀ x, P (Q x) = x := by
    intro x
    funext b
    obtain ⟨a, rfl⟩ := e.surjective b
    exact hPe (Q x) a
  have hPupd : ∀ y a (v : G (e a)), P (Function.update y a v) = Function.update (P y) (e a) v := by
    intro y a v
    funext b
    obtain ⟨a', rfl⟩ := e.surjective b
    rw [hPe]
    by_cases hii : a' = a
    · subst hii; simp
    · rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (e.injective h)), hPe]
  have hQupd : ∀ x (a : Fin (j + 1)) (v : G (e a)), Q (Function.update x (e a) v) = Function.update (Q x) a v := by
    intro x a v
    funext a'
    by_cases hii : a' = a
    · subst hii; simp [Q]
    · simp only [Q]
      rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (e.injective h))]
  let α' : (∀ a : Fin (j + 1), G (e a)) → ZMod p := fun y => α (P y)
  have hα' : IsFormOn p Finset.univ α' := by
    refine ⟨fun x y h => ?_, fun i _ y u v => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]
    · simp only [α', hPupd]
      exact hα.2 (e i) (Finset.mem_univ _) (P y) u v
  have hbias : bias p α' = bias p α := by
    unfold bias
    exact Fintype.expect_equiv P _ _ (fun y => rfl)
  obtain ⟨r, hr, I', β', γ', hIβ, hconc⟩ := hS p (fun a => G (e a)) α' hα' c hc (by rw [hbias]; exact hcb)
  refine ⟨r, hr, fun t => (I' t).map e.toEmbedding, fun t x => β' t (Q x), fun t x => γ' t (Q x),
    fun t => ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun x => ?_⟩
  · exact (hIβ t).1.map
  · intro hmem
    obtain ⟨a, ha, hea⟩ := Finset.mem_map.1 hmem
    have : a = Fin.last j := e.injective (by simpa [he] using hea)
    subst this
    exact (Finset.mem_erase.1 ((hIβ t).2.1 ha)).1 rfl
  · intro x y h
    refine (hIβ t).2.2.1.1 (Q x) (Q y) fun a ha => ?_
    exact h (e a) (Finset.mem_map.2 ⟨a, ha, rfl⟩)
  · intro i hi x u v
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    show β' t (Q (Function.update x (e a) (u + v))) =
      β' t (Q (Function.update x (e a) u)) + β' t (Q (Function.update x (e a) v))
    rw [hQupd, hQupd, hQupd]
    exact (hIβ t).2.2.1.2 a ha (Q x) u v
  · intro x y h
    refine (hIβ t).2.2.2.1 (Q x) (Q y) fun a ha => ?_
    refine h (e a) ?_
    simp only [Finset.mem_compl, Finset.mem_map_equiv] at ha ⊢
    simpa using ha
  · intro i hi x u v
    obtain ⟨a, rfl⟩ := e.surjective i
    have ha : a ∈ (I' t)ᶜ := by
      simp only [Finset.mem_compl, Finset.mem_map_equiv] at hi ⊢
      simpa using hi
    show γ' t (Q (Function.update x (e a) (u + v))) =
      γ' t (Q (Function.update x (e a) u)) + γ' t (Q (Function.update x (e a) v))
    rw [hQupd, hQupd, hQupd]
    exact (hIβ t).2.2.2.2 a ha (Q x) u v
  · have := hconc (Q x)
    simp only [α', hPQ] at this
    exact this

end OnType

end RestrictedAPInverse.Rank
