module

public import RestrictedAPInverse.Multilinear.Decomposition
public import RestrictedAPInverse.Frozen.Definitions

/-!
# [GM] §12.3: splitting the multiaffine phase into a multilinear part and lower-order parts

The claim splitting off the multilinear part ([GM] L4263), `k = m + 3`: for a global multiaffine `Φ : G^{k-2} → G`
(`G = 𝔽_pⁿ`) the form `φ(a_{[k-1]}) = -Φ(a_{[k-2]}) · a_{k-1}` is a multiaffine form on `G^{k-1}` and
`φ = φ^ml + φ_1 + ⋯ + φ_{k-1}` where `φ^ml` is multilinear and each `φ_i` is multiaffine and does not depend on `a_i`.

The decomposition is `multilinPart` (`φ = ∑_I φ_I`): `φ^ml = φ_{univ}` and `φ_i` is the sum of the `φ_I` with `I ≠ univ`
whose least missing coordinate is `i`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse
namespace GM

variable (p : ℕ) {n : ℕ}

lemma isMultiaffine_phase [Fact p.Prime] (m : ℕ) (Φ : (Fin (m + 1) → (Fin n → ZMod p)) → (Fin n → ZMod p))
    (hΦ : IsMultiaffine (G := fun _ : Fin (m + 1) => Fin n → ZMod p) Φ) :
    IsMultiaffine (G := fun _ : Fin (m + 2) => Fin n → ZMod p)
      (fun a : Fin (m + 2) → (Fin n → ZMod p) => -(Φ (Fin.init a) ⬝ᵥ a (Fin.last (m + 1)))) := by
  intro d x a b c
  induction d using Fin.lastCases with
  | last =>
    simp only [Fin.init_update_last, Function.update_self]
    simp only [dotProduct_add, dotProduct_sub]
    ring
  | cast j =>
    have hl : ∀ v, (Function.update x (Fin.castSucc j) v) (Fin.last (m + 1)) = x (Fin.last (m + 1)) :=
      fun v => Function.update_of_ne (Fin.castSucc_lt_last j).ne' _ _
    simp only [Fin.init_update_castSucc, hl]
    rw [hΦ j (Fin.init x) a b c]
    simp only [add_dotProduct, sub_dotProduct]
    ring

section parts

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  {H : Type*} [AddCommGroup H]

omit [Fintype ι] in
lemma isMultiaffine_sum {s : Finset (Finset ι)} {f : Finset ι → (∀ i, G i) → H}
    (h : ∀ I ∈ s, IsMultiaffine (f I)) : IsMultiaffine (fun a => ∑ I ∈ s, f I a) := by
  intro d x a b c
  show ∑ I ∈ s, f I (Function.update x d (a + b - c)) =
    ∑ I ∈ s, f I (Function.update x d a) + ∑ I ∈ s, f I (Function.update x d b) -
      ∑ I ∈ s, f I (Function.update x d c)
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun I hI => h I hI d x a b c

lemma isMultiaffine_multilinPart {α : (∀ i, G i) → H} (hα : IsMultiaffine α) (I : Finset ι) :
    IsMultiaffine (multilinPart α I) := by
  intro d x a b c
  by_cases hd : d ∈ I
  · have h1 := multilinPart_add hα hd x (a + b - c) c
    rw [sub_add_cancel] at h1
    have h2 := multilinPart_add hα hd x a b
    rw [h2] at h1
    exact eq_sub_of_add_eq h1.symm
  · have hc : ∀ v : G d, multilinPart α I (Function.update x d v) = multilinPart α I x := fun v =>
      multilinPart_congr α I fun i hi => Function.update_of_ne (by rintro rfl; exact hd hi) _ _
    simp only [hc]
    abel

end parts

/-- **Splitting off the multilinear part** ([GM] L4263), `k = m + 3`, `G = 𝔽_pⁿ`, `Φ : G^{k-2} → G` global
multiaffine and `φ(a_{[k-1]}) = -Φ(a_{[k-2]}) · a_{k-1}`: `φ` is a multiaffine form on `G^{k-1}`, and
`φ = φ^ml + φ_1 + ⋯ + φ_{k-1}` with `φ^ml` multilinear (a form on all coordinates) and each `φ_i` multiaffine and not depending
on the `i`-th coordinate. -/
theorem split_multilinear_part [Fact p.Prime] (m : ℕ) (Φ : (Fin (m + 1) → (Fin n → ZMod p)) → (Fin n → ZMod p))
    (hΦ : IsMultiaffine (G := fun _ : Fin (m + 1) => Fin n → ZMod p) Φ)
    (φ : (Fin (m + 2) → (Fin n → ZMod p)) → ZMod p)
    (hφ : ∀ a, φ a = -(Φ (Fin.init a) ⬝ᵥ a (Fin.last (m + 1)))) :
    IsMultiaffine (G := fun _ : Fin (m + 2) => Fin n → ZMod p) φ ∧
    ∃ (φml : (Fin (m + 2) → (Fin n → ZMod p)) → ZMod p)
      (φi : Fin (m + 2) → (Fin (m + 2) → (Fin n → ZMod p)) → ZMod p),
      IsFormOn p Finset.univ φml ∧
      (∀ i, IsMultiaffine (G := fun _ : Fin (m + 2) => Fin n → ZMod p) (φi i) ∧
        ∀ a v, φi i (Function.update a i v) = φi i a) ∧
      ∀ a, φ a = φml a + ∑ i, φi i a := by
  have hφe : φ = fun a => -(Φ (Fin.init a) ⬝ᵥ a (Fin.last (m + 1))) := funext hφ
  have hma : IsMultiaffine (G := fun _ : Fin (m + 2) => Fin n → ZMod p) φ := by
    rw [hφe]; exact isMultiaffine_phase p m Φ hΦ
  refine ⟨hma, multilinPart φ Finset.univ, fun i => fun a =>
    ∑ I ∈ (Finset.univ.erase Finset.univ).filter (fun I : Finset (Fin (m + 2)) =>
      (if h : Iᶜ.Nonempty then Iᶜ.min' h else 0) = i), multilinPart φ I a,
    isFormOn_multilinPart hma _, fun i => ⟨?_, ?_⟩, fun a => ?_⟩
  · exact isMultiaffine_sum fun I _ => isMultiaffine_multilinPart hma I
  · intro a v
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨hIu, hgi⟩ := Finset.mem_filter.1 hI
    have hne : Iᶜ.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.compl_eq_empty_iff]
      exact (Finset.mem_erase.1 hIu).1
    have hgi' : Iᶜ.min' hne = i := by simpa [hne] using hgi
    have hi : i ∉ I := by
      have := Iᶜ.min'_mem hne
      rw [hgi', Finset.mem_compl] at this
      exact this
    exact multilinPart_congr φ I fun j hj => Function.update_of_ne (by rintro rfl; exact hi hj) _ _
  · conv_lhs => rw [← sum_multilinPart φ a]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin (m + 2))))]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun I : Finset (Fin (m + 2)) => if h : Iᶜ.Nonempty then Iᶜ.min' h else 0)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

end GM
end RestrictedAPInverse
