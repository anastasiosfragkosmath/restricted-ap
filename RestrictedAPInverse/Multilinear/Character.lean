module

public import RestrictedAPInverse.Fourier.Basic

/-!
# Characters of a finite `F_p`-vector space
`expect_ep_addMonoidHom`: for an additive map `ℓ : V → F_p` on a finite abelian group `V`,
`𝔼_x e_p(ℓ x) = 1` if `ℓ = 0` and `0` otherwise. This is the orthogonality used throughout [Mil26], [LukaRank] and
[SchSis] on abstract spaces (the coordinate version for `Fin m → ZMod p` is `expect_ep_dotProduct`).
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Fintype V]

open Classical in
/-- Orthogonality of the characters `x ↦ e_p(ℓ x)` of a finite abelian group. -/
theorem expect_ep_addMonoidHom (ℓ : V →+ ZMod p) :
    𝔼 x, ep p (ℓ x) = if ℓ = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [ep_zero]
  · obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h (AddMonoidHom.ext hcon)
    have hshift : (𝔼 x, ep p (ℓ x)) = ep p (ℓ v) * 𝔼 x, ep p (ℓ x) := by
      have := Fintype.expect_equiv (Equiv.addRight v) (fun x => ep p (ℓ (x + v))) (fun y => ep p (ℓ y))
        (fun x => by rw [Equiv.coe_addRight])
      refine this.symm.trans ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [map_add, ep_add, mul_comm]
    have h1 : (ep p (ℓ v) - 1) * (𝔼 x, ep p (ℓ x)) = 0 := by
      rw [sub_mul, ← hshift]
      ring
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2) (ep_ne_one p hv)
    · exact h2

end RestrictedAPInverse
