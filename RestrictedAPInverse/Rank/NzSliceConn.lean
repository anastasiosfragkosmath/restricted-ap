module

public import RestrictedAPInverse.Rank.NzSlices
public import RestrictedAPInverse.Rank.NzArith
public import RestrictedAPInverse.Rank.Bohr

/-!
# `nonzeroConn`: the statement `NzConn k` and the slices ([LukaRank] L378)

`NzConn p G r k` is the proposition `nonzeroConn` for `k` variables (a finset `J` of `k` coordinates, base point `a`), for
all `ρ, γ_1..γ_r`; the induction hypothesis of the proof is `NzConn p G r (k-1)`.
`sliceConn`: for `t ∈ T` (`goodT`) the slice `S ∩ {x_{i₀} = t}` is connected of diameter at most `(2k-1)(2^{k-1}-1)`,
by `NzConn (k-1)` applied to `τ_{t,λ}`-quasirandom slice forms (L378).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- `nonzeroConn` for `k` variables ([LukaRank] L338-L341): `J` is a set of `k` coordinates, `G_J` is the slab
`slab J a`; `ρ` has support `J`, the `γ_i` are forms on `I_i ⊆ J`; if
`𝔼 ep(ρ - ∑_{I_i = J} λ_i γ_i) ≤ η_k` for all `λ`, the set `{γ_i = 0 ∀ i, ρ ≠ 0}` of `G_J` is connected of diameter at
most `(2k+1)(2^k-1)`. -/
def NzConn (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (r k : ℕ) : Prop :=
  ∀ (J : Finset ι) (a : ∀ i, G i) (ρ : (∀ i, G i) → ZMod p) (I : Fin r → Finset ι)
    (γ : Fin r → (∀ i, G i) → ZMod p), J.card = k → IsFormOn p J ρ → (∀ i, I i ⊆ J) →
    (∀ i, IsFormOn p (I i) (γ i)) → QuasiHyp J a ρ I γ →
    IsConnDiamLE (Sset J a ρ γ) ((2 * k + 1) * (2 ^ k - 1))

lemma isMultiaffine_of_isFormOn {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    IsMultiaffine f := by
  intro d x a b c
  by_cases hd : d ∈ I
  · exact addIn_affine (isFormOn_addIn hf hd) x a b c
  · rw [isFormOn_update_notMem hf hd, isFormOn_update_notMem hf hd, isFormOn_update_notMem hf hd,
      isFormOn_update_notMem hf hd]
    ring

lemma tau_update (J : Finset ι) (i₀ : ι) (ρ : (∀ i, G i) → ZMod p) (I : Fin r → Finset ι)
    (γ : Fin r → (∀ i, G i) → ZMod p) (t : G i₀) (lam : Fin r → ZMod p) (x : ∀ i, G i) (w : G i₀) :
    tau J i₀ ρ I γ t lam (Function.update x i₀ w) = tau J i₀ ρ I γ t lam x := by
  simp [tau, sl, topSum, Function.update_idem]

/-- `{x | x ∈ slab J' (a[z]), slice forms} = S ∩ {x_{i₀} = z}`. -/
lemma Sset_slice {J : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ J) (a : ∀ i, G i) (ρ : (∀ i, G i) → ZMod p)
    (γ : Fin r → (∀ i, G i) → ZMod p) (z : G i₀) :
    Sset (J.erase i₀) (Function.update a i₀ z) (sl i₀ z ρ) (fun i => sl i₀ z (γ i)) =
      {x | x ∈ Sset J a ρ γ ∧ x i₀ = z} := by
  ext x
  simp only [Sset, Set.mem_setOf_eq, mem_slab, sl]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hxz : x i₀ = z := by simpa using h1 i₀ (by simp)
    have hx : Function.update x i₀ z = x := by rw [← hxz]; simp
    refine ⟨⟨fun j hj => ?_, ?_, ?_⟩, hxz⟩
    · have := h1 j (fun h => hj (Finset.mem_of_mem_erase h))
      have hji : j ≠ i₀ := fun h => hj (h ▸ hi₀)
      simpa [Function.update_of_ne hji] using this
    · intro i; simpa [hx] using h2 i
    · simpa [hx] using h3
  · rintro ⟨⟨h1, h2, h3⟩, hxz⟩
    have hx : Function.update x i₀ z = x := by rw [← hxz]; simp
    refine ⟨fun j hj => ?_, fun i => by simpa [hx] using h2 i, by simpa [hx] using h3⟩
    by_cases hji : j = i₀
    · subst hji; simpa using hxz
    · rw [Function.update_of_ne hji]
      exact h1 j (fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩))

/-- **The slices are connected** ([LukaRank] L378): for `z ∈ T`, the slice `S_{i₀ : z}` is connected
of diameter at most `(2k-1)(2^{k-1}-1)`, by the induction hypothesis `NzConn (k-1)`. -/
theorem sliceConn {k : ℕ} (hk : 2 ≤ k) (IH : NzConn p G r (k - 1)) {J : Finset ι} (hJ : J.card = k)
    (a : ∀ i, G i) {i₀ : ι} (hi₀ : i₀ ∈ J) {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p J ρ)
    {I : Fin r → Finset ι} (hI : ∀ i, I i ⊆ J) {γ : Fin r → (∀ i, G i) → ZMod p}
    (hγ : ∀ i, IsFormOn p (I i) (γ i)) {z : G i₀} (hz : z ∈ goodT J i₀ a ρ I γ) :
    IsConnDiamLE {x | x ∈ Sset J a ρ γ ∧ x i₀ = z} ((2 * (k - 1) + 1) * (2 ^ (k - 1) - 1)) := by
  have hcard : (J.erase i₀).card = k - 1 := by rw [Finset.card_erase_of_mem hi₀, hJ]
  have hq : QuasiHyp (J.erase i₀) (Function.update a i₀ z) (sl i₀ z ρ) (Ired i₀ I) (fun i => sl i₀ z (γ i)) := by
    intro lam
    show (sbias p (J.erase i₀) (Function.update a i₀ z) (tau J i₀ ρ I γ z lam)).re ≤ _
    have hi : i₀ ∉ J.erase i₀ := by simp
    rw [sbias_update_base hi a z (fun x w => tau_update J i₀ ρ I γ z lam x w)]
    refine (xkrank a hz lam).trans ?_
    rw [hcard]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hJ]
    simpa using eta_step (Fact.out : p.Prime).pos m r
  have := IH (J.erase i₀) (Function.update a i₀ z) (sl i₀ z ρ) (Ired i₀ I) (fun i => sl i₀ z (γ i)) hcard
    (isFormOn_slice hρ i₀ z) (fun i => Finset.erase_subset_erase _ (hI i))
    (fun i => isFormOn_slice (hγ i) i₀ z) hq
  rw [Sset_slice hi₀] at this
  exact this

end RestrictedAPInverse.Rank
