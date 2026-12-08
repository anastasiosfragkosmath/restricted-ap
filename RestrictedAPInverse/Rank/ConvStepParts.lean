module

public import RestrictedAPInverse.Rank.ConvStepKit

/-!
# The three applications in the step of `Conv`

Step `l-1 → l` of `Conv` ([LukaRank] L618-L648): `BohrApproxSim` to the maps `Ψ_v` (`exists_tau`),
`Inner` to the same maps (`exists_phi`), and `Columns` to `γ` (`exists_delta`), each on the sub-product where the maps live.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Parts

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {G : Fin (j + 2) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma card_erase_eq (d : Fin (j + 2)) : Fintype.card ↥(Finset.univ.erase d) = j + 1 := by
  simp

/-- `BohrApproxSim` applied to the maps `Ψ_v` ([LukaRank] L618-L621). -/
lemma exists_tau (d : Fin (j + 2)) {s : ℕ} (β : Fin s → (∀ i, G i) → ZMod p) (hβ : ∀ v, IsMultiaffine (β v))
    (ε₁ : ℝ) (h0 : 0 < ε₁) (h1 : ε₁ ≤ 1) :
    ∃ u : ℕ, (u : ℝ) < s + Real.logb p ε₁⁻¹ + 1 ∧ ∃ τ : Fin s → (∀ i, G i) → Fin u → ZMod p,
      (∀ v, IsMultiaffine (τ v)) ∧ (∀ v, AgreeOn (Finset.univ.erase d) (τ v)) ∧
      ∀ lam : Fin s → ZMod p,
        {x | ∑ v, lam v • colMap β d v x = 0} ⊆ {x | ∑ v, lam v • τ v x = 0} ∧
        ((Finset.univ.filter fun x : (∀ i, G i) => ∑ v, lam v • τ v x = 0 ∧ ∑ v, lam v • colMap β d v x ≠ 0).card :
          ℝ) ≤ ε₁ * Fintype.card (∀ i, G i) := by
  let e : Fin (j + 1) ≃ ↥(Finset.univ.erase d) := (Fintype.equivFinOfCardEq (card_erase_eq d)).symm
  convert bohrSim_ignoring (p := p) e s (colMap β d) (isMultiaffine_colMap hβ d) (agreeOn_colMap β d) ε₁ h0 h1

/-- **Applying `Inner`** ([LukaRank] L633-L635, L643-L645): `Inner(j+1)` applied to the `s` maps
`Ψ_v` on the `j + 1` coordinates other than `d`; the layers of `φ` internally approximate every `{λ · Ψ = 0}` to error `ε₁`. -/
lemma exists_phi {Ci Di : ℝ} (hI : InnerWith j Ci Di) (d : Fin (j + 2)) {s : ℕ}
    (β : Fin s → (∀ i, G i) → ZMod p) (hβ : ∀ v, IsMultiaffine (β v)) (ε₁ : ℝ) (h0 : 0 < ε₁) :
    ∃ s' : ℕ, (s' : ℝ) ≤ Ci * ((s : ℝ) * Real.logb p (p / ε₁)) ^ Di ∧
      ∃ φ : (∀ i, G i) → Fin s' → ZMod p, IsMultiaffine φ ∧ AgreeOn (Finset.univ.erase d) φ ∧
        ∀ lam : Fin s → ZMod p, IntApprox φ {x | ∑ v, lam v • colMap β d v x = 0} ε₁ := by
  let e : Fin (j + 1) ≃ ↥(Finset.univ.erase d) := (Fintype.equivFinOfCardEq (card_erase_eq d)).symm
  exact innerWith_ignoring hI e (G d → ZMod p) ε₁ h0 s (colMap β d) (isMultiaffine_colMap hβ d)
    (agreeOn_colMap β d)

lemma agreeOn_of_ignores {ι : Type*} [DecidableEq ι] [Fintype ι] {G' : ι → Type*} {V : Type*} {f : (∀ i, G' i) → V}
    {i : ι} (h : ∀ (x : ∀ i, G' i) (z : G' i), f (Function.update x i z) = f x) :
    AgreeOn (Finset.univ.erase i) f := by
  intro x y hxy
  have : y = Function.update x i (y i) := by
    funext a
    by_cases ha : a = i
    · subst ha; simp
    · rw [Function.update_of_ne ha]
      exact (hxy a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩)).symm
  rw [this, h]

lemma ignores_of_agreeOn {ι : Type*} [DecidableEq ι] [Fintype ι] {G' : ι → Type*} {V : Type*} {f : (∀ i, G' i) → V}
    {i : ι} (h : AgreeOn (Finset.univ.erase i) f) (x : ∀ i, G' i) (z : G' i) : f (Function.update x i z) = f x := by
  refine h _ _ fun a ha => ?_
  rw [Function.update_of_ne (Finset.mem_erase.1 ha).1]

lemma agreeOn_mono {ι : Type*} [DecidableEq ι] {G' : ι → Type*} {V : Type*} {f : (∀ i, G' i) → V} {J J' : Finset ι}
    (h : AgreeOn J f) (hJ : J ⊆ J') : AgreeOn J' f :=
  fun x y hxy => h x y fun i hi => hxy i (hJ hi)

/-- **Applying `Columns`** ([LukaRank] L636-L638, L646-L648): `Columns(j+1)` applied to `γ` on the
`j + 1` coordinates other than `n - 1`, the columns being in direction `d = n`; the layers of `δ` externally approximate the
dense columns of `{γ ∈ Λ}` to error `θ₃`, and `δ` ignores `n - 1` and `n`. For `n = 0` the layers `Λ` are empty and nothing is
needed. -/
lemma exists_delta {Cc Dc : ℝ} (hC : ColumnsWith j Cc Dc) (n : ℕ) (d : Fin (j + 2)) (hd : d.val = n) {t : ℕ}
    (γ : (∀ i, G i) → Fin t → ZMod p) (hγ : IsMultiaffine γ)
    (hig : ∀ i : Fin (j + 2), i.val + 1 = n → ∀ (x : ∀ i, G i) (z : G i), γ (Function.update x i z) = γ x)
    (Λ : Finset (Fin t → ZMod p)) (hn0 : n = 0 → Λ = ∅) (θ₃ : ℝ) (hθ₃ : 0 < θ₃) (hθ₃1 : θ₃ ≤ 1)
    (hCc : 0 ≤ Cc) :
    ∃ w : ℕ, (w : ℝ) ≤ Cc * ((t : ℝ) * Real.logb p (p / θ₃)) ^ Dc ∧
      ∃ δ : (∀ i, G i) → Fin w → ZMod p, IsMultiaffine δ ∧ AgreeOn (Finset.univ.erase d) δ ∧
        ExtApprox δ {x | θ₃ * Fintype.card (G d) ≤
          ((Finset.univ.filter fun z : G d => γ (Function.update x d z) ∈ Λ).card : ℝ)} θ₃ := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have hΛ := hn0 rfl
    subst hΛ
    refine ⟨0, by
      have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hlog : 0 ≤ Real.logb p (p / θ₃) := Real.logb_nonneg hp (by
        rw [le_div_iff₀ hθ₃]; nlinarith)
      simpa using mul_nonneg hCc (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg t) hlog) Dc),
      fun _ => fun a => a.elim0, ?_, ?_, ?_⟩
    · intro i x a b c
      exact Subsingleton.elim _ _
    · intro x y _
      exact Subsingleton.elim _ _
    · refine ⟨∅, fun x hx => ?_, ?_⟩
      · exfalso
        have hcard : (0 : ℝ) < Fintype.card (G d) := by exact_mod_cast Fintype.card_pos
        have : θ₃ * Fintype.card (G d) ≤ 0 := by simpa using hx
        nlinarith
      · simp
        positivity
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hn' : n' < j + 2 := by have := d.2; omega
    let i0 : Fin (j + 2) := ⟨n', hn'⟩
    have hag : AgreeOn (Finset.univ.erase i0) γ := agreeOn_of_ignores (hig i0 rfl)
    have hdmem : d ∈ Finset.univ.erase i0 := by
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro h
      have := congrArg Fin.val h
      simp [i0] at this
      omega
    have hcard : Fintype.card ↥(Finset.univ.erase i0) = j + 1 := card_erase_eq i0
    obtain ⟨e, he⟩ := exists_equiv_last_type hcard (⟨d, hdmem⟩ : ↥(Finset.univ.erase i0))
    obtain ⟨w, hw, δ, hδma, hδag, -, hext⟩ := columnsWith_ignoring hC e (d := d) (by rw [he]) θ₃ hθ₃ t γ hγ hag
      (↑Λ : Set (Fin t → ZMod p))
    exact ⟨w, hw, δ, hδma, agreeOn_mono hδag (fun a ha => Finset.mem_erase.2
      ⟨(Finset.mem_erase.1 ha).1, Finset.mem_univ _⟩), by simpa using hext⟩

end Parts

end RestrictedAPInverse.Rank
