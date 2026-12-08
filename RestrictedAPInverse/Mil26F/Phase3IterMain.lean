module

public import RestrictedAPInverse.Mil26F.Phase3IterRound

/-!
# [Mil26] §7, the regularization iteration: the iteration and its termination

Regularization iteration in `inductivemlbogstep` ([Mil26] L1565-L1567, arXiv:2609.33733v2/multihom2.tex).

* `RegState.step`: a round (`round_out`) extends a state: the entry `(θ'_new, γ'_new)` is appended to the lists and the
  vector `μ` is appended to `λ_{x,·}` for `x ∈ Y` (the vectors stay independent because `μ ∉ Λ_x`);
  `Σ_x s_x` grows by `|Y| ≥ δ`;
* `reg_terminate`: the potential `Σ_x s_x ≤ r |G₀|` (the `λ_{x,i}` are independent in `F_p^r`) bounds the number of rounds:
  the iteration stops at a state where (ii) and (iii) hold, and its lists have length `n ≤ 1 + r (m+1)^{2r} / q` (the `1` is the initial zero entry, so that `m' ≥ 1` as printed), `q = qpLower C E (regC0 …)`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

section LinExt

variable {p r : ℕ} [Fact p.Prime]

lemma lin_ext_succ {s s' : ℕ} (h : s' = s + 1) (f g : ℕ → (Fin r → ZMod p)) (hfg : ∀ i < s, g i = f i)
    (hlin : LinearIndependent (ZMod p) (fun i : Fin s => f i))
    (hμ : g s ∉ Submodule.span (ZMod p) (Set.range fun i : Fin s => f i)) :
    LinearIndependent (ZMod p) (fun i : Fin s' => g i) := by
  subst h
  have : (fun i : Fin (s + 1) => g i) = Fin.snoc (α := fun _ => Fin r → ZMod p) (fun i : Fin s => f i) (g s) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [hfg j j.2]
  rw [this]
  exact hlin.finSnoc hμ

lemma lin_ext_same {s s' : ℕ} (h : s' = s) (f g : ℕ → (Fin r → ZMod p)) (hfg : ∀ i < s, g i = f i)
    (hlin : LinearIndependent (ZMod p) (fun i : Fin s => f i)) :
    LinearIndependent (ZMod p) (fun i : Fin s' => g i) := by
  subst h
  have : (fun i : Fin s' => g i) = fun i : Fin s' => f i := funext fun i => hfg i i.2
  rw [this]
  exact hlin

end LinExt

section Step

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Module (ZMod p) G₀]
  [Fintype G₀] [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- Adding a round to a state: the new entry `(θ'_new, γ'_new)` and the vector `μ` for the points of `Y`. -/
theorem RegState.step {d : MLBogData p k m r G₀ G} {q δ : ℝ} (S : RegState d q δ) (μ : Fin r → ZMod p)
    (θn : G₀ → (∀ i : d.I, G i.1) → ZMod p) (γn : (∀ i : d.I, G i.1) → ZMod p) (Y : Finset G₀)
    (hθ : ∀ x, IsFormOn p (Finset.univ : Finset d.I) (θn x)) (hθa : ∀ x x' u, θn (x + x') u = θn x u + θn x' u)
    (hγ : IsFormOn p (Finset.univ : Finset d.I) γn) (hμ : ∀ v ∈ Y, μ ∉ S.Lam v) (hδ : δ ≤ Y.card)
    (hbias : ∀ v ∈ Y, q ≤
      (bias p fun u : ∀ i : d.I, G i.1 => comb (d.α v) μ (sliceI d.I 0 u) - θn v u - γn u).re) :
    ∃ S' : RegState d q δ, S'.n = S.n + 1 ∧ ∑ x, (S.s x : ℝ) + δ ≤ ∑ x, (S'.s x : ℝ) := by
  have hs : ∀ x, (if x ∈ Y then S.s x + 1 else S.s x) = S.s x + (if x ∈ Y then 1 else 0) := by
    intro x; split_ifs <;> rfl
  have hsum : ∑ x, ((if x ∈ Y then S.s x + 1 else S.s x : ℕ) : ℝ) = ∑ x, (S.s x : ℝ) + Y.card := by
    simp only [hs, Nat.cast_add]
    rw [Finset.sum_add_distrib]
    congr 1
    simp
  refine ⟨{
    n := S.n + 1
    θ' := Function.update S.θ' S.n θn
    γ' := Function.update S.γ' S.n γn
    s := fun x => if x ∈ Y then S.s x + 1 else S.s x
    lam := fun x => if x ∈ Y then Function.update (S.lam x) (S.s x) μ else S.lam x
    pos := Nat.succ_pos _
    θ'_form := ?_
    θ'_add := ?_
    γ'_form := ?_
    lin := ?_
    inv := ?_
    cnt := ?_ }, rfl, ?_⟩
  · intro j hj x
    by_cases h : j = S.n
    · subst h; simpa using hθ x
    · simpa [Function.update_of_ne h] using S.θ'_form j (by omega) x
  · intro j hj x x' u
    by_cases h : j = S.n
    · subst h; simpa using hθa x x' u
    · simpa [Function.update_of_ne h] using S.θ'_add j (by omega) x x' u
  · intro j hj
    by_cases h : j = S.n
    · subst h; simpa using hγ
    · simpa [Function.update_of_ne h] using S.γ'_form j (by omega)
  · intro x
    by_cases hx : x ∈ Y
    · refine lin_ext_succ (by simp only [hx, ↓reduceIte]) (S.lam x) _ (fun i hi => ?_) (S.lin x) ?_
      · simp only [hx, ↓reduceIte]
        exact Function.update_of_ne (by omega) _ _
      · have h := hμ x hx
        simp only [hx, ↓reduceIte, Function.update_self]
        exact h
    · exact lin_ext_same (by simp only [hx, ↓reduceIte]) (S.lam x) _
        (fun i hi => by simp only [hx, ↓reduceIte]) (S.lin x)
  · intro x i hi
    by_cases hx : x ∈ Y
    · simp only [hx, ↓reduceIte] at hi ⊢
      by_cases his : i < S.s x
      · obtain ⟨j, hj, hjb⟩ := S.inv x i his
        refine ⟨j, by omega, ?_⟩
        rw [Function.update_of_ne (by omega : i ≠ S.s x), Function.update_of_ne (by omega : j ≠ S.n),
          Function.update_of_ne (by omega : j ≠ S.n)]
        exact hjb
      · have hi' : i = S.s x := by omega
        subst hi'
        refine ⟨S.n, Nat.lt_succ_self _, ?_⟩
        simpa using hbias x hx
    · simp only [hx, ↓reduceIte] at hi ⊢
      obtain ⟨j, hj, hjb⟩ := S.inv x i hi
      refine ⟨j, by omega, ?_⟩
      rw [Function.update_of_ne (by omega : j ≠ S.n), Function.update_of_ne (by omega : j ≠ S.n)]
      exact hjb
  · rw [hsum]
    have := S.cnt
    push_cast
    nlinarith
  · rw [hsum]
    linarith

end Step

section Terminate

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Module (ZMod p) G₀]
  [Fintype G₀] [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **Termination of the iteration** ([Mil26] L1566-L1567): there is a state at which (ii) and (iii)
hold for `Λ = ⟨λ_{x,i}⟩`, and its list has length `n ≤ 1 + r (m+1)^{2r} / q`, `q = qpLower C E (regC0 …)`. -/
theorem reg_terminate (d : MLBogData p k m r G₀ G) (hI : d.I.Nonempty) (X : Finset G₀) (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) (D : ℕ) (C E : ℝ) (hC : 0 < C) (hE : 0 < E)
    (hCE : ∀ n, 1 ≤ n → n ≤ k → BiasedConcl p C E n) :
    ∃ S : RegState d (qpLower C E (regC0 p k m r d.I.card D η))
        (qpLower C E (regC0 p k m r d.I.card D η) * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r))),
      d.CondII X S.Lam η ∧ d.CondIII X S.Lam η D ∧
        (S.n : ℝ) ≤ 1 + (r : ℝ) * ((m + 1 : ℝ) ^ (2 * r)) / qpLower C E (regC0 p k m r d.I.card D η) := by
  set q := qpLower C E (regC0 p k m r d.I.card D η) with hq
  set δ : ℝ := q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) with hδ
  have hqpos : 0 < q := qpLower_pos _ _ _
  have hNpos : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have hPpos : (0 : ℝ) < ((m + 1 : ℝ)) ^ (2 * r) := by positivity
  have hδpos : 0 < δ := by positivity
  have hround : ∀ S : RegState d q δ, ¬ (d.CondII X S.Lam η ∧ d.CondIII X S.Lam η D) →
      ∃ S' : RegState d q δ, ∑ x, S.s x < ∑ x, S'.s x := by
    intro S hS
    obtain ⟨μ, θn, γn, Y, h1, h2, h3, h4, h5, h6⟩ := round_out d hI X S.Lam η hη hη1 D C E hC hE hCE hS
    obtain ⟨S', -, hS'⟩ := S.step μ θn γn Y h1 h2 h3 h4 h5 h6
    refine ⟨S', ?_⟩
    have : (∑ x, S.s x : ℝ) < ∑ x, S'.s x := by
      have := hS'; push_cast at this ⊢; linarith
    exact_mod_cast this
  have key : ∀ T : ℕ, ∀ S : RegState d q δ, r * Fintype.card G₀ ≤ ∑ x, S.s x + T →
      ∃ S' : RegState d q δ, d.CondII X S'.Lam η ∧ d.CondIII X S'.Lam η D := by
    intro T
    induction T with
    | zero =>
      intro S hS
      by_cases hg : d.CondII X S.Lam η ∧ d.CondIII X S.Lam η D
      · exact ⟨S, hg⟩
      · obtain ⟨S', hS'⟩ := hround S hg
        have := S'.sum_s_le
        omega
    | succ T ih =>
      intro S hS
      by_cases hg : d.CondII X S.Lam η ∧ d.CondIII X S.Lam η D
      · exact ⟨S, hg⟩
      · obtain ⟨S', hS'⟩ := hround S hg
        exact ih S' (by omega)
  obtain ⟨S, hS⟩ := key (r * Fintype.card G₀) (RegState.init d q δ) (by omega)
  refine ⟨S, hS.1, hS.2, ?_⟩
  have h1 := S.cnt
  have h2 : (∑ x, (S.s x : ℝ)) ≤ r * Fintype.card G₀ := by exact_mod_cast S.sum_s_le
  have h3 : ((S.n : ℝ) - 1) ≤ (r : ℝ) * ((m + 1 : ℝ) ^ (2 * r)) / q := by
    rw [le_div_iff₀ hqpos]
    have h4 : ((S.n : ℝ) - 1) * (q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r))) ≤
        r * Fintype.card G₀ := h1.trans h2
    rw [mul_div_assoc', div_le_iff₀ hPpos] at h4
    have : ((S.n : ℝ) - 1) * q * ((Fintype.card G₀ : ℝ)) ≤
        r * ((m + 1 : ℝ) ^ (2 * r)) * (Fintype.card G₀ : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right this hNpos
  linarith

end Terminate

end RestrictedAPInverse.Mil26F
