module

public import RestrictedKAP.PIT.Thm14BKoszul

/-!
# (S2) at arity four: the bounded presentation of a low-rank element of the old ideal

This is stage (S2) of the plan in `Thm14B.lean` (it replaces "the full-arity presentation at the
end of §3.3" of [PIT26] at `d = 4`).  No `sorry`.

## Statement (`bounded_presentation`)

Fixed data: a `Setup` (boxes `X ≤ Y`, six spaces `𝒬^{st}` of strict slope `L ≥ 866602` on `Y`,
`w` binary-binary error products), four ternary spaces `𝒯_v` of slope `L` for the relative slice
rank.  Let `F = ∑ Φτ^{st} + ∑_v Φθ_v` (`τ^{st} ∈ 𝒬^{st} ⊗ W_{uv}`, `θ_v : X_v → 𝒯_v`) be equal on
`X` to the sum of the `w` error products.  Then there are a sub-box `M ≤ X`, spaces
`D^{st} ≤ 𝒬^{st}`, tensors `τ'^{st}` *with values in `D^{st}` everywhere* and Koszul tensors
`κ^{1t|uv} ∈ 𝒬^{uv} ⊗ 𝒬^{1t}` with

* `codim(M ≤ X) ≤ n`, `dim D^{st} ≤ n`, `L n ≤ C (L w + c)`, `c = codim(X ≤ Y)`,
  `C = 36923523516958` (independent of `L`);
* `θ_v = 0` on `M_v`;
* on `M`: `τ^{1t} = τ'^{1t} + tr κ^{1t|uv}` and `σ^{uv} = σ'^{uv} - κ^{1t|uv}`.

So on `M` the given presentation equals, modulo the trivial (Koszul) syzygies, a presentation with
at most `6n` products, each with one factor a fixed generator
(`bounded_presentation_sum`: `F = ∑ Φτ'^{st}` on `M`).

## Proof

1. (B3) (`b3_four`): the kernels of the `θ_v` have total codimension `λ` in `X`,
   `L λ ≤ C₃ (L w + c)`.  Let `M₀ = X ∩ ker θ`.
2. (B2) (`b2_four`) on `M₀`: every coefficient tensor has a presentation of cost `n₂`,
   `L n₂ ≤ C₂ (L w + c + λ)`: `τ + Kz ∈ D` on a sub-box.  Let `M` be the intersection of the six
   sub-boxes (`codim(M ≤ M₀) ≤ 6 n₂`) and extend `(τ + Kz)|_M` to a tensor `τ_e` with values in `D`
   (`pres_ext`: compose with projections onto the sub-box).
3. For a cut `1t|uv` let `K = Kz_τ + tr Kz_σ ∈ 𝒬^{1t} ⊗ 𝒬^{uv}` (`cut_pres`).  On `M`,
   `Φτ + Φσ = Φτ_e + Φσ_e - ΦK`, and `Φτ_e + Φσ_e` is a sum of `dim D + dim D'` binary-binary
   products.  Summing over the three cuts: `∑ ΦK = ∑ (products) - E` on `M`, a sum of
   `w + 6 n₂` binary-binary products, so by `koszul_rank` every `K` has a row space of dimension
   `r`, `L r ≤ 12 L (w + 6 n₂) + 4 (c + λ + 6 n₂)`.
4. `τ' = τ_e - K` (values in `D + rowSp K`), `σ' = σ_e`, `κ = Kz_σ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Ext

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- A linear projection onto a subspace. -/
theorem exists_proj {E : Type} [AddCommGroup E] [Module F E] (V : Submodule F E) :
    ∃ π : E →ₗ[F] E, (∀ x, π x ∈ V) ∧ ∀ x ∈ V, π x = x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective V.subtype (Submodule.ker_subtype V)
  refine ⟨V.subtype ∘ₗ g, fun x => (g x).2, fun x hx => ?_⟩
  have := congrArg (fun f => (f ⟨x, hx⟩ : E)) hg
  simpa using this

theorem tr_tr (T : Ten F C P A B) : tr (tr T) = T := by
  ext c p a b
  simp

/-- **A presentation with an everywhere-defined small tensor**: the tensor `τ + Kz`, restricted
to the sub-box of a presentation, extends to a tensor with values in `D`. -/
theorem pres_ext {𝒬 : Submodule F (Bil F A B)} {𝒬' : Submodule F (Bil F C P)}
    {XC : Submodule F C} {XP : Submodule F P} {τ : Ten F C P A B} {n : ℕ}
    (h : Pres 𝒬 𝒬' XC XP τ n) :
    ∃ (Kz τe : Ten F C P A B) (D : Submodule F (Bil F A B)) (BC : Submodule F C)
      (BP : Submodule F P), (∀ c p, Kz c p ∈ 𝒬) ∧ (∀ a b, tr Kz a b ∈ 𝒬') ∧ D ≤ 𝒬 ∧ BC ≤ XC ∧
      BP ≤ XP ∧ (∀ c p, τe c p ∈ D) ∧ (∀ c ∈ BC, ∀ p ∈ BP, τ c p + Kz c p = τe c p) ∧
      finrank F D + cdim XC BC + cdim XP BP ≤ n := by
  obtain ⟨Kz, D, BC, BP, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨πC, hπC, hπC'⟩ := exists_proj BC
  obtain ⟨πP, hπP, hπP'⟩ := exists_proj BP
  refine ⟨Kz, (τ + Kz).compl₁₂ πC πP, D, BC, BP, h1, h2, h3, h4, h5, fun c p => ?_,
    fun c hc p hp => ?_, h7⟩
  · have := h6 (πC c) (hπC c) (πP p) (hπP p)
    simpa [LinearMap.compl₁₂_apply] using this
  · simp [LinearMap.compl₁₂_apply, hπC' c hc, hπP' p hp]

/-- **The two presentations of a cut.**  From presentations of `τ ∈ 𝒬 ⊗ W` and `σ ∈ 𝒬' ⊗ W'`
(the two pairs of a cut): on the common box, `τ = τ_e - K + tr κ`, `σ = σ_e - κ` with `K`, `κ`
Koszul, `τ_e`, `σ_e` with values in small spaces, and `Φτ_e + Φσ_e` a sum of
`dim D + dim D'` products. -/
theorem cut_pres {𝒬 : Submodule F (Bil F A B)} {𝒬' : Submodule F (Bil F C P)}
    {XA : Submodule F A} {XB : Submodule F B} {XC : Submodule F C} {XP : Submodule F P}
    {τ : Ten F C P A B} {σ : Ten F A B C P} {n m : ℕ}
    (h : Pres 𝒬 𝒬' XC XP τ n) (h' : Pres 𝒬' 𝒬 XA XB σ m) :
    ∃ (κ : Ten F A B C P) (K τe : Ten F C P A B) (σe : Ten F A B C P)
      (D : Submodule F (Bil F A B)) (D' : Submodule F (Bil F C P))
      (BA : Submodule F A) (BB : Submodule F B) (BC : Submodule F C) (BP : Submodule F P)
      (Ae : Fin (finrank F D) ⊕ Fin (finrank F D') → Bil F A B)
      (Be : Fin (finrank F D) ⊕ Fin (finrank F D') → Bil F C P),
      ((∀ a b, κ a b ∈ 𝒬') ∧ ∀ c p, tr κ c p ∈ 𝒬) ∧
      ((∀ c p, K c p ∈ 𝒬) ∧ ∀ a b, tr K a b ∈ 𝒬') ∧
      (D ≤ 𝒬 ∧ D' ≤ 𝒬') ∧ (BA ≤ XA ∧ BB ≤ XB ∧ BC ≤ XC ∧ BP ≤ XP) ∧
      ((∀ c p, τe c p ∈ D) ∧ ∀ a b, σe a b ∈ D') ∧
      (∀ c ∈ BC, ∀ p ∈ BP, τ c p = τe c p - K c p + tr κ c p) ∧
      (∀ a ∈ BA, ∀ b ∈ BB, σ a b = σe a b - κ a b) ∧
      (∀ a b c p, τe c p a b + σe a b c p = ∑ e, Ae e a b * Be e c p) ∧
      finrank F D + cdim XC BC + cdim XP BP ≤ n ∧
      finrank F D' + cdim XA BA + cdim XB BB ≤ m := by
  obtain ⟨Kz, τe, D, BC, BP, k1, k2, hD, hBC, hBP, hτe, heq, hn⟩ := pres_ext h
  obtain ⟨Kz', σe, D', BA, BB, k1', k2', hD', hBA, hBB, hσe, heq', hm⟩ := pres_ext h'
  obtain ⟨Q, Pc, hQ⟩ := exists_products τe D
  obtain ⟨Q', Pc', hQ'⟩ := exists_products σe D'
  refine ⟨Kz', Kz + tr Kz', τe, σe, D, D', BA, BB, BC, BP, Sum.elim Q Pc', Sum.elim Pc Q',
    ⟨k1', k2'⟩, ⟨fun c p => ?_, fun a b => ?_⟩, ⟨hD, hD'⟩, ⟨hBA, hBB, hBC, hBP⟩, ⟨hτe, hσe⟩,
    fun c hc p hp => ?_, fun a ha b hb => ?_, fun a b c p => ?_, hn, hm⟩
  · simpa using add_mem (k1 c p) (k2' c p)
  · rw [tr_add, tr_tr]
    simpa using add_mem (k2 a b) (k1' a b)
  · rw [← heq c hc p hp]
    simp only [LinearMap.add_apply]
    abel
  · rw [← heq' a ha b hb]
    abel
  · rw [hQ c p (hτe c p) a b, hQ' a b (hσe a b) c p, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Ext

section Main

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

theorem s2_arith {L lam n2 r2 r3 r4 w c cM d : ℕ} (hL : 1 ≤ L)
    (hb3 : L * lam ≤ 1733194 * (L * w + c))
    (hn2 : L * n2 ≤ 72216 * (L * w + (c + lam)))
    (hd : d ≤ 6 * n2) (hcM : cM ≤ c + lam + 6 * n2)
    (h2 : L * r2 ≤ 12 * (L * (w + d)) + 4 * cM)
    (h3 : L * r3 ≤ 12 * (L * (w + d)) + 4 * cM)
    (h4 : L * r4 ≤ 12 * (L * (w + d)) + 4 * cM) :
    L * (lam + 7 * n2 + r2 + r3 + r4) ≤ 36923523516958 * (L * w + c) := by
  have a1 : lam ≤ L * lam := Nat.le_mul_of_pos_left _ hL
  have a2 : n2 ≤ L * n2 := Nat.le_mul_of_pos_left _ hL
  have a3 : L * d ≤ 6 * (L * n2) := by
    calc L * d ≤ L * (6 * n2) := Nat.mul_le_mul_left _ hd
      _ = 6 * (L * n2) := by ring
  have e : L * (lam + 7 * n2 + r2 + r3 + r4) =
      L * lam + 7 * (L * n2) + L * r2 + L * r3 + L * r4 := by ring
  have e' : ∀ x : ℕ, L * (w + x) = L * w + L * x := fun x => by ring
  rw [e]
  rw [e'] at h2 h3 h4
  generalize L * w = W at *
  generalize L * lam = A at *
  generalize L * n2 = N at *
  generalize L * d = Dd at *
  omega

/-- **(S2): the bounded presentation at arity four.**  See the file docstring. -/
theorem bounded_presentation (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
    (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3)
    (hθ1 : ∀ x, θ1 x ∈ 𝒯1) (hθ2 : ∀ x, θ2 x ∈ 𝒯2) (hθ3 : ∀ x, θ3 x ∈ 𝒯3)
    (hθ4 : ∀ x, θ4 x ∈ 𝒯4)
    (hsyz : S.IsSyzR τ2 τ3 τ4 σ23 σ24 σ34 (fun x1 x2 x3 x4 =>
        θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3)) :
    ∃ (n : ℕ) (M : Box4 F X1 X2 X3 X4)
      (D12 : Submodule F (Bil F X1 X2)) (D13 : Submodule F (Bil F X1 X3))
      (D14 : Submodule F (Bil F X1 X4)) (D23 : Submodule F (Bil F X2 X3))
      (D24 : Submodule F (Bil F X2 X4)) (D34 : Submodule F (Bil F X3 X4))
      (τ2' : Ten F X3 X4 X1 X2) (τ3' : Ten F X2 X4 X1 X3) (τ4' : Ten F X2 X3 X1 X4)
      (σ23' : Ten F X1 X4 X2 X3) (σ24' : Ten F X1 X3 X2 X4) (σ34' : Ten F X1 X2 X3 X4)
      (κ2 : Ten F X1 X2 X3 X4) (κ3 : Ten F X1 X3 X2 X4) (κ4 : Ten F X1 X4 X2 X3),
      (M.le S.X ∧ cd4 S.X M ≤ n) ∧
      (M.s1 ≤ LinearMap.ker θ1 ∧ M.s2 ≤ LinearMap.ker θ2 ∧ M.s3 ≤ LinearMap.ker θ3 ∧
        M.s4 ≤ LinearMap.ker θ4) ∧
      (D12 ≤ S.𝒬12 ∧ D13 ≤ S.𝒬13 ∧ D14 ≤ S.𝒬14 ∧ D23 ≤ S.𝒬23 ∧ D24 ≤ S.𝒬24 ∧ D34 ≤ S.𝒬34) ∧
      (finrank F D12 ≤ n ∧ finrank F D13 ≤ n ∧ finrank F D14 ≤ n ∧ finrank F D23 ≤ n ∧
        finrank F D24 ≤ n ∧ finrank F D34 ≤ n) ∧
      ((∀ c p, τ2' c p ∈ D12) ∧ (∀ c p, τ3' c p ∈ D13) ∧ (∀ c p, τ4' c p ∈ D14) ∧
        (∀ a b, σ23' a b ∈ D23) ∧ (∀ a b, σ24' a b ∈ D24) ∧ (∀ a b, σ34' a b ∈ D34)) ∧
      (((∀ a b, κ2 a b ∈ S.𝒬34) ∧ ∀ c p, tr κ2 c p ∈ S.𝒬12) ∧
        ((∀ a b, κ3 a b ∈ S.𝒬24) ∧ ∀ c p, tr κ3 c p ∈ S.𝒬13) ∧
        ((∀ a b, κ4 a b ∈ S.𝒬23) ∧ ∀ c p, tr κ4 c p ∈ S.𝒬14)) ∧
      ((∀ c ∈ M.s3, ∀ p ∈ M.s4, τ2 c p = τ2' c p + tr κ2 c p) ∧
        (∀ a ∈ M.s1, ∀ b ∈ M.s2, σ34 a b = σ34' a b - κ2 a b) ∧
        (∀ c ∈ M.s2, ∀ p ∈ M.s4, τ3 c p = τ3' c p + tr κ3 c p) ∧
        (∀ a ∈ M.s1, ∀ b ∈ M.s3, σ24 a b = σ24' a b - κ3 a b) ∧
        (∀ c ∈ M.s2, ∀ p ∈ M.s3, τ4 c p = τ4' c p + tr κ4 c p) ∧
        (∀ a ∈ M.s1, ∀ b ∈ M.s4, σ23 a b = σ23' a b - κ4 a b)) ∧
      S.L * n ≤ 36923523516958 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) := by
  classical
  have hsyz' := hsyz
  obtain ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, hrel⟩ := hsyz
  -- Step 1: (B3)
  have hb3 := b3_four hF X1 X2 X3 X4 E2 E3 E4 S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 τ2 τ3 τ4 σ23 σ24
    σ34 θ1 θ2 θ3 θ4 hθ1 hθ2 hθ3 hθ4 hsyz'
  set lam : ℕ := cdim S.X.s1 (LinearMap.ker θ1) + cdim S.X.s2 (LinearMap.ker θ2) +
    cdim S.X.s3 (LinearMap.ker θ3) + cdim S.X.s4 (LinearMap.ker θ4) with hlam
  set w : ℕ := Fintype.card E2 + Fintype.card E3 + Fintype.card E4 with hw
  let M0 : Box4 F X1 X2 X3 X4 := ⟨S.X.s1 ⊓ LinearMap.ker θ1, S.X.s2 ⊓ LinearMap.ker θ2,
    S.X.s3 ⊓ LinearMap.ker θ3, S.X.s4 ⊓ LinearMap.ker θ4⟩
  have hM0 : M0.le S.X := ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩
  have hcd0 : cd4 S.X M0 = lam := by
    simp only [cd4, M0, cdim_inf_self', hlam]
  -- Step 2: (B2) on `M0`
  have hsyz0 : (S.restrict M0 hM0).IsSyz τ2 τ3 τ4 σ23 σ24 σ34 :=
    ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, fun x1 h1 x2 h2 x3 h3 x4 h4 => by
      have := hrel x1 h1.1 x2 h2.1 x3 h3.1 x4 h4.1
      have e1 : θ1 x1 = 0 := LinearMap.mem_ker.1 h1.2
      have e2 : θ2 x2 = 0 := LinearMap.mem_ker.1 h2.2
      have e3 : θ3 x3 = 0 := LinearMap.mem_ker.1 h3.2
      have e4 : θ4 x4 = 0 := LinearMap.mem_ker.1 h4.2
      simp only [e1, e2, e3, e4, LinearMap.zero_apply, add_zero] at this
      exact this⟩
  obtain ⟨n2, p2, p3, p4, q23, q24, q34, hn2⟩ := b2_four hF X1 X2 X3 X4 E2 E3 E4
    (S.restrict M0 hM0) (show 11808 ≤ S.L by omega) τ2 τ3 τ4 σ23 σ24 σ34 hsyz0
  have hn2' : S.L * n2 ≤ 72216 * (S.L * w + cd4 S.Y M0) := hn2
  have hcY0 : cd4 S.Y M0 ≤ cd4 S.Y S.X + lam := by
    have := cd4_chain (K := S.Y) hM0
    rwa [hcd0] at this
  -- Step 3: the three cuts
  obtain ⟨κ2, K2, τe2, σe34, D12, D34, BA2, BB2, BC2, BP2, Ae2, Be2, ⟨hκ2, hκ2'⟩, ⟨hK2, hK2'⟩,
    ⟨hD12, hD34⟩, ⟨hBA2, hBB2, hBC2, hBP2⟩, ⟨hτe2, hσe34⟩, hτeq2, hσeq2, hpr2, hc2, hc2'⟩ :=
    cut_pres (show Pres S.𝒬12 S.𝒬34 M0.s3 M0.s4 τ2 n2 from p2)
      (show Pres S.𝒬34 S.𝒬12 M0.s1 M0.s2 σ34 n2 from q34)
  obtain ⟨κ3, K3, τe3, σe24, D13, D24, BA3, BB3, BC3, BP3, Ae3, Be3, ⟨hκ3, hκ3'⟩, ⟨hK3, hK3'⟩,
    ⟨hD13, hD24⟩, ⟨hBA3, hBB3, hBC3, hBP3⟩, ⟨hτe3, hσe24⟩, hτeq3, hσeq3, hpr3, hc3, hc3'⟩ :=
    cut_pres (show Pres S.𝒬13 S.𝒬24 M0.s2 M0.s4 τ3 n2 from p3)
      (show Pres S.𝒬24 S.𝒬13 M0.s1 M0.s3 σ24 n2 from q24)
  obtain ⟨κ4, K4, τe4, σe23, D14, D23, BA4, BB4, BC4, BP4, Ae4, Be4, ⟨hκ4, hκ4'⟩, ⟨hK4, hK4'⟩,
    ⟨hD14, hD23⟩, ⟨hBA4, hBB4, hBC4, hBP4⟩, ⟨hτe4, hσe23⟩, hτeq4, hσeq4, hpr4, hc4, hc4'⟩ :=
    cut_pres (show Pres S.𝒬14 S.𝒬23 M0.s2 M0.s3 τ4 n2 from p4)
      (show Pres S.𝒬23 S.𝒬14 M0.s1 M0.s4 σ23 n2 from q23)
  let M : Box4 F X1 X2 X3 X4 := ⟨BA2 ⊓ BA3 ⊓ BA4, BB2 ⊓ BC3 ⊓ BC4, BC2 ⊓ BB3 ⊓ BP4,
    BP2 ⊓ BP3 ⊓ BB4⟩
  have hMM0 : M.le M0 := ⟨inf_le_left.trans (inf_le_left.trans hBA2),
    inf_le_left.trans (inf_le_left.trans hBB2), inf_le_left.trans (inf_le_left.trans hBC2),
    inf_le_left.trans (inf_le_left.trans hBP2)⟩
  have hMX : M.le S.X := Box4.le_trans hMM0 hM0
  have hcdM : cd4 M0 M ≤ 6 * n2 := by
    have a1 := (cdim_inf_le M0.s1 (BA2 ⊓ BA3) BA4).trans
      (Nat.add_le_add_right (cdim_inf_le M0.s1 BA2 BA3) _)
    have a2 := (cdim_inf_le M0.s2 (BB2 ⊓ BC3) BC4).trans
      (Nat.add_le_add_right (cdim_inf_le M0.s2 BB2 BC3) _)
    have a3 := (cdim_inf_le M0.s3 (BC2 ⊓ BB3) BP4).trans
      (Nat.add_le_add_right (cdim_inf_le M0.s3 BC2 BB3) _)
    have a4 := (cdim_inf_le M0.s4 (BP2 ⊓ BP3) BB4).trans
      (Nat.add_le_add_right (cdim_inf_le M0.s4 BP2 BP3) _)
    show cdim M0.s1 (BA2 ⊓ BA3 ⊓ BA4) + cdim M0.s2 (BB2 ⊓ BC3 ⊓ BC4) +
      cdim M0.s3 (BC2 ⊓ BB3 ⊓ BP4) + cdim M0.s4 (BP2 ⊓ BP3 ⊓ BB4) ≤ 6 * n2
    omega
  have hcXM : cd4 S.X M ≤ lam + 6 * n2 := by
    have := cd4_chain (K := S.X) hMM0
    rw [hcd0] at this
    omega
  have hcYM : cd4 S.Y M ≤ cd4 S.Y S.X + lam + 6 * n2 := by
    have := cd4_chain (K := S.Y) hMM0
    omega
  -- the Koszul relation on `M`
  let S2 : Setup F X1 X2 X3 X4 (E2 ⊕ (Fin (finrank F D12) ⊕ Fin (finrank F D34)))
      (E3 ⊕ (Fin (finrank F D13) ⊕ Fin (finrank F D24)))
      (E4 ⊕ (Fin (finrank F D14) ⊕ Fin (finrank F D23))) :=
    { Y := S.Y, X := M, hXY := Box4.le_trans hMX S.hXY, L := S.L
      𝒬12 := S.𝒬12, 𝒬13 := S.𝒬13, 𝒬14 := S.𝒬14, 𝒬23 := S.𝒬23, 𝒬24 := S.𝒬24, 𝒬34 := S.𝒬34
      h12 := S.h12, h13 := S.h13, h14 := S.h14, h23 := S.h23, h24 := S.h24, h34 := S.h34
      A2 := Sum.elim (fun e => -S.A2 e) Ae2, B2 := Sum.elim S.B2 Be2
      A3 := Sum.elim (fun e => -S.A3 e) Ae3, B3 := Sum.elim S.B3 Be3
      A4 := Sum.elim (fun e => -S.A4 e) Ae4, B4 := Sum.elim S.B4 Be4 }
  have hkz := koszul_rank hF S2 (show 60 ≤ S.L by omega) K2 K3 K4 hK2 hK3 hK4 hK2' hK3' hK4'
    (fun x1 h1 x2 h2 x3 h3 x4 h4 => by
      have hx1 : x1 ∈ M0.s1 := hMM0.1 h1
      have hx2 : x2 ∈ M0.s2 := hMM0.2.1 h2
      have hx3 : x3 ∈ M0.s3 := hMM0.2.2.1 h3
      have hx4 : x4 ∈ M0.s4 := hMM0.2.2.2 h4
      have r := hrel x1 hx1.1 x2 hx2.1 x3 hx3.1 x4 hx4.1
      have e1 : θ1 x1 = 0 := LinearMap.mem_ker.1 hx1.2
      have e2 : θ2 x2 = 0 := LinearMap.mem_ker.1 hx2.2
      have e3 : θ3 x3 = 0 := LinearMap.mem_ker.1 hx3.2
      have e4 : θ4 x4 = 0 := LinearMap.mem_ker.1 hx4.2
      simp only [e1, e2, e3, e4, LinearMap.zero_apply, add_zero] at r
      have t2 := congrArg (fun q : Bil F X1 X2 => q x1 x2) (hτeq2 x3 h3.1.1 x4 h4.1.1)
      have s2 := congrArg (fun q : Bil F X3 X4 => q x3 x4) (hσeq2 x1 h1.1.1 x2 h2.1.1)
      have t3 := congrArg (fun q : Bil F X1 X3 => q x1 x3) (hτeq3 x2 h2.1.2 x4 h4.1.2)
      have s3 := congrArg (fun q : Bil F X2 X4 => q x2 x4) (hσeq3 x1 h1.1.2 x3 h3.1.2)
      have t4 := congrArg (fun q : Bil F X1 X4 => q x1 x4) (hτeq4 x2 h2.2 x3 h3.2)
      have s4 := congrArg (fun q : Bil F X2 X3 => q x2 x3) (hσeq4 x1 h1.2 x4 h4.2)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, tr_apply] at t2 s2 t3 s3 t4 s4
      have q2 := hpr2 x1 x2 x3 x4
      have q3 := hpr3 x1 x3 x2 x4
      have q4 := hpr4 x1 x4 x2 x3
      show K2 x3 x4 x1 x2 + K3 x2 x4 x1 x3 + K4 x2 x3 x1 x4 =
        ∑ e, (Sum.elim (fun e => -S.A2 e) Ae2 e) x1 x2 * (Sum.elim S.B2 Be2 e) x3 x4 +
        ∑ e, (Sum.elim (fun e => -S.A3 e) Ae3 e) x1 x3 * (Sum.elim S.B3 Be3 e) x2 x4 +
        ∑ e, (Sum.elim (fun e => -S.A4 e) Ae4 e) x1 x4 * (Sum.elim S.B4 Be4 e) x2 x3
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, neg_mul,
        Finset.sum_neg_distrib] at q2 q3 q4 ⊢
      linear_combination (-1 : F) * r + t2 + s2 + t3 + s3 + t4 + s4 + q2 + q3 + q4)
  have hcard2 : Fintype.card (E2 ⊕ (Fin (finrank F D12) ⊕ Fin (finrank F D34))) =
      Fintype.card E2 + (finrank F D12 + finrank F D34) := by
    simp [Fintype.card_sum]
  have hcard3 : Fintype.card (E3 ⊕ (Fin (finrank F D13) ⊕ Fin (finrank F D24))) =
      Fintype.card E3 + (finrank F D13 + finrank F D24) := by
    simp [Fintype.card_sum]
  have hcard4 : Fintype.card (E4 ⊕ (Fin (finrank F D14) ⊕ Fin (finrank F D23))) =
      Fintype.card E4 + (finrank F D14 + finrank F D23) := by
    simp [Fintype.card_sum]
  rw [hcard2, hcard3, hcard4] at hkz
  set d : ℕ := finrank F D12 + finrank F D34 + (finrank F D13 + finrank F D24) +
    (finrank F D14 + finrank F D23) with hd
  have hd6 : d ≤ 6 * n2 := by omega
  have hwd : Fintype.card E2 + (finrank F D12 + finrank F D34) +
      (Fintype.card E3 + (finrank F D13 + finrank F D24)) +
      (Fintype.card E4 + (finrank F D14 + finrank F D23)) = w + d := by omega
  rw [hwd] at hkz
  obtain ⟨hr2, hr3, hr4⟩ := hkz
  have hr2' : S.L * finrank F (rowSp K2) ≤ 12 * (S.L * (w + d)) + 4 * cd4 S.Y M := hr2
  have hr3' : S.L * finrank F (rowSp K3) ≤ 12 * (S.L * (w + d)) + 4 * cd4 S.Y M := hr3
  have hr4' : S.L * finrank F (rowSp K4) ≤ 12 * (S.L * (w + d)) + 4 * cd4 S.Y M := hr4
  set r2 := finrank F (rowSp K2) with hr2d
  set r3 := finrank F (rowSp K3) with hr3d
  set r4 := finrank F (rowSp K4) with hr4d
  -- Step 4: the output
  have f2 := Submodule.finrank_add_le_finrank_add_finrank D12 (rowSp K2)
  have f3 := Submodule.finrank_add_le_finrank_add_finrank D13 (rowSp K3)
  have f4 := Submodule.finrank_add_le_finrank_add_finrank D14 (rowSp K4)
  refine ⟨lam + 7 * n2 + r2 + r3 + r4, M, D12 ⊔ rowSp K2, D13 ⊔ rowSp K3, D14 ⊔ rowSp K4, D23,
    D24, D34, τe2 - K2, τe3 - K3, τe4 - K4, σe23, σe24, σe34, κ2, κ3, κ4, ⟨hMX, by omega⟩,
    ⟨fun x hx => (hMM0.1 hx).2, fun x hx => (hMM0.2.1 hx).2, fun x hx => (hMM0.2.2.1 hx).2,
      fun x hx => (hMM0.2.2.2 hx).2⟩,
    ⟨sup_le hD12 (rowSp_le hK2), sup_le hD13 (rowSp_le hK3), sup_le hD14 (rowSp_le hK4), hD23,
      hD24, hD34⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨fun c p => ?_, fun c p => ?_, fun c p => ?_, hσe23, hσe24, hσe34⟩,
    ⟨⟨hκ2, hκ2'⟩, ⟨hκ3, hκ3'⟩, ⟨hκ4, hκ4'⟩⟩,
    ⟨fun c hc p hp => ?_, fun a ha b hb => hσeq2 a ha.1.1 b hb.1.1,
      fun c hc p hp => ?_, fun a ha b hb => hσeq3 a ha.1.2 b hb.1.2,
      fun c hc p hp => ?_, fun a ha b hb => hσeq4 a ha.2 b hb.2⟩, ?_⟩
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (hτe2 c p))
      (Submodule.mem_sup_right (mem_rowSp K2 c p))
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (hτe3 c p))
      (Submodule.mem_sup_right (mem_rowSp K3 c p))
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (hτe4 c p))
      (Submodule.mem_sup_right (mem_rowSp K4 c p))
  · rw [hτeq2 c hc.1.1 p hp.1.1]; rfl
  · rw [hτeq3 c hc.1.2 p hp.1.2]; rfl
  · rw [hτeq4 c hc.2 p hp.2]; rfl
  · exact s2_arith (show 1 ≤ S.L by omega) hb3 (hn2'.trans (Nat.mul_le_mul_left _ (by omega)))
      hd6 hcYM hr2' hr3' hr4'

/-- **(S2), sum form**: on the sub-box `M` the error `∑_e A_e B_e` (equivalently the element
`F = ∑ Φτ + ∑ Φθ` of the old ideal) is `∑ Φτ'` with `τ'^{st}` valued in spaces
`D^{st} ≤ 𝒬^{st}` of dimension `≤ n`: a sum of at most `6n` products with one factor a fixed
generator. -/
theorem bounded_presentation_sum (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
    (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3)
    (hθ1 : ∀ x, θ1 x ∈ 𝒯1) (hθ2 : ∀ x, θ2 x ∈ 𝒯2) (hθ3 : ∀ x, θ3 x ∈ 𝒯3)
    (hθ4 : ∀ x, θ4 x ∈ 𝒯4)
    (hsyz : S.IsSyzR τ2 τ3 τ4 σ23 σ24 σ34 (fun x1 x2 x3 x4 =>
        θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3)) :
    ∃ (n : ℕ) (M : Box4 F X1 X2 X3 X4)
      (D12 : Submodule F (Bil F X1 X2)) (D13 : Submodule F (Bil F X1 X3))
      (D14 : Submodule F (Bil F X1 X4)) (D23 : Submodule F (Bil F X2 X3))
      (D24 : Submodule F (Bil F X2 X4)) (D34 : Submodule F (Bil F X3 X4))
      (τ2' : Ten F X3 X4 X1 X2) (τ3' : Ten F X2 X4 X1 X3) (τ4' : Ten F X2 X3 X1 X4)
      (σ23' : Ten F X1 X4 X2 X3) (σ24' : Ten F X1 X3 X2 X4) (σ34' : Ten F X1 X2 X3 X4),
      (M.le S.X ∧ cd4 S.X M ≤ n) ∧
      (D12 ≤ S.𝒬12 ∧ D13 ≤ S.𝒬13 ∧ D14 ≤ S.𝒬14 ∧ D23 ≤ S.𝒬23 ∧ D24 ≤ S.𝒬24 ∧ D34 ≤ S.𝒬34) ∧
      (finrank F D12 ≤ n ∧ finrank F D13 ≤ n ∧ finrank F D14 ≤ n ∧ finrank F D23 ≤ n ∧
        finrank F D24 ≤ n ∧ finrank F D34 ≤ n) ∧
      ((∀ c p, τ2' c p ∈ D12) ∧ (∀ c p, τ3' c p ∈ D13) ∧ (∀ c p, τ4' c p ∈ D14) ∧
        (∀ a b, σ23' a b ∈ D23) ∧ (∀ a b, σ24' a b ∈ D24) ∧ (∀ a b, σ34' a b ∈ D34)) ∧
      (∀ x1 ∈ M.s1, ∀ x2 ∈ M.s2, ∀ x3 ∈ M.s3, ∀ x4 ∈ M.s4,
        (τ2' x3 x4 x1 x2 + σ34' x1 x2 x3 x4) + (τ3' x2 x4 x1 x3 + σ24' x1 x3 x2 x4) +
          (τ4' x2 x3 x1 x4 + σ23' x1 x4 x2 x3) =
        ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
          ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3) ∧
      S.L * n ≤ 36923523516958 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) := by
  obtain ⟨n, M, D12, D13, D14, D23, D24, D34, τ2', τ3', τ4', σ23', σ24', σ34', κ2, κ3, κ4,
    ⟨hMX, hcd⟩, ⟨k1, k2, k3, k4⟩, hD, hfr, hval, -, ⟨e2, f2, e3, f3, e4, f4⟩, hn⟩ :=
    bounded_presentation hF S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 τ2 τ3 τ4 σ23 σ24 σ34 θ1 θ2 θ3 θ4
      hθ1 hθ2 hθ3 hθ4 hsyz
  refine ⟨n, M, D12, D13, D14, D23, D24, D34, τ2', τ3', τ4', σ23', σ24', σ34', ⟨hMX, hcd⟩, hD,
    hfr, hval, fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_, hn⟩
  have r := hsyz.2.2.2.2.2.2 x1 (hMX.1 h1) x2 (hMX.2.1 h2) x3 (hMX.2.2.1 h3) x4 (hMX.2.2.2 h4)
  have z1 : θ1 x1 = 0 := LinearMap.mem_ker.1 (k1 h1)
  have z2 : θ2 x2 = 0 := LinearMap.mem_ker.1 (k2 h2)
  have z3 : θ3 x3 = 0 := LinearMap.mem_ker.1 (k3 h3)
  have z4 : θ4 x4 = 0 := LinearMap.mem_ker.1 (k4 h4)
  simp only [z1, z2, z3, z4, LinearMap.zero_apply, add_zero] at r
  have t2 := congrArg (fun q : Bil F X1 X2 => q x1 x2) (e2 x3 h3 x4 h4)
  have s2 := congrArg (fun q : Bil F X3 X4 => q x3 x4) (f2 x1 h1 x2 h2)
  have t3 := congrArg (fun q : Bil F X1 X3 => q x1 x3) (e3 x2 h2 x4 h4)
  have s3 := congrArg (fun q : Bil F X2 X4 => q x2 x4) (f3 x1 h1 x3 h3)
  have t4 := congrArg (fun q : Bil F X1 X4 => q x1 x4) (e4 x2 h2 x3 h3)
  have s4 := congrArg (fun q : Bil F X2 X3 => q x2 x3) (f4 x1 h1 x4 h4)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, tr_apply] at t2 s2 t3 s3 t4 s4
  linear_combination r - t2 - s2 - t3 - s3 - t4 - s4

end Main

end RestrictedKAP.PIT.Thm14
