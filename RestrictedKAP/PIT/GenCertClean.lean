module

public import RestrictedKAP.PIT.GenCertRel

/-!
# The certificate of [U, Proposition 5.1] at general arity, part 3: the cleaning

[U] = `halving_UH.tex`, [G] = `thm14_general.tex`.  No `sorry`.

* `slope_ker` : the non-unary generators of a strong list have, on the box `Y(𝔏)`, the slopes
  of the list ([G, Lemma 3.2(b)]).
* `clean_state` : **the cleaning of a triangle** ([U, Proposition 5.1], "Cleaning" and (i)):
  the cleaning `Gen14.cleaning` ([G, Proposition 7.3]) of the non-unary generators of the list
  of a state, on the box `B = B_h ∩ B_a ∩ B_b`, with the bases of the moving supports of the
  three rows appended, to a threshold `L_s`.  With `a = (1 + C_cap L_s)^{d-1}`,
  `L_c = 2^{d+1} (3 a 2^d + 3)`, `D₁ = 3 + a (3 · 2^d + 1)` and `L ≥ L_c`:
  `codim(K ≤ Y) + #new ≤ D₁ R` and `#lost ≤ L_c R / L` ([U, (11)]).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.Cert
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.US
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply)
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain)

section Slope

variable {p : ℕ} [Fact p.Prime] {d m : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **[G, Lemma 3.2(b)]**: the slopes of the non-unary generators on the box `Y(𝔏)`. -/
theorem slope_ker {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p} {L : ℝ}
    (hs : StrongList p L J φ) (A : Finset (Fin d)) (hA : 2 ≤ A.card) :
    Gen14.Slope J φ (Finset.univ.filter fun k => 2 ≤ (J k).card) A (yBox J φ) L := by
  intro W hW hpos
  have hP := hs.1
  by_cases hAu : A = Finset.univ
  · exfalso
    have hW0 : W = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun c hc => funext fun k => hW c hc k ?_
      rintro ⟨-, hJ⟩
      have := (hP k).2.1
      rw [hJ, hAu] at this
      simp at this
    rw [hW0] at hpos
    simp at hpos
  · have hAs : A ⊂ Finset.univ := Finset.ssubset_univ_iff.2 hAu
    have hcJ : ∀ c ∈ W, ∀ j, c j ≠ 0 → J j = A := fun c hc j hj => by
      by_contra hJ
      exact hj (hW c hc j fun h' => hJ h'.2)
    obtain ⟨c, hc, hlt⟩ := hs.2.2 A hA hAs W hcJ hpos
    refine ⟨c, hc, fun r hrel => ?_⟩
    by_contra hle
    refine hlt r (not_lt.1 hle) ?_
    have hsum : ∀ x, ∑ j, c j * φ j x =
        ∑ k ∈ Finset.univ.filter (fun k => 2 ≤ (J k).card), c k * φ k x := by
      intro x
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have : c k = 0 := hW c hc k fun h' => hk h'.1
      rw [this, zero_mul]
    have hα : IsFormOn p A (fun x => ∑ j, c j * φ j x) := by
      refine Gen14.fo_sum _ _ fun j _ => ?_
      by_cases hj : c j = 0
      · exact Gen14.fo_ext (Gen14.fo_zero A) fun x => by rw [hj, zero_mul]
      · exact Gen14.fo_smul (c j) (hcJ c hc j hj ▸ (hP j).2.2)
    have hrel' : Gen14.RelLE J φ (Finset.univ.filter fun k => 2 ≤ (J k).card) A
        (fun i => LinearMap.ker (unMap J φ i)) (fun x => ∑ j, c j * φ j x) r :=
      Gen14.RelLE.congr hrel fun x _ => hsum x
    have h2 := Gen14.relLE_unary (S := Finset.univ) (Finset.subset_univ _)
      (fun k _ => (hP k).2.2) (fun i => unMap J φ i)
      (fun i k x => by rw [unMap_apply hP]; simp) hA hα hrel'
    obtain ⟨β, ε, ⟨ψ, hψ, hβ⟩, ⟨r', hr', A', β', γ', h, e⟩, he⟩ := h2
    refine ⟨ε, ⟨r', hr', A', β', γ', fun s => ⟨(h s).2.1,
      Finset.ssubset_iff_subset_ne.2 ⟨(h s).1, fun e' => ?_⟩, (h s).2.2.2.1, (h s).2.2.2.2⟩, e⟩,
      ψ, fun j hj => hψ j hj (Finset.mem_filter.1 hj).2.subset, fun x => ?_⟩
    · have := (h s).2.2.1
      rw [e', Finset.sdiff_self] at this
      exact Finset.not_nonempty_empty this
    · have hx : Gen14.OnS A (fun _ => (⊤ : Submodule (ZMod p) _)) x :=
        fun i _ => Submodule.mem_top
      have h1 := he x hx
      have h2 := hβ x hx
      beta_reduce at h1 h2 ⊢
      rw [Finset.filter_true_of_mem (fun k hk => (Finset.mem_filter.1 hk).2.subset)] at h2
      rw [← h2, h1]
      ring

end Slope

section Clean

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}

/-- `a_* = (1 + C_cap L_s)^{d-1}`. -/
def aStar (d : ℕ) (Ccap Ls : ℝ) : ℝ := (1 + Ccap * Ls) ^ (d - 1)

/-- `L_c = 2^{d+1} (3 a_* 2^d + 3)` ([U, (9)], with `b_d ≤ 2^d`). -/
def LcOf (d : ℕ) (Ccap Ls : ℝ) : ℝ := 2 ^ (d + 1) * (3 * aStar d Ccap Ls * 2 ^ d + 3)

/-- `D₁ = 3 + a_* (3 · 2^d + 1)` ([U, (9)], with `b_d ≤ 2^d`). -/
def D1Of (d : ℕ) (Ccap Ls : ℝ) : ℝ := 3 + aStar d Ccap Ls * (3 * 2 ^ d + 1)

theorem one_le_aStar {d : ℕ} {Ccap Ls : ℝ} (hC : 0 ≤ Ccap) (hL : 0 ≤ Ls) :
    1 ≤ aStar d Ccap Ls :=
  one_le_pow₀ (by nlinarith [mul_nonneg hC hL])

open Classical in
/-- **The cleaning of a triangle** (see the file docstring). -/
theorem clean_state {Lcap Ccap Ls : ℝ}
    (hcap : ∀ q, 2 ≤ q → q ≤ d - 1 → Gen14.CapI p (Fin d) q Lcap Ccap)
    (hLs : Lcap ≤ Ls) (hLs0 : 0 ≤ Ls) (hCc : 0 ≤ Ccap) (hL : LcOf d Ccap Ls ≤ L)
    (S : UState T J₀ φ₀ L) (hR : 0 ≤ S.cap) (lab : Fin 3 → Λ) (hlab : ∀ x, S.has (lab x)) :
    ∃ st : Gen14.CSt p G (Fin S.m),
      (∀ x i, st.K i ≤ S.B (lab x) i) ∧
      st.So ⊆ Finset.univ.filter (fun k => 2 ≤ (S.J k).card) ∧
      (∀ l ∈ st.Sn, IsBlock d (st.Jn l) ∧ IsFormOn p (st.Jn l) (st.gn l)) ∧
      (∀ A : Finset (Fin d), 2 ≤ A.card → st.SlopeAt S.J S.φ A Ls) ∧
      ((bcodimIn st.K (yBox S.J S.φ) : ℝ) + st.Sn.card ≤ D1Of d Ccap Ls * S.cap) ∧
      ((((Finset.univ.filter fun k => 2 ≤ (S.J k).card) \ st.So).card : ℝ) ≤
        LcOf d Ccap Ls * S.cap / L) ∧
      ∀ x (X : Finset (Fin d)), IsBlock d X → ∀ u ∈ S.U (lab x) X,
        u ∈ Gen14.Idl (st.J S.J) (st.g S.φ) st.act X st.K := by
  have hP := S.hs.1
  set S₀ : Finset (Fin S.m) := Finset.univ.filter fun k => 2 ≤ (S.J k).card with hS₀
  set Y : Box p G := yBox S.J S.φ with hY
  set B : Box p G := S.B (lab 0) ⊓ S.B (lab 1) ⊓ S.B (lab 2) with hB
  -- the appended forms
  let ι₀ : Type := Σ xX : Fin 3 × {X : Finset (Fin d) // IsBlock d X},
    Fin (finrank (ZMod p) (S.U (lab xX.1) xX.2.1))
  set N : ℕ := Fintype.card ι₀ with hN
  let e : ι₀ ≃ Fin N := Fintype.equivFin ι₀
  let Jn' : ι₀ → Finset (Fin d) := fun y => y.1.2.1
  let gn' : ι₀ → (∀ i, G i) → ZMod p := fun y =>
    ((Module.finBasis (ZMod p) (S.U (lab y.1.1) y.1.2.1) y.2 : S.U (lab y.1.1) y.1.2.1) :
      (∀ i, G i) → ZMod p)
  set Jn0 : Fin N → Finset (Fin d) := fun t => Jn' (e.symm t) with hJn0
  set gn0 : Fin N → (∀ i, G i) → ZMod p := fun t => gn' (e.symm t) with hgn0
  have hn' : ∀ y : ι₀, IsBlock d (Jn' y) ∧ IsFormOn p (Jn' y) (gn' y) := fun y =>
    ⟨y.1.2.2, (S.hU _ (hlab y.1.1) _ y.1.2.2).1 _ (Subtype.coe_prop _)⟩
  have hn0 : ∀ t, 2 ≤ (Jn0 t).card ∧ (Jn0 t).card ≤ d - 1 ∧ IsFormOn p (Jn0 t) (gn0 t) :=
    fun t => ⟨(hn' (e.symm t)).1.1, by
      have h := (hn' (e.symm t)).1.2
      show (Jn' (e.symm t)).card ≤ d - 1
      omega, (hn' (e.symm t)).2⟩
  have hg : ∀ k ∈ S₀, IsFormOn p (S.J k) (S.φ k) := fun k _ => (hP k).2.2
  have hsz : ∀ k ∈ S₀, 2 ≤ (S.J k).card ∧ (S.J k).card ≤ d - 1 := by
    intro k hk
    have h1 := Finset.card_pos.2 (hP k).2.1
    rw [Finset.card_compl, Fintype.card_fin] at h1
    exact ⟨(Finset.mem_filter.1 hk).2, by omega⟩
  obtain ⟨st, hst, hsl⟩ := Gen14.cleaning (S := S₀) (Y := B) (Jn0 := Jn0) (gn0 := gn0) hcap hLs
    hLs0 hCc hg hsz hn0
  -- constants
  set b : ℝ := 1 + Ccap * Ls with hb
  have hb1 : 1 ≤ b := by nlinarith [mul_nonneg hCc hLs0]
  set a : ℝ := b ^ (d - 1) with ha
  have ha1 : 1 ≤ a := one_le_pow₀ hb1
  have hpow : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hpow0 : (0 : ℝ) < 2 ^ d := by positivity
  have hLcdef : LcOf d Ccap Ls = 2 * 2 ^ d * (3 * a * 2 ^ d + 3) := by
    unfold LcOf aStar
    rw [pow_succ]
    ring
  have hLc2 : 2 * 2 ^ d * a ≤ LcOf d Ccap Ls := by
    rw [hLcdef]
    have h1 : a ≤ 3 * a * 2 ^ d + 3 := by nlinarith
    have h2 : (0 : ℝ) ≤ 2 * 2 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hLcpos : 0 < LcOf d Ccap Ls := by
    rw [hLcdef]
    positivity
  have hLpos : 0 < L := lt_of_lt_of_le hLcpos hL
  -- the number of appended forms
  have hNle : (N : ℝ) ≤ 3 * 2 ^ d * S.cap := by
    have e1 : N = ∑ xX : Fin 3 × {X : Finset (Fin d) // IsBlock d X},
        finrank (ZMod p) (S.U (lab xX.1) xX.2.1) := by
      rw [hN, Fintype.card_sigma]
      simp
    have h1 : (N : ℝ) ≤ ∑ _xX : Fin 3 × {X : Finset (Fin d) // IsBlock d X}, S.cap := by
      rw [e1]
      push_cast
      exact Finset.sum_le_sum fun xX _ => (S.hU _ (hlab xX.1) _ xX.2.2).2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
      at h1
    have h2 : (Fintype.card {X : Finset (Fin d) // IsBlock d X} : ℝ) ≤ 2 ^ d := by
      have := Fintype.card_subtype_le (fun X : Finset (Fin d) => IsBlock d X)
      rw [Fintype.card_finset, Fintype.card_fin] at this
      exact_mod_cast this
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h2 hR]
  -- the codimension of `B`
  have hcB : (bcodimIn B Y : ℝ) ≤ 3 * S.cap := by
    have h1 := bcodimIn_inf_le (S.B (lab 0) ⊓ S.B (lab 1)) (S.B (lab 2)) Y
    have h2 := bcodimIn_inf_le (S.B (lab 0)) (S.B (lab 1)) Y
    have h3 := (S.hB _ (hlab 0)).2
    have h4 := (S.hB _ (hlab 1)).2
    have h5 := (S.hB _ (hlab 2)).2
    have h6 : (bcodimIn B Y : ℝ) ≤ (bcodimIn (S.B (lab 0)) Y : ℝ) +
        (bcodimIn (S.B (lab 1)) Y : ℝ) + (bcodimIn (S.B (lab 2)) Y : ℝ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    linarith
  -- `σ(𝒢)`
  have hσ : Gen14.sig S.J S₀ (fun _ => L) ≤ 2 ^ d / L := by
    unfold Gen14.sig
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hLpos.le
    have := Finset.card_le_univ ((S₀.image S.J).filter fun A => 2 ≤ A.card)
    rw [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  have hσ0 : 0 ≤ Gen14.sig S.J S₀ (fun _ => L) := Gen14.sig_nonneg _ _ fun _ => hLpos.le
  have haσ : b ^ (d - 1) * Gen14.sig S.J S₀ (fun _ => L) ≤ 1 / 2 := by
    have h1 : a * Gen14.sig S.J S₀ (fun _ => L) ≤ a * (2 ^ d / L) :=
      mul_le_mul_of_nonneg_left hσ (by linarith)
    have h2 : a * (2 ^ d / L) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hLpos]
      linarith
    exact h1.trans h2
  have hloss := hst.loss hb1 hg (fun k hk => (hsz k hk).1) (U := Y) (Lsl := fun _ => L)
    (fun _ => hLpos) (fun A hA => slope_ker S.hs A hA) haσ
  have hcB' : ((∑ i, cdim (Y i) (B i) : ℕ) : ℝ) ≤ 3 * S.cap := hcB
  set z : ℝ := ((S₀ \ st.So).card : ℝ) with hz
  have hz0 : 0 ≤ z := Nat.cast_nonneg _
  have hX : b ^ (d - 1) * (N : ℝ) + ((∑ i, cdim (Y i) (B i) : ℕ) : ℝ) ≤
      (3 * a * 2 ^ d + 3) * S.cap := by
    have h1 : a * (N : ℝ) ≤ a * (3 * 2 ^ d * S.cap) :=
      mul_le_mul_of_nonneg_left hNle (by linarith)
    linarith
  have hX0 : 0 ≤ b ^ (d - 1) * (N : ℝ) + ((∑ i, cdim (Y i) (B i) : ℕ) : ℝ) := by positivity
  have hzle : z ≤ LcOf d Ccap Ls * S.cap / L := by
    have e1 : LcOf d Ccap Ls * S.cap / L = 2 * (2 ^ d / L) * ((3 * a * 2 ^ d + 3) * S.cap) := by
      rw [hLcdef]
      ring
    rw [e1]
    refine hloss.trans ?_
    have h1 : 2 * Gen14.sig S.J S₀ (fun _ => L) ≤ 2 * (2 ^ d / L) := by linarith
    exact mul_le_mul h1 hX hX0 (by positivity)
  have hzR : z ≤ S.cap := by
    refine hzle.trans ?_
    rw [div_le_iff₀ hLpos]
    exact mul_le_mul_of_nonneg_right hL hR |>.trans (le_of_eq (mul_comm _ _))
  -- the size
  have hsize := hst.size hb1
  have hchain : bcodimIn st.K Y ≤ bcodimIn B Y + ∑ i, cdim (B i) (st.K i) := by
    rw [bcodimIn_eq, bcodimIn_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h4 := cdim_chain (Y i) (B i) (st.K i)
    rwa [inf_eq_left.2 (hst.KY i)] at h4
  have hchain' : (bcodimIn st.K Y : ℝ) ≤ (bcodimIn B Y : ℝ) +
      ((∑ i, cdim (B i) (st.K i) : ℕ) : ℝ) := by exact_mod_cast hchain
  refine ⟨st, fun x i => ?_, hst.SoS, fun l hl => ?_, hsl, ?_, hzle, fun x X hX u hu => ?_⟩
  · have h1 : st.K i ≤ S.B (lab 0) i ⊓ S.B (lab 1) i ⊓ S.B (lab 2) i := hst.KY i
    fin_cases x
    · exact h1.trans (inf_le_left.trans inf_le_left)
    · exact h1.trans (inf_le_left.trans inf_le_right)
    · exact h1.trans inf_le_right
  · obtain ⟨h1, h2, h3⟩ := hst.new l hl
    refine ⟨⟨h1, ?_⟩, h2⟩
    rcases h3 with ⟨t, ht⟩ | ⟨k, hk, hlt⟩
    · have ht' : st.Jn l ⊆ Jn' (e.symm t) := ht
      have := Finset.card_le_card ht'
      have := (hn' (e.symm t)).1.2
      omega
    · have := Finset.card_lt_card hlt
      have := (hsz k hk).2
      omega
  · have h1 : a * ((N : ℝ) + z) ≤ a * (3 * 2 ^ d * S.cap + S.cap) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e1 : D1Of d Ccap Ls * S.cap = 3 * S.cap + a * (3 * 2 ^ d * S.cap + S.cap) := by
      unfold D1Of aStar
      ring
    rw [e1]
    linarith
  · set bas := Module.finBasis (ZMod p) (S.U (lab x) X) with hbas
    have hrep := bas.sum_repr ⟨u, hu⟩
    have h3 := congrArg (S.U (lab x) X).subtype hrep
    rw [map_sum] at h3
    simp only [map_smul, Submodule.subtype_apply] at h3
    have hmem : ∀ j, ((bas j : S.U (lab x) X) : (∀ i, G i) → ZMod p) ∈
        Gen14.Idl (st.J S.J) (st.g S.φ) st.act X st.K := by
      intro j
      have h4 := hst.c2n (e ⟨(x, ⟨X, hX⟩), j⟩)
      have e1 : Jn0 (e ⟨(x, ⟨X, hX⟩), j⟩) = X := by
        show Jn' (e.symm (e ⟨(x, ⟨X, hX⟩), j⟩)) = X
        rw [Equiv.symm_apply_apply]
      have e2 : gn0 (e ⟨(x, ⟨X, hX⟩), j⟩) =
          ((bas j : S.U (lab x) X) : (∀ i, G i) → ZMod p) := by
        show gn' (e.symm (e ⟨(x, ⟨X, hX⟩), j⟩)) = _
        rw [Equiv.symm_apply_apply]
      rw [e1, e2] at h4
      exact h4
    refine Gen14.idl_congr (Gen14.idl_sum Finset.univ
      (fun j y => bas.repr ⟨u, hu⟩ j * ((bas j : S.U (lab x) X) : (∀ i, G i) → ZMod p) y)
      fun j _ => Gen14.idl_smul _ (hmem j)) fun y _ => ?_
    have h5 := congrFun h3 y
    rw [Finset.sum_apply] at h5
    simpa using h5.symm

end Clean

end RestrictedKAP.PIT.Gen.Cert
