module

public import RestrictedKAP.PIT.GenVS8

/-!
# The order induction of [R, Theorem 5.1]: base case, iteration, termination

Reference: [R] = `thm14_reinsertion.tex`, proof of Theorem 5.1.

* `inv_base` : the invariant at `ℓ = 1` with `pr ≤ |θ|` and `ρ = 0`.
* `Inv.mono`, `inv_iter` : the iteration of `inv_step`.
* `inv_final` : the termination (S5): for `ℓ ≥ d` the expansion has no term, so the tuples
  `(P_k)_{J_k = I}` have tuple rank `≤ ρ` modulo `(𝔅_{Os})_{I^c}`.
* `rprime_univ` : the conclusion of `R'(d, h)` (uniform bound per support) on the slots `Fin d`
  for a list with all generators active.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn

section Iter

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}

theorem sum_sels_one_filter {s : Finset κ} (Pr : Finset κ → Prop) [DecidablePred Pr]
    (F : Finset κ → ZMod p) :
    ∑ σ ∈ (sels J s 1).filter Pr, F σ = ∑ l ∈ s.filter (fun l => Pr {l}), F {l} := by
  rw [sels_one, Finset.filter_image,
    Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]

theorem gRest_single (l : κ) : gRest J ({l} : Finset κ) = (J l)ᶜ := by
  unfold gRest
  rw [Finset.singleton_biUnion, Finset.compl_eq_univ_sdiff]

theorem sub_compl_comm {A B : Finset (Fin d)} : A ⊆ Bᶜ ↔ B ⊆ Aᶜ := by
  constructor <;> intro h i hi <;> rw [Finset.mem_compl] <;> intro hi' <;>
    exact Finset.mem_compl.1 (h hi') hi

/-- **The base case** `(Inv_1)`. -/
theorem inv_base {j : Fin d} {h : ℕ} {Os : Finset κ} {P : κ → (∀ i, G i) → ZMod p}
    {θ : Type} [Fintype θ] {A : θ → Finset (Fin d)} {γ Γ : θ → (∀ i, G i) → ZMod p}
    (hdeg : ∀ k, j ∈ J k → (J k).card ≤ h) (hOs : ∀ k ∈ Os, j ∉ J k)
    (hP : ∀ k, j ∈ J k ∧ (J k).card = h → P k ∈ Idl J g Finset.univ (J k)ᶜ (tb p G))
    (hγ : ∀ a, A a ≠ Finset.univ ∧
      γ a ∈ Idl J g (Finset.univ.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) (A a) (tb p G) ∧
      IsFormOn p (A a)ᶜ (Γ a))
    (hrel : (fun x => ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * P k x - ∑ a, γ a x * Γ a x) ∈
      Idl J g (BqOf J j h Os) Finset.univ (tb p G)) :
    Inv J g j h Os P 1 (Fintype.card θ) 0 := by
  classical
  set s := sOf J j Os with hs
  set Hc := Finset.univ.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) with hHc
  have hBq : BqOf J j h Os ⊆ Hc := by
    intro k hk
    refine Finset.mem_filter.2 ⟨Finset.mem_univ k, fun hm => ?_⟩
    rcases (Finset.mem_filter.1 hk).2 with h1 | h1
    · exact hOs k h1 hm.1
    · omega
  have hBs : s ⊆ Hc := by
    intro k hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ k, fun hm => (Finset.mem_filter.1 hk).2.1 hm.1⟩
  have hdisj : Disjoint s (BqOf J j h Os) := by
    rw [Finset.disjoint_left]
    intro k hk' hk
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hk').2
    rcases (Finset.mem_filter.1 hk).2 with h3 | h3
    · exact h2 h3
    · exact h1 h3.1
  have hun : Hc = s ∪ BqOf J j h Os := by
    ext k
    simp only [hHc, hs, sOf, BqOf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro hk
      by_cases hj : j ∈ J k
      · have := hdeg k hj
        exact Or.inr (Or.inr ⟨hj, by
          rcases Nat.lt_or_ge (J k).card h with h1 | h1
          · exact h1
          · exact absurd ⟨hj, le_antisymm this h1⟩ hk⟩)
      · by_cases hO : k ∈ Os
        · exact Or.inr (Or.inl hO)
        · exact Or.inl ⟨hj, hO⟩
    · rintro (⟨h1, _⟩ | h1 | ⟨_, h1⟩)
      · exact fun hm => h1 hm.1
      · exact fun hm => hOs k h1 hm.1
      · exact fun hm => by omega
  -- the coefficients of `P k`
  have hex : ∀ k, ∃ ψ : κ → (∀ i, G i) → ZMod p, (j ∈ J k ∧ (J k).card = h →
      (∀ l, J l ⊆ (J k)ᶜ → IsFormOn p ((J k)ᶜ \ J l) (ψ l)) ∧
      ∀ x, P k x = ∑ l ∈ Finset.univ.filter (fun l => J l ⊆ (J k)ᶜ), g l x * ψ l x) := by
    intro k
    by_cases hk : j ∈ J k ∧ (J k).card = h
    · obtain ⟨ψ, h1, h3⟩ := hP k hk
      exact ⟨ψ, fun _ => ⟨fun l hl => h1 l (Finset.mem_univ l) hl, fun x => h3 x (onS_top _ _)⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hk⟩
  choose ψ hψ using hex
  -- the coefficients of `γ a`
  have hexc : ∀ a, ∃ c : κ → (∀ i, G i) → ZMod p,
      (∀ k ∈ Hc, J k ⊆ A a → IsFormOn p (A a \ J k) (c k)) ∧
      ∀ x, γ a x = ∑ k ∈ Hc.filter (fun k => J k ⊆ A a), g k x * c k x := by
    intro a
    obtain ⟨c, h1, h3⟩ := (hγ a).2.1
    exact ⟨c, h1, fun x => h3 x (onS_top _ _)⟩
  choose c hcf hcx using hexc
  obtain ⟨ek, hekd⟩ : ∃ ek : κ → (∀ i, G i) → ZMod p, ∀ k x,
      ek k x = ∑ a ∈ Finset.univ.filter (fun a => J k ⊆ A a), c a k x * Γ a x :=
    ⟨_, fun _ _ => rfl⟩
  have hek : ∀ k ∈ Hc, IsFormOn p (J k)ᶜ (ek k) := by
    intro k hkH
    refine fo_ext (fo_sum _ (fun b x => c b k x * Γ b x) fun b hb => ?_) (hekd k)
    have hkb : J k ⊆ A b := (Finset.mem_filter.1 hb).2
    refine fo_mul (sdiff_disj_aux _ _ _) ?_ (hcf b k hkH hkb) (by
      have := (hγ b).2.2
      rwa [Finset.compl_eq_univ_sdiff] at this)
    rw [sdiff_union_aux hkb (Finset.subset_univ _), Finset.compl_eq_univ_sdiff]
  have hEk : ∀ x, ∑ a, γ a x * Γ a x = ∑ k ∈ Hc, g k x * ek k x := by
    intro x
    have h1 : ∀ b, γ b x * Γ b x =
        ∑ k ∈ Hc, if J k ⊆ A b then g k x * (c b k x * Γ b x) else 0 := by
      intro b
      rw [hcx, Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have h3 : ∀ k, g k x * ek k x =
        ∑ b, if J k ⊆ A b then g k x * (c b k x * Γ b x) else 0 := by
      intro k
      rw [hekd, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_congr rfl fun k _ => h3 k,
      Finset.sum_comm]
  -- the data
  set o : κ → (∀ i, G i) → ZMod p := fun k x =>
    ∑ l ∈ Os.filter (fun l => J l ⊆ (J k)ᶜ), g l x * ψ k l x with ho
  set pc : κ → Finset κ → (∀ i, G i) → ZMod p := fun k σ x => ∑ l ∈ σ, ψ k l x with hpc
  -- `Pexp = P`
  have hPexp : ∀ k, j ∈ J k ∧ (J k).card = h → ∀ x, Pexp J g s 1 o pc k x = P k x := by
    intro k hk x
    unfold Pexp
    rw [sum_sels_one_filter, (hψ k hk).2 x]
    have hF := sum_scalar_split (J := J) hOs
      (fun l => if J l ⊆ (J k)ᶜ then g l x * ψ k l x else 0) (fun l hl => by
        rw [if_neg]
        intro hsub
        exact Finset.mem_compl.1 (hsub hl) hk.1)
    have hR : ∑ l ∈ Finset.univ.filter (fun l => J l ⊆ (J k)ᶜ), g l x * ψ k l x =
        ∑ l, if J l ⊆ (J k)ᶜ then g l x * ψ k l x else 0 := Finset.sum_filter _ _
    have hL : ∑ l ∈ s.filter (fun l => J k ⊆ gRest J ({l} : Finset κ)),
        (∏ l' ∈ ({l} : Finset κ), g l' x) * pc k {l} x =
        ∑ l ∈ s, if J l ⊆ (J k)ᶜ then g l x * ψ k l x else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hpc, Finset.prod_singleton, Finset.sum_singleton, gRest_single]
      by_cases hl : J l ⊆ (J k)ᶜ
      · rw [if_pos hl, if_pos (sub_compl_comm.1 hl)]
      · rw [if_neg hl, if_neg (fun h' => hl (sub_compl_comm.1 h'))]
    have hO : o k x = ∑ l ∈ Os, if J l ⊆ (J k)ᶜ then g l x * ψ k l x else 0 :=
      Finset.sum_filter _ _
    rw [hR, hF, hL, hO]
  refine ⟨o, pc, fun σ x => ∑ k ∈ σ, ek k x, fun k hk => ?_, fun k hk σ hσ hsub => ?_,
    fun σ hσ => ?_, ?_, fun Q hpat hcard => ?_, fun I hj hc => ⟨0, by simp, ?_⟩⟩
  · -- `o k`
    refine idl_of_finset (Os.filter (fun l => J l ⊆ (J k)ᶜ)) id (ψ k) (fun l hl => ?_)
      (fun x _ => rfl)
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    exact ⟨hl1, hl2, (hψ k hk).1 l hl2⟩
  · -- `pc`
    rw [sels_one] at hσ
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hσ
    rw [gRest_single] at hsub ⊢
    refine fo_ext (f := ψ k l) ?_ (fun x => Finset.sum_singleton _ _)
    have := (hψ k hk).1 l (sub_compl_comm.1 hsub)
    refine fo_congr ?_ this
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_compl]
    tauto
  · -- `e`
    rw [sels_one] at hσ
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hσ
    rw [gRest_single]
    exact fo_ext (hek l (hBs hl)) fun x => Finset.sum_singleton _ _
  · -- the relation
    have hB : (fun x => ∑ l ∈ BqOf J j h Os, g l x * ek l x) ∈
        Idl J g (BqOf J j h Os) Finset.univ (tb p G) :=
      idl_sum _ (fun l x => g l x * ek l x) fun l hl =>
        idl_term hl (Finset.subset_univ _) (by
          have := hek l (hBq hl)
          rwa [Finset.compl_eq_univ_sdiff] at this)
    refine idl_congr (idl_add hrel hB) fun x _ => ?_
    have h1 : ∑ σ ∈ sels J s 1, (∏ l ∈ σ, g l x) * ∑ k ∈ σ, ek k x =
        ∑ l ∈ s, g l x * ek l x := by
      rw [sels_one, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      simp only [Finset.prod_singleton, Finset.sum_singleton]
    have h2 : ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * Pexp J g s 1 o pc k x =
        ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * P k x :=
      Finset.sum_congr rfl fun k hk => by rw [hPexp k (Finset.mem_filter.1 hk).2 x]
    show _ - ∑ σ ∈ sels J s 1, (∏ l ∈ σ, g l x) * ∑ k ∈ σ, ek k x = _
    rw [h1, h2, hEk x, hun, Finset.sum_union hdisj]
    ring
  · -- the partition ranks
    obtain ⟨Aq, rfl⟩ := Finset.card_eq_one.1 hcard
    refine effLE_of_fintype (B := {b : θ // Aq ⊆ A b}) (fun _ => {Aq}) (fun b => A b.1 \ Aq)
      (fun b τ x => ∑ k ∈ τ.filter (fun k => J k = Aq ∧ k ∈ Hc), c b.1 k x)
      (fun b τ => Γ b.1) ?_ ?_ ?_
    · exact Nat.cast_le.2 (Fintype.card_subtype_le _)
    · rintro ⟨b, hb⟩
      have hr : rest {Aq} \ (A b \ Aq) = (A b)ᶜ := by
        rw [rest_singleton]
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_compl]
        constructor
        · rintro ⟨h1, h3⟩ h
          exact h3 ⟨h, h1⟩
        · intro h
          exact ⟨fun hA => h (hb hA), fun h3 => h h3.1⟩
      refine ⟨Finset.Subset.refl _, ?_, Or.inl (Finset.singleton_nonempty Aq), Or.inr ?_,
        fun τ => ?_, fun τ => ?_⟩
      · rw [rest_singleton]
        intro i hi
        exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hi).2
      · show (rest {Aq} \ (A b \ Aq)).Nonempty
        rw [hr]
        by_contra hemp
        exact (hγ b).1 ((Finset.compl_eq_empty_iff _).1 (Finset.not_nonempty_iff_eq_empty.1 hemp))
      · refine fo_sum _ _ fun k hk => ?_
        obtain ⟨hJk, hkH⟩ := (Finset.mem_filter.1 hk).2
        have := hcf b k hkH (by rw [hJk]; exact hb)
        rwa [hJk] at this
      · show IsFormOn p (rest {Aq} \ (A b \ Aq)) (Γ b)
        rw [hr]
        exact (hγ b).2.2
    · intro σ hσ x
      have hc1 : σ.card = 1 := by rw [selOf_card hσ, Finset.card_singleton]
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hc1
      have hks : k ∈ s := (mem_selOf.1 hσ).1 (Finset.mem_singleton_self k)
      have hJk : J k = Aq := by
        have := (mem_selOf.1 hσ).2.2
        rw [Finset.image_singleton] at this
        exact Finset.singleton_injective this
      subst hJk
      have hf : ((({k} : Finset κ).filter fun k' => J k' ∈ ({J k} : Finset (Finset (Fin d)))).filter
          fun k' => J k' = J k ∧ k' ∈ Hc) = {k} := by
        ext k'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h, _⟩, _⟩
          exact h
        · rintro rfl
          exact ⟨⟨rfl, rfl⟩, rfl, hBs hks⟩
      simp only [hf, Finset.sum_singleton]
      rw [hekd]
      exact Finset.sum_subtype (Finset.univ.filter fun b => J k ⊆ A b) (fun b => by simp)
        (fun b => c b k x * Γ b x)
  · -- the tuple ranks
    refine trk_zero fun k hk => idl_congr idl_zero fun x _ => ?_
    have hJk : J k = I := (Finset.mem_filter.1 hk).2
    rw [hPexp k ⟨hJk ▸ hj, hJk ▸ hc⟩ x, sub_self]

theorem EffLE.mono' {s : Finset κ} {Q : Finset (Finset (Fin d))}
    {e : Finset κ → (∀ i, G i) → ZMod p} {N N' : ℝ} (h : EffLE J s Q e N) (hN : N ≤ N') :
    EffLE J s Q e N' := by
  obtain ⟨n, Q₁, D₁, β, γ, hn, h1, h2⟩ := h
  exact ⟨n, Q₁, D₁, β, γ, hn.trans hN, h1, h2⟩

theorem Inv.mono {j : Fin d} {h : ℕ} {Os : Finset κ} {P : κ → (∀ i, G i) → ZMod p} {ℓ : ℕ}
    {N N' ρ ρ' : ℝ} (hinv : Inv J g j h Os P ℓ N ρ) (hN : N ≤ N') (hρ : ρ ≤ ρ') :
    Inv J g j h Os P ℓ N' ρ' := by
  obtain ⟨o, pc, e, h1, h2, h3, h4, h5, h6⟩ := hinv
  refine ⟨o, pc, e, h1, h2, h3, h4, fun Q hQ hc => (h5 Q hQ hc).mono' hN, fun I hj hc => ?_⟩
  obtain ⟨r, hr, ht⟩ := h6 I hj hc
  exact ⟨r, hr.trans hρ, ht⟩

/-- **The iteration** of `inv_step`. -/
theorem inv_iter {j : Fin d} {h : ℕ} {Os : Finset κ} {P : κ → (∀ i, G i) → ZMod p}
    {L CM COS q : ℝ} (hCM : 0 ≤ CM) (hCOS : 0 ≤ COS) (hq : 0 ≤ q)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty)
    (hUI : UnInd J g Finset.univ (tb p G))
    (hsl : ∀ A, 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    (hdeg : ∀ k, j ∈ J k → (J k).card ≤ h) (hOs : ∀ k ∈ Os, j ∉ J k)
    (hreg : ∀ T, T ⊆ Finset.univ.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) → T.Nonempty →
      ∃ k ∈ T, Reg J g T k)
    (hPS : ∀ Q, IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) → j ∈ rest Q →
      (∃ k, (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q) → ParamSlot p (ES Q (rest Q)) h L CM)
    (hOS : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) →
      OSU p (ES Q (rest Q)) L COS)
    (hinv : Inv J g j h Os P 1 q 0) (m : ℕ) :
    Inv J g j h Os P (m + 1) ((d * (COS * (1 + CM)) + 1) ^ m * q)
      (m * ((Fintype.card (Finset (Finset (Fin d))) : ℝ) * (CM + COS * (1 + CM))) *
        ((d * (COS * (1 + CM)) + 1) ^ m * q)) := by
  set a1 : ℝ := d * (COS * (1 + CM)) + 1 with ha1
  set K : ℝ := (Fintype.card (Finset (Finset (Fin d))) : ℝ) with hK
  set c : ℝ := CM + COS * (1 + CM) with hc
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcc : 0 ≤ COS * (1 + CM) := mul_nonneg hCOS (by linarith)
  have ha : 1 ≤ a1 := by
    have := mul_nonneg hd0 hcc
    linarith
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := by linarith
  induction m with
  | zero => simpa using hinv
  | succ m ih =>
    have hN0 : 0 ≤ a1 ^ m * q := mul_nonneg (pow_nonneg (by linarith) m) hq
    have hstep := inv_step (Nat.succ_le_succ (Nat.zero_le m)) hCM hCOS hN0 hg hne hUI hsl hdeg
      hOs hreg hPS hOS ih
    have hle : a1 ^ m * q ≤ a1 ^ (m + 1) * q := by
      rw [pow_succ]
      nlinarith
    refine hstep.mono ?_ ?_
    · have e1 : (d : ℝ) * (COS * ((1 + CM) * (a1 ^ m * q))) = (a1 - 1) * (a1 ^ m * q) := by
        rw [ha1]; ring
      rw [e1, pow_succ]
      nlinarith
    · have hk0 : 0 ≤ ((m : ℝ) + 1) * (K * c) :=
        mul_nonneg (by positivity) (mul_nonneg hK0 hc0)
      have := mul_le_mul_of_nonneg_left hle hk0
      have e1 : (m : ℝ) * (K * c) * (a1 ^ m * q) + K * (c * (a1 ^ m * q)) =
          ((m : ℝ) + 1) * (K * c) * (a1 ^ m * q) := by ring
      have e2 : ((m + 1 : ℕ) : ℝ) * (K * c) * (a1 ^ (m + 1) * q) =
          ((m : ℝ) + 1) * (K * c) * (a1 ^ (m + 1) * q) := by push_cast; ring
      rw [e1, e2]
      exact this

/-- **The termination** (S5). -/
theorem inv_final {j : Fin d} {h : ℕ} {Os : Finset κ} {P : κ → (∀ i, G i) → ZMod p} {ℓ : ℕ}
    {N ρ : ℝ} (hne : ∀ k, (J k).Nonempty) (hℓ : d ≤ ℓ) (hinv : Inv J g j h Os P ℓ N ρ) :
    ∀ I, j ∈ I → I.card = h → ∃ r : ℕ, (r : ℝ) ≤ ρ ∧
      TrkLE J g Os I (tb p G) (Finset.univ.filter fun k => J k = I) P r := by
  classical
  obtain ⟨o, pc, e, h1, h2, h3, h4, h5, h6⟩ := hinv
  intro I hj hc
  obtain ⟨r, hr, ht⟩ := h6 I hj hc
  refine ⟨r, hr, ?_⟩
  have hemp : ∀ k, (sels J (sOf J j Os) ℓ).filter (fun σ => J k ⊆ gRest J σ) = ∅ := by
    intro k
    rw [Finset.filter_eq_empty_iff]
    intro σ hσ hsub
    obtain ⟨-, hcard, hpd⟩ := mem_sels.1 hσ
    have hcb : (σ.biUnion J).card = ∑ u ∈ σ, (J u).card :=
      Finset.card_biUnion fun x hx y hy hxy => hpd hx hy hxy
    have hge : σ.card ≤ ∑ u ∈ σ, (J u).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun u _ => Finset.card_pos.2 (hne u)
    have huniv : σ.biUnion J = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have := Finset.card_le_univ (σ.biUnion J)
      rw [Fintype.card_fin] at this ⊢
      omega
    obtain ⟨i, hi⟩ := hne k
    have := hsub hi
    unfold gRest at this
    rw [huniv, Finset.sdiff_self] at this
    exact absurd this (Finset.notMem_empty i)
  refine (ht.mono (Finset.empty_subset Os) (Finset.Subset.refl _) (fun i => le_rfl)
    le_rfl).congr fun k hk => ?_
  have hJk : J k = I := (Finset.mem_filter.1 hk).2
  have hok := h1 k ⟨hJk ▸ hj, hJk ▸ hc⟩
  rw [hJk] at hok
  refine ⟨o k, hok, fun x _ => ?_⟩
  unfold Pexp
  rw [hemp k, Finset.sum_empty]
  ring

/-- **The conclusion of `R'(d, h)`** on the slots `Fin d`, all generators active, with a uniform
bound per support. -/
theorem rprime_univ {j : Fin d} {h : ℕ} {Os : Finset κ} {P : κ → (∀ i, G i) → ZMod p}
    {θ : Type} [Fintype θ] {A : θ → Finset (Fin d)} {γ Γ : θ → (∀ i, G i) → ZMod p}
    {L CM COS : ℝ} (hCM : 0 ≤ CM) (hCOS : 0 ≤ COS)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty)
    (hUI : UnInd J g Finset.univ (tb p G))
    (hsl : ∀ A, 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    (hdeg : ∀ k, j ∈ J k → (J k).card ≤ h) (hOs : ∀ k ∈ Os, j ∉ J k)
    (hreg : ∀ T, T ⊆ Finset.univ.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) → T.Nonempty →
      ∃ k ∈ T, Reg J g T k)
    (hPS : ∀ Q, IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) → j ∈ rest Q →
      (∃ k, (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q) → ParamSlot p (ES Q (rest Q)) h L CM)
    (hOS : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) →
      OSU p (ES Q (rest Q)) L COS)
    (hP : ∀ k, j ∈ J k ∧ (J k).card = h → P k ∈ Idl J g Finset.univ (J k)ᶜ (tb p G))
    (hγ : ∀ a, A a ≠ Finset.univ ∧
      γ a ∈ Idl J g (Finset.univ.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) (A a) (tb p G) ∧
      IsFormOn p (A a)ᶜ (Γ a))
    (hrel : (fun x => ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * P k x - ∑ a, γ a x * Γ a x) ∈
      Idl J g (BqOf J j h Os) Finset.univ (tb p G)) :
    ∀ I, j ∈ I → I.card = h → ∃ r : ℕ,
      (r : ℝ) ≤ d * ((Fintype.card (Finset (Finset (Fin d))) : ℝ) * (CM + COS * (1 + CM))) *
        ((d * (COS * (1 + CM)) + 1) ^ d * Fintype.card θ) ∧
      TrkLE J g Os I (tb p G) (Finset.univ.filter fun k => J k = I) P r := by
  have hb := inv_base hdeg hOs hP hγ hrel
  have hit := inv_iter hCM hCOS (Nat.cast_nonneg _) hg hne hUI hsl hdeg hOs hreg hPS hOS hb d
  exact inv_final hne (Nat.le_succ d) hit

end Iter

end RestrictedKAP.PIT.Gen.SyzBox
