module

public import RestrictedKAP.PIT.GenCertAux

/-!
# The certificate of [U, Proposition 5.1] at general arity, part 5: the assembly

[U] = `halving_UH.tex`.  No `sorry`.

* `Cert.SyzBoxAt p d Lstar Csyz` : the syzygy bound on a box with the constants `L_*`, `C_syz`
  (`Cert.SyzBoxStmt p d` is `∃ L_* C_syz ≥ 1, SyzBoxAt p d L_* C_syz`, `syzBoxStmt_iff`).
* `Cert.cert_abs` : **relations (1)–(3) of [U, §5]** for a cleaned system: the relation
  `α_h^P + α_a^P - α_b^P = κ + θ + ∑ f_e f'_e` on the box `K`.
* `Cert.uCertStmt_of_syzBox` : **[U, Proposition 5.1]**:
  `(∀ q, 2 ≤ q → q < d → Combined p q) → SyzBoxStmt p d → UCertStmt p d`, with
  `L_s = max(L_cap, L_*)`, `L_c = 2^{d+1}(3 a 2^d + 3)`, `D₁ = 3 + a (3 · 2^d + 1)`,
  `a = (1 + C_cap L_s)^{d-1}`, `C_c = C_syz L_c`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.Cert
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.US
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply yBox_spec)

/-- The syzygy bound on a box with given constants (the body of `SyzBoxStmt`). -/
def SyzBoxAt (p d : ℕ) [Fact p.Prime] (Lstar Csyz : ℝ) : Prop :=
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (θ : Type) [Fintype θ] [DecidableEq θ] (J : θ → Finset (Fin d))
      (g : θ → (∀ i, G i) → ZMod p) (act : Finset θ) (K : Box p G),
      (∀ k ∈ act, IsFormOn p (J k) (g k)) →
      (∀ k ∈ act, 2 ≤ (J k).card ∧ (J k)ᶜ.Nonempty) →
      (∀ A : Finset (Fin d), 2 ≤ A.card → Gen14.Slope J g act A K Lstar) →
      ∀ (s q : Finset θ), s ⊆ act → (∀ k, k ∈ q ↔ k ∈ act ∧ k ∉ s) →
      ∀ (ord : ℕ), 1 ≤ ord → ∀ (sel : Finset (Finset θ)), (∀ σ, σ ∈ sel ↔ GSel J s ord σ) →
      ∀ (Tσ : Finset θ → (∀ i, G i) → ZMod p) (E : (∀ i, G i) → ZMod p) (w : ℕ)
        (ψ : θ → (∀ i, G i) → ZMod p),
      (∀ σ ∈ sel, IsFormOn p (gRest J σ) (Tσ σ)) → PartitionRankLE p E w →
      (∀ k, IsFormOn p (J k)ᶜ (ψ k)) →
      (∀ x, InBox K x → ∑ σ ∈ sel, (∏ k ∈ σ, g k x) * Tσ σ x - E x =
        ∑ k ∈ q, g k x * ψ k x) →
      ∃ τ ε : Finset θ → (∀ i, G i) → ZMod p,
        (∀ σ ∈ sel, τ σ ∈ Gen14.Idl J g act (gRest J σ) K ∧
          ∀ x, InBox K x → Tσ σ x = τ σ x + ε σ x) ∧
        ∀ Q : Finset (Finset (Fin d)), Q.card = ord →
          ∃ (n : ℕ) (Q₁ : Fin n → Finset (Finset (Fin d))) (D₁ : Fin n → Finset (Fin d))
            (β γ : Fin n → Finset θ → (∀ i, G i) → ZMod p),
            (n : ℝ) ≤ Csyz * w ∧
            (∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
              ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
              (∀ σ, IsFormOn p (D₁ b) (β b σ)) ∧ ∀ σ, IsFormOn p (rest Q \ D₁ b) (γ b σ)) ∧
            ∀ σ ∈ sel, σ.image J = Q → ∀ x, InBox K x →
              ε σ x = ∑ b, β b (σ.filter fun k => J k ∈ Q₁ b) x *
                γ b (σ.filter fun k => J k ∉ Q₁ b) x

theorem syzBoxStmt_iff {p d : ℕ} [Fact p.Prime] :
    SyzBoxStmt p d ↔ ∃ Lstar Csyz : ℝ, 1 ≤ Lstar ∧ 1 ≤ Csyz ∧ SyzBoxAt p d Lstar Csyz :=
  Iff.rfl

section Core

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}

/-- **Relations (1)–(3) of [U, §5]** for a cleaned system. -/
theorem cert_abs {Lstar Csyz : ℝ} (hsyz : SyzBoxAt p d Lstar Csyz)
    (S : UState T J₀ φ₀ L) {P : Finset (Finset (Fin d))} {A : Finset (Fin d)} {nN : ℕ}
    {JN : Fin nN → Finset (Fin d)} {φN : Fin nN → (∀ i, G i) → ZMod p}
    {θ : Type} [Fintype θ] [DecidableEq θ] {Jc : θ → Finset (Fin d)}
    {gc : θ → (∀ i, G i) → ZMod p} {act s q : Finset θ} {K : Box p G}
    (hT : IsTensorPencil p T) (hsys : Sys S P JN φN Jc gc act s q)
    (htypes : ∀ P' ∈ S.live, IsType d P') (hPl : P ∈ S.live)
    (hmin : ∀ P' ∈ S.live, Shrinks P' P → P' = P)
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live) (hA : A ∈ P)
    (hsupp : ∀ k ∈ act, 2 ≤ (Jc k).card ∧ (Jc k)ᶜ.Nonempty)
    (hslope : ∀ A : Finset (Fin d), 2 ≤ A.card → Gen14.Slope Jc gc act A K Lstar)
    {h a b : Λ} (hh : S.has h) (ha : S.has a) (hb : S.has b) (hbe : b = h + a)
    (hKh : K ≤ S.B h) (hKa : K ≤ S.B a) (hKb : K ≤ S.B b)
    (hU : ∀ l, (l = h ∨ l = a ∨ l = b) → ∀ X, IsBlock d X → ∀ u ∈ S.U l X,
      u ∈ Gen14.Idl Jc gc act X K)
    (z : ℕ) (hlost : ∀ F, InIdealOf p S.J S.φ F → ∃ Elost : (∀ i, G i) → ZMod p,
      PartitionRankLE p Elost z ∧ BqK Jc gc q K (fun x => F x - Elost x)) :
    ∃ (n : ℕ) (C : Fin n → Finset (Fin d)) (f f' : Fin n → (∀ i, G i) → ZMod p)
      (κ θ' : (∀ i, G i) → ZMod p),
      (n : ℝ) ≤ Csyz * ((S.cost h : ℝ) + S.cost a + S.cost b + z) ∧
      (∀ e, A ⊆ C e ∧ (C e)ᶜ.Nonempty ∧ IsFormOn p (C e) (f e) ∧ IsFormOn p (C e)ᶜ (f' e)) ∧
      κ ∈ lowSp S JN φN A * formsOn p Aᶜ ∧ θ' ∈ formsOn p A * thetaSp S P A JN φN ∧
      ∀ x, InBox K x →
        S.α h P x + S.α a P x - S.α b P x = κ x + θ' x + ∑ e, f e x * f' e x := by
  classical
  have hPt : IsType d P := htypes P hPl
  have hne : ∀ X ∈ P, X.Nonempty := fun X hX =>
    Finset.card_pos.1 (by have := (hPt.2.1 X hX).1; omega)
  have hUall : ∀ l, (l = h ∨ l = a ∨ l = b) → S.has l → ∀ P' ∈ S.live, ∀ X ∈ P',
      ∀ u ∈ S.U l X, IsFormOn p X u ∧ u ∈ Gen14.Idl Jc gc act X K :=
    fun l hl hhas P' hP' X hX u hu =>
      ⟨(S.hU l hhas X ((htypes P' hP').2.1 X hX)).1 u hu,
        hU l hl X ((htypes P' hP').2.1 X hX) u hu⟩
  have lh : h = h ∨ h = a ∨ h = b := Or.inl rfl
  have la : a = h ∨ a = a ∨ a = b := Or.inr (Or.inl rfl)
  have lb : b = h ∨ b = a ∨ b = b := Or.inr (Or.inr rfl)
  -- relation (1) for the type `P`
  have c0 := cert_mov (A := A) hsys hPt hA hup (S.U h) (hUall h lh hh P hPl) (S.hα h hh P hPl)
  have c1 := cert_mov (A := A) hsys hPt hA hup (S.U a) (hUall a la ha P hPl) (S.hα a ha P hPl)
  have c2 := cert_mov (A := A) hsys hPt hA hup (S.U b) (hUall b lb hb P hPl) (S.hα b hb P hPl)
  obtain ⟨Tσ, κ, θ₁, hTf, hκ, hθ₁, hbq1, hrel1⟩ :=
    certRel_add (certRel_add c0 c1) (certRel_smul (-1) c2)
  -- relation (2) for the other types
  have hoth : ∀ P' ∈ S.live.erase P,
      BqK Jc gc q K (S.α h P' + S.α a P' + (-1 : ZMod p) • S.α b P') := by
    intro P' hP'
    obtain ⟨hne', hl⟩ := Finset.mem_erase.1 hP'
    have hns : ¬ Shrinks P' P := fun hsh => hne' (hmin P' hl hsh)
    exact bqK_add (bqK_add
      (other_mov hsys hPt (htypes P' hl) hns (S.U h) (hUall h lh hh P' hl) (S.hα h hh P' hl))
      (other_mov hsys hPt (htypes P' hl) hns (S.U a) (hUall a la ha P' hl) (S.hα a ha P' hl)))
      (bqK_smul (-1)
        (other_mov hsys hPt (htypes P' hl) hns (S.U b) (hUall b lb hb P' hl) (S.hα b hb P' hl)))
  have b2 := bqK_sum (S.live.erase P)
    (fun P' => S.α h P' + S.α a P' + (-1 : ZMod p) • S.α b P') hoth
  -- the fixed ideal
  obtain ⟨ψh, hψh, hFh⟩ := S.hF h hh
  obtain ⟨ψa, hψa, hFa⟩ := S.hF a ha
  obtain ⟨ψb, hψb, hFb⟩ := S.hF b hb
  have hFδ : InIdealOf p S.J S.φ (fun x => S.F h x + S.F a x - S.F b x) :=
    ⟨fun j x => ψh j x + ψa j x - ψb j x,
      fun j => Gen14.fo_sub (Gen14.fo_add (hψh j) (hψa j)) (hψb j), fun x => by
        show S.F h x + S.F a x - S.F b x = ∑ j, S.φ j x * (ψh j x + ψa j x - ψb j x)
        rw [hFh x, hFa x, hFb x, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring⟩
  obtain ⟨Elost, hEl, bF⟩ := hlost _ hFδ
  have hEδ := partitionRankLE_add' (partitionRankLE_add' (S.hE h hh) (S.hE a ha))
    (partitionRankLE_neg (S.hE b hb))
  have hE' := partitionRankLE_neg (partitionRankLE_add' hEl hEδ)
  -- the rows
  have hkey : ∀ x, InBox K x →
      (S.F h x + S.F a x - S.F b x) + ((S.E h x + S.E a x) + -S.E b x) +
        (S.α h P + S.α a P + (-1 : ZMod p) • S.α b P) x +
        ∑ P' ∈ S.live.erase P, (S.α h P' + S.α a P' + (-1 : ZMod p) • S.α b P') x = 0 := by
    intro x hx
    have rh := S.row h hh x (fun i => hKh i (hx i))
    have ra := S.row a ha x (fun i => hKa i (hx i))
    have rb := S.row b hb x (fun i => hKb i (hx i))
    have pen := hT.1 h a x
    rw [← hbe] at pen
    rw [← Finset.add_sum_erase S.live _ hPl] at rh ra rb
    have e3 : ∑ P' ∈ S.live.erase P, (S.α h P' + S.α a P' + (-1 : ZMod p) • S.α b P') x =
        ∑ P' ∈ S.live.erase P, S.α h P' x + ∑ P' ∈ S.live.erase P, S.α a P' x -
          ∑ P' ∈ S.live.erase P, S.α b P' x := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    rw [e3]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-1 : ZMod p) * rh - ra + rb - pen
  have hBq : BqK Jc gc q K (fun x => ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) * Tσ σ x -
      -(Elost x + ((S.E h x + S.E a x) + -S.E b x))) := by
    refine bqK_congr (bqK_sub (bqK_sub (bqK_neg hbq1) bF) b2) fun x hx => ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    linear_combination hkey x hx
  obtain ⟨ψq, hψq, hqrel⟩ := hBq
  -- the syzygy bound
  have hsact : s ⊆ act := fun k hk => (hsys.hact k).2 (Or.inl hk)
  have hqdef : ∀ k, k ∈ q ↔ k ∈ act ∧ k ∉ s := fun k =>
    ⟨fun hk => ⟨(hsys.hact k).2 (Or.inr hk), fun hs => hsys.hdis k hs hk⟩,
      fun hk => ((hsys.hact k).1 hk.1).resolve_left hk.2⟩
  have hsP : ∀ k ∈ s, Jc k ∈ P := fun k hk => (hsys.hs k hk).1
  obtain ⟨τ, ε, hτε, hQ⟩ := hsyz G θ Jc gc act K hsys.hform hsupp hslope s q hsact hqdef P.card
    (Finset.card_pos.2 hPt.1) (selOf Jc s P)
    (fun σ => (gSel_iff_selOf hPt.2.2 hne hsP σ).symm) Tσ _ _ ψq
    (fun σ hσ => by rw [gRest_eq (mem_selOf.1 hσ).2.2]; exact hTf σ hσ) hE' hψq hqrel
  obtain ⟨n, Q₁, D₁, β, γ, hn, hb', hε⟩ := hQ P rfl
  have hex : ∀ σ, ∃ ψ : θ → (∀ i, G i) → ZMod p, σ ∈ selOf Jc s P →
      ((∀ k ∈ act, Jc k ⊆ rest P → IsFormOn p (rest P \ Jc k) (ψ k)) ∧
        ∀ x, InBox K x → Tσ σ x =
          ∑ k ∈ act.filter (fun k => Jc k ⊆ rest P), gc k x * ψ k x + ε σ x) := by
    intro σ
    by_cases hσ : σ ∈ selOf Jc s P
    · obtain ⟨⟨ψ, h1, h2⟩, h3⟩ := hτε σ hσ
      rw [gRest_eq (mem_selOf.1 hσ).2.2] at h1 h2
      exact ⟨ψ, fun _ => ⟨h1, fun x hx => by rw [h3 x hx, h2 x fun i _ => hx i]⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hσ⟩
  choose Ψ hΨ using hex
  set θ₂ : (∀ i, G i) → ZMod p := fun x => ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) *
    ∑ k ∈ act.filter (fun k => Jc k ⊆ rest P), gc k x * Ψ σ k x with hθ₂
  have hθ₂m : θ₂ ∈ formsOn p A * thetaSp S P A JN φN := by
    have e : θ₂ = ∑ σ ∈ selOf Jc s P, fun x => (∏ k ∈ σ, gc k x) *
        ∑ k ∈ act.filter (fun k => Jc k ⊆ rest P), gc k x * Ψ σ k x := by
      funext x
      rw [Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun σ hσ => tau_mem hsys hPt hA hup hσ (hΨ σ hσ).1
  have hterm := fun b : Fin n => eps_term (Jc := Jc) (gc := gc) (s := s)
    (fun k hk => hsys.hform k (hsact hk)) hPt hA (hb' b).1 (hb' b).2.1 (hb' b).2.2.1
    (hb' b).2.2.2.1 (β b) (γ b) (hb' b).2.2.2.2.1 (hb' b).2.2.2.2.2
  choose C f f' hC1 hC2 hC3 hC4 hC5 using hterm
  refine ⟨n, C, f, f', κ, θ₁ + θ₂, ?_, fun e => ⟨hC1 e, hC2 e, hC3 e, hC4 e⟩, hκ,
    Submodule.add_mem _ hθ₁ hθ₂m, fun x hx => ?_⟩
  · have e : ((z + (S.cost h + S.cost a + S.cost b) : ℕ) : ℝ) =
        (S.cost h : ℝ) + S.cost a + S.cost b + z := by
      push_cast
      ring
    rw [← e]
    exact hn
  · have hsum : ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) * Tσ σ x =
        θ₂ x + ∑ e, f e x * f' e x := by
      have h1 : ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) * Tσ σ x =
          ∑ σ ∈ selOf Jc s P, ((∏ k ∈ σ, gc k x) *
            (∑ k ∈ act.filter (fun k => Jc k ⊆ rest P), gc k x * Ψ σ k x) +
            ∑ b, (∏ k ∈ σ, gc k x) * (β b (σ.filter fun k => Jc k ∈ Q₁ b) x *
              γ b (σ.filter fun k => Jc k ∉ Q₁ b) x)) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [(hΨ σ hσ).2 x hx, hε σ hσ (mem_selOf.1 hσ).2.2 x hx, mul_add]
        congr 1
        exact Finset.mul_sum _ _ _
      rw [h1, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun b _ => hC5 b x
    have h2 := hrel1 x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    linear_combination h2 + hsum

end Core

/-- **[U, Proposition 5.1]** from the syzygy bound on a box. -/
theorem uCertStmt_of_syzBox {p d : ℕ} [Fact p.Prime]
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) (hsyz : SyzBoxStmt p d) : UCertStmt p d := by
  classical
  obtain ⟨Lcap, Ccap, hLcap, hCcap, hcapI⟩ := Gen14.capI_common p (d - 1)
    (fun q h2 hq => CapAdjoin.capAdjoinStmt_of_lcapStmt (hlow q h2 (by omega)).2)
  obtain ⟨Lstar, Csyz, hLstar, hCsyz, hsyz⟩ := hsyz
  set Ls : ℝ := max Lcap Lstar with hLs
  have hLs0 : 0 ≤ Ls := le_trans (by linarith) (le_max_left Lcap Lstar)
  have hCc0 : 0 ≤ Ccap := by linarith
  have ha1 : 1 ≤ aStar d Ccap Ls := one_le_aStar hCc0 hLs0
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hLc1 : 1 ≤ LcOf d Ccap Ls := by
    unfold LcOf
    have h1 : (1 : ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ 3 * aStar d Ccap Ls * 2 ^ d :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h2d.le
    nlinarith
  have hD0 : 0 ≤ D1Of d Ccap Ls := by
    unfold D1Of
    have h3 : 0 ≤ aStar d Ccap Ls * (3 * 2 ^ d + 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨Csyz * LcOf d Ccap Ls, LcOf d Ccap Ls, D1Of d Ccap Ls,
    one_le_mul_of_one_le_of_one_le hCsyz hLc1, hLc1, hD0, ?_⟩
  intro L hL G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ S P htypes hPl hmin hup hR A hA h a b hh ha hb hbe
  have hP := S.hs.1
  have hlab : ∀ x : Fin 3, S.has ((![h, a, b] : Fin 3 → Λ) x) := by
    intro x
    fin_cases x
    · exact hh
    · exact ha
    · exact hb
  obtain ⟨st, hKB, hSo, hSn, hsl, hsize, hz, hU⟩ := clean_state
    (fun q h2 hq => hcapI (Fin d) q h2 hq) (le_max_left Lcap Lstar) hLs0 hCc0 hL S hR
    (![h, a, b] : Fin 3 → Λ) hlab
  have hKh : st.K ≤ S.B h := fun i => hKB 0 i
  have hKa : st.K ≤ S.B a := fun i => hKB 1 i
  have hKb : st.K ≤ S.B b := fun i => hKB 2 i
  have hPt : IsType d P := htypes P hPl
  -- the marking
  let s : Finset (Fin S.m ⊕ st.ν) :=
    (∅ : Finset (Fin S.m)).disjSum (st.Sn.filter fun l => st.Jn l ∈ P)
  let q : Finset (Fin S.m ⊕ st.ν) := st.So.disjSum (st.Sn.filter fun l => st.Jn l ∉ P)
  have hact_l : ∀ j, Sum.inl j ∈ st.act ↔ j ∈ st.So := fun j => Finset.inl_mem_disjSum
  have hact_r : ∀ l, Sum.inr l ∈ st.act ↔ l ∈ st.Sn := fun l => Finset.inr_mem_disjSum
  have hs_l : ∀ j, (Sum.inl j : Fin S.m ⊕ st.ν) ∉ s := fun j hj =>
    Finset.notMem_empty j (Finset.inl_mem_disjSum.1 hj)
  have hs_r : ∀ l, Sum.inr l ∈ s ↔ l ∈ st.Sn ∧ st.Jn l ∈ P := fun l =>
    Finset.inr_mem_disjSum.trans Finset.mem_filter
  have hq_l : ∀ j, Sum.inl j ∈ q ↔ j ∈ st.So := fun j => Finset.inl_mem_disjSum
  have hq_r : ∀ l, Sum.inr l ∈ q ↔ l ∈ st.Sn ∧ st.Jn l ∉ P := fun l =>
    Finset.inr_mem_disjSum.trans Finset.mem_filter
  -- the new forms
  let eN : st.Sn ≃ Fin st.Sn.card := st.Sn.equivFin
  let JN : Fin st.Sn.card → Finset (Fin d) := fun j => st.Jn (eN.symm j).1
  let φN : Fin st.Sn.card → (∀ i, G i) → ZMod p := fun j => st.gn (eN.symm j).1
  have hN : ∀ j, IsBlock d (JN j) ∧ IsFormOn p (JN j) (φN j) := fun j =>
    hSn _ (eN.symm j).2
  have hJN : ∀ l, l ∈ st.Sn → ∃ j, JN j = st.Jn l ∧ φN j = st.gn l := by
    intro l hl
    refine ⟨eN ⟨l, hl⟩, ?_, ?_⟩
    · show st.Jn (eN.symm (eN ⟨l, hl⟩)).1 = st.Jn l
      rw [Equiv.symm_apply_apply]
    · show st.gn (eN.symm (eN ⟨l, hl⟩)).1 = st.gn l
      rw [Equiv.symm_apply_apply]
  have hSo2 : ∀ j ∈ st.So, 2 ≤ (S.J j).card := fun j hj => (Finset.mem_filter.1 (hSo hj)).2
  have hsys : Sys S P JN φN (st.J S.J) (st.g S.φ) st.act s q := by
    refine ⟨hN, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (j | l)
      · rw [hact_l, hq_l]
        exact ⟨fun h => Or.inr h, fun h => h.resolve_left (hs_l j)⟩
      · rw [hact_r, hs_r, hq_r]
        tauto
    · rintro (j | l) hk hk'
      · exact hs_l j hk
      · exact ((hq_r l).1 hk').2 ((hs_r l).1 hk).2
    · rintro (j | l) hk
      · exact (hP j).2.2
      · exact (hSn l ((hact_r l).1 hk)).2
    · rintro (j | l) hk
      · exact absurd hk (hs_l j)
      · exact ⟨((hs_r l).1 hk).2, hJN l ((hs_r l).1 hk).1⟩
    · rintro (j | l) hk
      · exact Or.inl ⟨j, rfl, rfl⟩
      · exact Or.inr ⟨((hq_r l).1 hk).2, hJN l ((hq_r l).1 hk).1⟩
  have hsupp : ∀ k ∈ st.act, 2 ≤ (st.J S.J k).card ∧ (st.J S.J k)ᶜ.Nonempty := by
    rintro (j | l) hk
    · exact ⟨hSo2 j ((hact_l j).1 hk), (hP j).2.1⟩
    · have hb := (hSn l ((hact_r l).1 hk)).1
      refine ⟨hb.1, ?_⟩
      show (st.Jn l)ᶜ.Nonempty
      apply Finset.card_pos.1
      rw [Finset.card_compl, Fintype.card_fin]
      have := hb.2
      omega
  have hslope : ∀ A : Finset (Fin d), 2 ≤ A.card →
      Gen14.Slope (st.J S.J) (st.g S.φ) st.act A st.K Lstar := by
    intro A' hA' W hW hpos
    obtain ⟨c, hc, hr⟩ := hsl A' hA' W hW hpos
    exact ⟨c, hc, fun r hrel => lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_right Lcap Lstar) (Nat.cast_nonneg _)) (hr r hrel)⟩
  -- the lost generators
  set S₀ : Finset (Fin S.m) := Finset.univ.filter (fun k => 2 ≤ (S.J k).card) with hS₀
  have hxY : ∀ x, InBox st.K x → ∀ u, x u ∈ yBox S.J S.φ u := fun x hx u =>
    (S.hB h hh).1 u (hKh u (hx u))
  have hun : ∀ j, j ∉ S₀ → ∀ x, InBox st.K x → S.φ j x = 0 := by
    intro j hj x hx
    have h1 : (S.J j).card = 1 := by
      have h2 := Finset.card_pos.2 (hP j).1
      have h3 : ¬ 2 ≤ (S.J j).card := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
    exact yBox_spec hP hu (hxY x hx u)
  have hlost : ∀ F, InIdealOf p S.J S.φ F → ∃ Elost : (∀ i, G i) → ZMod p,
      PartitionRankLE p Elost (S₀ \ st.So).card ∧
        BqK (st.J S.J) (st.g S.φ) q st.K (fun x => F x - Elost x) := by
    rintro F ⟨ψ, hψ, hF⟩
    refine ⟨fun x => ∑ j ∈ S₀ \ st.So, S.φ j x * ψ j x,
      pr_sum_prod S.J S.φ ψ _ (fun j _ => ⟨(hP j).1, (hP j).2.1, (hP j).2.2, hψ j⟩),
      Sum.elim ψ (fun _ _ => 0), ?_, fun x hx => ?_⟩
    · rintro (j | l)
      · exact hψ j
      · exact Gen14.fo_zero _
    · have hsplit : ∑ j, S.φ j x * ψ j x =
          ∑ j ∈ S₀ \ st.So, S.φ j x * ψ j x + ∑ j ∈ st.So, S.φ j x * ψ j x := by
        rw [Finset.sum_sdiff hSo]
        exact (Finset.sum_subset (Finset.subset_univ S₀)
          (fun j _ hj => by rw [hun j hj x hx, zero_mul])).symm
      have hqs : ∑ k ∈ q, st.g S.φ k x * Sum.elim ψ (fun _ _ => 0) k x =
          ∑ j ∈ st.So, S.φ j x * ψ j x := by
        show ∑ k ∈ st.So.disjSum (st.Sn.filter fun l => st.Jn l ∉ P), _ = _
        rw [Finset.sum_disjSum]
        simp only [Gen14.CSt.g, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
          add_zero]
      beta_reduce
      rw [hqs, hF x, hsplit]
      ring
  have hUl : ∀ l, (l = h ∨ l = a ∨ l = b) → ∀ X, IsBlock d X → ∀ u ∈ S.U l X,
      u ∈ Gen14.Idl (st.J S.J) (st.g S.φ) st.act X st.K := by
    rintro l (rfl | rfl | rfl) X hX u hu
    · exact hU 0 X hX u hu
    · exact hU 1 X hX u hu
    · exact hU 2 X hX u hu
  obtain ⟨n, C, f, f', κ, θ', hn, hf, hκ, hθ, hrel⟩ := cert_abs hsyz S hT hsys htypes hPl hmin
    hup hA hsupp hslope hh ha hb hbe hKh hKa hKb hUl (S₀ \ st.So).card hlost
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith) hL
  refine ⟨{ K := st.K, nN := st.Sn.card, JN := JN, φN := φN, n := n, C := C, f := f, f' := f',
            κ := κ, θ := θ', hK := hKh, hN := hN, hsize := hsize, hn := ?_, hf := hf,
            hκ := mul_le_mul' (lowSp_le_atom hN A st.K) le_rfl hκ, hθ := hθ,
            hrel := hrel }⟩
  set c : ℝ := (S.cost h : ℝ) + S.cost a + S.cost b with hc
  have hc0 : 0 ≤ c := by positivity
  have hdiv : 0 ≤ S.cap / L := div_nonneg hR hLpos.le
  have h1 : (((S₀ \ st.So).card : ℕ) : ℝ) ≤ LcOf d Ccap Ls * (S.cap / L) := by
    have := hz
    rw [mul_div_assoc] at this
    exact this
  have h2 : c ≤ LcOf d Ccap Ls * c := le_mul_of_one_le_left hc0 hLc1
  have h3 : c + ((S₀ \ st.So).card : ℝ) ≤ LcOf d Ccap Ls * (c + S.cap / L) := by
    rw [mul_add]
    linarith
  calc (n : ℝ) ≤ Csyz * (c + ((S₀ \ st.So).card : ℝ)) := hn
    _ ≤ Csyz * (LcOf d Ccap Ls * (c + S.cap / L)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = Csyz * LcOf d Ccap Ls * (c + S.cap / L) := by ring

end RestrictedKAP.PIT.Gen.Cert
