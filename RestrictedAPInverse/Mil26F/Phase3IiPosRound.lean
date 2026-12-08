module

public import RestrictedAPInverse.Mil26F.Phase3IiPosMain

/-!
# [Mil26] §7, the regularization iteration: one round with the `m`-free (ii) case

The variant `round_out_pos` of `round_out` (`Phase3IterRound`) that uses `MLBogData.claim_biased_structure_ii_pos` in the
(ii) case: the density of the biased system, hence the bound `q`, no longer involves `m`; the late pigeonhole on the classes
`(A_v, B_v)` is done in both cases (`exists_AB_class`), giving `|Y| ≥ q |G₀| / (m+1)^{2r}`.

* `regC0Pos p k r n D η = min (regCiiPos …) (regCiii … (D+1))`: the minimum of the densities (free of `m`);
* `exists_AB_class`: the late pigeonhole on `(A_v, B_v)`;
* `round_out_pos`: one round.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

section Consts

variable {p : ℕ} [Fact p.Prime]

/-- The minimum of the densities over the cases (ii) (`regCiiPos`, free of `m`) and (iii) for `d ∈ {1, …, D₀}`. -/
def regC0Pos (p k r n D : ℕ) (η : ℝ) : ℝ := min (regCiiPos p k r n η) (regCiii p r n (D + 1) η)

lemma regCiiPos_pos {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (r n : ℕ) : 0 < regCiiPos p k r n η := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold regCiiPos
  positivity

lemma regCiiPos_le_one {k : ℕ} (hk : 0 < k) (r n : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    regCiiPos p k r n η ≤ 1 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold regCiiPos
  have h1 : η ^ (2 + 2 ^ n) ≤ 1 := pow_le_one₀ hη.le hη1
  have h2 : (1 : ℝ) ≤ 4 * k * (p : ℝ) ^ (20 * r) := by
    have := one_le_pow₀ (n := 20 * r) hp
    nlinarith
  have h3 : η ^ (2 + 2 ^ n) / (4 * k * (p : ℝ) ^ (20 * r)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h4 : (η ^ (2 + 2 ^ n) / (4 * k * (p : ℝ) ^ (20 * r))) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h3
  linarith

lemma regC0Pos_pos {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (r n D : ℕ) : 0 < regC0Pos p k r n D η :=
  lt_min (regCiiPos_pos hk hη r n) (regCiii_pos r n (Nat.succ_pos D) hη)

lemma regC0Pos_le_regCiiPos (k r n D : ℕ) (η : ℝ) : regC0Pos p k r n D η ≤ regCiiPos p k r n η := min_le_left _ _

lemma regC0Pos_le_regCiii (k r n D : ℕ) {dd : ℕ} (hdd : 1 ≤ dd) (hD : dd ≤ D) {η : ℝ} (hη : 0 < η) :
    regC0Pos p k r n D η ≤ regCiii p r n dd η := by
  refine (min_le_right _ _).trans ?_
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hd : (0 : ℝ) < dd := by exact_mod_cast hdd
  have hdD : (dd : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hD
  unfold regCiii
  have hden : 8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r) ≤
      8 * ((D + 1 : ℕ) : ℝ) * (p : ℝ) ^ (24 * (D + 1) * r) := by
    refine mul_le_mul (by linarith) (pow_le_pow_right₀ hp ?_) (by positivity) (by positivity)
    exact Nat.mul_le_mul_right r (Nat.mul_le_mul_left 24 (Nat.le_succ_of_le hD))
  have h1 : η ^ (1 + 2 ^ n) / (8 * ((D + 1 : ℕ) : ℝ) * (p : ℝ) ^ (24 * (D + 1) * r)) ≤
      η ^ (1 + 2 ^ n) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have h2 : (0 : ℝ) ≤ η ^ (1 + 2 ^ n) / (8 * ((D + 1 : ℕ) : ℝ) * (p : ℝ) ^ (24 * (D + 1) * r)) := by positivity
  have := pow_le_pow_left₀ h2 h1 4
  linarith

end Consts

section Round

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Module (ZMod p) G₀]
  [Fintype G₀] [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **The late pigeonhole on `(A_v, B_v)`**: a set `Y_q` of at least `q |G₀|` points contains a subset `Y` of at
least `q |G₀| / (m+1)^{2r}` points on which `A_v = A` and `B_v = B` are constant. -/
lemma exists_AB_class (d : MLBogData p k m r G₀ G) (Yq : Finset G₀) (q : ℝ)
    (hY : q * (Fintype.card G₀ : ℝ) ≤ Yq.card) :
    ∃ (A B : Finset (Fin m)) (Y : Finset G₀), Y ⊆ Yq ∧ (∀ v ∈ Y, d.A v = A ∧ d.B v = B) ∧
      q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) ≤ Y.card := by
  let Cl := {A : Finset (Fin m) // A.card ≤ r} × {B : Finset (Fin m) // B.card ≤ r}
  have : Nonempty Cl := ⟨(⟨∅, by simp⟩, ⟨∅, by simp⟩)⟩
  obtain ⟨⟨⟩, c0, hc0⟩ := exists_class (T := G₀) (Q := Unit) (C := Cl) Yq (fun _ => {()})
    (fun v _ => ((⟨d.A v, d.A_card v⟩ : {A : Finset (Fin m) // A.card ≤ r}),
      (⟨d.B v, d.B_card v⟩ : {B : Finset (Fin m) // B.card ≤ r})))
  have hClcard : (Fintype.card Cl : ℝ) ≤ ((m + 1 : ℝ)) ^ (2 * r) := by
    have h1 := card_subtype_le_pow m r
    have : Fintype.card Cl ≤ (m + 1) ^ r * (m + 1) ^ r := by
      simp only [Cl, Fintype.card_prod]
      exact Nat.mul_le_mul h1 h1
    have h2 : (Fintype.card Cl : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ r * ((m + 1 : ℕ) : ℝ) ^ r := by exact_mod_cast this
    rw [← pow_add, ← two_mul] at h2
    simpa using h2
  set Y : Finset G₀ := Yq.filter fun τ => () ∈ ({()} : Finset Unit) ∧
    ((⟨d.A τ, d.A_card τ⟩ : {A : Finset (Fin m) // A.card ≤ r}),
      (⟨d.B τ, d.B_card τ⟩ : {B : Finset (Fin m) // B.card ≤ r})) = c0 with hYdef
  refine ⟨c0.1.1, c0.2.1, Y, Finset.filter_subset _ _, fun v hv => ?_, ?_⟩
  · obtain ⟨-, -, hcl⟩ := Finset.mem_filter.1 hv
    exact ⟨congrArg (fun c : Cl => c.1.1) hcl, congrArg (fun c : Cl => c.2.1) hcl⟩
  · have hsum : (∑ τ ∈ Yq, ((({()} : Finset Unit)).card : ℝ)) = Yq.card := by simp
    rw [hsum] at hc0
    have hCpos : (0 : ℝ) < Fintype.card Cl := by exact_mod_cast Fintype.card_pos
    have hm1 : (0 : ℝ) < ((m + 1 : ℝ)) ^ (2 * r) := by positivity
    calc q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) ≤ (Yq.card : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) :=
          div_le_div_of_nonneg_right hY hm1.le
      _ ≤ (Yq.card : ℝ) / (Fintype.card Cl : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hCpos hClcard
      _ = (Yq.card : ℝ) / ((Fintype.card Unit : ℝ) * (Fintype.card Cl : ℝ)) := by simp
      _ ≤ Y.card := hc0

open Classical in
/-- **One round of the iteration with the `m`-free (ii) case** ([Mil26] L1565-L1567): if
`(ii) ∧ (iii)` fails for the current `Λ`, then there are `μ`, forms `θn, γn` on `G_I` and a set `Y` of at least
`q |G₀| / (m+1)^{2r}` points with `μ ∉ Λ_v` and `bias(μ·α_v - θn_v - γn) ≥ q` for `v ∈ Y`, where
`q = qpLower C E (regC0Pos …)` does not involve `m`. -/
theorem round_out_pos (d : MLBogData p k m r G₀ G) (hI : d.I.Nonempty) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (D : ℕ) (C E : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hCE : ∀ n, 1 ≤ n → n ≤ k → BiasedConcl p C E n)
    (hfail : ¬ (d.CondII X Λ η ∧ d.CondIII X Λ η D)) :
    ∃ (μ : Fin r → ZMod p) (θn : G₀ → (∀ i : d.I, G i.1) → ZMod p) (γn : (∀ i : d.I, G i.1) → ZMod p)
      (Y : Finset G₀),
      (∀ x, IsFormOn p (Finset.univ : Finset d.I) (θn x)) ∧ (∀ x x' u, θn (x + x') u = θn x u + θn x' u) ∧
      IsFormOn p (Finset.univ : Finset d.I) γn ∧ (∀ v ∈ Y, μ ∉ Λ v) ∧
      qpLower C E (regC0Pos p k r d.I.card D η) * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) ≤ Y.card ∧
      ∀ v ∈ Y, qpLower C E (regC0Pos p k r d.I.card D η) ≤
        (bias p fun u : ∀ i : d.I, G i.1 => comb (d.α v) μ (sliceI d.I 0 u) - θn v u - γn u).re := by
  have hk : 0 < k := by
    obtain ⟨i, -⟩ := hI
    exact Nat.pos_of_ne_zero fun h => by subst h; exact i.elim0
  set n := d.I.card with hn
  have hn1 : 1 ≤ n := Finset.card_pos.2 hI
  have hnk : n ≤ k := by
    have := Finset.card_le_univ d.I
    simpa using this
  have hcard : Fintype.card d.I = n := Fintype.card_coe _
  set q := qpLower C E (regC0Pos p k r n D η) with hq
  have h0 : 0 < regC0Pos p k r n D η := regC0Pos_pos hk hη r n D
  have hqle : ∀ c : ℝ, regC0Pos p k r n D η ≤ c → c ≤ 1 → q ≤ qpLower C E c := fun c hc hc1 =>
    qpLower_mono_c hC.le hE.le h0 hc hc1
  have hNpos : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  by_cases h2 : d.CondII X Λ η
  · -- the case (iii) fails
    have h3 : ¬ d.CondIII X Λ η D := fun h => hfail ⟨h2, h⟩
    obtain ⟨dd, hdd1, hddD, μ, cc, ee, t, hbsh⟩ := d.claim_biased_structure_iii hI X Λ η hη D h3
    have hc1 : regCiii p r n dd η ≤ 1 := regCiii_le_one r n hdd1 hη hη1
    have hqiii : q ≤ qpLower C E (regCiii p r n dd η) :=
      hqle _ (regC0Pos_le_regCiii k r n D hdd1 hddD hη) hc1
    have hcpos : 0 < regCiii p r n dd η := regCiii_pos r n hdd1 hη
    have hform : ∀ v : G₀, IsFormOn p (Finset.univ : Finset d.I)
        (fun u : ∀ i : d.I, G i.1 => d.phiPat μ cc ee v (sliceI d.I t u)) := fun v =>
      MLBogData.isFormOn_sliceUniv (MLBogData.addOnI_phiPat μ cc ee v) t
    obtain ⟨μt, μt', hμt, hμadd, hμt', hcnt⟩ := hCE n hn1 hnk G₀ d.I (fun i => G i.1) hcard _ hcpos hc1
      (X.filter fun v => μ ∉ Λ v) (X.filter fun v => μ ∉ Λ v) (X.filter fun v => μ ∉ Λ v)
      (X.filter fun v => μ ∉ Λ v)
      (fun v u => d.phiPat μ cc ee v (sliceI d.I t u)) (fun v u => - d.phiPat μ cc ee v (sliceI d.I t u))
      (fun v u => - d.phiPat μ cc ee v (sliceI d.I t u)) (fun v u => d.phiPat μ cc ee v (sliceI d.I t u))
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)
      (fun v _ => hform v) (fun v _ => Rank.isFormOn_neg (hform v)) (fun v _ => Rank.isFormOn_neg (hform v))
      (fun v _ => hform v) (fun _ => Rank.isFormOn_zero _) (fun _ => Rank.isFormOn_zero _)
      (fun _ => Rank.isFormOn_zero _) (fun x a z => by simp) (Rank.isFormOn_zero _) hbsh
    set Yq : Finset G₀ := (X.filter fun v => μ ∉ Λ v).filter fun v => q ≤
      (bias p fun z : ∀ i : d.I, G i.1 => d.phiPat μ cc ee v (sliceI d.I t z) - μt v z - μt' z).re with hYq
    have hYqcard : q * (Fintype.card G₀ : ℝ) ≤ Yq.card := by
      refine (mul_le_mul_of_nonneg_right hqiii hNpos.le).trans (hcnt.trans ?_)
      exact_mod_cast Finset.card_le_card (fun x hx => by
        simp only [Finset.mem_filter, hYq] at hx ⊢
        exact ⟨hx.1, hqiii.trans hx.2⟩)
    obtain ⟨A, B, Y, hYsub, hAB, hYcard⟩ := exists_AB_class d Yq q hYqcard
    refine ⟨μ, fun v u => μt v u - d.posT B ee v (sliceI d.I t u),
      fun u => μt' u - d.posG A cc (sliceI d.I t u), Y, fun v => ?_, ?_, ?_, ?_, hYcard, ?_⟩
    · exact Rank.isFormOn_sub (hμt v) (MLBogData.isFormOn_sliceUniv (MLBogData.addOnI_posT _ _ v) t)
    · intro x x' u
      simp only [MLBogData.posT_add, hμadd]
      ring
    · exact Rank.isFormOn_sub hμt' (MLBogData.isFormOn_sliceUniv (MLBogData.addOnI_posG _ _) t)
    · intro v hv
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 (hYsub hv)).1).2
    · intro v hv
      obtain ⟨hA, hB⟩ := hAB v hv
      have hq' := (Finset.mem_filter.1 (hYsub hv)).2
      refine le_of_le_of_eq hq' (congrArg (fun f => (bias p f).re) (funext fun u => ?_))
      simp only [MLBogData.phiPat_eq, MLBogData.comb_slice_eq (d := d) μ v t u, hA, hB]
      ring
  · -- the case (ii) fails
    obtain ⟨κ, z, z', μ, cg, ct, t, hκ, hbsh⟩ := d.claim_biased_structure_ii_pos hI X Λ η hη h2
    have hc1 : regCiiPos p k r n η ≤ 1 := regCiiPos_le_one hk r n hη hη1
    have hqii : q ≤ qpLower C E (regCiiPos p k r n η) :=
      hqle _ (regC0Pos_le_regCiiPos k r n D η) hc1
    have hcpos : 0 < regCiiPos p k r n η := regCiiPos_pos hk hη r n
    have hform : ∀ v : G₀, IsFormOn p (Finset.univ : Finset d.I)
        (fun u : ∀ i : d.I, G i.1 => d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u)) := fun v =>
      MLBogData.isFormOn_sliceUniv (MLBogData.addOnI_phiII hκ _ _ _ _ v) t
    obtain ⟨μt, μt', hμt, hμadd, hμt', hcnt⟩ := hCE n hn1 hnk G₀ d.I (fun i => G i.1) hcard _ hcpos hc1
      (X.filter fun v => μ ∉ Λ v) (X.filter fun v => μ ∉ Λ v) (X.filter fun v => μ ∉ Λ v)
      (X.filter fun v => μ ∉ Λ v)
      (fun v u => d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u))
      (fun v u => - d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u))
      (fun v u => - d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u))
      (fun v u => d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u))
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)
      (fun v _ => hform v) (fun v _ => Rank.isFormOn_neg (hform v)) (fun v _ => Rank.isFormOn_neg (hform v))
      (fun v _ => hform v) (fun _ => Rank.isFormOn_zero _) (fun _ => Rank.isFormOn_zero _)
      (fun _ => Rank.isFormOn_zero _) (fun x a z => by simp) (Rank.isFormOn_zero _) hbsh
    set Yq : Finset G₀ := (X.filter fun v => μ ∉ Λ v).filter fun v => q ≤
      (bias p fun u : ∀ i : d.I, G i.1 => d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u) - μt v u - μt' u).re
      with hYq
    have hYqcard : q * (Fintype.card G₀ : ℝ) ≤ Yq.card := by
      refine (mul_le_mul_of_nonneg_right hqii hNpos.le).trans (hcnt.trans ?_)
      exact_mod_cast Finset.card_le_card (fun x hx => by
        simp only [Finset.mem_filter, hYq] at hx ⊢
        exact ⟨hx.1, hqii.trans hx.2⟩)
    obtain ⟨A, B, Y, hYsub, hAB, hYcard⟩ := exists_AB_class d Yq q hYqcard
    have hTform : ∀ v : G₀, IsFormOn p (Finset.univ : Finset d.I) (fun u : ∀ i : d.I, G i.1 =>
        ∑ u' : Fin 2, d.posT B (ct u') v (MLBogData.pw κ (![z, z'] u') (sliceI d.I t u))) := fun v =>
      MLBogData.isFormOn_sliceUniv (F := fun w => ∑ u' : Fin 2, d.posT B (ct u') v (MLBogData.pw κ (![z, z'] u') w))
        (AddOnI.sum _ _ fun u' _ => (MLBogData.addOnI_posT (d := d) B (ct u') v).pw hκ _) t
    have hGform : IsFormOn p (Finset.univ : Finset d.I) (fun u : ∀ i : d.I, G i.1 =>
        ∑ u' : Fin 2, d.posG A (cg u') (MLBogData.pw κ (![z, z'] u') (sliceI d.I t u))) :=
      MLBogData.isFormOn_sliceUniv (F := fun w => ∑ u' : Fin 2, d.posG A (cg u') (MLBogData.pw κ (![z, z'] u') w))
        (AddOnI.sum _ _ fun u' _ => (MLBogData.addOnI_posG (d := d) A (cg u')).pw hκ _) t
    refine ⟨μ, fun v u => μt v u - ∑ u' : Fin 2, d.posT B (ct u') v (MLBogData.pw κ (![z, z'] u') (sliceI d.I t u)),
      fun u => μt' u - ∑ u' : Fin 2, d.posG A (cg u') (MLBogData.pw κ (![z, z'] u') (sliceI d.I t u)), Y,
      fun v => ?_, ?_, ?_, ?_, hYcard, ?_⟩
    · exact Rank.isFormOn_sub (hμt v) (hTform v)
    · intro x x' u
      simp only [MLBogData.posT_add, hμadd, Finset.sum_add_distrib]
      ring
    · exact Rank.isFormOn_sub hμt' hGform
    · intro v hv
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 (hYsub hv)).1).2
    · intro v hv
      obtain ⟨hA, hB⟩ := hAB v hv
      have hq' := (Finset.mem_filter.1 (hYsub hv)).2
      refine le_of_le_of_eq hq' (congrArg (fun f => (bias p f).re) (funext fun u => ?_))
      simp only [MLBogData.phiII, MLBogData.comb_slice_eq (d := d) μ v t u, hA, hB, Finset.sum_add_distrib]
      ring

end Round

end RestrictedAPInverse.Mil26F
