module

public import RestrictedAPInverse.Mil26F.Phase3IterDefs

/-!
# [Mil26] §7, the regularization iteration: one round

Regularization iteration in `inductivemlbogstep` ([Mil26] L1565-L1567, arXiv:2609.33733v2/multihom2.tex), one round.

`round_out`: if `(ii) ∧ (iii)` fails for the current `Λ`, then

* in the case (ii): `MLBogData.bsh_of_ii` and `biasedsystemmm` (at arity `|I|`, the premise being the strong premise of
  `BiasedConcl`) give forms `μ̃, μ̃'` with `bias(μ·α_v - μ̃_v - μ̃') ≥ q` on at least `q |G₀|` points `v` with `μ ∉ Λ_v`
  (the forms `T, T', T'', Γ` of the failure of (ii) sit inside the hypothesis, so no pigeonhole is needed);
* in the case (iii): `MLBogData.claim_biased_structure_iii` and `biasedsystemmm` give `μ̃, μ̃'` with
  `bias(β_v - μ̃_v - μ̃') ≥ q` on at least `q |G₀|` points `v ∈ X₁`, `β_v = μ·α_v + Γ^t_v + Θ^t_v`; the late pigeonhole on the
  classes `(A_v, B_v)` (at most `(m+1)^{2r}`, `card_subtype_le_pow`) gives a class on which `Γ^t_v = Γ*` is one form and
  `Θ^t_v = Θ*(v, ·)` is additive in `v` (`posG`, `posT`, `posT_add`); the new entries are `θ'_new = μ̃ - Θ*`,
  `γ'_new = μ̃' - Γ*`.

The output has the common shape `(μ, θ'_new, γ'_new, Y)` with `|Y| ≥ q |G₀| / (m+1)^{2r}`, where `q = qpLower C E (regC0 …)`
is the minimum over the cases.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

section Pos

variable {p m r : ℕ}

lemma posSum_add (A : Finset (Fin m)) (cc : Fin r → ZMod p) (f g : Fin m → ZMod p) :
    posSum A cc (fun i => f i + g i) = posSum A cc f + posSum A cc g := by
  unfold posSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · ring
  · simp

end Pos

lemma regCiii_le_one {p : ℕ} [Fact p.Prime] (r n : ℕ) {dd : ℕ} (hdd : 1 ≤ dd) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    regCiii p r n dd η ≤ 1 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hd : (1 : ℝ) ≤ dd := by exact_mod_cast hdd
  unfold regCiii
  have h1 : η ^ (1 + 2 ^ n) ≤ 1 := pow_le_one₀ hη.le hη1
  have h2 : (1 : ℝ) ≤ 8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r) := by
    have := one_le_pow₀ (n := 24 * dd * r) hp
    nlinarith
  have h3 : η ^ (1 + 2 ^ n) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h4 : (η ^ (1 + 2 ^ n) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r))) ^ 4 ≤ 1 :=
    pow_le_one₀ (by positivity) h3
  linarith

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [Fintype G₀] [∀ i, Fintype (G i)] {d : MLBogData p k m r G₀ G}

/-- The part `Σ_l c_l γ_{A[l]}` of the phase, as a function on `G_{[k]}` (only the forms whose coordinate set contains `I`). -/
def posG (d : MLBogData p k m r G₀ G) (A : Finset (Fin m)) (cc : Fin r → ZMod p) (w : ∀ i, G i) : ZMod p :=
  posSum A cc (fun i => if d.I ⊆ d.Jγ i then d.γ i w else 0)

/-- The part `Σ_l e_l θ_{B[l]}(v, ·)` of the phase, as a function on `G_{[k]}`. -/
def posT (d : MLBogData p k m r G₀ G) (B : Finset (Fin m)) (ee : Fin r → ZMod p) (v : G₀) (w : ∀ i, G i) : ZMod p :=
  posSum B ee (fun i => if d.I ⊆ d.Iθ i then d.θ i v w else 0)

lemma addOnI_posG (A : Finset (Fin m)) (cc : Fin r → ZMod p) : AddOnI d.I (d.posG A cc) := by
  refine addOnI_posSum A cc (F := fun i w => if d.I ⊆ d.Jγ i then d.γ i w else 0) fun i => ?_
  by_cases h : d.I ⊆ d.Jγ i
  · simpa only [h, ↓reduceIte] using AddOnI.of_isFormOn h (d.γ_form i)
  · simpa only [h, ↓reduceIte] using (AddOnI.zero (I := d.I))

lemma addOnI_posT (B : Finset (Fin m)) (ee : Fin r → ZMod p) (v : G₀) : AddOnI d.I (d.posT B ee v) := by
  refine addOnI_posSum B ee (F := fun i w => if d.I ⊆ d.Iθ i then d.θ i v w else 0) fun i => ?_
  by_cases h : d.I ⊆ d.Iθ i
  · simpa only [h, ↓reduceIte] using AddOnI.of_isFormOn h (d.θ_form i v)
  · simpa only [h, ↓reduceIte] using (AddOnI.zero (I := d.I))

/-- `Θ*` is additive in `v` (the forms `θ_j` are additive in `x`). -/
lemma posT_add (B : Finset (Fin m)) (ee : Fin r → ZMod p) (v v' : G₀) (w : ∀ i, G i) :
    d.posT B ee (v + v') w = d.posT B ee v w + d.posT B ee v' w := by
  unfold posT
  rw [← posSum_add]
  congr 1
  funext i
  split_ifs
  · exact d.θ_add i v v' w
  · simp

lemma phiPat_eq (μ cc ee : Fin r → ZMod p) (v : G₀) (w : ∀ i, G i) :
    d.phiPat μ cc ee v w = comb (d.α v) μ w + d.posG (d.A v) cc w + d.posT (d.B v) ee v w := rfl

lemma comb_slice_eq (μ : Fin r → ZMod p) (v : G₀) (t : ∀ i, G i) (u : ∀ i : d.I, G i.1) :
    comb (d.α v) μ (sliceI d.I t u) = comb (d.α v) μ (sliceI d.I 0 u) := by
  refine (isFormOn_comb (d := d) v μ).1 _ _ fun i hi => ?_
  simp [sliceI, hi]

end MLBogData

section Round

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Module (ZMod p) G₀]
  [Fintype G₀] [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **One round of the iteration** ([Mil26] L1565-L1567): see the module docstring. The premise
is `hCE : ∀ n, 1 ≤ n → n ≤ k → BiasedConcl p C E n` (Theorem 4 at the arities `1..k`, the induction hypothesis). -/
theorem round_out (d : MLBogData p k m r G₀ G) (hI : d.I.Nonempty) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (D : ℕ) (C E : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hCE : ∀ n, 1 ≤ n → n ≤ k → BiasedConcl p C E n)
    (hfail : ¬ (d.CondII X Λ η ∧ d.CondIII X Λ η D)) :
    ∃ (μ : Fin r → ZMod p) (θn : G₀ → (∀ i : d.I, G i.1) → ZMod p) (γn : (∀ i : d.I, G i.1) → ZMod p)
      (Y : Finset G₀),
      (∀ x, IsFormOn p (Finset.univ : Finset d.I) (θn x)) ∧ (∀ x x' u, θn (x + x') u = θn x u + θn x' u) ∧
      IsFormOn p (Finset.univ : Finset d.I) γn ∧ (∀ v ∈ Y, μ ∉ Λ v) ∧
      qpLower C E (regC0 p k m r d.I.card D η) * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) ≤ Y.card ∧
      ∀ v ∈ Y, qpLower C E (regC0 p k m r d.I.card D η) ≤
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
  set q := qpLower C E (regC0 p k m r n D η) with hq
  have h0 : 0 < regC0 p k m r n D η := regC0_pos hk hη m r n D
  have hqle : ∀ c : ℝ, regC0 p k m r n D η ≤ c → c ≤ 1 → q ≤ qpLower C E c := fun c hc hc1 =>
    qpLower_mono_c hC.le hE.le h0 hc hc1
  have hqpos : 0 < q := qpLower_pos _ _ _
  have hNpos : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have hpow1 : (1 : ℝ) ≤ ((m + 1 : ℝ)) ^ (2 * r) := one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have hqN : q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) ≤ q * (Fintype.card G₀ : ℝ) :=
    div_le_self (by positivity) hpow1
  by_cases h2 : d.CondII X Λ η
  · -- the case (iii) fails
    have h3 : ¬ d.CondIII X Λ η D := fun h => hfail ⟨h2, h⟩
    obtain ⟨dd, hdd1, hddD, μ, cc, ee, t, hbsh⟩ := d.claim_biased_structure_iii hI X Λ η hη D h3
    have hc1 : regCiii p r n dd η ≤ 1 := regCiii_le_one r n hdd1 hη hη1
    have hqiii : q ≤ qpLower C E (regCiii p r n dd η) :=
      hqle _ (regC0_le_regCiii k m r n D hdd1 hddD hη) hc1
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
        (⟨d.B τ, d.B_card τ⟩ : {B : Finset (Fin m) // B.card ≤ r})) = c0 with hY
    have hYcard : q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) ≤ Y.card := by
      have hsum : (∑ τ ∈ Yq, ((({()} : Finset Unit)).card : ℝ)) = Yq.card := by simp
      rw [hsum] at hc0
      have hCpos : (0 : ℝ) < Fintype.card Cl := by exact_mod_cast Fintype.card_pos
      have hm1 : (0 : ℝ) < ((m + 1 : ℝ)) ^ (2 * r) := by positivity
      calc q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) ≤ (Yq.card : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) :=
            div_le_div_of_nonneg_right hYqcard hm1.le
        _ ≤ (Yq.card : ℝ) / (Fintype.card Cl : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hCpos hClcard
        _ = (Yq.card : ℝ) / ((Fintype.card Unit : ℝ) * (Fintype.card Cl : ℝ)) := by simp
        _ ≤ Y.card := hc0
    refine ⟨μ, fun v u => μt v u - d.posT c0.2.1 ee v (sliceI d.I t u),
      fun u => μt' u - d.posG c0.1.1 cc (sliceI d.I t u), Y, fun v => ?_, ?_, ?_, ?_, hYcard, ?_⟩
    · exact Rank.isFormOn_sub (hμt v) (MLBogData.isFormOn_sliceUniv (MLBogData.addOnI_posT _ _ v) t)
    · intro x x' u
      simp only [MLBogData.posT_add, hμadd]
      ring
    · exact Rank.isFormOn_sub hμt' (MLBogData.isFormOn_sliceUniv (MLBogData.addOnI_posG _ _) t)
    · intro v hv
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).1).2
    · intro v hv
      obtain ⟨hv1, -, hcl⟩ := Finset.mem_filter.1 hv
      have hA : d.A v = c0.1.1 := congrArg (fun c : Cl => c.1.1) hcl
      have hB : d.B v = c0.2.1 := congrArg (fun c : Cl => c.2.1) hcl
      have hq' := (Finset.mem_filter.1 hv1).2
      refine le_of_le_of_eq hq' (congrArg (fun f => (bias p f).re) (funext fun u => ?_))
      simp only [MLBogData.phiPat_eq, MLBogData.comb_slice_eq (d := d) μ v t u, hA, hB]
      ring
  · obtain ⟨μ, μ', ν, ν', T, T', T'', Γ, hT, hT', hT'', hΓ, hTadd, hpos, hbsh⟩ := d.bsh_of_ii hI X Λ η hη h2
    have hc1 : min (MLBogData.clsConst p k m r n η) (η ^ 2 ^ n / 2) ≤ 1 := regCii_le_one k m r n hη hη1
    have hform1 : ∀ v : G₀, ∀ w : Fin r → ZMod p,
        IsFormOn p (Finset.univ : Finset d.I) (fun u : ∀ i : d.I, G i.1 => comb (d.α v) w (sliceI d.I 0 u)) :=
      fun v w => isFormOn_restrI (MLBogData.isFormOn_comb v w)
    obtain ⟨μt, μt', hμt, hμadd, hμt', hcnt⟩ := hCE n hn1 hnk G₀ d.I (fun i => G i.1) hcard _ hpos hc1
      (X.filter fun v => μ ∉ Λ v) X X X
      (fun v u => comb (d.α v) μ (sliceI d.I 0 u)) (fun v u => comb (d.α v) μ' (sliceI d.I 0 u))
      (fun v u => comb (d.α v) ν (sliceI d.I 0 u)) (fun v u => comb (d.α v) ν' (sliceI d.I 0 u))
      T' T'' T Γ (fun v _ => hform1 v μ) (fun v _ => hform1 v μ') (fun v _ => hform1 v ν)
      (fun v _ => hform1 v ν') hT' hT'' hT hTadd hΓ hbsh
    have hqii : q ≤ qpLower C E (min (MLBogData.clsConst p k m r n η) (η ^ 2 ^ n / 2)) :=
      hqle _ (regC0_le_regCii k m r n D η) hc1
    refine ⟨μ, μt, μt', ((X.filter fun v => μ ∉ Λ v).filter fun v => q ≤
      (bias p fun u : ∀ i : d.I, G i.1 => comb (d.α v) μ (sliceI d.I 0 u) - μt v u - μt' u).re),
      hμt, hμadd, hμt', fun v hv => (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2, ?_,
      fun v hv => (Finset.mem_filter.1 hv).2⟩
    refine hqN.trans ((mul_le_mul_of_nonneg_right hqii hNpos.le).trans (hcnt.trans ?_))
    exact_mod_cast Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hqii.trans hx.2⟩)

end Round

end RestrictedAPInverse.Mil26F
