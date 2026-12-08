module

public import RestrictedAPInverse.Mil26E.LinSysExtQr

/-!
# [Mil26] §3: `linsystextns-induction`, the counts of bad pairs and triples

Steps of `linsystextns-induction` (arXiv:2609.33733v2/multihom2.tex L1068-L1097):

* `claim-most-pairs-good` with `pair-extension-theta` (L1068-L1087): `pairext_count`, all but
  `(k+1) p^{10r+2s'} (η/u³) |G_0|²` pairs `(x, y)` have the common extension property `PairExt`;
* `triangle-compatibility` (display `triangleQR`, L1088-L1097): `tripvan_count`, all but
  `p^{9r+s'} (η/u²) |G_0|³` triples have the vanishing property `TripVan`.

Deviations from the printed Claim (L1068-L1081), in this formalization:
* the set `Q` is the set of pairs for which (a) `(ρ_x, ρ_y)` is `u`-quasirandom with respect to the variety of the pair and
  (b) for every `d ∉ I` all but `u|G_d|²` pairs of slices are `u`-quasirandom; (a) is the correction for `I = [k]`, where (b) is
  vacuous;
* the bound is relative to `|G_0|²` and has the form `p^{O(r+s')} η / u³` (the printed `p^{16r+4r'} η^{2^{-k-1}} |X'|²` is not
  what the argument gives);
* the Gowers-Cauchy-Schwarz step is `tuple_cs` (one differencing step and Lovett's domination, `ext_hq`), applied for each
  fixed pair of slices.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section Counts

open Classical in
/-- **`linsystextns-induction` (`triangle-compatibility`)**, the count (display `triangleQR`, [Mil26] L1088-L1097): all
but `p^{9r+s'} (η/u²) |G_0|³` triples have the vanishing property, for `u ≤ p^{-Cv(9r+s')}`. -/
theorem tripvan_count (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ Cv : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (A : Type) [AddCommGroup A] [Module (ZMod p) A]
      [Fintype A] (r : ℕ) (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι), I.Nonempty →
      (∀ J ∈ 𝒬, ¬ I ⊆ J) → ∀ (m t : ℕ) (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p),
      m + t = r → ∀ η : ℝ, 0 ≤ η → Unbiased α I lam mu η →
      ∀ (s' : ℕ) (W' : MixedLinearMap p G s'), W'.IsHomogeneous →
      ∀ u : ℝ, 0 < u → u ≤ ((p : ℝ) ^ (Cv * (9 * r + s')))⁻¹ →
      ((univ.filter fun q : A × (A × A) =>
        ¬ TripVan p (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2.1 ∩ α.zeroSetQ 𝒬 q.2.2 ∩
            α.combSet I lam q.1 ∩ α.combSet I lam q.2.1 ∩ α.combSet I lam q.2.2)
          (α.combSet I mu q.1) (α.combSet I mu q.2.1) (α.combSet I mu q.2.2)).card : ℝ) ≤
        (p : ℝ) ^ (9 * r + s') * (η / u ^ 2) * (Fintype.card A : ℝ) ^ 3 := by
  obtain ⟨Cv, hCv⟩ := tripVan_of_good ι
  refine ⟨Cv, ?_⟩
  intro p _ G _ _ _ A _ _ _ r α 𝒬 I hI hmax m t lam mu hmt η hη hunb s' W' hW' u hu0 hthr
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set ρ : Fin t → A → (∀ i, G i) → ZMod p := fun j a x => α.combA I (mu j) a x with hρd
  have hρ : ∀ l a, IsFormOn p I (ρ l a) := fun l a => α.combA_isFormOn I (mu l) a
  have hρa : ∀ l x (a b : A), ρ l (a + b) x = ρ l a x + ρ l b x :=
    fun l x a b => α.combA_additive I (mu l) x a b
  have hcardE : Fintype.card (Fin m ⊕ α.LowIdx 𝒬) = m + α.lowCard 𝒬 := by
    simp [LinSys.lowCard]
  have hlow := α.lowCard_le 𝒬
  set bad : Finset (Fin 3 → A) := univ.filter fun a => ∃ ν : Fin 3 → Fin t → ZMod p, ν ≠ 0 ∧
    ∃ (ε : Fin 3 → Fin m ⊕ α.LowIdx 𝒬 → ZMod p) (δ : Fin s' → ZMod p),
      u ≤ ‖𝔼 x, ep p (tphase ρ (eFam α 𝒬 I lam) W'.comp ν ε δ a x)‖ with hbad
  have hbadc : (bad.card : ℝ) ≤ (p : ℝ) ^ (Fintype.card (Fin 3) * Fintype.card (Fin t) +
      Fintype.card (Fin 3) * Fintype.card (Fin m ⊕ α.LowIdx 𝒬) + Fintype.card (Fin s')) *
      (η / u ^ 2) * Fintype.card (Fin 3 → A) := by
    convert tuple_bad_count (J := Fin 3) hI ρ hρ hρa (eFam α 𝒬 I lam) (eSupp α 𝒬 I m)
      (eFam_isFormOn α 𝒬 I lam) (eFam_additive α 𝒬 I lam) W'.comp W'.supp W'.isFormOn η hη
      (fun ν hν ε => hq_glob hI α 𝒬 hmax lam mu η hunb ν hν ε) u hu0
  have hinj : (univ.filter fun q : A × (A × A) =>
      ¬ TripVan p (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2.1 ∩ α.zeroSetQ 𝒬 q.2.2 ∩
          α.combSet I lam q.1 ∩ α.combSet I lam q.2.1 ∩ α.combSet I lam q.2.2)
        (α.combSet I mu q.1) (α.combSet I mu q.2.1) (α.combSet I mu q.2.2)).card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (fun q => ![q.1, q.2.1, q.2.2]) ?_ ?_
    · intro q hq
      have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
      by_contra hnb
      apply hq'
      have hgood : ∀ ν : Fin 3 → Fin t → ZMod p, ν ≠ 0 →
          ∀ (ε : Fin 3 → Fin m ⊕ α.LowIdx 𝒬 → ZMod p) (δ : Fin s' → ZMod p),
          ‖𝔼 x, ep p (tphase ρ (eFam α 𝒬 I lam) W'.comp ν ε δ ![q.1, q.2.1, q.2.2] x)‖ < u := by
        intro ν hν ε δ
        by_contra hc
        push Not at hc
        exact hnb (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ν, hν, ε, δ, hc⟩))
      have hthr' : u ≤ ((p : ℝ) ^ (Cv * (3 * Fintype.card (Fin t) +
          3 * Fintype.card (Fin m ⊕ α.LowIdx 𝒬) + Fintype.card (Fin s'))))⁻¹ := by
        refine hthr.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (Nat.mul_le_mul_left _ ?_)))
        rw [hcardE, Fintype.card_fin, Fintype.card_fin]
        omega
      have key := hCv p G I hI ρ hρ (eFam α 𝒬 I lam) (eSupp α 𝒬 I m) (eFam_isFormOn α 𝒬 I lam) W'.comp
        W'.supp W'.isFormOn (eSupp_nonempty α 𝒬 hI) hW' ![q.1, q.2.1, q.2.2] u hthr' hgood
      have hD : (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2.1 ∩ α.zeroSetQ 𝒬 q.2.2 ∩
          α.combSet I lam q.1 ∩ α.combSet I lam q.2.1 ∩ α.combSet I lam q.2.2) =
          {x | (∀ f, W'.comp f x = 0) ∧ ∀ k c, eFam α 𝒬 I lam c (![q.1, q.2.1, q.2.2] k) x = 0} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨⟨⟨⟨⟨hW, hL0⟩, hL1⟩, hL2⟩, hB0⟩, hB1⟩, hB2⟩
          refine ⟨hW, fun k => ?_⟩
          fin_cases k
          · exact (eFam_zero_iff α 𝒬 I lam q.1 x).2 ⟨hB0, hL0⟩
          · exact (eFam_zero_iff α 𝒬 I lam q.2.1 x).2 ⟨hB1, hL1⟩
          · exact (eFam_zero_iff α 𝒬 I lam q.2.2 x).2 ⟨hB2, hL2⟩
        · rintro ⟨hW, hk⟩
          have h0 := (eFam_zero_iff α 𝒬 I lam q.1 x).1 (hk 0)
          have h1 := (eFam_zero_iff α 𝒬 I lam q.2.1 x).1 (hk 1)
          have h2 := (eFam_zero_iff α 𝒬 I lam q.2.2 x).1 (hk 2)
          exact ⟨⟨⟨⟨⟨⟨hW, h0.2⟩, h1.2⟩, h2.2⟩, h0.1⟩, h1.1⟩, h2.1⟩
      rw [hD]
      exact key
    · intro q _ q' _ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      exact Prod.ext h0 (Prod.ext h1 h2)
  have hcardA : (Fintype.card (Fin 3 → A) : ℝ) = (Fintype.card A : ℝ) ^ 3 := by simp
  have hexp : Fintype.card (Fin 3) * Fintype.card (Fin t) +
      Fintype.card (Fin 3) * Fintype.card (Fin m ⊕ α.LowIdx 𝒬) + Fintype.card (Fin s') ≤ 9 * r + s' := by
    rw [hcardE]
    simp only [Fintype.card_fin]
    omega
  have hq0 : 0 ≤ η / u ^ 2 := by positivity
  calc ((univ.filter fun q : A × (A × A) =>
        ¬ TripVan p (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2.1 ∩ α.zeroSetQ 𝒬 q.2.2 ∩
            α.combSet I lam q.1 ∩ α.combSet I lam q.2.1 ∩ α.combSet I lam q.2.2)
          (α.combSet I mu q.1) (α.combSet I mu q.2.1) (α.combSet I mu q.2.2)).card : ℝ)
      ≤ bad.card := by exact_mod_cast hinj
    _ ≤ _ := hbadc
    _ ≤ (p : ℝ) ^ (9 * r + s') * (η / u ^ 2) * (Fintype.card A : ℝ) ^ 3 := by
        rw [hcardA]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hq0) (by positivity)
        exact pow_le_pow_right₀ hp1 hexp

open Classical in
/-- **`linsystextns-induction` (`claim-most-pairs-good`)** with `pair-extension-theta` ([Mil26] L1068-L1087): all but
`(k+1) p^{10r+2s'} (η/u³) |G_0|²` pairs `(x, y)` have a common extension `θ_{x,y}`, for `u ≤ p^{-Cs(6r+s'+1)}`. -/
theorem pairext_count (k : ℕ) (hk : 0 < k) (huniv : SimExtUnivStmt k) :
    ∃ Cs : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (A : Type) [AddCommGroup A] [Module (ZMod p) A]
      [Fintype A] (r : ℕ) (α : LinSys p A G r) (𝒬 : Finset (Finset (Fin k))) (I : Finset (Fin k)),
      I.Nonempty → (∀ J ∈ 𝒬, ¬ I ⊆ J) →
      ∀ (m t : ℕ) (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p),
      m + t = r → ∀ η : ℝ, 0 ≤ η → Unbiased α I lam mu η →
      ∀ (s' : ℕ) (W' : MixedLinearMap p G s'), W'.IsHomogeneous →
      ∀ u : ℝ, 0 < u → u ≤ ((p : ℝ) ^ (Cs * (6 * r + s' + 1)))⁻¹ →
      ((univ.filter fun q : A × A =>
        ¬ PairExt p (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2 ∩
            α.combSet I lam q.1 ∩ α.combSet I lam q.2)
          (α.combSet I mu q.1) (α.combSet I mu q.2)).card : ℝ) ≤
        ((k : ℝ) + 1) * (p : ℝ) ^ (10 * r + 2 * s') * (η / u ^ 3) * (Fintype.card A : ℝ) ^ 2 := by
  obtain ⟨Cs, hCs⟩ := pairExt_of_qr k hk huniv
  refine ⟨Cs, ?_⟩
  intro p _ G _ _ _ A _ _ _ r α 𝒬 I hI hmax m t lam mu hmt η hη hunb s' W' hW' u hu0 hthr
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hu1 : u ≤ 1 := hthr.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
  set NA : ℝ := (Fintype.card A : ℝ) with hNA
  set ρ : Fin t → A → (∀ i, G i) → ZMod p := fun j a x => α.combA I (mu j) a x with hρd
  have hρ : ∀ l a, IsFormOn p I (ρ l a) := fun l a => α.combA_isFormOn I (mu l) a
  have hρa : ∀ l x (a b : A), ρ l (a + b) x = ρ l a x + ρ l b x :=
    fun l x a b => α.combA_additive I (mu l) x a b
  have hcardE : Fintype.card (Fin m ⊕ α.LowIdx 𝒬) = m + α.lowCard 𝒬 := by
    simp [LinSys.lowCard]
  have hlow := α.lowCard_le 𝒬
  have hcardA : (Fintype.card (Fin 2 → A) : ℝ) = NA ^ 2 := by simp [hNA]
  set P : ℝ := (p : ℝ) ^ (10 * r + 2 * s') with hP
  have hP0 : 0 < P := by positivity
  -- the pairs that are not globally quasirandom
  set badG : Finset (Fin 2 → A) := univ.filter fun a => ∃ ν : Fin 2 → Fin t → ZMod p, ν ≠ 0 ∧
    ∃ (ε : Fin 2 → Fin m ⊕ α.LowIdx 𝒬 → ZMod p) (δ : Fin s' → ZMod p),
      u ≤ ‖𝔼 x, ep p (tphase ρ (eFam α 𝒬 I lam) W'.comp ν ε δ a x)‖ with hbadG
  have hG : (badG.card : ℝ) ≤ P * (η / u ^ 2) * NA ^ 2 := by
    have h : (badG.card : ℝ) ≤ (p : ℝ) ^ (Fintype.card (Fin 2) * Fintype.card (Fin t) +
        Fintype.card (Fin 2) * Fintype.card (Fin m ⊕ α.LowIdx 𝒬) + Fintype.card (Fin s')) *
        (η / u ^ 2) * Fintype.card (Fin 2 → A) := by
      convert tuple_bad_count (J := Fin 2) hI ρ hρ hρa (eFam α 𝒬 I lam) (eSupp α 𝒬 I m)
        (eFam_isFormOn α 𝒬 I lam) (eFam_additive α 𝒬 I lam) W'.comp W'.supp W'.isFormOn η hη
        (fun ν hν ε => hq_glob hI α 𝒬 hmax lam mu η hunb ν hν ε) u hu0
    refine h.trans ?_
    rw [hcardA]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    refine pow_le_pow_right₀ hp1 ?_
    rw [hcardE]
    simp only [Fintype.card_fin]
    omega
  -- the pairs that are bad for a pair of slices
  set badS : ∀ d : Fin k, G d × G d → Finset (Fin 2 → A) := fun d zz => univ.filter fun a =>
    ∃ ν : Fin 2 → Fin t → ZMod p, ν ≠ 0 ∧
    ∃ (ε : Fin 2 → (Fin m ⊕ α.LowIdx 𝒬) × Fin 2 → ZMod p) (δ : Fin s' × Fin 2 → ZMod p),
      u ≤ ‖𝔼 x, ep p (tphase ρ
        (fun (ci : (Fin m ⊕ α.LowIdx 𝒬) × Fin 2) a x => eFam α 𝒬 I lam ci.1 a (slicePt d (![zz.1, zz.2] ci.2) x))
        (fun (fi : Fin s' × Fin 2) x => W'.comp fi.1 (slicePt d (![zz.1, zz.2] fi.2) x)) ν ε δ a x)‖
    with hbadS
  have hS : ∀ d, d ∉ I → ∀ zz : G d × G d, ((badS d zz).card : ℝ) ≤ P * (η / u ^ 2) * NA ^ 2 := by
    intro d hd zz
    have h : ((badS d zz).card : ℝ) ≤ (p : ℝ) ^ (Fintype.card (Fin 2) * Fintype.card (Fin t) +
        Fintype.card (Fin 2) * Fintype.card ((Fin m ⊕ α.LowIdx 𝒬) × Fin 2) +
        Fintype.card (Fin s' × Fin 2)) * (η / u ^ 2) * Fintype.card (Fin 2 → A) := by
      convert tuple_bad_count (J := Fin 2) hI ρ hρ hρa
        (fun (ci : (Fin m ⊕ α.LowIdx 𝒬) × Fin 2) a x =>
          eFam α 𝒬 I lam ci.1 a (slicePt d (![zz.1, zz.2] ci.2) x))
        (fun ci => eSupp α 𝒬 I m ci.1 \ {d})
        (fun ci a => isFormOn_slicePt (eFam_isFormOn α 𝒬 I lam ci.1 a) d _)
        (fun ci x a b => eFam_additive α 𝒬 I lam ci.1 _ a b)
        (fun (fi : Fin s' × Fin 2) x => W'.comp fi.1 (slicePt d (![zz.1, zz.2] fi.2) x))
        (fun fi => W'.supp fi.1 \ {d}) (fun fi => isFormOn_slicePt (W'.isFormOn fi.1) d _) η hη
        (fun ν hν ε => hq_slice hI α 𝒬 hmax lam mu η hunb hd ![zz.1, zz.2] ν hν ε) u hu0
    refine h.trans ?_
    rw [hcardA]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    refine pow_le_pow_right₀ hp1 ?_
    rw [Fintype.card_prod, Fintype.card_prod, hcardE]
    simp only [Fintype.card_fin]
    omega
  set badD : Fin k → Finset (Fin 2 → A) := fun d => univ.filter fun a =>
    u * (Fintype.card (G d) : ℝ) ^ 2 < ((univ.filter fun zz : G d × G d => a ∈ badS d zz).card : ℝ)
    with hbadD
  have hD : ∀ d, d ∉ I → ((badD d).card : ℝ) ≤ P * (η / u ^ 3) * NA ^ 2 := by
    intro d hd
    have hGd : (0 : ℝ) < Fintype.card (G d) := by exact_mod_cast Fintype.card_pos
    have hM : ((univ.filter fun q : (Fin 2 → A) × (G d × G d) => q.1 ∈ badS d q.2).card : ℝ) ≤
        (Fintype.card (G d) : ℝ) ^ 2 * (P * (η / u ^ 2) * NA ^ 2) := by
      rw [fiber_sum_snd (fun q : (Fin 2 → A) × (G d × G d) => q.1 ∈ badS d q.2)]
      calc ∑ zz : G d × G d, ((univ.filter fun a : Fin 2 → A => a ∈ badS d zz).card : ℝ)
          ≤ ∑ _zz : G d × G d, P * (η / u ^ 2) * NA ^ 2 := by
            refine Finset.sum_le_sum fun zz _ => ?_
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            exact hS d hd zz
        _ = (Fintype.card (G d) : ℝ) ^ 2 * (P * (η / u ^ 2) * NA ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
            push_cast
            ring
    have h := fiber_markov (fun q : (Fin 2 → A) × (G d × G d) => q.1 ∈ badS d q.2) _
      (u * (Fintype.card (G d) : ℝ) ^ 2) (by positivity) hM
    refine h.trans (le_of_eq ?_)
    field_simp
  -- all bad pairs
  set Bad : Finset (Fin 2 → A) := badG ∪ (univ.filter fun d : Fin k => d ∉ I).biUnion badD with hBad
  have hBadc : (Bad.card : ℝ) ≤ ((k : ℝ) + 1) * P * (η / u ^ 3) * NA ^ 2 := by
    have h1 : (Bad.card : ℝ) ≤ badG.card + ∑ d ∈ univ.filter fun d : Fin k => d ∉ I, ((badD d).card : ℝ) := by
      have := (Finset.card_union_le badG ((univ.filter fun d : Fin k => d ∉ I).biUnion badD)).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)
      exact_mod_cast this
    have h2 : ∑ d ∈ univ.filter fun d : Fin k => d ∉ I, ((badD d).card : ℝ) ≤
        (k : ℝ) * (P * (η / u ^ 3) * NA ^ 2) := by
      calc ∑ d ∈ univ.filter fun d : Fin k => d ∉ I, ((badD d).card : ℝ)
          ≤ ∑ _d ∈ univ.filter fun d : Fin k => d ∉ I, P * (η / u ^ 3) * NA ^ 2 :=
            Finset.sum_le_sum fun d hd => hD d (Finset.mem_filter.1 hd).2
        _ = ((univ.filter fun d : Fin k => d ∉ I).card : ℝ) * (P * (η / u ^ 3) * NA ^ 2) := by simp
        _ ≤ (k : ℝ) * (P * (η / u ^ 3) * NA ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (univ.filter fun d : Fin k => d ∉ I).card ≤ k := by
              simpa using Finset.card_le_univ (univ.filter fun d : Fin k => d ∉ I)
            exact_mod_cast this
    have h3 : η / u ^ 2 ≤ η / u ^ 3 := by
      refine div_le_div_of_nonneg_left hη (by positivity) ?_
      have : u ^ 3 = u ^ 2 * u := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hu1
    have h4 : P * (η / u ^ 2) * NA ^ 2 ≤ P * (η / u ^ 3) * NA ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hP0.le) (by positivity)
    have e : ((k : ℝ) + 1) * P * (η / u ^ 3) * NA ^ 2 =
        P * (η / u ^ 3) * NA ^ 2 + (k : ℝ) * (P * (η / u ^ 3) * NA ^ 2) := by ring
    rw [e]
    linarith
  have hinj : (univ.filter fun q : A × A =>
      ¬ PairExt p (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2 ∩
          α.combSet I lam q.1 ∩ α.combSet I lam q.2)
        (α.combSet I mu q.1) (α.combSet I mu q.2)).card ≤ Bad.card := by
    refine Finset.card_le_card_of_injOn (fun q => ![q.1, q.2]) ?_ ?_
    · intro q hq
      have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
      by_contra hnb
      apply hq'
      have hnb' : (![q.1, q.2] : Fin 2 → A) ∉ Bad := fun h => hnb (Finset.mem_coe.2 h)
      rw [hBad, Finset.mem_union, not_or] at hnb'
      obtain ⟨hnG, hnD⟩ := hnb'
      have hgood : ∀ ν : Fin 2 → Fin t → ZMod p, ν ≠ 0 →
          ∀ (ε : Fin 2 → Fin m ⊕ α.LowIdx 𝒬 → ZMod p) (δ : Fin s' → ZMod p),
          ‖𝔼 x, ep p (tphase ρ (eFam α 𝒬 I lam) W'.comp ν ε δ ![q.1, q.2] x)‖ < u := by
        intro ν hν ε δ
        by_contra hc
        push Not at hc
        exact hnG (Finset.mem_filter.2 ⟨Finset.mem_univ _, ν, hν, ε, δ, hc⟩)
      have hglob := qrmap_pairVar ρ (eFam α 𝒬 I lam) (eSupp α 𝒬 I m) (eFam_isFormOn α 𝒬 I lam) W'.comp
        W'.supp W'.isFormOn ![q.1, q.2] u hgood
      have hsl : ∀ d, d ∉ I → ((univ.filter fun zz : G d × G d => ¬ IsQuasirandomMapWrt p u
          (Fin.append (fun l => ρ l ((![q.1, q.2] : Fin 2 → A) 0)) (fun l => ρ l ((![q.1, q.2] : Fin 2 → A) 1)) :
            Fin (t + t) → (∀ i, G i) → ZMod p)
          (pairMap (pairVar (eFam α 𝒬 I lam) (eSupp α 𝒬 I m) (eFam_isFormOn α 𝒬 I lam) W'.comp
            W'.supp W'.isFormOn ![q.1, q.2]) d zz.1 zz.2)).card : ℝ) ≤
          u * (Fintype.card (G d) : ℝ) ^ 2 := by
        intro d hd
        have hnd : (![q.1, q.2] : Fin 2 → A) ∉ badD d := fun h =>
          hnD (Finset.mem_biUnion.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, h⟩)
        have hle : ((univ.filter fun zz : G d × G d => (![q.1, q.2] : Fin 2 → A) ∈ badS d zz).card : ℝ) ≤
            u * (Fintype.card (G d) : ℝ) ^ 2 := by
          by_contra hc
          push Not at hc
          exact hnd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
        refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hle
        intro zz hzz
        have hzz' := (Finset.mem_filter.1 hzz).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra hns
        apply hzz'
        refine qrmap_pairVar_slice ρ (eFam α 𝒬 I lam) (eSupp α 𝒬 I m) (eFam_isFormOn α 𝒬 I lam) W'.comp
          W'.supp W'.isFormOn ![q.1, q.2] u d ![zz.1, zz.2] ?_
        intro ν hν ε δ
        by_contra hc
        push Not at hc
        exact hns (Finset.mem_filter.2 ⟨Finset.mem_univ _, ν, hν, ε, δ, hc⟩)
      have hthr' : u ≤ ((p : ℝ) ^ (Cs * (Fintype.card (Fin s' ⊕ (Fin 2 × (Fin m ⊕ α.LowIdx 𝒬))) +
          t + t + 1)))⁻¹ := by
        refine hthr.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (Nat.mul_le_mul_left _ ?_)))
        rw [Fintype.card_sum, Fintype.card_prod, hcardE]
        simp only [Fintype.card_fin]
        omega
      have key := hCs p G I t ρ hρ (eFam α 𝒬 I lam) (eSupp α 𝒬 I m) (eFam_isFormOn α 𝒬 I lam) W'.comp
        W'.supp W'.isFormOn (eSupp_nonempty α 𝒬 hI) hW' ![q.1, q.2] u hu0 hthr' hglob hsl
      have hDs : (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2 ∩
          α.combSet I lam q.1 ∩ α.combSet I lam q.2) =
          {x | (∀ f, W'.comp f x = 0) ∧ ∀ j c, eFam α 𝒬 I lam c ((![q.1, q.2] : Fin 2 → A) j) x = 0} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨⟨⟨hW, hL0⟩, hL1⟩, hB0⟩, hB1⟩
          refine ⟨hW, fun j => ?_⟩
          fin_cases j
          · exact (eFam_zero_iff α 𝒬 I lam q.1 x).2 ⟨hB0, hL0⟩
          · exact (eFam_zero_iff α 𝒬 I lam q.2 x).2 ⟨hB1, hL1⟩
        · rintro ⟨hW, hk⟩
          have h0 := (eFam_zero_iff α 𝒬 I lam q.1 x).1 (hk 0)
          have h1 := (eFam_zero_iff α 𝒬 I lam q.2 x).1 (hk 1)
          exact ⟨⟨⟨⟨hW, h0.2⟩, h1.2⟩, h0.1⟩, h1.1⟩
      rw [hDs]
      exact key
    · intro q _ q' _ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact Prod.ext h0 h1
  calc ((univ.filter fun q : A × A =>
        ¬ PairExt p (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2 ∩
            α.combSet I lam q.1 ∩ α.combSet I lam q.2)
          (α.combSet I mu q.1) (α.combSet I mu q.2)).card : ℝ)
      ≤ Bad.card := by exact_mod_cast hinj
    _ ≤ _ := hBadc

end Counts

end RestrictedAPInverse.Mil26E
