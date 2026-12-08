module

public import RestrictedAPInverse.Mil26E.LinSysVanishPair

/-!
# [Mil26] §3: the inductive step of `lin-sys-vanishing`

Source passages (arXiv:2609.33733v2/multihom2.tex L1001-L1021):

* `lin-sys-vanishing`, down-set induction (L1001-L1007): `VClaim`, the claim for a down-set `𝒬` of coordinate sets (the
  components of `α` whose coordinate set lies in `𝒬` form `V^𝒬_a`, the printed `V'_a`, `V''_a`), after `n` steps: an index set `J`
  with `|J| = 2^n` (the printed `ℓ`), a variety `Z = γ.zeroSet` independent of `G_0`, and, for every `(W, φ)`, a set `𝒯` of
  `c'|G_0|^ℓ` tuples such that `φ = 0` on `W ∩ Z ∩ ⋂_j V^𝒬_{τ_j}` for `τ ∈ 𝒯`;
* `lin-sys-vanishing`, `apply-restriction-and-vanishing` (L1014-L1019) and
  `remove-biased-part` (L1020-L1021): `vclaim_step`, the passage from `𝒬 ∪ {I}` to `𝒬` (`I` a new
  coordinate set no member of `𝒬` contains): the maximal independent combinations `σ_i` of large bias
  (`sys_split`), the `G_0`-independent variety `Z_σ` inside `⋂_a {σ_i(a, ·) = 0}` (`coordinate_free_sys`, via `cf_uniform`),
  the pairs of tuples (`pair_count`), the quasirandomness of the `2ℓ`-tuples of `ρ`'s with respect to the intersection variety
  (`tuple_bad_count`, `dom_A`) and `vanishingmmmaps` (`pair_vanish`).

Deviations from the printed proof (points the source does not prove):
* the split is by the bias of the combination, not by quasirandomness with respect to the forms of `W ∩ Z` (so it does not
  depend on `W`, `φ`; see `sys_split`);
* the quasirandomness of the tuples is proved (`tuple_cs`), with the thresholds `η = u⁴`, `u = c'²/(2 p^{(C+1)N})`: the
  `η^{1/4}`-quasirandomness of the source is `u`-quasirandomness, and the number of bad pairs is `≤ p^N u² |G_0|^{2ℓ}`.
  The new density is `c'²/2` (the printed `½ c'²` pairs).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

open Classical in
/-- The claim of the downward induction ([Mil26] L1001-L1007) for the part `V^𝒬` of the system, after `n` steps. -/
def VClaim {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Fintype A] {ι : Type} [DecidableEq ι] [Fintype ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    {r : ℕ} (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (s : ℕ) (c cp : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s' : ℕ) (γ : MixedLinearMap p G s'),
    Fintype.card J = 2 ^ n ∧ γ.IsHomogeneous ∧ (s' : ℝ) ≤ B ∧
    ∀ (W : MixedLinearMap p G s), W.IsHomogeneous → ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (φ : (∀ i, G i) → H), IsMultilinearOn W.zeroSet φ →
      c * (Fintype.card A : ℝ) ≤
        ((Finset.univ.filter fun a : A => ∀ x ∈ W.zeroSet, x ∈ α.zeroSet a → φ x = 0).card : ℝ) →
      ∃ 𝒯 : Finset (J → A), cp * (Fintype.card (J → A) : ℝ) ≤ 𝒯.card ∧
        ∀ τ ∈ 𝒯, ∀ x ∈ W.zeroSet, x ∈ γ.zeroSet → (∀ j, x ∈ α.zeroSetQ 𝒬 (τ j)) → φ x = 0

/-- **`lin-sys-vanishing`, down-set induction, inductive step** (with `apply-restriction-and-vanishing`,
`remove-biased-part`): from the claim for `𝒬 ∪ {I}` to the claim for `𝒬`, where `I ∉ 𝒬` is a nonempty coordinate set that no
member of `𝒬` contains. The new number of tuples is `2^{n+1}`, the new density `cp²/2` and the new codimension bound
`B + r C (log (2/η))^A` with `η = u⁴`, `u = cp²/(2 p^{(Cv+1)(4·2^n r + s + ⌈B⌉)})`. The constants `Cv, Ccf, Acf` depend on `ι`
only and precede `p` and the spaces. -/
theorem vclaim_step (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ (Cv : ℕ) (Ccf Acf : ℝ), 0 < Ccf ∧ 0 < Acf ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ)
      (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι), I.Nonempty → I ∉ 𝒬 →
      (∀ J ∈ 𝒬, ¬ I ⊆ J) → ∀ (s : ℕ) (c cp : ℝ) (n : ℕ) (B : ℝ), 0 < cp → cp ≤ 1 → 0 ≤ B →
      VClaim α (insert I 𝒬) s c cp n B →
      VClaim α 𝒬 s c (cp ^ 2 / 2) (n + 1)
        (B + r * (Ccf * Real.log (2 / (cp ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * (4 * 2 ^ n * r + s + ⌈B⌉₊)))) ^ 4) ^ Acf)) := by
  obtain ⟨Cv, hCv⟩ := pair_vanish ι
  obtain ⟨Ccf, Acf, hCcf, hAcf, hcf⟩ := cf_uniform ι
  refine ⟨Cv, Ccf, Acf, hCcf, hAcf, ?_⟩
  intro p _ G _ _ _ A _ _ _ r α 𝒬 I hI hIQ hmax s c cp n B hcp hcp1 hB hclaim
  classical
  obtain ⟨J, _, _, s', γ, hJ, hγh, hs', hcl⟩ := hclaim
  set Nb : ℕ := ⌈B⌉₊ with hNb
  set N : ℕ := 4 * 2 ^ n * r + s + Nb with hN
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set u : ℝ := cp ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * N)) with hu
  have hpow1 : (1 : ℝ) ≤ (p : ℝ) ^ ((Cv + 1) * N) := one_le_pow₀ hp1.le
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [hu, div_le_iff₀ (by positivity)]
    nlinarith
  set η : ℝ := u ^ 4 with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := by
    have : u ^ 4 ≤ 1 / 2 := by
      have : u ^ 4 ≤ u := by
        have h1 : u ^ 3 ≤ 1 := pow_le_one₀ hu0.le (by linarith)
        nlinarith [pow_pos hu0 3]
      linarith
    exact this
  have hLog : 0 ≤ Real.log (2 / η) :=
    Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have hbd : 0 ≤ Ccf * Real.log (2 / η) ^ Acf := mul_nonneg hCcf.le (Real.rpow_nonneg hLog _)
  obtain ⟨m, t, lam, mu, hmt, hbiased, hzero, hunb⟩ := sys_split α I η
  have hcfi : ∀ i : Fin m, ∃ (ri : ℕ) (ζ : MixedLinearMap p G ri),
      (ri : ℝ) ≤ Ccf * Real.log (2 / η) ^ Acf ∧ ζ.IsHomogeneous ∧ (∀ t, ζ.supp t ⊆ I) ∧
        ∀ x ∈ ζ.zeroSet, ∀ a, α.combA I (lam i) a x = 0 := fun i =>
    hcf p G A I (α.combA I (lam i)) (fun a => α.combA_isFormOn I (lam i) a)
      (fun x a b => α.combA_additive I (lam i) x a b) η hη0 hη2 (hbiased i)
  choose ri ζ hri hζh hζs hζz using hcfi
  let κσ := Σ i : Fin m, Fin (ri i)
  let γσ : MixedLinearMap p G (Fintype.card κσ) := Extension.mlmOfFam (κ := κσ)
    (fun k => (ζ k.1).supp k.2) (fun k => (ζ k.1).comp k.2) (fun k => (ζ k.1).isFormOn k.2)
  have hγσh : γσ.IsHomogeneous := fun j => hζh _ _
  have hγσz : ∀ x, x ∈ γσ.zeroSet → ∀ i a, α.combA I (lam i) a x = 0 := by
    intro x hx i a
    refine hζz i x (fun t => ?_) a
    have := (Extension.mem_zeroSet_mlmOfFam (supp := fun k : κσ => (ζ k.1).supp k.2)
      (comp := fun k : κσ => (ζ k.1).comp k.2) (h := fun k => (ζ k.1).isFormOn k.2)).1 hx ⟨i, t⟩
    exact this
  have hcardσ : (Fintype.card κσ : ℝ) ≤ r * (Ccf * Real.log (2 / η) ^ Acf) := by
    have h1 : Fintype.card κσ = ∑ i : Fin m, ri i := by simp [κσ, Fintype.card_sigma]
    rw [h1]
    push_cast
    calc ∑ i : Fin m, (ri i : ℝ) ≤ ∑ _i : Fin m, Ccf * Real.log (2 / η) ^ Acf :=
          Finset.sum_le_sum fun i _ => hri i
      _ = m * (Ccf * Real.log (2 / η) ^ Acf) := by simp
      _ ≤ r * (Ccf * Real.log (2 / η) ^ Acf) := by
          refine mul_le_mul_of_nonneg_right ?_ hbd
          exact_mod_cast (by omega : m ≤ r)
  have hη' : η = (cp ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * (4 * 2 ^ n * r + s + ⌈B⌉₊)))) ^ 4 := rfl
  refine ⟨J ⊕ J, inferInstance, inferInstance, s' + Fintype.card κσ, γ.append γσ, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, hJ]; ring
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [MixedLinearMap.append] using hγh j
    · simpa [MixedLinearMap.append] using hγσh j
  · push_cast
    linarith
  · intro W hW H _ _ φ hφ hhyp
    obtain ⟨𝒯, h𝒯c, h𝒯⟩ := hcl W hW H φ hφ hhyp
    -- the families of the tuple estimate
    let ρ : Fin t → A → (∀ i, G i) → ZMod p := fun j a x => α.combA I (mu j) a x
    let E := Fin m ⊕ {j : Fin r // α.supp j ∈ 𝒬}
    let e : E → A → (∀ i, G i) → ZMod p :=
      Sum.elim (fun i a x => α.combA I (lam i) a x) (fun j a x => α.comp j.1 a x)
    let Te : E → Finset ι := Sum.elim (fun _ => I) (fun j => α.supp j.1)
    let F := Fin s ⊕ Fin s'
    let h : F → (∀ i, G i) → ZMod p := Sum.elim (fun l x => W.comp l x) (fun l x => γ.comp l x)
    let Th : F → Finset ι := Sum.elim (fun l => W.supp l) (fun l => γ.supp l)
    have hρ : ∀ t a, IsFormOn p I (ρ t a) := fun t a => α.combA_isFormOn I (mu t) a
    have hρa : ∀ t x (a b : A), ρ t (a + b) x = ρ t a x + ρ t b x :=
      fun t x a b => α.combA_additive I (mu t) x a b
    have he : ∀ c a, IsFormOn p (Te c) (e c a) := by
      rintro (i | j) a
      · exact α.combA_isFormOn I (lam i) a
      · exact α.isFormOn j.1 a
    have hea : ∀ c x (a b : A), e c (a + b) x = e c a x + e c b x := by
      rintro (i | j) x a b
      · exact α.combA_additive I (lam i) x a b
      · exact α.additive j.1 x a b
    have hh : ∀ f, IsFormOn p (Th f) (h f) := by
      rintro (l | l)
      · exact W.isFormOn l
      · exact γ.isFormOn l
    have hq : ∀ ν : Fin t → ZMod p, ν ≠ 0 → ∀ ε : E → ZMod p,
        ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (∑ t, ν t * ρ t a x + ∑ c, ε c * e c a x)‖ < η := by
      intro ν hν ε
      have hf : ∀ a, IsFormOn p I (fun x => ∑ i, ε (Sum.inl i) * α.combA I (lam i) a x +
          ∑ j, ν j * α.combA I (mu j) a x) := fun a =>
        isFormOn_add (isFormOn_sum _ _ fun i _ => isFormOn_const_mul (α.combA_isFormOn I (lam i) a) _)
          (isFormOn_sum _ _ fun j _ => isFormOn_const_mul (α.combA_isFormOn I (mu j) a) _)
      have key := dom_A hI (fun a x => ∑ i, ε (Sum.inl i) * α.combA I (lam i) a x +
          ∑ j, ν j * α.combA I (mu j) a x) hf (C := {j : Fin r // α.supp j ∈ 𝒬})
        (fun j => α.supp j.1) (fun j hj => hmax _ j.2 hj) (fun j a x => α.comp j.1 a x)
        (fun j a => α.isFormOn j.1 a) (fun j => ε (Sum.inr j))
      have e1 : ∀ a x, (∑ t, ν t * ρ t a x + ∑ c, ε c * e c a x) =
          (∑ i, ε (Sum.inl i) * α.combA I (lam i) a x + ∑ j, ν j * α.combA I (mu j) a x) +
            ∑ j : {j : Fin r // α.supp j ∈ 𝒬}, ε (Sum.inr j) * α.comp j.1 a x := by
        intro a x
        have hs := Fintype.sum_sum_type (fun c : E => ε c * e c a x)
        simp only [e, Sum.elim_inl, Sum.elim_inr] at hs
        simp only [ρ]
        rw [hs]
        ring
      simp only [e1]
      exact lt_of_le_of_lt key (hunb (fun i => ε (Sum.inl i)) ν hν)
    -- counting the parameter pairs
    have hcardE : Fintype.card E = m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬} := by
      simp [E, Fintype.card_sum]
    have hcardQ : Fintype.card {j : Fin r // α.supp j ∈ 𝒬} ≤ r := by
      simpa using Fintype.card_subtype_le (fun j : Fin r => α.supp j ∈ 𝒬)
    have hcardF : Fintype.card F = s + s' := by simp [F, Fintype.card_sum]
    have hs'N : s' ≤ Nb := by
      have : (s' : ℝ) ≤ (Nb : ℝ) := hs'.trans (Nat.le_ceil B)
      exact_mod_cast this
    have hJ2 : Fintype.card (J ⊕ J) = 2 * 2 ^ n := by rw [Fintype.card_sum, hJ]; ring
    have hNcoef : Fintype.card (J ⊕ J) * Fintype.card (Fin t) + Fintype.card (J ⊕ J) * Fintype.card E +
        Fintype.card F ≤ N := by
      rw [hJ2, hcardE, hcardF, Fintype.card_fin]
      have h1 : 2 * 2 ^ n * t + 2 * 2 ^ n * (m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬}) ≤ 4 * 2 ^ n * r := by
        have : 2 * 2 ^ n * t + 2 * 2 ^ n * (m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬}) =
            2 * 2 ^ n * (t + m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬}) := by ring
        rw [this]
        calc 2 * 2 ^ n * (t + m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬}) ≤ 2 * 2 ^ n * (r + r) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 4 * 2 ^ n * r := by ring
      omega
    have hbad := tuple_bad_count (J := J ⊕ J) hI ρ hρ hρa e Te he hea h Th hh η hη0.le hq u hu0
    have hnum : (p : ℝ) ^ (Fintype.card (J ⊕ J) * Fintype.card (Fin t) + Fintype.card (J ⊕ J) * Fintype.card E +
        Fintype.card F) * (η / u ^ 2) ≤ cp ^ 2 / 2 := by
      have hηu : η / u ^ 2 = u ^ 2 := by
        rw [hη]; field_simp
      rw [hηu]
      have h1 : (p : ℝ) ^ (Fintype.card (J ⊕ J) * Fintype.card (Fin t) + Fintype.card (J ⊕ J) * Fintype.card E +
          Fintype.card F) ≤ (p : ℝ) ^ N := pow_le_pow_right₀ hp1.le hNcoef
      have h2 : (p : ℝ) ^ N * u ≤ cp ^ 2 / 2 := by
        have hle : (p : ℝ) ^ N ≤ (p : ℝ) ^ ((Cv + 1) * N) :=
          pow_le_pow_right₀ hp1.le (by nlinarith)
        calc (p : ℝ) ^ N * u ≤ (p : ℝ) ^ ((Cv + 1) * N) * u := mul_le_mul_of_nonneg_right hle hu0.le
          _ = cp ^ 2 / 2 := by
              rw [hu]; field_simp
      have hu2 : u ^ 2 ≤ u := by nlinarith
      calc (p : ℝ) ^ (Fintype.card (J ⊕ J) * Fintype.card (Fin t) + Fintype.card (J ⊕ J) * Fintype.card E +
            Fintype.card F) * u ^ 2 ≤ (p : ℝ) ^ N * u ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (p : ℝ) ^ N * u := mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ ≤ cp ^ 2 / 2 := h2
    have hbadle := hbad.trans (le_trans (mul_le_mul_of_nonneg_right hnum
      (Nat.cast_nonneg (Fintype.card (J ⊕ J → A)) : (0 : ℝ) ≤ _)) (le_refl _))
    obtain ⟨P, hPc, hPp⟩ := pair_count 𝒯 cp hcp.le h𝒯c _ hbadle
    have hthr : u ≤ ((p : ℝ) ^ (Cv * (Fintype.card (J × Fin t) + Fintype.card (J × Fin t) +
        Fintype.card (F ⊕ ((J ⊕ J) × E)))))⁻¹ := by
      have hN' : Fintype.card (J × Fin t) + Fintype.card (J × Fin t) +
          Fintype.card (F ⊕ ((J ⊕ J) × E)) ≤ N := by
        have h1 : Fintype.card (J × Fin t) + Fintype.card (J × Fin t) +
            Fintype.card (F ⊕ ((J ⊕ J) × E)) = Fintype.card (J ⊕ J) * Fintype.card (Fin t) +
            Fintype.card (J ⊕ J) * Fintype.card E + Fintype.card F := by
          simp only [Fintype.card_prod, Fintype.card_sum]
          ring
        rw [h1]; exact hNcoef
      have h2 : (p : ℝ) ^ (Cv * (Fintype.card (J × Fin t) + Fintype.card (J × Fin t) +
          Fintype.card (F ⊕ ((J ⊕ J) × E)))) ≤ (p : ℝ) ^ ((Cv + 1) * N) :=
        pow_le_pow_right₀ hp1.le (by nlinarith)
      have h3 : u ≤ ((p : ℝ) ^ ((Cv + 1) * N))⁻¹ := by
        rw [hu, div_eq_mul_inv, mul_inv]
        have : cp ^ 2 * (2 : ℝ)⁻¹ ≤ 1 := by nlinarith
        calc cp ^ 2 * ((2 : ℝ)⁻¹ * ((p : ℝ) ^ ((Cv + 1) * N))⁻¹) =
            (cp ^ 2 * (2 : ℝ)⁻¹) * ((p : ℝ) ^ ((Cv + 1) * N))⁻¹ := by ring
          _ ≤ 1 * ((p : ℝ) ^ ((Cv + 1) * N))⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := one_mul _
      exact h3.trans (inv_anti₀ (by positivity) h2)
    refine ⟨P, hPc, ?_⟩
    intro a haP x hxW hxγ hxQ
    obtain ⟨hal, har, hnot⟩ := hPp a haP
    have hgood : ∀ ν : (J ⊕ J) → Fin t → ZMod p, ν ≠ 0 → ∀ (ε : (J ⊕ J) → E → ZMod p) (δ : F → ZMod p),
        ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖ < u := by
      intro ν hν ε δ
      by_contra hc
      push Not at hc
      refine hnot ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ν, hν, ε, δ, hc⟩
    have hTe : ∀ c, (Te c).Nonempty := by
      rintro (i | j)
      · exact hI
      · exact α.supp_nonempty j.1
    have hTh : ∀ f, (Th f).Nonempty := by
      rintro (l | l)
      · exact hW l
      · exact hγh l
    rw [MixedLinearMap.zeroSet_append] at hxγ
    obtain ⟨hxγ1, hxγ2⟩ := hxγ
    have hxh : ∀ f, h f x = 0 := by
      rintro (l | l)
      · exact hxW l
      · exact hxγ1 l
    have hxe : ∀ k c, e c (a k) x = 0 := by
      rintro k (i | ⟨jj, hjj⟩)
      · exact hγσz x hxγ2 i (a k)
      · exact hxQ k jj hjj
    have hφ' : IsMultilinearOn {x | (∀ f, h f x = 0) ∧ ∀ k c, e c (a k) x = 0} φ :=
      hφ.mono (fun y hy l => hy.1 (Sum.inl l))
    refine hCv p G H I hI ρ hρ e Te he h Th hh hTe hTh a u hthr hgood φ hφ' ?_ ?_ x hxh hxe
    · intro y hyh hye hyρ
      refine h𝒯 (fun j => a (Sum.inl j)) hal y (fun l => hyh (Sum.inl l)) (fun l => hyh (Sum.inr l)) ?_
      intro j jj hjj
      rcases Finset.mem_insert.1 hjj with hI' | hQ
      · have hal' := (hzero (a (Sum.inl j)) y).2 ⟨fun i => hye (Sum.inl j) (Sum.inl i), fun t => hyρ j t⟩ jj
        simpa [LinSys.alphaI, hI'] using hal'
      · exact hye (Sum.inl j) (Sum.inr ⟨jj, hQ⟩)
    · intro y hyh hye hyρ
      refine h𝒯 (fun j => a (Sum.inr j)) har y (fun l => hyh (Sum.inl l)) (fun l => hyh (Sum.inr l)) ?_
      intro j jj hjj
      rcases Finset.mem_insert.1 hjj with hI' | hQ
      · have hal' := (hzero (a (Sum.inr j)) y).2 ⟨fun i => hye (Sum.inr j) (Sum.inl i), fun t => hyρ j t⟩ jj
        simpa [LinSys.alphaI, hI'] using hal'
      · exact hye (Sum.inr j) (Sum.inr ⟨jj, hQ⟩)

end RestrictedAPInverse.Mil26E
