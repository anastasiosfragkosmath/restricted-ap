module

public import RestrictedAPInverse.Extension.MainThmRemove
public import RestrictedAPInverse.Frozen.LukaRank.StrongInvThm

/-!
# [MultilinearExtensions] Theorem 1.4
`main_thm` has exactly the binder list and the conclusion of the frozen `RestrictedAPInverse.MLExt.mainThm` (which is not
imported). It is proved from the induction step by iterating along a chain of down-sets of nonempty sets (`chain_claim`,
`arXiv:1906.04807v1/main.tex` L556): `prop_step` is Proposition `mainThmIndStep` with natural constants depending on `k` only (from
`prop_core`, whose strong-inverse input is the theorem `LukaRank.strongInvThm`, via `strongInv_common`).

Deviations from the printed text, all of the kind "constants and bookkeeping" (details in the handoff record):
* The chain `F_1 ⊋ … ⊋ F_{2^k} = {∅}` of the source is replaced by an induction on the size of the down-set `F` of nonempty
  sets (remove a maximal set `S`), the homogeneous reading of the frozen statement (all coordinate sets nonempty).
* The variety of the conclusion is the intersection of the original variety with the one produced by the induction
  (the source intersects the domains of `φ, φ^1, …`), so the count is `d + d'`.
* The quasirandomness threshold in the induction step is the one of `qr_extension` for `4m` forms instead of `m` forms
  (`prop_core`), a change of the printed constants `(2k²+k+1)(m+1)2^{2k+3}` by the factor needed to run the uniqueness
  argument on the intersection of three slice varieties.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

lemma count_bound (Cn Dn Ak m : ℕ) :
    m * m + (m * (Cn * (Ak * (m + 1)) ^ Dn) + m) ≤ (2 + Cn * (2 * Ak) ^ Dn) * m ^ (Dn + 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : m * m ≤ m ^ (Dn + 2) := by
      calc m * m = m ^ 2 := (sq m).symm
        _ ≤ m ^ (Dn + 2) := Nat.pow_le_pow_right hm (by omega)
    have h2 : m ≤ m ^ (Dn + 2) := by
      calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ (Dn + 2) := Nat.pow_le_pow_right hm (by omega)
    have h3 : (Ak * (m + 1)) ^ Dn ≤ (2 * Ak) ^ Dn * m ^ Dn := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have h4 : m * (Cn * (Ak * (m + 1)) ^ Dn) ≤ Cn * (2 * Ak) ^ Dn * m ^ (Dn + 2) := by
      calc m * (Cn * (Ak * (m + 1)) ^ Dn) ≤ m * (Cn * ((2 * Ak) ^ Dn * m ^ Dn)) := by gcongr
        _ = Cn * (2 * Ak) ^ Dn * m ^ (Dn + 1) := by ring
        _ ≤ Cn * (2 * Ak) ^ Dn * m ^ (Dn + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by omega))
    calc m * m + (m * (Cn * (Ak * (m + 1)) ^ Dn) + m) ≤ m ^ (Dn + 2) + (Cn * (2 * Ak) ^ Dn * m ^ (Dn + 2) +
          m ^ (Dn + 2)) := by gcongr
      _ = (2 + Cn * (2 * Ak) ^ Dn) * m ^ (Dn + 2) := by ring

/-- **`MLExt.mainThmIndStep`** ([MultilinearExtensions] Proposition `mainThmIndStep`, L553-L554), `F = F_p`, index type `Fin k`,
for down-sets of nonempty sets: the constants `C, D` depend only on `k` (not on `p`, `m`, `G`, `H`, `φ`, `F`, `S`). -/
theorem prop_step (k : ℕ) : ∃ C D : ℕ, 1 ≤ D ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (F : Finset (Finset (Fin k))) (_ : ∀ I ∈ F, I.Nonempty)
      (_ : ∀ I ∈ F, ∀ J, J ⊆ I → J.Nonempty → J ∈ F) (S : Finset (Fin k)) (_ : S ∈ F)
      (_ : ∀ I ∈ F, S ⊆ I → I = S) (m : ℕ) (β : MixedLinearMap p G m) (_ : ∀ j, β.supp j ∈ F)
      (φ : (∀ i, G i) → H), IsMultilinearOn β.zeroSet φ →
      ∃ r : ℕ, r ≤ C * m ^ D ∧ ∃ γ : MixedLinearMap p G r, (∀ j, γ.supp j ∈ F ∧ γ.supp j ≠ S) ∧
        ∃ Φ : (∀ i, G i) → H, IsMultilinearOn γ.zeroSet Φ ∧
          ∀ x ∈ β.zeroSet, x ∈ γ.zeroSet → Φ x = φ x := by
  obtain ⟨Cs, Ds, hCs, hDs, hSt⟩ := strongInv_common k (fun j _ => LukaRank.strongInvThm j)
  refine ⟨2 + ⌈Cs⌉₊ * (2 * Aconst k) ^ ⌈Ds⌉₊, ⌈Ds⌉₊ + 2, by omega, ?_⟩
  intro p _ G _ _ _ H _ _ F hF0 hFd S hSF hSmax m β hβ φ hφ
  obtain ⟨r, hr, γ, hγ, Φ, hΦ, hΦφ⟩ := prop_core (p := p) (G := G) hCs.le hDs.le
    (fun j hj => hSt j (by simpa using hj)) (F := (F : Set (Finset (Fin k)))) hF0 hFd hSF hSmax β hβ hφ
  refine ⟨r, ?_, γ, hγ, Φ, hΦ, hΦφ⟩
  rw [Fintype.card_fin] at hr
  exact hr.trans (count_bound _ _ _ _)

/-- **Chain of down-sets** ([MultilinearExtensions] L556): iterating the induction step along a chain of down-sets
(induction on the size of the down-set `F`: remove a maximal set `S`, apply `prop_step`, and apply the induction hypothesis to the
new map, whose coordinate sets lie in `F ∖ {S}`). The variety of the conclusion is the intersection of the original variety
with the one of the last step. -/
theorem chain_claim (k : ℕ) : ∀ n : ℕ, ∃ C D : ℕ, 1 ≤ D ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (F : Finset (Finset (Fin k))), F.card = n → (∀ I ∈ F, I.Nonempty) →
      (∀ I ∈ F, ∀ J, J ⊆ I → J.Nonempty → J ∈ F) → ∀ (d : ℕ) (β : MixedLinearMap p G d),
      (∀ j, β.supp j ∈ F) → ∀ φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet φ →
        ∃ Φ : (∀ i, G i) → H, IsMultilinearOn Set.univ Φ ∧
          ∃ (d' : ℕ) (γ : MixedLinearMap p G d'), γ.IsHomogeneous ∧ d' ≤ C * d ^ D ∧
            γ.zeroSet ⊆ {x | x ∈ β.zeroSet ∧ Φ x = φ x} := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, 1, le_rfl, ?_⟩
    intro p _ G _ _ _ H _ _ F hF _ _ d β hβ φ hφ
    have hFe : F = ∅ := Finset.card_eq_zero.1 hF
    have hd : d = 0 := by
      by_contra hd
      have := hβ ⟨0, Nat.pos_of_ne_zero hd⟩
      simp [hFe] at this
    subst hd
    have hz : β.zeroSet = Set.univ := by
      ext x
      simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun j => j.elim0
    rw [hz] at hφ
    exact ⟨φ, hφ, 0, MixedLinearMap.empty, fun j => j.elim0, by simp, by simp [hz]⟩
  | succ n ih =>
    obtain ⟨C2, D2, hD2, hIH⟩ := ih
    obtain ⟨C1, D1, hD1, hProp⟩ := prop_step k
    refine ⟨1 + C2 * C1 ^ D2, D1 * D2, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    intro p _ G _ _ _ H _ _ F hF hF0 hFd d β hβ φ hφ
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨S, hS'⟩ := Finset.exists_maximal hne
    have hSF : S ∈ F := hS'.1
    have hSmax : ∀ I ∈ F, S ⊆ I → I = S := fun I hI hsub => Finset.Subset.antisymm (hS'.2 hI hsub) hsub
    have hF'card : (F.erase S).card = n := by rw [Finset.card_erase_of_mem hSF]; omega
    have hF'0 : ∀ I ∈ F.erase S, I.Nonempty := fun I hI => hF0 I (Finset.mem_of_mem_erase hI)
    have hF'd : ∀ I ∈ F.erase S, ∀ J, J ⊆ I → J.Nonempty → J ∈ F.erase S := by
      intro I hI J hJI hJ
      obtain ⟨hIS, hIF⟩ := Finset.mem_erase.1 hI
      refine Finset.mem_erase.2 ⟨?_, hFd I hIF J hJI hJ⟩
      rintro rfl
      exact hIS (hSmax I hIF hJI)
    obtain ⟨r, hr, γ1, hγ1, Φ1, hΦ1, hΦ1φ⟩ := hProp p G H F hF0 hFd S hSF hSmax d β hβ φ hφ
    obtain ⟨Φ, hΦ, d2, γ2, hγ2h, hd2, hγ2z⟩ := hIH p G H (F.erase S) hF'card hF'0 hF'd r γ1
      (fun j => Finset.mem_erase.2 ⟨(hγ1 j).2, (hγ1 j).1⟩) Φ1 hΦ1
    refine ⟨Φ, hΦ, d + d2, β.append γ2, ?_, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa [MixedLinearMap.append] using hF0 _ (hβ j)
      · simpa [MixedLinearMap.append] using hγ2h j
    · rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have hr0 : r = 0 := by
          have := hr
          rw [zero_pow (by omega), mul_zero] at this
          omega
        subst hr0
        have : d2 ≤ 0 := by
          have := hd2
          rw [zero_pow (by omega), mul_zero] at this
          exact this
        omega
      · have h1 : d2 ≤ C2 * (C1 * d ^ D1) ^ D2 :=
          hd2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
        have h2 : (C1 * d ^ D1) ^ D2 = C1 ^ D2 * d ^ (D1 * D2) := by
          rw [mul_pow, ← pow_mul]
        have hD12 : 0 < D1 * D2 := Nat.mul_pos (by omega) (by omega)
        have h3 : d ≤ d ^ (D1 * D2) := Nat.le_self_pow hD12.ne' d
        calc d + d2 ≤ d ^ (D1 * D2) + C2 * (C1 ^ D2 * d ^ (D1 * D2)) := by rw [h2] at h1; omega
          _ = (1 + C2 * C1 ^ D2) * d ^ (D1 * D2) := by ring
    · rw [MixedLinearMap.zeroSet_append]
      rintro x ⟨hxβ, hxγ2⟩
      have h := hγ2z hxγ2
      exact ⟨hxβ, h.2.trans (hΦ1φ x hxβ h.1)⟩

/-- **`MLExt.mainThm`** ([MultilinearExtensions] Theorem 1.4, `arXiv:1906.04807v1/main.tex` L205-L208), `F = F_p`: the statement of
the frozen `RestrictedAPInverse.MLExt.mainThm`. -/
theorem main_thm (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (d : ℕ) (β : MixedLinearMap p G d), β.IsHomogeneous → ∀ φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet φ →
          ∃ Φ : (∀ i, G i) → H, IsMultilinearOn Set.univ Φ ∧
            ∃ (d' : ℕ) (γ : MixedLinearMap p G d'), γ.IsHomogeneous ∧ (d' : ℝ) ≤ C * (d : ℝ) ^ D ∧
              γ.zeroSet ⊆ {x | x ∈ β.zeroSet ∧ Φ x = φ x} := by
  classical
  obtain ⟨C, D, hD, hch⟩ := chain_claim k (Finset.univ.filter (fun I : Finset (Fin k) => I.Nonempty)).card
  refine ⟨(C : ℝ) + 1, (D : ℝ), by positivity, Nat.cast_pos.2 hD, ?_⟩
  intro p _ G _ _ _ H _ _ d β hβ φ hφ
  obtain ⟨Φ, hΦ, d', γ, hγh, hd', hz⟩ := hch p G H _ rfl (fun I hI => (Finset.mem_filter.1 hI).2)
    (fun I _ J _ hJ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩) d β
    (fun j => Finset.mem_filter.2 ⟨Finset.mem_univ _, hβ j⟩) φ hφ
  refine ⟨Φ, hΦ, d', γ, hγh, ?_, hz⟩
  rw [Real.rpow_natCast]
  have h1 : (d' : ℝ) ≤ (C : ℝ) * (d : ℝ) ^ D := by exact_mod_cast hd'
  have h2 : (0 : ℝ) ≤ (d : ℝ) ^ D := by positivity
  nlinarith

end RestrictedAPInverse.Extension
