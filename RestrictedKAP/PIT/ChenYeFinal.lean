module

public import RestrictedKAP.PIT.ChenYeFinalA
public import RestrictedKAP.PIT.ChenYeFinalE

/-!
# Chen-Ye theorem, fully proved (statement of `RestrictedKAP.PIT.chen_ye`)
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.Final

open RestrictedAPInverse
open RestrictedKAP.PIT.ChenYe

/-- `chen_ye`, proved from the step lemmas (statement verbatim). -/
theorem chen_ye_final (a : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        RestrictedAPInverse.IsFormOn p Finset.univ T →
          RestrictedAPInverse.arank p T ≤ prank p T ∧
            (prank p T : ℝ) ≤ C * RestrictedAPInverse.arank p T := by
  -- from a decomposition of rank `r` get `prank ≤ r`
  have key : ∀ (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
      (T : (∀ i, G i) → ZMod p) (r : ℕ), PartitionRankLE p T r → prank p T ≤ r := by
    intro p _ G _ T r h
    have hex : ∃ r, PartitionRankLE p T r := ⟨r, h⟩
    classical
    unfold prank
    simp only [hex, dite_true]
    convert Nat.find_min' hex h
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · have ha2 : a = 2 := by omega
    subst ha2
    refine ⟨1, one_pos, ?_⟩
    intro p _ G _ _ _ T hT
    refine ⟨arank_le_prank 2 le_rfl p G T hT, ?_⟩
    obtain ⟨r, hr, hpr⟩ := matrix_case p G T hT
    have := key p G T r hpr
    calc (prank p T : ℝ) ≤ r := by exact_mod_cast this
      _ ≤ arank p T := hr
      _ = 1 * arank p T := (one_mul _).symm
  · obtain ⟨C1, Q, hC1, hQ⟩ := partial_approx_proof a h3
    obtain ⟨C2, hC2, hsmall⟩ := Small.small_field_of a h3 (max Q ((a - 1) ^ 2)) (largeField_final a h3)
    refine ⟨max (2 * C1) C2, lt_max_of_lt_left (by positivity), ?_⟩
    intro p _ G _ _ _ T hT
    refine ⟨arank_le_prank a ha p G T hT, ?_⟩
    by_cases hlarge : max Q ((a - 1) ^ 2) ≤ p
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * arank p T + 1) (by norm_num : (1 : ℝ) < 2)
      have hlt : arank p T < (2 : ℝ) ^ k / 2 := by linarith
      obtain ⟨r, hr, hpr⟩ :=
        iterate a h3 C1 hC1 Q (fun p _ hp => hQ p hp) p (le_trans (le_max_right _ _) hlarge)
          (le_trans (le_max_left _ _) hlarge) G k T hT hlt
      have := key p G T r hpr
      have har : 0 ≤ arank p T := by
        have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      calc (prank p T : ℝ) ≤ r := by exact_mod_cast this
        _ ≤ 2 * C1 * arank p T := hr
        _ ≤ max (2 * C1) C2 * arank p T :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) har
    · have hlt : p < max Q ((a - 1) ^ 2) := not_le.1 hlarge
      obtain ⟨r, hr, hpr⟩ := hsmall p hlt G T hT
      have := key p G T r hpr
      have har : 0 ≤ arank p T := by
        have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      calc (prank p T : ℝ) ≤ r := by exact_mod_cast this
        _ ≤ C2 * arank p T := hr
        _ ≤ max (2 * C1) C2 * arank p T :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) har


end RestrictedKAP.PIT.ChenYe.Final

namespace RestrictedKAP.PIT

/-- **Chen–Ye, Theorem 1.1** (cited by [PIT26]): for every `a ≥ 2` there is `C_a` such that every
`a`-linear form `T` over `𝔽_p` has `ar(T) ≤ pr(T) ≤ C_a · ar(T)`. Proved, no `sorry`. -/
theorem chen_ye (a : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        RestrictedAPInverse.IsFormOn p Finset.univ T →
          RestrictedAPInverse.arank p T ≤ prank p T ∧
            (prank p T : ℝ) ≤ C * RestrictedAPInverse.arank p T :=
  ChenYe.Final.chen_ye_final a ha

end RestrictedKAP.PIT
