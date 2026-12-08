module

public import RestrictedAPInverse.Mil26F.Phase4S1Main
public import RestrictedAPInverse.Mil26F.RbrStep2Graph

/-!
# [Mil26] Robust Bogolyubov-Ruzsa step 2: the maps `θ_a`

The uniform variety claim (arXiv:2609.33733v2/multihom2.tex L1848-L1869): the claim inside the
proof of Proposition `rob-bog-ruzsa-step2`.

* `ph4r_quad φ τ a = φ_{x_1} + φ_{x_2} - φ_{x_3} - φ_{x_1 + x_2 - x_3 - a}` for the triple `τ = (x_1, x_2, x_3)`;
  `ph4r_rep X a τ`: the triple lies in `T_a` (L1837); `ph4r_resp`: the display `functionalrespcon-br2` for one tuple and one
  error map, on `W ∩ ⋂ V_{z_i}`; `ph4r_good`: the triple lies in `T_a` and `θ_a = ph4r_quad φ τ a` on
  `W ∩ Z ∩ V_a ∩ Ṽ_{x_1} ∩ Ṽ_{x_2} ∩ Ṽ_{x_3}`.
* `ph4r_theta`: the claim: a variety `Z` and a linear system `(Ṽ_x)`, independent of `a`, and for every `a ∈ U` a map `θ_a`
  multilinear on `W ∩ Z ∩ V_a` with at least `(κ/2)^E |G_0|³` good triples, `κ = (c/(2m))^{C₄}`. It uses `graph_selection` and
  `ph4g_glue` (triples, `ℓ = ℓ' = 3`, common variety `W ∩ V_a`). Only the hypothesis for additive `8`-tuples is used here.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Defs

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {G₀ : Type} [AddCommGroup G₀] {H : Type} [AddCommGroup H] {r r' : ℕ}

/-- `φ_{x_1} + φ_{x_2} - φ_{x_3} - φ_{x_1 + x_2 - x_3 - a}` for the triple `τ = (x_1, x_2, x_3)` ([Mil26] L1827). -/
def ph4r_quad (φ : G₀ → (∀ i, G i) → H) (τ : Fin 3 → G₀) (a : G₀) (z : ∀ i, G i) : H :=
  φ (τ 0) z + φ (τ 1) z - φ (τ 2) z - φ (τ 0 + τ 1 - τ 2 - a) z

/-- The triple `τ = (x_1, x_2, x_3)` lies in `T_a`: `x_1, x_2, x_3, x_1 + x_2 - x_3 - a ∈ X` ([Mil26] L1837). -/
def ph4r_rep (X : Finset G₀) (a : G₀) (τ : Fin 3 → G₀) : Prop :=
  τ 0 ∈ X ∧ τ 1 ∈ X ∧ τ 2 ∈ X ∧ τ 0 + τ 1 - τ 2 - a ∈ X

/-- The display `functionalrespcon-br2` ([Mil26] L1825) for one tuple `z` and one error map `ψ`. -/
def ph4r_resp (S : Set (∀ i, G i)) (α : LinSys p G₀ G r) (φ : G₀ → (∀ i, G i) → H) (ψ : (∀ i, G i) → H) {n : ℕ}
    (z : Fin n → G₀) : Prop :=
  ∀ y ∈ S, (∀ i, y ∈ α.zeroSet (z i)) → altMap φ z y - ψ y = 0

/-- The triple `τ` lies in `T_a` and `θ = φ_{x_1} + φ_{x_2} - φ_{x_3} - φ_{x_1 + x_2 - x_3 - a}` on
`S ∩ V_a ∩ Ṽ_{x_1} ∩ Ṽ_{x_2} ∩ Ṽ_{x_3}`. -/
def ph4r_good (S : Set (∀ i, G i)) (α : LinSys p G₀ G r) (β : LinSys p G₀ G r') (φ : G₀ → (∀ i, G i) → H)
    (X : Finset G₀) (θ : (∀ i, G i) → H) (a : G₀) (τ : Fin 3 → G₀) : Prop :=
  ph4r_rep X a τ ∧ ∀ z ∈ S, z ∈ α.zeroSet a → (∀ j, z ∈ β.zeroSet (τ j)) → θ z = ph4r_quad φ τ a z

/-- The first three entries of a quadruple. -/
def ph4r_tr (q : G₀ × G₀ × G₀ × G₀) : Fin 3 → G₀ := ![q.1, q.2.1, q.2.2.1]

lemma ph4r_fourth {X : Finset G₀} {a : G₀} {q : G₀ × G₀ × G₀ × G₀} (h : IsRep X a q) :
    q.2.2.2 = q.1 + q.2.1 - q.2.2.1 - a := by
  have := h.2.2.2.2
  rw [← this]; abel

lemma ph4r_tr_injOn (X : Finset G₀) (a : G₀) {q q' : G₀ × G₀ × G₀ × G₀} (h : IsRep X a q) (h' : IsRep X a q')
    (e : ph4r_tr q = ph4r_tr q') : q = q' := by
  have e0 : q.1 = q'.1 := congrFun e 0
  have e1 : q.2.1 = q'.2.1 := congrFun e 1
  have e2 : q.2.2.1 = q'.2.2.1 := congrFun e 2
  have e3 : q.2.2.2 = q'.2.2.2 := by rw [ph4r_fourth h, ph4r_fourth h', e0, e1, e2]
  exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))

lemma ph4r_rep_tr {X : Finset G₀} {a : G₀} {q : G₀ × G₀ × G₀ × G₀} (h : IsRep X a q) : ph4r_rep X a (ph4r_tr q) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  show q.1 + q.2.1 - q.2.2.1 - a ∈ X
  rw [← ph4r_fourth h]
  exact h.2.2.2.1

lemma ph4r_quad_tr {X : Finset G₀} {a : G₀} {q : G₀ × G₀ × G₀ × G₀} (h : IsRep X a q) (φ : G₀ → (∀ i, G i) → H)
    (z : ∀ i, G i) : ph4r_quad φ (ph4r_tr q) a z = quadMap φ q z := by
  show φ q.1 z + φ q.2.1 z - φ q.2.2.1 z - φ (q.1 + q.2.1 - q.2.2.1 - a) z = _
  rw [← ph4r_fourth h]
  rfl

lemma ph4r_altMap_eight (φ : G₀ → (∀ i, G i) → H) (q q' : G₀ × G₀ × G₀ × G₀) (y : ∀ i, G i) :
    altMap φ (eight q q') y = quadMap φ q y - quadMap φ q' y := by
  simp [altMap, eight, quadMap, Fin.sum_univ_succ, pow_succ]
  abel

/-- The fourth element of a triple of `T_a` lies in the variety once the others and `a` do. -/
lemma ph4r_mem_fourth (α : LinSys p G₀ G r) {τ : Fin 3 → G₀} {a : G₀} {x : ∀ i, G i} (hτ : ∀ j, x ∈ α.zeroSet (τ j))
    (ha : x ∈ α.zeroSet a) : x ∈ α.zeroSet (τ 0 + τ 1 - τ 2 - a) :=
  linSys_mem_sub α (linSys_mem_sub α (linSys_mem_add α (hτ 0) (hτ 1)) (hτ 2)) ha

lemma ph4r_mem_eight (α : LinSys p G₀ G r) {X : Finset G₀} {a : G₀} {q q' : G₀ × G₀ × G₀ × G₀} {x : ∀ i, G i}
    (h : IsRep X a q) (h' : IsRep X a q') (hq : ∀ j, x ∈ α.zeroSet (ph4r_tr q j))
    (hq' : ∀ j, x ∈ α.zeroSet (ph4r_tr q' j)) (ha : x ∈ α.zeroSet a) : ∀ i, x ∈ α.zeroSet (eight q q' i) := by
  have h4 : x ∈ α.zeroSet q.2.2.2 := by rw [ph4r_fourth h]; exact ph4r_mem_fourth α hq ha
  have h4' : x ∈ α.zeroSet q'.2.2.2 := by rw [ph4r_fourth h']; exact ph4r_mem_fourth α hq' ha
  intro i
  fin_cases i
  · exact hq 0
  · exact hq 2
  · exact hq 1
  · exact h4
  · exact hq' 2
  · exact hq' 0
  · exact h4'
  · exact hq' 1

/-- `ph4r_quad φ τ a` is multilinear on `S ∩ V_a ∩ V_{x_1} ∩ V_{x_2} ∩ V_{x_3}`. -/
lemma ph4r_mlon_quad (α : LinSys p G₀ G r) {S T : Set (∀ i, G i)} (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn (S ∩ α.zeroSet x) (φ x)) (τ : Fin 3 → G₀) (a : G₀)
    (hT : ∀ x ∈ T, x ∈ S ∧ x ∈ α.zeroSet a ∧ ∀ j, x ∈ α.zeroSet (τ j)) :
    IsMultilinearOn T (ph4r_quad φ τ a) := by
  show IsMultilinearOn T (fun z => φ (τ 0) z + φ (τ 1) z - φ (τ 2) z - φ (τ 0 + τ 1 - τ 2 - a) z)
  refine mlonS_sub (mlonS_sub (mlonS_add ((hφ _).mono ?_) ((hφ _).mono ?_)) ((hφ _).mono ?_)) ((hφ _).mono ?_)
  · exact fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 0⟩
  · exact fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 1⟩
  · exact fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 2⟩
  · exact fun x hx => ⟨(hT x hx).1, ph4r_mem_fourth α (hT x hx).2.2 (hT x hx).2.1⟩

end Defs

open Classical in
/-- **The claim of `Mil26.rob-bog-ruzsa-step2`** ([Mil26] L1848-L1869). There are constants `C₁, C₂, C₄` (of
`graph_selection`), `E`, `K`, `B` such that for a linear system `α` of codimension `r` and `κ ∈ (0, 1]` there are a
homogeneous variety `Z` and a linear system `(Ṽ_x)`, `Ṽ_x ⊆ V_x`, of codimension `≤ K (r + 2r + 1 + 2 log κ⁻¹)^B` with: for
every homogeneous `W` of codimension `r`, every system `φ_x : W ∩ V_x → H`, every `X` of density `c` and error maps
`ψ_1, …, ψ_m` such that each additive `8`-tuple in `X` satisfies `functionalrespcon-br2` for some `j`, with
`κ = (c/(2m))^{C₄}`, there are a subspace `U` of codimension `≤ qpUpper C₁ C₂ c` and maps `θ_a`, multilinear on
`W ∩ Z ∩ V_a` for `a ∈ U`, with at least `(κ/2)^E |G_0|³` triples `(x_1, x_2, x_3) ∈ T_a` such that
`θ_a = φ_{x_1} + φ_{x_2} - φ_{x_3} - φ_{x_1 + x_2 - x_3 - a}` on `W ∩ Z ∩ V_a ∩ Ṽ_{x_1} ∩ Ṽ_{x_2} ∩ Ṽ_{x_3}`. -/
theorem ph4r_theta (k : ℕ) (hk : 0 < k) (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ C₄ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₄ ∧ ∃ E : ℕ, ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (r : ℕ) (α : LinSys p G₀ G r) (κ : ℝ),
        0 < κ → κ ≤ 1 →
        ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (β : LinSys p G₀ G r'), Z.IsHomogeneous ∧
          (t : ℝ) ≤ K * ((r : ℝ) + ((r + r : ℕ) : ℝ) + 1 + Real.log κ⁻¹ + Real.log κ⁻¹) ^ B ∧
          (r' : ℝ) ≤ K * ((r : ℝ) + ((r + r : ℕ) : ℝ) + 1 + Real.log κ⁻¹ + Real.log κ⁻¹) ^ B ∧
          (∀ a, β.zeroSet a ⊆ α.zeroSet a) ∧
          ∀ (W : MixedLinearMap p G r), W.IsHomogeneous → ∀ (φ : G₀ → (∀ i, G i) → H),
            (∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (φ x)) →
            ∀ (X : Finset G₀) (c : ℝ), 0 < c → c * (Fintype.card G₀ : ℝ) ≤ X.card →
            ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), κ = (c / (2 * m)) ^ C₄ →
            (∀ z : Fin 8 → G₀, (∀ i, z i ∈ X) → IsAdditiveTuple z → ∃ j, ph4r_resp W.zeroSet α φ (ψ j) z) →
            ∃ U : Submodule (ZMod p) G₀, (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ c ∧
              ∃ θ : G₀ → (∀ i, G i) → H, ∀ a ∈ U,
                IsMultilinearOn (W.zeroSet ∩ Z.zeroSet ∩ α.zeroSet a) (θ a) ∧
                (κ / 2) ^ E * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun τ : Fin 3 → G₀ =>
                  ph4r_good (W.zeroSet ∩ Z.zeroSet) α β φ X (θ a) a τ).card : ℝ) := by
  obtain ⟨C₁, C₂, C₄, hC₁, hC₂, hC₄, hgs⟩ := graph_selection p
  obtain ⟨E, hE⟩ := ph4g_glue k hk 3 3 (by norm_num) (by norm_num)
  obtain ⟨K, B, hK, hB, hgl⟩ := hE p
  refine ⟨C₁, C₂, C₄, hC₁, hC₂, hC₄, E, K, B, hK, hB, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r α κ hκ hκ1
  obtain ⟨t, Z, r', β, hZ, ht, hr', hβα, hmain⟩ := hgl G G₀ r α (r + r) κ κ hκ hκ1 hκ hκ1
  refine ⟨t, Z, r', β, hZ, ht, hr', hβα, ?_⟩
  intro W hW φ hφ X c hc hX m ψ hκdef h8
  obtain ⟨U, hU, hsel⟩ := hgs G₀ X c hc hX m (fun j z => ph4r_resp W.zeroSet α φ (ψ j) z) h8
  refine ⟨U, hU, ?_⟩
  have hex : ∀ a, ∃ θa : (∀ i, G i) → H, a ∈ U →
      (IsMultilinearOn (W.zeroSet ∩ Z.zeroSet ∩ α.zeroSet a) θa ∧
        (κ / 2) ^ E * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun τ : Fin 3 → G₀ =>
          ph4r_good (W.zeroSet ∩ Z.zeroSet) α β φ X θa a τ).card : ℝ)) := by
    intro a
    by_cases ha : a ∈ U
    · obtain ⟨j, -, P, hPrep, hPcard, hPcn⟩ := hsel a ha
      rw [← hκdef] at hPcard hPcn
      have hW₀ : (W.append (linSysAt α a)).IsHomogeneous :=
        ph4s1_isHomogeneous_append hW (isHomogeneous_linSysAt _ _)
      have hW₀mem : (W.append (linSysAt α a)).zeroSet = W.zeroSet ∩ α.zeroSet a := by
        rw [MixedLinearMap.zeroSet_append, zeroSet_linSysAt]
      obtain ⟨Ψ, hΨ, hcount⟩ := hmain (W.append (linSysAt α a)) hW₀ H
        (Finset.univ.filter fun τ : Fin 3 → G₀ => ph4r_rep X a τ) (fun τ => ph4r_quad φ τ a)
        (fun τ _ => ph4r_mlon_quad α φ hφ τ a (fun x hx => by
          rw [hW₀mem] at hx
          exact ⟨hx.1.1, hx.1.2, hx.2⟩))
        (by
          refine hPcard.trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn
            (fun pr => (ph4r_tr pr.1, ph4r_tr pr.2)) ?_ ?_))
          · intro pr hpr
            obtain ⟨h1, h2⟩ := hPrep pr hpr
            refine ph4x_mem_filter_of (Finset.mem_product.2
              ⟨ph4x_mem_filter_of (Finset.mem_univ _) (ph4r_rep_tr h1),
                ph4x_mem_filter_of (Finset.mem_univ _) (ph4r_rep_tr h2)⟩) ?_
            refine (hPcn pr hpr).trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn ph4r_tr ?_ ?_))
            · intro y hy
              obtain ⟨hy1, hy2, hy3⟩ := ph4x_of_mem_filter hy
              have hyrep : IsRep X a y := (ph4x_of_mem_filter hy1).2
              refine ph4x_mem_filter_of (Finset.mem_univ _) fun x hx hx1 hx2 hxσ => ?_
              rw [hW₀mem] at hx
              have e1 := hy2 x hx.1 (ph4r_mem_eight α h1 hyrep hx1 hxσ hx.2)
              have e2 := hy3 x hx.1 (ph4r_mem_eight α h2 hyrep hx2 hxσ hx.2)
              rw [ph4r_altMap_eight] at e1 e2
              show ph4r_quad φ (ph4r_tr pr.1) a x = ph4r_quad φ (ph4r_tr pr.2) a x
              rw [ph4r_quad_tr h1, ph4r_quad_tr h2]
              have e3 := e1.trans e2.symm
              have e4 : quadMap φ pr.1 x - quadMap φ pr.2 x = 0 := by
                rw [← sub_eq_zero.2 e3]; abel
              exact sub_eq_zero.1 e4
            · intro y hy y' hy' e
              exact ph4r_tr_injOn X a (ph4x_of_mem_filter (ph4x_of_mem_filter hy).1).2
                (ph4x_of_mem_filter (ph4x_of_mem_filter hy').1).2 e
          · intro pr hpr pr' hpr' e
            obtain ⟨h1, h2⟩ := hPrep pr hpr
            obtain ⟨h1', h2'⟩ := hPrep pr' hpr'
            exact Prod.ext (ph4r_tr_injOn X a h1 h1' (congrArg Prod.fst e))
              (ph4r_tr_injOn X a h2 h2' (congrArg Prod.snd e)))
      refine ⟨Ψ, fun _ => ⟨hΨ.mono ?_, ?_⟩⟩
      · rw [hW₀mem]
        exact fun x hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
      · refine hcount.trans (Nat.cast_le.2 (Finset.card_le_card fun τ hτ => ?_))
        obtain ⟨hτ1, hτ2⟩ := ph4x_of_mem_filter hτ
        refine ph4x_mem_filter_of (Finset.mem_univ _) ⟨(ph4x_of_mem_filter hτ1).2, fun z hz hza hzβ => ?_⟩
        refine hτ2 z ?_ hz.2 hzβ
        rw [hW₀mem]
        exact ⟨hz.1, hza⟩
    · exact ⟨fun _ => 0, fun h => absurd h ha⟩
  choose θ hθ using hex
  exact ⟨θ, fun a ha => hθ a ha⟩

end RestrictedAPInverse.Mil26F
