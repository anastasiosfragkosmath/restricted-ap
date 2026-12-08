module

public import RestrictedAPInverse.Mil26F.Phase3TauAlt

/-!
# [Mil26] The `τ` extension claim (part 1): the existence of `τ_{a,x,y}`

The `τ` extension claim of `inductivemlbogstep` (arXiv:2609.33733v2/multihom2.tex L1576-L1588).

* `tau_exists` (**first part**): for a triple `(a, x, y)` with `x + a, x, y + a, y ∈ X` that is good and whose additive quadruple
  `(x + a, x, y, y + a)` is variety-respected (note the order, so that the alternating sum is `φ_{x+a} - φ_x + φ_y - φ_{y+a}`)
  there is `τ` with `TauSpec`, from `simext_cor_singlevar_all` applied to the compression `nzVar D̃_{a,x,y}` (codimension
  `≤ 16 r`) and the `qr`-families `(α^{qr}_{x+a}, α^{qr}_x)`, `(α^{qr}_{y+a}, α^{qr}_y)`.
  *Goodness.* For `I ≠ [k]` the pair condition (ii) (`GoodTriple`): the pair hypothesis of the simultaneous extension holds with
  `p^{4r} η` (a union over the `≤ p^{4r}` coefficient vectors). For `I = [k]` (a case needing its own argument): condition (ii) is vacuous
  and the global quasirandomness of `(α^{qr})` with respect to `D̃` is derived from condition (iii) at `d = 1`: some pair
  `((a,x,y),(a,x₂,y₂))` is `GoodTuple`.
* The constant: `η ≤ p^{-C (r + 1)}` with `C` depending on `k` only (the compression makes the extension constant free of `m`).

**Deviations.** `Adm`, `I ≠ ∅`; the respectedness is for the quadruple `(x + a, x, y, y + a)`; `X` only enters through the
multilinearity of `φ_x` on `S_x`; the case `I = [k]` as above.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Exists

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

namespace MLBogData

variable {d : MLBogData p k m r G₀ G}

lemma roleForm_one_eq (a x y : G₀) (c : Fin 1 × Fin 4 → Fin r → ZMod p) :
    (fun w => ∑ ρ, comb (d.α (rolePt (fun _ : Fin 1 => (a, x, y)) ρ)) (c ρ) w) =
      d.Mform (c (0, 0)) (c (0, 1)) (c (0, 2)) (c (0, 3)) a x y := by
  funext w
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four]
  rfl

lemma linFn_piVar_zero {N : ℕ} {β : Fin 2 → MixedLinearMap p G N} {g : (∀ i, G i) → ZMod p} (h : LinFn (β 0) g) :
    LinFn (piVar β) g := by
  have := LinFn.of_piVar (β := β) (gi := ![g, fun _ => 0]) (fun i => by
    fin_cases i
    · simpa using h
    · simpa using LinFn.zero (β 1))
  simpa [Fin.sum_univ_two] using this

lemma qr_of_goodTuple_two {s : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)} {η : ℝ} (t t₂ : G₀ × G₀ × G₀)
    (h : d.GoodTuple η (lamSpan lam) ![t, t₂]) (c : Fin 1 × Fin 4 → Fin r → ZMod p)
    (hc : ∃ ρ, c ρ ∉ lamSpan lam (rolePt (fun _ : Fin 1 => t) ρ)) :
    IsQuasirandomWrt p η (fun w => ∑ ρ, comb (d.α (rolePt (fun _ : Fin 1 => t) ρ)) (c ρ) w)
      (piVar fun i : Fin 2 => d.Dpair (![t, t₂] i).1 (![t, t₂] i).2.1 (![t, t₂] i).2.2) := by
  obtain ⟨⟨i, κ⟩, hρ⟩ := hc
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have := h (fun ρ => if ρ.1 = 0 then c (0, ρ.2) else 0)
    ⟨(0, κ), by show (if (0 : Fin 2) = 0 then c (0, κ) else 0) ∉ _; simp only [↓reduceIte]; exact hρ⟩
  convert this using 2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp [rolePt, comb_zero]

end MLBogData

open Classical in
/-- **The `τ` extension claim of `inductivemlbogstep`, first part** ([Mil26] L1576-L1588). -/
theorem tau_exists (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] (G : Fin k → Type)
      [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H]
      [Module (ZMod p) H] (m r : ℕ) (d : MLBogData p k m r G₀ G), d.I.Nonempty → d.Adm →
      ∀ {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (sp : QrSplit lam) (φ : G₀ → (∀ i, G i) → H)
      (X : Finset G₀), (∀ x ∈ X, IsMultilinearOn (d.Svar x).zeroSet (φ x)) →
      ∀ η : ℝ, 0 < η → η ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ →
      ∀ a x y : G₀, x + a ∈ X → x ∈ X → y + a ∈ X → y ∈ X → d.Resp φ ![x + a, x, y, y + a] →
      ((d.I ≠ Finset.univ ∧ d.GoodTriple η (lamSpan lam) a x y) ∨
        (d.I = Finset.univ ∧ ∃ t₂ : G₀ × G₀ × G₀, d.GoodTuple η (lamSpan lam) ![(a, x, y), t₂])) →
      ∃ τ : (∀ i, G i) → H, d.TauSpec lam sp φ a x y τ := by
  obtain ⟨C₁, hC₁⟩ := simext_cor_singlevar_all k hk
  refine ⟨21 * C₁ + 4, ?_⟩
  intro p _ G₀ _ _ G _ _ _ H _ _ m r d hI hadm s lam sp φ X hφX η hη0 hη a x y hxa hx hya hy hres hgood
  have hs : ∀ x, s x ≤ r := fun x => by have := sp.hst x; omega
  set q₁ : Fin 1 → G₀ × G₀ × G₀ := fun _ => (a, x, y) with hq₁
  set W := d.Dtil lam a x y with hW
  set F := d.Fall sp q₁ with hF
  -- sizes
  have hcardA : Fintype.card (Σ ρ : Fin 1 × Fin 4, Fin (sp.t (rolePt q₁ ρ))) ≤ 1 * (4 * r) := by
    rw [Fintype.card_sigma]
    calc ∑ ρ : Fin 1 × Fin 4, Fintype.card (Fin (sp.t (rolePt q₁ ρ))) ≤ ∑ _ρ : Fin 1 × Fin 4, r :=
          Finset.sum_le_sum fun ρ _ => by have := sp.hst (rolePt q₁ ρ); simp; omega
      _ = 1 * (4 * r) := by simp
  have hcompl := Fintype.card_subtype_compl (fun σ : (Σ ρ : Fin 1 × Fin 4, Fin (sp.t (rolePt q₁ ρ))) =>
    MLBogData.IsXRole σ.1)
  have hle := Fintype.card_subtype_le (fun σ : (Σ ρ : Fin 1 × Fin 4, Fin (sp.t (rolePt q₁ ρ))) =>
    MLBogData.IsXRole σ.1)
  have hsum : Fintype.card {σ : (Σ ρ : Fin 1 × Fin 4, Fin (sp.t (rolePt q₁ ρ))) // MLBogData.IsXRole σ.1} +
      Fintype.card {σ : (Σ ρ : Fin 1 × Fin 4, Fin (sp.t (rolePt q₁ ρ))) // ¬ MLBogData.IsXRole σ.1} ≤ 1 * (4 * r) := by
    omega
  have hnz : (nzIdx W).card ≤ 16 * r := d.card_nzIdx_Dtil lam hs a x y
  set η₂ : ℝ := (p : ℝ) ^ (4 * r) * η with hη₂
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hη₁₂ : η ≤ η₂ := by
    rw [hη₂]
    have : (1 : ℝ) ≤ (p : ℝ) ^ (4 * r) := one_le_pow₀ hp1
    nlinarith
  have hη₂0 : 0 < η₂ := by
    have : (0 : ℝ) < (p : ℝ) ^ (4 * r) := by
      have : (0 : ℝ) < p := by linarith
      positivity
    rw [hη₂]; positivity
  have hthr : η₂ ≤ ((p : ℝ) ^ (C₁ * ((nzIdx W).card + Fintype.card
      {σ : (Σ ρ : Fin 1 × Fin 4, Fin (sp.t (rolePt q₁ ρ))) // MLBogData.IsXRole σ.1} + Fintype.card
      {σ : (Σ ρ : Fin 1 × Fin 4, Fin (sp.t (rolePt q₁ ρ))) // ¬ MLBogData.IsXRole σ.1} + 1)))⁻¹ := by
    have h1 : η ≤ ((p : ℝ) ^ (4 * r + C₁ * (20 * r + 1)))⁻¹ := inv_pow_anti (by nlinarith) hη
    have h2 := thresh_mul (4 * r) (C₁ * (20 * r + 1)) h1
    refine inv_pow_anti ?_ h2
    exact Nat.mul_le_mul_left _ (by omega)
  have hVV : (nzVar W).IsHomogeneous := isHomogeneous_nzVar (MLBogData.Adm.dtil hadm hI lam a x y)
  have hα : ∀ (P : (Σ ρ : Fin 1 × Fin 4, Fin (sp.t (rolePt q₁ ρ))) → Prop) [DecidablePred P] l,
      IsFormOn p d.I (famP F P l) := fun P _ l => d.isFormOn_comb_alpha _ _
  -- the quasirandomness of the map
  have hWdec : ∀ g, LinFn W g → ∃ gD gR : (∀ i, G i) → ZMod p, LinFn (d.Dpair a x y) gD ∧
      d.LamRole lam q₁ gR ∧ ∀ w, g w = gD w + gR w := by
    intro g hg
    obtain ⟨gD, gR, hD, hR, hsum⟩ := MLBogData.linFn_Dtil hg
    exact ⟨gD, gR, hD, d.lamRole_one hR, hsum⟩
  -- the zero sets
  have hQx : ∀ w, (∀ l, famP F (fun σ => MLBogData.IsXRole σ.1) l w = 0) ↔ w ∈ (d.Qvar sp.mu a x).zeroSet := fun w =>
    ⟨fun h => (MLBogData.famP_x_zero_iff d sp q₁ w).1 h 0, fun h => (MLBogData.famP_x_zero_iff d sp q₁ w).2
      (fun i => by rw [Subsingleton.elim i 0]; exact h)⟩
  have hQy : ∀ w, (∀ l, famP F (fun σ => ¬ MLBogData.IsXRole σ.1) l w = 0) ↔ w ∈ (d.Qvar sp.mu a y).zeroSet := fun w =>
    ⟨fun h => (MLBogData.famP_y_zero_iff d sp q₁ w).1 h 0, fun h => (MLBogData.famP_y_zero_iff d sp q₁ w).2
      (fun i => by rw [Subsingleton.elim i 0]; exact h)⟩
  set φe : (∀ i, G i) → H := fun w => φ (x + a) w - φ x w with hφe
  set ψe : (∀ i, G i) → H := fun w => φ (y + a) w - φ y w with hψe
  have hφ1 : ∀ w ∈ W.zeroSet, w ∈ (d.Qvar sp.mu a x).zeroSet →
      w ∈ (d.Svar (x + a)).zeroSet ∧ w ∈ (d.Svar x).zeroSet := fun w hw hQ =>
    MLBogData.mem_Svar_of_Dtil_Q (d := d) sp.bs sp.hl sp.hm hw hQ
  have hφ2 : ∀ w ∈ W.zeroSet, w ∈ (d.Qvar sp.mu a y).zeroSet →
      w ∈ (d.Svar (y + a)).zeroSet ∧ w ∈ (d.Svar y).zeroSet := fun w hw hQ =>
    MLBogData.mem_Svar_of_Dtil_Q' (d := d) sp.bs sp.hl sp.hm hw hQ
  have hMLφ : IsMultilinearOn ((nzVar W).zeroSet ∩ {w | ∀ l, famP F (fun σ => MLBogData.IsXRole σ.1) l w = 0}) φe := by
    have hT : ∀ w ∈ (nzVar W).zeroSet ∩ {w | ∀ l, famP F (fun σ => MLBogData.IsXRole σ.1) l w = 0},
        w ∈ (d.Svar (x + a)).zeroSet ∧ w ∈ (d.Svar x).zeroSet := by
      rintro w ⟨hw, hq⟩
      rw [zeroSet_nzVar] at hw
      exact hφ1 w hw ((hQx w).1 hq)
    exact isMultilinearOn_sub_on ((hφX _ hxa).mono fun w hw => (hT w hw).1) ((hφX _ hx).mono fun w hw => (hT w hw).2)
  have hMLψ : IsMultilinearOn ((nzVar W).zeroSet ∩ {w | ∀ l, famP F (fun σ => ¬ MLBogData.IsXRole σ.1) l w = 0}) ψe := by
    have hT : ∀ w ∈ (nzVar W).zeroSet ∩ {w | ∀ l, famP F (fun σ => ¬ MLBogData.IsXRole σ.1) l w = 0},
        w ∈ (d.Svar (y + a)).zeroSet ∧ w ∈ (d.Svar y).zeroSet := by
      rintro w ⟨hw, hq⟩
      rw [zeroSet_nzVar] at hw
      exact hφ2 w hw ((hQy w).1 hq)
    exact isMultilinearOn_sub_on ((hφX _ hya).mono fun w hw => (hT w hw).1) ((hφX _ hy).mono fun w hw => (hT w hw).2)
  have hagree : ∀ w ∈ (nzVar W).zeroSet, (∀ l, famP F (fun σ => MLBogData.IsXRole σ.1) l w = 0) →
      (∀ l, famP F (fun σ => ¬ MLBogData.IsXRole σ.1) l w = 0) → φe w = ψe w := by
    intro w hw hα' hβ'
    rw [zeroSet_nzVar] at hw
    have h1 := hφ1 w hw ((hQx w).1 hα')
    have h2 := hφ2 w hw ((hQy w).1 hβ')
    have hr := hres w (fun j => by fin_cases j; exacts [h1.1, h1.2, h2.2, h2.1])
    have key : (φ (x + a) w - φ x w) - (φ (y + a) w - φ y w) =
        ∑ j : Fin 4, ((-1 : ℤ) ^ (j : ℕ)) • φ (![x + a, x, y, y + a] j) w := by
      simp [Fin.sum_univ_four]
      abel
    rw [hr] at key
    exact sub_eq_zero.1 key
  have key := hC₁ p G H d.I _ _ _ (nzVar W) hVV (famP F (fun σ => MLBogData.IsXRole σ.1)) (hα _)
    (famP F (fun σ => ¬ MLBogData.IsXRole σ.1)) (hα _) η₂ hη₂0 hthr
  obtain ⟨θ, hθ, hθ1, hθ2, -⟩ := key (by
    rcases hgood with ⟨hIne, hGT⟩ | ⟨hIu, t₂, hGTu⟩
    · have hcn : (d.I)ᶜ.Nonempty := by
        by_contra hn
        apply hIne
        refine Finset.eq_univ_of_forall fun κ => ?_
        by_contra hk
        exact hn ⟨κ, Finset.mem_compl.2 hk⟩
      refine Or.inl ⟨hcn, fun κ hκ => ?_⟩
      set 𝒞 : Finset (Fin 1 × Fin 4 → Fin r → ZMod p) :=
        Finset.univ.filter (fun c => ∃ ρ, c ρ ∉ lamSpan lam (rolePt q₁ ρ)) with h𝒞
      have hbadc : ∀ c ∈ 𝒞, ((Finset.univ.filter fun π : G κ × G κ => ¬ IsQuasirandomWrt p η
          (fun w => ∑ ρ, comb (d.α (rolePt q₁ ρ)) (c ρ) w) (d.Dslice a x y κ π.1 π.2)).card : ℝ) ≤
            η * (Fintype.card (G κ) : ℝ) ^ 2 := by
        intro c hc
        rw [h𝒞, Finset.mem_filter] at hc
        obtain ⟨-, ⟨i, κ'⟩, hρ⟩ := hc
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rw [hq₁, MLBogData.roleForm_one_eq a x y c]
        refine hGT (c (0, 0)) (c (0, 1)) (c (0, 2)) (c (0, 3)) ?_ κ hκ
        fin_cases κ'
        exacts [Or.inl hρ, Or.inr (Or.inl hρ), Or.inr (Or.inr (Or.inl hρ)), Or.inr (Or.inr (Or.inr hρ))]
      have hsub : (Finset.univ.filter fun π : G κ × G κ => ¬ IsQuasirandomMapWrt p η₂
          (Fin.append (famP F (fun σ => MLBogData.IsXRole σ.1)) (famP F (fun σ => ¬ MLBogData.IsXRole σ.1)))
          (pairMap (nzVar W) κ π.1 π.2)) ⊆ 𝒞.biUnion (fun c => Finset.univ.filter fun π : G κ × G κ =>
            ¬ IsQuasirandomWrt p η (fun w => ∑ ρ, comb (d.α (rolePt q₁ ρ)) (c ρ) w) (d.Dslice a x y κ π.1 π.2)) := by
        intro π hπ
        rw [Finset.mem_filter] at hπ
        obtain ⟨-, hπ⟩ := hπ
        rw [Finset.mem_biUnion]
        by_contra hno
        push Not at hno
        apply hπ
        refine isQuasirandomMapWrt_famP F _ (pairMap (nzVar W) κ π.1 π.2) η₂ fun u hu =>
          MLBogData.isQR_Fall d sp q₁ _ (d.Dslice a x y κ π.1 π.2) η₂ (fun c hc => ?_) (fun g hg => ?_) u hu
        · have hc' : c ∈ 𝒞 := by rw [h𝒞, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩
          have := hno c hc'
          rw [Finset.mem_filter] at this
          push Not at this
          exact quasirandom_mono (this (Finset.mem_univ _)) hη₁₂
        · obtain ⟨gD, gR, hD, hR, hs⟩ :=
            MLBogData.linFn_pair_Dtil hκ π.1 π.2 (linFn_pairMap_nzVar W π.1 π.2 hg)
          exact ⟨gD, gR, hD, d.lamRole_one hR, hs⟩
      have hcard𝒞 : (𝒞.card : ℝ) ≤ (p : ℝ) ^ (4 * r) := by
        have h1 : 𝒞.card ≤ Fintype.card (Fin 1 × Fin 4 → Fin r → ZMod p) := Finset.card_le_univ _
        have h2 : Fintype.card (Fin 1 × Fin 4 → Fin r → ZMod p) = (p ^ r) ^ 4 := by
          simp [ZMod.card]
        have h3 : (𝒞.card : ℝ) ≤ (((p ^ r) ^ 4 : ℕ) : ℝ) := by exact_mod_cast h2 ▸ h1
        refine h3.trans (le_of_eq ?_)
        push_cast
        rw [← pow_mul, mul_comm]
      calc ((Finset.univ.filter fun π : G κ × G κ => ¬ IsQuasirandomMapWrt p η₂
              (Fin.append (famP F (fun σ => MLBogData.IsXRole σ.1)) (famP F (fun σ => ¬ MLBogData.IsXRole σ.1)))
              (pairMap (nzVar W) κ π.1 π.2)).card : ℝ)
          ≤ ((𝒞.biUnion (fun c => Finset.univ.filter fun π : G κ × G κ =>
            ¬ IsQuasirandomWrt p η (fun w => ∑ ρ, comb (d.α (rolePt q₁ ρ)) (c ρ) w)
              (d.Dslice a x y κ π.1 π.2))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ c ∈ 𝒞, ((Finset.univ.filter fun π : G κ × G κ => ¬ IsQuasirandomWrt p η
              (fun w => ∑ ρ, comb (d.α (rolePt q₁ ρ)) (c ρ) w) (d.Dslice a x y κ π.1 π.2)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ 𝒞, η * (Fintype.card (G κ) : ℝ) ^ 2 := Finset.sum_le_sum hbadc
        _ = (𝒞.card : ℝ) * (η * (Fintype.card (G κ) : ℝ) ^ 2) := by simp
        _ ≤ (p : ℝ) ^ (4 * r) * (η * (Fintype.card (G κ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard𝒞 (by positivity)
        _ = η₂ * (Fintype.card (G κ) : ℝ) ^ 2 := by rw [hη₂]; ring
    · refine Or.inr ⟨hIu, ?_⟩
      refine isQuasirandomMapWrt_famP F _ (nzVar W) η₂ fun u hu =>
        MLBogData.isQR_Fall d sp q₁ (nzVar W)
          (piVar fun i : Fin 2 => d.Dpair (![(a, x, y), t₂] i).1 (![(a, x, y), t₂] i).2.1 (![(a, x, y), t₂] i).2.2) η₂
          (fun c hc => quasirandom_mono (MLBogData.qr_of_goodTuple_two _ t₂ hGTu c hc) hη₁₂)
          (fun g hg => ?_) u hu
      obtain ⟨gD, gR, hD, hR, hs⟩ := hWdec g (LinFn.of_nzVar hg)
      exact ⟨gD, gR, MLBogData.linFn_piVar_zero hD, hR, hs⟩) φe ψe hMLφ hMLψ hagree
  refine ⟨θ, ?_, ?_, ?_⟩
  · rw [← zeroSet_nzVar W]; exact hθ
  · intro w hw hQ
    exact hθ1 w (by rwa [zeroSet_nzVar]) ((hQx w).2 hQ)
  · intro w hw hQ
    exact hθ2 w (by rwa [zeroSet_nzVar]) ((hQy w).2 hQ)

end Exists

end RestrictedAPInverse.Mil26F
