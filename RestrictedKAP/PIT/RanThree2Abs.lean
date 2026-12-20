module

public import RestrictedKAP.PIT.RanThree2Reg

/-!
# Arity three, dual form: assembly of the stages (the abstract halving)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module

section Abs

variable {F : Type} [Field F] [Fintype F] {G : Fin 3 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module F (G i)] [∀ i, FiniteDimensional F (G i)] {ι : Type} [Fintype ι]

theorem cdim_iInf_le {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V : Submodule F E) {n : ℕ} (f : Fin n → Submodule F E) :
    cdim V (⨅ k, f k) ≤ ∑ k, cdim V (f k) := by
  classical
  have key : ∀ s : Finset (Fin n), cdim V (s.inf f) ≤ ∑ k ∈ s, cdim V (f k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [cdim_top]
    | insert a s ha ih =>
      rw [Finset.inf_insert, Finset.sum_insert ha]
      exact (cdim_inf_le V _ _).trans (Nat.add_le_add_left ih _)
  have := key Finset.univ
  rwa [Finset.inf_univ_eq_iInf] at this

theorem cd_chain {Y Y' Y'' : Box F G} (h : ∀ j, Y'' j ≤ Y' j) : cd Y Y'' ≤ cd Y Y' + cd Y' Y'' := by
  unfold cd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := cdim_chain (Y j) (Y' j) (Y'' j)
  rwa [inf_eq_left.2 (h j)] at this

theorem cd_box1_le {Λ : Type} (Y₀ : Box F G) (K : Λ → Box F G) {n : ℕ} (t : Fin 3 → Fin n → Λ)
    (R : ℕ) (hK : ∀ s k, cdim (Y₀ s) (K (t s k) s) ≤ R) : cd Y₀ (box1 Y₀ K t) ≤ 3 * (n * R) := by
  have key : ∀ s, cdim (Y₀ s) (box1 Y₀ K t s) ≤ n * R := fun s => by
    unfold box1
    rw [cdim_inf_self']
    refine (cdim_iInf_le _ _).trans ?_
    calc ∑ k, cdim (Y₀ s) (K (t s k) s) ≤ ∑ _k : Fin n, R := Finset.sum_le_sum fun k _ => hK s k
      _ = n * R := by simp
  unfold cd
  rw [Fin.sum_univ_three]
  have := key 0; have := key 1; have := key 2
  omega

theorem cd_shiftBox_le {Λ : Type} (Y : Box F G) (K : Λ → Box F G) (i : Fin 3) {n : ℕ}
    (t : Fin n → Λ) (a : Λ) (R : ℕ) (hK : ∀ k j, cdim (Y j) (K (t k) j) ≤ R)
    (hKa : ∀ j, cdim (Y j) (K a j) ≤ R) : cd Y (shiftBox Y K i t a) ≤ (n + 2) * R := by
  have key : ∀ j, cdim (Y j) (shiftBox Y K i t a j) ≤ if j = i then n * R else R := fun j => by
    unfold shiftBox
    rw [cdim_inf_self']
    by_cases hj : j = i
    · subst hj
      simp only [if_true]
      refine (cdim_iInf_le _ _).trans ?_
      calc ∑ k, cdim (Y j) (K (t k) j) ≤ ∑ _k : Fin n, R := Finset.sum_le_sum fun k _ => hK k j
        _ = n * R := by simp
    · simp only [hj, if_false]
      exact hKa j
  unfold cd
  rw [Fin.sum_univ_three]
  have h0 := key 0; have h1 := key 1; have h2 := key 2
  have e : (n + 2) * R = n * R + R + R := by ring
  rw [e]
  generalize n * R = q at *
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [if_pos rfl] at h0
    rw [if_neg (by decide)] at h1 h2
    omega
  · rw [if_pos rfl] at h1
    rw [if_neg (by decide)] at h0 h2
    omega
  · rw [if_pos rfl] at h2
    rw [if_neg (by decide)] at h0 h1
    omega

section SysSlope

variable {Λ : Type} [AddCommGroup Λ] {S : Sys F G ι} {T : Λ → (∀ i, G i) → F} {Y₀ : Box F G}
  {R₀ : ℕ}

/-- The old labels inside the system after stage 1. -/
def oldLab (𝔗 : Tab1 S T Y₀ R₀) (a : Fin 3 → Λ) (u : Fin 3) :
    Submodule F (ι ⊕ (Fin 3 × Fin R₀) → F) :=
  (𝔗.sys a).supp u ⊓ LinearMap.ker (LinearMap.funLeft F F (Sum.inr : Fin 3 × Fin R₀ → _))

theorem oldLab_finrank (𝔗 : Tab1 S T Y₀ R₀) (a : Fin 3 → Λ) (u : Fin 3) :
    finrank F ((𝔗.sys a).supp u) ≤ finrank F (oldLab 𝔗 a u) + 3 * R₀ := by
  have h1 := cdim_ker ((𝔗.sys a).supp u)
    (LinearMap.funLeft F F (Sum.inr : Fin 3 × Fin R₀ → ι ⊕ (Fin 3 × Fin R₀)))
  have h2 := cdim_add ((𝔗.sys a).supp u)
    (LinearMap.ker (LinearMap.funLeft F F (Sum.inr : Fin 3 × Fin R₀ → ι ⊕ (Fin 3 × Fin R₀))))
  have h3 := Submodule.finrank_le (((𝔗.sys a).supp u).map
    (LinearMap.funLeft F F (Sum.inr : Fin 3 × Fin R₀ → ι ⊕ (Fin 3 × Fin R₀))))
  rw [Module.finrank_fintype_fun_eq_card] at h3
  simp only [Fintype.card_prod, Fintype.card_fin] at h3
  unfold oldLab
  rw [inf_comm]
  omega

theorem Tab1.sys_slope (𝔗 : Tab1 S T Y₀ R₀) (a : Fin 3 → Λ) {L : ℝ}
    (hs : S.Slope S.supp Y₀ L) : (𝔗.sys a).Slope (oldLab 𝔗 a) Y₀ L := by
  intro u W hW hpos
  set ℓ : (ι ⊕ (Fin 3 × Fin R₀) → F) →ₗ[F] (ι → F) := LinearMap.funLeft F F Sum.inl with hℓ
  have hℓa : ∀ c j, ℓ c j = c (Sum.inl j) := fun c j => rfl
  have hWr : ∀ c ∈ W, ∀ sk, c (Sum.inr sk) = 0 := fun c hc sk => by
    have h2 : c ∈ LinearMap.ker (LinearMap.funLeft F F
        (Sum.inr : Fin 3 × Fin R₀ → ι ⊕ (Fin 3 × Fin R₀))) := (hW hc).2
    rw [LinearMap.mem_ker] at h2
    exact congrFun h2 sk
  have hker : LinearMap.ker ℓ ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro c ⟨hc1, hc2⟩
    rw [Submodule.mem_bot]
    have hc1' : ℓ c = 0 := hc1
    funext idx
    rcases idx with j | sk
    · exact congrFun hc1' j
    · exact hWr c hc2 sk
  have hfr : finrank F ↥(W.map ℓ) = finrank F ↥W := by
    have h1 := cdim_ker W ℓ
    have h2 := cdim_add W (LinearMap.ker ℓ)
    rw [hker, finrank_bot] at h2
    omega
  obtain ⟨c', hc', hN⟩ := hs u (W.map ℓ) (by
    rintro _ ⟨c, hc, rfl⟩
    rw [Sys.mem_supp]
    intro j hj
    rw [hℓa]
    exact ((𝔗.sys a).mem_supp u c).1 (hW hc).1 (Sum.inl j) hj) (by rw [hfr]; exact hpos)
  obtain ⟨c, hc, rfl⟩ := hc'
  refine ⟨c, hc, fun N hNv => ?_⟩
  have := hN N (fun x hx hy => by
    rw [← hNv x hx hy]
    show ∑ j, ℓ c j * S.φ j x = ∑ idx, c idx * (𝔗.sys a).φ idx x
    rw [Fintype.sum_sum_type]
    have : ∑ sk : Fin 3 × Fin R₀, c (Sum.inr sk) * (𝔗.sys a).φ (Sum.inr sk) x = 0 :=
      Finset.sum_eq_zero fun sk _ => by rw [hWr c hc sk, zero_mul]
    rw [this, add_zero]
    rfl)
  rwa [hfr] at this

end SysSlope

section Core

variable {Λ : Type} [AddCommGroup Λ] [Module F Λ] {S : Sys F G ι} {T : Λ → (∀ i, G i) → F}
  {Y₀ : Box F G} {R₀ : ℕ}

/-- The decoded output: the anchors of stage 1 (which determine the new binary factors), the
final box (which determines the new unary factors) and the final presentations. -/
structure FinOut (𝔗 : Tab1 S T Y₀ R₀) where
  a : Fin 3 → Λ
  Yf : Box F G
  hYf : ∀ u, Yf u ≤ Y₀ u
  τ : Λ → ∀ u, G u →ₗ[F] (ι ⊕ (Fin 3 × Fin R₀) → F)
  N : Λ → Box F G
  good : Λ → Prop
  van : ∀ h, good h → ∀ x, InBox (N h) x → InBox Yf x → T h x = (𝔗.sys a).Phi (τ h) x

/-- **The abstract halving at arity three** (stage 1, regularization, two shift stages), with the
decoder as a function of the training tuples and anchors. -/
theorem abs_core (hF : 3 ≤ Fintype.card F) (hTadd : ∀ a b x, T (a + b) x = T a x + T b x)
    (hTlin : ∀ a i x, IsLinearMap F (fun y => T a (Function.update x i y)))
    {L₀ Ls β : ℝ} (hβ : 0 < β) (hLs : 6 ≤ Ls) (hL₀ : 18 * Ls ≤ L₀)
    (hs : S.Slope S.supp Y₀ L₀) (𝔗 : Tab1 S T Y₀ R₀) (n : ℕ) (hn : n = ⌈1 / β⌉₊ + 1) :
    ∃ dec : (Fin 3 → Fin n → Λ) → (Fin 3 → Λ) → (Fin n → Λ) → Λ → (Fin n → Λ) → Λ → FinOut 𝔗,
      ∀ (𝒦 : Submodule F Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, 𝔗.has h) →
        ∃ t1 a1 t2 a2 t3 a3, (∀ k s, t1 s k ∈ 𝒦) ∧ (∀ s, a1 s ∈ 𝒦) ∧ (∀ k, t2 k ∈ 𝒦) ∧ a2 ∈ 𝒦 ∧
          (∀ k, t3 k ∈ 𝒦) ∧ a3 ∈ 𝒦 ∧
          (∀ h ∈ 𝒦, (dec t1 a1 t2 a2 t3 a3).good h) ∧
          (cd Y₀ (dec t1 a1 t2 a2 t3 a3).Yf : ℝ) ≤ (6 * n + 36 * (n + 2) + 54 * Ls) * R₀ ∧
          ∑ h : 𝒦, (cd (dec t1 a1 t2 a2 t3 a3).Yf ((dec t1 a1 t2 a2 t3 a3).N h) : ℝ) ≤
            Fintype.card 𝒦 *
              ((255 * β + 2646 / (L₀ - 2) + (5832 + 72 * (n + 2)) / Ls) * R₀) := by
  classical
  subst hn
  have hL₀5 : 5 ≤ L₀ := by linarith
  have hLs0 : 0 < Ls := by linarith
  have h1 : ∀ (t1 : Fin 3 → Fin (⌈1 / β⌉₊ + 1) → Λ) (a1 : Fin 3 → Λ),
      ∃ 𝔗' : Tab (𝔗.sys a1) (𝔗.sys a1).supp T V2 (box1 Y₀ 𝔗.K t1) (12 * R₀),
        Stage1Spec L₀ a1 𝔗 𝔗' := fun t1 a1 => Tab1.stage hs hL₀5 hTadd 𝔗 t1 a1
  choose 𝔗₂ h𝔗₂ using h1
  have hreg : ∀ (t1 : Fin 3 → Fin (⌈1 / β⌉₊ + 1) → Λ) (a1 : Fin 3 → Λ),
      ∃ (Yr : Box F G) (𝒬 : Fin 3 → Submodule F (ι ⊕ (Fin 3 × Fin R₀) → F))
        (π : Fin 3 → (ι ⊕ (Fin 3 × Fin R₀) → F) →ₗ[F] (ι ⊕ (Fin 3 × Fin R₀) → F)),
        (∀ u, Yr u ≤ box1 Y₀ 𝔗.K t1 u) ∧ (∀ u, 𝒬 u ≤ (𝔗.sys a1).supp u) ∧
        (∀ u c, c ∈ (𝔗.sys a1).supp u → π u c ∈ 𝒬 u ∧
          ∀ x, InBox Yr x → (𝔗.sys a1).Qf (c - π u c) x = 0) ∧
        (𝔗.sys a1).Slope 𝒬 Yr Ls ∧
        (cd (box1 Y₀ 𝔗.K t1) Yr : ℝ) ≤ cd Y₀ (box1 Y₀ 𝔗.K t1) +
          6 * Ls * ∑ _u : Fin 3, ((3 * R₀ : ℕ) : ℝ) := fun t1 a1 =>
    regularize_all hF (𝔗.sys a1) Y₀ (box1 Y₀ 𝔗.K t1) (fun u => inf_le_left) (oldLab 𝔗 a1)
      (fun u => inf_le_left) (fun _ => 3 * R₀) (oldLab_finrank 𝔗 a1) (𝔗.sys_slope a1 hs)
      (by linarith) hL₀ (by linarith)
  choose Yr 𝒬 π hYr h𝒬 hπ hslope hcdr using hreg
  have h2 : ∀ (t1 : Fin 3 → Fin (⌈1 / β⌉₊ + 1) → Λ) (a1 : Fin 3 → Λ),
      ∃ 𝔗' : Tab (𝔗.sys a1) (𝒬 t1 a1) T V2 (Yr t1 a1) (12 * R₀),
        𝔗'.has = (𝔗₂ t1 a1).has ∧ 𝔗'.N = (𝔗₂ t1 a1).N ∧ 𝔗'.K = (𝔗₂ t1 a1).K := fun t1 a1 =>
    Tab.reg (𝔗.sys a1) (hYr t1 a1) (h𝒬 t1 a1) (π t1 a1) (hπ t1 a1) (𝔗₂ t1 a1)
  choose 𝔗₂' h𝔗₂' using h2
  have hV2mono : ∀ P Q : Fin 3 → Prop, (∀ j, P j → Q j) → V2 P → V2 Q :=
    fun P Q h ⟨i, j, hij, hi, hj⟩ => ⟨i, j, hij, h i hi, h j hj⟩
  have h3 : ∀ (t1 : Fin 3 → Fin (⌈1 / β⌉₊ + 1) → Λ) (a1 : Fin 3 → Λ)
      (t2 : Fin (⌈1 / β⌉₊ + 1) → Λ) (a2 : Λ),
      ∃ 𝔗' : Tab (𝔗.sys a1) (𝒬 t1 a1) T (fun P => V2 (fun j => j = 0 ∨ P j))
        (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (2 * (12 * R₀)),
        ShiftSpec (Yr t1 a1) Ls 0 a2 (𝔗₂' t1 a1) 𝔗' := fun t1 a1 t2 a2 =>
    Tab.shift (𝔗.sys a1) (h𝒬 t1 a1) (hslope t1 a1) (by linarith) hTadd hTlin hV2mono
      (fun P h => h) 0 ⟨1, 2, by decide, by decide, by decide⟩ (fun j => le_rfl)
      (𝔗₂' t1 a1) t2 a2
  choose 𝔗₃ h𝔗₃ using h3
  have h4 : ∀ (t1 : Fin 3 → Fin (⌈1 / β⌉₊ + 1) → Λ) (a1 : Fin 3 → Λ)
      (t2 : Fin (⌈1 / β⌉₊ + 1) → Λ) (a2 : Λ) (t3 : Fin (⌈1 / β⌉₊ + 1) → Λ) (a3 : Λ),
      ∃ 𝔗' : Tab (𝔗.sys a1) (𝒬 t1 a1) T
        (fun P => V2 (fun j => j = 0 ∨ (j = 1 ∨ P j)))
        (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (𝔗₃ t1 a1 t2 a2).K 1 t3 a3)
        (2 * (2 * (12 * R₀))),
        ShiftSpec (Yr t1 a1) Ls 1 a3 (𝔗₃ t1 a1 t2 a2) 𝔗' := fun t1 a1 t2 a2 t3 a3 =>
    Tab.shift (𝔗.sys a1) (h𝒬 t1 a1) (hslope t1 a1) (by linarith) hTadd hTlin
      (𝒰 := fun P => V2 (fun j => j = 0 ∨ P j))
      (fun P Q h hP => hV2mono _ _ (fun j hj => hj.imp id (h j)) hP)
      (fun P hP => hV2mono _ _ (fun j hj => Or.inr hj) hP) 1
      ⟨0, 2, by decide, Or.inl rfl, Or.inr (by decide)⟩ (fun j => shiftBox_le _ _ _ _ _ j)
      (𝔗₃ t1 a1 t2 a2) t3 a3
  choose 𝔗₄ h𝔗₄ using h4
  refine ⟨fun t1 a1 t2 a2 t3 a3 =>
    { a := a1
      Yf := shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (𝔗₃ t1 a1 t2 a2).K 1 t3 a3
      hYf := fun u => (shiftBox_le _ _ _ _ _ u).trans ((shiftBox_le _ _ _ _ _ u).trans
        ((hYr t1 a1 u).trans inf_le_left))
      τ := (𝔗₄ t1 a1 t2 a2 t3 a3).τ
      N := (𝔗₄ t1 a1 t2 a2 t3 a3).N
      good := (𝔗₄ t1 a1 t2 a2 t3 a3).has
      van := fun h hh x hN hY => (𝔗₄ t1 a1 t2 a2 t3 a3).van h hh x hN hY
        ⟨0, 1, by decide, Or.inl rfl, Or.inr (Or.inl rfl)⟩ }, ?_⟩
  intro 𝒦 _ h𝒦
  obtain ⟨t1, a1, ht1, ha1, hm1⟩ := 𝔗.stage_mean hL₀5 𝒦 h𝒦 β hβ
  have E2 := hm1 _ (𝔗₂ t1 a1) (h𝔗₂ t1 a1)
  have has2 : ∀ h ∈ 𝒦, (𝔗₂ t1 a1).has h := fun h hh => ((h𝔗₂ t1 a1).1 h).2
    ⟨h𝒦 h hh, fun s => ⟨h𝒦 _ (ha1 s), h𝒦 _ (𝒦.add_mem hh (ha1 s))⟩⟩
  obtain ⟨hhas, hN, hK⟩ := h𝔗₂' t1 a1
  have has2' : ∀ h ∈ 𝒦, (𝔗₂' t1 a1).has h := fun h hh => by rw [hhas]; exact has2 h hh
  obtain ⟨t2, a2, ht2, ha2, hm2⟩ := Tab.shift_mean (𝒰' := fun P => V2 (fun j => j = 0 ∨ P j))
    (R' := 2 * (12 * R₀)) (Yr t1 a1) hLs 0 (𝔗₂' t1 a1) 𝒦 has2' β hβ
  have E3 := hm2 (𝔗₃ t1 a1 t2 a2) (h𝔗₃ t1 a1 t2 a2)
  have has3 : ∀ h ∈ 𝒦, (𝔗₃ t1 a1 t2 a2).has h := fun h hh => ((h𝔗₃ t1 a1 t2 a2).1 h).2
    ⟨has2' h hh, has2' _ ha2, has2' _ (𝒦.add_mem hh ha2)⟩
  obtain ⟨t3, a3, ht3, ha3, hm3⟩ := Tab.shift_mean
    (𝒰' := fun P => V2 (fun j => j = 0 ∨ (j = 1 ∨ P j)))
    (R' := 2 * (2 * (12 * R₀))) (Yr t1 a1) hLs 1 (𝔗₃ t1 a1 t2 a2) 𝒦 has3 β hβ
  have E4 := hm3 (𝔗₄ t1 a1 t2 a2 t3 a3) (h𝔗₄ t1 a1 t2 a2 t3 a3)
  have has4 : ∀ h ∈ 𝒦, (𝔗₄ t1 a1 t2 a2 t3 a3).has h := fun h hh =>
    ((h𝔗₄ t1 a1 t2 a2 t3 a3).1 h).2 ⟨has3 h hh, has3 _ ha3, has3 _ (𝒦.add_mem hh ha3)⟩
  refine ⟨t1, a1, t2, a2, t3, a3, fun k s => ht1 s k, ha1, ht2, ha2, ht3, ha3, has4, ?_, ?_⟩
  · -- the unary cost
    have c1 : cd Y₀ (box1 Y₀ 𝔗.K t1) ≤ 3 * ((⌈1 / β⌉₊ + 1) * R₀) :=
      cd_box1_le Y₀ 𝔗.K t1 R₀ (fun s k => (cdim_le_quot _ _).trans (𝔗.hK _ (h𝒦 _ (ht1 s k)) s))
    have c2 := hcdr t1 a1
    have c3 : cd (Yr t1 a1) (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) ≤
        (⌈1 / β⌉₊ + 1 + 2) * (12 * R₀) :=
      cd_shiftBox_le _ _ 0 t2 a2 (12 * R₀) (fun k j => (𝔗₂' t1 a1).hK _ (has2' _ (ht2 k)) j)
        (fun j => (𝔗₂' t1 a1).hK _ (has2' _ ha2) j)
    have c4 : cd (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
        (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (𝔗₃ t1 a1 t2 a2).K 1 t3 a3) ≤
        (⌈1 / β⌉₊ + 1 + 2) * (2 * (12 * R₀)) :=
      cd_shiftBox_le _ _ 1 t3 a3 (2 * (12 * R₀))
        (fun k j => (𝔗₃ t1 a1 t2 a2).hK _ (has3 _ (ht3 k)) j)
        (fun j => (𝔗₃ t1 a1 t2 a2).hK _ (has3 _ ha3) j)
    have d1 := cd_chain (Y := Y₀) (Y' := shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
      (Y'' := shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (𝔗₃ t1 a1 t2 a2).K 1 t3 a3)
      (fun j => shiftBox_le _ _ _ _ _ j)
    have d2 := cd_chain (Y := Y₀) (Y' := Yr t1 a1)
      (Y'' := shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (fun j => shiftBox_le _ _ _ _ _ j)
    have d3 := cd_chain (Y := Y₀) (Y' := box1 Y₀ 𝔗.K t1) (Y'' := Yr t1 a1) (hYr t1 a1)
    have r1 : (cd Y₀ (box1 Y₀ 𝔗.K t1) : ℝ) ≤ 3 * (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) * R₀) := by
      exact_mod_cast c1
    have r3 : (cd (Yr t1 a1) (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) : ℝ) ≤
        (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 2) * (12 * R₀) := by exact_mod_cast c3
    have r4 : (cd (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
        (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (𝔗₃ t1 a1 t2 a2).K 1 t3 a3) : ℝ) ≤
        (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 2) * (2 * (12 * R₀)) := by exact_mod_cast c4
    have e1 : (cd Y₀ (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
        (𝔗₃ t1 a1 t2 a2).K 1 t3 a3) : ℝ) ≤ cd Y₀ (box1 Y₀ 𝔗.K t1) +
        cd (box1 Y₀ 𝔗.K t1) (Yr t1 a1) +
        cd (Yr t1 a1) (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) +
        cd (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
          (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (𝔗₃ t1 a1 t2 a2).K 1 t3 a3) := by
      exact_mod_cast (by omega : cd Y₀ (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
        (𝔗₃ t1 a1 t2 a2).K 1 t3 a3) ≤ cd Y₀ (box1 Y₀ 𝔗.K t1) +
        cd (box1 Y₀ 𝔗.K t1) (Yr t1 a1) +
        cd (Yr t1 a1) (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) +
        cd (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
          (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) (𝔗₃ t1 a1 t2 a2).K 1 t3 a3))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at c2
    push_cast at c2 r1 r3 r4 ⊢
    show (cd Y₀ (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
      (𝔗₃ t1 a1 t2 a2).K 1 t3 a3) : ℝ) ≤ _
    nlinarith
  · -- the mean codimension
    have E2' : ∑ h : 𝒦, (cd (Yr t1 a1) ((𝔗₂' t1 a1).N h) : ℝ) ≤
        Fintype.card 𝒦 * (3 * β * R₀ + 54 * R₀ / (L₀ - 2)) := by
      refine le_trans (Finset.sum_le_sum fun h _ => ?_) E2
      rw [hN]
      exact_mod_cast cd_mono_left (hYr t1 a1) _
    have z : cd (Yr t1 a1) (Yr t1 a1) = 0 := Finset.sum_eq_zero fun i _ => cdim_of_le le_rfl
    rw [z] at E3
    have c3 : cd (Yr t1 a1) (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) ≤
        (⌈1 / β⌉₊ + 1 + 2) * (12 * R₀) :=
      cd_shiftBox_le _ _ 0 t2 a2 (12 * R₀) (fun k j => (𝔗₂' t1 a1).hK _ (has2' _ (ht2 k)) j)
        (fun j => (𝔗₂' t1 a1).hK _ (has2' _ ha2) j)
    have r3 : (cd (Yr t1 a1) (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) : ℝ) ≤
        (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 2) * (12 * R₀) := by exact_mod_cast c3
    have q : 6 * ((cd (Yr t1 a1) (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2) : ℝ) +
        9 * ((2 * (12 * R₀) : ℕ) : ℝ)) / Ls ≤
        6 * ((((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 2) * (12 * R₀) + 9 * ((2 * (12 * R₀) : ℕ) : ℝ)) / Ls := by
      gcongr
    have hL2 : L₀ - 2 ≠ 0 := by linarith
    have hfin : 7 * (7 * ((Fintype.card 𝒦 : ℝ) * (3 * β * R₀ + 54 * R₀ / (L₀ - 2))) +
        Fintype.card 𝒦 * (β * ((12 * R₀ : ℕ) : ℝ) + 6 * (((0 : ℕ) : ℝ) +
          9 * ((12 * R₀ : ℕ) : ℝ)) / Ls)) +
        Fintype.card 𝒦 * (β * ((2 * (12 * R₀) : ℕ) : ℝ) +
          6 * ((((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 2) * (12 * R₀) +
            9 * ((2 * (12 * R₀) : ℕ) : ℝ)) / Ls) =
        Fintype.card 𝒦 * ((255 * β + 2646 / (L₀ - 2) +
          (5832 + 72 * (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 2)) / Ls) * R₀) := by
      push_cast
      field_simp
      ring
    have hκ : (0 : ℝ) ≤ Fintype.card 𝒦 := Nat.cast_nonneg _
    have q' := mul_le_mul_of_nonneg_left (add_le_add_left q (β * ((2 * (12 * R₀) : ℕ) : ℝ))) hκ
    show ∑ h : 𝒦, (cd (shiftBox (shiftBox (Yr t1 a1) (𝔗₂' t1 a1).K 0 t2 a2)
      (𝔗₃ t1 a1 t2 a2).K 1 t3 a3) ((𝔗₄ t1 a1 t2 a2 t3 a3).N h) : ℝ) ≤ _
    rw [← hfin]
    linarith

end Core

end Abs

end RestrictedKAP.PIT.RanSteps.Three
