module

public import RestrictedKAP.PIT.UH4TableB

/-!
# One label of a stage ([U, Proposition 6.1] at `d = 4`), for the three types

[U] = `halving_UH.tex`.  No `sorry`.

`pair2`, `pair3`, `pair4`: for the types `{12, 34}`, `{13, 24}`, `{14, 23}` (shift block `A = 12`,
`13`, `14`) and a triangle of rows `r_h, r_a, r_b` (`T_b = T_h + T_a`, cap `R`) of a list `𝔏`
strong at `L ≥ 12 ω_*²`: the cleaning of the triangle (`tri_clean`) and `stage_clean`,
`stage_clean_1324`, `stage_clean_1423` give a box `X ≤ Y(𝔏)`, `codim ≤ 4 a R`
(`a ≥ 36 ω_* + 24`), depending on the triangle only, such that for every space
`I ⊇ 𝒬^A(𝔏) + van X` (the fixed forms on `A`, the training span and the moving ideals), every
list `𝔏' ⊇ 𝔏` containing the moving supports of the anchor `a`, and every box `N` on the slots
of `A` with `I ≤ 𝒬^A(𝔏') + van (X ⊓ N)`, there is a row of `h` for `𝔏'` on the box `X ⊓ N`
without the moving term of the type, with

`m'_h ≤ m_h + C (m_h + m_a + m_b) + 3 C a R / ⌊L⌋ + 𝔤`,   `𝔤 = dim (Ū_h ∩ Ū_b)` modulo `I`,

`C = 110770570550875`.  This is [U, (15)]; the new fixed forms are `f ∈ I ⊗ W_{A'}` (fixed
forms of `𝔏'` modulo `van`) and `f' ∈ W_A ⊗ (𝒬^{A'}(𝔏) + U_a^{A'})`; no new moving term is
created ([U, §8.3]).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.UH4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S5 RestrictedKAP.PIT.Thm14.S5.Transfer

section Aux

variable {F : Type} [Field F] {C P E X : Type} [AddCommGroup C] [Module F C] [AddCommGroup P]
  [Module F P] [AddCommGroup E] [Module F E] [AddCommGroup X] [Module F X]

theorem mem_tri2 {S : Submodule F E} {f g h : C →ₗ[F] P →ₗ[F] E} (hf : ∀ c q, f c q ∈ S)
    (hg : ∀ c q, g c q ∈ S) (hh : ∀ c q, h c q ∈ S) : ∀ c q, (f + g - h) c q ∈ S := fun c q => by
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (hf c q) (hg c q)) (hh c q)

theorem mem_tri1 {S : Submodule F E} {f g h : X →ₗ[F] E} (hf : ∀ x, f x ∈ S)
    (hg : ∀ x, g x ∈ S) (hh : ∀ x, h x ∈ S) : ∀ x, (f + g - h) x ∈ S := fun x => by
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (hf x) (hg x)) (hh x)

theorem mem_add2 {S : Submodule F E} {f g : C →ₗ[F] P →ₗ[F] E} (hf : ∀ c q, f c q ∈ S)
    (hg : ∀ c q, g c q ∈ S) : ∀ c q, (f + g) c q ∈ S := fun c q => by
  simp only [LinearMap.add_apply]
  exact Submodule.add_mem _ (hf c q) (hg c q)

/-- The numerical part of the cost bound of one label. -/
theorem cost_arith {l l' ρ fI fInt w cd n aR kh ka kb : ℕ} (hl : 1 ≤ l) (hl' : 866602 ≤ l')
    (hrank : l' * (ρ + fI) ≤ 110770570550875 * (l' * w + cd) + l' * fInt)
    (hloss : l * cd ≤ 3 * n) (hn : n ≤ aR) (hw : w ≤ kh + ka + kb) :
    ((kh + ρ : ℕ) : ℝ) ≤ kh + 110770570550875 * ((kh : ℝ) + ka + kb) +
      110770570550875 * (3 * (aR : ℝ)) / (l : ℝ) + ((fInt - fI : ℕ) : ℝ) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = fInt - fI := ⟨_, rfl⟩
  rw [← hg]
  have h0 : 110770570550875 * cd ≤ l' * (110770570550875 * cd) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h1 : l' * (ρ + fI) ≤ l' * (110770570550875 * w + 110770570550875 * cd + fInt) := by
    calc l' * (ρ + fI) ≤ 110770570550875 * (l' * w + cd) + l' * fInt := hrank
      _ = 110770570550875 * (l' * w) + 110770570550875 * cd + l' * fInt := by ring
      _ ≤ 110770570550875 * (l' * w) + l' * (110770570550875 * cd) + l' * fInt := by omega
      _ = l' * (110770570550875 * w + 110770570550875 * cd + fInt) := by ring
  have h2 : ρ + fI ≤ 110770570550875 * w + 110770570550875 * cd + fInt :=
    Nat.le_of_mul_le_mul_left h1 (by omega)
  have h3 : ρ ≤ 110770570550875 * w + 110770570550875 * cd + g := by omega
  have h3R : (ρ : ℝ) ≤ 110770570550875 * (w : ℝ) + 110770570550875 * (cd : ℝ) + (g : ℝ) := by
    exact_mod_cast h3
  have hwR : (w : ℝ) ≤ (kh : ℝ) + ka + kb := by exact_mod_cast hw
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcdR : (cd : ℝ) ≤ 3 * (aR : ℝ) / (l : ℝ) := by
    rw [le_div_iff₀ hlR]
    have : cd * l ≤ 3 * aR := by
      rw [mul_comm]
      exact hloss.trans (by omega)
    exact_mod_cast this
  have e : (110770570550875 : ℝ) * (3 * (aR : ℝ)) / (l : ℝ) =
      110770570550875 * (3 * (aR : ℝ) / (l : ℝ)) := by ring
  rw [e]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hwR (show (0 : ℝ) ≤ 110770570550875 by norm_num),
    mul_le_mul_of_nonneg_left hcdR (show (0 : ℝ) ≤ 110770570550875 by norm_num)]

end Aux

section Pair

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}

/-- **One label of the stage of the type `{12, 34}`** (see the file docstring). -/
theorem pair2 (hp3 : 3 ≤ p) {Ls ωs L : ℝ} (hreg : RegOK p 4 Ls ωs) (hLs : (866602 : ℝ) ≤ Ls)
    (hω : 1 ≤ ωs) (hL : 12 * ωs ^ 2 ≤ L) (hs : StrongList p L J φ)
    {Th Ta Tb : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hadd : Tb = Th + Ta) {R : ℕ}
    (rh : URow J φ Th R) (ra : URow J φ Ta R) (rb : URow J φ Tb R) (a : ℕ)
    (ha : 36 * ωs + 24 ≤ a) :
    ∃ X : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3), X.le (toBox4 (yBox J φ)) ∧
      cd4 (toBox4 (yBox J φ)) X ≤ 4 * (a * R) ∧
      ∀ I : Submodule (ZMod p) (Bil (ZMod p) (G 0) (G 1)),
        qS J φ 0 1 ⊔ van X.s1 X.s2 ≤ I →
      ∀ {m' : ℕ} (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
        ProperFactors p J' φ' → gens J φ ⊆ gens J' φ' →
        ∀ (N1 : Submodule (ZMod p) (G 0)) (N2 : Submodule (ZMod p) (G 1)) (R' : ℕ), R ≤ R' →
          cdim (yBox J φ 0) N1 + cdim (yBox J φ 1) N2 + 4 * (a * R) ≤ R' →
          I ≤ qS J' φ' 0 1 ⊔ van (X.s1 ⊓ N1) (X.s2 ⊓ N2) →
          ra.SupIn J' φ' →
          ∃ r' : URow J' φ' Th R', (∀ Z, rh.Lv Z → r'.Lv (insert 0 Z)) ∧
            ((r'.cost : ℕ) : ℝ) ≤ rh.cost +
              110770570550875 * ((rh.cost : ℝ) + ra.cost + rb.cost) +
              110770570550875 * (3 * ((a * R : ℕ) : ℝ)) / (⌊L⌋₊ : ℝ) +
              ((finrank (ZMod p) ↥((Submodule.span (ZMod p) (Set.range rh.u12) ⊔ I) ⊓
                (Submodule.span (ZMod p) (Set.range rb.u12) ⊔ I)) -
                finrank (ZMod p) ↥I : ℕ) : ℝ) := by
  classical
  have hLs0 : (0 : ℝ) ≤ Ls := by linarith
  have hL12 : (12 : ℝ) ≤ L := by nlinarith [sq_nonneg ωs]
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hl1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hl' : 866602 ≤ ⌊Ls⌋₊ := Nat.le_floor (by exact_mod_cast hLs)
  obtain ⟨m₁, J₁, φ₁, hs₁, n, hn, hcl, sh, sa, sb, bh, ba, bb⟩ :=
    tri_clean hreg hLs0 hω hL hL0 hs rh ra rb
  have hnR : n ≤ a * R := by
    have : (n : ℝ) ≤ ((a * R : ℕ) : ℝ) := by
      have h1 : 2 * (3 * (6 * (R : ℝ) * ωs + 4 * R)) = (36 * ωs + 24) * R := by ring
      rw [h1] at hn
      push_cast
      exact hn.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
    exact_mod_cast this
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, eE⟩ :=
    (rb.hE.sub rh.hE).sub ra.hE
  letI := f2
  letI := f3
  letI := f4
  obtain ⟨X, hXK, hloss, key⟩ := stage_clean (by rw [ZMod.card]; exact hp3)
    (fixedOf (slopes4_of_strong hL0 hs)) (fixedOf (slopes4_of_strong hLs0 hs₁)) hcl hl'
    A2 B2 A3 B3 A4 B4
    (Submodule.span (ZMod p) (Set.range rh.u12)) (Submodule.span (ZMod p) (Set.range ra.u12))
    (Submodule.span (ZMod p) (Set.range rb.u12)) (Submodule.span (ZMod p) (Set.range rh.u34))
    (Submodule.span (ZMod p) (Set.range ra.u34)) (Submodule.span (ZMod p) (Set.range rb.u34))
    (sup_le (sup_le sh.1 sa.1) sb.1) (sup_le (sup_le sh.2.1 sa.2.1) sb.2.1)
    rh.α2 ra.α2 rb.α2 rh.h2 ra.h2 rb.h2 rh.h2' ra.h2' rb.h2'
    (rh.α3 + ra.α3 - rb.α3) (rh.α4 + ra.α4 - rb.α4)
    (mem_tri2 (fun c q => sh.2.2.1 (rh.h3 c q)) (fun c q => sa.2.2.1 (ra.h3 c q))
      (fun c q => sb.2.2.1 (rb.h3 c q)))
    (mem_tri2 (fun c q => sh.2.2.2.2.1 (rh.h4 c q)) (fun c q => sa.2.2.2.2.1 (ra.h4 c q))
      (fun c q => sb.2.2.2.2.1 (rb.h4 c q)))
    (rh.c.τ2 + ra.c.τ2 - rb.c.τ2) (rh.c.τ3 + ra.c.τ3 - rb.c.τ3) (rh.c.τ4 + ra.c.τ4 - rb.c.τ4)
    (rh.c.σ23 + ra.c.σ23 - rb.c.σ23) (rh.c.σ24 + ra.c.σ24 - rb.c.σ24)
    (rh.c.σ34 + ra.c.σ34 - rb.c.σ34)
    (mem_tri2 rh.hc.1 ra.hc.1 rb.hc.1) (mem_tri2 rh.hc.2.1 ra.hc.2.1 rb.hc.2.1)
    (mem_tri2 rh.hc.2.2.1 ra.hc.2.2.1 rb.hc.2.2.1)
    (mem_tri2 rh.hc.2.2.2.1 ra.hc.2.2.2.1 rb.hc.2.2.2.1)
    (mem_tri2 rh.hc.2.2.2.2.1 ra.hc.2.2.2.2.1 rb.hc.2.2.2.2.1)
    (mem_tri2 rh.hc.2.2.2.2.2 ra.hc.2.2.2.2.2 rb.hc.2.2.2.2.2)
    (rh.θ.θ1 + ra.θ.θ1 - rb.θ.θ1) (rh.θ.θ2 + ra.θ.θ2 - rb.θ.θ2) (rh.θ.θ3 + ra.θ.θ3 - rb.θ.θ3)
    (rh.θ.θ4 + ra.θ.θ4 - rb.θ.θ4)
    (mem_tri1 rh.hθ.1 ra.hθ.1 rb.hθ.1) (mem_tri1 rh.hθ.2.1 ra.hθ.2.1 rb.hθ.2.1)
    (mem_tri1 rh.hθ.2.2.1 ra.hθ.2.2.1 rb.hθ.2.2.1) (mem_tri1 rh.hθ.2.2.2 ra.hθ.2.2.2 rb.hθ.2.2.2)
    (fun x1 h1 x2 h2 x3 h3 x4 h4 => by
      have rH := rh.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (bh.1 h1) (bh.2.1 h2) (bh.2.2.1 h3) (bh.2.2.2 h4)
      have rA := ra.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (ba.1 h1) (ba.2.1 h2) (ba.2.2.1 h3) (ba.2.2.2 h4)
      have rB := rb.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (bb.1 h1) (bb.2.1 h2) (bb.2.2.1 h3) (bb.2.2.2 h4)
      have hT : Tb x1 x2 x3 x4 = Th x1 x2 x3 x4 + Ta x1 x2 x3 x4 := by rw [hadd]; rfl
      have he := eE x1 x2 x3 x4
      simp only [phi] at rH rA rB
      beta_reduce at he
      simp only [LinearMap.add_apply, LinearMap.sub_apply]
      linear_combination -rH - rA + rB - hT + he)
  have hXY : X.le (toBox4 (yBox J φ)) := Box4.le_trans hXK hcl.hY
  have hXh : X.le rh.K := Box4.le_trans hXK bh
  have hloss' : ⌊L⌋₊ * cd4 (toBox4 (yBox J₁ φ₁)) X ≤ 3 * n := hloss
  have hcdX : cd4 (toBox4 (yBox J φ)) X ≤ 4 * (a * R) := by
    obtain ⟨𝒩12, 𝒩13, 𝒩14, 𝒩23, 𝒩24, 𝒩34, hcount, -⟩ := hcl.back
    have hcount' : cd4 (toBox4 (yBox J φ)) (toBox4 (yBox J₁ φ₁)) ≤ n :=
      le_trans (Nat.le_add_right _ _) hcount
    have h1 : cd4 (toBox4 (yBox J φ)) X ≤
        cd4 (toBox4 (yBox J φ)) (toBox4 (yBox J₁ φ₁)) + cd4 (toBox4 (yBox J₁ φ₁)) X :=
      cd4_chain hXK
    have h2 : cd4 (toBox4 (yBox J₁ φ₁)) X ≤ 3 * n :=
      le_trans (Nat.le_mul_of_pos_left _ hl1) hloss'
    omega
  refine ⟨X, hXY, hcdX, fun I hI m' J' φ' hP' hsub N1 N2 R' hR' hcap hIle hanc => ?_⟩
  obtain ⟨f, f', ε, Dε, hf, hf', hε, hrank, hdec⟩ :=
    key I (qS J φ 2 3 ⊔ van X.s3 X.s4) hI le_rfl
  obtain ⟨fq, fV, hfq, hfV, ef⟩ := rewrite_bin hIle f hf
  have hI' : qS J φ 2 3 ⊔ van X.s3 X.s4 ⊔ Submodule.span (ZMod p) (Set.range ra.u34) ≤
      qS J' φ' 2 3 ⊔ van X.s3 X.s4 :=
    sup_le (sup_le ((qS_mono hP' hsub 2 3).trans le_sup_left) le_sup_right)
      (hanc.2.1.trans le_sup_left)
  obtain ⟨gq, gV, hgq, hgV, eg⟩ := rewrite_bin hI' (tr f') hf'
  obtain ⟨qe, ψe, eε⟩ := exists_expand Dε (finrank (ZMod p) Dε) le_rfl ε hε
  have hGJ : GenLE p (gens J φ) (gens J' φ') := fun g hg => gen_mem (hsub hg)
  have hY := Transfer.yBox_le_of_genLE hs.1 hP' hGJ
  have hK : cd4 (toBox4 (yBox J' φ'))
      (⟨X.s1 ⊓ N1, X.s2 ⊓ N2, X.s3, X.s4⟩ : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) ≤ R' := by
    rw [cd4_toBox4]
    show cdim (yBox J' φ' 0) (X.s1 ⊓ N1) + cdim (yBox J' φ' 1) (X.s2 ⊓ N2) +
      cdim (yBox J' φ' 2) (X.s3) + cdim (yBox J' φ' 3) (X.s4) ≤ R'
    have a1 := (cdim_mono_left (hY 0) (X.s1 ⊓ N1)).trans (cdim_inf_le (yBox J φ 0) X.s1 N1)
    have a2 := (cdim_mono_left (hY 1) (X.s2 ⊓ N2)).trans
      (cdim_inf_le (yBox J φ 1) X.s2 N2)
    have a3 := cdim_mono_left (hY 2) X.s3
    have a4 := cdim_mono_left (hY 3) X.s4
    have hx := hcdX
    rw [cd4_toBox4] at hx
    omega
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := coefL_mono hP' hsub rh.hc
  have hc : CoefL J' φ' ⟨rh.c.τ2 + fq, rh.c.τ3, rh.c.τ4, rh.c.σ23, rh.c.σ24, rh.c.σ34 + gq⟩ :=
    ⟨mem_add2 q1 hfq, q2, q3, q4, q5, mem_add2 q6 hgq⟩
  obtain ⟨r', e2, e3, e4, ecost⟩ := rh.exists_upd hR' _ hK _ hc rh.θ (ternL_mono hP' hsub rh.hθ)
    0 rh.α3 rh.α4 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    (fun x1 x2 x3 x4 => rh.E x1 x2 x3 x4 + ∑ j, qe j x1 x2 * ψe j x3 x4)
    (rh.k2 + finrank (ZMod p) Dε) (rh.k3 + 0) (rh.k4 + 0)
    (rh.hE.add (BB.cut2 qe ψe))
    (fun x1 h1 x2 h2 x3 h3 x4 h4 k1 k2 k3 k4 => by
      have rH := rh.row x1 (hY 0 h1) x2 (hY 1 h2) x3 (hY 2 h3) x4 (hY 3 h4)
        (hXh.1 k1.1) (hXh.2.1 k2.1) (hXh.2.2.1 k3) (hXh.2.2.2 k4)
      have d := hdec x3 k3 x4 k4
      have e1 : rh.α2 x3 x4 x1 x2 = f x3 x4 x1 x2 + f' x3 x4 x1 x2 +
          ε x3 x4 x1 x2 := by rw [d]; rfl
      have e2' : f x3 x4 x1 x2 = fq x3 x4 x1 x2 + fV x3 x4 x1 x2 := by
        rw [ef x3 x4]; rfl
      have e3' : fV x3 x4 x1 x2 = 0 := hfV x3 x4 x1 k1 x2 k2
      have e4' : f' x3 x4 x1 x2 = gq x1 x2 x3 x4 + gV x1 x2 x3 x4 := by
        have := congrArg (fun z : Bil (ZMod p) (G 2) (G 3) => z x3 x4) (eg x1 x2)
        simpa using this
      have e5' : gV x1 x2 x3 x4 = 0 := hgV x1 x2 x3 k3 x4 k4
      have e6' := eε x3 x4 x1 x2
      rw [rH]
      simp only [phi, LinearMap.add_apply, LinearMap.zero_apply]
      linear_combination e1 + e2' + e3' + e4' + e5' + e6')
  refine ⟨r', fun Z hZ => ⟨fun _ => e2, fun h => by
      rw [e3]; exact hZ.2.1 ((Finset.mem_insert.1 h).resolve_left (by decide)), fun h => by
      rw [e4]; exact hZ.2.2 ((Finset.mem_insert.1 h).resolve_left (by decide))⟩, ?_⟩
  have hw : Fintype.card I2 + Fintype.card I3 + Fintype.card I4 ≤
      rh.cost + ra.cost + rb.cost := by
    unfold URow.cost
    omega
  have hcost : r'.cost = rh.cost + finrank (ZMod p) Dε := by
    rw [ecost]
    unfold URow.cost
    omega
  rw [hcost]
  exact cost_arith hl1 hl' hrank hloss' hnR hw

/-- **One label of the stage of the type `{13, 24}`** (see the file docstring). -/
theorem pair3 (hp3 : 3 ≤ p) {Ls ωs L : ℝ} (hreg : RegOK p 4 Ls ωs) (hLs : (866602 : ℝ) ≤ Ls)
    (hω : 1 ≤ ωs) (hL : 12 * ωs ^ 2 ≤ L) (hs : StrongList p L J φ)
    {Th Ta Tb : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hadd : Tb = Th + Ta) {R : ℕ}
    (rh : URow J φ Th R) (ra : URow J φ Ta R) (rb : URow J φ Tb R) (a : ℕ)
    (ha : 36 * ωs + 24 ≤ a) :
    ∃ X : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3), X.le (toBox4 (yBox J φ)) ∧
      cd4 (toBox4 (yBox J φ)) X ≤ 4 * (a * R) ∧
      ∀ I : Submodule (ZMod p) (Bil (ZMod p) (G 0) (G 2)),
        qS J φ 0 2 ⊔ van X.s1 X.s3 ≤ I →
      ∀ {m' : ℕ} (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
        ProperFactors p J' φ' → gens J φ ⊆ gens J' φ' →
        ∀ (N1 : Submodule (ZMod p) (G 0)) (N2 : Submodule (ZMod p) (G 2)) (R' : ℕ), R ≤ R' →
          cdim (yBox J φ 0) N1 + cdim (yBox J φ 2) N2 + 4 * (a * R) ≤ R' →
          I ≤ qS J' φ' 0 2 ⊔ van (X.s1 ⊓ N1) (X.s3 ⊓ N2) →
          ra.SupIn J' φ' →
          ∃ r' : URow J' φ' Th R', (∀ Z, rh.Lv Z → r'.Lv (insert 1 Z)) ∧
            ((r'.cost : ℕ) : ℝ) ≤ rh.cost +
              110770570550875 * ((rh.cost : ℝ) + ra.cost + rb.cost) +
              110770570550875 * (3 * ((a * R : ℕ) : ℝ)) / (⌊L⌋₊ : ℝ) +
              ((finrank (ZMod p) ↥((Submodule.span (ZMod p) (Set.range rh.u13) ⊔ I) ⊓
                (Submodule.span (ZMod p) (Set.range rb.u13) ⊔ I)) -
                finrank (ZMod p) ↥I : ℕ) : ℝ) := by
  classical
  have hLs0 : (0 : ℝ) ≤ Ls := by linarith
  have hL12 : (12 : ℝ) ≤ L := by nlinarith [sq_nonneg ωs]
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hl1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hl' : 866602 ≤ ⌊Ls⌋₊ := Nat.le_floor (by exact_mod_cast hLs)
  obtain ⟨m₁, J₁, φ₁, hs₁, n, hn, hcl, sh, sa, sb, bh, ba, bb⟩ :=
    tri_clean hreg hLs0 hω hL hL0 hs rh ra rb
  have hnR : n ≤ a * R := by
    have : (n : ℝ) ≤ ((a * R : ℕ) : ℝ) := by
      have h1 : 2 * (3 * (6 * (R : ℝ) * ωs + 4 * R)) = (36 * ωs + 24) * R := by ring
      rw [h1] at hn
      push_cast
      exact hn.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
    exact_mod_cast this
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, eE⟩ :=
    (rb.hE.sub rh.hE).sub ra.hE
  letI := f2
  letI := f3
  letI := f4
  obtain ⟨X, hXK, hloss, key⟩ := stage_clean_1324 (by rw [ZMod.card]; exact hp3)
    (fixedOf (slopes4_of_strong hL0 hs)) (fixedOf (slopes4_of_strong hLs0 hs₁)) hcl hl'
    A2 B2 A3 B3 A4 B4
    (Submodule.span (ZMod p) (Set.range rh.u13)) (Submodule.span (ZMod p) (Set.range ra.u13))
    (Submodule.span (ZMod p) (Set.range rb.u13)) (Submodule.span (ZMod p) (Set.range rh.u24))
    (Submodule.span (ZMod p) (Set.range ra.u24)) (Submodule.span (ZMod p) (Set.range rb.u24))
    (sup_le (sup_le sh.2.2.1 sa.2.2.1) sb.2.2.1) (sup_le (sup_le sh.2.2.2.1 sa.2.2.2.1) sb.2.2.2.1)
    rh.α3 ra.α3 rb.α3 rh.h3 ra.h3 rb.h3 rh.h3' ra.h3' rb.h3'
    (rh.α2 + ra.α2 - rb.α2) (rh.α4 + ra.α4 - rb.α4)
    (mem_tri2 (fun c q => sh.1 (rh.h2 c q)) (fun c q => sa.1 (ra.h2 c q))
      (fun c q => sb.1 (rb.h2 c q)))
    (mem_tri2 (fun c q => sh.2.2.2.2.1 (rh.h4 c q)) (fun c q => sa.2.2.2.2.1 (ra.h4 c q))
      (fun c q => sb.2.2.2.2.1 (rb.h4 c q)))
    (rh.c.τ2 + ra.c.τ2 - rb.c.τ2) (rh.c.τ3 + ra.c.τ3 - rb.c.τ3) (rh.c.τ4 + ra.c.τ4 - rb.c.τ4)
    (rh.c.σ23 + ra.c.σ23 - rb.c.σ23) (rh.c.σ24 + ra.c.σ24 - rb.c.σ24)
    (rh.c.σ34 + ra.c.σ34 - rb.c.σ34)
    (mem_tri2 rh.hc.1 ra.hc.1 rb.hc.1) (mem_tri2 rh.hc.2.1 ra.hc.2.1 rb.hc.2.1)
    (mem_tri2 rh.hc.2.2.1 ra.hc.2.2.1 rb.hc.2.2.1)
    (mem_tri2 rh.hc.2.2.2.1 ra.hc.2.2.2.1 rb.hc.2.2.2.1)
    (mem_tri2 rh.hc.2.2.2.2.1 ra.hc.2.2.2.2.1 rb.hc.2.2.2.2.1)
    (mem_tri2 rh.hc.2.2.2.2.2 ra.hc.2.2.2.2.2 rb.hc.2.2.2.2.2)
    (rh.θ.θ1 + ra.θ.θ1 - rb.θ.θ1) (rh.θ.θ2 + ra.θ.θ2 - rb.θ.θ2) (rh.θ.θ3 + ra.θ.θ3 - rb.θ.θ3)
    (rh.θ.θ4 + ra.θ.θ4 - rb.θ.θ4)
    (mem_tri1 rh.hθ.1 ra.hθ.1 rb.hθ.1) (mem_tri1 rh.hθ.2.1 ra.hθ.2.1 rb.hθ.2.1)
    (mem_tri1 rh.hθ.2.2.1 ra.hθ.2.2.1 rb.hθ.2.2.1) (mem_tri1 rh.hθ.2.2.2 ra.hθ.2.2.2 rb.hθ.2.2.2)
    (fun x1 h1 x2 h2 x3 h3 x4 h4 => by
      have rH := rh.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (bh.1 h1) (bh.2.1 h2) (bh.2.2.1 h3) (bh.2.2.2 h4)
      have rA := ra.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (ba.1 h1) (ba.2.1 h2) (ba.2.2.1 h3) (ba.2.2.2 h4)
      have rB := rb.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (bb.1 h1) (bb.2.1 h2) (bb.2.2.1 h3) (bb.2.2.2 h4)
      have hT : Tb x1 x2 x3 x4 = Th x1 x2 x3 x4 + Ta x1 x2 x3 x4 := by rw [hadd]; rfl
      have he := eE x1 x2 x3 x4
      simp only [phi] at rH rA rB
      beta_reduce at he
      simp only [LinearMap.add_apply, LinearMap.sub_apply]
      linear_combination -rH - rA + rB - hT + he)
  have hXY : X.le (toBox4 (yBox J φ)) := Box4.le_trans hXK hcl.hY
  have hXh : X.le rh.K := Box4.le_trans hXK bh
  have hloss' : ⌊L⌋₊ * cd4 (toBox4 (yBox J₁ φ₁)) X ≤ 3 * n := hloss
  have hcdX : cd4 (toBox4 (yBox J φ)) X ≤ 4 * (a * R) := by
    obtain ⟨𝒩12, 𝒩13, 𝒩14, 𝒩23, 𝒩24, 𝒩34, hcount, -⟩ := hcl.back
    have hcount' : cd4 (toBox4 (yBox J φ)) (toBox4 (yBox J₁ φ₁)) ≤ n :=
      le_trans (Nat.le_add_right _ _) hcount
    have h1 : cd4 (toBox4 (yBox J φ)) X ≤
        cd4 (toBox4 (yBox J φ)) (toBox4 (yBox J₁ φ₁)) + cd4 (toBox4 (yBox J₁ φ₁)) X :=
      cd4_chain hXK
    have h2 : cd4 (toBox4 (yBox J₁ φ₁)) X ≤ 3 * n :=
      le_trans (Nat.le_mul_of_pos_left _ hl1) hloss'
    omega
  refine ⟨X, hXY, hcdX, fun I hI m' J' φ' hP' hsub N1 N2 R' hR' hcap hIle hanc => ?_⟩
  obtain ⟨f, f', ε, Dε, hf, hf', hε, hrank, hdec⟩ :=
    key I (qS J φ 1 3 ⊔ van X.s2 X.s4) hI le_rfl
  obtain ⟨fq, fV, hfq, hfV, ef⟩ := rewrite_bin hIle f hf
  have hI' : qS J φ 1 3 ⊔ van X.s2 X.s4 ⊔ Submodule.span (ZMod p) (Set.range ra.u24) ≤
      qS J' φ' 1 3 ⊔ van X.s2 X.s4 :=
    sup_le (sup_le ((qS_mono hP' hsub 1 3).trans le_sup_left) le_sup_right)
      (hanc.2.2.2.1.trans le_sup_left)
  obtain ⟨gq, gV, hgq, hgV, eg⟩ := rewrite_bin hI' (tr f') hf'
  obtain ⟨qe, ψe, eε⟩ := exists_expand Dε (finrank (ZMod p) Dε) le_rfl ε hε
  have hGJ : GenLE p (gens J φ) (gens J' φ') := fun g hg => gen_mem (hsub hg)
  have hY := Transfer.yBox_le_of_genLE hs.1 hP' hGJ
  have hK : cd4 (toBox4 (yBox J' φ'))
      (⟨X.s1 ⊓ N1, X.s2, X.s3 ⊓ N2, X.s4⟩ : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) ≤ R' := by
    rw [cd4_toBox4]
    show cdim (yBox J' φ' 0) (X.s1 ⊓ N1) + cdim (yBox J' φ' 1) (X.s2) +
      cdim (yBox J' φ' 2) (X.s3 ⊓ N2) + cdim (yBox J' φ' 3) (X.s4) ≤ R'
    have a1 := (cdim_mono_left (hY 0) (X.s1 ⊓ N1)).trans (cdim_inf_le (yBox J φ 0) X.s1 N1)
    have a2 := (cdim_mono_left (hY 2) (X.s3 ⊓ N2)).trans
      (cdim_inf_le (yBox J φ 2) X.s3 N2)
    have a3 := cdim_mono_left (hY 1) X.s2
    have a4 := cdim_mono_left (hY 3) X.s4
    have hx := hcdX
    rw [cd4_toBox4] at hx
    omega
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := coefL_mono hP' hsub rh.hc
  have hc : CoefL J' φ' ⟨rh.c.τ2, rh.c.τ3 + fq, rh.c.τ4, rh.c.σ23, rh.c.σ24 + gq, rh.c.σ34⟩ :=
    ⟨q1, mem_add2 q2 hfq, q3, q4, mem_add2 q5 hgq, q6⟩
  obtain ⟨r', e2, e3, e4, ecost⟩ := rh.exists_upd hR' _ hK _ hc rh.θ (ternL_mono hP' hsub rh.hθ)
    rh.α2 0 rh.α4 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    (fun x1 x2 x3 x4 => rh.E x1 x2 x3 x4 + ∑ j, qe j x1 x3 * ψe j x2 x4)
    (rh.k2 + 0) (rh.k3 + finrank (ZMod p) Dε) (rh.k4 + 0)
    (rh.hE.add (BB.cut3 qe ψe))
    (fun x1 h1 x2 h2 x3 h3 x4 h4 k1 k2 k3 k4 => by
      have rH := rh.row x1 (hY 0 h1) x2 (hY 1 h2) x3 (hY 2 h3) x4 (hY 3 h4)
        (hXh.1 k1.1) (hXh.2.1 k2) (hXh.2.2.1 k3.1) (hXh.2.2.2 k4)
      have d := hdec x2 k2 x4 k4
      have e1 : rh.α3 x2 x4 x1 x3 = f x2 x4 x1 x3 + f' x2 x4 x1 x3 +
          ε x2 x4 x1 x3 := by rw [d]; rfl
      have e2' : f x2 x4 x1 x3 = fq x2 x4 x1 x3 + fV x2 x4 x1 x3 := by
        rw [ef x2 x4]; rfl
      have e3' : fV x2 x4 x1 x3 = 0 := hfV x2 x4 x1 k1 x3 k3
      have e4' : f' x2 x4 x1 x3 = gq x1 x3 x2 x4 + gV x1 x3 x2 x4 := by
        have := congrArg (fun z : Bil (ZMod p) (G 1) (G 3) => z x2 x4) (eg x1 x3)
        simpa using this
      have e5' : gV x1 x3 x2 x4 = 0 := hgV x1 x3 x2 k2 x4 k4
      have e6' := eε x2 x4 x1 x3
      rw [rH]
      simp only [phi, LinearMap.add_apply, LinearMap.zero_apply]
      linear_combination e1 + e2' + e3' + e4' + e5' + e6')
  refine ⟨r', fun Z hZ => ⟨fun h => by
      rw [e2]; exact hZ.1 ((Finset.mem_insert.1 h).resolve_left (by decide)), fun _ => e3,
      fun h => by
      rw [e4]; exact hZ.2.2 ((Finset.mem_insert.1 h).resolve_left (by decide))⟩, ?_⟩
  have hw : Fintype.card I2 + Fintype.card I3 + Fintype.card I4 ≤
      rh.cost + ra.cost + rb.cost := by
    unfold URow.cost
    omega
  have hcost : r'.cost = rh.cost + finrank (ZMod p) Dε := by
    rw [ecost]
    unfold URow.cost
    omega
  rw [hcost]
  exact cost_arith hl1 hl' hrank hloss' hnR hw

/-- **One label of the stage of the type `{14, 23}`** (see the file docstring). -/
theorem pair4 (hp3 : 3 ≤ p) {Ls ωs L : ℝ} (hreg : RegOK p 4 Ls ωs) (hLs : (866602 : ℝ) ≤ Ls)
    (hω : 1 ≤ ωs) (hL : 12 * ωs ^ 2 ≤ L) (hs : StrongList p L J φ)
    {Th Ta Tb : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hadd : Tb = Th + Ta) {R : ℕ}
    (rh : URow J φ Th R) (ra : URow J φ Ta R) (rb : URow J φ Tb R) (a : ℕ)
    (ha : 36 * ωs + 24 ≤ a) :
    ∃ X : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3), X.le (toBox4 (yBox J φ)) ∧
      cd4 (toBox4 (yBox J φ)) X ≤ 4 * (a * R) ∧
      ∀ I : Submodule (ZMod p) (Bil (ZMod p) (G 0) (G 3)),
        qS J φ 0 3 ⊔ van X.s1 X.s4 ≤ I →
      ∀ {m' : ℕ} (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
        ProperFactors p J' φ' → gens J φ ⊆ gens J' φ' →
        ∀ (N1 : Submodule (ZMod p) (G 0)) (N2 : Submodule (ZMod p) (G 3)) (R' : ℕ), R ≤ R' →
          cdim (yBox J φ 0) N1 + cdim (yBox J φ 3) N2 + 4 * (a * R) ≤ R' →
          I ≤ qS J' φ' 0 3 ⊔ van (X.s1 ⊓ N1) (X.s4 ⊓ N2) →
          ra.SupIn J' φ' →
          ∃ r' : URow J' φ' Th R', (∀ Z, rh.Lv Z → r'.Lv (insert 2 Z)) ∧
            ((r'.cost : ℕ) : ℝ) ≤ rh.cost +
              110770570550875 * ((rh.cost : ℝ) + ra.cost + rb.cost) +
              110770570550875 * (3 * ((a * R : ℕ) : ℝ)) / (⌊L⌋₊ : ℝ) +
              ((finrank (ZMod p) ↥((Submodule.span (ZMod p) (Set.range rh.u14) ⊔ I) ⊓
                (Submodule.span (ZMod p) (Set.range rb.u14) ⊔ I)) -
                finrank (ZMod p) ↥I : ℕ) : ℝ) := by
  classical
  have hLs0 : (0 : ℝ) ≤ Ls := by linarith
  have hL12 : (12 : ℝ) ≤ L := by nlinarith [sq_nonneg ωs]
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hl1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hl' : 866602 ≤ ⌊Ls⌋₊ := Nat.le_floor (by exact_mod_cast hLs)
  obtain ⟨m₁, J₁, φ₁, hs₁, n, hn, hcl, sh, sa, sb, bh, ba, bb⟩ :=
    tri_clean hreg hLs0 hω hL hL0 hs rh ra rb
  have hnR : n ≤ a * R := by
    have : (n : ℝ) ≤ ((a * R : ℕ) : ℝ) := by
      have h1 : 2 * (3 * (6 * (R : ℝ) * ωs + 4 * R)) = (36 * ωs + 24) * R := by ring
      rw [h1] at hn
      push_cast
      exact hn.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
    exact_mod_cast this
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, eE⟩ :=
    (rb.hE.sub rh.hE).sub ra.hE
  letI := f2
  letI := f3
  letI := f4
  obtain ⟨X, hXK, hloss, key⟩ := stage_clean_1423 (by rw [ZMod.card]; exact hp3)
    (fixedOf (slopes4_of_strong hL0 hs)) (fixedOf (slopes4_of_strong hLs0 hs₁)) hcl hl'
    A2 B2 A3 B3 A4 B4
    (Submodule.span (ZMod p) (Set.range rh.u14)) (Submodule.span (ZMod p) (Set.range ra.u14))
    (Submodule.span (ZMod p) (Set.range rb.u14)) (Submodule.span (ZMod p) (Set.range rh.u23))
    (Submodule.span (ZMod p) (Set.range ra.u23)) (Submodule.span (ZMod p) (Set.range rb.u23))
    (sup_le (sup_le sh.2.2.2.2.1 sa.2.2.2.2.1) sb.2.2.2.2.1) (sup_le (sup_le sh.2.2.2.2.2 sa.2.2.2.2.2) sb.2.2.2.2.2)
    rh.α4 ra.α4 rb.α4 rh.h4 ra.h4 rb.h4 rh.h4' ra.h4' rb.h4'
    (rh.α2 + ra.α2 - rb.α2) (rh.α3 + ra.α3 - rb.α3)
    (mem_tri2 (fun c q => sh.1 (rh.h2 c q)) (fun c q => sa.1 (ra.h2 c q))
      (fun c q => sb.1 (rb.h2 c q)))
    (mem_tri2 (fun c q => sh.2.2.1 (rh.h3 c q)) (fun c q => sa.2.2.1 (ra.h3 c q))
      (fun c q => sb.2.2.1 (rb.h3 c q)))
    (rh.c.τ2 + ra.c.τ2 - rb.c.τ2) (rh.c.τ3 + ra.c.τ3 - rb.c.τ3) (rh.c.τ4 + ra.c.τ4 - rb.c.τ4)
    (rh.c.σ23 + ra.c.σ23 - rb.c.σ23) (rh.c.σ24 + ra.c.σ24 - rb.c.σ24)
    (rh.c.σ34 + ra.c.σ34 - rb.c.σ34)
    (mem_tri2 rh.hc.1 ra.hc.1 rb.hc.1) (mem_tri2 rh.hc.2.1 ra.hc.2.1 rb.hc.2.1)
    (mem_tri2 rh.hc.2.2.1 ra.hc.2.2.1 rb.hc.2.2.1)
    (mem_tri2 rh.hc.2.2.2.1 ra.hc.2.2.2.1 rb.hc.2.2.2.1)
    (mem_tri2 rh.hc.2.2.2.2.1 ra.hc.2.2.2.2.1 rb.hc.2.2.2.2.1)
    (mem_tri2 rh.hc.2.2.2.2.2 ra.hc.2.2.2.2.2 rb.hc.2.2.2.2.2)
    (rh.θ.θ1 + ra.θ.θ1 - rb.θ.θ1) (rh.θ.θ2 + ra.θ.θ2 - rb.θ.θ2) (rh.θ.θ3 + ra.θ.θ3 - rb.θ.θ3)
    (rh.θ.θ4 + ra.θ.θ4 - rb.θ.θ4)
    (mem_tri1 rh.hθ.1 ra.hθ.1 rb.hθ.1) (mem_tri1 rh.hθ.2.1 ra.hθ.2.1 rb.hθ.2.1)
    (mem_tri1 rh.hθ.2.2.1 ra.hθ.2.2.1 rb.hθ.2.2.1) (mem_tri1 rh.hθ.2.2.2 ra.hθ.2.2.2 rb.hθ.2.2.2)
    (fun x1 h1 x2 h2 x3 h3 x4 h4 => by
      have rH := rh.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (bh.1 h1) (bh.2.1 h2) (bh.2.2.1 h3) (bh.2.2.2 h4)
      have rA := ra.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (ba.1 h1) (ba.2.1 h2) (ba.2.2.1 h3) (ba.2.2.2 h4)
      have rB := rb.row x1 (hcl.hY.1 h1) x2 (hcl.hY.2.1 h2) x3 (hcl.hY.2.2.1 h3)
        x4 (hcl.hY.2.2.2 h4) (bb.1 h1) (bb.2.1 h2) (bb.2.2.1 h3) (bb.2.2.2 h4)
      have hT : Tb x1 x2 x3 x4 = Th x1 x2 x3 x4 + Ta x1 x2 x3 x4 := by rw [hadd]; rfl
      have he := eE x1 x2 x3 x4
      simp only [phi] at rH rA rB
      beta_reduce at he
      simp only [LinearMap.add_apply, LinearMap.sub_apply]
      linear_combination -rH - rA + rB - hT + he)
  have hXY : X.le (toBox4 (yBox J φ)) := Box4.le_trans hXK hcl.hY
  have hXh : X.le rh.K := Box4.le_trans hXK bh
  have hloss' : ⌊L⌋₊ * cd4 (toBox4 (yBox J₁ φ₁)) X ≤ 3 * n := hloss
  have hcdX : cd4 (toBox4 (yBox J φ)) X ≤ 4 * (a * R) := by
    obtain ⟨𝒩12, 𝒩13, 𝒩14, 𝒩23, 𝒩24, 𝒩34, hcount, -⟩ := hcl.back
    have hcount' : cd4 (toBox4 (yBox J φ)) (toBox4 (yBox J₁ φ₁)) ≤ n :=
      le_trans (Nat.le_add_right _ _) hcount
    have h1 : cd4 (toBox4 (yBox J φ)) X ≤
        cd4 (toBox4 (yBox J φ)) (toBox4 (yBox J₁ φ₁)) + cd4 (toBox4 (yBox J₁ φ₁)) X :=
      cd4_chain hXK
    have h2 : cd4 (toBox4 (yBox J₁ φ₁)) X ≤ 3 * n :=
      le_trans (Nat.le_mul_of_pos_left _ hl1) hloss'
    omega
  refine ⟨X, hXY, hcdX, fun I hI m' J' φ' hP' hsub N1 N2 R' hR' hcap hIle hanc => ?_⟩
  obtain ⟨f, f', ε, Dε, hf, hf', hε, hrank, hdec⟩ :=
    key I (qS J φ 1 2 ⊔ van X.s2 X.s3) hI le_rfl
  obtain ⟨fq, fV, hfq, hfV, ef⟩ := rewrite_bin hIle f hf
  have hI' : qS J φ 1 2 ⊔ van X.s2 X.s3 ⊔ Submodule.span (ZMod p) (Set.range ra.u23) ≤
      qS J' φ' 1 2 ⊔ van X.s2 X.s3 :=
    sup_le (sup_le ((qS_mono hP' hsub 1 2).trans le_sup_left) le_sup_right)
      (hanc.2.2.2.2.2.trans le_sup_left)
  obtain ⟨gq, gV, hgq, hgV, eg⟩ := rewrite_bin hI' (tr f') hf'
  obtain ⟨qe, ψe, eε⟩ := exists_expand Dε (finrank (ZMod p) Dε) le_rfl ε hε
  have hGJ : GenLE p (gens J φ) (gens J' φ') := fun g hg => gen_mem (hsub hg)
  have hY := Transfer.yBox_le_of_genLE hs.1 hP' hGJ
  have hK : cd4 (toBox4 (yBox J' φ'))
      (⟨X.s1 ⊓ N1, X.s2, X.s3, X.s4 ⊓ N2⟩ : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) ≤ R' := by
    rw [cd4_toBox4]
    show cdim (yBox J' φ' 0) (X.s1 ⊓ N1) + cdim (yBox J' φ' 1) (X.s2) +
      cdim (yBox J' φ' 2) (X.s3) + cdim (yBox J' φ' 3) (X.s4 ⊓ N2) ≤ R'
    have a1 := (cdim_mono_left (hY 0) (X.s1 ⊓ N1)).trans (cdim_inf_le (yBox J φ 0) X.s1 N1)
    have a2 := (cdim_mono_left (hY 3) (X.s4 ⊓ N2)).trans
      (cdim_inf_le (yBox J φ 3) X.s4 N2)
    have a3 := cdim_mono_left (hY 1) X.s2
    have a4 := cdim_mono_left (hY 2) X.s3
    have hx := hcdX
    rw [cd4_toBox4] at hx
    omega
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := coefL_mono hP' hsub rh.hc
  have hc : CoefL J' φ' ⟨rh.c.τ2, rh.c.τ3, rh.c.τ4 + fq, rh.c.σ23 + gq, rh.c.σ24, rh.c.σ34⟩ :=
    ⟨q1, q2, mem_add2 q3 hfq, mem_add2 q4 hgq, q5, q6⟩
  obtain ⟨r', e2, e3, e4, ecost⟩ := rh.exists_upd hR' _ hK _ hc rh.θ (ternL_mono hP' hsub rh.hθ)
    rh.α2 rh.α3 0 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    (fun x1 x2 x3 x4 => rh.E x1 x2 x3 x4 + ∑ j, qe j x1 x4 * ψe j x2 x3)
    (rh.k2 + 0) (rh.k3 + 0) (rh.k4 + finrank (ZMod p) Dε)
    (rh.hE.add (BB.cut4 qe ψe))
    (fun x1 h1 x2 h2 x3 h3 x4 h4 k1 k2 k3 k4 => by
      have rH := rh.row x1 (hY 0 h1) x2 (hY 1 h2) x3 (hY 2 h3) x4 (hY 3 h4)
        (hXh.1 k1.1) (hXh.2.1 k2) (hXh.2.2.1 k3) (hXh.2.2.2 k4.1)
      have d := hdec x2 k2 x3 k3
      have e1 : rh.α4 x2 x3 x1 x4 = f x2 x3 x1 x4 + f' x2 x3 x1 x4 +
          ε x2 x3 x1 x4 := by rw [d]; rfl
      have e2' : f x2 x3 x1 x4 = fq x2 x3 x1 x4 + fV x2 x3 x1 x4 := by
        rw [ef x2 x3]; rfl
      have e3' : fV x2 x3 x1 x4 = 0 := hfV x2 x3 x1 k1 x4 k4
      have e4' : f' x2 x3 x1 x4 = gq x1 x4 x2 x3 + gV x1 x4 x2 x3 := by
        have := congrArg (fun z : Bil (ZMod p) (G 1) (G 2) => z x2 x3) (eg x1 x4)
        simpa using this
      have e5' : gV x1 x4 x2 x3 = 0 := hgV x1 x4 x2 k2 x3 k3
      have e6' := eε x2 x3 x1 x4
      rw [rH]
      simp only [phi, LinearMap.add_apply, LinearMap.zero_apply]
      linear_combination e1 + e2' + e3' + e4' + e5' + e6')
  refine ⟨r', fun Z hZ => ⟨fun h => by
      rw [e2]; exact hZ.1 ((Finset.mem_insert.1 h).resolve_left (by decide)), fun h => by
      rw [e3]; exact hZ.2.1 ((Finset.mem_insert.1 h).resolve_left (by decide)), fun _ => e4⟩, ?_⟩
  have hw : Fintype.card I2 + Fintype.card I3 + Fintype.card I4 ≤
      rh.cost + ra.cost + rb.cost := by
    unfold URow.cost
    omega
  have hcost : r'.cost = rh.cost + finrank (ZMod p) Dε := by
    rw [ecost]
    unfold URow.cost
    omega
  rw [hcost]
  exact cost_arith hl1 hl' hrank hloss' hnR hw

end Pair

end RestrictedKAP.PIT.Thm14.UH4
