module

public import RestrictedKAP.PIT.AffineFitSteps

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AffineSteps.Cells

open RestrictedKAP.PIT
open Classical

section GCS

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- The additive-quadruple form `Σ_{a+b=c+d} f₁(a) f₂(b) f₃(c) f₄(d)`. -/
def lam (f1 f2 f3 f4 : Γ → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, f1 a * f2 b * f3 c * f4 (a + b - c)

def corr (f g : Γ → ℝ) (s : Γ) : ℝ := ∑ c, f (c + s) * g c

omit [AddCommGroup Γ] in
lemma sum3_rot (F : Γ → Γ → Γ → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

lemma lam_eq_corr (f1 f2 f3 f4 : Γ → ℝ) :
    lam f1 f2 f3 f4 = ∑ s, corr f1 f3 s * corr f4 f2 s := by
  have h1 : ∀ s, corr f1 f3 s * corr f4 f2 s =
      ∑ c, ∑ b, f1 (c + s) * f3 c * (f4 (b + s) * f2 b) := by
    intro s; simp only [corr, Finset.sum_mul_sum]
  simp only [h1]
  rw [sum3_rot (fun s c b => f1 (c + s) * f3 c * (f4 (b + s) * f2 b))]
  unfold lam
  rw [sum3_rot, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft c)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.coe_addLeft]
  have : c + s + b - c = b + s := by abel
  rw [this]; ring

lemma corr_sq_sum (f g : Γ → ℝ) :
    ∑ s, corr f g s ^ 2 = ∑ t, corr f f t * corr g g t := by
  have h1 : ∀ s, corr f g s ^ 2 = ∑ c', ∑ c, f (c + s) * g c * (f (c' + s) * g c') := by
    intro s; rw [sq]; simp only [corr, Finset.sum_mul_sum]; rw [Finset.sum_comm]
  have h2 : ∀ t, corr f f t * corr g g t = ∑ b, ∑ a, f (a + t) * f a * (g (b + t) * g b) := by
    intro t; simp only [corr, Finset.sum_mul_sum]; rw [Finset.sum_comm]
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun c' _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Γ)) (t := (Finset.univ : Finset Γ))
    (f := fun t b => ∑ a, f (a + t) * f a * (g (b + t) * g b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft b) (fun c => ∑ s, f (c + s) * g c * (f (b + s) * g b))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft b) (fun a => f (a + t) * f a * (g (b + t) * g b))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [add_right_comm]; ring

lemma lam_self (f : Γ → ℝ) : lam f f f f = ∑ s, corr f f s ^ 2 := by
  rw [lam_eq_corr]; simp [sq]

lemma lam_nonneg_self (f : Γ → ℝ) : 0 ≤ lam f f f f := by
  rw [lam_self]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_corr_sq_le (f g : Γ → ℝ) :
    (∑ s, corr f g s ^ 2) ^ 2 ≤ lam f f f f * lam g g g g := by
  rw [corr_sq_sum, lam_self, lam_self]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t => corr f f t) (fun t => corr g g t)
  exact this

/-- Gowers-Cauchy-Schwarz for the additive quadruple form. -/
theorem lam_pow_four_le (f1 f2 f3 f4 : Γ → ℝ) :
    (lam f1 f2 f3 f4) ^ 4 ≤ lam f1 f1 f1 f1 * lam f2 f2 f2 f2 * (lam f3 f3 f3 f3 * lam f4 f4 f4 f4) := by
  have h1 : (lam f1 f2 f3 f4) ^ 2 ≤ (∑ s, corr f1 f3 s ^ 2) * (∑ s, corr f4 f2 s ^ 2) := by
    rw [lam_eq_corr]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => corr f1 f3 s) (fun s => corr f4 f2 s)
  have hP := sum_corr_sq_le f1 f3
  have hQ := sum_corr_sq_le f4 f2
  have hP0 : 0 ≤ ∑ s, corr f1 f3 s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ0 : 0 ≤ ∑ s, corr f4 f2 s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (lam f1 f2 f3 f4) ^ 4 ≤ ((∑ s, corr f1 f3 s ^ 2) * (∑ s, corr f4 f2 s ^ 2)) ^ 2 := by
    rw [show (lam f1 f2 f3 f4) ^ 4 = ((lam f1 f2 f3 f4) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) h1 2
  refine h2.trans ?_
  rw [mul_pow]
  calc (∑ s, corr f1 f3 s ^ 2) ^ 2 * (∑ s, corr f4 f2 s ^ 2) ^ 2
      ≤ (lam f1 f1 f1 f1 * lam f3 f3 f3 f3) * (lam f4 f4 f4 f4 * lam f2 f2 f2 f2) :=
        mul_le_mul hP hQ (sq_nonneg _) (mul_nonneg (lam_nonneg_self _) (lam_nonneg_self _))
    _ = _ := by ring

end GCS

section Graph

variable {G Y : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup Y] [Fintype Y]

/-- indicator of the graph of `M` over `X`, in `G × Y`. -/
def fX (M : G → Y) (X : Finset G) : G × Y → ℝ :=
  fun x => if x ∈ X.image (fun g => (g, M g)) then 1 else 0

lemma sum_fX_mul (M : G → Y) (X : Finset G) (F : G × Y → ℝ) :
    ∑ a, fX M X a * F a = ∑ g ∈ X, F (g, M g) := by
  unfold fX
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image]
  intro x _ y _ h
  exact (Prod.mk.inj h).1

/-- the number of exact additive quadruples. -/
def cnt (M : G → Y) (X1 X2 X3 X4 : Finset G) : ℝ :=
  ∑ q ∈ X1 ×ˢ (X2 ×ˢ X3),
    if (q.1 + q.2.1 - q.2.2 ∈ X4 ∧ M q.1 + M q.2.1 - M q.2.2 = M (q.1 + q.2.1 - q.2.2))
      then (1 : ℝ) else 0

lemma lam_fX (M : G → Y) (X1 X2 X3 X4 : Finset G) :
    lam (fX M X1) (fX M X2) (fX M X3) (fX M X4) = cnt M X1 X2 X3 X4 := by
  unfold lam cnt
  simp only [Finset.sum_product]
  have : ∀ a b c : G × Y, fX M X1 a * fX M X2 b * fX M X3 c * fX M X4 (a + b - c) =
      fX M X1 a * (fX M X2 b * (fX M X3 c * fX M X4 (a + b - c))) := by intros; ring
  simp only [this, ← Finset.mul_sum]
  rw [sum_fX_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fX_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fX_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  clear this
  unfold fX
  by_cases h : a + b - c ∈ X4 ∧ M a + M b - M c = M (a + b - c)
  · rw [if_pos h, if_pos]
    rw [Finset.mem_image]
    exact ⟨a + b - c, h.1, by simp [h.2]⟩
  · rw [if_neg h, if_neg]
    rw [Finset.mem_image]
    rintro ⟨x, hx, hxe⟩
    apply h
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq] at hxe
    obtain ⟨h1, h2⟩ := hxe
    subst h1
    exact ⟨hx, h2.symm⟩

end Graph

section Single

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
variable {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y]

lemma cnt_eq_card (M : G → Y) (X1 X2 X3 X4 : Finset G) :
    cnt M X1 X2 X3 X4 = (((X1 ×ˢ (X2 ×ˢ X3)).filter fun q : G × G × G =>
      q.1 + q.2.1 - q.2.2 ∈ X4 ∧ M q.1 + M q.2.1 - M q.2.2 = M (q.1 + q.2.1 - q.2.2)).card : ℝ) := by
  unfold cnt
  rw [Finset.sum_boole]

lemma cnt_nonneg (M : G → Y) (X1 X2 X3 X4 : Finset G) : 0 ≤ cnt M X1 X2 X3 X4 := by
  rw [cnt_eq_card]; positivity

lemma cnt_le_cube (M : G → Y) (X1 X2 X3 X4 : Finset G) :
    cnt M X1 X2 X3 X4 ≤ (Fintype.card G : ℝ) ^ 3 := by
  rw [cnt_eq_card]
  have : (((X1 ×ˢ (X2 ×ˢ X3)).filter fun q : G × G × G =>
      q.1 + q.2.1 - q.2.2 ∈ X4 ∧ M q.1 + M q.2.1 - M q.2.2 = M (q.1 + q.2.1 - q.2.2)).card) ≤
      Fintype.card G ^ 3 := by
    calc _ ≤ (Finset.univ : Finset (G × G × G)).card := Finset.card_le_univ _
      _ = _ := by simp [Fintype.card_prod]; ring
  exact_mod_cast this

/-- Single cell lemma. -/
theorem single_cell (p : ℕ) [Fact p.Prime] :
    ∃ c1 e : ℝ, 0 < c1 ∧ 0 < e ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
        (Y : Type) [AddCommGroup Y] [Module (ZMod p) Y] [Finite Y]
        (H : Finset G) (M : G → Y) (R : Finset (G × G × G)), R.Nonempty →
        (∀ q ∈ R, q.1 ∈ H ∧ q.2.1 ∈ H ∧ q.2.2 ∈ H ∧ q.1 + q.2.1 - q.2.2 ∈ H ∧
          M q.1 + M q.2.1 = M q.2.2 + M (q.1 + q.2.1 - q.2.2)) →
        ∃ A : G →ᵃ[ZMod p] Y,
          c1 * (R.card : ℝ) * ((R.card : ℝ) / (Fintype.card G : ℝ) ^ 3) ^ e ≤
            ((R.filter fun q => M q.1 = A q.1).card : ℝ) := by
  classical
  obtain ⟨c, C, hc, hC, hpfr⟩ := graph_pfr p
  refine ⟨c / (2 * 2 ^ (4 * C)), 4 * C, by positivity, by positivity, ?_⟩
  intro G _ _ _ Y _ _ _ H M R hne hR
  haveI : Fintype Y := Fintype.ofFinite Y
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hn0 : 0 < n := by
    have : 0 < Fintype.card G := Fintype.card_pos
    rw [hn]; exact_mod_cast this
  set r : ℝ := (R.card : ℝ) with hr
  have hr0 : 0 < r := by
    have : 0 < R.card := Finset.card_pos.mpr hne
    rw [hr]; exact_mod_cast this
  set τ : ℝ := r / (2 * n) with hτ
  have hτ0 : 0 < τ := by positivity
  let deg : G → ℕ := fun a => (R.filter fun q => q.1 = a).card
  let S : Finset G := Finset.univ.filter fun a => τ ≤ (deg a : ℝ)
  -- Step 1
  have hS1 : r / 2 ≤ ((R.filter fun q => q.1 ∈ S).card : ℝ) := by
    have h1 : (R.filter fun q => q.1 ∈ S).card + (R.filter fun q => ¬ q.1 ∈ S).card = R.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : ((R.filter fun q => ¬ q.1 ∈ S).card : ℝ) ≤ n * τ := by
      have h3 : (R.filter fun q => ¬ q.1 ∈ S).card =
          ∑ a ∈ (Finset.univ.filter fun a => a ∉ S),
            ((R.filter fun q => ¬ q.1 ∈ S).filter fun q => q.1 = a).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro q hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      rw [h3]
      push_cast
      calc _ ≤ ∑ a ∈ (Finset.univ.filter fun a => a ∉ S), τ := by
            apply Finset.sum_le_sum
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, not_le] at ha
            have : ((R.filter fun q => ¬ q.1 ∈ S).filter fun q => q.1 = a).card ≤ deg a := by
              apply Finset.card_le_card
              intro q hq
              simp only [Finset.mem_filter] at hq ⊢
              exact ⟨hq.1.1, hq.2⟩
            exact le_trans (by exact_mod_cast this) ha.le
        _ = ((Finset.univ.filter fun a => a ∉ S).card : ℝ) * τ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n * τ := by
            apply mul_le_mul_of_nonneg_right _ hτ0.le
            rw [hn]
            exact_mod_cast Finset.card_le_univ _
    have h4 : (n * τ) = r / 2 := by rw [hτ]; field_simp
    have h5 : ((R.filter fun q => q.1 ∈ S).card : ℝ) + ((R.filter fun q => ¬ q.1 ∈ S).card : ℝ)
        = r := by rw [hr]; exact_mod_cast h1
    linarith
  -- Step 2: lower bound for the mixed count
  have hK : r / 2 ≤ cnt M S H H H := by
    rw [cnt_eq_card]
    refine hS1.trans ?_
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hqR, hqS⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hR q hqR
    refine Finset.mem_filter.mpr ⟨?_, h4, ?_⟩
    · exact Finset.mem_product.mpr ⟨hqS, Finset.mem_product.mpr ⟨h2, h3⟩⟩
    · rw [sub_eq_iff_eq_add, h5, add_comm]
  -- Step 3: the energies
  have hEH : cnt M H H H H ≤ n ^ 3 := cnt_le_cube M H H H H
  have hEH0 : 0 ≤ cnt M H H H H := cnt_nonneg M H H H H
  have hES0 : 0 ≤ cnt M S S S S := cnt_nonneg M S S S S
  have hCS := lam_pow_four_le (fX M S) (fX M H) (fX M H) (fX M H)
  simp only [lam_fX] at hCS
  have hr2 : (r / 2) ^ 4 ≤ cnt M S H H H ^ 4 := pow_le_pow_left₀ (by positivity) hK 4
  have hEH3 : cnt M H H H H ^ 3 ≤ (n ^ 3) ^ 3 := pow_le_pow_left₀ hEH0 hEH 3
  have hmain : (r / 2) ^ 4 ≤ cnt M S S S S * n ^ 9 := by
    calc (r / 2) ^ 4 ≤ cnt M S H H H ^ 4 := hr2
      _ ≤ cnt M S S S S * cnt M H H H H * (cnt M H H H H * cnt M H H H H) := hCS
      _ = cnt M S S S S * cnt M H H H H ^ 3 := by ring
      _ ≤ cnt M S S S S * (n ^ 3) ^ 3 := mul_le_mul_of_nonneg_left hEH3 hES0
      _ = cnt M S S S S * n ^ 9 := by ring
  set η : ℝ := (r / 2) ^ 4 / n ^ 12 with hη
  have hη0 : 0 < η := by positivity
  have hηE : η * n ^ 3 ≤ cnt M S S S S := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc (r / 2) ^ 4 * n ^ 3 ≤ cnt M S S S S * n ^ 9 * n ^ 3 :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = _ := by ring
  have hcount : η * (Fintype.card G : ℝ) ^ 3 ≤
      ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q =>
                q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
                  M q.1.1 + M q.1.2 = M q.2.1 + M q.2.2).card : ℝ) := by
    refine hηE.trans ?_
    rw [cnt_eq_card]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun q : G × G × G => ((q.1, q.2.1), (q.2.2, q.1 + q.2.1 - q.2.2)))
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_coe,
        Set.mem_setOf_eq] at hq ⊢
      obtain ⟨⟨hqa, hqb, hqc⟩, hqd, hqe⟩ := hq
      refine ⟨⟨⟨hqa, hqb⟩, hqc, hqd⟩, by abel, ?_⟩
      rw [← hqe]; abel
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, _⟩ := h
      exact Prod.ext h1 (Prod.ext h2 h3)
  obtain ⟨A, hA⟩ := hpfr G Y S M η hη0 hcount
  refine ⟨A, ?_⟩
  set P : Finset G := S.filter fun h => M h = A h with hP
  have hcap1 : (P.card : ℝ) * τ ≤ ((R.filter fun q => M q.1 = A q.1).card : ℝ) := by
    have hsub : (R.filter fun q => q.1 ∈ P) ⊆ (R.filter fun q => M q.1 = A q.1) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hq1, (Finset.mem_filter.mp hq2).2⟩
    have hfib : (R.filter fun q => q.1 ∈ P).card =
        ∑ a ∈ P, ((R.filter fun q => q.1 ∈ P).filter fun q => q.1 = a).card :=
      Finset.card_eq_sum_card_fiberwise (fun q hq => (Finset.mem_filter.mp hq).2)
    have hterm : ∀ a ∈ P, τ ≤ (((R.filter fun q => q.1 ∈ P).filter fun q => q.1 = a).card : ℝ) := by
      intro a ha
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      have h1 : τ ≤ (deg a : ℝ) := (Finset.mem_filter.mp haS).2
      refine h1.trans ?_
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq1, hq2 ▸ ha⟩, hq2⟩
    calc (P.card : ℝ) * τ = ∑ a ∈ P, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ P, (((R.filter fun q => q.1 ∈ P).filter fun q => q.1 = a).card : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((R.filter fun q => q.1 ∈ P).card : ℝ) := by rw [hfib]; push_cast; rfl
      _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub
  have hx0 : 0 ≤ r / n ^ 3 := by positivity
  have hηpow : η ^ C = (r / n ^ 3) ^ (4 * C) / 2 ^ (4 * C) := by
    have h1 : η = ((r / n ^ 3) / 2) ^ (4 : ℝ) := by
      rw [hη]; norm_num; field_simp
    rw [h1, ← Real.rpow_mul (by positivity), Real.div_rpow hx0 (by norm_num)]
  have hkey : c / (2 * 2 ^ (4 * C)) * r * (r / n ^ 3) ^ (4 * C) = c * η ^ C * n * τ := by
    rw [hηpow, hτ]
    field_simp
  rw [hkey]
  calc c * η ^ C * n * τ = (c * η ^ C * n) * τ := rfl
    _ ≤ (P.card : ℝ) * τ := mul_le_mul_of_nonneg_right hA hτ0.le
    _ ≤ _ := hcap1

end Single

section Greedy

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [AddCommGroup G] [Module (ZMod p) G]
variable {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]

/-- Greedy recursion: if every nonempty subset `R ⊆ Q` has an affine map capturing at least
`Φ |R|` of its elements, with `Φ` positive, we get a labelling whose light cells are few. -/
theorem greedy (M : G → Y) (Q : Finset (G × G × G)) (Φ : ℕ → ℝ)
    (hpos : ∀ r : ℕ, 1 ≤ r → 0 < Φ r)
    (hkey : ∀ R ⊆ Q, R.Nonempty → ∃ A : G →ᵃ[ZMod p] Y,
      Φ R.card ≤ ((R.filter fun q => M q.1 = A q.1).card : ℝ)) :
    ∀ R ⊆ Q, ∃ lab : G × G × G → (G →ᵃ[ZMod p] Y), (∀ q ∈ R, M q.1 = lab q q.1) ∧
      ∀ θ ρ : ℝ, 0 ≤ ρ → (∀ r : ℕ, 1 ≤ r → Φ r < θ → (r : ℝ) ≤ ρ) →
        ((R.filter fun q => ((R.filter fun q' => lab q' = lab q).card : ℝ) < θ).card : ℝ) ≤ ρ := by
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
  intro hRQ
  by_cases hne : R.Nonempty
  · obtain ⟨A, hA⟩ := hkey R hRQ hne
    have hRc : 1 ≤ R.card := Finset.card_pos.mpr hne
    have hcap : 0 < ((R.filter fun q => M q.1 = A q.1).card : ℝ) := lt_of_lt_of_le (hpos _ hRc) hA
    set C := R.filter fun q => M q.1 = A q.1 with hC
    set R' := R.filter fun q => ¬ M q.1 = A q.1 with hR'
    have hR'sub : R' ⊂ R := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      have hCe : C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hq1 := Finset.mem_filter.mp hq
        have : q ∈ R' := h ▸ hq1.1
        exact (Finset.mem_filter.mp this).2 hq1.2
      rw [hCe] at hcap
      simp at hcap
    obtain ⟨lab', hl1, hl2⟩ := ih R' hR'sub (hR'sub.subset.trans hRQ)
    refine ⟨fun q => if M q.1 = A q.1 then A else lab' q, ?_, ?_⟩
    · intro q hq
      by_cases h : M q.1 = A q.1
      · simp only [h, if_true]
      · simp only [h, if_false]
        exact hl1 q (Finset.mem_filter.mpr ⟨hq, h⟩)
    · intro θ ρ hρ hθ
      by_cases hcase : (C.card : ℝ) < θ
      · have hRρ : (R.card : ℝ) ≤ ρ := hθ _ hRc (lt_of_le_of_lt hA hcase)
        refine le_trans ?_ hRρ
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      · push_neg at hcase
        refine le_trans ?_ (hl2 θ ρ hρ hθ)
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hqR, hqθ⟩ := Finset.mem_filter.mp hq
        by_cases h : M q.1 = A q.1
        · exfalso
          have hcell : (R.filter fun q' => (if M q'.1 = A q'.1 then A else lab' q') =
              (if M q.1 = A q.1 then A else lab' q)) = C := by
            ext q'
            simp only [Finset.mem_filter, hC, h, if_true]
            constructor
            · rintro ⟨hq'R, hq'e⟩
              refine ⟨hq'R, ?_⟩
              by_contra h'
              simp only [h', if_false] at hq'e
              have hq'' := hl1 q' (Finset.mem_filter.mpr ⟨hq'R, h'⟩)
              rw [hq'e] at hq''
              exact h' hq''
            · rintro ⟨hq'R, h'⟩
              exact ⟨hq'R, by simp [h']⟩
          rw [hcell] at hqθ
          exact absurd hqθ (not_lt.mpr hcase)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqR, h⟩, ?_⟩
          have hq' := hl1 q (Finset.mem_filter.mpr ⟨hqR, h⟩)
          have hne' : lab' q ≠ A := by
            intro he; rw [he] at hq'; exact h hq'
          have hcell : (R.filter fun q' => (if M q'.1 = A q'.1 then A else lab' q') =
              (if M q.1 = A q.1 then A else lab' q)) = R'.filter fun q' => lab' q' = lab' q := by
            ext q'
            simp only [Finset.mem_filter, hR', h, if_false]
            constructor
            · rintro ⟨hq'R, hq'e⟩
              by_cases h' : M q'.1 = A q'.1
              · exfalso
                simp only [h', if_true] at hq'e
                exact hne' hq'e.symm
              · simp only [h', if_false] at hq'e
                exact ⟨⟨hq'R, h'⟩, hq'e⟩
            · rintro ⟨⟨hq'R, h'⟩, hq'e⟩
              exact ⟨hq'R, by simp [h', hq'e]⟩
          rw [hcell] at hqθ
          exact hqθ
  · have hR : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hR
    refine ⟨fun _ => AffineMap.const (ZMod p) G (0 : Y), by simp, ?_⟩
    intro θ ρ hρ _
    simpa using hρ

end Greedy

lemma tail_arith (P c1 e B t n N r : ℝ) (hP : 2 ≤ P) (hc1 : 0 < c1) (he : 0 < e) (hB : 1 ≤ B)
    (ht : 0 ≤ t) (hN : 0 < N) (hn : 0 < n) (hnN : n ^ 3 ≤ P ^ B * N) (hr : 0 < r)
    (hlt : c1 * r * (r / n ^ 3) ^ e < P ^ (-t) * N) :
    r ≤ P ^ ((1 + e + |Real.logb P (1 / c1)|) * B - t / (1 + e + |Real.logb P (1 / c1)|)) * N := by
  set L := Real.logb P (1 / c1) with hL
  set Cc := 1 + e + |L| with hCc
  have hP0 : 0 < P := by linarith
  have hP1 : 1 < P := by linarith
  have habs : 0 ≤ |L| := abs_nonneg L
  have hCc1 : 1 + e ≤ Cc := by rw [hCc]; linarith
  have hCc0 : 0 < Cc := by linarith
  by_contra hcon
  push_neg at hcon
  set Q := P ^ (Cc * B - t / Cc) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hP0 _
  set w := r / N with hw
  have hw0 : 0 < w := by positivity
  have hQw : Q < w := by
    rw [hw, lt_div_iff₀ hN]; exact hcon
  have h1 : Q ^ (1 + e) < w ^ (1 + e) := Real.rpow_lt_rpow hQ0.le hQw (by linarith)
  have hQe : Q ^ (1 + e) = P ^ ((Cc * B - t / Cc) * (1 + e)) := by
    rw [hQ, ← Real.rpow_mul hP0.le]
  have hexp : B * e - t + L ≤ (Cc * B - t / Cc) * (1 + e) := by
    have h2 : t / Cc * (1 + e) ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hCc0]
      nlinarith
    have h3 : (e + |L|) * B ≤ Cc * (1 + e) * B := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith
    have h4 : L ≤ |L| := le_abs_self L
    have h5 : |L| ≤ |L| * B := by nlinarith
    nlinarith
  have h6 : P ^ (B * e - t + L) ≤ Q ^ (1 + e) := by
    rw [hQe]; exact Real.rpow_le_rpow_of_exponent_le hP1.le hexp
  have hPL : P ^ L = c1⁻¹ := by
    rw [hL, Real.rpow_logb hP0 hP1.ne' (by positivity)]; simp
  have h7 : P ^ (B * e - t + L) = P ^ (B * e) * P ^ (-t) * c1⁻¹ := by
    rw [show B * e - t + L = B * e + -t + L by ring, Real.rpow_add hP0, Real.rpow_add hP0, hPL]
  set X := P ^ (B * e) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hP0 _
  have hPB0 : 0 < P ^ B := Real.rpow_pos_of_pos hP0 _
  have h8 : (r / (P ^ B * N)) ^ e ≤ (r / n ^ 3) ^ e :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hr.le (by positivity) hnN) he.le
  have h9 : (r / (P ^ B * N)) ^ e = w ^ e / X := by
    have : r / (P ^ B * N) = w / P ^ B := by rw [hw]; field_simp
    rw [this, Real.div_rpow hw0.le hPB0.le, hX, ← Real.rpow_mul hP0.le, mul_comm B e]
  have hwr : r = w * N := by rw [hw]; field_simp
  have h10 : w ^ (1 + e) = w * w ^ e := by
    rw [Real.rpow_add hw0, Real.rpow_one]
  have hPt : 0 < P ^ (-t) := Real.rpow_pos_of_pos hP0 _
  have h11 : X * P ^ (-t) * c1⁻¹ < w ^ (1 + e) := by
    rw [← h7]; exact lt_of_le_of_lt h6 h1
  have h12 : P ^ (-t) * N < c1 * r * (w ^ e / X) := by
    have : P ^ (-t) * N = c1 * N * (X * P ^ (-t) * c1⁻¹) / X := by
      field_simp
    rw [this, hwr, mul_assoc c1 (w * N), div_eq_mul_inv]
    have h13 : c1 * N * (X * P ^ (-t) * c1⁻¹) / X < c1 * N * w ^ (1 + e) / X := by
      apply div_lt_div_of_pos_right _ hX0
      exact mul_lt_mul_of_pos_left h11 (by positivity)
    refine lt_of_lt_of_le h13 (le_of_eq ?_)
    rw [h10]; field_simp
  have h14 : c1 * r * (w ^ e / X) ≤ c1 * r * (r / n ^ 3) ^ e := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← h9]; exact h8
  linarith

/-- Proof of `cells_exist` (S1). -/
theorem cells_exist_proof (p : ℕ) [Fact p.Prime] :
    ∃ Cc : ℝ, 1 ≤ Cc ∧ ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
      (Y : Type) [AddCommGroup Y] [Module (ZMod p) Y] [Finite Y]
      (H : Finset G) (M : G → Y) (Q : Finset (G × G × G)) (N B : ℝ),
      1 ≤ B → (p : ℝ) ^ (-B) * (Fintype.card G : ℝ) ^ 3 ≤ N → N ≤ (Fintype.card G : ℝ) ^ 3 →
      (Q.card : ℝ) ≤ N →
      (∀ q ∈ Q, q.1 ∈ H ∧ q.2.1 ∈ H ∧ q.2.2 ∈ H ∧ q.1 + q.2.1 - q.2.2 ∈ H ∧
        M q.1 + M q.2.1 = M q.2.2 + M (q.1 + q.2.1 - q.2.2)) →
      ∃ lab : G × G × G → (G →ᵃ[ZMod p] Y), HasCells p Q M N B Cc lab := by
  obtain ⟨c1, e, hc1, he, hsc⟩ := single_cell p
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨1 + e + |Real.logb (p : ℝ) (1 / c1)|, by have := abs_nonneg (Real.logb (p : ℝ) (1 / c1)); linarith, ?_⟩
  intro G _ _ _ Y _ _ _ H M Q N B hB hN1 hN2 hQN hQ
  have hn0 : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hP0 : (0 : ℝ) < p := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN1
  have hnN : (Fintype.card G : ℝ) ^ 3 ≤ (p : ℝ) ^ B * N := by
    have h := mul_le_mul_of_nonneg_left hN1 (Real.rpow_pos_of_pos hP0 B).le
    rw [← mul_assoc, ← Real.rpow_add hP0] at h
    simpa using h
  set Φ : ℕ → ℝ := fun r => c1 * (r : ℝ) * ((r : ℝ) / (Fintype.card G : ℝ) ^ 3) ^ e with hΦ
  have hpos : ∀ r : ℕ, 1 ≤ r → 0 < Φ r := by
    intro r hr
    have : (0 : ℝ) < r := by exact_mod_cast hr
    simp only [hΦ]; positivity
  have hkey : ∀ R ⊆ Q, R.Nonempty → ∃ A : G →ᵃ[ZMod p] Y,
      Φ R.card ≤ ((R.filter fun q => M q.1 = A q.1).card : ℝ) := by
    intro R hRQ hne
    exact hsc G Y H M R hne (fun q hq => hQ q (hRQ hq))
  obtain ⟨lab, hl1, hl2⟩ := greedy M Q Φ hpos hkey Q (Finset.Subset.refl _)
  refine ⟨lab, hl1, fun t ht => ?_⟩
  apply hl2 _ _ (by positivity)
  intro r hr hlt
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  exact tail_arith (p : ℝ) c1 e B t _ N r hp2 hc1 he hB ht hN0 hn0 hnN hr0 hlt


end RestrictedKAP.PIT.AffineSteps.Cells
