module

public import RestrictedAPInverse.Mil26F.Phase4S1Errors

/-!
# [Mil26] Phase 4: Proposition `ph4step1`

Proposition `ph4step1` (arXiv:2609.33733v2/multihom2.tex L1744-L1747, proof L1751-L1817), in the following proof order: small `G_0`; the first round of the abstract BSG theorem on `X` (`ph4x_round`, tuple lengths up to `6d`); the
extension claim for quadruples and Cauchy-Schwarz (`ph4c_claim` with `L = 4`, `ph4x_respected`), which give many
variety-respected additive quadruples in `X'` for the system on `(W₁ ∩ Z₄ ∩ Ṽ_y) ∩ Ṽ_x`; the second round on `X'`; the claim
with `L = 6d`; the error functions (`ph4x_errors`).

* `ph4x_poly`: the bookkeeping of the codimension bounds.
* `ph4step1_succ`: the proposition for `d = d' + 1`.
* `ph4step1`: the proposition (for `d = 0` the statement is about the empty tuple and `ψ = 0` serves).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

lemma ph4x_bd {K B u v t : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hu : 0 ≤ u) (huv : u ≤ v) (ht : t ≤ K * u ^ B) :
    t ≤ K * v ^ B :=
  ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv hB) hK)

/-- `Finset.mem_filter`, for an arbitrary decidability instance (found by unification). -/
lemma ph4x_of_mem_filter {α : Type*} {q : α → Prop} {inst : DecidablePred q} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α q inst s) : a ∈ s ∧ q a :=
  (@Finset.mem_filter α q inst s a).1 h

lemma ph4x_mem_filter_of {α : Type*} {q : α → Prop} {inst : DecidablePred q} {s : Finset α} {a : α}
    (h1 : a ∈ s) (h2 : q a) : a ∈ @Finset.filter α q inst s :=
  (@Finset.mem_filter α q inst s a).2 ⟨h1, h2⟩

/-- Monotonicity of the cardinality of a filter of `univ`, for arbitrary decidability instances. -/
lemma ph4x_card_filter_mono {α : Type*} [Fintype α] {q q' : α → Prop} {i1 : DecidablePred q}
    {i2 : DecidablePred q'} (h : ∀ a, q a → q' a) :
    ((@Finset.filter α q i1 Finset.univ).card : ℝ) ≤ ((@Finset.filter α q' i2 Finset.univ).card : ℝ) :=
  Nat.cast_le.2 (Finset.card_le_card fun a ha =>
    ph4x_mem_filter_of (Finset.mem_univ _) (h a (ph4x_of_mem_filter ha).2))

open Classical in
/-- The count of `Ph4Chain` does not depend on how the tuple length is written. -/
lemma ph4x_card_cast {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] {H : Type} [AddCommGroup H] {r : ℕ}
    {m m' L : ℕ} (h : m = m') (α : LinSys p G₀ G r) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
    (S : Set (∀ i, G i)) (a : Fin L → G₀) :
    (Finset.univ.filter fun b : Fin m → G₀ => Ph4ChainRel α φ X S a b).card =
      (Finset.univ.filter fun b : Fin m' → G₀ => Ph4ChainRel α φ X S a b).card := by
  subst h; rfl

/-- The bookkeeping of the codimension bounds in the proof of `ph4step1`: all codimensions are bounded by `K x^B`,
`x = r + 1 + log (2/c)` (`Lg` stands for `log (2/c)`, the other real parameters for the logarithms of the densities). -/
lemma ph4x_poly (K₁ B₁ K₂ B₂ K₄ B₄ K₆ B₆ Cf Df : ℝ) (hK₁ : 0 < K₁) (hB₁ : 0 < B₁) (hK₂ : 0 < K₂) (hB₂ : 0 < B₂)
    (hK₄ : 0 < K₄) (hB₄ : 0 < B₄) (hK₆ : 0 < K₆) (hB₆ : 0 < B₆) (hCf : 0 < Cf) (hDf : 0 < Df)
    (a₄ b₄ e₂ eκ a₆ e₃ : ℝ) (ha₄0 : 0 ≤ a₄) (hb₄0 : 0 ≤ b₄) (he₂0 : 0 ≤ e₂) (heκ0 : 0 ≤ eκ) (ha₆0 : 0 ≤ a₆)
    (he₃0 : 0 ≤ e₃) (ma : ℕ) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ (∀ (r : ℕ) (Lg : ℝ), 0 ≤ Lg → (r : ℝ) ≤ K * ((r : ℝ) + 1 + Lg) ^ B) ∧
      ∀ (r s₁ t₄ r₄ s₂ t₆ r₆ tf : ℕ) (Lg lb la L₂ lk l6 L₃ : ℝ), 0 ≤ Lg → lb = b₄ * Lg → la = a₄ * Lg →
        0 ≤ L₂ → L₂ ≤ (e₂ + 1) * Lg → lk = eκ * Lg → l6 = a₆ * Lg → 0 ≤ L₃ → L₃ ≤ (2 * e₃ + 1) * Lg →
        (s₁ : ℝ) ≤ K₁ * ((r : ℝ) + 1 + Lg) ^ B₁ →
        (t₄ : ℝ) ≤ K₄ * ((r : ℝ) + s₁ + 1 + lb + la) ^ B₄ →
        (r₄ : ℝ) ≤ K₄ * ((r : ℝ) + s₁ + 1 + lb + la) ^ B₄ →
        (s₂ : ℝ) ≤ K₂ * (((s₁ + t₄ + r₄ : ℕ) : ℝ) + 1 + L₂) ^ B₂ →
        (t₆ : ℝ) ≤ K₆ * ((r : ℝ) + s₁ + 1 + lk + l6) ^ B₆ →
        (r₆ : ℝ) ≤ K₆ * ((r : ℝ) + s₁ + 1 + lk + l6) ^ B₆ →
        (tf : ℝ) ≤ Cf * (((r₄ + r₆ : ℕ) : ℝ) + ((s₂ + t₆ + ma * (r₄ + r₆) : ℕ) : ℝ) + L₃) ^ Df →
        ((s₂ + t₆ + tf : ℕ) : ℝ) ≤ K * ((r : ℝ) + 1 + Lg) ^ B ∧
          ((r₄ + r₆ : ℕ) : ℝ) ≤ K * ((r : ℝ) + 1 + Lg) ^ B := by
  obtain ⟨f₁, hP1, hf1⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = K₁ * x ^ B₁ :=
    ⟨_, ph4t_poly_rpow ph4t_poly_id (fun x hx => by linarith) K₁ B₁ hK₁.le hB₁, fun _ => rfl⟩
  have hf1n : ∀ x : ℝ, 1 ≤ x → 0 ≤ f₁ x := fun x hx => by
    have : (0 : ℝ) ≤ x := by linarith
    rw [hf1]; positivity
  obtain ⟨f₄, hP4, hf4⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = K₄ * (x + f₁ x + (b₄ + a₄) * x) ^ B₄ :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_add (ph4t_poly_add ph4t_poly_id hP1)
      (ph4t_poly_mul ph4t_poly_id (b₄ + a₄) (by positivity)))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        have := hf1n x hx
        positivity) K₄ B₄ hK₄.le hB₄, fun _ => rfl⟩
  have hf4n : ∀ x : ℝ, 1 ≤ x → 0 ≤ f₄ x := fun x hx => by
    have h0 : (0 : ℝ) ≤ x := by linarith
    have := hf1n x hx
    rw [hf4]; positivity
  obtain ⟨f₂, hP2, hf2⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = K₂ * (f₁ x + 2 * f₄ x + (e₂ + 2) * x) ^ B₂ :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_add (ph4t_poly_add hP1 (ph4t_poly_mul hP4 2 (by norm_num)))
      (ph4t_poly_mul ph4t_poly_id (e₂ + 2) (by positivity)))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        have := hf1n x hx
        have := hf4n x hx
        positivity) K₂ B₂ hK₂.le hB₂, fun _ => rfl⟩
  have hf2n : ∀ x : ℝ, 1 ≤ x → 0 ≤ f₂ x := fun x hx => by
    have h0 : (0 : ℝ) ≤ x := by linarith
    have := hf1n x hx
    have := hf4n x hx
    rw [hf2]; positivity
  obtain ⟨f₆, hP6, hf6⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = K₆ * (x + f₁ x + (eκ + a₆) * x) ^ B₆ :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_add (ph4t_poly_add ph4t_poly_id hP1)
      (ph4t_poly_mul ph4t_poly_id (eκ + a₆) (by positivity)))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        have := hf1n x hx
        positivity) K₆ B₆ hK₆.le hB₆, fun _ => rfl⟩
  have hf6n : ∀ x : ℝ, 1 ≤ x → 0 ≤ f₆ x := fun x hx => by
    have h0 : (0 : ℝ) ≤ x := by linarith
    have := hf1n x hx
    rw [hf6]; positivity
  obtain ⟨ff, hPf, hff⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x =
      Cf * (((ma : ℝ) + 1) * (f₄ x + f₆ x) + (f₂ x + f₆ x) + (2 * e₃ + 1) * x) ^ Df :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_add (ph4t_poly_add
        (ph4t_poly_mul (ph4t_poly_add hP4 hP6) ((ma : ℝ) + 1) (by positivity))
        (ph4t_poly_add hP2 hP6)) (ph4t_poly_mul ph4t_poly_id (2 * e₃ + 1) (by positivity)))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        have := hf2n x hx
        have := hf4n x hx
        have := hf6n x hx
        positivity) Cf Df hCf.le hDf, fun _ => rfl⟩
  have hffn : ∀ x : ℝ, 1 ≤ x → 0 ≤ ff x := fun x hx => by
    have h0 : (0 : ℝ) ≤ x := by linarith
    have := hf2n x hx
    have := hf4n x hx
    have := hf6n x hx
    rw [hff]; positivity
  obtain ⟨K, B, hK, hB, hKB⟩ :=
    ph4t_poly_add (ph4t_poly_add (ph4t_poly_add (ph4t_poly_add ph4t_poly_id hP2) hP6) hPf) hP4
  refine ⟨K, B, hK, hB, ?_, ?_⟩
  · intro r Lg hLg
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hx1 : (1 : ℝ) ≤ (r : ℝ) + 1 + Lg := by linarith
    have hKx := hKB _ hx1
    dsimp only at hKx
    have := hf2n _ hx1
    have := hf4n _ hx1
    have := hf6n _ hx1
    have := hffn _ hx1
    linarith
  · intro r s₁ t₄ r₄ s₂ t₆ r₆ tf Lg lb la L₂ lk l6 L₃ hLg hlb hla hL₂0 hL₂ hlk hl6 hL₃0 hL₃ h1 h4t h4r h2 h6t h6r hf
    subst hlb hla hlk hl6
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hs₁0 : (0 : ℝ) ≤ s₁ := Nat.cast_nonneg _
    have ht₄0 : (0 : ℝ) ≤ t₄ := Nat.cast_nonneg _
    have hr₄0 : (0 : ℝ) ≤ r₄ := Nat.cast_nonneg _
    have hs₂0 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
    have ht₆0 : (0 : ℝ) ≤ t₆ := Nat.cast_nonneg _
    have hr₆0 : (0 : ℝ) ≤ r₆ := Nat.cast_nonneg _
    have hma0 : (0 : ℝ) ≤ ma := Nat.cast_nonneg _
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r : ℝ) + 1 + Lg := ⟨_, rfl⟩
    rw [← hx] at h1 ⊢
    have hx1 : 1 ≤ x := by rw [hx]; linarith
    have hLx : Lg ≤ x := by rw [hx]; linarith
    have hrx : (r : ℝ) + 1 ≤ x := by rw [hx]; linarith
    have hKx := hKB x hx1
    dsimp only at hKx
    have h1n := hf1n x hx1
    have h2n := hf2n x hx1
    have h4n := hf4n x hx1
    have h6n := hf6n x hx1
    have hfn := hffn x hx1
    have hs₁' : (s₁ : ℝ) ≤ f₁ x := by rw [hf1]; exact h1
    have hin4 : (r : ℝ) + s₁ + 1 + b₄ * Lg + a₄ * Lg ≤ x + f₁ x + (b₄ + a₄) * x := by
      have hm := mul_le_mul_of_nonneg_left hLx (add_nonneg hb₄0 ha₄0)
      rw [add_mul] at hm
      linarith
    have hin4' : (0 : ℝ) ≤ (r : ℝ) + s₁ + 1 + b₄ * Lg + a₄ * Lg := by positivity
    have ht₄' : (t₄ : ℝ) ≤ f₄ x := by rw [hf4]; exact ph4x_bd hK₄.le hB₄.le hin4' hin4 h4t
    have hr₄' : (r₄ : ℝ) ≤ f₄ x := by rw [hf4]; exact ph4x_bd hK₄.le hB₄.le hin4' hin4 h4r
    have hs₂' : (s₂ : ℝ) ≤ f₂ x := by
      rw [hf2]
      refine ph4x_bd hK₂.le hB₂.le (by positivity) ?_ h2
      push_cast
      have hm := mul_le_mul_of_nonneg_left hLx (show (0 : ℝ) ≤ e₂ + 1 by linarith)
      have e : (e₂ + 2) * x = (e₂ + 1) * x + x := by ring
      rw [e]
      linarith
    have hin6 : (r : ℝ) + s₁ + 1 + eκ * Lg + a₆ * Lg ≤ x + f₁ x + (eκ + a₆) * x := by
      have hm := mul_le_mul_of_nonneg_left hLx (add_nonneg heκ0 ha₆0)
      rw [add_mul] at hm
      linarith
    have hin6' : (0 : ℝ) ≤ (r : ℝ) + s₁ + 1 + eκ * Lg + a₆ * Lg := by positivity
    have ht₆' : (t₆ : ℝ) ≤ f₆ x := by rw [hf6]; exact ph4x_bd hK₆.le hB₆.le hin6' hin6 h6t
    have hr₆' : (r₆ : ℝ) ≤ f₆ x := by rw [hf6]; exact ph4x_bd hK₆.le hB₆.le hin6' hin6 h6r
    have htf' : (tf : ℝ) ≤ ff x := by
      rw [hff]
      refine ph4x_bd hCf.le hDf.le (by positivity) ?_ hf
      push_cast
      have hm1 := mul_le_mul_of_nonneg_left hLx (show (0 : ℝ) ≤ 2 * e₃ + 1 by linarith)
      have hm2 := mul_le_mul_of_nonneg_left (add_le_add hr₄' hr₆') hma0
      have e : ((ma : ℝ) + 1) * (f₄ x + f₆ x) = (ma : ℝ) * (f₄ x + f₆ x) + (f₄ x + f₆ x) := by ring
      rw [e]
      linarith
    constructor
    · push_cast
      linarith
    · push_cast
      linarith

open Classical in
/-- **`Mil26.ph4step1`** for `d = d' + 1`. See `ph4step1`. -/
theorem ph4step1_succ (k : ℕ) (hk : 0 < k) (d' : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        {r : ℕ} (W : MixedLinearMap p G r) (α : LinSys p G₀ G r), W.IsHomogeneous →
        ∀ (Φ : G₀ → MMMap p G H (r + r)), (∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) →
        ∀ (X : Finset G₀) (c : ℝ), 0 < c → c ≤ 1 →
          c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun y : Fin 4 → G₀ =>
            (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y).card : ℝ) →
          ∃ (s : ℕ) (W' : MixedLinearMap p G s) (r' : ℕ) (α' : LinSys p G₀ G r') (X' : Finset G₀) (m : ℕ)
            (ψ : Fin m → (∀ i, G i) → H),
            W'.IsHomogeneous ∧ W'.zeroSet ⊆ W.zeroSet ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
            (s : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            (r' : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            X' ⊆ X ∧ (c / 2) ^ D * (Fintype.card G₀ : ℝ) ≤ X'.card ∧ (m : ℝ) ≤ (2 / c) ^ D ∧
            (∀ j, IsMultilinearOn W'.zeroSet (ψ j)) ∧
            ∀ x : Fin (2 * (d' + 1)) → G₀, (∀ i, x i ∈ X') → IsAdditiveTuple x →
              ∃ j, ∀ z ∈ W'.zeroSet, (∀ i, z ∈ α'.zeroSet (x i)) →
                altMap (fun a => (Φ a).toFun) x z - ψ j z = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨D₁, E₁, hD₁, hE₁, hR1⟩ := ph4x_round k (6 * (d' + 1))
  obtain ⟨D₂, E₂, hD₂, hE₂, hR2⟩ := ph4x_round k (2 * (d' + 1))
  obtain ⟨Ec4, hC4⟩ := ph4c_claim k hk 3 (by norm_num)
  obtain ⟨Ec6, hC6⟩ := ph4c_claim k hk (3 * (2 * d') + 5) (by omega)
  -- the exponents of the densities
  obtain ⟨a₄, ha₄, ha₄0⟩ : ∃ a : ℝ, a = E₁ 4 ∧ 0 ≤ a := ⟨_, rfl, (hE₁ 4).le⟩
  obtain ⟨b₄, hb₄, hb₄0⟩ : ∃ a : ℝ, a = 4 * D₁ ∧ 0 ≤ a := ⟨_, rfl, by positivity⟩
  obtain ⟨e₄, he₄, he₄0⟩ : ∃ a : ℝ, a = (2 * a₄ + 2 * b₄ + 2) * Ec4 ∧ 0 ≤ a := ⟨_, rfl, by positivity⟩
  obtain ⟨e₂, he₂, he₂0⟩ : ∃ a : ℝ, a = 2 * e₄ ∧ 0 ≤ a := ⟨_, rfl, by positivity⟩
  obtain ⟨eκ, heκ, heκ0⟩ : ∃ a : ℝ, a = (e₂ + 1) * E₂ (2 * (d' + 1)) ∧ 0 ≤ a :=
    ⟨_, rfl, mul_nonneg (by positivity) (hE₂ _).le⟩
  obtain ⟨a₆, ha₆, ha₆0⟩ : ∃ a : ℝ, a = E₁ (3 * (2 * d') + 5 + 1) ∧ 0 ≤ a := ⟨_, rfl, (hE₁ _).le⟩
  obtain ⟨e₃, he₃, he₃0⟩ : ∃ a : ℝ, a = (2 * a₆ + 2 * eκ + 2) * Ec6 ∧ 0 ≤ a := ⟨_, rfl, by positivity⟩
  obtain ⟨D, hD0, hDa, hDb, hDc⟩ : ∃ D : ℝ, 0 < D ∧ (e₂ + 1) * D₂ ≤ D ∧ 2 * e₃ + 1 ≤ D ∧ e₂ + 1 + 3 ≤ D := by
    have h1 : 0 ≤ (e₂ + 1) * D₂ := by positivity
    exact ⟨(e₂ + 1) * D₂ + (2 * e₃ + 1) + (e₂ + 1 + 3), by positivity, by linarith, by linarith, by linarith⟩
  have he₂1 : (1 : ℝ) ≤ e₂ + 1 := by linarith
  have he₂le : e₂ ≤ e₂ + 1 := by linarith
  have he₂1' : (0 : ℝ) ≤ e₂ + 1 := by linarith
  have hk4 : 4 ≤ 6 * (d' + 1) := by omega
  have hk6 : 3 * (2 * d') + 5 + 1 ≤ 6 * (d' + 1) := by omega
  have hn1 : 1 ≤ 3 * (2 * d') + 5 + 1 := by omega
  have hk2 : 1 ≤ 2 * (d' + 1) := by omega
  have he36 : 3 * (2 * (d' + 1)) - 1 = 3 * (2 * d') + 5 := by omega
  have hcast : 3 * (2 * (d' + 1)) = 3 * (2 * d') + 5 + 1 := by omega
  refine ⟨D, hD0, fun p _ => ?_⟩
  obtain ⟨K₁, B₁, hK₁, hB₁, hR1p⟩ := hR1 p
  obtain ⟨K₂, B₂, hK₂, hB₂, hR2p⟩ := hR2 p
  obtain ⟨K₄, B₄, hK₄, hB₄, hC4p⟩ := hC4 p
  obtain ⟨K₆, B₆, hK₆, hB₆, hC6p⟩ := hC6 p
  obtain ⟨Cf, Df, hCf, hDf, hFp⟩ := ph4x_errors k p (3 * (2 * d') + 5) (by omega)
  obtain ⟨K, B, hK, hB, hKr, hKB⟩ := ph4x_poly K₁ B₁ K₂ B₂ K₄ B₄ K₆ B₆ Cf Df hK₁ hB₁ hK₂ hB₂ hK₄ hB₄ hK₆ hB₆
    hCf hDf a₄ b₄ e₂ eκ a₆ e₃ ha₄0 hb₄0 he₂0 heκ0 ha₆0 he₃0 (2 * (d' + 1))
  refine ⟨K, B, hK, hB, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r W α hW Φ hdom X c hc hc1 hlarge
  have hc2 : 0 < c / 2 := half_pos hc
  have hc21 : c / 2 ≤ 1 := (half_le_self hc.le).trans hc1
  have hN0 : (0 : ℝ) < (Fintype.card G₀ : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have h2c : (1 : ℝ) ≤ 2 / c := (one_le_div hc).2 (hc1.trans one_le_two)
  have hL0 : 0 ≤ Real.log (2 / c) := Real.log_nonneg h2c
  obtain ⟨φ, hφdef⟩ : ∃ φ : G₀ → (∀ i, G i) → H, φ = fun a => (Φ a).toFun := ⟨_, rfl⟩
  rw [← hφdef]
  have hφW : ∀ a, IsMultilinearOn (W.zeroSet ∩ α.zeroSet a) (φ a) := by
    intro a
    have := (Φ a).isMultilinearOn
    rw [hdom a] at this
    rw [hφdef]
    exact this
  by_cases hsmall : (Fintype.card G₀ : ℝ) < 8 / (c / 2) ^ (e₂ + 1)
  · -- small `G_0`
    have hXne : X.Nonempty := by
      have hpos : (0 : ℝ) < ((Finset.univ.filter fun y : Fin 4 → G₀ =>
          (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hc (pow_pos hN0 3)) hlarge
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.cast_pos.1 hpos)
      exact ⟨y 0, (Finset.mem_filter.1 hy).2.1 0⟩
    obtain ⟨x₀, hx₀⟩ := hXne
    refine ⟨r, W, r, α, {x₀}, 1, fun _ _ => 0, hW, subset_rfl, fun a => subset_rfl, hKr r _ hL0, hKr r _ hL0,
      Finset.singleton_subset_iff.2 hx₀, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_singleton, Nat.cast_one]
      exact le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hc2 hc21 hDc) hN0.le)
        (ph4x_small hc hc1 (e₂ + 1) hN0.le hsmall)
    · rw [Nat.cast_one]
      exact Real.one_le_rpow h2c hD0.le
    · intro j i y a b _ _ _
      simp
    · intro y hy _
      refine ⟨0, fun z _ _ => ?_⟩
      rw [ph4x_const_zero φ x₀ (d' + 1) y (fun i => Finset.mem_singleton.1 (hy i)) z, sub_zero]
  · rw [not_lt] at hsmall
    -- the densities
    have hcs := ph4t_pow_mem hc hc1 he₂1'
    have hc₂ := ph4t_pow_mem hc hc1 he₂0
    have h8 : 8 / c ≤ (Fintype.card G₀ : ℝ) := by
      refine le_trans (div_le_div_of_nonneg_left (by norm_num) hcs.1 ?_) hsmall
      have h := Real.rpow_le_rpow_of_exponent_ge hc2 hc21 he₂1
      rw [Real.rpow_one] at h
      exact h.trans (half_le_self hc.le)
    have h8₂ : 8 / (c / 2) ^ e₂ ≤ (Fintype.card G₀ : ℝ) :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) hcs.1
        (Real.rpow_le_rpow_of_exponent_ge hc2 hc21 he₂le)) hsmall
    -- round 1
    obtain ⟨s₁, W₁, hW₁, hW₁W, hs₁, X', hX'X, hX'card, hch1⟩ :=
      hR1p G H G₀ W α hW Φ hdom X c hc hc1 hlarge h8
    rw [← hφdef] at hch1
    have hφ₁ : ∀ a, IsMultilinearOn (W₁.zeroSet ∩ α.zeroSet a) (φ a) :=
      fun a => (hφW a).mono (Set.inter_subset_inter_left _ hW₁W)
    -- the claim for quadruples
    have hη₄ := ph4t_pow_mem hc hc1 hb₄0
    have hκ₄ := ph4t_pow_mem hc hc1 ha₄0
    obtain ⟨t₄, Z₄, r₄, β₄, hZ₄, ht₄, hr₄, hβ₄α, hcl4⟩ :=
      hC4p G G₀ r α s₁ ((c / 2) ^ b₄) ((c / 2) ^ a₄) hη₄.1 hη₄.2 hκ₄.1 hκ₄.2
    obtain ⟨𝒵₄, h𝒵₄mem, h𝒵₄card⟩ : ∃ 𝒵₄ : Finset (Fin (3 + 1) → G₀),
        (∀ w ∈ 𝒵₄, (∀ j, w j ∈ X') ∧ altSum w = 0) ∧ (c / 2) ^ b₄ * (Fintype.card G₀ : ℝ) ^ 3 ≤ 𝒵₄.card := by
      have h := ph4x_energy X' ((c / 2) ^ D₁) (Real.rpow_pos_of_pos hc2 _).le hX'card
      have e := ph4x_pow_nat hc D₁ 4
      push_cast at e
      rw [e, ← hb₄] at h
      exact ⟨_, fun w hw => (ph4x_of_mem_filter hw).2, h⟩
    obtain ⟨ψ₄, -, hψ₄⟩ := hcl4 W₁ hW₁ H φ X' X hφ₁
      (by rw [ha₄]; exact hch1 4 (by norm_num) hk4) 𝒵₄ h𝒵₄mem h𝒵₄card
    have hψ₄' := (mul_le_mul_of_nonneg_right (ph4x_dens_claim hc hc1 a₄ b₄ Ec4)
      (pow_pos hN0 3).le).trans hψ₄
    rw [← he₄] at hψ₄'
    -- Cauchy-Schwarz: respected quadruples in `X'`
    obtain ⟨y, hy⟩ := ph4x_respected β₄ (W₁.zeroSet ∩ Z₄.zeroSet) ψ₄ φ X' _ ((c / 2) ^ e₄)
      (Real.rpow_pos_of_pos hc2 _).le
      (fun w hw => by
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
        exact ⟨(h𝒵₄mem w hw1).1, (h𝒵₄mem w hw1).2, fun u hu huw => hw2 u hu.1 hu.2 huw⟩) hψ₄'
    have e2 := ph4x_pow_nat hc e₄ 2
    push_cast at e2
    rw [e2, ← he₂] at hy
    -- the second system
    obtain ⟨α₂, hα₂⟩ := ph4t_pad_ls β₄ (Nat.le_add_left r₄ (s₁ + t₄))
    obtain ⟨W₂, hW₂h, hW₂mem⟩ : ∃ W₂ : MixedLinearMap p G (s₁ + t₄ + r₄), W₂.IsHomogeneous ∧
        W₂.zeroSet = (W₁.zeroSet ∩ Z₄.zeroSet) ∩ β₄.zeroSet y :=
      ⟨(W₁.append Z₄).append (linSysAt β₄ y),
        ph4s1_isHomogeneous_append (ph4s1_isHomogeneous_append hW₁ hZ₄) (isHomogeneous_linSysAt _ _), by
        rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append, zeroSet_linSysAt]⟩
    have hW₂W₁ : W₂.zeroSet ⊆ W₁.zeroSet := by
      rw [hW₂mem]; exact fun z hz => hz.1.1
    have hφ₂ : ∀ a, IsMultilinearOn (W₂.zeroSet ∩ α₂.zeroSet a) (φ a) := by
      intro a
      refine (hφ₁ a).mono fun z hz => ⟨hW₂W₁ hz.1, ?_⟩
      have := hz.2
      rw [hα₂] at this
      exact hβ₄α a this
    obtain ⟨Φ₂, hΦ₂fun, hdom₂⟩ : ∃ Φ₂ : G₀ → MMMap p G H ((s₁ + t₄ + r₄) + (s₁ + t₄ + r₄)),
        (∀ a, (Φ₂ a).toFun = φ a) ∧ ∀ a, (Φ₂ a).dom.zeroSet = W₂.zeroSet ∩ α₂.zeroSet a :=
      ⟨sysMMMap W₂ α₂ φ hφ₂, fun _ => rfl, fun a => sysMMMap_dom_zeroSet W₂ α₂ φ hφ₂ a⟩
    have hΦ₂φ : (fun a => (Φ₂ a).toFun) = φ := funext hΦ₂fun
    -- round 2
    obtain ⟨s₂, W₂', hW₂', hW₂'W₂, hs₂, X'', hX''X', hX''card, hch2⟩ :=
      hR2p G H G₀ W₂ α₂ hW₂h Φ₂ hdom₂ X' ((c / 2) ^ e₂) hc₂.1 hc₂.2 (by
        refine hy.trans (ph4x_card_filter_mono fun v hv => ?_)
        obtain ⟨hv1, hv2, hv3⟩ := hv
        refine ⟨hv1, hv2, ?_⟩
        intro u hu
        have hu0 := hu 0
        rw [hdom₂, hW₂mem] at hu0
        simp only [hΦ₂fun]
        refine hv3 u hu0.1.1 hu0.1.2 fun j => ?_
        have huj := hu j
        rw [hdom₂, hα₂] at huj
        exact huj.2) h8₂
    rw [hΦ₂φ] at hch2
    -- the claim for `6d`-tuples
    have hη₆ := ph4t_pow_mem hc hc1 heκ0
    have hκ₆ := ph4t_pow_mem hc hc1 ha₆0
    obtain ⟨t₆, Z₆, r₆, β₆, hZ₆, ht₆, hr₆, hβ₆α, hcl6⟩ :=
      hC6p G G₀ r α s₁ ((c / 2) ^ eκ) ((c / 2) ^ a₆) hη₆.1 hη₆.2 hκ₆.1 hκ₆.2
    have hchain6 : Ph4Chain α φ X' X W₁.zeroSet (3 * (2 * d') + 5 + 1) ((c / 2) ^ a₆) := by
      rw [ha₆]; exact hch1 _ hn1 hk6
    -- the final system and the error functions
    have hδ := ph4t_pow_mem hc hc1 he₃0
    obtain ⟨tf, Zf, hZf, htf, herr⟩ :=
      hFp G G₀ (r₄ + r₆) (β₄.append β₆) (s₂ + t₆) (2 * (d' + 1)) ((c / 2) ^ e₃) hδ.1 hδ.2
    -- the bounds
    obtain ⟨hbs, hbr⟩ := hKB r s₁ t₄ r₄ s₂ t₆ r₆ tf (Real.log (2 / c)) _ _ (Real.log (2 / (c / 2) ^ e₂)) _ _
      (Real.log (((c / 2) ^ e₃) ^ 2 / 2)⁻¹) hL0 (ph4t_log_inv_pow hc b₄) (ph4t_log_inv_pow hc a₄)
      (Real.log_nonneg ((one_le_div hc₂.1).2 (hc₂.2.trans one_le_two))) (ph4x_log_dens hc hc1 e₂)
      (ph4t_log_inv_pow hc eκ) (ph4t_log_inv_pow hc a₆)
      (Real.log_nonneg ((one_le_inv₀ (div_pos (pow_pos hδ.1 2) two_pos)).2
        ((div_le_one two_pos).2 ((pow_le_one₀ hδ.1.le hδ.2).trans one_le_two))))
      (ph4x_log_sq hc hc1 e₃) hs₁ ht₄ hr₄ hs₂ ht₆ hr₆ htf
    obtain ⟨Wc, hWch, hWcmem⟩ : ∃ Wc : MixedLinearMap p G (s₂ + t₆), Wc.IsHomogeneous ∧
        Wc.zeroSet = W₂'.zeroSet ∩ Z₆.zeroSet :=
      ⟨W₂'.append Z₆, ph4s1_isHomogeneous_append hW₂' hZ₆, MixedLinearMap.zeroSet_append _ _⟩
    have hWcW₁ : Wc.zeroSet ⊆ W₁.zeroSet := by
      rw [hWcmem]; exact fun z hz => hW₂W₁ (hW₂'W₂ hz.1)
    have hβh : ∀ a, (β₄.append β₆).zeroSet a = β₄.zeroSet a ∩ β₆.zeroSet a :=
      fun a => LinSys.zeroSet_append _ _ a
    have hφc : ∀ a, IsMultilinearOn (Wc.zeroSet ∩ (β₄.append β₆).zeroSet a) (φ a) := by
      intro a
      refine (hφ₁ a).mono fun z hz => ⟨hWcW₁ hz.1, ?_⟩
      have := hz.2
      rw [hβh] at this
      exact hβ₄α a this.1
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin (2 * (d' + 1)) → G₀), ∀ q, q ∈ Q ↔ (∀ i, q i ∈ X'') ∧ altSum q = 0 :=
      ⟨Finset.univ.filter fun q => (∀ i, q i ∈ X'') ∧ altSum q = 0, fun q => by
        rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩⟩
    let 𝒵q : (Fin (2 * (d' + 1)) → G₀) → Finset (Fin (3 * (2 * d') + 5 + 1) → G₀) := fun q =>
      Finset.univ.filter fun b => Ph4ChainRel α₂ φ X' W₂'.zeroSet q b
    let P6 : ((∀ i, G i) → H) → (Fin (3 * (2 * d') + 5 + 1) → G₀) → Prop := fun ψ b =>
      ∀ z ∈ W₁.zeroSet, z ∈ Z₆.zeroSet → (∀ j, z ∈ β₆.zeroSet (b j)) → ψ z = altMap φ b z
    have hex : ∀ q, ∃ ψq : (∀ i, G i) → H, q ∈ Q →
        (IsMultilinearOn (W₁.zeroSet ∩ Z₆.zeroSet) ψq ∧
          (c / 2) ^ e₃ * (Fintype.card G₀ : ℝ) ^ (3 * (2 * d') + 5) ≤
            (((𝒵q q).filter fun b => P6 ψq b).card : ℝ)) := by
      intro q
      by_cases hq : q ∈ Q
      · obtain ⟨hqX, hqadd⟩ := (hQ q).1 hq
        have h1 : (c / 2) ^ eκ * (Fintype.card G₀ : ℝ) ^ (3 * (2 * d') + 5) ≤ ((𝒵q q).card : ℝ) := by
          have h := hch2 (2 * (d' + 1)) hk2 le_rfl q hqX hqadd
          rw [he36, ph4x_card_cast hcast] at h
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hN0 _).le) h
          rw [heκ]
          exact ph4x_dens_comp hc hc1 (hE₂ _).le
        obtain ⟨ψq, hψq, hcount⟩ := hcl6 W₁ hW₁ H φ X' X hφ₁ hchain6 (𝒵q q)
          (fun b hb => ⟨(Finset.mem_filter.1 hb).2.1, (Finset.mem_filter.1 hb).2.2.1⟩) h1
        refine ⟨ψq, fun _ => ⟨hψq, ?_⟩⟩
        have := (mul_le_mul_of_nonneg_right (ph4x_dens_claim hc hc1 a₆ eκ Ec6)
          (pow_pos hN0 (3 * (2 * d') + 5)).le).trans hcount
        rw [← he₃] at this
        exact this
      · exact ⟨fun _ => 0, fun h => absurd h hq⟩
    choose ψ hψ using hex
    obtain ⟨F, hFQ, hFcard, hFprop⟩ := herr Wc hWch H φ hφc Q (fun q => (𝒵q q).filter fun b => P6 (ψ q) b) ψ
      (fun q hq => (hψ q hq).1.mono (by
        rw [hWcmem]; exact fun z hz => ⟨hW₂W₁ (hW₂'W₂ hz.1), hz.2⟩))
      (fun q hq => ⟨(hψ q hq).2, fun b hb => by
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
        obtain ⟨-, hbadd, hbch⟩ := (Finset.mem_filter.1 hb1).2
        refine ⟨hbadd, fun z hz hzq hzb => ?_, fun z hz hzb => ?_⟩
        · rw [hWcmem] at hz
          refine hbch z hz.1 (fun i => ?_) (fun j => ?_)
          · rw [hα₂]
            have := hzq i
            rw [hβh] at this
            exact this.1
          · rw [hα₂]
            have := hzb j
            rw [hβh] at this
            exact this.1
        · have hz' := hz
          rw [hWcmem] at hz'
          refine hb2 z (hWcW₁ hz) hz'.2 fun j => ?_
          have := hzb j
          rw [hβh] at this
          exact this.2⟩)
    -- the output
    refine ⟨s₂ + t₆ + tf, Wc.append Zf, r₄ + r₆, β₄.append β₆, X'', F.card,
      fun j => ψ (F.equivFin.symm j).1, ph4s1_isHomogeneous_append hWch hZf, ?_, ?_, hbs, hbr,
      hX''X'.trans hX'X, ?_, ?_, ?_, ?_⟩
    · rw [MixedLinearMap.zeroSet_append]
      exact fun z hz => hW₁W (hWcW₁ hz.1)
    · intro a z hz
      rw [hβh] at hz
      exact hβ₄α a hz.1
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hN0.le) hX''card
      exact le_trans (Real.rpow_le_rpow_of_exponent_ge hc2 hc21 hDa) (ph4x_dens_comp hc hc1 hD₂.le)
    · exact hFcard.trans ((ph4x_m_bound hc hc1 e₃).trans (Real.rpow_le_rpow_of_exponent_le h2c hDb))
    · intro j
      have hq := hFQ (F.equivFin.symm j).2
      refine (hψ _ hq).1.mono ?_
      rw [MixedLinearMap.zeroSet_append, hWcmem]
      exact fun z hz => ⟨hW₂W₁ (hW₂'W₂ hz.1.1), hz.1.2⟩
    · intro q hqX hqadd
      have hq : q ∈ Q := (hQ q).2 ⟨hqX, hqadd⟩
      obtain ⟨q', hq', h⟩ := hFprop q hq
      refine ⟨F.equivFin ⟨q', hq'⟩, fun z hz hzq => ?_⟩
      rw [MixedLinearMap.zeroSet_append] at hz
      simp only [Equiv.symm_apply_apply]
      exact h z hz.1 hz.2 hzq

open Classical in
/-- **`Mil26.ph4step1`** ([Mil26] L1744-L1747; proof L1751-L1817), "Abstract Balog-Szemerédi-Gowers step 2", with repairs
of the printed text.

Let `(φ_x : W ∩ V_x → H)_{x ∈ G_0}` be a system of MM-maps (`Φ`, with `W` a homogeneous variety of codimension `r` and
`V_x = α(x, ·)` a linear system of codimension `r`) such that at least `c |G_0|³` additive quadruples in `X` are
variety-respected. Then there are a homogeneous variety `W' ⊆ W` of codimension `s`, a linear system `(V'_a)`, `V'_a ⊆ V_a`, of
codimension `r'`, with `s, r' ≤ K (r + 1 + log (2/c))^B`, a set `X' ⊆ X` with `|X'| ≥ (c/2)^D |G_0|`, and maps
`ψ_1, …, ψ_m`, multilinear on `W'`, with `m ≤ (2/c)^D`, such that every additive `2d`-tuple `x` in `X'` has some `j` with
`∑ (-1)^i φ_{x_i} - ψ_j = 0` on `W' ∩ V'_{x_1} ∩ ⋯ ∩ V'_{x_{2d}}`.

Constants: `D` depends on `k, d` only (it precedes `p`); `K, B` on `k, d, p`. -/
theorem ph4step1 (k : ℕ) (hk : 0 < k) (d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        {r : ℕ} (W : MixedLinearMap p G r) (α : LinSys p G₀ G r), W.IsHomogeneous →
        ∀ (Φ : G₀ → MMMap p G H (r + r)), (∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) →
        ∀ (X : Finset G₀) (c : ℝ), 0 < c → c ≤ 1 →
          c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun y : Fin 4 → G₀ =>
            (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y).card : ℝ) →
          ∃ (s : ℕ) (W' : MixedLinearMap p G s) (r' : ℕ) (α' : LinSys p G₀ G r') (X' : Finset G₀) (m : ℕ)
            (ψ : Fin m → (∀ i, G i) → H),
            W'.IsHomogeneous ∧ W'.zeroSet ⊆ W.zeroSet ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
            (s : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            (r' : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            X' ⊆ X ∧ (c / 2) ^ D * (Fintype.card G₀ : ℝ) ≤ X'.card ∧ (m : ℝ) ≤ (2 / c) ^ D ∧
            (∀ j, IsMultilinearOn W'.zeroSet (ψ j)) ∧
            ∀ x : Fin (2 * d) → G₀, (∀ i, x i ∈ X') → IsAdditiveTuple x →
              ∃ j, ∀ z ∈ W'.zeroSet, (∀ i, z ∈ α'.zeroSet (x i)) →
                altMap (fun a => (Φ a).toFun) x z - ψ j z = 0 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    obtain ⟨D, hD, h⟩ := ph4step1_succ k hk 0
    refine ⟨D, hD, fun p _ => ?_⟩
    obtain ⟨K, B, hK, hB, h'⟩ := h p
    refine ⟨K, B, hK, hB, ?_⟩
    intro G _ _ _ H _ _ G₀ _ _ _ r W α hW Φ hdom X c hc hc1 hlarge
    obtain ⟨s, W', r', α', X', m, ψ, h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ :=
      h' G H G₀ W α hW Φ hdom X c hc hc1 hlarge
    refine ⟨s, W', r', α', X', 1, fun _ _ => 0, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_⟩
    · rw [Nat.cast_one]
      exact Real.one_le_rpow ((one_le_div hc).2 (hc1.trans one_le_two)) hD.le
    · intro j i y a b _ _ _
      simp
    · intro x _ _
      exact ⟨0, fun z _ _ => by simp [altMap]⟩
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact ph4step1_succ k hk d'

end RestrictedAPInverse.Mil26F
