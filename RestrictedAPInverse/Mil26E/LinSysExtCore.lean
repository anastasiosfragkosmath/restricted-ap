module

public import RestrictedAPInverse.Mil26E.LinSysVanishTuple
public import RestrictedAPInverse.Mil26E.DisplaysE

/-!
# [Mil26] §3: `linsystextns-induction`, the gluing argument at the level of sets
Steps of `linsystextns-induction` (arXiv:2609.33733v2/multihom2.tex L1085-L1119): `pair-extension-theta`,
`triangle-compatibility`, `apply-induction-hypothesis`, `fix-Psi-by-vanishing`, `agreement-of-Psi`,
`final-application`, in the form of one statement about sets, `ext_core`.

The inputs of the argument are abstract properties of sets:
* `PairExt`: the conclusion of `simextcorsinglevar` for one pair `(x, y)` (existence of the common extension `θ_{x,y}`);
* `TripVan`: the conclusion of `vanishingmmmaps` for one triple (display `triangleQR` and L1093-L1097);
* `GlueS`: the conclusion of the induction hypothesis for one variety;
* `VanS`: the conclusion of `lin-sys-vanishing` for one variety.

Deviations from the printed proof:
* the sets `T_x` are replaced by counts of triples: `θ_{x,y} = θ_{x',y}` (L1111) is obtained from `TripVan` for the triple
  `(y, x, x')` directly (the difference vanishes on `{ρ_y = 0}` and on `{ρ_x = ρ_{x'} = 0}`), so neither the symmetry
  `θ_{x,y} = θ_{y,x}` nor "`y ∈ X''`" is needed;
* the varieties `V^{IH}_x`, `V^{IH}_{x'}` of L1114-L1118 are not used;
* the densities: `|X''| ≥ (c₁/2)|G_0|`, the pairs for the induction hypothesis have density `c₁²/2`, the pairs `(x, x')`
  density `c₁²c₂²/16`, each with `c₁²c₂²/16 |G_0|` elements `y`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace RestrictedAPInverse.Mil26E

section SetLevel

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {A : Type}

/-- The conclusion of `Mil26.simextcorsinglevar` for the variety `D` and the two varieties `Rx`, `Ry` (existence only). -/
def PairExt (p : ℕ) (D Rx Ry : Set (∀ i, G i)) : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H] (φ ψ : (∀ i, G i) → H),
    IsMultilinearOn (D ∩ Rx) φ → IsMultilinearOn (D ∩ Ry) ψ →
    (∀ u, u ∈ D → u ∈ Rx → u ∈ Ry → φ u = ψ u) →
    ∃ θ : (∀ i, G i) → H, IsMultilinearOn D θ ∧ (∀ u, u ∈ D → u ∈ Rx → θ u = φ u) ∧
      ∀ u, u ∈ D → u ∈ Ry → θ u = ψ u

/-- The conclusion of `Mil26.vanishingmmmaps` for the variety `D`, with `Q₁ = R₀` and `Q₂ = R₁ ∩ R₂`. -/
def TripVan (p : ℕ) (D R₀ R₁ R₂ : Set (∀ i, G i)) : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H] (Θ : (∀ i, G i) → H), IsMultilinearOn D Θ →
    (∀ u, u ∈ D → u ∈ R₀ → Θ u = 0) → (∀ u, u ∈ D → u ∈ R₁ → u ∈ R₂ → Θ u = 0) → ∀ u, u ∈ D → Θ u = 0

open Classical in
/-- The conclusion of `Mil26.linsystextns` for one variety `Wx`, at the level of sets: density `c` of agreeing pairs gives a
multilinear `Ψ` on `Wx ∩ ZI` that equals `φ_a` on `Wx ∩ ZI ∩ LI a` for at least `c'|G_0|` elements `a ∈ X`. -/
def GlueS (p : ℕ) [Fintype A] (c c' : ℝ) (Wx : Set (∀ i, G i)) (L : A → Set (∀ i, G i))
    (ZI : Set (∀ i, G i)) (LI : A → Set (∀ i, G i)) : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H] (X : Finset A) (φ : A → (∀ i, G i) → H),
    (∀ a ∈ X, IsMultilinearOn (Wx ∩ L a) (φ a)) → AgreeingPairs X c Wx L φ →
    ∃ Ψ : (∀ i, G i) → H, IsMultilinearOn (Wx ∩ ZI) Ψ ∧
      c' * (Fintype.card A : ℝ) ≤
        ((X.filter fun a => ∀ u, u ∈ Wx → u ∈ ZI → u ∈ LI a → Ψ u = φ a u).card : ℝ)

open Classical in
/-- The conclusion of `lin-sys-vanishing` for one variety `Wx`, at the level of sets. -/
def VanS (p : ℕ) [Fintype A] (c : ℝ) (Wx : Set (∀ i, G i)) (LI : A → Set (∀ i, G i))
    (Z : Set (∀ i, G i)) : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H] (φ : (∀ i, G i) → H), IsMultilinearOn Wx φ →
    c * (Fintype.card A : ℝ) ≤ ((univ.filter fun a : A => ∀ u, u ∈ Wx → u ∈ LI a → φ u = 0).card : ℝ) →
    ∀ u, u ∈ Wx → u ∈ Z → φ u = 0

/-- The difference of two maps multilinear on a set. -/
lemma extMl_sub {S : Set (∀ i, G i)} {H : Type} [AddCommGroup H] {f g : (∀ i, G i) → H}
    (hf : IsMultilinearOn S f) (hg : IsMultilinearOn S g) : IsMultilinearOn S (fun x => f x - g x) := by
  intro i x a b h1 h2 h3
  have e1 := hf i x a b h1 h2 h3
  have e2 := hg i x a b h1 h2 h3
  simp only
  rw [← e1, ← e2]
  abel

end SetLevel

section Counting

/-- The number of points of a subset of a product is the sum of the sizes of its fibres over the first factor. -/
lemma fiber_sum_fst {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop) [DecidablePred P]
    [∀ a, DecidablePred fun b : B => P (a, b)] :
    ((univ.filter P).card : ℝ) = ∑ a : A, ((univ.filter fun b : B => P (a, b)).card : ℝ) := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> rfl

/-- The same for the fibres over the second factor. -/
lemma fiber_sum_snd {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop) [DecidablePred P]
    [∀ b, DecidablePred fun a : A => P (a, b)] :
    ((univ.filter P).card : ℝ) = ∑ b : B, ((univ.filter fun a : A => P (a, b)).card : ℝ) := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

/-- Markov's inequality for the fibres over the first factor. -/
lemma fiber_markov {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop) [DecidablePred P]
    [∀ a, DecidablePred fun b : B => P (a, b)] (M t : ℝ)
    [DecidablePred fun a : A => t < ((univ.filter fun b : B => P (a, b)).card : ℝ)] (ht : 0 < t)
    (h : ((univ.filter P).card : ℝ) ≤ M) :
    ((univ.filter fun a : A => t < ((univ.filter fun b : B => P (a, b)).card : ℝ)).card : ℝ) ≤ M / t := by
  rw [le_div_iff₀ ht]
  rw [fiber_sum_fst] at h
  refine le_trans ?_ h
  set S := univ.filter fun a : A => t < ((univ.filter fun b : B => P (a, b)).card : ℝ) with hS
  calc (S.card : ℝ) * t = ∑ _a ∈ S, t := by simp
    _ ≤ ∑ a ∈ S, ((univ.filter fun b : B => P (a, b)).card : ℝ) :=
        Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2.le
    _ ≤ ∑ a : A, ((univ.filter fun b : B => P (a, b)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _

end Counting

section Core

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {A : Type}

open Classical in
/-- **`linsystextns-induction`, the gluing argument** ([Mil26] L1085-L1119) at the level of sets. `V_a = L a ∩ B a ∩ R a`
(`V^low_a`, `{β_a = 0}`, `{ρ_a = 0}`), `X'` is a clique for the agreement on `W'`, the pairs without a common extension and
the triples without the vanishing property are at most `ε|G_0|²`, `ε|G_0|³` in number, `ε ≤ c₁³c₂²/32`. -/
theorem ext_core {p : ℕ} [Fintype A] [Nonempty A]
    (W' Zβ ZI Zt Z' ZI2 : Set (∀ i, G i)) (L B R LI LI2 : A → Set (∀ i, G i))
    (c₁ c₂ c₅ ε : ℝ) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hc₂ : 0 < c₂) (hc₂1 : c₂ ≤ 1)
    (hε : ε ≤ c₁ ^ 3 * c₂ ^ 2 / 32)
    (hZβ : ∀ a, Zβ ⊆ B a) (hLI : ∀ a, LI a ⊆ L a)
    (hG1 : ∀ x, GlueS p (c₁ ^ 2 / 2) c₂ (W' ∩ Zβ ∩ L x) L ZI LI)
    (hV1 : ∀ x, VanS p c₂ (W' ∩ Zβ ∩ ZI ∩ (L x ∩ B x ∩ R x)) LI Zt)
    (hV2 : ∀ x x', VanS p (c₁ ^ 2 * c₂ ^ 2 / 16) (W' ∩ Zβ ∩ ZI ∩ L x ∩ L x') LI Z')
    (hG2 : GlueS p (c₁ ^ 2 * c₂ ^ 2 / 16) c₅ (W' ∩ Zβ ∩ ZI ∩ Z') L ZI2 LI2)
    (hPE : ((univ.filter fun q : A × A =>
        ¬ PairExt p (W' ∩ L q.1 ∩ L q.2 ∩ B q.1 ∩ B q.2) (R q.1) (R q.2)).card : ℝ) ≤
      ε * (Fintype.card A : ℝ) ^ 2)
    (hTV : ((univ.filter fun q : A × (A × A) =>
        ¬ TripVan p (W' ∩ L q.1 ∩ L q.2.1 ∩ L q.2.2 ∩ B q.1 ∩ B q.2.1 ∩ B q.2.2)
          (R q.1) (R q.2.1) (R q.2.2)).card : ℝ) ≤ ε * (Fintype.card A : ℝ) ^ 3)
    (H : Type) [AddCommGroup H] [Module (ZMod p) H] (X' : Finset A) (φ : A → (∀ i, G i) → H)
    (hφ : ∀ a ∈ X', IsMultilinearOn (W' ∩ (L a ∩ B a ∩ R a)) (φ a))
    (hX' : c₁ * (Fintype.card A : ℝ) ≤ X'.card)
    (hcl : ∀ x ∈ X', ∀ y ∈ X', ∀ u, u ∈ W' → u ∈ L x ∩ B x ∩ R x → u ∈ L y ∩ B y ∩ R y → φ x u = φ y u) :
    ∃ Ψ : (∀ i, G i) → H, IsMultilinearOn (W' ∩ Zβ ∩ ZI ∩ Z' ∩ ZI2) Ψ ∧
      c₅ * (Fintype.card A : ℝ) ≤ ((X'.filter fun a => ∀ u, u ∈ W' ∩ Zβ ∩ ZI ∩ Z' ∩ ZI2 → u ∈ Zt →
        u ∈ L a ∩ B a ∩ R a → u ∈ LI2 a → Ψ u = φ a u).card : ℝ) := by
  set N : ℝ := (Fintype.card A : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set PE : A → A → Prop := fun x y => PairExt p (W' ∩ L x ∩ L y ∩ B x ∩ B y) (R x) (R y) with hPEd
  set TV : A → A → A → Prop := fun x y z =>
    TripVan p (W' ∩ L x ∩ L y ∩ L z ∩ B x ∩ B y ∩ B z) (R x) (R y) (R z) with hTVd
  -- the common extensions `θ_{x,y}`
  have hθex : ∀ x y, ∃ θ : (∀ i, G i) → H, x ∈ X' → y ∈ X' → PE x y →
      IsMultilinearOn (W' ∩ L x ∩ L y ∩ B x ∩ B y) θ ∧
      (∀ u, u ∈ W' ∩ L x ∩ L y ∩ B x ∩ B y → u ∈ R x → θ u = φ x u) ∧
      ∀ u, u ∈ W' ∩ L x ∩ L y ∩ B x ∩ B y → u ∈ R y → θ u = φ y u := by
    intro x y
    by_cases h : x ∈ X' ∧ y ∈ X' ∧ PE x y
    · obtain ⟨hx, hy, hpe⟩ := h
      obtain ⟨θ, h1, h2, h3⟩ := hpe H (φ x) (φ y)
        ((hφ x hx).mono (by
          rintro u ⟨⟨⟨⟨⟨hW, hLx⟩, hLy⟩, hBx⟩, hBy⟩, hRx⟩
          exact ⟨hW, ⟨hLx, hBx⟩, hRx⟩))
        ((hφ y hy).mono (by
          rintro u ⟨⟨⟨⟨⟨hW, hLx⟩, hLy⟩, hBx⟩, hBy⟩, hRy⟩
          exact ⟨hW, ⟨hLy, hBy⟩, hRy⟩))
        (by
          rintro u ⟨⟨⟨⟨hW, hLx⟩, hLy⟩, hBx⟩, hBy⟩ hRx hRy
          exact hcl x hx y hy u hW ⟨⟨hLx, hBx⟩, hRx⟩ ⟨⟨hLy, hBy⟩, hRy⟩)
      exact ⟨θ, fun _ _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun hx hy hpe => absurd ⟨hx, hy, hpe⟩ h⟩
  choose θ hθ using hθex
  -- the good vertices
  set δ : ℝ := c₁ ^ 2 / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  set b2 : A → ℝ := fun x => ((univ.filter fun y : A => ¬ PE x y).card : ℝ) with hb2
  set b3 : A → ℝ := fun x => ((univ.filter fun q : A × A => ¬ TV x q.1 q.2).card : ℝ) with hb3
  have hεδ : ε ≤ δ * (c₁ / 4) := by
    have h1 : c₁ ^ 3 * c₂ ^ 2 / 32 ≤ c₁ ^ 3 / 32 := by
      have : c₂ ^ 2 ≤ 1 := pow_le_one₀ hc₂.le hc₂1
      have h3 : 0 < c₁ ^ 3 := by positivity
      nlinarith
    rw [hδ]; nlinarith
  have hBad2 : ((univ.filter fun x : A => δ * N < b2 x).card : ℝ) ≤ c₁ / 4 * N := by
    have h := fiber_markov (fun q : A × A => ¬ PE q.1 q.2) (ε * N ^ 2) (δ * N) (by positivity) hPE
    refine h.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hεδ (sq_nonneg N)]
  have hBad3 : ((univ.filter fun x : A => δ * N ^ 2 < b3 x).card : ℝ) ≤ c₁ / 4 * N := by
    have h := fiber_markov (fun q : A × (A × A) => ¬ TV q.1 q.2.1 q.2.2) (ε * N ^ 3) (δ * N ^ 2)
      (by positivity) hTV
    refine h.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h3 : 0 ≤ N ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hεδ h3]
  set X'' : Finset A := X'.filter fun x => b2 x ≤ δ * N ∧ b3 x ≤ δ * N ^ 2 with hX''
  have hX''sub : ∀ x ∈ X'', x ∈ X' := fun x hx => (Finset.mem_filter.1 hx).1
  have hX''card : c₁ / 2 * N ≤ (X''.card : ℝ) := by
    have hsub : X' ⊆ X'' ∪ ((univ.filter fun x : A => δ * N < b2 x) ∪
        (univ.filter fun x : A => δ * N ^ 2 < b3 x)) := by
      intro x hx
      by_cases h2 : δ * N < b2 x
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [h2]))
      · by_cases h3 : δ * N ^ 2 < b3 x
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [h3]))
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, not_lt.1 h2, not_lt.1 h3⟩)
    have h1 : (X'.card : ℝ) ≤ X''.card + ((univ.filter fun x : A => δ * N < b2 x).card +
        (univ.filter fun x : A => δ * N ^ 2 < b3 x).card) := by
      have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith
  -- the induction hypothesis for each good vertex
  set Xx : A → Finset A := fun x => X'.filter fun y => PE x y with hXx
  have hΨex : ∀ x, ∃ Ψx : (∀ i, G i) → H, x ∈ X'' → IsMultilinearOn (W' ∩ Zβ ∩ L x ∩ ZI) Ψx ∧
      c₂ * N ≤ (((Xx x).filter fun y => ∀ u, u ∈ W' ∩ Zβ ∩ L x → u ∈ ZI → u ∈ LI y →
        Ψx u = θ x y u).card : ℝ) := by
    intro x
    by_cases hx : x ∈ X''
    · have hxX' := hX''sub x hx
      obtain ⟨hxb2, hxb3⟩ := (Finset.mem_filter.1 hx).2
      have hml : ∀ y ∈ Xx x, IsMultilinearOn (W' ∩ Zβ ∩ L x ∩ L y) (θ x y) := by
        intro y hy
        obtain ⟨hyX', hpe⟩ := Finset.mem_filter.1 hy
        refine (hθ x y hxX' hyX' hpe).1.mono ?_
        rintro u ⟨⟨⟨hW, hZ⟩, hLx⟩, hLy⟩
        exact ⟨⟨⟨⟨hW, hLx⟩, hLy⟩, hZβ x hZ⟩, hZβ y hZ⟩
      have hagree : AgreeingPairs (Xx x) (c₁ ^ 2 / 2) (W' ∩ Zβ ∩ L x) L (θ x) := by
        unfold AgreeingPairs
        set S := ((Xx x) ×ˢ (Xx x)).filter fun q : A × A => TV x q.1 q.2 with hS
        have hSsub : S ⊆ ((Xx x) ×ˢ (Xx x)).filter fun q : A × A =>
            AgreeingPair (W' ∩ Zβ ∩ L x) L (θ x) q.1 q.2 := by
          intro q hq
          obtain ⟨hq1, htv⟩ := Finset.mem_filter.1 hq
          obtain ⟨hy, hz⟩ := Finset.mem_product.1 hq1
          obtain ⟨hyX', hpey⟩ := Finset.mem_filter.1 hy
          obtain ⟨hzX', hpez⟩ := Finset.mem_filter.1 hz
          refine Finset.mem_filter.2 ⟨hq1, ?_⟩
          rintro u ⟨⟨hW, hZ⟩, hLx⟩ hLy hLz
          obtain ⟨hy1, hy2, hy3⟩ := hθ x q.1 hxX' hyX' hpey
          obtain ⟨hz1, hz2, hz3⟩ := hθ x q.2 hxX' hzX' hpez
          have key := htv H (fun u => θ x q.1 u - θ x q.2 u)
            (extMl_sub (hy1.mono (by
                rintro v ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
                exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩))
              (hz1.mono (by
                rintro v ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
                exact ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h7⟩)))
            (by
              rintro v ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ hR
              show θ x q.1 v - θ x q.2 v = 0
              rw [hy2 v ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩ hR, hz2 v ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h7⟩ hR, sub_self])
            (by
              rintro v ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ hRy hRz
              show θ x q.1 v - θ x q.2 v = 0
              rw [hy3 v ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩ hRy, hz3 v ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h7⟩ hRz,
                hcl q.1 hyX' q.2 hzX' v h1 ⟨⟨h3, h6⟩, hRy⟩ ⟨⟨h4, h7⟩, hRz⟩, sub_self])
            u ⟨⟨⟨⟨⟨⟨hW, hLx⟩, hLy⟩, hLz⟩, hZβ x hZ⟩, hZβ q.1 hZ⟩, hZβ q.2 hZ⟩
          exact sub_eq_zero.1 key
        refine le_trans ?_ (Nat.cast_le.2 (Finset.card_le_card hSsub))
        -- the size of `Xx x`
        have hXxc : c₁ * N - δ * N ≤ ((Xx x).card : ℝ) := by
          have hsub : X' ⊆ Xx x ∪ univ.filter fun y : A => ¬ PE x y := by
            intro y hy
            by_cases h : PE x y
            · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, h⟩)
            · exact Finset.mem_union_right _ (by simp [h])
          have h1 : (X'.card : ℝ) ≤ (Xx x).card + b2 x := by
            have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            show (X'.card : ℝ) ≤ (Xx x).card + ((univ.filter fun y : A => ¬ PE x y).card : ℝ)
            exact_mod_cast this
          linarith
        have hScard : ((Xx x).card : ℝ) ^ 2 - b3 x ≤ (S.card : ℝ) := by
          have hsub : (Xx x) ×ˢ (Xx x) ⊆ S ∪ univ.filter fun q : A × A => ¬ TV x q.1 q.2 := by
            intro q hq
            by_cases h : TV x q.1 q.2
            · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h⟩)
            · exact Finset.mem_union_right _ (by simp [h])
          have h1 : (((Xx x) ×ˢ (Xx x)).card : ℝ) ≤ S.card + b3 x := by
            have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            show (((Xx x) ×ˢ (Xx x)).card : ℝ) ≤ S.card +
              ((univ.filter fun q : A × A => ¬ TV x q.1 q.2).card : ℝ)
            exact_mod_cast this
          rw [Finset.card_product] at h1
          push_cast at h1
          nlinarith
        have hlow : 0 ≤ c₁ * N - δ * N := by
          have : δ ≤ c₁ := by rw [hδ]; nlinarith
          nlinarith
        have hsq : (c₁ * N - δ * N) ^ 2 ≤ ((Xx x).card : ℝ) ^ 2 := pow_le_pow_left₀ hlow hXxc 2
        have hfin : c₁ ^ 2 / 2 * N ^ 2 ≤ (c₁ * N - δ * N) ^ 2 - δ * N ^ 2 := by
          have e : (c₁ * N - δ * N) ^ 2 - δ * N ^ 2 = ((c₁ - δ) ^ 2 - δ) * N ^ 2 := by ring
          rw [e]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg N)
          rw [hδ]
          nlinarith [sq_nonneg (c₁ ^ 2), pow_pos hc₁ 3, pow_pos hc₁ 2]
        show c₁ ^ 2 / 2 * N ^ 2 ≤ (S.card : ℝ)
        linarith
      obtain ⟨Ψx, hΨ1, hΨ2⟩ := hG1 x H (Xx x) (θ x) hml hagree
      exact ⟨Ψx, fun _ => ⟨hΨ1, hΨ2⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose Ψ hΨ using hΨex
  set Sx : A → Finset A := fun x => (Xx x).filter fun y => ∀ u, u ∈ W' ∩ Zβ ∩ L x → u ∈ ZI →
    u ∈ LI y → Ψ x u = θ x y u with hSx
  -- `Ψ_x = φ_x`
  have hfix : ∀ x ∈ X'', ∀ u, u ∈ W' ∩ Zβ ∩ ZI ∩ (L x ∩ B x ∩ R x) → u ∈ Zt → Ψ x u = φ x u := by
    intro x hx u hu hZt
    have hxX' := hX''sub x hx
    obtain ⟨hΨ1, hΨ2⟩ := hΨ x hx
    have key := hV1 x H (fun u => Ψ x u - φ x u)
      (extMl_sub (hΨ1.mono (by
          rintro v ⟨⟨⟨hW, hZ⟩, hI⟩, ⟨hLx, hBx⟩, hRx⟩
          exact ⟨⟨⟨hW, hZ⟩, hLx⟩, hI⟩))
        ((hφ x hxX').mono (by
          rintro v ⟨⟨⟨hW, hZ⟩, hI⟩, hV⟩
          exact ⟨hW, hV⟩)))
      (by
        refine hΨ2.trans (Nat.cast_le.2 (Finset.card_le_card ?_))
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
        obtain ⟨hyX', hpe⟩ := Finset.mem_filter.1 hy1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rintro v ⟨⟨⟨hW, hZ⟩, hI⟩, ⟨hLx, hBx⟩, hRx⟩ hLIy
        show Ψ x v - φ x v = 0
        rw [hy2 v ⟨⟨hW, hZ⟩, hLx⟩ hI hLIy,
          (hθ x y hxX' hyX' hpe).2.1 v ⟨⟨⟨⟨hW, hLx⟩, hLI y hLIy⟩, hBx⟩, hZβ y hZ⟩ hRx, sub_self])
      u hu hZt
    exact sub_eq_zero.1 key
  -- the triples
  set c₄ : ℝ := c₁ ^ 2 * c₂ ^ 2 / 16 with hc₄
  have hc₄0 : 0 < c₄ := by positivity
  set M : A → Finset A := fun y => X''.filter fun x => y ∈ Sx x with hM
  have hMsum : c₁ / 2 * N * (c₂ * N) ≤ ∑ y : A, ((M y).card : ℝ) := by
    have e1 : ∑ y : A, ((M y).card : ℝ) = ∑ x ∈ X'', ((Sx x).card : ℝ) := by
      have : ∀ y : A, ((M y).card : ℝ) = ∑ x ∈ X'', (if y ∈ Sx x then (1 : ℝ) else 0) := by
        intro y
        rw [hM, Finset.card_filter]
        push_cast
        rfl
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp
    rw [e1]
    calc c₁ / 2 * N * (c₂ * N) ≤ (X''.card : ℝ) * (c₂ * N) :=
          mul_le_mul_of_nonneg_right hX''card (by positivity)
      _ = ∑ _x ∈ X'', c₂ * N := by simp
      _ ≤ ∑ x ∈ X'', ((Sx x).card : ℝ) := Finset.sum_le_sum fun x hx => (hΨ x hx).2
  have hMsq : (c₁ / 2 * N * (c₂ * N)) ^ 2 ≤ N * ∑ y : A, ((M y).card : ℝ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A) (fun y => ((M y).card : ℝ))
      (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (c₁ / 2 * N * (c₂ * N)) ^ 2 ≤ (∑ y : A, ((M y).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hMsum 2
    rw [hN]
    linarith
  set Good : Finset (A × (A × A)) := univ.filter fun q : A × (A × A) =>
    (q.2.1 ∈ M q.1 ∧ q.2.2 ∈ M q.1) ∧ TV q.1 q.2.1 q.2.2 with hGood
  have hGoodc : 2 * c₄ * N ^ 3 ≤ (Good.card : ℝ) := by
    set 𝒯 : Finset (A × (A × A)) := univ.filter fun q : A × (A × A) => q.2.1 ∈ M q.1 ∧ q.2.2 ∈ M q.1
      with h𝒯
    have h𝒯c : (𝒯.card : ℝ) = ∑ y : A, ((M y).card : ℝ) ^ 2 := by
      rw [h𝒯, fiber_sum_fst (fun q : A × (A × A) => q.2.1 ∈ M q.1 ∧ q.2.2 ∈ M q.1)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : (univ.filter fun b : A × A => b.1 ∈ M y ∧ b.2 ∈ M y) = M y ×ˢ M y := by
        ext b; simp
      rw [this, Finset.card_product]
      push_cast
      ring
    have hsub : 𝒯 ⊆ Good ∪ univ.filter fun q : A × (A × A) => ¬ TV q.1 q.2.1 q.2.2 := by
      intro q hq
      by_cases h : TV q.1 q.2.1 q.2.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2, h⟩)
      · exact Finset.mem_union_right _ (by simp [h])
    have h1 : (𝒯.card : ℝ) ≤ Good.card + ε * N ^ 3 := by
      have h2 : (𝒯.card : ℝ) ≤ Good.card +
          ((univ.filter fun q : A × (A × A) => ¬ TV q.1 q.2.1 q.2.2).card : ℝ) := by
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        exact_mod_cast this
      linarith
    have h3 : ε * N ^ 3 ≤ c₁ ^ 2 * c₂ ^ 2 / 8 * N ^ 3 := by
      refine mul_le_mul_of_nonneg_right (hε.trans ?_) (by positivity)
      have : 0 ≤ c₁ ^ 2 * c₂ ^ 2 := by positivity
      nlinarith
    have h4 : c₁ ^ 2 * c₂ ^ 2 / 4 * N ^ 3 ≤ (𝒯.card : ℝ) := by
      rw [h𝒯c]
      have e : (c₁ / 2 * N * (c₂ * N)) ^ 2 = N * (c₁ ^ 2 * c₂ ^ 2 / 4 * N ^ 3) := by ring
      rw [e] at hMsq
      exact le_of_mul_le_mul_left hMsq hN0
    rw [hc₄]
    linarith
  set n : A × A → ℝ := fun q => ((univ.filter fun y : A => (y, q) ∈ Good).card : ℝ) with hn
  set P₂ : Finset (A × A) := (X'' ×ˢ X'').filter fun q => c₄ * N ≤ n q with hP₂
  have hP₂c : c₄ * N ^ 2 ≤ (P₂.card : ℝ) := by
    have e1 : (Good.card : ℝ) = ∑ q : A × A, n q := by
      have h := fiber_sum_snd (fun q : A × (A × A) => q ∈ Good)
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
      exact h
    have hnle : ∀ q, n q ≤ N := by
      intro q
      show ((univ.filter fun y : A => (y, q) ∈ Good).card : ℝ) ≤ (Fintype.card A : ℝ)
      exact_mod_cast Finset.card_le_univ _
    have hn0 : ∀ q, q ∉ X'' ×ˢ X'' → n q = 0 := by
      intro q hq
      show ((univ.filter fun y : A => (y, q) ∈ Good).card : ℝ) = 0
      have : (univ.filter fun y : A => (y, q) ∈ Good) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun y _ hy => hq ?_
        obtain ⟨⟨h1, h2⟩, _⟩ := (Finset.mem_filter.1 hy).2
        exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1⟩
      rw [this]; simp
    have e2 : ∑ q : A × A, n q = ∑ q ∈ X'' ×ˢ X'', n q :=
      (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => hn0 q hq).symm
    have e3 : ∑ q ∈ X'' ×ˢ X'', n q ≤ P₂.card * N + N ^ 2 * (c₄ * N) := by
      rw [← Finset.sum_filter_add_sum_filter_not (X'' ×ˢ X'') (fun q => c₄ * N ≤ n q)]
      refine add_le_add ?_ ?_
      · calc ∑ q ∈ P₂, n q ≤ ∑ _q ∈ P₂, N := Finset.sum_le_sum fun q _ => hnle q
          _ = P₂.card * N := by simp
      · calc ∑ q ∈ (X'' ×ˢ X'').filter (fun q => ¬ c₄ * N ≤ n q), n q
            ≤ ∑ _q ∈ (X'' ×ˢ X'').filter (fun q => ¬ c₄ * N ≤ n q), c₄ * N :=
              Finset.sum_le_sum fun q hq => (not_le.1 (Finset.mem_filter.1 hq).2).le
          _ = (((X'' ×ˢ X'').filter (fun q => ¬ c₄ * N ≤ n q)).card : ℝ) * (c₄ * N) := by simp
          _ ≤ N ^ 2 * (c₄ * N) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h1 : ((X'' ×ˢ X'').filter (fun q => ¬ c₄ * N ≤ n q)).card ≤ Fintype.card (A × A) :=
                Finset.card_le_univ _
              have h2 : (Fintype.card (A × A) : ℝ) = N ^ 2 := by
                rw [Fintype.card_prod, hN]; push_cast; ring
              rw [← h2]
              exact_mod_cast h1
    have h5 : 2 * c₄ * N ^ 3 ≤ P₂.card * N + N ^ 2 * (c₄ * N) := by
      rw [e1, e2] at hGoodc
      linarith
    have h6 : N * (c₄ * N ^ 2) ≤ N * P₂.card := by nlinarith
    exact le_of_mul_le_mul_left h6 hN0
  -- `Ψ_x = Ψ_{x'}` for the pairs of `P₂`
  have hpair : ∀ q ∈ P₂, ∀ u, u ∈ W' ∩ Zβ ∩ ZI ∩ L q.1 ∩ L q.2 → u ∈ Z' → Ψ q.1 u = Ψ q.2 u := by
    intro q hq u hu hZ'
    obtain ⟨hq1, hnq⟩ := Finset.mem_filter.1 hq
    obtain ⟨hx, hx'⟩ := Finset.mem_product.1 hq1
    have key := hV2 q.1 q.2 H (fun u => Ψ q.1 u - Ψ q.2 u)
      (extMl_sub ((hΨ q.1 hx).1.mono (by
          rintro v ⟨⟨⟨⟨hW, hZ⟩, hI⟩, h1⟩, h2⟩
          exact ⟨⟨⟨hW, hZ⟩, h1⟩, hI⟩))
        ((hΨ q.2 hx').1.mono (by
          rintro v ⟨⟨⟨⟨hW, hZ⟩, hI⟩, h1⟩, h2⟩
          exact ⟨⟨⟨hW, hZ⟩, h2⟩, hI⟩)))
      (by
        refine hnq.trans (Nat.cast_le.2 (Finset.card_le_card ?_))
        intro y hy
        obtain ⟨⟨hm1, hm2⟩, htv⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hy).2).2
        obtain ⟨hxX'', hyS⟩ := Finset.mem_filter.1 hm1
        obtain ⟨hx'X'', hyS'⟩ := Finset.mem_filter.1 hm2
        obtain ⟨hyX, hyΨ⟩ := Finset.mem_filter.1 hyS
        obtain ⟨hyX', hyΨ'⟩ := Finset.mem_filter.1 hyS'
        obtain ⟨hyX1, hpe⟩ := Finset.mem_filter.1 hyX
        obtain ⟨_, hpe'⟩ := Finset.mem_filter.1 hyX'
        have hxX' := hX''sub q.1 hxX''
        have hx'X' := hX''sub q.2 hx'X''
        obtain ⟨ha1, ha2, ha3⟩ := hθ q.1 y hxX' hyX1 hpe
        obtain ⟨hb1, hb2, hb3⟩ := hθ q.2 y hx'X' hyX1 hpe'
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rintro v ⟨⟨⟨⟨hW, hZ⟩, hI⟩, hL1⟩, hL2⟩ hLIy
        show Ψ q.1 v - Ψ q.2 v = 0
        rw [hyΨ v ⟨⟨hW, hZ⟩, hL1⟩ hI hLIy, hyΨ' v ⟨⟨hW, hZ⟩, hL2⟩ hI hLIy]
        exact htv H (fun u => θ q.1 y u - θ q.2 y u)
          (extMl_sub (ha1.mono (by
              rintro w ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
              exact ⟨⟨⟨⟨h1, h3⟩, h2⟩, h6⟩, h5⟩))
            (hb1.mono (by
              rintro w ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
              exact ⟨⟨⟨⟨h1, h4⟩, h2⟩, h7⟩, h5⟩)))
          (by
            rintro w ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ hR
            show θ q.1 y w - θ q.2 y w = 0
            rw [ha3 w ⟨⟨⟨⟨h1, h3⟩, h2⟩, h6⟩, h5⟩ hR, hb3 w ⟨⟨⟨⟨h1, h4⟩, h2⟩, h7⟩, h5⟩ hR, sub_self])
          (by
            rintro w ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ hR1 hR2
            show θ q.1 y w - θ q.2 y w = 0
            rw [ha2 w ⟨⟨⟨⟨h1, h3⟩, h2⟩, h6⟩, h5⟩ hR1, hb2 w ⟨⟨⟨⟨h1, h4⟩, h2⟩, h7⟩, h5⟩ hR2,
              hcl q.1 hxX' q.2 hx'X' w h1 ⟨⟨h3, h6⟩, hR1⟩ ⟨⟨h4, h7⟩, hR2⟩, sub_self])
          v ⟨⟨⟨⟨⟨⟨hW, hLI y hLIy⟩, hL1⟩, hL2⟩, hZβ y hZ⟩, hZβ q.1 hZ⟩, hZβ q.2 hZ⟩)
      u hu hZ'
    exact sub_eq_zero.1 key
  -- the induction hypothesis again
  have hml2 : ∀ x ∈ X'', IsMultilinearOn (W' ∩ Zβ ∩ ZI ∩ Z' ∩ L x) (Ψ x) := by
    intro x hx
    refine (hΨ x hx).1.mono ?_
    rintro v ⟨⟨⟨⟨hW, hZ⟩, hI⟩, _⟩, hLx⟩
    exact ⟨⟨⟨hW, hZ⟩, hLx⟩, hI⟩
  have hagree2 : AgreeingPairs X'' c₄ (W' ∩ Zβ ∩ ZI ∩ Z') L Ψ := by
    unfold AgreeingPairs
    refine le_trans hP₂c (Nat.cast_le.2 (Finset.card_le_card ?_))
    intro q hq
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, ?_⟩
    rintro u ⟨⟨⟨hW, hZ⟩, hI⟩, hZ'⟩ h1 h2
    exact hpair q hq u ⟨⟨⟨⟨hW, hZ⟩, hI⟩, h1⟩, h2⟩ hZ'
  obtain ⟨Ψf, hΨf1, hΨf2⟩ := hG2 H X'' Ψ hml2 hagree2
  refine ⟨Ψf, hΨf1, hΨf2.trans (Nat.cast_le.2 (Finset.card_le_card ?_))⟩
  intro x hx
  obtain ⟨hxX'', hxΨ⟩ := Finset.mem_filter.1 hx
  refine Finset.mem_filter.2 ⟨hX''sub x hxX'', ?_⟩
  rintro u ⟨⟨⟨⟨hW, hZ⟩, hI⟩, hZ'⟩, hI2⟩ hZt hV hLI2
  rw [hxΨ u ⟨⟨⟨hW, hZ⟩, hI⟩, hZ'⟩ hI2 hLI2]
  exact hfix x hxX'' u ⟨⟨⟨hW, hZ⟩, hI⟩, hV⟩ hZt

end Core

end RestrictedAPInverse.Mil26E
