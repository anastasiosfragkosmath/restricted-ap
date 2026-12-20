module

public import RestrictedKAP.PIT.Thm14S4Pencil

/-!
# (S4): the bounded-plane compression, abstract form

This is the compression of [PIT26, §4.1, "The bounded-plane argument with strict-subblock
deletions"], in an abstract form, with a complete proof (no `sorry`).  It is deterministic and
uses no averaging.

## Setting

* `P`, `Q`: finite-dimensional spaces over `𝔽_p` (in the application `P = X_s ⊗ X_t`,
  `Q = X_u ⊗ X_v` for a balanced cut `st|uv`, and a 4-linear form is a bilinear form on `P × Q`).
* `𝔅 : BoxSys`: "boxes" `N` with subspaces `PB N ≤ P`, `QB N ≤ Q`, a cost `cost N`, a box of cost
  `0`, and intersections of subadditive cost (application: `N` a product of four subspaces,
  `PB N = N_s ⊗ N_t`, `cost N` its codimension in the box of the fixed unaries).
* `G : Λ → Bil(P, Q)`: an *arbitrary* table on the labels (application: `G h` is the component on
  the cut `st|uv` of the canonical representative of `T_h` modulo the old ideal), `K ≤ Λ`.
* `P₀ ≤ P`, `Q₀ ≤ Q` (application: the annihilators of the old label spaces `𝒬^{st}`, `𝒬^{uv}`,
  so that "rank on `(PB N ∩ P₀) × (QB N ∩ Q₀)`" is the rank on the box `N` of the class in
  `(W_{st}/𝒬^{st}) ⊗ (W_{uv}/𝒬^{uv})`).
* `Pa a`, `Qa a`: subspaces on which `G a` vanishes identically in the other argument
  (application: the annihilators of the two native supports of `G a`, of codimension `≤ R`).
* **Triangles** (`htri`): for `h, a ∈ K` there is a box of cost `≤ t` on which
  `G (h + a) = G h + G a` on `(PB N ∩ P₀) × (QB N ∩ Q₀)`.  (Application: (S2), i.e.
  `bounded_presentation`, and the crossing lemma `crossing_four_box`, `t = O(R + 1)`.)

`Rob DP DQ u r` ("the robust rank at budget `u` modulo the additions `D` is `≤ r`"): every
`h ∈ K` has a box of cost `≤ u` on which `G h` has rank `≤ r` on `(PB N ∩ DP) × (QB N ∩ DQ)`.

## Results

* `round`: if `Rob DP DQ u r` (`DP ≤ P₀`, `DQ ≤ Q₀`), there is an anchor `a ∈ K` and `r'` with
  `(2p - 1) r' ≤ p r` and `Rob (DP ∩ Pa a) (DQ ∩ Qa a) (p² u + p⁴ t) r'`.
* `compression`: if every `G h` (`h ∈ K`) has rank `≤ R`, then for every `n` there are `n` anchors
  in `K` with `Rob` modulo the anchors' supports at budget `budget p t n = O_{p,n}(t)` and rank
  `r`, `(2p - 1)^n r ≤ p^n R` (so `r ≤ (3/5)^n R` for `p ≥ 3`).

## Proof of `round`

Let `u' = p² u + p⁴ t`, `ρ'(h)` the least rank of `G h` on `(PB N ∩ DP) × (QB N ∩ DQ)` over the
boxes of cost `≤ u'`, and let the anchor `a ∈ K` maximize `ρ'`, `m = ρ'(a)`.  Fix `h ∈ K`.  Let
`M` be the intersection of the boxes of `Rob DP DQ u r` at the `p²` points `s a + t h` and of the
triangle boxes of the `p⁴` pairs of such points: `cost M ≤ u'`.  On
`S = (PB M ∩ DP) × (QB M ∩ DQ)` the table is additive on the plane, hence
`G (s a + h) = s G a + G h` there (`p` prime), of rank `≤ r` for every `s ∈ 𝔽_p`, and `G a` has
rank `ρ ≥ m` on `S` (definition of `m`; `cost M ≤ u'`).  The pencil lemma (`pencil_bound`) with
the kernels `Pa a`, `Qa a` gives for the rank `k` of `G h` on
`(PB M ∩ DP ∩ Pa a) × (QB M ∩ DQ ∩ Qa a)`: `p (ρ + k) ≤ p r + ρ`, so `p k + (p - 1) m ≤ p r`.
Also `ρ'(h) ≤ m` gives a box of cost `≤ u'` with rank `≤ m` modulo the smaller pair.  Hence
`Rob` holds with `r' = min(m, ⌊(p r - (p-1) m)/p⌋)`, and `(2p-1) r' ≤ (p-1) m + (p r - (p-1) m)`. ∎
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S4
open Module

/-- A system of boxes: subspaces of `P` and `Q`, a cost, a box of cost `0` and intersections of
subadditive cost. -/
structure BoxSys (F : Type) [Field F] (P Q : Type) [AddCommGroup P] [Module F P] [AddCommGroup Q]
    [Module F Q] where
  β : Type
  PB : β → Submodule F P
  QB : β → Submodule F Q
  cost : β → ℕ
  top : β
  cost_top : cost top = 0
  inf : β → β → β
  inf_P : ∀ M N, PB (inf M N) ≤ PB M ⊓ PB N
  inf_Q : ∀ M N, QB (inf M N) ≤ QB M ⊓ QB N
  cost_inf : ∀ M N, cost (inf M N) ≤ cost M + cost N

section Box

variable {F : Type} [Field F] {P Q : Type} [AddCommGroup P] [Module F P] [AddCommGroup Q]
  [Module F Q]

theorem BoxSys.exists_finset_inf (𝔅 : BoxSys F P Q) {ι : Type} (s : Finset ι) (N : ι → 𝔅.β) :
    ∃ M : 𝔅.β, 𝔅.cost M ≤ ∑ i ∈ s, 𝔅.cost (N i) ∧
      ∀ i ∈ s, 𝔅.PB M ≤ 𝔅.PB (N i) ∧ 𝔅.QB M ≤ 𝔅.QB (N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨𝔅.top, by simp [𝔅.cost_top], by simp⟩
  | insert a s ha ih =>
    obtain ⟨M, hc, hM⟩ := ih
    refine ⟨𝔅.inf (N a) M, ?_, fun i hi => ?_⟩
    · rw [Finset.sum_insert ha]
      exact (𝔅.cost_inf _ _).trans (Nat.add_le_add_left hc _)
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨(𝔅.inf_P _ _).trans inf_le_left, (𝔅.inf_Q _ _).trans inf_le_left⟩
      · exact ⟨((𝔅.inf_P _ _).trans inf_le_right).trans (hM i hi).1,
          ((𝔅.inf_Q _ _).trans inf_le_right).trans (hM i hi).2⟩

end Box

section Compress

variable {p : ℕ} [Fact p.Prime] {P Q : Type} [AddCommGroup P] [Module (ZMod p) P]
  [FiniteDimensional (ZMod p) P] [AddCommGroup Q] [Module (ZMod p) Q]
  [FiniteDimensional (ZMod p) Q] {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]

/-- The robust rank at budget `u` modulo `(DP, DQ)` is `≤ r`. -/
def Rob (𝔅 : BoxSys (ZMod p) P Q) (G : Λ → P →ₗ[ZMod p] Q →ₗ[ZMod p] ZMod p)
    (K : Submodule (ZMod p) Λ) (DP : Submodule (ZMod p) P) (DQ : Submodule (ZMod p) Q)
    (u r : ℕ) : Prop :=
  ∀ h ∈ K, ∃ N : 𝔅.β, 𝔅.cost N ≤ u ∧ rkOn (G h) (𝔅.PB N ⊓ DP) (𝔅.QB N ⊓ DQ) ≤ r

variable (𝔅 : BoxSys (ZMod p) P Q) (G : Λ → P →ₗ[ZMod p] Q →ₗ[ZMod p] ZMod p)
  (K : Submodule (ZMod p) Λ) (P₀ : Submodule (ZMod p) P) (Q₀ : Submodule (ZMod p) Q)
  (Pa : Λ → Submodule (ZMod p) P) (Qa : Λ → Submodule (ZMod p) Q) (t : ℕ)

/-- **One round of the compression.** -/
theorem round (hsupP : ∀ a, ∀ x ∈ Pa a, ∀ y, G a x y = 0)
    (hsupQ : ∀ a, ∀ x, ∀ y ∈ Qa a, G a x y = 0)
    (htri : ∀ h ∈ K, ∀ a ∈ K, ∃ N : 𝔅.β, 𝔅.cost N ≤ t ∧
      ∀ x ∈ 𝔅.PB N ⊓ P₀, ∀ y ∈ 𝔅.QB N ⊓ Q₀, G (h + a) x y = G h x y + G a x y)
    {DP : Submodule (ZMod p) P} {DQ : Submodule (ZMod p) Q} (hDP : DP ≤ P₀) (hDQ : DQ ≤ Q₀)
    {u r : ℕ} (hrob : Rob 𝔅 G K DP DQ u r) :
    ∃ a ∈ K, ∃ r' : ℕ, (2 * p - 1) * r' ≤ p * r ∧
      Rob 𝔅 G K (DP ⊓ Pa a) (DQ ⊓ Qa a) (p ^ 2 * u + p ^ 4 * t) r' := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set u' : ℕ := p ^ 2 * u + p ^ 4 * t with hu'
  have hex : ∀ h, ∃ m, ∃ N : 𝔅.β, 𝔅.cost N ≤ u' ∧
      rkOn (G h) (𝔅.PB N ⊓ DP) (𝔅.QB N ⊓ DQ) = m :=
    fun h => ⟨_, 𝔅.top, by simp [𝔅.cost_top], rfl⟩
  let ρ' : Λ → ℕ := fun h => Nat.find (hex h)
  have hρ'spec : ∀ h, ∃ N : 𝔅.β, 𝔅.cost N ≤ u' ∧
      rkOn (G h) (𝔅.PB N ⊓ DP) (𝔅.QB N ⊓ DQ) = ρ' h := fun h => Nat.find_spec (hex h)
  have hρ'min : ∀ h (N : 𝔅.β), 𝔅.cost N ≤ u' →
      ρ' h ≤ rkOn (G h) (𝔅.PB N ⊓ DP) (𝔅.QB N ⊓ DQ) :=
    fun h N hN => Nat.find_min' (hex h) ⟨N, hN, rfl⟩
  obtain ⟨a, haK', hamax⟩ := (Finset.univ.filter (· ∈ K)).exists_max_image ρ'
    ⟨0, by simp⟩
  have haK : a ∈ K := (Finset.mem_filter.1 haK').2
  have hamax' : ∀ h ∈ K, ρ' h ≤ ρ' a := fun h hh => hamax h (by simp [hh])
  set m : ℕ := ρ' a with hm
  -- the plane argument
  have key : ∀ h ∈ K, ∃ N : 𝔅.β, 𝔅.cost N ≤ u' ∧
      p * (m + rkOn (G h) (𝔅.PB N ⊓ (DP ⊓ Pa a)) (𝔅.QB N ⊓ (DQ ⊓ Qa a))) ≤ p * r + m := by
    intro h hh
    let pt : ZMod p × ZMod p → Λ := fun c => c.1 • a + c.2 • h
    have hpt : ∀ c, pt c ∈ K := fun c =>
      K.add_mem (K.smul_mem _ haK) (K.smul_mem _ hh)
    choose Nc hNc using fun c => hrob (pt c) (hpt c)
    choose Nt hNt using fun cc : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      htri (pt cc.1) (hpt cc.1) (pt cc.2) (hpt cc.2)
    obtain ⟨M, hcM, hM⟩ := 𝔅.exists_finset_inf Finset.univ (Sum.elim Nc Nt)
    have hcM' : 𝔅.cost M ≤ u' := by
      refine hcM.trans ?_
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have h1 : ∑ c, 𝔅.cost (Nc c) ≤ p ^ 2 * u := by
        have := Finset.sum_le_card_nsmul Finset.univ (fun c => 𝔅.cost (Nc c)) u
          (fun c _ => (hNc c).1)
        simpa [Finset.card_univ, Fintype.card_prod, ZMod.card, pow_two] using this
      have h2 : ∑ cc, 𝔅.cost (Nt cc) ≤ p ^ 4 * t := by
        have := Finset.sum_le_card_nsmul Finset.univ (fun cc => 𝔅.cost (Nt cc)) t
          (fun cc _ => (hNt cc).1)
        have e : p * p * (p * p) = p ^ 4 := by ring
        simpa [Finset.card_univ, Fintype.card_prod, ZMod.card, e] using this
      omega
    set P' : Submodule (ZMod p) P := 𝔅.PB M ⊓ DP with hP'
    set Q' : Submodule (ZMod p) Q := 𝔅.QB M ⊓ DQ with hQ'
    have hadd : ∀ c c', ∀ x ∈ P', ∀ y ∈ Q',
        G (pt c + pt c') x y = G (pt c) x y + G (pt c') x y := by
      intro c c' x hx y hy
      exact (hNt (c, c')).2 x ⟨(hM (Sum.inr (c, c')) (Finset.mem_univ _)).1 hx.1, hDP hx.2⟩ y
        ⟨(hM (Sum.inr (c, c')) (Finset.mem_univ _)).2 hy.1, hDQ hy.2⟩
    have hpt10 : pt (1, 0) = a := by simp [pt]
    have hpt01 : pt (0, 1) = h := by simp [pt]
    have hnat : ∀ n : ℕ, ∀ x ∈ P', ∀ y ∈ Q',
        G (pt ((n : ZMod p), 0)) x y = (n : ZMod p) * G a x y := by
      intro n
      induction n with
      | zero =>
        intro x hx y hy
        have h0 := hadd (0, 0) (0, 0) x hx y hy
        have e0 : pt (0, 0) = 0 := by simp [pt]
        rw [e0, add_zero] at h0
        simp only [Nat.cast_zero, zero_mul, e0]
        linear_combination (-1 : ZMod p) * h0
      | succ n ih =>
        intro x hx y hy
        have e : pt (((n + 1 : ℕ) : ZMod p), 0) = pt ((n : ZMod p), 0) + pt (1, 0) := by
          simp [pt, add_smul]
        rw [e, hadd _ _ x hx y hy, ih x hx y hy, hpt10]
        push_cast
        ring
    have hlin : ∀ s : ZMod p, ∀ x ∈ P', ∀ y ∈ Q',
        G (pt (s, 1)) x y = s * G a x y + G h x y := by
      intro s x hx y hy
      have e : pt (s, 1) = pt (((s.val : ℕ) : ZMod p), 0) + pt (0, 1) := by
        rw [ZMod.natCast_zmod_val]
        simp [pt]
      rw [e, hadd _ _ x hx y hy, hnat _ x hx y hy, hpt01, ZMod.natCast_zmod_val]
    have hrk : ∀ s : ZMod p, rkOn (s • G a + G h) P' Q' ≤ r := by
      intro s
      have e : rkOn (s • G a + G h) P' Q' = rkOn (G (pt (s, 1))) P' Q' :=
        rkOn_congr fun x hx y hy => by
          rw [hlin s x hx y hy]
          simp
      rw [e]
      exact (rkOn_mono _ (inf_le_inf_right _ (hM (Sum.inl (s, 1)) (Finset.mem_univ _)).1)
        (inf_le_inf_right _ (hM (Sum.inl (s, 1)) (Finset.mem_univ _)).2)).trans (hNc (s, 1)).2
    have pb := pencil_bound (G a) (G h) P' (P' ⊓ Pa a) Q' (Q' ⊓ Qa a) r hrk inf_le_left
      inf_le_left (fun x hx y _ => hsupP a x hx.2 y) (fun x _ y hy => hsupQ a x y hy.2)
    rw [ZMod.card] at pb
    have hmρ : m ≤ rkOn (G a) P' Q' := hρ'min a M hcM'
    refine ⟨M, hcM', ?_⟩
    rw [← inf_assoc, ← inf_assoc]
    show p * (m + rkOn (G h) (P' ⊓ Pa a) (Q' ⊓ Qa a)) ≤ p * r + m
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmρ
    rw [hd] at pb
    have := Nat.le_mul_of_pos_left d hp0
    simp only [mul_add] at pb ⊢
    omega
  -- conclusion
  obtain ⟨N0, -, hN0⟩ := key 0 K.zero_mem
  have hpm : (p - 1) * m ≤ p * r := by
    have e : p * m = (p - 1) * m + m := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      ring
    simp only [mul_add] at hN0
    omega
  set r'' : ℕ := (p * r - (p - 1) * m) / p with hr''
  have hr''le : p * r'' ≤ p * r - (p - 1) * m := Nat.mul_div_le _ _
  refine ⟨a, haK, min m r'', ?_, fun h hh => ?_⟩
  · have h1 : (2 * p - 1) * min m r'' = (p - 1) * min m r'' + p * min m r'' := by
      have : 2 * p - 1 = (p - 1) + p := by omega
      rw [this, add_mul]
    have h2 : (p - 1) * min m r'' ≤ (p - 1) * m := Nat.mul_le_mul_left _ (min_le_left _ _)
    have h3 : p * min m r'' ≤ p * r'' := Nat.mul_le_mul_left _ (min_le_right _ _)
    omega
  · rcases le_total m r'' with hle | hle
    · obtain ⟨N, hN, hNr⟩ := hρ'spec h
      refine ⟨N, hN, ?_⟩
      rw [min_eq_left hle]
      exact (rkOn_mono _ (inf_le_inf_left _ inf_le_left) (inf_le_inf_left _ inf_le_left)).trans
        (hNr.le.trans (hamax' h hh))
    · obtain ⟨N, hN, hNk⟩ := key h hh
      refine ⟨N, hN, ?_⟩
      rw [min_eq_right hle, hr'', Nat.le_div_iff_mul_le hp0]
      have e : p * m = (p - 1) * m + m := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        ring
      simp only [mul_add] at hNk
      rw [mul_comm]
      omega

/-- The budget after `n` rounds. -/
def budget (p t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => p ^ 2 * budget p t n + p ^ 4 * t

/-- The fixed pair after adjoining the supports of a list of anchors. -/
def anch {E : Type} [AddCommGroup E] [Module (ZMod p) E] (E₀ : Submodule (ZMod p) E)
    (Ea : Λ → Submodule (ZMod p) E) : List Λ → Submodule (ZMod p) E
  | [] => E₀
  | a :: l => anch E₀ Ea l ⊓ Ea a

theorem anch_le {E : Type} [AddCommGroup E] [Module (ZMod p) E] (E₀ : Submodule (ZMod p) E)
    (Ea : Λ → Submodule (ZMod p) E) (l : List Λ) : anch E₀ Ea l ≤ E₀ := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact inf_le_left.trans ih

/-- **The bounded-plane compression** (abstract form).  See the file docstring. -/
theorem compression (hsupP : ∀ a, ∀ x ∈ Pa a, ∀ y, G a x y = 0)
    (hsupQ : ∀ a, ∀ x, ∀ y ∈ Qa a, G a x y = 0)
    (htri : ∀ h ∈ K, ∀ a ∈ K, ∃ N : 𝔅.β, 𝔅.cost N ≤ t ∧
      ∀ x ∈ 𝔅.PB N ⊓ P₀, ∀ y ∈ 𝔅.QB N ⊓ Q₀, G (h + a) x y = G h x y + G a x y)
    {R : ℕ} (hR : ∀ h ∈ K, rkOn (G h) ⊤ ⊤ ≤ R) (n : ℕ) :
    ∃ l : List Λ, l.length = n ∧ (∀ a ∈ l, a ∈ K) ∧ ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R ∧
      Rob 𝔅 G K (anch P₀ Pa l) (anch Q₀ Qa l) (budget p t n) r := by
  induction n with
  | zero =>
    refine ⟨[], rfl, by simp, R, by simp, fun h hh => ⟨𝔅.top, by simp [budget, 𝔅.cost_top], ?_⟩⟩
    exact (rkOn_mono _ le_top le_top).trans (hR h hh)
  | succ n ih =>
    obtain ⟨l, hl, hlK, r, hr, hrob⟩ := ih
    obtain ⟨a, haK, r', hr', hrob'⟩ := round 𝔅 G K P₀ Q₀ Pa Qa t hsupP hsupQ htri
      (anch_le P₀ Pa l) (anch_le Q₀ Qa l) hrob
    refine ⟨a :: l, by simp [hl], fun b hb => ?_, r', ?_, hrob'⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact haK
      · exact hlK b hb
    · calc (2 * p - 1) ^ (n + 1) * r' = (2 * p - 1) ^ n * ((2 * p - 1) * r') := by ring
        _ ≤ (2 * p - 1) ^ n * (p * r) := Nat.mul_le_mul_left _ hr'
        _ = p * ((2 * p - 1) ^ n * r) := by ring
        _ ≤ p * (p ^ n * R) := Nat.mul_le_mul_left _ hr
        _ = p ^ (n + 1) * R := by ring

/-- **The compression, decomposition form**: if every `G h` (`h ∈ K`) is a sum of `R` products,
then after `n` anchors every `G h` (`h ∈ K`) is, on a box of cost `≤ budget p t n` and modulo
the fixed pair of the anchors, a sum of `k ≤ r` products, with `(2p - 1)^n r ≤ p^n R`. -/
theorem compression_decomp (hsupP : ∀ a, ∀ x ∈ Pa a, ∀ y, G a x y = 0)
    (hsupQ : ∀ a, ∀ x, ∀ y ∈ Qa a, G a x y = 0)
    (htri : ∀ h ∈ K, ∀ a ∈ K, ∃ N : 𝔅.β, 𝔅.cost N ≤ t ∧
      ∀ x ∈ 𝔅.PB N ⊓ P₀, ∀ y ∈ 𝔅.QB N ⊓ Q₀, G (h + a) x y = G h x y + G a x y)
    {R : ℕ} (hR : ∀ h ∈ K, ∃ (α : Fin R → P →ₗ[ZMod p] ZMod p) (β : Fin R → Q →ₗ[ZMod p] ZMod p),
      ∀ x y, G h x y = ∑ i, α i x * β i y) (n : ℕ) :
    ∃ l : List Λ, l.length = n ∧ (∀ a ∈ l, a ∈ K) ∧ ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R ∧
      ∀ h ∈ K, ∃ N : 𝔅.β, 𝔅.cost N ≤ budget p t n ∧ ∃ k : ℕ, k ≤ r ∧
        ∃ (α : Fin k → P →ₗ[ZMod p] ZMod p) (β : Fin k → Q →ₗ[ZMod p] ZMod p),
          ∀ x ∈ 𝔅.PB N ⊓ anch P₀ Pa l, ∀ y ∈ 𝔅.QB N ⊓ anch Q₀ Qa l,
            G h x y = ∑ i, α i x * β i y := by
  obtain ⟨l, hl, hlK, r, hr, hrob⟩ := compression 𝔅 G K P₀ Q₀ Pa Qa t hsupP hsupQ htri
    (R := R) (fun h hh => by
      obtain ⟨α, β, hd⟩ := hR h hh
      exact rkOn_le_of_decomp α β fun x _ y _ => hd x y) n
  refine ⟨l, hl, hlK, r, hr, fun h hh => ?_⟩
  obtain ⟨N, hN, hrk⟩ := hrob h hh
  obtain ⟨α, β, hd⟩ := exists_decomp (G h) (𝔅.PB N ⊓ anch P₀ Pa l) (𝔅.QB N ⊓ anch Q₀ Qa l)
  exact ⟨N, hN, _, hrk, α, β, hd⟩

end Compress

end RestrictedKAP.PIT.Thm14.S4
