module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# [Mil26] §3: almost-linear maps on most of a space (`triviallinearextension`)

Source passages (arXiv:2609.33733v2/multihom2.tex L769-L802):

* `triviallinearextension` (L769-L773): `triviallinearextension`;
* its three proof steps (`respected-quadruples-and-popular-sums`, `claim-popular-sums-behave-linearly` and
  `linear-extension-from-S`, L776-L802) are replaced by one shorter argument with the same conclusion (route
  deviation): the set `S` is the set `goodRows P ρ` of rows `x` of `P` with at least
  `(1 - ρ)|G|` partners, `ρ = √ε`; `key_sum` (a chain of `m` row-good elements and a free `u` gives
  `∑ φ(x_i) + φ(u) = φ(∑ x_i + u)` for all but `m ρ |G|` choices of `u`, hence two lists with the same sum have the same
  `φ`-sum when `(m + n) ρ < 1`) replaces the claim (with the explicit exponent `1/2`) and
  `exists_unique_additive` is the linear extension.
-/

@[expose] public noncomputable section

open Finset

namespace RestrictedAPInverse.Mil26E

section TLE

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {H : Type*} [AddCommGroup H]

/-- The row `P_x = {u : (x,u) ∈ P}`. -/
def rowOf (P : Finset (G × G)) (x : G) : Finset G := univ.filter fun u => (x, u) ∈ P

/-- Rows of `P` of size at least `(1 - ρ)|G|`. -/
def goodRows (P : Finset (G × G)) (ρ : ℝ) : Finset G :=
  univ.filter fun x => (1 - ρ) * (Fintype.card G : ℝ) ≤ ((rowOf P x).card : ℝ)

/-- The set of `u` for which the chain `x₁, …, x_m` can be absorbed. -/
def okSet (P : Finset (G × G)) : List G → Finset G
  | [] => univ
  | x :: l => (rowOf P x).filter fun u => x + u ∈ okSet P l

lemma card_filter_add_mem (T : Finset G) (x : G) :
    (univ.filter fun u => x + u ∈ T).card = T.card := by
  refine Finset.card_bij (fun u _ => x + u) ?_ ?_ ?_
  · intro u hu
    simpa using hu
  · intro a _ b _ h
    simpa using h
  · intro b hb
    exact ⟨-x + b, by simpa using hb, by simp⟩

lemma card_okSet (P : Finset (G × G)) (ρ : ℝ) (l : List G) (hl : ∀ x ∈ l, x ∈ goodRows P ρ) :
    (Fintype.card G : ℝ) - l.length * (ρ * Fintype.card G) ≤ ((okSet P l).card : ℝ) := by
  induction l with
  | nil => simp [okSet]
  | cons x l ih =>
    have hx := hl x (by simp)
    have ih' := ih (fun y hy => hl y (by simp [hy]))
    have hxg := (Finset.mem_filter.1 hx).2
    set T := okSet P l
    set R := rowOf P x
    have h1 : ((R.filter fun u => x + u ∈ T).card : ℝ) ≥
        (R.card : ℝ) - ((univ.filter fun u => x + u ∉ T).card : ℝ) := by
      have : R.card ≤ (R.filter fun u => x + u ∈ T).card + (univ.filter fun u => x + u ∉ T).card := by
        calc R.card = (R.filter fun u => x + u ∈ T).card + (R.filter fun u => ¬ x + u ∈ T).card :=
              (Finset.card_filter_add_card_filter_not _).symm
          _ ≤ _ := by
            gcongr
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have : (R.card : ℝ) ≤ ((R.filter fun u => x + u ∈ T).card : ℝ) +
          ((univ.filter fun u => x + u ∉ T).card : ℝ) := by exact_mod_cast this
      linarith
    have h2 : ((univ.filter fun u => x + u ∉ T).card : ℝ) =
        (Fintype.card G : ℝ) - T.card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset G)) (fun u => x + u ∈ T)
      have h3 := card_filter_add_mem T x
      have : ((univ.filter fun u => x + u ∉ T).card : ℝ) + T.card = Fintype.card G := by
        rw [← h3]; exact_mod_cast (by rw [add_comm]; simpa using this)
      linarith
    show _ ≤ (((R.filter fun u => x + u ∈ T).card : ℕ) : ℝ)
    simp only [List.length_cons]
    push_cast
    nlinarith

lemma sum_map_okSet (P : Finset (G × G)) (φ : G → H) (hφ : ∀ x y, (x, y) ∈ P → φ x + φ y = φ (x + y))
    (l : List G) (u : G) (hu : u ∈ okSet P l) :
    (l.map φ).sum + φ u = φ (l.sum + u) := by
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    simp only [okSet, Finset.mem_filter, rowOf, Finset.mem_univ, true_and] at hu
    have h1 := ih (x + u) hu.2
    have h2 := hφ x u hu.1
    simp only [List.map_cons, List.sum_cons]
    calc φ x + (l.map φ).sum + φ u = (l.map φ).sum + (φ x + φ u) := by abel
      _ = (l.map φ).sum + φ (x + u) := by rw [h2]
      _ = φ (l.sum + (x + u)) := h1
      _ = φ (x + l.sum + u) := by congr 1; abel

/-- Replacement for the step `claim-popular-sums-behave-linearly` of `triviallinearextension` (L779-L797): two lists of
row-good elements with the same sum have the same `φ`-sum, provided `(m + n) ρ < 1`. -/
lemma key_sum (P : Finset (G × G)) (ρ : ℝ) (φ : G → H) (hφ : ∀ x y, (x, y) ∈ P → φ x + φ y = φ (x + y))
    (l₁ l₂ : List G) (h₁ : ∀ x ∈ l₁, x ∈ goodRows P ρ) (h₂ : ∀ x ∈ l₂, x ∈ goodRows P ρ)
    (hlen : ((l₁.length + l₂.length : ℕ) : ℝ) * ρ < 1) (hsum : l₁.sum = l₂.sum) :
    (l₁.map φ).sum = (l₂.map φ).sum := by
  have hN : (0 : ℝ) < Fintype.card G := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  have c1 := card_okSet P ρ l₁ h₁
  have c2 := card_okSet P ρ l₂ h₂
  have hun : ((okSet P l₁ ∪ okSet P l₂).card : ℝ) ≤ Fintype.card G := by
    exact_mod_cast Finset.card_le_univ _
  have hcu := Finset.card_union_add_card_inter (okSet P l₁) (okSet P l₂)
  have hcu' : ((okSet P l₁ ∪ okSet P l₂).card : ℝ) + ((okSet P l₁ ∩ okSet P l₂).card : ℝ) =
      (okSet P l₁).card + (okSet P l₂).card := by exact_mod_cast hcu
  have hpos : (0 : ℝ) < ((okSet P l₁ ∩ okSet P l₂).card : ℝ) := by
    push_cast at hlen
    nlinarith
  have hne : (okSet P l₁ ∩ okSet P l₂).Nonempty := by
    apply Finset.card_pos.1
    exact_mod_cast hpos
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_inter] at hu
  have e1 := sum_map_okSet P φ hφ l₁ u hu.1
  have e2 := sum_map_okSet P φ hφ l₂ u hu.2
  rw [hsum] at e1
  exact add_right_cancel (e1.trans e2.symm)

lemma card_rows_sum (P : Finset (G × G)) : P.card = ∑ x : G, (rowOf P x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset G)) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter] at hq
    simp only [rowOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hq.2]; exact hq.1
  · intro a ha b hb h
    simp only [Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) h
  · intro u hu
    simp only [rowOf, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨(x, u), by simp [hu], rfl⟩

/-- Replacement for the step `respected-quadruples-and-popular-sums` of `triviallinearextension` (L776-L778): the set of
rows with at least `(1 - √ε)|G|` partners has at least `(1 - √ε)|G|` elements. -/
lemma card_goodRows (P : Finset (G × G)) (ε : ℝ) (hε : 0 < ε)
    (hP : (1 - ε) * (Fintype.card G : ℝ) ^ 2 ≤ P.card) :
    (1 - Real.sqrt ε) * (Fintype.card G : ℝ) ≤ (goodRows P (Real.sqrt ε)).card := by
  set ρ := Real.sqrt ε with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hε
  have hρ2 : ρ ^ 2 = ε := Real.sq_sqrt hε.le
  set N : ℝ := ((Fintype.card G : ℕ) : ℝ) with hNdef
  have hN : (0 : ℝ) < N := by
    have : 0 < Fintype.card G := Fintype.card_pos
    rw [hNdef]; exact_mod_cast this
  set B := univ.filter fun x => ¬ x ∈ goodRows P ρ with hB
  have hsum : (P.card : ℝ) = ∑ x : G, ((rowOf P x).card : ℝ) := by
    rw [card_rows_sum]; push_cast; rfl
  have hbad : ∀ x ∈ B, ρ * N ≤ N - ((rowOf P x).card : ℝ) := by
    intro x hx
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and, goodRows, not_le] at hx
    linarith
  have h1 : (B.card : ℝ) * (ρ * N) ≤ ∑ x ∈ B, (N - ((rowOf P x).card : ℝ)) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hbad
  have hrow : ∀ x, ((rowOf P x).card : ℝ) ≤ N := fun x => by
    rw [hNdef]; exact_mod_cast Finset.card_le_univ _
  have h2 : ∑ x ∈ B, (N - ((rowOf P x).card : ℝ)) ≤ ∑ x : G, (N - ((rowOf P x).card : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => by linarith [hrow x])
  have h3 : ∑ x : G, (N - ((rowOf P x).card : ℝ)) = N * N - P.card := by
    rw [Finset.sum_sub_distrib, hsum]; simp [N]
  have h4 : (B.card : ℝ) * (ρ * N) ≤ ρ ^ 2 * N ^ 2 := by
    rw [hρ2]; nlinarith
  have h5 : (B.card : ℝ) ≤ ρ * N := by
    have : (B.card : ℝ) * (ρ * N) ≤ (ρ * N) * (ρ * N) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have h6 : (B.card : ℝ) + (goodRows P ρ).card = N := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset G)) (fun x => x ∈ goodRows P ρ)
    have h' : ((goodRows P ρ).card : ℝ) + (B.card : ℝ) = N := by
      have e : (univ.filter fun x => x ∈ goodRows P ρ) = goodRows P ρ := by ext; simp
      rw [e] at this
      simp only [N]; exact_mod_cast (by simpa using this)
    linarith
  linarith

lemma goodRows_subset (P : Finset (G × G)) (X : Finset G) (ρ : ℝ) (hρ : ρ < 1)
    (hX : ∀ q ∈ P, q.1 ∈ X) : goodRows P ρ ⊆ X := by
  intro x hx
  have hx' := (Finset.mem_filter.1 hx).2
  have hN : (0 : ℝ) < Fintype.card G := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  have : (0 : ℝ) < (rowOf P x).card := lt_of_lt_of_le (by nlinarith) hx'
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by exact_mod_cast this)
  have := (Finset.mem_filter.1 hu).2
  exact hX _ this

lemma exists_dec (S : Finset G) (ρ : ℝ) (hρ : ρ < 1 / 2)
    (hS : (1 - ρ) * (Fintype.card G : ℝ) ≤ S.card) (a : G) : ∃ x ∈ S, ∃ y ∈ S, x + y = a := by
  have hN : (0 : ℝ) < Fintype.card G := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  set T := S.image (fun x => a - x) with hT
  have hTc : T.card = S.card := Finset.card_image_of_injective _ (sub_right_injective)
  have hcu := Finset.card_union_add_card_inter S T
  have hun : ((S ∪ T).card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ _
  have hcu' : ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) = S.card + T.card := by exact_mod_cast hcu
  have hTc' : (T.card : ℝ) = S.card := by exact_mod_cast hTc
  have hpos : (0 : ℝ) < ((S ∩ T).card : ℝ) := by nlinarith
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  rw [Finset.mem_inter, hT, Finset.mem_image] at hy
  obtain ⟨hyS, x, hxS, hxy⟩ := hy
  exact ⟨x, hxS, y, hyS, by rw [← hxy]; abel⟩

/-- Replacement for the step `linear-extension-from-S` of `triviallinearextension` (L799-L802): any `φ` respecting `P` agrees
on `goodRows P ρ` (`ρ < 1/8`) with a unique additive map. -/
lemma exists_unique_additive (P : Finset (G × G)) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ8 : ρ < 1 / 8)
    (hS : (1 - ρ) * (Fintype.card G : ℝ) ≤ (goodRows P ρ).card)
    (φ : G → H) (hφ : ∀ q ∈ P, φ q.1 + φ q.2 = φ (q.1 + q.2)) :
    ∃! α : G →+ H, ∀ s ∈ goodRows P ρ, α s = φ s := by
  set S := goodRows P ρ with hSdef
  have hφ' : ∀ x y, (x, y) ∈ P → φ x + φ y = φ (x + y) := fun x y h => hφ (x, y) h
  have hd := exists_dec S ρ (by linarith) hS
  choose x hx y hy hxy using hd
  have hkey : ∀ (l₁ l₂ : List G), (∀ z ∈ l₁, z ∈ S) → (∀ z ∈ l₂, z ∈ S) →
      ((l₁.length + l₂.length : ℕ) : ℝ) ≤ 6 → l₁.sum = l₂.sum →
      (l₁.map φ).sum = (l₂.map φ).sum := fun l₁ l₂ h₁ h₂ hl hs =>
    key_sum P ρ φ hφ' l₁ l₂ h₁ h₂ (by
      have : ((l₁.length + l₂.length : ℕ) : ℝ) * ρ ≤ 6 * ρ := mul_le_mul_of_nonneg_right hl hρ0
      linarith) hs
  let α₀ : G → H := fun a => φ (x a) + φ (y a)
  have hα : ∀ a u v, u ∈ S → v ∈ S → u + v = a → α₀ a = φ u + φ v := by
    intro a u v hu hv huv
    have := hkey [x a, y a] [u, v] (by simp [hx, hy]) (by simp [hu, hv]) (by norm_num)
      (by simp [hxy, huv])
    simpa [α₀] using this
  have hadd : ∀ a b, α₀ (a + b) = α₀ a + α₀ b := by
    intro a b
    have := hkey [x (a + b), y (a + b)] [x a, y a, x b, y b] (by simp [hx, hy])
      (by simp [hx, hy]) (by norm_num) (by
        simp only [List.sum_cons, List.sum_nil, add_zero]
        rw [hxy (a + b)]
        have ha := hxy a
        have hb := hxy b
        calc a + b = (x a + y a) + (x b + y b) := by rw [ha, hb]
          _ = _ := by abel)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    show φ (x (a + b)) + φ (y (a + b)) = (φ (x a) + φ (y a)) + (φ (x b) + φ (y b))
    rw [this]; abel
  refine ⟨AddMonoidHom.mk' α₀ hadd, fun s hs => ?_, fun α' hα' => ?_⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := exists_dec S ρ (by linarith) hS s
    show α₀ s = φ s
    rw [hα s u v hu hv huv]
    have := hkey [u, v] [s] (by simp [hu, hv]) (by simp [hs]) (by norm_num) (by simp [huv])
    simpa using this
  · ext a
    obtain ⟨u, hu, v, hv, huv⟩ := exists_dec S ρ (by linarith) hS a
    have h1 : α' a = φ u + φ v := by
      rw [← huv, map_add, hα' u hu, hα' v hv]
    show α' a = α₀ a
    rw [h1, hα a u v hu hv huv]

universe u v

/-- **`Mil26.triviallinearextension`** ([Mil26] L769-L773, proof L775-L802): there are `c₀, C, a > 0` such that for all
`ε ∈ (0, c₀)`, every finite `F_p`-vector space `G`, `X ⊆ G` and `P ⊆ X × X` with `|P| ≥ (1 - ε)|G|²` and `x + y ∈ X` for
`(x, y) ∈ P`, there is `S ⊆ X`, `|S| ≥ (1 - C ε^a)|G|`, such that every `φ` respecting `P` agrees on `S` with a unique
linear map `G → H`.

Readings: `ε^{Ω(1)}` is `C ε^a` with explicit `C, a > 0` (here absolute, independent of `p`); `φ : X → H` is a map
`G → H` (only its values on `X` are used: `P ⊆ X × X`); `S` depends only on `(X, P)`, as the source's proof requires.
The constants precede `p`, `G`, `H`, as `c₀`, `Ω(1)` depend at most on `p` in the source. -/
theorem triviallinearextension :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]
        (H : Type v) [AddCommGroup H] [Module (ZMod p) H] (ε : ℝ), 0 < ε → ε < c₀ →
        ∀ (X : Finset G) (P : Finset (G × G)),
          (1 - ε) * (Fintype.card G : ℝ) ^ 2 ≤ P.card →
          (∀ q ∈ P, q.1 ∈ X ∧ q.2 ∈ X ∧ q.1 + q.2 ∈ X) →
          ∃ S ⊆ X, (1 - C * ε ^ a) * (Fintype.card G : ℝ) ≤ S.card ∧
            ∀ φ : G → H, (∀ q ∈ P, φ q.1 + φ q.2 = φ (q.1 + q.2)) →
              ∃! α : G →ₗ[ZMod p] H, ∀ s ∈ S, α s = φ s := by
  refine ⟨1 / 64, by norm_num, 1, one_pos, 1 / 2, by norm_num, ?_⟩
  intro p _ G _ _ _ _ H _ _ ε hε hεc X P hP hPX
  have hρ8 : Real.sqrt ε < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  have hS := card_goodRows P ε hε hP
  refine ⟨goodRows P (Real.sqrt ε), goodRows_subset P X _ (by linarith) (fun q hq => (hPX q hq).1), ?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow, one_mul]; exact hS
  · intro φ hφ
    obtain ⟨α, hα, huniq⟩ := exists_unique_additive P (Real.sqrt ε) (Real.sqrt_nonneg _) hρ8 hS φ hφ
    refine ⟨AddMonoidHom.toZModLinearMap p α, hα, fun α' hα' => ?_⟩
    have := huniq α'.toAddMonoidHom hα'
    ext a
    have := congrArg (fun f : G →+ H => f a) this
    simpa using this

end TLE

end RestrictedAPInverse.Mil26E
