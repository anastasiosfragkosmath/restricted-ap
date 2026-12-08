module

public import RestrictedAPInverse.Mil26E.DichotomyThetaPrime
public import RestrictedAPInverse.Mil26E.DichotomyGlue
public import RestrictedAPInverse.Mil26E.DichotomyPoly
public import RestrictedAPInverse.Mil26E.DichotomyExtToULin
public import RestrictedAPInverse.Mil26E.DichotomyExtToUQr
public import RestrictedAPInverse.Mil26E.DichotomyExtToUConst

/-!
# [Mil26] §3: the extension to `V ∩ U ∩ {β = 0}`, unconditionally

Step `extension-to-U` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1191-L1199).

`extToU k : ExtToU k`. Proof. Every slice `(V ⊕ β)_{y_{I^c}}` and every pair of slices is `η`-quasirandom for `ρ`
(`etu_qr_slice`, `etu_qr_pair`, from `dich_qr_tuple`), so no exceptional set of bad slices is needed. For `θ` multilinear on
`(V ⊕ β) ∩ {ρ = 0}`, `theta_prime_exists` gives the slice extensions `Ψ y` for every `y` in the good set
`{y : (y_{I^c}, e^{(l)}) ∈ V ⊕ β}`, and `θ'(x) = Ψ x x` is multilinear on `V ∩ U ∩ {β = 0}`: in the directions of `I` by the
multilinearity of `Ψ x` on the slice, in the directions `d ∉ I` by `theta_prime_respects_triple` (every point of
`V ∩ U ∩ {β = 0}` is good, and the good set is closed under the addition in direction `d`, `slice_inter_subset`).
The formula `θ'(x) = ∑_{d ∈ L(x)} θ(x_{I^c}, d_I)` is `claim_formula_length_slice` (with the vanishing of `Ψ x` at `e'` from
`etu_ePrime_zero`), padded by zero coefficients and the point `0` to length `(k+2)^2 2^k`. `E θ = θ` on
`S ∩ S'` since `Ψ x x = θ x` for `x ∈ S`. No almost-multilinear extension and no very-dense extension are used.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section ExtToUMain

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

lemma etu_theta_coords {s t : ℕ} (B : MixedLinearMap p G s) (I : Finset ι) (ρ : Fin t → (∀ i, G i) → ZMod p)
    (hρ : ∀ l, IsFormOn p I (ρ l)) (θ : (∀ i, G i) → H)
    (hθ : IsMultilinearOn (B.zeroSet ∩ {x | ∀ l, ρ l x = 0}) θ) (y : ∀ i, G i) :
    IsMultilinearOnCoords (↑I : Set ι) {z | z ∈ (B.slice Iᶜ y).zeroSet ∧ ∀ l, ρ l z = 0}
      (fun z => θ (Iᶜ.piecewise y z)) := by
  intro i hi z a b ha hb hab
  have hi' : i ∈ I := hi
  have key : ∀ (v : G i), Function.update z i v ∈ {z | z ∈ (B.slice Iᶜ y).zeroSet ∧ ∀ l, ρ l z = 0} →
      Function.update (Iᶜ.piecewise y z) i v ∈ B.zeroSet ∩ {x | ∀ l, ρ l x = 0} := by
    intro v hv
    refine ⟨?_, fun l => ?_⟩
    · have := hv.1
      rw [MixedLinearMap.mem_zeroSet_slice, piecewise_update_of_mem hi'] at this
      exact this
    · rw [← hv.2 l]
      exact (hρ l).1 _ _ (fun k hk => by
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.update_of_ne hki, Finset.piecewise_eq_of_notMem _ _ _ (show k ∉ Iᶜ by simpa using hk)])
  have := hθ i (Iᶜ.piecewise y z) a b (key a ha) (key b hb) (key _ hab)
  simpa only [piecewise_update_of_mem hi'] using this

/-- **Multilinearity of `x ↦ Ψ x x`** on a set `S'` all of whose points are good ([Mil26] L1191-L1199): in the directions of
`I` by the multilinearity of the slice extension, in the other directions by `theta_prime_respects_triple` (every slice and
pair of slices being quasirandom, `hqr2`). -/
lemma etu_diag_multilinear {s t : ℕ} (B : MixedLinearMap p G s) (I : Finset ι)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l))
    (e : Fin t → ∀ i, G i) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    {η : ℝ} (hη : η ≤ qrExtThreshold p I.card ((s + s) + t))
    (hqr2 : ∀ (u : ∀ i, G i) (d : ι), d ∉ I → ∀ a b : G d, IsQuasirandomMapWrt p η ρ
      ((B.slice Iᶜ (Function.update u d a)).append (B.slice Iᶜ (Function.update u d b))))
    (θ : (∀ i, G i) → H) (S' : Set (∀ i, G i)) (hS'B : ∀ x ∈ S', x ∈ B.zeroSet)
    (hS'g : ∀ x ∈ S', ∀ l, Iᶜ.piecewise x (e l) ∈ B.zeroSet)
    (hθ : IsMultilinearOn (B.zeroSet ∩ {x | ∀ l, ρ l x = 0}) θ)
    (Ψ : (∀ i, G i) → (∀ i, G i) → H) (hΨd : ∀ y y', (∀ i ∉ I, y i = y' i) → Ψ y = Ψ y')
    (hΨ : ∀ y, (∀ l, Iᶜ.piecewise y (e l) ∈ B.zeroSet) → SliceExt I B ρ e θ y (Ψ y)) :
    IsMultilinearOn S' (fun x => Ψ x x) := by
  intro i x a b h1 h2 h3
  by_cases hi : i ∈ I
  · have hd : ∀ v : G i, Ψ (Function.update x i v) = Ψ (Function.update x i a) := fun v =>
      hΨd _ _ (fun k hk => by
        have : k ≠ i := fun h => hk (h ▸ hi)
        simp [Function.update_of_ne this])
    show Ψ (Function.update x i a) (Function.update x i a) + Ψ (Function.update x i b) (Function.update x i b) =
      Ψ (Function.update x i (a + b)) (Function.update x i (a + b))
    rw [hd b, hd (a + b)]
    obtain ⟨-, hml, -, -⟩ := hΨ (Function.update x i a) (hS'g _ h1)
    have hmem : ∀ v : G i, Function.update x i v ∈ B.zeroSet →
        Function.update x i v ∈ (B.slice Iᶜ (Function.update x i a)).zeroSet := by
      intro v hv
      show Iᶜ.piecewise (Function.update x i a) (Function.update x i v) ∈ B.zeroSet
      rw [etu_piecewise_eq_right (fun k hk => by
        have : k ≠ i := fun h => hk (h ▸ hi)
        simp [Function.update_of_ne this])]
      exact hv
    exact hml i (Finset.mem_coe.2 hi) x a b (hmem a (hS'B _ h1)) (hmem b (hS'B _ h2)) (hmem _ (hS'B _ h3))
  · have hu1 := hS'B _ h1
    have hu2 := hS'B _ h2
    refine theta_prime_respects_triple I B ρ hρ e heρ θ Ψ x hi a b hη (hqr2 x i hi a b)
      (fun l => hS'g _ h1 l) (fun l => hS'g _ h2 l) (hΨ _ (hS'g _ h1)) (hΨ _ (hS'g _ h2))
      (hΨ _ (hS'g _ h3)) hu1 hu2 ?_
    intro w hw hρw
    rw [MixedLinearMap.zeroSet_append] at hw
    have hwab : w ∈ (B.slice Iᶜ (Function.update x i (a + b))).zeroSet :=
      slice_inter_subset B I hi x a b w hw.1 hw.2
    have hdc : i ∈ Iᶜ := by simpa using hi
    have e' : ∀ v : G i, Iᶜ.piecewise (Function.update x i v) w = Function.update (Iᶜ.piecewise x w) i v :=
      fun v => (Finset.update_piecewise_of_mem (s := Iᶜ) (f := x) (g := w) hdc v).symm
    have hρe : ∀ (v : G i) l, ρ l (Iᶜ.piecewise (Function.update x i v) w) = ρ l w := by
      intro v l
      exact (hρ l).1 _ _ (fun k hk => by
        simp [Finset.piecewise_eq_of_notMem _ _ _ (show k ∉ Iᶜ by simpa using hk)])
    have hmm := hθ i (Iᶜ.piecewise x w) a b ⟨by rw [← e' a]; exact hw.1, fun l => by rw [← e' a, hρe, hρw l]⟩
      ⟨by rw [← e' b]; exact hw.2, fun l => by rw [← e' b, hρe, hρw l]⟩
      ⟨by rw [← e' (a + b)]; exact hwab, fun l => by rw [← e' (a + b), hρe, hρw l]⟩
    rw [e' a, e' b, e' (a + b)]
    exact hmm

lemma etu_sum_range_getD {X : Type} (pts : List X) (z : X) (θ : X → H) :
    ∑ i ∈ Finset.range pts.length, θ (pts.getD i z) = (pts.map θ).sum := by
  induction pts with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

/-- Padding a list of points by zero coefficients to a fixed length. -/
lemma etu_pad_sum {X : Type} (pts : List X) (z : X) (N : ℕ) (hN : pts.length ≤ N) (θ : X → H) :
    ∑ a : Fin N, (if a.val < pts.length then (1 : ZMod p) else 0) • θ (pts.getD a.val z) =
      (pts.map θ).sum := by
  rw [Fin.sum_univ_eq_sum_range
    (fun a => (if a < pts.length then (1 : ZMod p) else 0) • θ (pts.getD a z)) N]
  rw [← etu_sum_range_getD pts z θ]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hN)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.mem_range.1 hi]
  · intro i _ hi
    have : ¬ i < pts.length := by simpa using hi
    simp [this]

/-- **`nonvanishing-or-variety-dichotomy` (`extension-to-U`)** ([Mil26] L1191-L1199), unconditionally. -/
theorem extToU (k : ℕ) : ExtToU k := by
  classical
  obtain ⟨c, hc⟩ := etu_const k
  refine ⟨c, ?_⟩
  intro p _ ι _ _ hk G _ _ _ H _ _ I i₀ hi₀ sV V hVh hVI m t β hβs ρ hρ ht η hη0 hηc hq e hed he heρ0
  have hIne : I.Nonempty := ⟨i₀, hi₀⟩
  have hIk : I.card ≤ k := hk ▸ Finset.card_le_univ I
  obtain ⟨hth, hconn⟩ := hc p I.card sV m t (Finset.card_pos.2 hIne) hIk η hηc
  have hηs : η ≤ qrExtThreshold p I.card ((sV + m) + t) :=
    hth _ (by nlinarith [Nat.zero_le (sV * m), Nat.zero_le (sV * t)])
  have hηp : η ≤ qrExtThreshold p I.card (((sV + m) + (sV + m)) + t) :=
    hth _ (by nlinarith [Nat.zero_le (sV * m), Nat.zero_le (sV * t)])
  have heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0 := by
    intro l j
    by_cases h : l = j
    · subst h; simp [heρ0]
    · have : ¬ j = l := fun h' => h h'.symm
      simp [heρ0, h, this]
  have hβf : ∀ j, IsFormOn p I (β.comp j) := fun j => hβs j ▸ β.isFormOn j
  have hβh : β.IsHomogeneous := fun j => hβs j ▸ hIne
  have hqs := fun y => etu_qr_slice hIne V hVI β hβs ρ hρ hq y
  have hqp := fun ya yb => etu_qr_pair hIne V hVI β hβs ρ hρ hq ya yb
  set B := V.append β with hB
  set S : Set (∀ i, G i) := B.zeroSet ∩ {x | ∀ l, ρ l x = 0} with hS
  set S' : Set (∀ i, G i) := V.zeroSet ∩ {x | ∀ l, I.piecewise (e l) x ∈ V.zeroSet} ∩
    {x | ∀ j, β.comp j x = 0} with hS'
  have hS'B : ∀ x ∈ S', x ∈ B.zeroSet := by
    intro x hx
    rw [hB, MixedLinearMap.zeroSet_append]
    exact ⟨hx.1.1, hx.2⟩
  have hS'g : ∀ x ∈ S', ∀ l, Iᶜ.piecewise x (e l) ∈ B.zeroSet := by
    intro x hx l
    rw [hB, MixedLinearMap.zeroSet_append]
    refine ⟨?_, fun j => ?_⟩
    · rw [Finset.piecewise_compl]
      exact hx.1.2 l
    · rw [(hβf j).1 (Iᶜ.piecewise x (e l)) (e l) (fun k hk => by
        simp [Finset.piecewise_eq_of_notMem _ _ _ (show k ∉ Iᶜ by simpa using hk)])]
      exact (he l).2 j
  have h0S : (0 : ∀ i, G i) ∈ S := by
    refine ⟨MixedLinearMap.zero_mem_zeroSet (homogeneous_append_dich hVh hβh), fun l => ?_⟩
    have := (hρ l).map_update_zero hi₀ (0 : ∀ i, G i)
    have e0 : Function.update (0 : ∀ i, G i) i₀ 0 = 0 := by simp
    rwa [e0] at this
  -- the lists of the formulas
  have hLex : ∀ x : ∀ i, G i, ∃ L : List (∀ i, G i), x ∈ S' →
      (L.length ≤ (I.card + 2) ^ 2 ∧ (∀ d ∈ L, d ∈ (B.slice Iᶜ x).zeroSet ∧ ∀ l, ρ l d = 0) ∧
        ∀ θ : (∀ i, G i) → H, (∀ a b : ∀ i, G i, (∀ i ∈ I, a i = b i) → θ a = θ b) →
          IsMultilinearOnCoords (I : Set ι) (B.slice Iᶜ x).zeroSet θ → θ (ePrime I i₀ ρ ht e x) = 0 →
            θ x = (L.map θ).sum) := by
    intro x
    by_cases hx : x ∈ S'
    · obtain ⟨L, h1, h2, h3⟩ := claim_formula_length_slice (H := H) B hi₀ ρ hρ ht e hed heρ hη0 hconn x
        (hS'B x hx) (hS'g x hx) (hqs x)
      exact ⟨L, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h => absurd h hx⟩
  choose L hL using hLex
  set N : ℕ := (k + 2) ^ 2 * 2 ^ k with hN
  have hlen : ∀ x ∈ S', (L x).length ≤ N := by
    intro x hx
    have h1 := (hL x hx).1
    have h2 : (I.card + 2) ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (k + 2) ^ 2 ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  let pts : (∀ i, G i) → List (∀ i, G i) := fun x => (L x).map (fun d => Iᶜ.piecewise x d)
  let F : (∀ i, G i) → Fin N → (∀ i, G i) := fun x a => (pts x).getD a.val 0
  let c' : (∀ i, G i) → Fin N → ZMod p := fun x a => if a.val < (pts x).length then 1 else 0
  have hpts : ∀ x ∈ S', ∀ q ∈ pts x, q ∈ S := by
    intro x hx q hq'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq'
    obtain ⟨hd1, hd2⟩ := (hL x hx).2.1 d hd
    refine ⟨hd1, fun l => ?_⟩
    rw [(hρ l).1 (Iᶜ.piecewise x d) d (fun k hk => by
      simp [Finset.piecewise_eq_of_notMem _ _ _ (show k ∉ Iᶜ by simpa using hk)])]
    exact hd2 l
  have hF : ∀ x ∈ S', ∀ a, F x a ∈ S := by
    intro x hx a
    by_cases h : a.val < (pts x).length
    · simp only [F]
      have e1 : (pts x).getD a.val 0 = (pts x)[a.val] := by simp [h]
      rw [e1]
      exact hpts x hx _ (List.getElem_mem h)
    · simp only [F]
      have e1 : (pts x).getD a.val 0 = 0 := by simp [not_lt.1 h]
      rw [e1]
      exact h0S
  refine ⟨fun θ x => ∑ a : Fin N, c' x a • θ (F x a), F, c', hF, fun θ hθ => ?_⟩
  -- the extension of `θ`
  set Sg : Set (∀ i, G i) := {y | ∀ l, Iᶜ.piecewise y (e l) ∈ B.zeroSet} with hSg
  have hsat : ∀ y ∈ Sg, ∀ y' : ∀ i, G i, (∀ i ∉ I, y i = y' i) → y' ∈ Sg := by
    intro y hy y' h l
    have : Iᶜ.piecewise y' (e l) = Iᶜ.piecewise y (e l) := by
      funext i
      by_cases hi : i ∈ Iᶜ
      · simp [Finset.piecewise_eq_of_mem _ _ _ hi, h i (by simpa using hi)]
      · simp [Finset.piecewise_eq_of_notMem _ _ _ hi]
    rw [this]
    exact hy l
  obtain ⟨Ψ, hΨd, hΨ⟩ := theta_prime_exists I B ρ hρ hηs e heρ θ Sg hsat (fun y _ => hqs y)
    (fun y hy l => hy l) (fun y _ => etu_theta_coords B I ρ hρ θ hθ y)
  have hΨ' : ∀ y, (∀ l, Iᶜ.piecewise y (e l) ∈ B.zeroSet) → SliceExt I B ρ e θ y (Ψ y) :=
    fun y hy => hΨ y hy
  have hdiag : IsMultilinearOn S' (fun x => Ψ x x) :=
    etu_diag_multilinear B I ρ hρ e heρ hηp (fun u d _ a b => hqp _ _) θ S' hS'B hS'g hθ Ψ hΨd hΨ'
  have hEeq : ∀ x ∈ S', ∑ a : Fin N, c' x a • θ (F x a) = Ψ x x := by
    intro x hx
    have hxg := hS'g x hx
    obtain ⟨hdep, hml, hag, hz⟩ := hΨ' x hxg
    obtain ⟨-, hLm, hLθ⟩ := hL x hx
    have h1 := hLθ (Ψ x) hdep hml (etu_ePrime_zero B hi₀ ρ ht e hed x hxg (Ψ x) hdep hml hz)
    have h2 : ∑ a : Fin N, c' x a • θ (F x a) = ((pts x).map θ).sum :=
      etu_pad_sum (pts x) 0 N (by simpa [pts] using hlen x hx) θ
    rw [h2, h1, List.map_map]
    congr 1
    refine List.map_congr_left fun d hd => ?_
    exact (hag d (hLm d hd).1 (hLm d hd).2).symm
  refine ⟨?_, fun x hx => ?_, fun x hx => rfl⟩
  · intro i x a b h1 h2 h3
    show ∑ a' : Fin N, c' _ a' • θ (F _ a') + ∑ a' : Fin N, c' _ a' • θ (F _ a') = ∑ a' : Fin N, c' _ a' • θ (F _ a')
    rw [hEeq _ h1, hEeq _ h2, hEeq _ h3]
    exact hdiag i x a b h1 h2 h3
  · show ∑ a : Fin N, c' x a • θ (F x a) = θ x
    rw [hEeq x hx.2]
    obtain ⟨-, -, hag, -⟩ := hΨ' x (hS'g x hx.2)
    have := hag x (by
      show Iᶜ.piecewise x x ∈ B.zeroSet
      rw [Finset.piecewise_same]
      exact hx.1.1) hx.1.2
    rw [this, Finset.piecewise_same]

end ExtToUMain

end RestrictedAPInverse.Mil26E
