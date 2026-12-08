module

public import RestrictedAPInverse.Rank.NzStep2

/-!
# `nonzeroConn` ([LukaRank] L338-L384)

* `nonzeroConn_base` (the base case `k = 1` that the source leaves unwritten);
* `bigPiece` (the big connected piece, L380-L383);
* `nonzeroConn_step` (the induction step, including the extension to `S`, L384);
* `nzConn_all` (the induction);
* `nonzeroConn`, `nonzeroConnIntro` (the theorem and its specialisation).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

section Big

variable {J : Finset ι} {a : ∀ i, G i} {i₀ : ι} {ρ : (∀ i, G i) → ZMod p} {I : Fin r → Finset ι}
  {γ : Fin r → (∀ i, G i) → ZMod p}

lemma slab_erase_subset (i₀ : ι) (J : Finset ι) (a : ∀ i, G i) : slab (J.erase i₀) a ⊆ slab J a := by
  intro u hu
  rw [mem_slab] at hu ⊢
  exact fun j hj => hu j (fun h => hj (Finset.mem_of_mem_erase h))

/-- Replacing the coordinate `i₀` of a point of `S_0` by `z`, with `(x[z]) ∈ S_1`, gives a point of `S`. -/
lemma mem_Sset_update (hi₀ : i₀ ∈ J) (hγ : ∀ i, IsFormOn p (I i) (γ i)) {x : ∀ i, G i} (hx : x ∈ slab J a)
    (hx0 : ∀ i, i ∉ depSet I i₀ → γ i x = 0) {z : G i₀}
    (h1 : ∀ i ∈ depSet I i₀, γ i (Function.update x i₀ z) = 0) (h2 : ρ (Function.update x i₀ z) ≠ 0) :
    Function.update x i₀ z ∈ Sset J a ρ γ := by
  refine ⟨update_mem_slab hx hi₀ z, fun i => ?_, h2⟩
  by_cases hi : i ∈ depSet I i₀
  · exact h1 i hi
  · have hi' : i₀ ∉ I i := by simpa [depSet] using hi
    rw [isFormOn_update_notMem (hγ i) hi']
    exact hx0 i hi

/-- Some common neighbour of `x'` and `u` lies in the good set `T`. -/
lemma exists_mem_goodT (hi₀ : i₀ ∈ J) (hJ2 : 2 ≤ J.card) (hρ : IsFormOn p J ρ) (hI : ∀ i, I i ⊆ J)
    (hγ : ∀ i, IsFormOn p (I i) (γ i)) (hq : QuasiHyp J a ρ I γ) {x' u : ∀ i, G i}
    (hne : Zset i₀ (depSet I i₀) ρ γ x' u ≠ ∅) :
    ∃ z ∈ Zset i₀ (depSet I i₀) ρ γ x' u, z ∈ goodT J i₀ a ρ I γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγR : ∀ i ∈ depSet I i₀, AddIn i₀ (γ i) := fun i hi => isFormOn_addIn (hγ i) (mem_filter.1 hi).2
  have hcard := card_Zset_ge i₀ (isFormOn_addIn hρ hi₀) (depSet I i₀) hγR x' u
    (Finset.nonempty_iff_ne_empty.2 hne)
  have hTc := card_goodT_compl_le a hi₀ hJ2 hρ hI hγ hq
  by_contra hcon
  push Not at hcon
  have hsub : Zset i₀ (depSet I i₀) ρ γ x' u ⊆ univ.filter fun t => t ∉ goodT J i₀ a ρ I γ := by
    intro z hz; simp only [mem_filter, mem_univ, true_and]; exact hcon z hz
  have h1 := Finset.card_le_card hsub
  have hg : (0 : ℝ) < Fintype.card (G i₀) := by exact_mod_cast Fintype.card_pos
  have hpp : (0 : ℝ) < (p : ℝ) ^ (2 * r + 2) := by positivity
  have h2 : (Fintype.card (G i₀) : ℝ) ≤ (p : ℝ) ^ (2 * r + 2) * (Zset i₀ (depSet I i₀) ρ γ x' u).card := by
    exact_mod_cast hcard
  have h3 : ((Zset i₀ (depSet I i₀) ρ γ x' u).card : ℝ) ≤ (1 / 2) * ((p : ℝ) ^ (2 * r + 2))⁻¹ *
      Fintype.card (G i₀) := (Nat.cast_le.2 h1).trans hTc
  have h4 : ((p : ℝ) ^ (2 * r + 2))⁻¹ * Fintype.card (G i₀) ≤ (Zset i₀ (depSet I i₀) ρ γ x' u).card := by
    rw [inv_mul_le_iff₀ hpp]; exact h2
  have h5 : 0 < ((p : ℝ) ^ (2 * r + 2))⁻¹ * Fintype.card (G i₀) := by positivity
  linarith

/-- **Big connected piece** ([LukaRank] L380-L383): any two points `x, y` of
`(X × G_k) ∩ S` are joined by at most `(2k-1)(2^k-2) + 3 = 2D₁ + 3` single-coordinate moves through `S`
(through `x[z]`, a common neighbour `u[z]` in `S_0`, the slice `S_{k:z}` of diameter `D₁`, `u[z']`, the slice
`S_{k:z'}`, `y[z']`; the printed claim does not name the ambient graph, the paths use the slices of `S`). -/
theorem bigPiece {k : ℕ} (hk : 2 ≤ k) (IH : NzConn p G r (k - 1)) (hJ : J.card = k) (hi₀ : i₀ ∈ J)
    (hρ : IsFormOn p J ρ) (hI : ∀ i, I i ⊆ J) (hγ : ∀ i, IsFormOn p (I i) (γ i)) (hq : QuasiHyp J a ρ I γ)
    (hne : (Sset J a ρ γ).Nonempty) {X : Finset (∀ i, G i)} (hX : X ⊆ slab (J.erase i₀) a)
    (hXbad : ∀ x' ∈ X, (((slab (J.erase i₀) a).filter fun u =>
      Zset i₀ (depSet I i₀) ρ γ x' u = ∅).card : ℝ) ≤ delta p J.card r * (slab (J.erase i₀) a).card)
    {x y : ∀ i, G i} (hx : x ∈ Sset J a ρ γ) (hxX : Function.update x i₀ (a i₀) ∈ X)
    (hy : y ∈ Sset J a ρ γ) (hyX : Function.update y i₀ (a i₀) ∈ X) :
    NearIn (Sset J a ρ γ) ((2 * (k - 1) + 1) * (2 ^ (k - 1) - 1) * 2 + 3) x y := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hJ2 : 2 ≤ J.card := hJ ▸ hk
  set P := slab (J.erase i₀) a with hP
  set R := depSet I i₀ with hR
  set S := Sset J a ρ γ with hS
  set D₁ := (2 * (k - 1) + 1) * (2 ^ (k - 1) - 1) with hD₁
  have hNpos : (0 : ℝ) < P.card := by exact_mod_cast card_slab_pos _ a
  -- a common vertex `u ∈ S_0`
  have hSz := card_Szero_ge hi₀ hγ hne
  have h2δ := two_delta_lt (p := p) hp hJ2 r
  rw [← hP, ← hR] at hSz
  set x' := Function.update x i₀ (a i₀) with hx'
  set y' := Function.update y i₀ (a i₀) with hy'
  have hex : ∃ u ∈ P.filter (fun u => ∀ i, i ∉ R → γ i u = 0),
      Zset i₀ R ρ γ x' u ≠ ∅ ∧ Zset i₀ R ρ γ y' u ≠ ∅ := by
    by_contra hcon
    push Not at hcon
    have hsub : P.filter (fun u => ∀ i, i ∉ R → γ i u = 0) ⊆
        (P.filter fun u => Zset i₀ R ρ γ x' u = ∅) ∪ (P.filter fun u => Zset i₀ R ρ γ y' u = ∅) := by
      intro u hu
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : Zset i₀ R ρ γ x' u = ∅
      · exact Or.inl ⟨(mem_filter.1 hu).1, h⟩
      · exact Or.inr ⟨(mem_filter.1 hu).1, hcon u hu (Finset.nonempty_iff_ne_empty.2 h)⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (P.filter fun u => Zset i₀ R ρ γ x' u = ∅)
      (P.filter fun u => Zset i₀ R ρ γ y' u = ∅)
    have h3 : (((P.filter fun u => Zset i₀ R ρ γ x' u = ∅).card : ℕ) : ℝ) ≤ delta p J.card r * P.card :=
      hXbad x' hxX
    have h4 : (((P.filter fun u => Zset i₀ R ρ γ y' u = ∅).card : ℕ) : ℝ) ≤ delta p J.card r * P.card :=
      hXbad y' hyX
    have h5 : ((P.filter (fun u => ∀ i, i ∉ R → γ i u = 0)).card : ℝ) ≤
        2 * delta p J.card r * P.card := by
      have : ((P.filter (fun u => ∀ i, i ∉ R → γ i u = 0)).card : ℝ) ≤
          (((P.filter fun u => Zset i₀ R ρ γ x' u = ∅).card : ℕ) : ℝ) +
            (((P.filter fun u => Zset i₀ R ρ γ y' u = ∅).card : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
      linarith
    have h6 : 2 * delta p J.card r * P.card <
        ((p : ℝ) ^ ((J.card - 1) * r))⁻¹ * P.card := by
      have : 2 * delta p J.card r < ((p : ℝ) ^ ((J.card - 1) * r))⁻¹ := h2δ
      exact mul_lt_mul_of_pos_right this hNpos
    linarith
  obtain ⟨u, huS0, hzx, hzy⟩ := hex
  have huP : u ∈ P := (mem_filter.1 huS0).1
  have hu0 : ∀ i, i ∉ R → γ i u = 0 := (mem_filter.1 huS0).2
  have huJ : u ∈ slab J a := slab_erase_subset i₀ J a huP
  obtain ⟨z, hzZ, hzT⟩ := exists_mem_goodT hi₀ hJ2 hρ hI hγ hq hzx
  obtain ⟨z', hzZ', hzT'⟩ := exists_mem_goodT hi₀ hJ2 hρ hI hγ hq hzy
  simp only [Zset, mem_filter, mem_univ, true_and] at hzZ hzZ'
  have hx0 : ∀ i, i ∉ R → γ i x = 0 := fun i _ => hx.2.1 i
  have hy0 : ∀ i, i ∉ R → γ i y = 0 := fun i _ => hy.2.1 i
  have hxz : Function.update x i₀ z ∈ S := by
    refine mem_Sset_update hi₀ hγ hx.1 hx0 (fun i hi => ?_) ?_
    · simpa [hx', Function.update_idem] using (hzZ.1 i hi).1
    · simpa [hx', Function.update_idem] using hzZ.2.1
  have huz : Function.update u i₀ z ∈ S :=
    mem_Sset_update hi₀ hγ huJ hu0 (fun i hi => (hzZ.1 i hi).2) hzZ.2.2
  have huz' : Function.update u i₀ z' ∈ S :=
    mem_Sset_update hi₀ hγ huJ hu0 (fun i hi => (hzZ'.1 i hi).2) hzZ'.2.2
  have hyz' : Function.update y i₀ z' ∈ S := by
    refine mem_Sset_update hi₀ hγ hy.1 hy0 (fun i hi => ?_) ?_
    · simpa [hy', Function.update_idem] using (hzZ'.1 i hi).1
    · simpa [hy', Function.update_idem] using hzZ'.2.1
  have hsl : ∀ {w : G i₀}, w ∈ goodT J i₀ a ρ I γ → ∀ {s t : ∀ i, G i}, s ∈ S → t ∈ S → s i₀ = w →
      t i₀ = w → NearIn S D₁ s t := by
    intro w hw s t hs ht hsw htw
    have := sliceConn hk IH hJ a hi₀ hρ hI hγ hw s ⟨hs, hsw⟩ t ⟨ht, htw⟩
    exact NearIn.mono_set this fun v hv => hv.1
  have s1 : NearIn S 1 x (Function.update x i₀ z) :=
    NearIn.of_adj hx hxz i₀ fun j hj => by simp [Function.update_of_ne hj]
  have s2 : NearIn S D₁ (Function.update x i₀ z) (Function.update u i₀ z) :=
    hsl hzT hxz huz (by simp) (by simp)
  have s3 : NearIn S 1 (Function.update u i₀ z) (Function.update u i₀ z') :=
    NearIn.of_adj huz huz' i₀ fun j hj => by simp [Function.update_of_ne hj]
  have s4 : NearIn S D₁ (Function.update u i₀ z') (Function.update y i₀ z') :=
    (hsl hzT' hyz' huz' (by simp) (by simp)).symm
  have s5 : NearIn S 1 (Function.update y i₀ z') y :=
    NearIn.of_adj hyz' hy i₀ fun j hj => by simp [Function.update_of_ne hj]
  have := (((s1.trans s2).trans s3).trans s4).trans s5
  refine this.mono_len ?_
  omega

end Big

/-- **Induction step of `nonzeroConn`** (with the extension to `S`, [LukaRank] L343-L384): `nonzeroConn` for `k ≥ 2` variables
from `nonzeroConn` for `k - 1` variables. -/
theorem nonzeroConn_step {k : ℕ} (hk : 2 ≤ k) (IH : NzConn p G r (k - 1)) : NzConn p G r k := by
  intro J a ρ I γ hJ hρ hI hγ hq
  by_cases hne : (Sset J a ρ γ).Nonempty
  swap
  · intro x hx; exact absurd ⟨x, hx⟩ hne
  have hJ2 : 2 ≤ J.card := hJ ▸ hk
  obtain ⟨i₀, hi₀⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨X, hXs, hXc, hXbad⟩ := exists_goodX hi₀ hJ2 hρ hI hγ hq
  intro x₁ hx₁ x₂ hx₂
  obtain ⟨y₁, hy₁, hy₁X, hn₁⟩ := exists_near hi₀ hJ2 hρ hγ hXs hXc hx₁
  obtain ⟨y₂, hy₂, hy₂X, hn₂⟩ := exists_near hi₀ hJ2 hρ hγ hXs hXc hx₂
  have big := bigPiece hk IH hJ hi₀ hρ hI hγ hq hne hXs hXbad hy₁ hy₁X hy₂ hy₂X
  have := (hn₁.trans big).trans hn₂.symm
  refine this.mono_len ?_
  rw [hJ]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨h1, h2⟩ := diam_ineq m
  calc m + 2 + ((2 * (m + 2 - 1) + 1) * (2 ^ (m + 2 - 1) - 1) * 2 + 3) + (m + 2)
      = 2 * ((2 * (m + 2 - 1) + 1) * (2 ^ (m + 2 - 1) - 1)) + 3 + 2 * (m + 2) := by ring
    _ = (2 * (m + 2) - 1) * (2 ^ (m + 2) - 2) + 3 + 2 * (m + 2) := by rw [h2]
    _ ≤ _ := h1

/-- **Base case of `nonzeroConn`** (the source does not prove it, but [LukaRank] L370 uses it for `k = 2`): `nonzeroConn` for `k = 0`
(a point) and `k = 1`: any two distinct points of `G_1` differ in exactly one coordinate, so every subset is connected of
diameter at most `1 ≤ 3`. -/
theorem nonzeroConn_zero : NzConn p G r 0 := by
  intro J a ρ I γ hJ _ _ _ _ x hx y hy
  have hJe : J = ∅ := Finset.card_eq_zero.1 hJ
  subst hJe
  have hx' : x = a := funext fun i => mem_slab.1 hx.1 i (by simp)
  have hy' : y = a := funext fun i => mem_slab.1 hy.1 i (by simp)
  subst hx'; subst hy'
  exact ⟨rfl, hx⟩

theorem nonzeroConn_base : NzConn p G r 1 := by
  intro J a ρ I γ hJ _ _ _ _ x hx y hy
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hJ
  have h1 : NearIn (Sset {j} a ρ γ) 1 x y := NearIn.of_adj hx hy j fun i hi => by
    rw [mem_slab.1 hx.1 i (by simpa using hi), mem_slab.1 hy.1 i (by simpa using hi)]
  exact h1.mono_len (by norm_num)

/-- **Induction for `nonzeroConn`**:`nonzeroConn` for every number of variables. -/
theorem nzConn_all (k : ℕ) : NzConn p G r k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · exact nonzeroConn_zero
    · exact nonzeroConn_base
    · exact nonzeroConn_step (by omega) (by simpa using ih (k + 1) (by omega))

/-- **LukaRank.nonzeroConn** (arXiv:1902.09830v2/main.tex L338-L341, proof L343-L384), with `F = F_p`: let
`ρ : G_{[k]} → F_p` and `γ_i : G_{I_i} → F_p` (`i ∈ [r]`) be multilinear and `F_0 = {i : I_i = [k]}`. If
`𝔼 ep(ρ - ∑_{i ∈ F_0} λ_i γ_i) ≤ η = 2^{-2k} p^{-(k+1)(3r+2)}` for all `λ`, then `{γ_i = 0 ∀ i, ρ ≠ 0}` is
connected of diameter at most `(2k+1)(2^k-1)`, i.e. any two of its points are joined by at most that many single-coordinate
moves inside the set (`IsConnDiamLE`; an empty set satisfies this vacuously, and the nonemptiness of `S` is not part of the
printed proof). `k = |ι|`; `I_i = ∅` (constant `γ_i`) is allowed. -/
theorem nonzeroConn (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ) (I : Fin r → Finset ι)
    (γ : Fin r → (∀ i, G i) → ZMod p) (hγ : ∀ i, IsFormOn p (I i) (γ i))
    (hbias : ∀ lam : Fin r → ZMod p,
      (bias p (fun x => ρ x - ∑ i ∈ Finset.univ.filter (fun i => I i = Finset.univ), lam i * γ i x)).re ≤
        ((2 : ℝ) ^ (2 * Fintype.card ι))⁻¹ * ((p : ℝ) ^ ((Fintype.card ι + 1) * (3 * r + 2)))⁻¹) :
    IsConnDiamLE {x : ∀ i, G i | (∀ i, γ i x = 0) ∧ ρ x ≠ 0}
      ((2 * Fintype.card ι + 1) * (2 ^ Fintype.card ι - 1)) := by
  have h := nzConn_all (p := p) (G := G) (r := r) (Fintype.card ι) Finset.univ (fun _ => 0) ρ I γ
    (Finset.card_univ) hρ
    (fun i => Finset.subset_univ _) hγ (by
      intro lam
      rw [sbias_univ]
      simpa [topSum, eta, Finset.card_univ] using hbias lam)
  have hS : Sset Finset.univ (fun _ => 0) ρ γ = {x : ∀ i, G i | (∀ i, γ i x = 0) ∧ ρ x ≠ 0} := by
    ext x; simp [Sset, slab_univ]
  rw [hS] at h
  exact h

/-- **LukaRank.nonzeroConnIntro** (arXiv:1902.09830v2/main.tex L274-L277): the one-sided regularity lemma as stated in the
introduction; its proof is that of `nonzeroConn`. -/
theorem nonzeroConnIntro (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ) (I : Fin r → Finset ι)
    (γ : Fin r → (∀ i, G i) → ZMod p) (hγ : ∀ i, IsFormOn p (I i) (γ i))
    (hbias : ∀ lam : Fin r → ZMod p,
      (bias p (fun x => ρ x - ∑ i ∈ Finset.univ.filter (fun i => I i = Finset.univ), lam i * γ i x)).re ≤
        ((2 : ℝ) ^ (2 * Fintype.card ι))⁻¹ * ((p : ℝ) ^ ((Fintype.card ι + 1) * (3 * r + 2)))⁻¹) :
    IsConnDiamLE {x : ∀ i, G i | (∀ i, γ i x = 0) ∧ ρ x ≠ 0}
      ((2 * Fintype.card ι + 1) * (2 ^ Fintype.card ι - 1)) :=
  nonzeroConn ρ hρ I γ hγ hbias

end RestrictedAPInverse.Rank
