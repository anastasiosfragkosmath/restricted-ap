module

public import RestrictedAPInverse.Mil26E.LinSysExtCore
public import RestrictedAPInverse.Mil26E.SimExtCor

/-!
# [Mil26] §3: `linsystextns-induction`, systems and the variety of a pair

The data of `linsystextns-induction` (arXiv:2609.33733v2/multihom2.tex L1065-L1090).

* `LinSys.toMLM`, `LinSys.lowSys`, `LinSys.append`, `LinSys.combSet`: the varieties `V_a`, the system `V^low` of the components
  whose coordinate set lies in the down-set `𝒬`, intersections of systems, the varieties `{β_a = 0}`, `{ρ_a = 0}`;
* `pairVar`: the variety `W' ∩ V^low_x ∩ V^low_y ∩ {β_x = 0} ∩ {β_y = 0}` of a pair as a mixed-linear map;
* `qrmap_pairVar`: quasirandomness of `(ρ_x, ρ_y)` with respect to this variety from the bounds on the phases of the pair
  (`tphase`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

namespace LinSys

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {r : ℕ}

/-- The variety `V_a` of a linear system as a mixed-linear map. -/
def toMLM (α : LinSys p A G r) (a : A) : MixedLinearMap p G r where
  supp := α.supp
  comp j := α.comp j a
  isFormOn j := α.isFormOn j a

lemma toMLM_isHomogeneous (α : LinSys p A G r) (a : A) : (α.toMLM a).IsHomogeneous := α.supp_nonempty

lemma zeroSet_toMLM (α : LinSys p A G r) (a : A) : (α.toMLM a).zeroSet = α.zeroSet a := rfl

/-- The variety `{κ_1 · α'_a = 0, …, κ_n · α'_a = 0}` cut out by combinations of the components with coordinate set `I`
(`{β_a = 0}`, `{ρ_a = 0}` of [Mil26] L1066). -/
def combSet {n : ℕ} (α : LinSys p A G r) (I : Finset ι) (κ : Fin n → Fin r → ZMod p) (a : A) :
    Set (∀ i, G i) :=
  {u | ∀ i, α.combA I (κ i) a u = 0}

/-- The indices of the components whose coordinate set lies in `𝒬`. -/
abbrev LowIdx (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) : Type := {j : Fin r // α.supp j ∈ 𝒬}

/-- The number of components whose coordinate set lies in `𝒬`. -/
def lowCard (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) : ℕ := Fintype.card (α.LowIdx 𝒬)

lemma lowCard_le (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) : α.lowCard 𝒬 ≤ r := by
  simpa [lowCard] using Fintype.card_subtype_le (fun j : Fin r => α.supp j ∈ 𝒬)

/-- The system `(V^low_a)` of the components whose coordinate set lies in `𝒬` ([Mil26] L1065). -/
def lowSys (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) : LinSys p A G (α.lowCard 𝒬) where
  supp t := α.supp ((Fintype.equivFin (α.LowIdx 𝒬)).symm t).1
  comp t := α.comp ((Fintype.equivFin (α.LowIdx 𝒬)).symm t).1
  supp_nonempty _ := α.supp_nonempty _
  isFormOn _ a := α.isFormOn _ a
  additive _ x a b := α.additive _ x a b

lemma zeroSet_lowSys (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (a : A) :
    (α.lowSys 𝒬).zeroSet a = α.zeroSetQ 𝒬 a := by
  ext x
  constructor
  · intro h j hj
    have := h (Fintype.equivFin (α.LowIdx 𝒬) ⟨j, hj⟩)
    simpa [lowSys] using this
  · intro h t
    exact h _ ((Fintype.equivFin (α.LowIdx 𝒬)).symm t).2

lemma lowSys_supp_mem (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (t : Fin (α.lowCard 𝒬)) :
    (α.lowSys 𝒬).supp t ∈ 𝒬 :=
  ((Fintype.equivFin (α.LowIdx 𝒬)).symm t).2

/-- The intersection of two linear systems. -/
def append {r' : ℕ} (α : LinSys p A G r) (β : LinSys p A G r') : LinSys p A G (r + r') where
  supp := Fin.append α.supp β.supp
  comp := Fin.append α.comp β.comp
  supp_nonempty j := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.append_left] using α.supp_nonempty j
    · simpa only [Fin.append_right] using β.supp_nonempty j
  isFormOn j a := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.append_left] using α.isFormOn j a
    · simpa only [Fin.append_right] using β.isFormOn j a
  additive j x a b := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.append_left] using α.additive j x a b
    · simpa only [Fin.append_right] using β.additive j x a b

lemma zeroSet_append {r' : ℕ} (α : LinSys p A G r) (β : LinSys p A G r') (a : A) :
    (α.append β).zeroSet a = α.zeroSet a ∩ β.zeroSet a := by
  ext x
  simp only [zeroSet, append, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun j => by simpa using h (Fin.castAdd r' j), fun j => by simpa using h (Fin.natAdd r j)⟩
  · rintro ⟨h₁, h₂⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h₁ j
    · simpa using h₂ j

lemma append_supp_mem {r' : ℕ} (α : LinSys p A G r) (β : LinSys p A G r') (P : Finset ι → Prop)
    (hα : ∀ j, P (α.supp j)) (hβ : ∀ j, P (β.supp j)) (j : Fin (r + r')) : P ((α.append β).supp j) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa only [append, Fin.append_left] using hα j
  · simpa only [append, Fin.append_right] using hβ j

end LinSys

section Conv

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {A : Type} [AddCommGroup A] [Fintype A]
  {E F : Type} [Fintype E] [Fintype F] {t : ℕ}

/-- The point `(z_d, x_{[k]∖{d}})` (the base point of `MixedLinearMap.slice` at `{d}`). -/
def slicePt (d : ι) (z : G d) (x : ∀ i, G i) : ∀ i, G i :=
  ({d} : Finset ι).piecewise (Function.update (0 : ∀ i, G i) d z) x

/-- The variety of a pair `a = (x, y)`: the forms `h_f` (of `W'`) and `e_c(a_j, ·)` (of `V^low` and the biased
combinations), as a mixed-linear map. -/
def pairVar (e : E → A → (∀ i, G i) → ZMod p) (Te : E → Finset ι) (he : ∀ c a, IsFormOn p (Te c) (e c a))
    (h : F → (∀ i, G i) → ZMod p) (Th : F → Finset ι) (hh : ∀ f, IsFormOn p (Th f) (h f)) (a : Fin 2 → A) :
    MixedLinearMap p G (Fintype.card (F ⊕ (Fin 2 × E))) :=
  Extension.mlmOfFam (κ := F ⊕ (Fin 2 × E)) (Sum.elim Th (fun jc => Te jc.2))
    (Sum.elim h (fun jc x => e jc.2 (a jc.1) x)) (by
      rintro (f | ⟨j, c⟩)
      exacts [hh f, he c (a j)])

lemma mem_zeroSet_pairVar (e : E → A → (∀ i, G i) → ZMod p) (Te : E → Finset ι)
    (he : ∀ c a, IsFormOn p (Te c) (e c a)) (h : F → (∀ i, G i) → ZMod p) (Th : F → Finset ι)
    (hh : ∀ f, IsFormOn p (Th f) (h f)) (a : Fin 2 → A) (x : ∀ i, G i) :
    x ∈ (pairVar e Te he h Th hh a).zeroSet ↔ (∀ f, h f x = 0) ∧ ∀ j c, e c (a j) x = 0 := by
  unfold pairVar
  rw [Extension.mem_zeroSet_mlmOfFam]
  simp [Sum.forall, Prod.forall]

lemma pairVar_isHomogeneous (e : E → A → (∀ i, G i) → ZMod p) (Te : E → Finset ι)
    (he : ∀ c a, IsFormOn p (Te c) (e c a)) (h : F → (∀ i, G i) → ZMod p) (Th : F → Finset ι)
    (hh : ∀ f, IsFormOn p (Th f) (h f)) (a : Fin 2 → A) (hTe : ∀ c, (Te c).Nonempty)
    (hTh : ∀ f, (Th f).Nonempty) : (pairVar e Te he h Th hh a).IsHomogeneous := by
  intro j
  show ((Sum.elim Th (fun jc : Fin 2 × E => Te jc.2)) ((Fintype.equivFin (F ⊕ (Fin 2 × E))).symm j)).Nonempty
  rcases (Fintype.equivFin (F ⊕ (Fin 2 × E))).symm j with f | ⟨j, c⟩
  exacts [hTh f, hTe c]

/-- Quasirandomness of `(ρ_x, ρ_y)` with respect to the variety of the pair, from the bounds on the phases. -/
lemma qrmap_pairVar (ρ : Fin t → A → (∀ i, G i) → ZMod p) (e : E → A → (∀ i, G i) → ZMod p)
    (Te : E → Finset ι) (he : ∀ c a, IsFormOn p (Te c) (e c a)) (h : F → (∀ i, G i) → ZMod p)
    (Th : F → Finset ι) (hh : ∀ f, IsFormOn p (Th f) (h f)) (a : Fin 2 → A) (u : ℝ)
    (hgood : ∀ ν : Fin 2 → Fin t → ZMod p, ν ≠ 0 → ∀ (ε : Fin 2 → E → ZMod p) (δ : F → ZMod p),
      ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖ < u) :
    IsQuasirandomMapWrt p u
      (Fin.append (fun l => ρ l (a 0)) (fun l => ρ l (a 1)) : Fin (t + t) → (∀ i, G i) → ZMod p)
      (pairVar e Te he h Th hh a) := by
  intro μ hμ w
  set eβ := Fintype.equivFin (F ⊕ (Fin 2 × E)) with heβ
  set ν : Fin 2 → Fin t → ZMod p := fun j l => if j = 0 then μ (Fin.castAdd t l) else μ (Fin.natAdd t l)
    with hν
  have hν0 : ν ≠ 0 := by
    intro h0
    apply hμ
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · have := congrFun (congrFun h0 0) l
      simpa [hν] using this
    · have := congrFun (congrFun h0 1) l
      simpa [hν] using this
  have key := hgood ν hν0 (fun j c => w (eβ (Sum.inr (j, c)))) (fun f => w (eβ (Sum.inl f)))
  convert key using 2
  refine Finset.expect_congr rfl fun y _ => ?_
  congr 1
  have h1 : ∑ l, μ l * (Fin.append (fun l => ρ l (a 0)) (fun l => ρ l (a 1)) :
      Fin (t + t) → (∀ i, G i) → ZMod p) l y =
      ∑ l, μ (Fin.castAdd t l) * ρ l (a 0) y + ∑ l, μ (Fin.natAdd t l) * ρ l (a 1) y := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have h2 : ∑ j, w j * (pairVar e Te he h Th hh a).comp j y =
      ∑ k, w (eβ k) * Sum.elim h (fun (jc : Fin 2 × E) x => e jc.2 (a jc.1) x) k y := by
    rw [← Equiv.sum_comp eβ]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [pairVar, Extension.mlmOfFam, eβ]
  show (∑ l, μ l * (Fin.append (fun l => ρ l (a 0)) (fun l => ρ l (a 1)) :
      Fin (t + t) → (∀ i, G i) → ZMod p) l y + ∑ j, w j * (pairVar e Te he h Th hh a).comp j y) = _
  rw [h1, h2]
  simp only [tphase, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Sum.elim_inl,
    Sum.elim_inr, hν]
  simp only [ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
  ring

end Conv

end RestrictedAPInverse.Mil26E
