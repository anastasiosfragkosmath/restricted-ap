module

public import RestrictedAPInverse.Mil26E.LinSysExtSys

/-!
# [Mil26] §3: `linsystextns-induction`, quasirandom pairs and triples

Steps of `linsystextns-induction` (arXiv:2609.33733v2/multihom2.tex L1068-L1097): `claim-most-pairs-good`,
`pair-extension-theta`, `triangle-compatibility` (display `triangleQR`).

* `qrmap_pairVar_slice`: quasirandomness of `(ρ_x, ρ_y)` with respect to a pair of slices of the variety of the pair;
* `tripVan_of_good`: `vanishingmmmaps` for a triple (display `triangleQR`, L1088-L1097);
* `Unbiased`, `ext_hq`: the conclusion of the split (`sys_split`) and Lovett's domination for it;
* `SimExtUnivStmt`: the statement of `simextcorsinglevar` for `I = [k]`, a hypothesis here;
* `pairExt_of_qr`: `simextcorsinglevar` for a pair.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section Conv2

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {A : Type} [AddCommGroup A] [Fintype A]
  {E F : Type} [Fintype E] [Fintype F] {t : ℕ}

/-- A slice of a form at the coordinate `d`. -/
lemma isFormOn_slicePt {S : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p S f) (d : ι) (z : G d) :
    IsFormOn p (S \ {d}) (fun x => f (slicePt d z x)) :=
  (MixedLinearMap.slice (⟨fun _ : Fin 1 => S, fun _ => f, fun _ => hf⟩ : MixedLinearMap p G 1) {d}
    (Function.update 0 d z)).isFormOn 0

/-- A form on `I ∌ d` does not see the slice at `d`. -/
lemma form_slicePt {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {d : ι} (hd : d ∉ I)
    (z : G d) (x : ∀ i, G i) : f (slicePt d z x) = f x := by
  refine hf.1 _ _ fun i hi => ?_
  have : i ∉ ({d} : Finset ι) := by
    intro h
    exact hd (Finset.mem_singleton.1 h ▸ hi)
  simp [slicePt, Finset.piecewise_eq_of_notMem _ _ _ this]

lemma pairMap_comp_castAdd {s : ℕ} (B : MixedLinearMap p G s) (d : ι) (a b : G d) (j : Fin s)
    (y : ∀ i, G i) : (pairMap B d a b).comp (Fin.castAdd s j) y = B.comp j (slicePt d a y) := by
  simp [pairMap, MixedLinearMap.append, MixedLinearMap.slice, slicePt]

lemma pairMap_comp_natAdd {s : ℕ} (B : MixedLinearMap p G s) (d : ι) (a b : G d) (j : Fin s)
    (y : ∀ i, G i) : (pairMap B d a b).comp (Fin.natAdd s j) y = B.comp j (slicePt d b y) := by
  show (Fin.append (B.slice {d} (Function.update 0 d a)).comp (B.slice {d} (Function.update 0 d b)).comp)
    (Fin.natAdd s j) y = _
  rw [Fin.append_right]
  rfl

/-- Quasirandomness of `(ρ_x, ρ_y)` with respect to a pair of slices of the variety of the pair, from the bounds on the
phases of the pair with the sliced forms. -/
lemma qrmap_pairVar_slice (ρ : Fin t → A → (∀ i, G i) → ZMod p) (e : E → A → (∀ i, G i) → ZMod p)
    (Te : E → Finset ι) (he : ∀ c a, IsFormOn p (Te c) (e c a)) (h : F → (∀ i, G i) → ZMod p)
    (Th : F → Finset ι) (hh : ∀ f, IsFormOn p (Th f) (h f)) (a : Fin 2 → A) (u : ℝ) (d : ι)
    (zz : Fin 2 → G d)
    (hgood : ∀ ν : Fin 2 → Fin t → ZMod p, ν ≠ 0 → ∀ (ε : Fin 2 → E × Fin 2 → ZMod p)
      (δ : F × Fin 2 → ZMod p),
      ‖𝔼 x, ep p (tphase ρ (fun (ci : E × Fin 2) a x => e ci.1 a (slicePt d (zz ci.2) x))
        (fun (fi : F × Fin 2) x => h fi.1 (slicePt d (zz fi.2) x)) ν ε δ a x)‖ < u) :
    IsQuasirandomMapWrt p u
      (Fin.append (fun l => ρ l (a 0)) (fun l => ρ l (a 1)) : Fin (t + t) → (∀ i, G i) → ZMod p)
      (pairMap (pairVar e Te he h Th hh a) d (zz 0) (zz 1)) := by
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
  set wi : Fin 2 → Fin (Fintype.card (F ⊕ (Fin 2 × E))) → ZMod p :=
    fun i j => if i = 0 then w (Fin.castAdd _ j) else w (Fin.natAdd _ j) with hwi
  have key := hgood ν hν0 (fun j ci => wi ci.2 (eβ (Sum.inr (j, ci.1))))
    (fun fi => wi fi.2 (eβ (Sum.inl fi.1)))
  convert key using 2
  refine Finset.expect_congr rfl fun y _ => ?_
  congr 1
  have h1 : ∑ l, μ l * (Fin.append (fun l => ρ l (a 0)) (fun l => ρ l (a 1)) :
      Fin (t + t) → (∀ i, G i) → ZMod p) l y =
      ∑ l, μ (Fin.castAdd t l) * ρ l (a 0) y + ∑ l, μ (Fin.natAdd t l) * ρ l (a 1) y := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have h2 : ∑ j, w j * (pairMap (pairVar e Te he h Th hh a) d (zz 0) (zz 1)).comp j y =
      ∑ k, wi 0 (eβ k) * Sum.elim h (fun (jc : Fin 2 × E) x => e jc.2 (a jc.1) x) k (slicePt d (zz 0) y) +
      ∑ k, wi 1 (eβ k) * Sum.elim h (fun (jc : Fin 2 × E) x => e jc.2 (a jc.1) x) k (slicePt d (zz 1) y) := by
    rw [Fin.sum_univ_add]
    congr 1
    · rw [← Equiv.sum_comp eβ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pairMap_comp_castAdd]
      simp [pairVar, Extension.mlmOfFam, eβ, hwi]
    · rw [← Equiv.sum_comp eβ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pairMap_comp_natAdd]
      simp [pairVar, Extension.mlmOfFam, eβ, hwi]
  show (∑ l, μ l * (Fin.append (fun l => ρ l (a 0)) (fun l => ρ l (a 1)) :
      Fin (t + t) → (∀ i, G i) → ZMod p) l y +
      ∑ j, w j * (pairMap (pairVar e Te he h Th hh a) d (zz 0) (zz 1)).comp j y) = _
  rw [h1, h2]
  simp only [tphase, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Sum.elim_inl,
    Sum.elim_inr, hν, Finset.sum_add_distrib]
  simp only [ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
  ring

end Conv2

section Trip

/-- **`linsystextns-induction` (`triangle-compatibility`)** (display `triangleQR` and L1093-L1097): `vanishingmmmaps`
for a triple `a = (x, y, z)` whose phases are small, with `α₁ = ρ_x`, `α₂ = (ρ_y, ρ_z)`. -/
theorem tripVan_of_good (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ Cv : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (I : Finset ι), I.Nonempty →
      ∀ {A T E F : Type} [AddCommGroup A] [Fintype A] [Fintype T] [Fintype E] [Fintype F]
      (ρ : T → A → (∀ i, G i) → ZMod p), (∀ t a, IsFormOn p I (ρ t a)) →
      ∀ (e : E → A → (∀ i, G i) → ZMod p) (Te : E → Finset ι), (∀ c a, IsFormOn p (Te c) (e c a)) →
      ∀ (h : F → (∀ i, G i) → ZMod p) (Th : F → Finset ι), (∀ f, IsFormOn p (Th f) (h f)) →
      (∀ c, (Te c).Nonempty) → (∀ f, (Th f).Nonempty) →
      ∀ (a : Fin 3 → A) (u : ℝ),
      u ≤ ((p : ℝ) ^ (Cv * (3 * Fintype.card T + 3 * Fintype.card E + Fintype.card F)))⁻¹ →
      (∀ ν : Fin 3 → T → ZMod p, ν ≠ 0 → ∀ (ε : Fin 3 → E → ZMod p) (δ : F → ZMod p),
        ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖ < u) →
      TripVan p {x | (∀ f, h f x = 0) ∧ ∀ k c, e c (a k) x = 0} {x | ∀ t, ρ t (a 0) x = 0}
        {x | ∀ t, ρ t (a 1) x = 0} {x | ∀ t, ρ t (a 2) x = 0} := by
  obtain ⟨Cv, hCv⟩ := vanishing_fam ι
  refine ⟨Cv, ?_⟩
  intro p _ G _ _ _ I hI A T E F _ _ _ _ _ ρ hρ e Te he h Th hh hTe hTh a u hthr hgood H _ _ Θ hΘ hv0 hv12 x hx
  classical
  let bc : F ⊕ (Fin 3 × E) → (∀ i, G i) → ZMod p := Sum.elim h (fun ke x => e ke.2 (a ke.1) x)
  let bs : F ⊕ (Fin 3 × E) → Finset ι := Sum.elim Th (fun ke => Te ke.2)
  have hset : ∀ x, (∀ k, bc k x = 0) ↔ (∀ f, h f x = 0) ∧ ∀ k c, e c (a k) x = 0 := by
    intro x
    simp [bc, Sum.forall, Prod.forall]
  have hΘ' : IsMultilinearOn {x | ∀ k, bc k x = 0} Θ := by
    have : {x | ∀ k, bc k x = 0} = {x | (∀ f, h f x = 0) ∧ ∀ k c, e c (a k) x = 0} := by
      ext y; exact hset y
    rw [this]; exact hΘ
  have hthr' : u ≤ ((p : ℝ) ^ (Cv * (Fintype.card T + Fintype.card (Fin 2 × T) +
      Fintype.card (F ⊕ (Fin 3 × E)))))⁻¹ := by
    refine hthr.trans (le_of_eq ?_)
    congr 3
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  refine hCv p G H I hI (κ₁ := T) (κ₂ := Fin 2 × T) (κβ := F ⊕ (Fin 3 × E))
    (fun t x => ρ t (a 0) x) (fun jt x => ρ jt.2 (a jt.1.succ) x)
    (fun t => hρ _ _) (fun jt => hρ _ _) bs bc
    (by rintro (f | ⟨k, c⟩); exacts [hh f, he c (a k)])
    (by rintro (f | ⟨k, c⟩); exacts [hTh f, hTe c]) u hthr' ?_ Θ hΘ' ?_ ?_ x ((hset x).2 hx)
  · intro ν hν δ
    set ν' : Fin 3 → T → ZMod p :=
      Fin.cons (fun t => ν (Sum.inl t)) (fun (j : Fin 2) t => ν (Sum.inr (j, t))) with hν'
    have hν'0 : ν' ≠ 0 := by
      intro h0
      apply hν
      funext k
      rcases k with t | ⟨j, t⟩
      · have := congrFun (congrFun h0 0) t
        simpa [hν'] using this
      · have := congrFun (congrFun h0 j.succ) t
        simpa [hν'] using this
    have := hgood ν' hν'0 (fun k c => δ (Sum.inr (k, c))) (fun f => δ (Sum.inl f))
    convert this using 2
    refine Finset.expect_congr rfl fun y _ => ?_
    congr 1
    simp only [tphase, bc, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, hν',
      Fin.sum_univ_succ (n := 2), Fin.cons_zero, Fin.cons_succ]
    ring
  · intro y hy1 hy2
    exact hv0 y ((hset y).1 hy1) hy2
  · intro y hy1 hy2
    exact hv12 y ((hset y).1 hy1) (fun t => hy2 (0, t)) (fun t => hy2 (1, t))

end Trip

section Hq

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {A : Type}
  [AddCommGroup A] [Module (ZMod p) A] [Fintype A] {r m t : ℕ}

/-- The conclusion of the split of the components with coordinate set `I` (`sys_split`, [Mil26] L1066): every combination
with a nonzero `μ`-part has bias `< η`. -/
def Unbiased (α : LinSys p A G r) (I : Finset ι) (lam : Fin m → Fin r → ZMod p)
    (mu : Fin t → Fin r → ZMod p) (η : ℝ) : Prop :=
  ∀ (c : Fin m → ZMod p) (d : Fin t → ZMod p), d ≠ 0 →
    ‖biasA (fun a x => ∑ i, c i * α.combA I (lam i) a x + ∑ j, d j * α.combA I (mu j) a x)‖ < η

/-- Lovett's domination for the split: a combination with a nonzero `μ`-part, plus forms on coordinate sets that do not
contain `I`, has bias `< η` (the Gowers-Cauchy-Schwarz step of the Claim, [Mil26] L1074-L1081). -/
lemma ext_hq {I : Finset ι} (hI : I.Nonempty) (α : LinSys p A G r) (lam : Fin m → Fin r → ZMod p)
    (mu : Fin t → Fin r → ZMod p) (η : ℝ) (hunb : Unbiased α I lam mu η)
    {C : Type} [Fintype C] (Tc : C → Finset ι) (hT : ∀ c, ¬ I ⊆ Tc c) (g : C → A → (∀ i, G i) → ZMod p)
    (hg : ∀ c a, IsFormOn p (Tc c) (g c a)) (ν : Fin t → ZMod p) (hν : ν ≠ 0) (ε₁ : Fin m → ZMod p)
    (ε₂ : C → ZMod p) :
    ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p ((∑ i, ε₁ i * α.combA I (lam i) a x +
      ∑ j, ν j * α.combA I (mu j) a x) + ∑ c, ε₂ c * g c a x)‖ < η := by
  have hf : ∀ a, IsFormOn p I (fun x => ∑ i, ε₁ i * α.combA I (lam i) a x +
      ∑ j, ν j * α.combA I (mu j) a x) := fun a =>
    isFormOn_add (isFormOn_sum _ _ fun i _ => isFormOn_const_mul (α.combA_isFormOn I (lam i) a) _)
      (isFormOn_sum _ _ fun j _ => isFormOn_const_mul (α.combA_isFormOn I (mu j) a) _)
  exact lt_of_le_of_lt (dom_A hI (fun a x => ∑ i, ε₁ i * α.combA I (lam i) a x +
      ∑ j, ν j * α.combA I (mu j) a x) hf Tc hT g hg ε₂) (hunb ε₁ ν hν)

/-- The forms `e`: the biased combinations `β_i = λ_i · α'` and the components of `V^low`. -/
def eFam (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι) (lam : Fin m → Fin r → ZMod p) :
    Fin m ⊕ α.LowIdx 𝒬 → A → (∀ i, G i) → ZMod p :=
  Sum.elim (fun i a x => α.combA I (lam i) a x) (fun j a x => α.comp j.1 a x)

/-- The coordinate sets of the forms `e`. -/
def eSupp (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι) (m : ℕ) :
    Fin m ⊕ α.LowIdx 𝒬 → Finset ι :=
  Sum.elim (fun _ => I) (fun j => α.supp j.1)

lemma eFam_isFormOn (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι)
    (lam : Fin m → Fin r → ZMod p) (c : Fin m ⊕ α.LowIdx 𝒬) (a : A) :
    IsFormOn p (eSupp α 𝒬 I m c) (eFam α 𝒬 I lam c a) := by
  rcases c with i | j
  · exact α.combA_isFormOn I (lam i) a
  · exact α.isFormOn j.1 a

lemma eFam_additive (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι)
    (lam : Fin m → Fin r → ZMod p) (c : Fin m ⊕ α.LowIdx 𝒬) (x : ∀ i, G i) (a b : A) :
    eFam α 𝒬 I lam c (a + b) x = eFam α 𝒬 I lam c a x + eFam α 𝒬 I lam c b x := by
  rcases c with i | j
  · exact α.combA_additive I (lam i) x a b
  · exact α.additive j.1 x a b

lemma eSupp_nonempty (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) {I : Finset ι} (hI : I.Nonempty)
    (c : Fin m ⊕ α.LowIdx 𝒬) : (eSupp α 𝒬 I m c).Nonempty := by
  rcases c with i | j
  · exact hI
  · exact α.supp_nonempty j.1

lemma eFam_zero_iff (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι)
    (lam : Fin m → Fin r → ZMod p) (a : A) (x : ∀ i, G i) :
    (∀ c, eFam α 𝒬 I lam c a x = 0) ↔ x ∈ α.combSet I lam a ∧ x ∈ α.zeroSetQ 𝒬 a := by
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun j hj => h (Sum.inr ⟨j, hj⟩)⟩
  · rintro ⟨h1, h2⟩ (i | j)
    · exact h1 i
    · exact h2 j.1 j.2

/-- The hypothesis of `tuple_bad_count` for the forms `ρ = μ · α'` and `e`. -/
lemma hq_glob {I : Finset ι} (hI : I.Nonempty) (α : LinSys p A G r) (𝒬 : Finset (Finset ι))
    (hmax : ∀ J ∈ 𝒬, ¬ I ⊆ J) (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p) (η : ℝ)
    (hunb : Unbiased α I lam mu η) (ν : Fin t → ZMod p) (hν : ν ≠ 0) (ε : Fin m ⊕ α.LowIdx 𝒬 → ZMod p) :
    ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (∑ j, ν j * α.combA I (mu j) a x +
      ∑ c, ε c * eFam α 𝒬 I lam c a x)‖ < η := by
  have key := ext_hq hI α lam mu η hunb (C := α.LowIdx 𝒬) (fun j => α.supp j.1)
    (fun j hj => hmax _ j.2 hj) (fun j a x => α.comp j.1 a x) (fun j a => α.isFormOn j.1 a) ν hν
    (fun i => ε (Sum.inl i)) (fun j => ε (Sum.inr j))
  have e1 : ∀ a x, (∑ j, ν j * α.combA I (mu j) a x + ∑ c, ε c * eFam α 𝒬 I lam c a x) =
      (∑ i, ε (Sum.inl i) * α.combA I (lam i) a x + ∑ j, ν j * α.combA I (mu j) a x) +
        ∑ j : α.LowIdx 𝒬, ε (Sum.inr j) * α.comp j.1 a x := by
    intro a x
    rw [Fintype.sum_sum_type]
    simp only [eFam, Sum.elim_inl, Sum.elim_inr]
    ring
  simp only [e1]
  exact key

/-- The hypothesis of `tuple_bad_count` for the forms `ρ` and the slices of the forms `e` at two values of the
coordinate `d ∉ I`. -/
lemma hq_slice {I : Finset ι} (hI : I.Nonempty) (α : LinSys p A G r) (𝒬 : Finset (Finset ι))
    (hmax : ∀ J ∈ 𝒬, ¬ I ⊆ J) (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p) (η : ℝ)
    (hunb : Unbiased α I lam mu η) {d : ι} (hd : d ∉ I) (zz : Fin 2 → G d) (ν : Fin t → ZMod p)
    (hν : ν ≠ 0) (ε : (Fin m ⊕ α.LowIdx 𝒬) × Fin 2 → ZMod p) :
    ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (∑ j, ν j * α.combA I (mu j) a x +
      ∑ ci : (Fin m ⊕ α.LowIdx 𝒬) × Fin 2, ε ci * eFam α 𝒬 I lam ci.1 a (slicePt d (zz ci.2) x))‖ < η := by
  have key := ext_hq hI α lam mu η hunb (C := α.LowIdx 𝒬 × Fin 2) (fun ji => α.supp ji.1.1 \ {d})
    (fun ji hj => hmax _ ji.1.2 (hj.trans Finset.sdiff_subset))
    (fun ji a x => α.comp ji.1.1 a (slicePt d (zz ji.2) x))
    (fun ji a => isFormOn_slicePt (α.isFormOn ji.1.1 a) d (zz ji.2)) ν hν
    (fun i => ε (Sum.inl i, 0) + ε (Sum.inl i, 1)) (fun ji => ε (Sum.inr ji.1, ji.2))
  have e1 : ∀ a x, (∑ j, ν j * α.combA I (mu j) a x +
      ∑ ci : (Fin m ⊕ α.LowIdx 𝒬) × Fin 2, ε ci * eFam α 𝒬 I lam ci.1 a (slicePt d (zz ci.2) x)) =
      (∑ i, (ε (Sum.inl i, 0) + ε (Sum.inl i, 1)) * α.combA I (lam i) a x +
        ∑ j, ν j * α.combA I (mu j) a x) +
        ∑ ji : α.LowIdx 𝒬 × Fin 2, ε (Sum.inr ji.1, ji.2) * α.comp ji.1.1 a (slicePt d (zz ji.2) x) := by
    intro a x
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [eFam, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two,
      form_slicePt (α.combA_isFormOn I (lam _) a) hd, add_mul, Finset.sum_add_distrib]
    ring
  simp only [e1]
  exact key

end Hq

section PairExtQr

/-- The statement of `Mil26.simextcorsinglevar` for `I = [k]` with the global quasirandomness hypothesis:
verbatim the statement of `simext_cor_singlevar_univ`, which is proved in a separate module;
it is a hypothesis of the results below. -/
def SimExtUnivStmt (k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
    (r r₁ r₂ : ℕ) (VV : MixedLinearMap p G r), VV.IsHomogeneous →
    ∀ (α : Fin r₁ → (∀ i, G i) → ZMod p) (_ : ∀ l, IsFormOn p Finset.univ (α l))
    (β : Fin r₂ → (∀ i, G i) → ZMod p) (_ : ∀ l, IsFormOn p Finset.univ (β l)) (η : ℝ), 0 < η →
    η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ →
    IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) VV →
    ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, α l x = 0}) φ →
    IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
    (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → (∀ l, β l x = 0) → φ x = ψ x) →
    ∃ θ : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet θ ∧
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → θ x = φ x) ∧
      (∀ x ∈ VV.zeroSet, (∀ l, β l x = 0) → θ x = ψ x) ∧
      ∀ θ' : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet θ' →
        (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → θ' x = φ x) →
        (∀ x ∈ VV.zeroSet, (∀ l, β l x = 0) → θ' x = ψ x) → ∀ x ∈ VV.zeroSet, θ' x = θ x

open Classical in
/-- **`linsystextns-induction`, `pair-extension-theta`** ([Mil26] L1085): `simextcorsinglevar` for the variety of a pair
`a = (x, y)`, `α := ρ_x`, `β := ρ_y`. For `I ≠ [k]` the hypothesis used is the pair condition for the directions
`d ∉ I`; for `I = [k]` it is the global quasirandomness. -/
theorem pairExt_of_qr (k : ℕ) (hk : 0 < k) (huniv : SimExtUnivStmt k) :
    ∃ Cs : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (I : Finset (Fin k))
      {A E F : Type} [AddCommGroup A] [Fintype A] [Fintype E] [Fintype F] (t : ℕ)
      (ρ : Fin t → A → (∀ i, G i) → ZMod p), (∀ l a, IsFormOn p I (ρ l a)) →
      ∀ (e : E → A → (∀ i, G i) → ZMod p) (Te : E → Finset (Fin k)) (he : ∀ c a, IsFormOn p (Te c) (e c a))
      (h : F → (∀ i, G i) → ZMod p) (Th : F → Finset (Fin k)) (hh : ∀ f, IsFormOn p (Th f) (h f)),
      (∀ c, (Te c).Nonempty) → (∀ f, (Th f).Nonempty) → ∀ (a : Fin 2 → A) (u : ℝ), 0 < u →
      u ≤ ((p : ℝ) ^ (Cs * (Fintype.card (F ⊕ (Fin 2 × E)) + t + t + 1)))⁻¹ →
      IsQuasirandomMapWrt p u
        (Fin.append (fun l => ρ l (a 0)) (fun l => ρ l (a 1)) : Fin (t + t) → (∀ i, G i) → ZMod p)
        (pairVar e Te he h Th hh a) →
      (∀ d, d ∉ I → ((univ.filter fun zz : G d × G d => ¬ IsQuasirandomMapWrt p u
        (Fin.append (fun l => ρ l (a 0)) (fun l => ρ l (a 1)) : Fin (t + t) → (∀ i, G i) → ZMod p)
        (pairMap (pairVar e Te he h Th hh a) d zz.1 zz.2)).card : ℝ) ≤ u * (Fintype.card (G d) : ℝ) ^ 2) →
      PairExt p {x | (∀ f, h f x = 0) ∧ ∀ j c, e c (a j) x = 0} {x | ∀ l, ρ l (a 0) x = 0}
        {x | ∀ l, ρ l (a 1) x = 0} := by
  obtain ⟨C₁, hC₁⟩ := simext_cor_singlevar k hk
  obtain ⟨C₂, hC₂⟩ := huniv
  refine ⟨C₁ + C₂, ?_⟩
  intro p _ G _ _ _ I A E F _ _ _ _ t ρ hρ e Te he h Th hh hTe hTh a u hu0 hthr hglob hsl H _ _ φ ψ hφ hψ hag
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set VV := pairVar e Te he h Th hh a with hVVd
  have hVV : VV.IsHomogeneous := pairVar_isHomogeneous e Te he h Th hh a hTe hTh
  have hset : VV.zeroSet = {x | (∀ f, h f x = 0) ∧ ∀ j c, e c (a j) x = 0} := by
    ext x
    exact mem_zeroSet_pairVar e Te he h Th hh a x
  rw [← hset] at hφ hψ hag ⊢
  by_cases hIc : Iᶜ.Nonempty
  · have hthr1 : u ≤ ((p : ℝ) ^ (C₁ * (Fintype.card (F ⊕ (Fin 2 × E)) + t + t + 1)))⁻¹ :=
      hthr.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ (by omega))))
    obtain ⟨θ, h1, h2, h3, -⟩ := hC₁ p G H I hIc _ t t VV hVV (fun l => ρ l (a 0)) (fun l => hρ l (a 0))
      (fun l => ρ l (a 1)) (fun l => hρ l (a 1)) u hu0 hthr1 hsl φ ψ hφ hψ
      (fun x hx h1 h2 => hag x hx h1 h2)
    exact ⟨θ, h1, fun x hx hR => h2 x hx hR, fun x hx hR => h3 x hx hR⟩
  · have hI : I = Finset.univ := by
      rw [Finset.not_nonempty_iff_eq_empty] at hIc
      exact (Finset.compl_eq_empty_iff I).1 hIc
    subst hI
    have hthr2 : u ≤ ((p : ℝ) ^ (C₂ * (Fintype.card (F ⊕ (Fin 2 × E)) + t + t + 1)))⁻¹ :=
      hthr.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ (by omega))))
    obtain ⟨θ, h1, h2, h3, -⟩ := hC₂ p G H _ t t VV hVV (fun l => ρ l (a 0)) (fun l => hρ l (a 0))
      (fun l => ρ l (a 1)) (fun l => hρ l (a 1)) u hu0 hthr2 hglob φ ψ hφ hψ
      (fun x hx h1 h2 => hag x hx h1 h2)
    exact ⟨θ, h1, fun x hx hR => h2 x hx hR, fun x hx hR => h3 x hx hR⟩

end PairExtQr

end RestrictedAPInverse.Mil26E
