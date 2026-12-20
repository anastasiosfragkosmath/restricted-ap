module

public import RestrictedKAP.PIT.InterpDefs

@[expose] public noncomputable section

open scoped BigOperators TensorProduct ENNReal

namespace RestrictedKAP.PIT.InterpSteps.EasyA

open RestrictedKAP.PIT RestrictedAPInverse

section Chart

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

section
variable {M : ℕ} (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)

lemma jv_not_mem (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) (J : Finset (Fin d)) {j : Fin d} (hj : j ∉ J) (x : ∀ i, V i) (t : V j) :
    jetVec a lam (fun J' s => c J' s (Function.update x j t)) J (Function.update x j t) =
      jetVec a lam (fun J' s => c J' s x) J x := by
  by_cases hJ : J = ∅
  · simp [jetVec, hJ]
  · have hne : J.Nonempty := Finset.ne_empty_iff_nonempty.mp hJ
    have h1 : ∀ s, c J s (Function.update x j t) = c J s x := fun s =>
      (hc J hne s).1 _ _ (fun i hi => by
        have : i ≠ j := fun h => hj (h ▸ hi)
        simp [Function.update_of_ne this])
    have h2 : ∀ j' ∈ J, Function.update x j t j' = x j' := fun j' hj' => by
      have : j' ≠ j := fun h => hj (h ▸ hj')
      simp [Function.update_of_ne this]
    simp only [jetVec, hJ, ite_false, h1]
    have h3 : ∑ j' ∈ J, Pi.single j' (Function.update x j t j') = ∑ j' ∈ J, Pi.single j' (x j') :=
      Finset.sum_congr rfl fun j' hj' => by rw [h2 j' hj']
    rw [h3]

lemma jv_add (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) (J : Finset (Fin d)) {j : Fin d} (hj : j ∈ J) (x : ∀ i, V i) (t t' : V j) :
    jetVec a lam (fun J' s => c J' s (Function.update x j (t + t'))) J
        (Function.update x j (t + t')) =
      jetVec a lam (fun J' s => c J' s (Function.update x j t)) J (Function.update x j t) +
      jetVec a lam (fun J' s => c J' s (Function.update x j t')) J (Function.update x j t') := by
  have hne : J.Nonempty := ⟨j, hj⟩
  have hJ : J ≠ ∅ := hne.ne_empty
  have h1 : ∀ s, c J s (Function.update x j (t + t')) =
      c J s (Function.update x j t) + c J s (Function.update x j t') := fun s =>
    (hc J hne s).2 j hj x t t'
  simp only [jetVec, hJ, ite_false, h1, add_smul, Finset.sum_add_distrib]
  split_ifs with hcard
  · obtain ⟨j0, rfl⟩ := Finset.card_eq_one.mp hcard
    have : j = j0 := by simpa using hj
    subst this
    simp only [Finset.sum_singleton, Function.update_self]
    rw [show Pi.single j (t + t') = Pi.single j t + Pi.single j t' from Pi.single_add _ _ _]
    abel
  · abel

lemma jv_smul (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) (J : Finset (Fin d)) {j : Fin d} (hj : j ∈ J) (x : ∀ i, V i) (r : ZMod p)
    (t : V j) :
    jetVec a lam (fun J' s => c J' s (Function.update x j (r • t))) J
        (Function.update x j (r • t)) =
      r • jetVec a lam (fun J' s => c J' s (Function.update x j t)) J (Function.update x j t) := by
  have hne : J.Nonempty := ⟨j, hj⟩
  have hJ : J ≠ ∅ := hne.ne_empty
  have h1 : ∀ s, c J s (Function.update x j (r • t)) = r * c J s (Function.update x j t) :=
    fun s => (hc J hne s).map_update_smul hj x r t
  simp only [jetVec, hJ, ite_false, h1, smul_add, Finset.smul_sum, mul_smul]
  split_ifs with hcard
  · obtain ⟨j0, rfl⟩ := Finset.card_eq_one.mp hcard
    have : j = j0 := by simpa using hj
    subst this
    simp only [Finset.sum_singleton, Function.update_self]
    rw [show Pi.single j (r • t) = r • Pi.single j t from (Pi.single_smul j r t)]
  · simp


/-- helper abbreviation -/
def jv (x : ∀ i, V i) (J : Finset (Fin d)) : ∀ i, V i :=
  jetVec a lam (fun J' s => c J' s x) J x

lemma jv_update_eq (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) (β : Fin d → Finset (Fin d)) (hβ : ∀ i i', i ≠ i' → Disjoint (β i) (β i'))
    {j i0 : Fin d} (hi0 : j ∈ β i0) (x : ∀ i, V i) (s : V j) :
    (fun i => jv a lam c (Function.update x j s) (β i) i) =
      Function.update (fun i => jv a lam c x (β i) i) i0 (jv a lam c (Function.update x j s) (β i0) i0) := by
  funext i
  by_cases h : i = i0
  · subst h; simp
  · rw [Function.update_of_ne h]
    have hj : j ∉ β i := fun hji => (Finset.disjoint_left.mp (hβ i i0 h)) hji hi0
    exact congrFun (jv_not_mem a lam c hc (β i) hj x s) i

lemma chartImg_eq (x : ∀ i, V i) :
    chartImg a lam (fun J s => c J s x) x =
      ∑ β ∈ Alloc d Finset.univ Finset.univ,
        PiTensorProduct.tprod (ZMod p) (fun i => jv a lam c x (β i) i) := rfl

/-- The chart is multilinear in the raw inputs. -/
def chartMulti (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) : MultilinearMap (RingHom.id (ZMod p)) V (TensorU p V) where
  toFun x := chartImg a lam (fun J s => c J s x) x
  map_update_add' := by
    intro inst x j t t'
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin d)
    simp only [chartImg_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hβ' := (Finset.mem_filter.mp hβ).2
    have hj : j ∈ Finset.univ.biUnion β := by rw [hβ'.2.2]; exact Finset.mem_univ _
    obtain ⟨i0, -, hi0⟩ := Finset.mem_biUnion.mp hj
    have e := fun s => jv_update_eq a lam c hc β hβ'.2.1 hi0 x s
    rw [e (t + t'), e t, e t']
    have := congrFun (jv_add a lam c hc (β i0) hi0 x t t') i0
    simp only [jv] at this ⊢
    rw [this]
    exact (PiTensorProduct.tprod (ZMod p)).map_update_add _ i0 _ _
  map_update_smul' := by
    intro inst x j r t
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin d)
    simp only [chartImg_eq]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hβ' := (Finset.mem_filter.mp hβ).2
    have hj : j ∈ Finset.univ.biUnion β := by rw [hβ'.2.2]; exact Finset.mem_univ _
    obtain ⟨i0, -, hi0⟩ := Finset.mem_biUnion.mp hj
    have e := fun s => jv_update_eq a lam c hc β hβ'.2.1 hi0 x s
    rw [e (r • t), e t]
    have := congrFun (jv_smul a lam c hc (β i0) hi0 x r t) i0
    simp only [jv] at this ⊢
    rw [this]
    exact (PiTensorProduct.tprod (ZMod p)).map_update_smul _ i0 _ _

end

theorem chart_of_jet_proof {M : ℕ} (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)
    (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) :
    ∃ ψ : TensorU p V →ₗ[ZMod p] TensorU p V, ∀ x : ∀ i, V i,
      ψ (PiTensorProduct.tprod (ZMod p) x) = chartImg a lam (fun J s => c J s x) x :=
  ⟨PiTensorProduct.lift (chartMulti a lam c hc), fun x => by
    rw [PiTensorProduct.lift.tprod]; rfl⟩


end Chart


section Kills

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

lemma mem_alloc {I J : Finset (Fin d)} {β : Fin d → Finset (Fin d)} :
    β ∈ Alloc d I J ↔ (∀ i, i ∉ I → β i = ∅) ∧ (∀ i i', i ≠ i' → Disjoint (β i) (β i')) ∧
      Finset.univ.biUnion β = J := by
  simp [Alloc]

/-- merging two allocations -/
def mergeA (I : Finset (Fin d)) (β1 β2 : Fin d → Finset (Fin d)) : Fin d → Finset (Fin d) :=
  fun i => if i ∈ I then β1 i else β2 i

lemma sum_alloc_split {R : Type*} [AddCommMonoid R] (I : Finset (Fin d))
    (F : (Fin d → Finset (Fin d)) → R) :
    ∑ β ∈ Alloc d Finset.univ Finset.univ, F β =
      ∑ J : Finset (Fin d), ∑ q ∈ Alloc d I J ×ˢ Alloc d Iᶜ Jᶜ, F (mergeA I q.1 q.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun β => I.biUnion β) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun J _ => ?_
  refine Finset.sum_nbij' (fun β => ((fun i => if i ∈ I then β i else ∅),
      (fun i => if i ∈ I then ∅ else β i))) (fun q => mergeA I q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    obtain ⟨hβA, hβJ⟩ := Finset.mem_filter.mp hβ
    obtain ⟨-, hdis, hU⟩ := mem_alloc.mp hβA
    simp only [Finset.mem_product, mem_alloc]
    refine ⟨⟨fun i hi => by simp [hi], fun i i' hne => ?_, ?_⟩, ⟨fun i hi => ?_, fun i i' hne => ?_, ?_⟩⟩
    · by_cases h1 : i ∈ I <;> by_cases h2 : i' ∈ I <;> simp [h1, h2, hdis i i' hne]
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      rw [← hβJ, Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : i ∈ I
        · simp only [h, ite_true] at hi; exact ⟨i, h, hi⟩
        · simp [h] at hi
      · rintro ⟨i, hi, hx⟩; exact ⟨i, by simp [hi, hx]⟩
    · simp at hi; simp [hi]
    · by_cases h1 : i ∈ I <;> by_cases h2 : i' ∈ I <;> simp [h1, h2, hdis i i' hne]
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_compl]
      rw [← hβJ]
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : i ∈ I
        · simp [h] at hi
        · simp only [h, ite_false] at hi
          rintro ⟨i', hi', hx⟩
          have hne : i ≠ i' := fun e => h (e ▸ hi')
          exact Finset.disjoint_left.mp (hdis i i' hne) hi hx
      · intro hx
        have : x ∈ Finset.univ.biUnion β := by rw [hU]; exact Finset.mem_univ _
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
        by_cases h : i ∈ I
        · exact absurd ⟨i, h, hi⟩ hx
        · exact ⟨i, by simp [h, hi]⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    obtain ⟨hz1, hd1, hU1⟩ := mem_alloc.mp h1
    obtain ⟨hz2, hd2, hU2⟩ := mem_alloc.mp h2
    have hsub1 : ∀ i x, x ∈ q.1 i → x ∈ J := fun i x hx => by
      rw [← hU1]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    have hsub2 : ∀ i x, x ∈ q.2 i → x ∉ J := fun i x hx => by
      have : x ∈ Jᶜ := by rw [← hU2]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      simpa using this
    refine Finset.mem_filter.mpr ⟨mem_alloc.mpr ⟨fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩, ?_⟩
    · intro i i' hne
      simp only [mergeA]
      by_cases h1 : i ∈ I <;> by_cases h2 : i' ∈ I <;> simp only [h1, h2, ite_true, ite_false]
      · exact hd1 i i' hne
      · exact Finset.disjoint_left.mpr fun x hx hx' => hsub2 i' x hx' (hsub1 i x hx)
      · exact Finset.disjoint_left.mpr fun x hx hx' => hsub2 i x hx (hsub1 i' x hx')
      · exact hd2 i i' hne
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_cases hx : x ∈ J
      · have : x ∈ Finset.univ.biUnion q.1 := by rw [hU1]; exact hx
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
        have hI : i ∈ I := by
          by_contra h; rw [hz1 i h] at hi; simp at hi
        exact ⟨i, by simp [mergeA, hI, hi]⟩
      · have : x ∈ Finset.univ.biUnion q.2 := by rw [hU2]; simpa using hx
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
        have hI : i ∉ I := by
          intro h; rw [hz2 i (by simpa using h)] at hi; simp at hi
        exact ⟨i, by simp [mergeA, hI, hi]⟩
    · ext x
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hi, hx⟩
        simp only [mergeA, hi, ite_true] at hx
        exact hsub1 i x hx
      · intro hx
        have : x ∈ Finset.univ.biUnion q.1 := by rw [hU1]; exact hx
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
        have hI : i ∈ I := by
          by_contra h; rw [hz1 i h] at hi; simp at hi
        exact ⟨i, hI, by simp [mergeA, hI, hi]⟩
  · intro β hβ
    funext i
    by_cases h : i ∈ I <;> simp [mergeA, h]
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    obtain ⟨hz1, -, -⟩ := mem_alloc.mp h1
    obtain ⟨hz2, -, -⟩ := mem_alloc.mp h2
    refine Prod.ext ?_ ?_
    · funext i
      by_cases h : i ∈ I
      · simp [mergeA, h]
      · simp [mergeA, h, hz1 i h]
    · funext i
      by_cases h : i ∈ I
      · simp [mergeA, h, hz2 i (by simpa using h)]
      · simp [mergeA, h]
  · intro β hβ
    congr 1
    funext i
    by_cases h : i ∈ I <;> simp [mergeA, h]

theorem kills_of_jet_proof {M : ℕ} (L : FormList p V) (a : ∀ i, V i)
    (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p) (hjet : JetEq L a lam c)
    (ψ : TensorU p V →ₗ[ZMod p] TensorU p V)
    (hψ : ∀ x : ∀ i, V i,
      ψ (PiTensorProduct.tprod (ZMod p) x) = chartImg a lam (fun J s => c J s x) x) :
    KillsEquations L ψ := by
  intro k ℓ Mm hMm u
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, hψ x, chartImg, map_sum]
    have key : ∑ β ∈ Alloc d Finset.univ Finset.univ,
        (PiTensorProduct.lift Mm) (PiTensorProduct.tprod (ZMod p)
          (fun i => jetVec a lam (fun J s => c J s x) (β i) x i)) = 0 := by
      simp only [PiTensorProduct.lift.tprod]
      rw [sum_alloc_split (L.supp k)]
      refine Finset.sum_eq_zero fun J _ => ?_
      have h1 : ∀ q ∈ Alloc d (L.supp k) J ×ˢ Alloc d (L.supp k)ᶜ Jᶜ,
          Mm (fun i => jetVec a lam (fun J s => c J s x) (mergeA (L.supp k) q.1 q.2 i) x i) =
          L.form k (fun i => jetVec a lam (fun J s => c J s x) (q.1 i) x i) *
            ∏ i ∈ (L.supp k)ᶜ, ℓ i (jetVec a lam (fun J s => c J s x) (q.2 i) x i) := by
        intro q _
        rw [hMm]
        congr 1
        · refine (L.isForm k).1 _ _ fun i hi => ?_
          simp [mergeA, hi]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have : i ∉ L.supp k := by simpa using hi
          simp [mergeA, this]
      rw [Finset.sum_congr rfl h1, Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hjet k J x, zero_mul]
    rw [key, smul_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]


end Kills

section Anchors

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

lemma agree_off_update {a b : ∀ i, V i} {i : Fin d} (h : ∀ j, j ≠ i → a j = b j) :
    Function.update a i (b i) = b := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, h j hj]

lemma form_sub_mem {I : Finset (Fin d)} {f : (∀ i, V i) → ZMod p} (hf : IsFormOn p I f)
    {i : Fin d} (hi : i ∈ I) (a b : ∀ i, V i) (h : ∀ j, j ≠ i → a j = b j) :
    f (Function.update a i (a i - b i)) = f a - f b := by
  have h1 : f a = f (Function.update a i (a i - b i)) + f b := by
    have := hf.2 i hi a (a i - b i) (b i)
    rw [sub_add_cancel, Function.update_eq_self, agree_off_update h] at this
    exact this
  rw [h1]; ring

lemma form_sub_not_mem {I : Finset (Fin d)} {f : (∀ i, V i) → ZMod p} (hf : IsFormOn p I f)
    {i : Fin d} (hi : i ∉ I) (a : ∀ i, V i) (t : V i) :
    f (Function.update a i t) = f a :=
  hf.1 _ _ fun j hj => by
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [Function.update_of_ne this]

open Classical in
lemma fibre_card (i : Fin d) (T : Finset (∀ i, V i))
    (hagree : ∀ a ∈ T, ∀ b ∈ T, ∀ j, j ≠ i → a j = b j)
    (hT : ∀ a ∈ T, ∀ b ∈ T, Function.update a i (a i - b i) ∈ T)
    {I : Finset (Fin d)} {f : (∀ i, V i) → ZMod p} (hf : IsFormOn p I f) (hi : i ∈ I) :
    T.card ≤ p * (T.filter fun a => f a = 0).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc ∑ c : ZMod p, (T.filter fun a => f a = c).card
      ≤ ∑ c : ZMod p, (T.filter fun a => f a = 0).card := by
        refine Finset.sum_le_sum fun c _ => ?_
        rcases (T.filter fun a => f a = c).eq_empty_or_nonempty with h | ⟨b, hb⟩
        · rw [h]; simp
        · obtain ⟨hbT, hbc⟩ := Finset.mem_filter.mp hb
          refine Finset.card_le_card_of_injOn (fun a => Function.update a i (a i - b i)) ?_ ?_
          · intro a ha
            obtain ⟨haT, hac⟩ := Finset.mem_filter.mp ha
            refine Finset.mem_filter.mpr ⟨hT a haT b hbT, ?_⟩
            rw [form_sub_mem hf hi a b (hagree a haT b hbT), hac, hbc, sub_self]
          · intro a1 ha1 a2 ha2 h12
            obtain ⟨h1T, -⟩ := Finset.mem_filter.mp ha1
            obtain ⟨h2T, -⟩ := Finset.mem_filter.mp ha2
            funext j
            by_cases hj : j = i
            · subst hj
              have := congrFun h12 j
              simpa using this
            · exact hagree a1 h1T a2 h2T j hj
    _ = p * (T.filter fun a => f a = 0).card := by simp [ZMod.card]

open Classical in
lemma step_card (i : Fin d) (S : Finset (∀ i, V i))
    (hS : ∀ a ∈ S, ∀ b ∈ S, (∀ j, j ≠ i → a j = b j) → Function.update a i (a i - b i) ∈ S)
    {I : Finset (Fin d)} {f : (∀ i, V i) → ZMod p} (hf : IsFormOn p I f) (hi : i ∈ I) :
    S.card ≤ p * (S.filter fun a => f a = 0).card := by
  set π : (∀ i, V i) → (∀ i, V i) := fun a => Function.update a i 0 with hπ
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := S.image π)
      (fun x hx => Finset.mem_image_of_mem _ hx),
    Finset.card_eq_sum_card_fiberwise (f := π) (s := S.filter fun a => f a = 0) (t := S.image π)
      (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hπj : ∀ a j, j ≠ i → π a j = a j := fun a j hj => by simp [hπ, Function.update_of_ne hj]
  have := fibre_card i (S.filter fun a => π a = y) (I := I) (f := f)
    (fun a ha b hb j hj => by
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      rw [← hπj a j hj, ← hπj b j hj, h1, h2])
    (fun a ha b hb => by
      obtain ⟨haS, ha'⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS, hb'⟩ := Finset.mem_filter.mp hb
      have hab : ∀ j, j ≠ i → a j = b j := fun j hj => by
        rw [← hπj a j hj, ← hπj b j hj, ha', hb']
      refine Finset.mem_filter.mpr ⟨hS a haS b hbS hab, ?_⟩
      simp only [hπ, Function.update_idem]
      exact ha') hf hi
  rw [Finset.filter_comm] at this
  exact this

lemma step_closed {i : Fin d} {I : Finset (Fin d)} {g : (∀ i, V i) → ZMod p} (hg : IsFormOn p I g)
    (a b : ∀ i, V i) (h : ∀ j, j ≠ i → a j = b j) (ha : g a = 0) (hb : g b = 0) :
    g (Function.update a i (a i - b i)) = 0 := by
  by_cases hi : i ∈ I
  · rw [form_sub_mem hg hi a b h, ha, hb, sub_self]
  · rw [form_sub_not_mem hg hi, ha]

open Classical in
theorem anchors_density_proof [∀ i, Fintype (V i)] (L : FormList p V) :
    ((p : ℝ) ^ L.m)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ ((zeroSet L).card : ℝ) := by
  let Z : ℕ → Finset (∀ i, V i) := fun n =>
    Finset.univ.filter fun a => ∀ k : Fin L.m, k.val < n → L.form k a = 0
  have hZ : ∀ n, n ≤ L.m → Fintype.card (∀ i, V i) ≤ p ^ n * (Z n).card := by
    intro n
    induction n with
    | zero =>
      intro _
      have : Z 0 = Finset.univ := by
        ext a; simp [Z]
      simp [this]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      let k0 : Fin L.m := ⟨n, by omega⟩
      obtain ⟨i, hi⟩ := L.supp_nonempty k0
      have hstep := step_card i (Z n) (I := L.supp k0) (f := L.form k0) ?_ (L.isForm k0) hi
      · have hZn : (Z n).filter (fun a => L.form k0 a = 0) = Z (n + 1) := by
          ext a
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩ k hk
            by_cases hkn : k.val < n
            · exact h1 k hkn
            · have : k = k0 := Fin.ext (by simp [k0]; omega)
              rw [this]; exact h2
          · intro h
            exact ⟨fun k hk => h k (by omega), h k0 (by simp [k0])⟩
        rw [hZn] at hstep
        calc Fintype.card (∀ i, V i) ≤ p ^ n * (Z n).card := ih'
          _ ≤ p ^ n * (p * (Z (n + 1)).card) := Nat.mul_le_mul_left _ hstep
          _ = p ^ (n + 1) * (Z (n + 1)).card := by ring
      · intro a ha b hb hab
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        exact fun k hk => step_closed (L.isForm k) a b hab (ha k hk) (hb k hk)
  have hZm : Z L.m = zeroSet L := by
    ext a
    simp [Z, zeroSet]
  have h := hZ L.m le_rfl
  rw [hZm] at h
  have hp : (0 : ℝ) < (p : ℝ) ^ L.m := by
    have := (Fact.out : p.Prime).pos
    positivity
  have h' : (Fintype.card (∀ i, V i) : ℝ) ≤ (p : ℝ) ^ L.m * ((zeroSet L).card : ℝ) := by
    exact_mod_cast h
  rw [inv_mul_le_iff₀ hp]
  exact h'


end Anchors

section Span

variable {p : ℕ} [Fact p.Prime]

open Classical in
lemma card_ker_dual {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (f : W →ₗ[ZMod p] ZMod p) (hf : f ≠ 0) :
    (Finset.univ.filter fun w => f w = 0).card * p = Fintype.card W := by
  have hsurj : Function.Surjective f := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra h; push Not at h; exact hf (LinearMap.ext h)
    intro z
    refine ⟨(z / f v) • v, ?_⟩
    simp [map_smul, hv]
  have := AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom) hsurj
  rw [Nat.card_zmod] at this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  rw [← this, Fintype.card_subtype] at *
  simp

open Classical in
lemma card_fiber {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (j0 : ι) (B : Finset α) :
    (Finset.univ.filter fun lam : ι → α => lam j0 ∈ B).card * Fintype.card α =
      B.card * Fintype.card (ι → α) := by
  let e := Equiv.funSplitAt j0 α
  have h1 : (Finset.univ.filter fun lam : ι → α => lam j0 ∈ B).card =
      (B ×ˢ (Finset.univ : Finset ({ j // j ≠ j0 } → α))).card := by
    refine Finset.card_nbij' (fun lam => e lam) (fun q => e.symm q) ?_ ?_ ?_ ?_
    · intro lam hlam
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt] at hlam ⊢
      exact hlam
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hq
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hq]
    · intro lam _; exact e.symm_apply_apply lam
    · intro q _; exact e.apply_symm_apply q
  have h2 : Fintype.card (ι → α) = Fintype.card α * Fintype.card ({ j // j ≠ j0 } → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [h1, Finset.card_product, h2]
  simp only [Finset.card_univ]
  ring

open Classical in
lemma bad_one_card {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (K : Submodule (ZMod p) W) (b M : ℕ) (hK : Module.finrank (ZMod p) (W ⧸ K) ≤ b)
    {ι : Type} [Fintype ι] [DecidableEq ι] (j0 : ι) :
    (Finset.univ.filter fun lam : ι → Fin M → W =>
        ¬ (Submodule.span (ZMod p) (Set.range (lam j0)) ⊔ K = ⊤)).card * p ^ M ≤
      p ^ b * Fintype.card (ι → Fin M → W) := by
  haveI : Module.Finite (ZMod p) W := Module.Finite.of_finite
  haveI : Finite (Module.Dual (ZMod p) W) := Module.finite_of_finite (ZMod p)
  haveI : Fintype K.dualAnnihilator := Fintype.ofFinite _
  set N := Fintype.card (ι → Fin M → W) with hN
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let Dn : Finset K.dualAnnihilator := Finset.univ.filter fun f => f ≠ 0
  let A : K.dualAnnihilator → Finset (ι → Fin M → W) := fun f =>
    Finset.univ.filter fun lam => ∀ s, (f : Module.Dual (ZMod p) W) (lam j0 s) = 0
  have hsub : (Finset.univ.filter fun lam : ι → Fin M → W =>
        ¬ (Submodule.span (ZMod p) (Set.range (lam j0)) ⊔ K = ⊤)) ⊆ Dn.biUnion A := by
    intro lam hlam
    have hne := (Finset.mem_filter.mp hlam).2
    have hlt : Submodule.span (ZMod p) (Set.range (lam j0)) ⊔ K < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hfK : f ∈ K.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      exact LinearMap.mem_ker.mp (hfle (Submodule.mem_sup_right hw))
    refine Finset.mem_biUnion.mpr ⟨⟨f, hfK⟩, ?_, ?_⟩
    · simp [Dn, hf0]
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
      exact LinearMap.mem_ker.mp (hfle (Submodule.mem_sup_left (Submodule.subset_span ⟨s, rfl⟩)))
  have hA : ∀ f ∈ Dn, (A f).card * p ^ M = N := by
    intro f hf
    have hf0 : (f : Module.Dual (ZMod p) W) ≠ 0 := by
      have := (Finset.mem_filter.mp hf).2
      exact fun h => this (Subtype.ext h)
    set B : Finset (Fin M → W) := Finset.univ.filter fun v => ∀ s, (f : Module.Dual (ZMod p) W) (v s) = 0
      with hB
    have hAB : A f = Finset.univ.filter fun lam : ι → Fin M → W => lam j0 ∈ B := by
      ext lam; simp [A, hB]
    have hBc : B.card = (Finset.univ.filter fun w : W => (f : Module.Dual (ZMod p) W) w = 0).card ^ M := by
      have : B = Fintype.piFinset (fun _ : Fin M => Finset.univ.filter fun w : W =>
          (f : Module.Dual (ZMod p) W) w = 0) := by
        ext v; simp [hB]
      rw [this, Fintype.card_piFinset]; simp
    have hk := card_ker_dual (f : Module.Dual (ZMod p) W) hf0
    have hfib : (A f).card * Fintype.card (Fin M → W) = B.card * N := by
      rw [hAB]; convert card_fiber j0 B
    have hα : Fintype.card (Fin M → W) = Fintype.card W ^ M := by simp
    have hαpos : 0 < Fintype.card (Fin M → W) := Fintype.card_pos
    have h3 : B.card * p ^ M = Fintype.card (Fin M → W) := by
      rw [hBc, hα, ← hk, ← mul_pow]
    have : (A f).card * p ^ M * Fintype.card (Fin M → W) = N * Fintype.card (Fin M → W) := by
      calc (A f).card * p ^ M * Fintype.card (Fin M → W)
          = ((A f).card * Fintype.card (Fin M → W)) * p ^ M := by ring
        _ = (B.card * N) * p ^ M := by rw [hfib]
        _ = (B.card * p ^ M) * N := by ring
        _ = N * Fintype.card (Fin M → W) := by rw [h3]; ring
    exact Nat.eq_of_mul_eq_mul_right hαpos this
  have hDn : Dn.card ≤ p ^ b := by
    calc Dn.card ≤ Fintype.card K.dualAnnihilator := Finset.card_le_univ _
      _ = Nat.card K.dualAnnihilator := (Nat.card_eq_fintype_card).symm
      _ = Nat.card (W ⧸ K) := (Nat.card_congr (Subspace.quotEquivAnnihilator K).toEquiv).symm
      _ = p ^ Module.finrank (ZMod p) (W ⧸ K) := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      _ ≤ p ^ b := Nat.pow_le_pow_right hp hK
  calc (Finset.univ.filter fun lam : ι → Fin M → W =>
        ¬ (Submodule.span (ZMod p) (Set.range (lam j0)) ⊔ K = ⊤)).card * p ^ M
      ≤ (Dn.biUnion A).card * p ^ M := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ f ∈ Dn, (A f).card) * p ^ M := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ f ∈ Dn, (A f).card * p ^ M := Finset.sum_mul _ _ _
    _ = ∑ f ∈ Dn, N := Finset.sum_congr rfl hA
    _ = Dn.card * N := by simp
    _ ≤ p ^ b * N := Nat.mul_le_mul_right _ hDn

theorem span_prob_proof (d b M : ℕ) (hM : b + d + 3 ≤ M) {W : Type} [AddCommGroup W]
    [Module (ZMod p) W] [Fintype W] (K : Finset (Fin d) → Submodule (ZMod p) W)
    (hK : ∀ J, Module.finrank (ZMod p) (W ⧸ K J) ≤ b) :
    (Fintype.card (Finset (Fin d) → Fin M → W) : ℝ) ≤
      2 * ((Finset.univ.filter fun lam : Finset (Fin d) → Fin M → W =>
        ∀ J : Finset (Fin d), J.Nonempty →
          Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K J = ⊤).card : ℝ) := by
  classical
  set N := Fintype.card (Finset (Fin d) → Fin M → W) with hN
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hppos : 0 < p ^ M := pow_pos (by omega) _
  let badJ : Finset (Fin d) → Finset (Finset (Fin d) → Fin M → W) := fun J =>
    Finset.univ.filter fun lam => ¬ (Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K J = ⊤)
  let Bad := Finset.univ.filter fun lam : Finset (Fin d) → Fin M → W =>
    ¬ ∀ J : Finset (Fin d), J.Nonempty →
          Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K J = ⊤
  have hsub : Bad ⊆ (Finset.univ.filter fun J : Finset (Fin d) => J.Nonempty).biUnion badJ := by
    intro lam hlam
    have := (Finset.mem_filter.mp hlam).2
    push Not at this
    obtain ⟨J, hJ, hne⟩ := this
    exact Finset.mem_biUnion.mpr ⟨J, by simpa using hJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  have h1 : Bad.card * p ^ M ≤ 2 ^ d * p ^ b * N := by
    calc Bad.card * p ^ M
        ≤ (∑ J ∈ Finset.univ.filter fun J : Finset (Fin d) => J.Nonempty, (badJ J).card) * p ^ M :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ J ∈ Finset.univ.filter fun J : Finset (Fin d) => J.Nonempty, (badJ J).card * p ^ M :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ J ∈ Finset.univ.filter fun J : Finset (Fin d) => J.Nonempty, p ^ b * N :=
          Finset.sum_le_sum fun J _ => bad_one_card (K J) b M (hK J) J
      _ = (Finset.univ.filter fun J : Finset (Fin d) => J.Nonempty).card * (p ^ b * N) := by simp
      _ ≤ 2 ^ d * (p ^ b * N) := by
          refine Nat.mul_le_mul_right _ ?_
          calc _ ≤ Fintype.card (Finset (Fin d)) := Finset.card_le_univ _
            _ = 2 ^ d := by simp [Fintype.card_finset]
      _ = 2 ^ d * p ^ b * N := by ring
  have h2 : 2 * (2 ^ d * p ^ b) ≤ p ^ M := by
    have : 2 ^ (d + 1) ≤ p ^ (d + 1) := Nat.pow_le_pow_left hp _
    calc 2 * (2 ^ d * p ^ b) = 2 ^ (d + 1) * p ^ b := by ring
      _ ≤ p ^ (d + 1) * p ^ b := Nat.mul_le_mul_right _ this
      _ = p ^ (d + 1 + b) := by ring
      _ ≤ p ^ M := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 * Bad.card ≤ N := by
    refine Nat.le_of_mul_le_mul_right ?_ hppos
    calc 2 * Bad.card * p ^ M = 2 * (Bad.card * p ^ M) := by ring
      _ ≤ 2 * (2 ^ d * p ^ b * N) := Nat.mul_le_mul_left _ h1
      _ = (2 * (2 ^ d * p ^ b)) * N := by ring
      _ ≤ p ^ M * N := Nat.mul_le_mul_right _ h2
      _ = N * p ^ M := by ring
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin d) → Fin M → W)))
    (fun lam : Finset (Fin d) → Fin M → W => ∀ J : Finset (Fin d), J.Nonempty →
          Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K J = ⊤)
  rw [Finset.card_univ] at h4
  have h5 : (N : ℝ) ≤ 2 * (((Finset.univ.filter fun lam : Finset (Fin d) → Fin M → W =>
        ∀ J : Finset (Fin d), J.Nonempty →
          Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K J = ⊤).card : ℕ) : ℝ) := by
    have : N ≤ 2 * (Finset.univ.filter fun lam : Finset (Fin d) → Fin M → W =>
        ∀ J : Finset (Fin d), J.Nonempty →
          Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K J = ⊤).card := by
      have : Bad.card = (Finset.univ.filter fun lam : Finset (Fin d) → Fin M → W =>
        ¬ ∀ J : Finset (Fin d), J.Nonempty →
          Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K J = ⊤).card := rfl
      omega
    exact_mod_cast this
  exact h5


end Span

end RestrictedKAP.PIT.InterpSteps.EasyA
