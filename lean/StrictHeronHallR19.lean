import StrictHeronHallR18
open scoped BigOperators Matrix
namespace StrictHeronHall
noncomputable section
open MvPolynomial

variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V)) (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K) (l : S → HP (Finset V))

theorem two_labeled_positions_unique {I J : Type*} (P : Finset I) (lab : I → J)
    (hP : P.card = 2) {x z : I} (hx : x ∈ P) (hz : z ∈ P)
    (hd : lab x ≠ lab z) : ∀ w ∈ P, lab w = lab x → w = x := by
  classical
  have hd' : x ≠ z := fun h => hd (congrArg lab h)
  have he : ({x,z} : Finset I) = P := Finset.eq_of_subset_of_card_le
    (by intro w hw; simp only [Finset.mem_insert,Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
    (by simp [hP,hd'])
  intro w hw hlab
  rw [← he] at hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with h | rfl
  · exact h
  · exact False.elim (hd hlab.symm)

abbrev CircleBlockRoot := ↥(cleanSaturatedRoots m y (allTripleRoots m y))

include C in
/-- The incoming witness uses only one edge of the chosen two-vertex
component. The other edge occurs in exactly one real face among all the
witness blocks, and is itself on the outgoing boundary. -/
theorem two_vertex_circle_has_unique_witness_variable (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (hdeg : ∀ (q : RetainedActiveComponents m y) (a : ActiveComponentVertices m y q.val.val),
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    {k : ℕ} (circle : ActualDeficitCircle m y A l k)
    (r : Fin k → CircleBlockRoot m y)
    (hr : ∀ i, (circle.arrow i).row = Sum.inr (r i))
    (i : Fin k)
    (hi : Nat.card (ActiveComponentVertices m y (circle.nodes i).val.val) = 2) :
    ∃ (b : S) (f : S),
      InActiveComponent m y (circle.nodes i).val.val b ∧
      (⟨f,b⟩ : Sigma (fun _ : S => S)) ∈ blockBoundaryPositions m y (r i).val ∧
      ∀ j g, g ∈ tripleBlock m y (r j).val → m b ∈ faceEdges g.val → j = i ∧ g = f := by
  classical
  let q := circle.nodes i
  let prev := (finRotate k).symm i
  have hp : finRotate k prev = i := (finRotate k).apply_symm_apply i
  have htip : (circle.arrow prev).target = q.val := by
    rw [circle.successor, hp]
  let P := positionsInComponent m y q.val.val (circle.arrow prev).row
  have hP : P.card = 1 := by
    have hh := (deficit_positions_partition m y C A l _ (circle.arrow prev)).2.1
    rw [htip] at hh
    exact hh
  obtain ⟨zin, hzin⟩ := Finset.card_eq_one.mp hP
  obtain ⟨u,v,huv,_⟩ := Nat.card_eq_two_iff.mp hi
  have hab : ∃ a b : ActiveComponentVertices m y q.val.val, a.val ≠ b.val ∧ b.val ≠ zin.snd := by
    by_cases hv : v.val = zin.snd
    · exact ⟨v,u,(fun h => huv (Subtype.ext h.symm)),fun h => huv (Subtype.ext (h.trans hv.symm))⟩
    · exact ⟨u,v,(fun h => huv (Subtype.ext h)),hv⟩
  obtain ⟨a,b,hab,hbin⟩ := hab
  have hits (c : ActiveComponentVertices m y q.val.val) :=
    two_vertex_deficit_double_hits_both_edges m y C A l hA hprim hl hln q
      (hdeg q) (circle.unpaid i) (circle.arrow i) hi c
  obtain ⟨zb,hzb,hzbe⟩ := hits b
  obtain ⟨za,hza,hzae⟩ := hits a
  have hu := two_labeled_positions_unique _ (fun z : Sigma (fun _ : S => S) => z.snd)
    (circle.arrow i).exactly_two hzb hza (fun h => hab (hzae.symm.trans (h.symm.trans hzbe)))
  have hzbP := ((mem_positionsInComponent m y _ _ _).mp hzb).1
  rw [hr i] at hzbP
  have hzB : (⟨zb.fst,b.val⟩ : Sigma (fun _ : S => S)) ∈ blockBoundaryPositions m y (r i).val := by
    obtain ⟨g,e⟩ := zb
    change e = b.val at hzbe
    subst e
    exact hzbP
  refine ⟨b.val,zb.fst,b.property,hzB,?_⟩
  intro j g hg hmg
  have hnint : b.val ∉ tripleBlockEdges m y (r j).val :=
    fun h => q.property b.val b.property ((mem_tripleBlockEdges m y _ _).mp h).1
  have hzj : (⟨g,b.val⟩ : Sigma (fun _ : S => S)) ∈
      compressedPositions m y (allTripleRoots m y) (circle.arrow j).row := by
    rw [hr j]
    exact (mem_blockBoundaryPositions m y _ g b.val).mpr ⟨hg,hmg,hnint⟩
  have hdiv := (deficit_positions_partition m y C A l _ (circle.arrow j)).2.2
  rw [hdiv,Finset.mem_union] at hzj
  rcases hzj with hzj | hzj
  · have hact := ((mem_positionsInComponent m y _ _ _).mp hzj).2
    have he : j = i := circle.simple (Subtype.ext (Subtype.ext (hact.2.symm.trans b.property.2)))
    subst j
    exact ⟨rfl,congrArg Sigma.fst (hu _ hzj hzbe.symm)⟩
  · have hact := ((mem_positionsInComponent m y _ _ _).mp hzj).2
    rw [circle.successor] at hact
    have he : finRotate k j = i :=
      circle.simple (Subtype.ext (Subtype.ext (hact.2.symm.trans b.property.2)))
    have hje : j = prev := (finRotate k).injective (he.trans hp.symm)
    subst j
    have hm : (⟨g,b.val⟩ : Sigma (fun _ : S => S)) ∈ P := by
      change _ ∈ positionsInComponent m y q.val.val (circle.arrow prev).row
      exact (mem_positionsInComponent m y _ _ _).mpr
        ⟨((mem_positionsInComponent m y _ _ _).mp hzj).1,b.property⟩
    rw [hzin] at hm
    exact False.elim (hbin (congrArg Sigma.snd (Finset.mem_singleton.mp hm)))

section AlgebraicCircle
variable {E I : Type*} [Fintype I]

theorem balanced_cycle_product (next : I ≃ I)
    (A : HP E →+* K) (hA : Function.Injective A)
    (F G : I → HP E) (u : I → K) (hu : ∀ i, u i ≠ 0)
    (h : ∀ i, A (F i) * u i + A (G i) * u (next i) = 0) :
    (∏ i, F i) = ∏ i, -G i := by
  apply hA
  simp only [map_prod,map_neg]
  have he : (∏ i, A (F i) * u i) = ∏ i, -A (G i) * u (next i) := by
    apply Finset.prod_congr rfl
    intro i _
    simpa only [neg_mul] using add_eq_zero_iff_eq_neg.mp (h i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Equiv.prod_comp next u] at he
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hu i)) he

omit [Fintype I] in
theorem stationary_partial_product (a : E) (T : Finset I) (F : I → HP E)
    (h : ∀ i ∈ T, pderiv a (F i) = 0) :
    pderiv a (∏ i ∈ T, F i) = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, pderiv_mul, h j (Finset.mem_insert_self _ _),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),zero_mul,mul_zero,add_zero]

/-- Differentiate the cyclic product twice in a single actual variable.
There is no degree comparison after specialization. -/
theorem cycle_product_second_partial_contradiction (a : E) (i₀ : I)
    (F G : I → HP E)
    (hF : ∀ i, F i ≠ 0)
    (hF' : ∀ i ≠ i₀, pderiv a (F i) = 0)
    (hG' : ∀ i ≠ i₀, pderiv a (G i) = 0)
    (hF₂ : pderiv a (pderiv a (F i₀)) ≠ 0)
    (hG₂ : pderiv a (pderiv a (G i₀)) = 0)
    (h : (∏ i, F i) = ∏ i, -G i) : False := by
  classical
  let T : Finset I := Finset.univ.erase i₀
  have hF0 := stationary_partial_product a T F (fun j hj => hF' j (Finset.mem_erase.mp hj).1)
  have hG0 := stationary_partial_product a T (fun j => -G j)
    (fun j hj => by rw [map_neg,hG' j (Finset.mem_erase.mp hj).1,neg_zero])
  have heF := Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i₀)
  have heG := Finset.mul_prod_erase Finset.univ (fun j => -G j) (Finset.mem_univ i₀)
  rw [← heF, ← heG] at h
  have hh := congrArg (fun z => pderiv a (pderiv a z)) h
  change pderiv a (pderiv a (F i₀ * ∏ j ∈ T, F j)) =
    pderiv a (pderiv a (-G i₀ * ∏ j ∈ T, -G j)) at hh
  simp only [pderiv_mul,hF0,hG0,mul_zero,add_zero,map_neg,hG₂,neg_zero,zero_mul] at hh
  exact (mul_ne_zero hF₂ (Finset.prod_ne_zero_iff.mpr (fun j _ => hF j))) hh

end AlgebraicCircle

theorem local_cofactor_weight_proportional (r f : S) (hf : f ∈ tripleBlock m y r)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r))
    (hl : (HeronM m).transpose.mulVec l = 0) (g : S) (hg : g ∈ tripleBlock m y r) :
    l f * localCofactorWeight m y r f eq g = (blockSquareDelete m y r f eq).det * l g := by
  classical
  by_cases hgf : g = f
  · subst g; rw [localCofactorWeight_at_deleted,mul_comm]
  let B := tripleBlock m y r
  let M := blockSquareDelete m y r f eq
  let row (j : ↥(B.erase f)) := HeronM m f (eq j).val
  let ell (j : ↥(B.erase f)) := l j.val
  have hsum (j : ↥(B.erase f)) : ∑ u ∈ B, l u * HeronM m u (eq j).val = 0 := by
    have h0 := congrFun hl (eq j).val
    change (∑ u : S, HeronM m u (eq j).val * l u) = 0 at h0
    have he : (∑ u ∈ B, l u * HeronM m u (eq j).val) =
        ∑ u : S, l u * HeronM m u (eq j).val := by
      apply Finset.sum_subset (Finset.subset_univ B)
      intro u _ hu
      have hn : m (eq j).val ∉ faceEdges u.val := fun hm =>
        hu (tripleBlockEdges_all_faces m y (eq j).property hm)
      simp [HeronM,jacobian,entry,hn]
    rw [he]
    simpa only [mul_comm] using h0
  have hv : ell ᵥ* M + (l f) • row = 0 := by
    funext j
    have hh := Finset.sum_erase_add B (fun u => l u * HeronM m u (eq j).val) hf
    rw [hsum j] at hh
    change (∑ u ∈ B.erase f, l u * HeronM m u (eq j).val) + l f * row j = 0 at hh
    rw [← Finset.sum_coe_sort (B.erase f) (fun u => l u * HeronM m u (eq j).val)] at hh
    exact hh
  have hw := congrArg (fun u => u ᵥ* M.adjugate) hv
  rw [Matrix.add_vecMul,Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,
      Matrix.vecMul_one,Matrix.smul_vecMul,Matrix.zero_vecMul] at hw
  let j : ↥(B.erase f) := ⟨g,Finset.mem_erase.mpr ⟨hgf,hg⟩⟩
  have hh := congrFun hw j
  change (M.det * l g) + (l f * (row ᵥ* M.adjugate) j) = 0 at hh
  rw [localCofactorWeight_at_remaining m y r f eq j]
  change l f * (-(row ᵥ* M.adjugate) j) = M.det * l g
  linear_combination -hh

include C in
theorem local_cofactor_weight_nonzero (hA : Function.Injective A)
    (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (r b f : S) (hf : f ∈ tripleBlock m y r) (hb : StaticSelected m y b)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r))
    (g : S) (hg : g ∈ tripleBlock m y r) :
    localCofactorWeight m y r f eq g ≠ 0 := by
  have hd := blockSquareDelete_det_ne_zero m y C A hA l hl hn r b f hb eq
  have hh := local_cofactor_weight_proportional m y l r f hf eq hl g hg
  intro he
  rw [he,mul_zero] at hh
  exact (mul_ne_zero hd (hn g)) hh.symm

theorem circle_component_amplitudes (hA : Function.Injective A)
    {k : ℕ} (circle : ActualDeficitCircle m y A l k)
    (hn : ∀ a : S, y a ≠ 0) :
    ∃ (eps : Fin k → S → ℚ) (u : Fin k → K),
      (∀ i a, eps i a = 1 ∨ eps i a = -1) ∧ (∀ i, u i ≠ 0) ∧
      ∀ i a, InActiveComponent m y (circle.nodes i).val.val a →
        A (y a) = A (MvPolynomial.C (eps i a) * X (m a)) * u i := by
  classical
  have hrep (i : Fin k) : ∃ a : S, InActiveComponent m y (circle.nodes i).val.val a :=
    (circle.nodes i).val.property
  choose e he using hrep
  let u (i : Fin k) := A (y (e i)) / A (X (m (e i)))
  have hnA (p : HP (Finset V)) (hp : p ≠ 0) : A p ≠ 0 :=
    fun h => hp (hA (h.trans A.map_zero.symm))
  have hX (i : Fin k) : A (X (m (e i))) ≠ 0 := hnA _ (X_ne_zero _)
  have signs (i : Fin k) (a : S) : ∃ t : ℚ, (t = 1 ∨ t = -1) ∧
      (InActiveComponent m y (circle.nodes i).val.val a →
        X (m (e i)) * y a = MvPolynomial.C t * (X (m a) * y (e i))) := by
    by_cases ha : InActiveComponent m y (circle.nodes i).val.val a
    · obtain ⟨t,ht,hx⟩ := pairComponent_signed_cross_ratio m y ((he i).2.trans ha.2.symm)
      exact ⟨t,ht,fun _ => hx⟩
    · exact ⟨1,Or.inl rfl,fun h => False.elim (ha h)⟩
  choose eps sign using signs
  refine ⟨eps,u,fun i a => (sign i a).1,fun i => div_ne_zero (hnA _ (hn (e i))) (hX i),?_⟩
  intro i a ha
  have h := congrArg A ((sign i a).2 ha)
  simp only [map_mul] at h
  change A (y a) = A (MvPolynomial.C (eps i a) * X (m a)) * (A (y (e i)) / A (X (m (e i))))
  rw [← mul_div_assoc]
  apply (eq_div_iff (hX i)).mpr
  simpa only [map_mul,mul_comm,mul_left_comm,mul_assoc] using h

structure CircleCofactorChoices {k : ℕ} (r : Fin k → CircleBlockRoot m y) where
  del : Fin k → S
  del_mem : ∀ i, del i ∈ tripleBlock m y (r i).val
  equiv : ∀ i, ↥((tripleBlock m y (r i).val).erase (del i)) ≃ ↥(tripleBlockEdges m y (r i).val)

def circleCofactor {k : ℕ} {r : Fin k → CircleBlockRoot m y}
    (D : CircleCofactorChoices m y r) (i : Fin k) (f : S) : HP (Finset V) :=
  localCofactorWeight m y (r i).val (D.del i) (D.equiv i) f

def circlePositionCoeff (eps : S → ℚ) (mu : S → HP (Finset V))
    (z : Sigma (fun _ : S => S)) : HP (Finset V) :=
  mu z.fst * HeronM m z.fst z.snd * MvPolynomial.C (eps z.snd) * X (m z.snd)

def circleSourceFactor {k : ℕ} (circle : ActualDeficitCircle m y A l k)
    {r : Fin k → CircleBlockRoot m y} (D : CircleCofactorChoices m y r)
    (eps : Fin k → S → ℚ) (i : Fin k) : HP (Finset V) :=
  ∑ z ∈ positionsInComponent m y (circle.nodes i).val.val (circle.arrow i).row,
    circlePositionCoeff m (eps i) (circleCofactor m y D i) z

def circleTargetFactor {k : ℕ} (circle : ActualDeficitCircle m y A l k)
    {r : Fin k → CircleBlockRoot m y} (D : CircleCofactorChoices m y r)
    (eps : Fin k → S → ℚ) (i : Fin k) : HP (Finset V) :=
  ∑ z ∈ positionsInComponent m y (circle.arrow i).target.val (circle.arrow i).row,
    circlePositionCoeff m (eps (finRotate k i)) (circleCofactor m y D i) z

include C in
theorem actual_circle_polynomial_product (hA : Function.Injective A)
    (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (b : S) (hb : StaticSelected m y b)
    {k : ℕ} (circle : ActualDeficitCircle m y A l k)
    (r : Fin k → CircleBlockRoot m y)
    (hr : ∀ i, (circle.arrow i).row = Sum.inr (r i))
    (D : CircleCofactorChoices m y r) :
    ∃ eps : Fin k → S → ℚ, (∀ i a, eps i a = 1 ∨ eps i a = -1) ∧
      (∀ i, circleSourceFactor m y A l circle D eps i ≠ 0) ∧
      (∀ i, circleTargetFactor m y A l circle D eps i ≠ 0) ∧
      (∏ i, circleSourceFactor m y A l circle D eps i) =
        ∏ i, -circleTargetFactor m y A l circle D eps i := by
  classical
  obtain ⟨eps,u,hsign,hu,hamp⟩ := circle_component_amplitudes m y A l hA circle C.nonzero
  let F := circleSourceFactor m y A l circle D eps
  let G := circleTargetFactor m y A l circle D eps
  let P (i : Fin k) := positionsInComponent m y (circle.nodes i).val.val (circle.arrow i).row
  let Q (i : Fin k) := positionsInComponent m y (circle.arrow i).target.val (circle.arrow i).row
  let term (i : Fin k) (z : Sigma (fun _ : S => S)) :=
    A (circleCofactor m y D i z.fst * HeronM m z.fst z.snd * y z.snd)
  have hterm (i j : Fin k) (z : Sigma (fun _ : S => S))
      (hz : InActiveComponent m y (circle.nodes j).val.val z.snd) :
      term i z = A (circlePositionCoeff m (eps j) (circleCofactor m y D i) z) * u j := by
    simp only [term, circlePositionCoeff,map_mul,hamp j z.snd hz]
    ring
  have hsum (i : Fin k) : A (F i) * u i + A (G i) * u (finRotate k i) = 0 := by
    have horig := local_weighted_boundary_zero m y C (r i).val (D.del i) (D.del_mem i) (D.equiv i)
    have hh : ∑ z ∈ blockBoundaryPositions m y (r i).val, term i z = 0 := by
      have hm := congrArg A horig
      simpa only [term,circleCofactor,map_sum,map_zero] using hm
    have he : blockBoundaryPositions m y (r i).val = P i ∪ Q i := by
      change compressedPositions m y (allTripleRoots m y) (Sum.inr (r i)) = _
      rw [← hr i]
      exact (deficit_positions_partition m y C A l _ (circle.arrow i)).2.2
    rw [he,Finset.sum_union (deficit_positions_partition m y C A l _ (circle.arrow i)).1] at hh
    have h₁ : (∑ z ∈ P i, term i z) = A (F i) * u i := by
      change _ = A (∑ z ∈ P i, circlePositionCoeff m (eps i) (circleCofactor m y D i) z) * u i
      rw [map_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun z h => hterm i i z ((mem_positionsInComponent m y _ _ z).mp h).2)
    have h₂ : (∑ z ∈ Q i, term i z) = A (G i) * u (finRotate k i) := by
      change _ = A (∑ z ∈ Q i, circlePositionCoeff m (eps (finRotate k i)) (circleCofactor m y D i) z) * _
      rw [map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      have hq := ((mem_positionsInComponent m y _ _ z).mp hz).2
      rw [circle.successor] at hq
      exact hterm i (finRotate k i) z hq
    rwa [h₁,h₂] at hh
  have hG (i : Fin k) : G i ≠ 0 := by
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (deficit_positions_partition m y C A l _ (circle.arrow i)).2.1
    change Q i = {z} at hz
    have hm : z ∈ Q i := by rw [hz]; simp
    have hp := ((mem_positionsInComponent m y _ _ _).mp hm).1
    rw [hr i] at hp
    have hz' := (mem_blockBoundaryPositions m y _ z.fst z.snd).mp (by
      obtain ⟨f,a⟩ := z
      exact hp)
    have hmu := local_cofactor_weight_nonzero m y C A l hA hl hn (r i).val b (D.del i)
      (D.del_mem i) hb (D.equiv i) z.fst hz'.1
    have hJ : HeronM m z.fst z.snd ≠ 0 := entry_ne_zero_of_mem hz'.2.1
    have hsign' : MvPolynomial.C (eps (finRotate k i) z.snd) ≠ (0 : HP (Finset V)) := by
      rcases hsign (finRotate k i) z.snd with hs | hs <;> rw [hs] <;> norm_num
    change (∑ w ∈ Q i, _) ≠ 0
    rw [hz,Finset.sum_singleton]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hmu hJ) hsign') (X_ne_zero _)
  have hF (i : Fin k) : F i ≠ 0 := by
    intro hf
    have hh := hsum i
    rw [hf,map_zero,zero_mul,zero_add] at hh
    exact mul_ne_zero (fun h => hG i (hA (h.trans A.map_zero.symm))) (hu _) hh
  exact ⟨eps,hsign,hF,hG,balanced_cycle_product (finRotate k) A hA F G u hu hsum⟩

#print axioms two_labeled_positions_unique
#print axioms two_vertex_circle_has_unique_witness_variable
#print axioms balanced_cycle_product
#print axioms stationary_partial_product
#print axioms cycle_product_second_partial_contradiction
#print axioms local_cofactor_weight_proportional
#print axioms local_cofactor_weight_nonzero
#print axioms circle_component_amplitudes
#print axioms actual_circle_polynomial_product

end
end StrictHeronHall

