import StrictHeronHallR19
open scoped BigOperators Matrix
namespace StrictHeronHall
noncomputable section
open MvPolynomial

variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V)) (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K) (l : S → HP (Finset V))

theorem circle_cofactor_stationary_without_edge
    {k : ℕ} {r : Fin k → CircleBlockRoot m y} (D : CircleCofactorChoices m y r)
    (i : Fin k) (b g : S)
    (hn : ∀ f ∈ tripleBlock m y (r i).val, m b ∉ faceEdges f.val)
    (hg : g ∈ tripleBlock m y (r i).val) :
    pderiv (m b) (circleCofactor m y D i g) = 0 := by
  classical
  let f := D.del i
  let eq := D.equiv i
  let M := blockSquareDelete m y (r i).val f eq
  let row (j : ↥((tripleBlock m y (r i).val).erase f)) := HeronM m f (eq j).val
  have hM : ∀ j t, pderiv (m b) (M j t) = 0 :=
    block_deleted_entries_stationary_at_unique_label m y (r i).val f b
      (fun j hj h => False.elim (hn j hj h)) eq
  have hrow (j : ↥((tripleBlock m y (r i).val).erase f)) : pderiv (m b) (row j) = 0 := by
    have h := hn f (D.del_mem i)
    simp [row,HeronM,jacobian,derivative_entry,h]
  change pderiv (m b) (localCofactorWeight m y (r i).val f eq g) = 0
  by_cases he : g = f
  · subst g
    rw [localCofactorWeight_at_deleted]
    exact partial_det_zero_of_stationary_entries _ _ hM
  · let j : ↥((tripleBlock m y (r i).val).erase f) := ⟨g,Finset.mem_erase.mpr ⟨he,hg⟩⟩
    rw [localCofactorWeight_at_remaining m y (r i).val f eq j]
    change pderiv (m b) (cofactorStressRest M row j) = 0
    simp only [cofactorStressRest,Pi.neg_apply,Matrix.vecMul,dotProduct,map_neg,map_sum]
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro t _
    have ha := partial_adjugate_zero_of_stationary_entries (m b) M hM t j
    simp [hrow t,ha]

theorem circle_position_stationary_without_edge
    {k : ℕ} {r : Fin k → CircleBlockRoot m y} (D : CircleCofactorChoices m y r)
    (i : Fin k) (b : S) (eps : S → ℚ) (z : Sigma (fun _ : S => S))
    (hn : ∀ f ∈ tripleBlock m y (r i).val, m b ∉ faceEdges f.val)
    (hz : z ∈ blockBoundaryPositions m y (r i).val) :
    pderiv (m b) (circlePositionCoeff m eps (circleCofactor m y D i) z) = 0 := by
  obtain ⟨f,a⟩ := z
  have h := (mem_blockBoundaryPositions m y _ f a).mp hz
  have hbf := hn f h.1
  have hmu := circle_cofactor_stationary_without_edge m y D i b f hn h.1
  have hJ : pderiv (m b) (HeronM m f a) = 0 := by
    simp [HeronM,jacobian,derivative_entry,hbf]
  have hX : pderiv (m b) (X (m a) : HP (Finset V)) = 0 :=
    pderiv_X_of_ne (fun h' : m a = m b => hbf (h' ▸ h.2.1))
  simp [circlePositionCoeff,hmu,hJ,hX]

theorem second_partial_circle_position
    {k : ℕ} {r : Fin k → CircleBlockRoot m y} (D : CircleCofactorChoices m y r)
    (i : Fin k) (b : S) (eps : S → ℚ) (z : Sigma (fun _ : S => S))
    (hn : ∀ f ∈ tripleBlock m y (r i).val, m b ∈ faceEdges f.val → f = D.del i)
    (hz : z ∈ blockBoundaryPositions m y (r i).val) :
    pderiv (m b) (pderiv (m b) (circlePositionCoeff m eps (circleCofactor m y D i) z)) =
      if m z.snd = m b then
        -(2 : HP (Finset V)) * circleCofactor m y D i (D.del i) * MvPolynomial.C (eps z.snd)
      else 0 := by
  classical
  obtain ⟨f,a⟩ := z
  let mu := circleCofactor m y D i
  have h := (mem_blockBoundaryPositions m y _ f a).mp hz
  have ⟨hmu1,hmu2⟩ := localCofactorWeight_partial_controls m y (r i).val (D.del i) b hn (D.equiv i)
  have hJ2 : pderiv (m b) (pderiv (m b) (HeronM m f a)) = 0 := second_pderiv_entry _ _ _
  change pderiv (m b) (pderiv (m b) (mu f * HeronM m f a * MvPolynomial.C (eps a) * X (m a))) = _
  by_cases hba : m a = m b
  · have hbf : m b ∈ faceEdges f.val := hba ▸ h.2.1
    have hf := hn f h.1 hbf
    subst f
    have hJ1 : pderiv (m b) (HeronM m (D.del i) a) = -1 := by
      simp [HeronM,jacobian,derivative_entry,hbf,hba]
    have hmu : pderiv (m b) (mu (D.del i)) = 0 := hmu1
    change _ = if m a = m b then -(2 : HP (Finset V)) * mu (D.del i) * MvPolynomial.C (eps a) else 0
    simp [hba,hJ1,hmu]
    ring
  · have hX : pderiv (m b) (X (m a) : HP (Finset V)) = 0 := pderiv_X_of_ne hba
    by_cases hf : f = D.del i
    · subst f
      have hmu : pderiv (m b) (mu (D.del i)) = 0 := hmu1
      simp [hba,hX,hmu,hJ2]
    · have hbf : m b ∉ faceEdges f.val := fun hmem => hf (hn f h.1 hmem)
      have hJ1 : pderiv (m b) (HeronM m f a) = 0 := by
        simp [HeronM,jacobian,derivative_entry,hbf]
      have hmu : pderiv (m b) (pderiv (m b) (mu f)) = 0 := hmu2 f h.1
      simp [hba,hX,hmu,hJ1]

include C in
theorem no_two_vertex_zero_budget_circle (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (hdeg : ∀ (q : RetainedActiveComponents m y) (a : ActiveComponentVertices m y q.val.val),
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (a : S) (ha : StaticSelected m y a)
    {k : ℕ} (circle : ActualDeficitCircle m y A l k)
    (hz : ∀ i, actualComponentBudget m y (circle.nodes i) = 0)
    (i : Fin k) (hi : Nat.card (ActiveComponentVertices m y (circle.nodes i).val.val) = 2) :
    False := by
  classical
  choose r hr using zero_budget_circle_all_witnesses_compressed m y C A l hA hprim hl hn hdeg circle hz
  obtain ⟨b,f,hb,hbf,hunique⟩ := two_vertex_circle_has_unique_witness_variable m y C A l
    hA hprim hl hn hdeg circle r hr i hi
  let del (j : Fin k) := if j = i then f else (r j).val
  have hdi : del i = f := by simp [del]
  have hdel (j : Fin k) : del j ∈ tripleBlock m y (r j).val := by
    by_cases hj : j = i
    · subst j
      rw [hdi]
      exact ((mem_blockBoundaryPositions m y _ _ _).mp hbf).1
    · simp only [del,ite_eq_right hj]
      exact root_mem_tripleBlock m y _
  let D : CircleCofactorChoices m y r :=
    ⟨del,hdel,fun j => saturatedBlockDeletionEquiv m y _ _ (hdel j)
      ((mem_cleanSaturatedRoots m y _ _).mp (r j).property).2.1⟩
  obtain ⟨eps,hes,hF,_,hprod⟩ := actual_circle_polynomial_product m y C A l hA hl hn a ha circle r hr D
  let P (j : Fin k) := positionsInComponent m y (circle.nodes j).val.val (circle.arrow j).row
  let Q (j : Fin k) := positionsInComponent m y (circle.arrow j).target.val (circle.arrow j).row
  have boundary (j : Fin k) (q : PairComponent m y) (z : Sigma (fun _ : S => S))
      (h : z ∈ positionsInComponent m y q (circle.arrow j).row) :
      z ∈ blockBoundaryPositions m y (r j).val := by
    have he := ((mem_positionsInComponent m y _ _ _).mp h).1
    rw [hr j] at he
    exact he
  have hout (j : Fin k) (hj : j ≠ i) : ∀ g ∈ tripleBlock m y (r j).val, m b ∉ faceEdges g.val :=
    fun g hg hmem => hj (hunique j g hg hmem).1
  have hlocal : ∀ g ∈ tripleBlock m y (r i).val, m b ∈ faceEdges g.val → g = D.del i :=
    fun g hg hmem => (hunique i g hg hmem).2.trans hdi.symm
  apply cycle_product_second_partial_contradiction (m b) i
    (circleSourceFactor m y A l circle D eps) (circleTargetFactor m y A l circle D eps)
    hF ?_ ?_ ?_ ?_ hprod
  · intro j hj
    unfold circleSourceFactor
    rw [map_sum]
    exact Finset.sum_eq_zero (fun z hz => circle_position_stationary_without_edge m y D j b _ z
      (hout j hj) (boundary j _ z hz))
  · intro j hj
    unfold circleTargetFactor
    rw [map_sum]
    exact Finset.sum_eq_zero (fun z hz => circle_position_stationary_without_edge m y D j b _ z
      (hout j hj) (boundary j _ z hz))
  · let z₀ : Sigma (fun _ : S => S) := ⟨f,b⟩
    have hz₀ : z₀ ∈ P i := (mem_positionsInComponent m y _ _ _).mpr
      ⟨by rw [hr i]; exact hbf, hb⟩
    unfold circleSourceFactor
    simp only [map_sum]
    rw [Finset.sum_eq_single z₀]
    · rw [second_partial_circle_position m y D i b _ _ hlocal hbf]
      have hm := local_cofactor_weight_nonzero m y C A l hA hl hn (r i).val a (D.del i)
        (D.del_mem i) ha (D.equiv i) (D.del i) (D.del_mem i)
      have heps : MvPolynomial.C (eps i b) ≠ (0 : HP (Finset V)) := by
        rcases hes i b with hh | hh <;> rw [hh] <;> norm_num
      simp only [ite_true]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hm) heps
    · intro z hzp hzne
      have hbound := boundary i _ z hzp
      have hlabel : m z.snd ≠ m b := by
        intro he
        apply hzne
        have hza := C.inj he
        obtain ⟨g,t⟩ := z
        change t = b at hza
        subst t
        have hx := (mem_blockBoundaryPositions m y _ g b).mp hbound
        have he := (hunique i g hx.1 hx.2.1).2
        subst g
        rfl
      rw [second_partial_circle_position m y D i b _ _ hlocal hbound,ite_eq_right hlabel]
    · exact fun h => False.elim (h hz₀)
  · unfold circleTargetFactor
    simp only [map_sum]
    apply Finset.sum_eq_zero
    intro z hzp
    have hbound := boundary i _ z hzp
    have hlabel : m z.snd ≠ m b := by
      intro he
      have hza := C.inj he
      have hact := ((mem_positionsInComponent m y _ _ _).mp hzp).2
      rw [hza] at hact
      exact (circle.arrow i).different (Subtype.ext (hact.2.symm.trans hb.2))
    rw [second_partial_circle_position m y D i b _ _ hlocal hbound,ite_eq_right hlabel]

include C in
theorem no_zero_budget_deficit_circle (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (hdeg : ∀ (q : RetainedActiveComponents m y) (a : ActiveComponentVertices m y q.val.val),
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (a : S) (ha : StaticSelected m y a) :
    NoZeroBudgetDeficitCircle m y A l := by
  intro k hk circle
  by_contra! h
  have hz (i : Fin k) : actualComponentBudget m y (circle.nodes i) = 0 :=
    Nat.eq_zero_of_le_zero (h i)
  obtain ⟨i,hi⟩ := zero_budget_deficit_circle_has_two_vertex_node m y C A l
    hA hprim hl hn hdeg a ha hk circle hz
  exact no_two_vertex_zero_budget_circle m y C A l hA hprim hl hn hdeg a ha circle hz i hi

include C in
theorem actual_global_payment (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (hdeg : ∀ (q : RetainedActiveComponents m y) (a : ActiveComponentVertices m y q.val.val),
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (a : S) (ha : StaticSelected m y a) :
    Fintype.card (CanonicalRows m y) ≤
      2 * Module.finrank K (compressedResidualCore m y C A l (allTripleRoots m y)).range +
        ∑ q : RetainedActiveComponents m y, actualComponentBudget m y q :=
  actual_global_payment_of_no_zero_budget_circle m y A l C hA hprim hl hn hdeg a ha
    (no_zero_budget_deficit_circle m y C A l hA hprim hl hn hdeg a ha)

#print axioms circle_cofactor_stationary_without_edge
#print axioms circle_position_stationary_without_edge
#print axioms second_partial_circle_position
#print axioms no_two_vertex_zero_budget_circle
#print axioms no_zero_budget_deficit_circle
#print axioms actual_global_payment

end
end StrictHeronHall

