import StrictHeronHallR20
import StrictHeronHallR4Close

open scoped BigOperators Matrix
namespace StrictHeronHall
noncomputable section

variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V)) (C : PairContext m y)

abbrev ActiveEdgeLabels := {a : S // ¬ StaticSelected m y a}
abbrev IsolatedTripleLabels := {a : S // IsolatedTripleEdge m y a}
abbrev NonretainedActiveComponents :=
  {q : ActivePairClasses m y // ¬ RetainedComponent m y q.val}

def activeComponentsVerticesEquiv :
    (Σ q : ActivePairClasses m y, ActiveComponentVertices m y q.val) ≃ ActiveEdgeLabels m y where
  toFun x := ⟨x.2.val,x.2.property.1⟩
  invFun x := ⟨⟨pairComponent m y x.val,⟨x.val,x.property,rfl⟩⟩,⟨x.val,x.property,rfl⟩⟩
  left_inv := by
    rintro ⟨q,a⟩
    exact Sigma.subtype_ext (Subtype.ext a.property.2) rfl
  right_inv := fun _ => rfl

def isolatedTripleLabelsEquivNonretained :
    IsolatedTripleLabels m y ≃ NonretainedActiveComponents m y := by
  classical
  let pack (a : IsolatedTripleLabels m y) : NonretainedActiveComponents m y :=
    ⟨⟨pairComponent m y a.val,⟨a.val,a.property.1,rfl⟩⟩,
      fun h => h a.val ⟨a.property.1,rfl⟩ a.property⟩
  refine Equiv.ofBijective pack ⟨?_,?_⟩
  · intro a b h
    exact Subtype.ext ((isolated_pair_component_singleton m y a.property.2.1
      (congrArg (fun q : NonretainedActiveComponents m y => q.val.val) h)).symm)
  · intro q
    have hh := q.property
    unfold RetainedComponent at hh
    push Not at hh
    obtain ⟨a,ha,ht⟩ := hh
    exact ⟨⟨a,ht⟩,Subtype.ext (Subtype.ext ha.2)⟩

theorem isolatedTripleLabels_card_filter :
    Nat.card (IsolatedTripleLabels m y) =
      (@Finset.filter _ (IsolatedTripleEdge m y) (Classical.decPred _) Finset.univ).card := by
  classical
  let _ : Fintype (IsolatedTripleLabels m y) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

omit [DecidableEq V] in
theorem activeEdgeLabels_card :
    Nat.card (ActiveEdgeLabels m y) + Nat.card (StaticLabels m y) = S.card := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (StaticSelected m y))
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe] at h
  exact (add_comm _ _).trans h

include C in
theorem retained_component_size_surplus_lower
    (hactive : ∀ a : S, ¬ StaticSelected m y a → 3 ≤ localEdgeDegree faceEdges S (m a))
    (q : RetainedActiveComponents m y) :
    2 ≤ Nat.card (ActiveComponentVertices m y q.val.val) + vertexSurplus m y q.val.val := by
  classical
  obtain ⟨a,ha,heq⟩ := q.val.property
  let a' : ActiveComponentVertices m y q.val.val := ⟨a,ha,heq⟩
  let _ : Nonempty (ActiveComponentVertices m y q.val.val) := ⟨a'⟩
  have hv : 0 < Nat.card (ActiveComponentVertices m y q.val.val) := Nat.card_pos
  by_contra! hh
  have hv1 : Nat.card (ActiveComponentVertices m y q.val.val) = 1 := by omega
  have hH : vertexSurplus m y q.val.val = 0 := by omega
  have hsum : localEdgeDegree faceEdges S (m a) - 3 ≤ vertexSurplus m y q.val.val := by
    unfold vertexSurplus
    exact Finset.single_le_sum (fun x _ => Nat.zero_le (localEdgeDegree faceEdges S (m x.val)-3))
      (Finset.mem_univ a')
  have hdeg := hactive a ha
  have hno (b : S) : ¬ RealPair m y a b := by
    intro h
    exact realPair_ne m y h
      (active_singleton_unique_edge m y q.val.val hv1 a'.property
        ⟨(realPair_ends_active m y C h).2,(pairComponent_eq_of_realPair m y h).symm.trans heq⟩)
  exact q.property a a'.property ⟨ha,hno,by omega⟩

theorem nonretained_component_size_surplus (q : NonretainedActiveComponents m y) :
    Nat.card (ActiveComponentVertices m y q.val.val) + vertexSurplus m y q.val.val = 1 := by
  classical
  have hh := q.property
  unfold RetainedComponent at hh
  push Not at hh
  obtain ⟨a,ha,ht⟩ := hh
  let a' : ActiveComponentVertices m y q.val.val := ⟨a,ha⟩
  have hall (b : ActiveComponentVertices m y q.val.val) : b = a' :=
    Subtype.ext (isolated_pair_component_singleton m y ht.2.1 (ha.2.trans b.property.2.symm))
  let _ : Subsingleton (ActiveComponentVertices m y q.val.val) := ⟨fun b c => (hall b).trans (hall c).symm⟩
  have hv : Nat.card (ActiveComponentVertices m y q.val.val) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨a'⟩⟩
  rw [hv]
  unfold vertexSurplus
  have he : ∀ x : ActiveComponentVertices m y q.val.val, localEdgeDegree faceEdges S (m x.val) - 3 = 0 := by
    intro x
    rw [hall x]
    exact Nat.sub_eq_zero_of_le ht.2.2.le
  simp [he]

include C in
theorem retained_position_budget_total
    (hactive : ∀ a : S, ¬ StaticSelected m y a → 3 ≤ localEdgeDegree faceEdges S (m a)) :
    (∑ q : RetainedActiveComponents m y, actualComponentBudget m y q) +
      2 * Nat.card (ActivePairClasses m y) + Nat.card (StaticLabels m y) =
      S.card + activeSurplus m y +
        (@Finset.filter _ (IsolatedTripleEdge m y) (Classical.decPred _) Finset.univ).card := by
  classical
  let _ : Fintype (ActivePairClasses m y) := Fintype.ofFinite _
  let _ : Fintype (ActiveEdgeLabels m y) := Fintype.ofFinite _
  let _ : Fintype (NonretainedActiveComponents m y) := Fintype.ofFinite _
  let T (q : ActivePairClasses m y) := Nat.card (ActiveComponentVertices m y q.val) + vertexSurplus m y q.val
  have hv : (∑ q : ActivePairClasses m y, Nat.card (ActiveComponentVertices m y q.val)) =
      Nat.card (ActiveEdgeLabels m y) := by
    rw [← Nat.card_sigma, Nat.card_congr (activeComponentsVerticesEquiv m y)]
  have hh : (∑ q : ActivePairClasses m y, vertexSurplus m y q.val) = activeSurplus m y := by
    let f (a : ActiveEdgeLabels m y) := localEdgeDegree faceEdges S (m a.val) - 3
    have h := Equiv.sum_comp (activeComponentsVerticesEquiv m y) f
    rw [Fintype.sum_sigma] at h
    exact h
  have hT : (∑ q, T q) = Nat.card (ActiveEdgeLabels m y) + activeSurplus m y := by
    change (∑ q : ActivePairClasses m y, (_ + _)) = _
    rw [Finset.sum_add_distrib,hv,hh]
  let e : RetainedActiveComponents m y ⊕ NonretainedActiveComponents m y ≃ ActivePairClasses m y :=
    Equiv.sumCompl (fun q : ActivePairClasses m y => RetainedComponent m y q.val)
  have hsplit := e.sum_comp T
  rw [Fintype.sum_sum_type] at hsplit
  have hret (q : RetainedActiveComponents m y) : T q.val = actualComponentBudget m y q + 2 := by
    have hmin := retained_component_size_surplus_lower m y C hactive q
    change 2 ≤ T q.val at hmin
    change T q.val = (T q.val - 2) + 2
    omega
  have hret' : (∑ q : RetainedActiveComponents m y, T (e (.inl q))) =
      (∑ q : RetainedActiveComponents m y, actualComponentBudget m y q) +
        2 * Nat.card (RetainedActiveComponents m y) := by
    change (∑ q : RetainedActiveComponents m y, T q.val) = _
    simp [hret,Finset.sum_add_distrib,Nat.card_eq_fintype_card,Nat.mul_comm]
  have hnon : (∑ q : NonretainedActiveComponents m y, T (e (.inr q))) =
      Nat.card (NonretainedActiveComponents m y) := by
    change (∑ q : NonretainedActiveComponents m y, T q.val) = _
    calc
      (∑ q : NonretainedActiveComponents m y, T q.val) = ∑ _ : NonretainedActiveComponents m y, 1 :=
        Finset.sum_congr rfl (fun q _ => nonretained_component_size_surplus m y q)
      _ = Nat.card (NonretainedActiveComponents m y) := by
        simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
  rw [hret',hnon,hT] at hsplit
  have hcard := Nat.card_congr e
  rw [Nat.card_sum] at hcard
  have hnret := Nat.card_congr (isolatedTripleLabelsEquivNonretained m y)
  rw [isolatedTripleLabels_card_filter m y] at hnret
  have hact := activeEdgeLabels_card m y
  omega

section Complete
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K) (l : S → HP (Finset V))

include C in
theorem stationary_core_rank_contradiction (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (hactive : ∀ a : S, ¬ StaticSelected m y a → 3 ≤ localEdgeDegree faceEdges S (m a))
    (b : S) (hb : StaticSelected m y b) : False := by
  classical
  let _ : Nonempty S := ⟨b⟩
  have h₁ := canonical_compressed_budget m y C A hprim hA l hl hn b hb
  have h₂ := actual_global_payment m y C A l hA hprim hl hn (fun _ a => hactive a.val a.property.1) b hb
  have h₃ := retained_position_budget_total m y C hactive
  have h₄ := residual_row_count_paper m y C hactive
  have h₅ := exact_static_active_surplus_balance m y C hactive
  have h₆ := activePairClasses_card_split m y
  have h₇ := compressedIndex_card m y (allTripleRoots m y)
  have h₈ : Nat.card (IsolatedActivePairClasses m y) + Nat.card (NontrivialPairClasses m y) =
      Nat.card (ActivePairClasses m y) := (add_comm _ _).trans h₆.symm
  rw [h₈] at h₁
  change Fintype.card (CompressedIndex m y (allTripleRoots m y)) ≤ _ at h₂
  rw [h₇] at h₂
  omega

end Complete

theorem exclude_stationary_core_verified : ExcludeStationaryCore V := by
  classical
  intro S _ m ht hi hm hd hmin y l hn hpy _ hy hl hbudget
  let C : PairContext m y := ⟨ht,hi,hm,hd,hmin,fun a => (hn a).1,hy⟩
  let A : HP (Finset V) →+* FractionRing (HP (Finset V)) := algebraMap _ _
  have hA : Function.Injective A := IsFractionRing.injective _ _
  have hactive := active_threefold_lower_of_kernel_degree_budget m y C l (fun a => (hn a).2) hl hbudget
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨hchosen,hdeg⟩ := Finset.mem_filter.mp hq
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hchosen
  have hstatic : StaticSelected m y a := by
    intro f
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro hvar
    have hle : MvPolynomial.degreeOf (m a) (y f) ≤
        Finset.univ.sup (fun j : S => MvPolynomial.degreeOf (m a) (y j)) :=
      Finset.le_sup (f := fun j : S => MvPolynomial.degreeOf (m a) (y j)) (Finset.mem_univ f)
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hvar) (by omega)
  exact stationary_core_rank_contradiction m y C A l hA hpy hl (fun a => (hn a).2) hactive a hstatic

/-- A finite family of distinct, genuine triangles with strict Hall has
a nonzero maximal minor in its Heron Jacobian over the actual edge variables. -/
theorem strict_triangle_hall : StrictTriangleHallStatement V :=
  strict_triangle_hall_of_exclude_stationary exclude_stationary_core_verified

/-- The obstruction theorem also applies without assuming strict Hall:
any singular matched subfamily that is minimum-cardinality among all singular
matched subfamilies of `F` is pure trivalent, with respect to its actual edge labels. -/
theorem minimal_matched_triangle_obstruction_trivalent
    (F : Finset (Finset V)) (htri : ∀ f ∈ F, f.card = 3) :
    MinimalObstructionIsTrivalent faceEdges F := by
  classical
  intro S hSF hs hmin
  obtain ⟨hS,m,hi,hm,hd⟩ := hs
  obtain ⟨a,ha⟩ := hS
  let k : S := ⟨a,ha⟩
  have hmin' : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U :=
    fun U hUS hlt hb => (Nat.not_le_of_lt hlt) (hmin U (hUS.trans hSF) hb)
  have ht : ∀ f ∈ S, f.card = 3 := fun f hf => htri f (hSF hf)
  obtain ⟨_,y,l,_,hn,hpy,hpl,hy,hl,_,hbudget⟩ :=
    primitive_kernels_and_degree_budget faceEdges S m k hi hm hd hmin'
  have hF := exclude_stationary_core_verified S ⟨a,ha⟩ m ht hi hm hd hmin' y l hn hpy hpl hy hl hbudget
  exact minimal_is_trivalent_of_empty_stationary S m ht hi hm hd hmin' y l
    (fun i => (hn i).2) hl hbudget hF

/-- Strict Hall ensures that every genuine matching selects a nonzero
Heron minor, not merely that some maximal minor survives. -/
theorem strict_triangle_every_matched_minor_nonzero
    (F : Finset (Finset V)) (hF : F.Nonempty) (htri : ∀ f ∈ F, f.card = 3)
    (hHall : ∀ U ⊆ F, U.Nonempty → U.card < (neighbors faceEdges U).card)
    (m : F → Finset V) (hi : Function.Injective m)
    (hm : ∀ f, m f ∈ faceEdges f.val) :
    (Matrix.det (fun f g : F => jacobian faceEdges f.val (m g))) ≠ 0 := by
  intro hd
  exact no_singular_matched_of_minimal_trivalent faceEdges F
    (fun f hf => faceEdges_card (htri f hf)) hHall
    (minimal_matched_triangle_obstruction_trivalent F htri) F (fun _ hf => hf)
    ⟨hF,m,hi,hm,hd⟩

#print axioms activeComponentsVerticesEquiv
#print axioms isolatedTripleLabelsEquivNonretained
#print axioms retained_component_size_surplus_lower
#print axioms nonretained_component_size_surplus
#print axioms retained_position_budget_total
#print axioms stationary_core_rank_contradiction
#print axioms exclude_stationary_core_verified
#print axioms strict_triangle_hall
#print axioms minimal_matched_triangle_obstruction_trivalent
#print axioms strict_triangle_every_matched_minor_nonzero

end
end StrictHeronHall
