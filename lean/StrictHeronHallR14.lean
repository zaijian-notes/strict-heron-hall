import StrictHeronHallR13
import Mathlib.Combinatorics.SimpleGraph.Acyclic
open scoped BigOperators
namespace StrictHeronHall
section PairGraph
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)

theorem realPair_ne {a b : S} (h : RealPair m y a b) : a ≠ b := by
  rcases h with ⟨e,f,h,L,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact L.distinct
  · exact L.distinct.symm

def actualPairGraph : SimpleGraph S where
  Adj := RealPair m y
  symm := ⟨fun _ _ h => realPair_symm m y h⟩
  loopless := ⟨fun _ h => realPair_ne m y h rfl⟩

theorem pairComponent_eq_of_realPair {a b : S} (h : RealPair m y a b) :
    pairComponent m y a = pairComponent m y b :=
  Quotient.sound (Relation.ReflTransGen.single h)

def GenuinePairFace (a b f : S) : Prop :=
  ∃ e : S, StaticIncidence m y e f ∧
    a ≠ b ∧ ¬ StaticSelected m y a ∧ ¬ StaticSelected m y b ∧
    m a ∈ faceEdges f.val ∧ m b ∈ faceEdges f.val

include C in
theorem realPair_has_pairFace {a b : S} (h : RealPair m y a b) :
    ∃ f : S, GenuinePairFace m y a b f := by
  rcases h with ⟨e,f,h,L,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · have ha := staticMotion_ends_active m y C h L
    exact ⟨f,e,h,L.distinct,ha.1,ha.2,by simp [L.face],by simp [L.face]⟩
  · have ha := staticMotion_ends_active m y C h L
    exact ⟨f,e,h,L.distinct.symm,ha.2,ha.1,by simp [L.face],by simp [L.face]⟩

include C in
theorem pairFace_of_two_active {e f a b : S} (h : StaticIncidence m y e f)
    (hab : a ≠ b) (ha : ¬ StaticSelected m y a) (hb : ¬ StaticSelected m y b)
    (hf : m a ∈ faceEdges f.val) (hg : m b ∈ faceEdges f.val) :
    RealPair m y a b := by
  let L := incidenceMotion m y C h
  have hh (g : S) (hact : ¬ StaticSelected m y g) (hg : m g ∈ faceEdges f.val) :
      g = L.a ∨ g = L.b := by
    rw [L.face] at hg
    simp only [Finset.mem_insert,Finset.mem_singleton,C.inj.eq_iff] at hg
    rcases hg with h' | h' | h'
    · exact False.elim (hact (h'.symm ▸ h.2))
    · exact Or.inl h'
    · exact Or.inr h'
  rcases hh a ha hf with ha' | ha' <;> rcases hh b hb hg with hb' | hb'
  · exact False.elim (hab (ha'.trans hb'.symm))
  · exact ⟨e,f,h,L,Or.inl ⟨ha',hb'⟩⟩
  · exact ⟨e,f,h,L,Or.inr ⟨ha',hb'⟩⟩
  · exact False.elim (hab (ha'.trans hb'.symm))

include C in
theorem realPair_pairFace_unique {a b f g : S} (h : GenuinePairFace m y a b f)
    (k : GenuinePairFace m y a b g) : f = g := by
  obtain ⟨_,_,hab,_,_,hf1,hf2⟩ := h
  obtain ⟨_,_,_,_,_,hg1,hg2⟩ := k
  exact Subtype.ext (two_edges_determine_triangle (C.inj.ne hab) (C.tri _ f.property)
    (C.tri _ g.property) hf1 hf2 hg1 hg2)

include C in
theorem pairFace_mate_unique {a b c f : S} (h : GenuinePairFace m y a b f)
    (k : GenuinePairFace m y a c f) : b = c := by
  obtain ⟨e,he,hab,ha,hb,hfa,hfb⟩ := h
  obtain ⟨e',he',hac,_,hc,_,hfc⟩ := k
  let L := incidenceMotion m y C he
  have hh (g : S) (hg : ¬ StaticSelected m y g) (hinc : m g ∈ faceEdges f.val) :
      g = L.a ∨ g = L.b := by
    rw [L.face] at hinc
    simp only [Finset.mem_insert,Finset.mem_singleton,C.inj.eq_iff] at hinc
    rcases hinc with h | h | h
    · exact False.elim (hg (h.symm ▸ he.2))
    · exact Or.inl h
    · exact Or.inr h
  rcases hh a ha hfa with h | h
  · have hb' := (hh b hb hfb).resolve_left (fun x => hab (h.trans x.symm))
    have hc' := (hh c hc hfc).resolve_left (fun x => hac (h.trans x.symm))
    exact hb'.trans hc'.symm
  · have hb' := (hh b hb hfb).resolve_right (fun x => hab (h.trans x.symm))
    have hc' := (hh c hc hfc).resolve_right (fun x => hac (h.trans x.symm))
    exact hb'.trans hc'.symm

noncomputable def staticIncidentFaces (a : S) : Finset S := by
  classical
  exact Finset.univ.filter (fun f => m a ∈ faceEdges f.val ∧ IsStaticFace m y f)

theorem mem_staticIncidentFaces (a f : S) :
    f ∈ staticIncidentFaces m y a ↔ m a ∈ faceEdges f.val ∧ IsStaticFace m y f := by
  classical
  simp [staticIncidentFaces]

include C in
theorem active_static_incident_has_mate {a f : S} (h : f ∈ staticIncidentFaces m y a)
    (ha : ¬ StaticSelected m y a) :
    ∃ b, GenuinePairFace m y a b f := by
  obtain ⟨hf,e,he⟩ := (mem_staticIncidentFaces m y a f).mp h
  let L := incidenceMotion m y C he
  have hL := staticMotion_ends_active m y C he L
  have h' := hf
  rw [L.face] at h'
  simp only [Finset.mem_insert,Finset.mem_singleton,C.inj.eq_iff] at h'
  rcases h' with h' | h' | h'
  · exact False.elim (ha (h'.symm ▸ he.2))
  · exact ⟨L.b,e,he,fun hz => L.distinct (h'.symm.trans hz),ha,hL.2,hf,by simp [L.face]⟩
  · exact ⟨L.a,e,he,fun hz => L.distinct (hz.symm.trans h'),ha,hL.1,hf,by simp [L.face]⟩

include C in
noncomputable def pairNeighborsEquivStaticFaces (a : S) (ha : ¬ StaticSelected m y a) :
    {b : S // RealPair m y a b} ≃ ↥(staticIncidentFaces m y a) := by
  classical
  let F (b : {b : S // RealPair m y a b}) := Classical.choose (realPair_has_pairFace m y C b.property)
  have hF (b : {b : S // RealPair m y a b}) : GenuinePairFace m y a b.val (F b) :=
    Classical.choose_spec (realPair_has_pairFace m y C b.property)
  let t (b : {b : S // RealPair m y a b}) : ↥(staticIncidentFaces m y a) :=
    ⟨F b, (mem_staticIncidentFaces m y _ _).mpr (by
      obtain ⟨e,he,_,_,_,hf,_⟩ := hF b
      exact ⟨hf,e,he⟩)⟩
  refine Equiv.ofBijective t ⟨?_,?_⟩
  · intro b c h
    have he : F b = F c := congrArg Subtype.val h
    exact Subtype.ext (pairFace_mate_unique m y C (hF b) (he.symm ▸ hF c))
  · intro f
    obtain ⟨b,hb⟩ := active_static_incident_has_mate m y C f.property ha
    have hb' := hb
    obtain ⟨e,he,hab,hac,hbc,hf,hg⟩ := hb
    let b' : {b : S // RealPair m y a b} := ⟨b,pairFace_of_two_active m y C he hab hac hbc hf hg⟩
    exact ⟨b',Subtype.ext (realPair_pairFace_unique m y C (hF b') hb')⟩


abbrev ActiveComponentVertices (q : PairComponent m y) := {a : S // InActiveComponent m y q a}

def componentPairGraph (q : PairComponent m y) : SimpleGraph (ActiveComponentVertices m y q) where
  Adj a b := RealPair m y a.val b.val
  symm := ⟨fun _ _ h => realPair_symm m y h⟩
  loopless := ⟨fun _ h => realPair_ne m y h rfl⟩

include C in
private theorem component_lift_endpoint {q : PairComponent m y} {a b : S}
    (ha : InActiveComponent m y q a) (h : RealPair m y a b) : InActiveComponent m y q b :=
  ⟨(realPair_ends_active m y C h).2,(pairComponent_eq_of_realPair m y h).symm.trans ha.2⟩

include C in
theorem componentPairGraph_connected (q : ActivePairClasses m y) :
    (componentPairGraph m y q.val).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨?_,?_⟩
  · intro a b
    have h : pairComponent m y a.val = pairComponent m y b.val :=
      a.property.2.trans b.property.2.symm
    have ht : Relation.ReflTransGen (RealPair m y) a.val b.val :=
      @Quotient.exact _ (realPairSetoid m y) _ _ h
    have aux {x z : S} (h : Relation.ReflTransGen (RealPair m y) x z)
        (hx : InActiveComponent m y q.val x) (hz : InActiveComponent m y q.val z) :
        (componentPairGraph m y q.val).Reachable ⟨x,hx⟩ ⟨z,hz⟩ := by
      induction h with
      | refl => exact .refl _
      | @tail t u ht he ih =>
        have hp : pairComponent m y t = q.val :=
          (pairComponent_eq_of_realPair m y he).trans hz.2
        have ha := (realPair_ends_active m y C he).1
        exact (ih ⟨ha,hp⟩).trans (SimpleGraph.Adj.reachable he)
    exact aux ht a.property b.property
  · obtain ⟨a,ha,hq⟩ := q.property
    exact ⟨⟨a,ha,hq⟩⟩

include C in
noncomputable def componentNeighborsEquivStaticFaces
    (q : PairComponent m y) (a : ActiveComponentVertices m y q) :
    (componentPairGraph m y q).neighborSet a ≃ ↥(staticIncidentFaces m y a.val) := by
  let e : (componentPairGraph m y q).neighborSet a ≃ {b : S // RealPair m y a.val b} :=
    { toFun := fun b => ⟨b.val.val,b.property⟩
      invFun := fun b => ⟨⟨b.val,component_lift_endpoint m y C a.property b.property⟩,b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (pairNeighborsEquivStaticFaces m y C a.val a.property.1)

noncomputable def componentPlacements (q : PairComponent m y) :
    Finset (Sigma (fun _ : CompressedIndex m y (allTripleRoots m y) => Sigma (fun _ : S => S))) := by
  classical
  exact Finset.univ.biUnion (fun a : ActiveComponentVertices m y q => placementOfLabel m y a.val)

noncomputable def vertexSurplus (q : PairComponent m y) : ℕ := by
  classical
  exact ∑ a : ActiveComponentVertices m y q, (localEdgeDegree faceEdges S (m a.val) - 3)

theorem static_nonstatic_incident_partition (a : S) :
    (staticIncidentFaces m y a).card + (nonstaticIncidentFaces m y a).card =
      localEdgeDegree faceEdges S (m a) := by
  classical
  have hdis : Disjoint (staticIncidentFaces m y a) (nonstaticIncidentFaces m y a) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    exact (Finset.mem_filter.mp hf').2.2 ((mem_staticIncidentFaces m y a f).mp hf).2
  have he : staticIncidentFaces m y a ∪ nonstaticIncidentFaces m y a = unusedIncidentRows (m a) := by
    ext f
    simp only [Finset.mem_union,mem_staticIncidentFaces,mem_unusedIncidentRows]
    unfold nonstaticIncidentFaces
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [← Finset.card_union_of_disjoint hdis,he,unusedIncidentRows_card]

include C in
theorem component_placement_cap (q : PairComponent m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q, 3 ≤ localEdgeDegree faceEdges S (m a.val)) :
    (componentPlacements m y q).card + 2 * (componentPairGraph m y q).edgeSet.ncard ≤
      3 * Nat.card (ActiveComponentVertices m y q) + vertexSurplus m y q := by
  classical
  let G := componentPairGraph m y q
  have hcard : (componentPlacements m y q).card =
      ∑ u : ActiveComponentVertices m y q, (placementOfLabel m y u.val).card := by
    unfold componentPlacements
    apply Finset.card_biUnion
    intro a _ b _ hab
    change Disjoint (placementOfLabel m y a.val) (placementOfLabel m y b.val)
    rw [Finset.disjoint_left]
    intro p hp hq
    exact hab (Subtype.ext ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))
  have hs : ∀ a : ActiveComponentVertices m y q,
      (staticIncidentFaces m y a.val).card = G.degree a := by
    intro a
    have h := Fintype.card_congr (componentNeighborsEquivStaticFaces m y C q a)
    rw [Fintype.card_coe] at h
    rw [← G.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_def,Set.toFinset_card]
    exact h.symm
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hcardset : G.edgeFinset.card = G.edgeSet.ncard := by
    exact (Set.ncard_eq_toFinset_card' G.edgeSet).symm
  rw [hcardset] at hhand
  have ht (a : ActiveComponentVertices m y q) :
      (placementOfLabel m y a.val).card + G.degree a ≤
        3 + (localEdgeDegree faceEdges S (m a.val) - 3) := by
    have hp := retained_positions_le_nonstatic_incidence m y C a.val
    have hd := static_nonstatic_incident_partition m y a.val
    rw [hs a] at hd
    have h3 := hdeg a
    omega
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => ht a)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← hcard,hhand] at hsum
  have hV : (∑ _a : ActiveComponentVertices m y q, 3) =
      3 * Nat.card (ActiveComponentVertices m y q) := by
    simp [Nat.card_eq_fintype_card,Nat.mul_comm]
  rw [hV] at hsum
  exact hsum


noncomputable def positionBudget (q : PairComponent m y) : ℕ :=
  Nat.card (ActiveComponentVertices m y q) + vertexSurplus m y q - 2

include C in
theorem component_positions_le_budget_add_four (q : ActivePairClasses m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val)) :
    (componentPlacements m y q.val).card ≤ positionBudget m y q.val + 4 := by
  have h := component_placement_cap m y C q.val hdeg
  have hc := (componentPairGraph_connected m y C q).card_vert_le_card_edgeSet_add_one
  have hc' : Nat.card (ActiveComponentVertices m y q.val) ≤
     (componentPairGraph m y q.val).edgeSet.ncard + 1 := by simpa [Set.ncard_def] using hc
  unfold positionBudget
  omega

include C in
theorem component_positions_le_budget_add_two_of_cycle (q : ActivePairClasses m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (hn : ¬ (componentPairGraph m y q.val).IsAcyclic) :
    (componentPlacements m y q.val).card ≤ positionBudget m y q.val + 2 := by
  let G := componentPairGraph m y q.val
  have h := component_placement_cap m y C q.val hdeg
  have hc := componentPairGraph_connected m y C q
  have hh := hc.card_vert_le_card_edgeSet_add_one
  have he : Nat.card (ActiveComponentVertices m y q.val) ≤ Nat.card G.edgeSet := by
    by_contra! hlt
    have heq : Nat.card G.edgeSet + 1 = Nat.card (ActiveComponentVertices m y q.val) := by
      change Nat.card (ActiveComponentVertices m y q.val) ≤ Nat.card G.edgeSet + 1 at hh
      omega
    exact hn ((SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hc,heq⟩).isAcyclic
  have he' : Nat.card (ActiveComponentVertices m y q.val) ≤ G.edgeSet.ncard :=
    by simpa [Set.ncard_def] using he
  change (componentPlacements m y q.val).card + 2 * G.edgeSet.ncard ≤ _ at h
  unfold positionBudget
  omega

include C in
theorem component_tree_two_leaves_with_two_nonstatic_faces (q : ActivePairClasses m y)
    [Nontrivial (ActiveComponentVertices m y q.val)]
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (ha : (componentPairGraph m y q.val).IsAcyclic) :
    ∃ a b : ActiveComponentVertices m y q.val, a ≠ b ∧
       (staticIncidentFaces m y a.val).card = 1 ∧ (staticIncidentFaces m y b.val).card = 1 ∧
       2 ≤ (nonstaticIncidentFaces m y a.val).card ∧ 2 ≤ (nonstaticIncidentFaces m y b.val).card := by
  classical
  let G := componentPairGraph m y q.val
  have htree : G.IsTree := (SimpleGraph.isTree_iff G).mpr
    ⟨componentPairGraph_connected m y C q,ha⟩
  obtain ⟨a,b,hab,hda,hdb⟩ := htree.exists_ne_and_degree_eq_one
  have hcard (e : ActiveComponentVertices m y q.val) :
      (staticIncidentFaces m y e.val).card = G.degree e := by
    have h := Fintype.card_congr (componentNeighborsEquivStaticFaces m y C q.val e)
    rw [Fintype.card_coe] at h
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def, Set.toFinset_card]
    exact h.symm
  have hca := (hcard a).trans hda
  have hcb := (hcard b).trans hdb
  have hea := static_nonstatic_incident_partition m y a.val
  have heb := static_nonstatic_incident_partition m y b.val
  have h3a := hdeg a
  have h3b := hdeg b
  exact ⟨a,b,hab,hca,hcb,by omega,by omega⟩

#print axioms component_positions_le_budget_add_four
#print axioms component_positions_le_budget_add_two_of_cycle
#print axioms component_tree_two_leaves_with_two_nonstatic_faces

#print axioms componentPairGraph_connected
#print axioms componentNeighborsEquivStaticFaces
#print axioms component_placement_cap

#print axioms realPair_pairFace_unique
#print axioms pairFace_mate_unique
#print axioms pairNeighborsEquivStaticFaces
end PairGraph

section CycleAccounting
variable {I Row : Type*} [Fintype I] [DecidableEq I] [DecidableEq Row]

noncomputable def repeatedRowPairs (old : I → Finset Row) : Finset (Sigma (fun _ : I => Row)) :=
  Finset.univ.sigma old

omit [DecidableEq Row] in
/-- Each distinct witness is charged once, at its later endpoint. -/
theorem cycle_witness_repetitions (next : I ≃ I) (last : I)
    (w : I → Row) (hw : Function.Injective w) (old : I → Finset Row)
    (hl : w last ∈ old last) (h : ∀ i, i ≠ last → w i ∈ old (next i)) :
    Fintype.card I ≤ ∑ i, (old i).card := by
  classical
  let charge (i : I) : Sigma (fun _ : I => Row) :=
    ⟨if i = last then last else next i,w i⟩
  have H : (Finset.univ : Finset I).card ≤ (repeatedRowPairs old).card := by
    apply Finset.card_le_card_of_injOn charge
    · intro i _
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change w i ∈ old (if i = last then last else next i)
      by_cases hi : i = last
      · subst i
        simpa using hl
      · simpa [hi] using h i hi
    · intro i _ j _ he
      exact hw (congrArg Sigma.snd he)
  simpa only [Finset.card_univ,repeatedRowPairs,Finset.card_sigma] using H

/-- If the last component has no new row, count every row there once and
    only the witnesses charged at other vertices elsewhere. The two
    witnesses charged at the last vertex are not counted a second time. -/
theorem cycle_last_exhausted_repetitions (next : I ≃ I) (last : I)
    (hloop : next last ≠ last) (w : I → Row) (hw : Function.Injective w)
    (support old : I → Finset Row)
    (h : ∀ i, i ≠ last → w i ∈ old (next i))
    (hex : support last ⊆ old last) :
    Fintype.card I - 2 + (support last).card ≤ ∑ i, (old i).card := by
  classical
  let p := next.symm last
  have hp : p ≠ last := fun hp => hloop ((congrArg next hp).symm.trans (next.apply_symm_apply _))
  let O : Finset I := (Finset.univ.erase last).erase p
  let W : Finset (Sigma (fun _ : I => Row)) := O.image (fun i => ⟨next i,w i⟩)
  let L : Finset (Sigma (fun _ : I => Row)) := ({last} : Finset I).sigma support
  have hO : O.card = Fintype.card I - 2 := by
    dsimp [O]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ last),Finset.card_univ]
    omega
  have hW : W.card = O.card :=
    Finset.card_image_of_injective _ (fun _ _ he => hw (congrArg Sigma.snd he))
  have hL : L.card = (support last).card := by simp [L,Finset.card_sigma]
  have hWsub : W ⊆ repeatedRowPairs old := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1⟩
  have hLsub : L ⊆ repeatedRowPairs old := by
    rintro ⟨i,row⟩ hi
    obtain ⟨hh,hm⟩ := Finset.mem_sigma.mp hi
    have he : i = last := Finset.mem_singleton.mp hh
    subst i
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hex hm⟩
  have hdis : Disjoint W L := by
    rw [Finset.disjoint_left]
    intro z hz hzl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have ht : next i = last := Finset.mem_singleton.mp (Finset.mem_sigma.mp hzl).1
    have hp' : i = p := next.injective (ht.trans (next.apply_symm_apply _).symm)
    exact (Finset.mem_erase.mp hi).1 hp'
  have hb := Finset.card_le_card (Finset.union_subset hWsub hLsub)
  rw [Finset.card_union_of_disjoint hdis,hW,hO,hL,repeatedRowPairs,Finset.card_sigma] at hb
  exact hb

/-- The arithmetic from the actual charges. The last vertex is chosen with
    positive budget if the cycle has any. Zero budget may cost one unit. -/
theorem cycle_rank_payment {k b dsum rsum repeats : ℕ}
    (hk : 2 ≤ k) (hd : dsum + repeats ≤ b + 3*k)
    (hrep : k ≤ repeats) (hr : k - 1 ≤ rsum)
    (hex : rsum < k → repeats ≥ k + 1)
    (hex' : rsum < k → 0 < b → repeats ≥ k + 2) :
    dsum ≤ 2 * rsum + b + (if b = 0 then 1 else 0) := by
  by_cases h : k ≤ rsum
  · split <;> omega
  · have ht := hex (by omega)
    by_cases hz : b = 0
    · simp [hz]; omega
    · have hp := hex' (by omega) (by omega)
      simp [hz]; omega

#print axioms cycle_witness_repetitions
#print axioms cycle_last_exhausted_repetitions
#print axioms cycle_rank_payment
end CycleAccounting

section OrderedCycle
variable {I Row : Type*} [Fintype I] [LinearOrder I] [DecidableEq Row]
noncomputable def earlierRows (supp : I → Finset Row) (prior : Finset Row) (i : I) : Finset Row :=
  prior ∪ (Finset.univ.filter (fun j => j < i)).biUnion supp
noncomputable def cycleNewRows (supp : I → Finset Row) (prior : Finset Row) (i : I) : Finset Row :=
  supp i \ earlierRows supp prior i
noncomputable def cycleOldRows (supp : I → Finset Row) (prior : Finset Row) (i : I) : Finset Row :=
  supp i ∩ earlierRows supp prior i

/-- Pay a cycle in cyclic order, using only genuine new rows and charging
    each repeated witness at its later endpoint. -/
theorem ordered_cycle_rank_payment (next : I ≃ I) (last : I)
    (hk : 2 ≤ Fintype.card I)
    (hup : ∀ i, i ≠ last → i < next i) (hwrap : next last < last)
    (supp : I → Finset Row) (prior : Finset Row) (b r : I → ℕ)
    (w : I → Row) (hw : Function.Injective w)
    (ht : ∀ i, w i ∈ supp i ∧ w i ∈ supp (next i))
    (he : ∀ i j, w i ∈ supp j → j = i ∨ j = next i)
    (hprior : ∀ i, w i ∉ prior)
    (hs : ∀ i, (supp i).card = b i + 3)
    (hr : ∀ i, (cycleNewRows supp prior i).Nonempty → 1 ≤ r i)
    (hbl : 0 < ∑ i, b i → 0 < b last) :
    (∑ i, (cycleNewRows supp prior i).card) ≤
      2 * (∑ i, r i) + (∑ i, b i) + (if (∑ i, b i) = 0 then 1 else 0) := by
  classical
  let old := cycleOldRows supp prior
  let fresh := cycleNewRows supp prior
  have hold (i : I) (hi : i ≠ last) : w i ∈ old (next i) := by
    refine Finset.mem_inter.mpr ⟨(ht i).2,?_⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hup i hi⟩,(ht i).1⟩))
  have hlast : w last ∈ old last := by
    refine Finset.mem_inter.mpr ⟨(ht last).1,?_⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨next last,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwrap⟩,(ht last).2⟩))
  have hrank (i : I) (hi : i ≠ last) : 1 ≤ r i := by
    apply hr i
    refine ⟨w i,Finset.mem_sdiff.mpr ⟨(ht i).1,?_⟩⟩
    intro hh
    rcases Finset.mem_union.mp hh with hp | hp
    · exact hprior i hp
    · obtain ⟨j,hj,hsj⟩ := Finset.mem_biUnion.mp hp
      have hjlt := (Finset.mem_filter.mp hj).2
      rcases he i j hsj with rfl | rfl
      · exact lt_irrefl _ hjlt
      · exact (not_lt_of_ge (le_of_lt (hup i hi))) hjlt
  have hsumr : Fintype.card I - 1 + r last ≤ ∑ i, r i := by
    have h1 : (Finset.univ.erase last : Finset I).card ≤ ∑ i ∈ Finset.univ.erase last, r i := by
      rw [← show (∑ _i ∈ Finset.univ.erase last, 1) = (Finset.univ.erase last).card by simp]
      exact Finset.sum_le_sum (fun i hi => hrank i (Finset.mem_erase.mp hi).1)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at h1
    have h2 := Finset.sum_erase_add Finset.univ r (Finset.mem_univ last)
    omega
  have hrep := cycle_witness_repetitions next last w hw old hlast hold
  have hsumd : (∑ i, (fresh i).card) + (∑ i, (old i).card) =
      (∑ i, b i) + 3 * Fintype.card I := by
    rw [← Finset.sum_add_distrib, ← show (∑ _i : I, 3) = 3 * Fintype.card I by simp [Nat.mul_comm],
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (supp i \ earlierRows supp prior i).card + (supp i ∩ earlierRows supp prior i).card = _
    rw [add_comm,Finset.card_inter_add_card_sdiff,hs]
  have extra (h : (∑ i, r i) < Fintype.card I) :
      Fintype.card I + 1 + b last ≤ ∑ i, (old i).card := by
    have hrl : r last = 0 := by omega
    have hf : ¬ (fresh last).Nonempty := fun hh => (by have h := hr last hh; omega)
    have hx : supp last ⊆ old last := by
      intro f hf'
      refine Finset.mem_inter.mpr ⟨hf',?_⟩
      by_contra hno
      exact hf ⟨f,Finset.mem_sdiff.mpr ⟨hf',hno⟩⟩
    have ht := cycle_last_exhausted_repetitions next last (ne_of_lt hwrap) w hw supp old hold hx
    rw [hs last] at ht
    omega
  exact cycle_rank_payment hk hsumd.le hrep (by omega)
    (fun h => by have hx := extra h; omega)
    (fun h hpos => by have hx := extra h; have hy := hbl hpos; omega)

#print axioms ordered_cycle_rank_payment
end OrderedCycle

section LocalDeficit
/-- Pure local classification: once single positions certify rank two,
    an unpaid rank-one component uses every available position and has
    exactly one extra position over its new-row count. -/
theorem unpaid_positions_exact {P R : Type*} [DecidableEq P] [DecidableEq R]
    (all used : Finset P) (rows : Finset R) (row : P → R) (b rk : ℕ)
    (hs : used ⊆ all) (himage : used.image row = rows)
    (hcap : all.card ≤ b + 4)
    (hzero : rk = 0 → rows.card = 0)
    (hsingle : Set.InjOn row ↑used → 2 ≤ rk)
    (hunpaid : 2 * rk + b < rows.card) :
    rk = 1 ∧ rows.card = b + 3 ∧ used = all ∧ all.card = b + 4 := by
  have huc : used.card ≤ all.card := Finset.card_le_card hs
  have hd : rows.card ≤ used.card := himage ▸ Finset.card_image_le
  have hrk : rk = 1 := by
    by_cases hz : rk = 0
    · have h := hzero hz
      omega
    · omega
  have hstrict : rows.card < used.card := by
    by_contra! h0
    have hEq : (used.image row).card = used.card := by rw [himage]; omega
    have h2 := hsingle (Finset.card_image_iff.mp hEq)
    omega
  have hu : used.card = all.card := by omega
  exact ⟨hrk,by omega,Finset.eq_of_subset_of_card_le hs hu.ge,by omega⟩

theorem unique_double_row_of_one_extra_slot {P R : Type*} [DecidableEq P] [DecidableEq R]
    (slots : Finset P) (rows : Finset R) (row : P → R)
    (himage : slots.image row = rows) (hcard : slots.card = rows.card + 1) :
    ∃ d ∈ rows, (slots.filter (fun p => row p = d)).card = 2 ∧
       ∀ e ∈ rows, e ≠ d → (slots.filter (fun p => row p = e)).card = 1 := by
  classical
  let n (e : R) := (slots.filter (fun p => row p = e)).card
  have hp (e : R) (he : e ∈ rows) : 1 ≤ n e := by
    rw [← himage] at he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hsum : (∑ e ∈ rows, (n e - 1)) = 1 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := slots) (t := rows) (f := row)
      (fun p hp => himage ▸ Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    change slots.card = ∑ e ∈ rows, n e at h
    have hs : (∑ e ∈ rows, ((n e - 1) + 1)) = ∑ e ∈ rows, n e :=
      Finset.sum_congr rfl (fun e he => Nat.sub_add_cancel (hp e he))
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at hs
    omega
  have hex : ∃ d ∈ rows, 0 < n d - 1 := by
    by_contra! hn
    have hh : ∑ e ∈ rows, (n e - 1) = 0 :=
      Finset.sum_eq_zero (fun e he => Nat.eq_zero_of_le_zero (hn e he))
    omega
  obtain ⟨d,hd,hnd⟩ := hex
  have hs := Finset.sum_erase_add rows (fun e => n e - 1) hd
  rw [hsum] at hs
  have hez : ∑ e ∈ rows.erase d, (n e - 1) = 0 := by omega
  have he1 := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => Nat.zero_le (n e - 1))).mp hez
  refine ⟨d,hd,?_⟩
  change n d = 2 ∧ _
  constructor
  · omega
  · intro e he hne
    have h := he1 e (Finset.mem_erase.mpr ⟨hne,he⟩)
    have h1 := hp e he
    change n e = 1
    omega

#print axioms unpaid_positions_exact
#print axioms unique_double_row_of_one_extra_slot
end LocalDeficit

end StrictHeronHall
