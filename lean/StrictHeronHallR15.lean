import StrictHeronHallR14
open scoped BigOperators
namespace StrictHeronHall

section ActualPositions
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)

abbrev CanonicalRows := CompressedIndex m y (allTripleRoots m y)
abbrev ComponentSlot := Sigma (fun _ : CanonicalRows m y => Sigma (fun _ : S => S))

def slotRow (p : ComponentSlot m y) : CanonicalRows m y := p.fst

def slotPair (p : ComponentSlot m y) : S × S := (p.snd.snd,p.snd.fst)

/-- Before compression, keep every nonstatic incidence of an active
    component, counted by the pair (physical edge label, original face). -/
noncomputable def rawComponentSlots (q : PairComponent m y) : Finset (S × S) := by
  classical
  exact Finset.univ.biUnion (fun a : ActiveComponentVertices m y q =>
    (nonstaticIncidentFaces m y a.val).image (Prod.mk a.val))

noncomputable def usedComponentSlots (q : PairComponent m y) (N : Finset (CanonicalRows m y)) :
    Finset (ComponentSlot m y) := by
  classical
  exact (componentPlacements m y q).filter (fun p => p.fst ∈ N)

theorem mem_rawComponentSlots (q : PairComponent m y) (a f : S) :
    (a,f) ∈ rawComponentSlots m y q ↔
      InActiveComponent m y q a ∧ m a ∈ faceEdges f.val ∧ ¬ IsStaticFace m y f := by
  classical
  unfold rawComponentSlots
  constructor
  · intro h
    obtain ⟨a',_,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f',hf,he⟩ := Finset.mem_image.mp he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    obtain ⟨_,h3,h4⟩ := Finset.mem_filter.mp hf
    exact ⟨h1 ▸ a'.property,h1 ▸ h2 ▸ h3,h2 ▸ h4⟩
  · rintro ⟨ha,hf,hs⟩
    exact Finset.mem_biUnion.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,hs⟩,rfl⟩⟩

theorem mem_componentPlacements_iff (q : PairComponent m y) (p : ComponentSlot m y) :
    p ∈ componentPlacements m y q ↔
      InActiveComponent m y q p.snd.snd ∧ p.snd ∈ compressedPositions m y _ p.fst := by
  classical
  unfold componentPlacements
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ha
    exact ⟨h2.symm ▸ a.property,(Finset.mem_sigma.mp h1).2⟩
  · rintro ⟨h,hp⟩
    exact Finset.mem_biUnion.mpr ⟨⟨p.snd.snd,h⟩,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩⟩

theorem mem_usedComponentSlots_iff (q : PairComponent m y) (N : Finset (CanonicalRows m y))
    (p : ComponentSlot m y) :
    p ∈ usedComponentSlots m y q N ↔
      InActiveComponent m y q p.snd.snd ∧ p.snd ∈ compressedPositions m y _ p.fst ∧ p.fst ∈ N := by
  classical
  simp [usedComponentSlots,mem_componentPlacements_iff,and_assoc]

theorem slotPair_injOn_used (q : PairComponent m y) (N : Finset (CanonicalRows m y)) :
    Set.InjOn (slotPair m y) ↑(usedComponentSlots m y q N) := by
  rintro ⟨i,⟨f,a⟩⟩ hi ⟨j,⟨g,b⟩⟩ hj he
  obtain ⟨ha,hf⟩ := Prod.mk.inj he
  change a = b at ha
  change f = g at hf
  subst b
  subst g
  have he := canonical_position_rows_distinct m y i j ⟨f,a⟩ ⟨f,a⟩
    ((mem_usedComponentSlots_iff m y q N _).mp hi).2.1
    ((mem_usedComponentSlots_iff m y q N _).mp hj).2.1 rfl
  rw [he]

include C in
theorem used_slots_image_subset_raw (q : PairComponent m y) (N : Finset (CanonicalRows m y)) :
    (usedComponentSlots m y q N).image (slotPair m y) ⊆ rawComponentSlots m y q := by
  rintro ⟨a,f⟩ h
  obtain ⟨⟨i,⟨g,b⟩⟩,hi,he⟩ := Finset.mem_image.mp h
  obtain ⟨hb,hf⟩ := Prod.mk.inj he
  change b = a at hb
  change g = f at hf
  subst b
  subst g
  obtain ⟨hq,hp,_⟩ := (mem_usedComponentSlots_iff m y q N _).mp hi
  exact (mem_rawComponentSlots m y q a f).mpr ⟨hq,
    compressedPositions_incident m y _ i ⟨f,a⟩ hp,canonical_position_face_not_static m y C i ⟨f,a⟩ hp⟩

theorem rawComponentSlots_card (q : PairComponent m y) :
    (rawComponentSlots m y q).card = (by classical exact ∑ a : ActiveComponentVertices m y q,
      (nonstaticIncidentFaces m y a.val).card) := by
  classical
  unfold rawComponentSlots
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun a _ =>
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2))
  · intro a _ b _ hne
    change Disjoint ((nonstaticIncidentFaces m y a.val).image (Prod.mk a.val))
      ((nonstaticIncidentFaces m y b.val).image (Prod.mk b.val))
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨g,_,hh⟩ := Finset.mem_image.mp hp'
    exact hne (Subtype.ext (Prod.mk.inj hh).1.symm)

include C in
theorem raw_component_slot_count (q : PairComponent m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q, 3 ≤ localEdgeDegree faceEdges S (m a.val)) :
    (rawComponentSlots m y q).card + 2 * (componentPairGraph m y q).edgeSet.ncard =
      3 * Nat.card (ActiveComponentVertices m y q) + vertexSurplus m y q := by
  classical
  let G := componentPairGraph m y q
  have hs (a : ActiveComponentVertices m y q) : (staticIncidentFaces m y a.val).card = G.degree a := by
    have h := Fintype.card_congr (componentNeighborsEquivStaticFaces m y C q a)
    rw [Fintype.card_coe] at h
    rw [← G.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_def,Set.toFinset_card]
    exact h.symm
  have hhand := G.sum_degrees_eq_twice_card_edges
  rw [show G.edgeFinset.card = G.edgeSet.ncard from (Set.ncard_eq_toFinset_card' G.edgeSet).symm] at hhand
  have hterm (a : ActiveComponentVertices m y q) :
      (nonstaticIncidentFaces m y a.val).card + G.degree a =
        3 + (localEdgeDegree faceEdges S (m a.val) - 3) := by
    have h := static_nonstatic_incident_partition m y a.val
    rw [hs] at h
    have h3 := hdeg a
    omega
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (ActiveComponentVertices m y q))) rfl
    (fun a _ => hterm a)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← rawComponentSlots_card,hhand] at h
  have hV : (∑ _a : ActiveComponentVertices m y q, 3) =
      3 * Nat.card (ActiveComponentVertices m y q) := by
    simp [Nat.card_eq_fintype_card,Nat.mul_comm]
  rw [hV] at h
  exact h

include C in
theorem raw_component_cap (q : ActivePairClasses m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val)) :
    (rawComponentSlots m y q.val).card ≤ positionBudget m y q.val + 4 := by
  have h := raw_component_slot_count m y C q.val hdeg
  have hc := (componentPairGraph_connected m y C q).card_vert_le_card_edgeSet_add_one
  have hc' : Nat.card (ActiveComponentVertices m y q.val) ≤
     (componentPairGraph m y q.val).edgeSet.ncard + 1 := by simpa [Set.ncard_def] using hc
  unfold positionBudget
  omega

include C in
theorem at_most_one_raw_slot_missing (q : ActivePairClasses m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (N : Finset (CanonicalRows m y)) (hN : N.card = positionBudget m y q.val + 3 ∨
      positionBudget m y q.val + 3 ≤ N.card)
    (hsurj : ∀ i ∈ N, ∃ z ∈ compressedPositions m y _ i, InActiveComponent m y q.val z.snd) :
    ((rawComponentSlots m y q.val) \ (usedComponentSlots m y q.val N).image (slotPair m y)).card ≤ 1 := by
  classical
  let U := usedComponentSlots m y q.val N
  let B := rawComponentSlots m y q.val
  have hU : N ⊆ U.image (slotRow m y) := by
    intro i hi
    obtain ⟨z,hz,hq⟩ := hsurj i hi
    exact Finset.mem_image.mpr ⟨⟨i,z⟩,(mem_usedComponentSlots_iff m y q.val N _).mpr
      ⟨hq,hz,hi⟩,rfl⟩
  have hu := (Finset.card_le_card hU).trans Finset.card_image_le
  have hx := Finset.card_image_iff.mpr (slotPair_injOn_used m y q.val N)
  have ht := raw_component_cap m y C q hdeg
  have hd := Finset.card_sdiff_add_card_eq_card (used_slots_image_subset_raw m y C q.val N)
  have hnn : positionBudget m y q.val + 3 ≤ N.card := hN.elim (fun h => h.ge) id
  change N.card ≤ U.card at hu
  change (U.image (slotPair m y)).card = U.card at hx
  change B.card ≤ positionBudget m y q.val + 4 at ht
  change (B \ U.image (slotPair m y)).card + (U.image (slotPair m y)).card = B.card at hd
  change (B \ U.image (slotPair m y)).card ≤ 1
  omega


include C in
theorem one_edge_visible_except_one_face (q : ActivePairClasses m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (hacyclic : (componentPairGraph m y q.val).IsAcyclic)
    (N : Finset (CanonicalRows m y))
    (hmiss : ((rawComponentSlots m y q.val) \ (usedComponentSlots m y q.val N).image (slotPair m y)).card ≤ 1) :
    ∃ (a : ActiveComponentVertices m y q.val) (f₀ : S), ∀ f : S,
      f ≠ f₀ → m a.val ∈ faceEdges f.val →
      (a.val,f) ∈ (usedComponentSlots m y q.val N).image (slotPair m y) := by
  classical
  let seen := (usedComponentSlots m y q.val N).image (slotPair m y)
  let miss := rawComponentSlots m y q.val \ seen
  have hmiss' : miss.card ≤ 1 := hmiss
  by_cases hN : Nontrivial (ActiveComponentVertices m y q.val)
  · let := hN
    obtain ⟨a,b,hab,ha,hb,_,_⟩ := component_tree_two_leaves_with_two_nonstatic_faces m y C q hdeg hacyclic
    have hv (c : ActiveComponentVertices m y q.val)
        (hc : (staticIncidentFaces m y c.val).card = 1)
        (hf : ∀ f, (c.val,f) ∉ miss) :
        ∃ f₀ : S, ∀ f ≠ f₀, m c.val ∈ faceEdges f.val → (c.val,f) ∈ seen := by
      obtain ⟨f₀,hf₀⟩ := Finset.card_eq_one.mp hc
      refine ⟨f₀,fun f hne hf' => ?_⟩
      have hns : ¬ IsStaticFace m y f := fun hs => by
        have hh' := (mem_staticIncidentFaces m y c.val f).mpr ⟨hf',hs⟩
        rw [hf₀,Finset.mem_singleton] at hh'
        exact hne hh'
      have hraw := (mem_rawComponentSlots m y q.val c.val f).mpr ⟨c.property,hf',hns⟩
      by_contra hno
      exact hf f (Finset.mem_sdiff.mpr ⟨hraw,hno⟩)
    by_cases hx : ∃ f, (a.val,f) ∈ miss
    · obtain ⟨f,hf⟩ := hx
      have hnone (g : S) : (b.val,g) ∉ miss := by
        intro hg
        have h := Finset.card_le_one_iff.mp hmiss' hf hg
        exact hab (Subtype.ext (congrArg Prod.fst h))
      obtain ⟨f₀,hh⟩ := hv b hb hnone
      exact ⟨b,f₀,hh⟩
    · obtain ⟨f₀,hh⟩ := hv a ha (fun f h => hx ⟨f,h⟩)
      exact ⟨a,f₀,hh⟩
  · obtain ⟨a,ha,hq⟩ := q.property
    let c : ActiveComponentVertices m y q.val := ⟨a,ha,hq⟩
    have hn (f : S) (hf : m a ∈ faceEdges f.val) : ¬ IsStaticFace m y f := by
      intro hs
      obtain ⟨d,h⟩ := active_static_incident_has_mate m y C
        ((mem_staticIncidentFaces m y a f).mpr ⟨hf,hs⟩) ha
      obtain ⟨e,he,had,hac,hd,haf,hdf⟩ := h
      have hp := pairFace_of_two_active m y C he had hac hd haf hdf
      let v : ActiveComponentVertices m y q.val := ⟨d,hd,(pairComponent_eq_of_realPair m y hp).symm.trans hq⟩
      exact hN ⟨⟨c,v,fun h => had (congrArg Subtype.val h)⟩⟩
    by_cases hm : ∃ f, (a,f) ∈ miss
    · obtain ⟨f₀,hf₀⟩ := hm
      refine ⟨c,f₀,fun f hf hinc => ?_⟩
      by_contra hno
      have hraw := (mem_rawComponentSlots m y q.val a f).mpr ⟨c.property,hinc,hn f hinc⟩
      have hmem : (a,f) ∈ miss := Finset.mem_sdiff.mpr ⟨hraw,hno⟩
      exact hf (congrArg Prod.snd (Finset.card_le_one_iff.mp hmiss' hmem hf₀))
    · refine ⟨c,a,fun f _ hinc => ?_⟩
      by_contra hno
      have hraw := (mem_rawComponentSlots m y q.val a f).mpr ⟨c.property,hinc,hn f hinc⟩
      exact hm ⟨f,Finset.mem_sdiff.mpr ⟨hraw,hno⟩⟩

include C in
theorem rank_two_if_many_single_positions
    {K : Type*} [Field K] (A : HP (Finset V) →+* K) (hprim : PrimitivePolyVector y)
    (hA : Function.Injective A) (l : S → HP (Finset V))
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : ActivePairClasses m y) (hq : RetainedComponent m y q.val)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (N : Finset (CanonicalRows m y))
    (hN : positionBudget m y q.val + 3 ≤ N.card)
    (hsurj : ∀ i ∈ N, ∃ z ∈ compressedPositions m y _ i, InActiveComponent m y q.val z.snd)
    (hinj : Set.InjOn (slotRow m y) ↑(usedComponentSlots m y q.val N))
    (s t : K) (h : ∀ i ∈ N,
      s * compressedTranslation m y A l (allTripleRoots m y) q.val i +
      t * compressedScaling m y A l (allTripleRoots m y) q.val i = 0) :
    s = 0 ∧ t = 0 := by
  classical
  have hac : (componentPairGraph m y q.val).IsAcyclic := by
    by_contra hn
    have hcap := component_positions_le_budget_add_two_of_cycle m y C q hdeg hn
    have hsub : N ⊆ (componentPlacements m y q.val).image Sigma.fst := by
      intro i hi
      obtain ⟨z,hz,hqz⟩ := hsurj i hi
      exact Finset.mem_image.mpr ⟨⟨i,z⟩,(mem_componentPlacements_iff m y q.val _).mpr ⟨hqz,hz⟩,rfl⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  obtain ⟨a,f₀,ha⟩ := one_edge_visible_except_one_face m y C q hdeg hac N
    (at_most_one_raw_slot_missing m y C q hdeg N (Or.inr hN) hsurj)
  apply compressed_responses_independent_via_single_edge_positions m y C A hprim hA l hl hln _
    q.val hq a.val f₀ a.property.1 N ?_ s t h
  intro f hf hinc
  obtain ⟨⟨i,⟨g,b⟩⟩,hi,he⟩ := Finset.mem_image.mp (ha f hf hinc)
  obtain ⟨hb,hg⟩ := Prod.mk.inj he
  change b = a.val at hb
  change g = f at hg
  subst b
  subst g
  obtain ⟨h1,h2,h3⟩ := (mem_usedComponentSlots_iff m y q.val N _).mp hi
  refine ⟨i,h3,h2,h1,?_⟩
  intro p hp1 hp2
  have hp := (mem_usedComponentSlots_iff m y q.val N (⟨i,p⟩ : ComponentSlot m y)).mpr
    ⟨hp2,hp1,h3⟩
  exact congrArg (fun z : ComponentSlot m y => z.snd) (hinj hp hi rfl)

#print axioms one_edge_visible_except_one_face
#print axioms rank_two_if_many_single_positions

#print axioms slotPair_injOn_used
#print axioms raw_component_slot_count
#print axioms at_most_one_raw_slot_missing
end ActualPositions

section Deficit
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

noncomputable def componentResponseSupport (l : S → HP (Finset V)) (q : PairComponent m y) :
    Finset (CanonicalRows m y) := by
  classical
  exact Finset.univ.filter (fun i => compressedTranslation m y A l (allTripleRoots m y) q i ≠ 0 ∨
    compressedScaling m y A l (allTripleRoots m y) q i ≠ 0)

theorem mem_componentResponseSupport (l : S → HP (Finset V)) (q : PairComponent m y)
    (i : CanonicalRows m y) :
    i ∈ componentResponseSupport m y A l q ↔
      compressedTranslation m y A l (allTripleRoots m y) q i ≠ 0 ∨
      compressedScaling m y A l (allTripleRoots m y) q i ≠ 0 := by
  classical
  simp [componentResponseSupport]

theorem response_support_has_position (l : S → HP (Finset V)) (q : PairComponent m y)
    (hq : RetainedComponent m y q) (i : CanonicalRows m y) (h : i ∈ componentResponseSupport m y A l q) :
    ∃ z ∈ compressedPositions m y (allTripleRoots m y) i, InActiveComponent m y q z.snd := by
  classical
  by_contra! hn
  have ⟨ht,hs⟩ := compressed_responses_zero_without_position m y A l _ q hq i hn
  exact ((mem_componentResponseSupport m y A l q i).mp h).elim (fun hc => hc ht) (fun hc => hc hs)

/-- The two responses projected to the new rows only. -/
noncomputable def newResponsePair (l : S → HP (Finset V)) (q : PairComponent m y)
    (N : Finset (CanonicalRows m y)) : Fin 2 → (↥N → K) :=
  ![(fun i : ↥N => compressedTranslation m y A l (allTripleRoots m y) q i.val),
    (fun i : ↥N => compressedScaling m y A l (allTripleRoots m y) q i.val)]

noncomputable def newResponseRank (l : S → HP (Finset V)) (q : PairComponent m y)
    (N : Finset (CanonicalRows m y)) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range (newResponsePair m y A l q N)))

theorem new_response_rank_zero_no_rows (l : S → HP (Finset V)) (q : PairComponent m y)
    (N : Finset (CanonicalRows m y)) (hN : N ⊆ componentResponseSupport m y A l q)
    (h : newResponseRank m y A l q N = 0) : N.card = 0 := by
  classical
  let v := newResponsePair m y A l q N
  have hspan : Submodule.span K (Set.range v) = ⊥ := Submodule.finrank_eq_zero.mp h
  have hv (j : Fin 2) : v j = 0 := by
    have hh := Submodule.subset_span (R := K) (Set.mem_range_self (f := v) j)
    rw [hspan] at hh
    simpa using hh
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have h0 := congrFun (hv 0) ⟨i,hi⟩
  have h1 := congrFun (hv 1) ⟨i,hi⟩
  exact ((mem_componentResponseSupport m y A l q i).mp (hN hi)).elim (fun h => h h0) (fun h => h h1)

theorem new_response_rank_two_of_independence (l : S → HP (Finset V)) (q : PairComponent m y)
    (N : Finset (CanonicalRows m y))
    (h : ∀ s t : K, (∀ i ∈ N, s * compressedTranslation m y A l (allTripleRoots m y) q i +
      t * compressedScaling m y A l (allTripleRoots m y) q i = 0) → s = 0 ∧ t = 0) :
    newResponseRank m y A l q N = 2 := by
  classical
  let v := newResponsePair m y A l q N
  have hh : LinearIndependent K v := by
    rw [linearIndependent_fin2]
    constructor
    · intro hz
      have h0 := h 0 1 (fun i hi => by
        have he := congrFun hz ⟨i,hi⟩
        change compressedScaling m y A l (allTripleRoots m y) q i = 0 at he
        simp [he])
      exact one_ne_zero h0.2
    · intro a ha
      have h0 := h (-1) a (fun i hi => by
        have he := congrFun ha ⟨i,hi⟩
        change a * compressedScaling m y A l (allTripleRoots m y) q i =
          compressedTranslation m y A l (allTripleRoots m y) q i at he
        linear_combination he)
      exact (neg_ne_zero.mpr one_ne_zero) h0.1
  exact (finrank_span_eq_card hh).trans (Fintype.card_fin 2)

include C in
theorem actual_unpaid_component_classification (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : ActivePairClasses m y) (hq : RetainedComponent m y q.val)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (N : Finset (CanonicalRows m y)) (hN : N ⊆ componentResponseSupport m y A l q.val)
    (hunpaid : 2 * newResponseRank m y A l q.val N + positionBudget m y q.val < N.card) :
    newResponseRank m y A l q.val N = 1 ∧ N.card = positionBudget m y q.val + 3 ∧
    usedComponentSlots m y q.val N = componentPlacements m y q.val ∧
    (componentPlacements m y q.val).card = positionBudget m y q.val + 4 ∧
    N = componentResponseSupport m y A l q.val := by
  classical
  let U := usedComponentSlots m y q.val N
  let P := componentPlacements m y q.val
  have hs : U ⊆ P := Finset.filter_subset _ _
  have hsurj (i : CanonicalRows m y) (hi : i ∈ N) :
      ∃ z ∈ compressedPositions m y _ i, InActiveComponent m y q.val z.snd :=
    response_support_has_position m y A l q.val hq i (hN hi)
  have himage : U.image (slotRow m y) = N := by
    ext i
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact ((mem_usedComponentSlots_iff m y q.val N _).mp hp).2.2
    · intro hi
      obtain ⟨z,hz,hqz⟩ := hsurj i hi
      exact Finset.mem_image.mpr ⟨⟨i,z⟩,(mem_usedComponentSlots_iff m y q.val N _).mpr ⟨hqz,hz,hi⟩,rfl⟩
  have hc := component_positions_le_budget_add_four m y C q hdeg
  have hbad := unpaid_positions_exact P U N (slotRow m y) (positionBudget m y q.val)
    (newResponseRank m y A l q.val N) hs himage hc (new_response_rank_zero_no_rows m y A l q.val N hN)
    (fun hi => by
      have hlarge : positionBudget m y q.val + 3 ≤ N.card := by
        have hz : newResponseRank m y A l q.val N ≠ 0 :=
          fun he => by have hh := new_response_rank_zero_no_rows m y A l q.val N hN he; omega
        omega
      exact (new_response_rank_two_of_independence m y A l q.val N
        (rank_two_if_many_single_positions m y C A hprim hA l hl hln q hq hdeg N
          hlarge hsurj hi)).symm.le) hunpaid
  obtain ⟨hr,hd,hu,hP⟩ := hbad
  refine ⟨hr,hd,hu,hP,Finset.Subset.antisymm hN ?_⟩
  intro i hi
  obtain ⟨z,hz,hqz⟩ := response_support_has_position m y A l q.val hq i hi
  have hp : (⟨i,z⟩ : ComponentSlot m y) ∈ P :=
    (mem_componentPlacements_iff m y q.val _).mpr ⟨hqz,hz⟩
  rw [← hu] at hp
  exact ((mem_usedComponentSlots_iff m y q.val N _).mp hp).2.2


noncomputable def positionsInComponent (q : PairComponent m y) (i : CanonicalRows m y) :
    Finset (Sigma (fun _ : S => S)) := by
  classical
  exact (compressedPositions m y _ i).filter (fun z => InActiveComponent m y q z.snd)

theorem mem_positionsInComponent (q : PairComponent m y) (i : CanonicalRows m y)
    (z : Sigma (fun _ : S => S)) :
    z ∈ positionsInComponent m y q i ↔
      z ∈ compressedPositions m y _ i ∧ InActiveComponent m y q z.snd := by
  classical
  simp [positionsInComponent]

theorem component_placement_row_fiber_card (q : PairComponent m y) (i : CanonicalRows m y) :
    (by classical exact ((componentPlacements m y q).filter
        (fun p => slotRow m y p = i)).card) = (positionsInComponent m y q i).card := by
  classical
  refine Finset.card_bij (fun (p : ComponentSlot m y) _ => p.snd) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
    have h := (mem_componentPlacements_iff m y q p).mp hm
    change p.fst = i at he
    exact (mem_positionsInComponent m y q i p.snd).mpr ⟨he ▸ h.2,h.1⟩
  · intro p hp r hr he
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hr).2
    change p.fst = i at h1
    change r.fst = i at h2
    exact Sigma.ext (h1.trans h2.symm) (heq_of_eq he)
  · intro z hz
    have h := (mem_positionsInComponent m y q i z).mp hz
    exact ⟨⟨i,z⟩,Finset.mem_filter.mpr ⟨(mem_componentPlacements_iff m y q _).mpr ⟨h.2,h.1⟩,rfl⟩,rfl⟩

include C in
theorem at_most_one_double_component_at_row (q r : PairComponent m y)
    (i : CanonicalRows m y)
    (hq : (positionsInComponent m y q i).card = 2)
    (hr : (positionsInComponent m y r i).card = 2) : q = r := by
  classical
  by_contra hne
  let Q := positionsInComponent m y q i
  let R := positionsInComponent m y r i
  have hdis : Disjoint Q R := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := ((mem_positionsInComponent m y q i z).mp hz).2.2
    have h2 := ((mem_positionsInComponent m y r i z).mp hz').2.2
    exact hne (h1.symm.trans h2)
  have hsub : Q ∪ R ⊆ compressedPositions m y _ i :=
    Finset.union_subset (fun z hz => ((mem_positionsInComponent m y q i z).mp hz).1)
      (fun z hz => ((mem_positionsInComponent m y r i z).mp hz).1)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,canonical_compressedPositions_card_three m y C] at h
  change Q.card = 2 at hq
  change R.card = 2 at hr
  omega

include C in
theorem double_row_has_unique_other_response (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0)
    (q : PairComponent m y) (i : CanonicalRows m y) (hq : (positionsInComponent m y q i).card = 2) :
    ∃ r : ActivePairClasses m y, r.val ≠ q ∧ RetainedComponent m y r.val ∧
      i ∈ componentResponseSupport m y A l r.val ∧
      (∀ t : PairComponent m y, RetainedComponent m y t →
        i ∈ componentResponseSupport m y A l t → t = q ∨ t = r.val) := by
  classical
  let P := compressedPositions m y (allTripleRoots m y) i
  let Q := positionsInComponent m y q i
  have hsub : Q ⊆ P := fun z hz => ((mem_positionsInComponent m y q i z).mp hz).1
  have hcard : (P \ Q).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    change P.card - Q.card = 1
    have hp : P.card = 3 := canonical_compressedPositions_card_three m y C i
    change Q.card = 2 at hq
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hcard
  have hzin : z ∈ P \ Q := hz.symm ▸ Finset.mem_singleton_self _
  obtain ⟨ha,hi⟩ := canonical_position_active_and_noninternal m y C i z (Finset.mem_sdiff.mp hzin).1
  let r : ActivePairClasses m y := ⟨pairComponent m y z.snd,⟨z.snd,ha,rfl⟩⟩
  have hne : r.val ≠ q := by
    intro hh
    exact (Finset.mem_sdiff.mp hzin).2 ((mem_positionsInComponent m y q i z).mpr
      ⟨(Finset.mem_sdiff.mp hzin).1,ha,hh⟩)
  have hret := retained_component_of_noninternal m y hi
  have hsingle : SingleComponentPosition m y (allTripleRoots m y) r.val i z := by
    refine ⟨(Finset.mem_sdiff.mp hzin).1,⟨ha,rfl⟩,?_⟩
    intro p hp hpr
    have hpq : p ∉ Q := fun hpq => hne (hpr.2.symm.trans ((mem_positionsInComponent m y q i p).mp hpq).2.2)
    exact Finset.mem_singleton.mp (hz ▸ Finset.mem_sdiff.mpr ⟨hp,hpq⟩)
  refine ⟨r,hne,hret,(mem_componentResponseSupport m y A l _ i).mpr
    (compressed_responses_nonzero_at_single_position m y C A hA l hln _ r.val hret i z hsingle),?_⟩
  intro t hret' ht
  obtain ⟨p,hp,htp⟩ := response_support_has_position m y A l t hret' i ht
  by_cases hpq : p ∈ Q
  · exact Or.inl (htp.2.symm.trans ((mem_positionsInComponent m y q i p).mp hpq).2.2)
  · have hpe := Finset.mem_singleton.mp (hz ▸ Finset.mem_sdiff.mpr ⟨hp,hpq⟩)
    subst p
    exact Or.inr htp.2.symm

include C in
theorem actual_unpaid_witness_row (hA : Function.Injective A) (hprim : PrimitivePolyVector y)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : ActivePairClasses m y) (hq : RetainedComponent m y q.val)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (N : Finset (CanonicalRows m y)) (hN : N ⊆ componentResponseSupport m y A l q.val)
    (hunpaid : 2 * newResponseRank m y A l q.val N + positionBudget m y q.val < N.card) :
    ∃ (i : CanonicalRows m y) (r : ActivePairClasses m y),
      i ∈ N ∧ r.val ≠ q.val ∧ RetainedComponent m y r.val ∧
      i ∈ componentResponseSupport m y A l r.val ∧ (positionsInComponent m y q.val i).card = 2 ∧
      (∀ t : PairComponent m y, RetainedComponent m y t →
        i ∈ componentResponseSupport m y A l t → t = q.val ∨ t = r.val) := by
  classical
  obtain ⟨_,hd,hu,hP,_⟩ := actual_unpaid_component_classification m y C A hA hprim l hl hln
    q hq hdeg N hN hunpaid
  let P := componentPlacements m y q.val
  have himage : P.image (slotRow m y) = N := by
    change (componentPlacements m y q.val).image (slotRow m y) = N
    rw [← hu]
    ext i
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact ((mem_usedComponentSlots_iff m y q.val N _).mp hp).2.2
    · intro hi
      obtain ⟨z,hz,hqz⟩ := response_support_has_position m y A l q.val hq i (hN hi)
      exact Finset.mem_image.mpr ⟨⟨i,z⟩,(mem_usedComponentSlots_iff m y q.val N _).mpr
        ⟨hqz,hz,hi⟩,rfl⟩
  have hc : P.card = N.card + 1 := by
    change P.card = _ at hP
    omega
  obtain ⟨i,hi,hdbl,_⟩ := unique_double_row_of_one_extra_slot P N (slotRow m y) himage hc
  have hd' : (positionsInComponent m y q.val i).card = 2 :=
    (component_placement_row_fiber_card m y q.val i).symm.trans hdbl
  obtain ⟨r,hne,hr,hs,hex⟩ := double_row_has_unique_other_response m y C A hA l
    (fun f h => hln f (hA (h.trans A.map_zero.symm))) q.val i hd'
  exact ⟨i,r,hi,hne,hr,hs,hd',hex⟩


/-- Static definition of a component that asks for extra payment.
    Its response support is taken before any earlier rows are discarded. -/
abbrev GloballyUnpaid (l : S → HP (Finset V)) (q : ActivePairClasses m y) : Prop :=
  2 * newResponseRank m y A l q.val (componentResponseSupport m y A l q.val) +
    positionBudget m y q.val < (componentResponseSupport m y A l q.val).card

include C in
theorem unpaid_is_global_and_uses_entire_support (hA : Function.Injective A) (hprim : PrimitivePolyVector y)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : ActivePairClasses m y) (hq : RetainedComponent m y q.val)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (N : Finset (CanonicalRows m y)) (hN : N ⊆ componentResponseSupport m y A l q.val)
    (hu : 2 * newResponseRank m y A l q.val N + positionBudget m y q.val < N.card) :
    N = componentResponseSupport m y A l q.val ∧ GloballyUnpaid m y A l q := by
  have he := (actual_unpaid_component_classification m y C A hA hprim l hl hln q hq hdeg N hN hu).2.2.2.2
  refine ⟨he,?_⟩
  rw [he] at hu
  exact hu

/-- Data of a candidate deficit witness arc. The structure itself does not
    assert that its source component is globally unpaid; the actual circles
    carry that condition separately, and `chooseDeficitArc` produces an arc
    only from a globally unpaid component. -/
structure DeficitArc (l : S → HP (Finset V)) (q : ActivePairClasses m y) where
  row : CanonicalRows m y
  target : ActivePairClasses m y
  row_mem : row ∈ componentResponseSupport m y A l q.val
  different : target ≠ q
  target_retained : RetainedComponent m y target.val
  target_supports : row ∈ componentResponseSupport m y A l target.val
  exactly_two : (positionsInComponent m y q.val row).card = 2
  support_only_endpoints : ∀ t, RetainedComponent m y t →
    row ∈ componentResponseSupport m y A l t → t = q.val ∨ t = target.val

noncomputable def chooseDeficitArc (hA : Function.Injective A) (hprim : PrimitivePolyVector y)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : ActivePairClasses m y) (hq : RetainedComponent m y q.val)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (h : GloballyUnpaid m y A l q) : DeficitArc m y A l q := by
  classical
  have hex := actual_unpaid_witness_row m y C A hA hprim l hl hln q hq hdeg _ (Finset.Subset.refl _) h
  let i := Classical.choose hex
  have hex' := Classical.choose_spec hex
  let t := Classical.choose hex'
  obtain ⟨hr,hd,hret,hs,h2,hex''⟩ := Classical.choose_spec hex'
  exact ⟨i,t,hr,fun he => hd (congrArg Subtype.val he),hret,hs,h2,hex''⟩

include C in
theorem distinct_deficit_sources_distinct_witness
    (l : S → HP (Finset V)) (q r : ActivePairClasses m y) (hne : q ≠ r)
    (a : DeficitArc m y A l q) (b : DeficitArc m y A l r) : a.row ≠ b.row := by
  intro he
  have hb := b.exactly_two
  rw [← he] at hb
  exact hne (Subtype.ext (at_most_one_double_component_at_row m y C q.val r.val a.row a.exactly_two hb))

#print axioms unpaid_is_global_and_uses_entire_support
#print axioms chooseDeficitArc
#print axioms distinct_deficit_sources_distinct_witness

#print axioms at_most_one_double_component_at_row
#print axioms double_row_has_unique_other_response
#print axioms actual_unpaid_witness_row

#print axioms new_response_rank_two_of_independence
#print axioms actual_unpaid_component_classification
end Deficit

end StrictHeronHall
