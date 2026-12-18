import StrictHeronHallR17
open scoped BigOperators
namespace StrictHeronHall
noncomputable section

variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V)) (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K) (l : S → HP (Finset V))

theorem active_singleton_unique_edge (q : PairComponent m y)
    (h : Nat.card (ActiveComponentVertices m y q) = 1)
    {a b : S} (ha : InActiveComponent m y q a) (hb : InActiveComponent m y q b) : a = b := by
  let _ : Subsingleton (ActiveComponentVertices m y q) := (Nat.card_eq_one_iff_unique.mp h).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨a,ha⟩ : ActiveComponentVertices m y q) ⟨b,hb⟩)

theorem singleton_deficit_witness_is_compressed (q : ActivePairClasses m y)
    (h : Nat.card (ActiveComponentVertices m y q.val) = 1) (arc : DeficitArc m y A l q) :
    ∃ r : ↥(cleanSaturatedRoots m y (allTripleRoots m y)), arc.row = Sum.inr r := by
  classical
  cases he : arc.row with
  | inr r => exact ⟨r,rfl⟩
  | inl f =>
    have hd := arc.exactly_two
    rw [he] at hd
    have hc : (positionsInComponent m y q.val (Sum.inl f)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx z hz
      have hx' := (mem_positionsInComponent m y q.val (Sum.inl f) x).mp hx
      have hz' := (mem_positionsInComponent m y q.val (Sum.inl f) z).mp hz
      have hxf : x.fst = f.val := Finset.mem_singleton.mp (Finset.mem_sigma.mp hx'.1).1
      have hzf : z.fst = f.val := Finset.mem_singleton.mp (Finset.mem_sigma.mp hz'.1).1
      have hlabel := active_singleton_unique_edge m y q.val h hx'.2 hz'.2
      obtain ⟨x₁,x₂⟩ := x
      obtain ⟨z₁,z₂⟩ := z
      change x₁ = _ at hxf
      change z₁ = _ at hzf
      change x₂ = z₂ at hlabel
      subst x₁
      subst z₁
      subst z₂
      rfl
    omega

include C in
/-- Position coverage comes from all three positions, not from the possibly
cancelling response of an additional component. -/
theorem deficit_positions_partition (q : ActivePairClasses m y) (arc : DeficitArc m y A l q) :
    let P := compressedPositions m y (allTripleRoots m y) arc.row
    let Q := positionsInComponent m y q.val arc.row
    let R := positionsInComponent m y arc.target.val arc.row
    Disjoint Q R ∧ R.card = 1 ∧ P = Q ∪ R := by
  classical
  dsimp only
  let P := compressedPositions m y (allTripleRoots m y) arc.row
  let Q := positionsInComponent m y q.val arc.row
  let R := positionsInComponent m y arc.target.val arc.row
  have hd : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro z hq hr
    have he := ((mem_positionsInComponent m y q.val _ z).mp hq).2.2
    have ht := ((mem_positionsInComponent m y arc.target.val _ z).mp hr).2.2
    exact arc.different (Subtype.ext (ht.symm.trans he))
  obtain ⟨z,hz,ht⟩ := response_support_has_position m y A l arc.target.val arc.target_retained
    arc.row arc.target_supports
  have hzR : z ∈ R := (mem_positionsInComponent m y arc.target.val _ z).mpr ⟨hz,ht⟩
  have hsub : Q ∪ R ⊆ P := Finset.union_subset
    (fun z h => ((mem_positionsInComponent m y q.val _ z).mp h).1)
    (fun z h => ((mem_positionsInComponent m y arc.target.val _ z).mp h).1)
  have hP : P.card = 3 := canonical_compressedPositions_card_three m y C _
  have hQ : Q.card = 2 := arc.exactly_two
  have hR : 0 < R.card := Finset.card_pos.mpr ⟨z,hzR⟩
  have hU : (Q ∪ R).card = Q.card + R.card := Finset.card_union_of_disjoint hd
  have hc := Finset.card_le_card hsub
  have hR1 : R.card = 1 := by omega
  exact ⟨hd,hR1,(Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

include C in
/-- A disjoint collection of clean saturated blocks cannot have at most
one distinct exterior edge per block, by strict internal Hall. -/
theorem saturated_block_batch_exterior_lower {I : Type*} [Fintype I] [Nonempty I]
    (b : S) (hb : StaticSelected m y b)
    (r : I → ↥(cleanSaturatedRoots m y (allTripleRoots m y)))
    (hir : Function.Injective r) (E : Finset S)
    (hE : ∀ i (f a : S), (⟨f,a⟩ : Sigma (fun _ : S => S)) ∈ blockBoundaryPositions m y (r i).val →
      a ∈ E) :
    Fintype.card I < E.card := by
  classical
  let F (i : I) := tripleBlock m y (r i).val
  let G (i : I) := tripleBlockEdges m y (r i).val
  let B : Finset S := Finset.univ.biUnion F
  let D : Finset S := Finset.univ.biUnion G
  have hroot (i : I) := (mem_cleanSaturatedRoots m y _ _).mp (r i).property
  have hs (i : I) : (F i).card = (G i).card + 1 := (hroot i).2.1.2
  have hdis : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ hne
    exact allTripleRoots_pairwise_disjoint m y _ (hroot i).1 _ (hroot j).1
      (fun heq => hne (hir (Subtype.ext heq)))
  have hBcard : B.card = (∑ i, (G i).card) + Fintype.card I := by
    change (Finset.univ.biUnion F).card = _
    rw [Finset.card_biUnion hdis]
    simp [hs,Finset.sum_add_distrib]
  have hDcard : D.card ≤ ∑ i, (G i).card := Finset.card_biUnion_le
  have hBn : B.Nonempty := by
    let i : I := Classical.choice inferInstance
    exact ⟨(r i).val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,root_mem_tripleBlock m y _⟩⟩
  have hBp : B ≠ Finset.univ := by
    intro he
    have hbm : b ∈ B := he.symm ▸ Finset.mem_univ b
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hbm
    have hx : b ∈ (allTripleRoots m y).biUnion (tripleBlock m y) :=
      Finset.mem_biUnion.mpr ⟨_,(hroot i).1,hi⟩
    exact triple_covered_face_not_static m y C hx ⟨b,C.matched b,hb⟩
  have hN : blockSelectedNeighbors m B ⊆ (D ∪ E).image m := by
    intro p hp
    obtain ⟨hp',f,hf,hpf⟩ := (mem_blockSelectedNeighbors m B p).mp hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨i,_,hfi⟩ := Finset.mem_biUnion.mp hf
    refine Finset.mem_image.mpr ⟨a,?_ ,rfl⟩
    by_cases ha : a ∈ G i
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)
    · exact Finset.mem_union_right _ (hE i f a ((mem_blockBoundaryPositions m y _ f a).mpr ⟨hfi,hpf,ha⟩))
  have hcard := ((Finset.card_le_card hN).trans Finset.card_image_le).trans (Finset.card_union_le D E)
  have hhall := blockSelectedNeighbors_strict m y C B hBn hBp
  omega

include C in
theorem no_all_singleton_deficit_circle (b : S) (hb : StaticSelected m y b)
    {k : ℕ} (hk : 2 ≤ k) (circle : ActualDeficitCircle m y A l k)
    (h : ∀ i, Nat.card (ActiveComponentVertices m y (circle.nodes i).val.val) = 1) :
    False := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have roots (i : Fin k) :=
    singleton_deficit_witness_is_compressed m y A l (circle.nodes i).val (h i) (circle.arrow i)
  choose r hr using roots
  have hir : Function.Injective r := by
    intro i j he
    apply circle.distinctRows
    change (circle.arrow i).row = (circle.arrow j).row
    rw [hr i,hr j,he]
  have existEdge (i : Fin k) : ∃ a : S, InActiveComponent m y (circle.nodes i).val.val a :=
    (circle.nodes i).val.property
  choose e he using existEdge
  let E := Finset.univ.image e
  have hE (i : Fin k) (f a : S)
      (ha : (⟨f,a⟩ : Sigma (fun _ : S => S)) ∈ blockBoundaryPositions m y (r i).val) : a ∈ E := by
    have hpart := (deficit_positions_partition m y C A l (circle.nodes i).val (circle.arrow i)).2.2
    have hm : (⟨f,a⟩ : Sigma (fun _ : S => S)) ∈
        compressedPositions m y (allTripleRoots m y) (circle.arrow i).row := by
      rw [hr i]
      exact ha
    rw [hpart,Finset.mem_union] at hm
    rcases hm with hm | hm
    · have hh := ((mem_positionsInComponent m y _ _ _).mp hm).2
      have hlabel := active_singleton_unique_edge m y _ (h i) hh (he i)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hlabel.symm⟩
    · have hh := ((mem_positionsInComponent m y _ _ _).mp hm).2
      rw [circle.successor i] at hh
      have hlabel := active_singleton_unique_edge m y _ (h (finRotate k i)) hh (he (finRotate k i))
      exact Finset.mem_image.mpr ⟨finRotate k i,Finset.mem_univ _,hlabel.symm⟩
  have hlower := saturated_block_batch_exterior_lower m y C b hb r hir E hE
  have hu : E.card ≤ Fintype.card (Fin k) := Finset.card_image_le.trans_eq Finset.card_univ
  omega

include C in
theorem two_vertex_component_realPair (q : ActivePairClasses m y)
    (h : Nat.card (ActiveComponentVertices m y q.val) = 2)
    (a b : ActiveComponentVertices m y q.val) (hab : a ≠ b) : RealPair m y a.val b.val := by
  classical
  obtain ⟨u,v,huv,hu⟩ := Nat.card_eq_two_iff.mp h
  have huv' (x : ActiveComponentVertices m y q.val) : x = u ∨ x = v := by
    have hx : x ∈ ({u,v} : Set (ActiveComponentVertices m y q.val)) := hu.symm ▸ Set.mem_univ x
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
  have hall (x : ActiveComponentVertices m y q.val) : x = a ∨ x = b := by
    rcases huv' a with ea | ea <;> rcases huv' b with eb | eb
    · exact False.elim (hab (ea.trans eb.symm))
    · simpa only [ea,eb] using huv' x
    · simpa only [ea,eb,or_comm] using huv' x
    · exact False.elim (hab (ea.trans eb.symm))
  let G := componentPairGraph m y q.val
  have hconn : G.Preconnected := ((SimpleGraph.connected_iff _).mp (componentPairGraph_connected m y C q)).1
  obtain ⟨p⟩ := hconn a b
  have hp : 0 < p.length := by
    cases p with
    | nil => exact False.elim (hab rfl)
    | cons => simp
  have hadj := p.adj_getVert_succ hp
  rw [SimpleGraph.Walk.getVert_zero] at hadj
  rcases hall (p.getVert 1) with hc | hc
  · exact False.elim (hadj.ne hc.symm)
  · exact hc ▸ hadj

include C in
/-- A two-vertex component also cannot double an ordinary triangle: its
two real edges already determine their common static triangle. -/
theorem two_vertex_deficit_witness_is_compressed (q : ActivePairClasses m y)
    (h : Nat.card (ActiveComponentVertices m y q.val) = 2) (arc : DeficitArc m y A l q) :
    ∃ r : ↥(cleanSaturatedRoots m y (allTripleRoots m y)), arc.row = Sum.inr r := by
  classical
  cases he : arc.row with
  | inr r => exact ⟨r,rfl⟩
  | inl f =>
    have hd := arc.exactly_two
    rw [he] at hd
    obtain ⟨x,z,hxz,hpair⟩ := Finset.card_eq_two.mp hd
    have hx : x ∈ positionsInComponent m y q.val (Sum.inl f) := by rw [hpair]; simp
    have hz : z ∈ positionsInComponent m y q.val (Sum.inl f) := by rw [hpair]; simp
    have hx' := (mem_positionsInComponent m y q.val (Sum.inl f) x).mp hx
    have hz' := (mem_positionsInComponent m y q.val (Sum.inl f) z).mp hz
    have hxf : x.fst = f.val := Finset.mem_singleton.mp (Finset.mem_sigma.mp hx'.1).1
    have hzf : z.fst = f.val := Finset.mem_singleton.mp (Finset.mem_sigma.mp hz'.1).1
    have hlab : x.snd ≠ z.snd := by
      intro hh
      apply hxz
      obtain ⟨x₁,x₂⟩ := x
      obtain ⟨z₁,z₂⟩ := z
      change x₁ = _ at hxf
      change z₁ = _ at hzf
      change x₂ = z₂ at hh
      subst x₁
      subst z₁
      subst z₂
      rfl
    have hp := two_vertex_component_realPair m y C q h ⟨x.snd,hx'.2⟩ ⟨z.snd,hz'.2⟩
      (fun hh => hlab (congrArg Subtype.val hh))
    obtain ⟨g,t,hstat,_,_,_,hxg,hzg⟩ := realPair_has_pairFace m y C hp
    have hxf' := compressedPositions_incident m y _ (Sum.inl f) x hx'.1
    have hzf' := compressedPositions_incident m y _ (Sum.inl f) z hz'.1
    rw [hxf] at hxf'
    rw [hzf] at hzf'
    have hfg : f.val = g := Subtype.ext
      (two_edges_determine_triangle (fun hh => hlab (C.inj hh)) (C.tri _ f.val.property)
        (C.tri _ g.property) hxf' hzf' hxg hzg)
    exact False.elim ((mem_ordinaryRetained m y _ f.val).mp f.property |>.2.2 ⟨t,hfg.symm ▸ hstat⟩)

include C in
theorem zero_budget_deficit_circle_has_two_vertex_node (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (hdeg : ∀ (q : RetainedActiveComponents m y) (a : ActiveComponentVertices m y q.val.val),
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (b : S) (hb : StaticSelected m y b)
    {k : ℕ} (hk : 2 ≤ k) (circle : ActualDeficitCircle m y A l k)
    (hz : ∀ i, actualComponentBudget m y (circle.nodes i) = 0) :
    ∃ i, Nat.card (ActiveComponentVertices m y (circle.nodes i).val.val) = 2 := by
  by_contra! hh
  apply no_all_singleton_deficit_circle m y C A l b hb hk circle
  intro i
  rcases (zero_budget_deficit_node_counts m y A l C hA hprim hl hln (circle.nodes i)
      (hdeg _) (circle.unpaid i) (hz i)).2.2.2 with hs | ht
  · exact hs.1
  · exact False.elim (hh i ht.1)

include C in
theorem deficit_full_position_coverage (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : RetainedActiveComponents m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val.val,
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (hbad : GloballyUnpaid m y A l q.val) :
    (usedComponentSlots m y q.val.val (retainedSupport m y A l q)).image (slotPair m y) =
      rawComponentSlots m y q.val.val := by
  classical
  let N := retainedSupport m y A l q
  have hc := actual_unpaid_component_classification m y C A hA hprim l hl hln
    q.val q.property hdeg N Finset.Subset.rfl hbad
  apply Finset.eq_of_subset_of_card_le (used_slots_image_subset_raw m y C q.val.val N)
  rw [Finset.card_image_iff.mpr (slotPair_injOn_used m y q.val.val N),
    hc.2.2.1,hc.2.2.2.1]
  exact raw_component_cap m y C q.val hdeg

include C in
theorem zero_budget_circle_all_witnesses_compressed (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (hdeg : ∀ (q : RetainedActiveComponents m y) (a : ActiveComponentVertices m y q.val.val),
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    {k : ℕ} (circle : ActualDeficitCircle m y A l k)
    (hz : ∀ i, actualComponentBudget m y (circle.nodes i) = 0) :
    ∀ i, ∃ r : ↥(cleanSaturatedRoots m y (allTripleRoots m y)), (circle.arrow i).row = Sum.inr r := by
  intro i
  rcases (zero_budget_deficit_node_counts m y A l C hA hprim hl hln (circle.nodes i)
      (hdeg _) (circle.unpaid i) (hz i)).2.2.2 with hs | ht
  · exact singleton_deficit_witness_is_compressed m y A l _ hs.1 _
  · exact two_vertex_deficit_witness_is_compressed m y C A l _ ht.1 _

include C in
theorem deficit_witness_only_double (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : RetainedActiveComponents m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val.val,
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (hbad : GloballyUnpaid m y A l q.val) (arc : DeficitArc m y A l q.val)
    (i : CanonicalRows m y) (hi : i ∈ retainedSupport m y A l q) (hne : i ≠ arc.row) :
    (positionsInComponent m y q.val.val i).card = 1 := by
  classical
  let N := retainedSupport m y A l q
  obtain ⟨_,hd,hu,hP,_⟩ := actual_unpaid_component_classification m y C A hA hprim l hl hln
    q.val q.property hdeg N Finset.Subset.rfl hbad
  let P := componentPlacements m y q.val.val
  have himage : P.image (slotRow m y) = N := by
    change (componentPlacements m y q.val.val).image (slotRow m y) = N
    rw [← hu]
    ext j
    constructor
    · rintro hj
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
      exact ((mem_usedComponentSlots_iff m y q.val.val N _).mp hp).2.2
    · intro hj
      obtain ⟨z,hz,hqz⟩ := response_support_has_position m y A l q.val.val q.property j hj
      exact Finset.mem_image.mpr ⟨⟨j,z⟩,(mem_usedComponentSlots_iff m y q.val.val N _).mpr
        ⟨hqz,hz,hj⟩,rfl⟩
  have hc : P.card = N.card + 1 := by
    change P.card = _ at hP
    omega
  obtain ⟨j,hj,_,hs⟩ := unique_double_row_of_one_extra_slot P N (slotRow m y) himage hc
  have hj_eq : arc.row = j := by
    by_contra hh
    have he := hs arc.row arc.row_mem hh
    rw [component_placement_row_fiber_card m y q.val.val,arc.exactly_two] at he
    contradiction
  have he := hs i hi (fun hh => hne (hh.trans hj_eq.symm))
  exact (component_placement_row_fiber_card m y q.val.val i).symm.trans he

include C in
theorem deficit_double_row_hits_edge_with_unique_static_face (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : RetainedActiveComponents m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val.val,
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (hbad : GloballyUnpaid m y A l q.val) (arc : DeficitArc m y A l q.val)
    (a : ActiveComponentVertices m y q.val.val) (f₀ : S)
    (hstatic : ∀ f : S, m a.val ∈ faceEdges f.val → IsStaticFace m y f → f = f₀) :
    ∃ z ∈ positionsInComponent m y q.val.val arc.row, z.snd = a.val := by
  classical
  by_contra! hn
  let N := retainedSupport m y A l q
  have hcoverage := deficit_full_position_coverage m y C A l hA hprim hl hln q hdeg hbad
  have hvis (f : S) (hf : f ≠ f₀) (hfa : m a.val ∈ faceEdges f.val) :
      ∃ i ∈ N, SingleComponentPosition m y (allTripleRoots m y) q.val.val i ⟨f,a.val⟩ := by
    have hm : (a.val,f) ∈ rawComponentSlots m y q.val.val :=
      (mem_rawComponentSlots m y _ _ _).mpr ⟨a.property,hfa,fun hs => hf (hstatic f hfa hs)⟩
    rw [← hcoverage] at hm
    obtain ⟨⟨i,⟨g,b⟩⟩,hp,he⟩ := Finset.mem_image.mp hm
    change (b,g) = (a.val,f) at he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    have ⟨hact,hp',hi⟩ := (mem_usedComponentSlots_iff m y q.val.val N _).mp hp
    change i ∈ N at hi
    have hmem : (⟨g,a.val⟩ : Sigma (fun _ : S => S)) ∈ positionsInComponent m y q.val.val i :=
      (mem_positionsInComponent m y _ _ _).mpr ⟨hp',hact⟩
    have hne : i ≠ arc.row := by
      rintro rfl
      exact hn ⟨g,a.val⟩ hmem rfl
    have Hcard := deficit_witness_only_double m y C A l hA hprim hl hln q hdeg hbad arc i hi hne
    refine ⟨i,hi,hp',hact,?_⟩
    intro z hz hqz
    have hm' := (mem_positionsInComponent m y q.val.val i z).mpr ⟨hz,hqz⟩
    exact Finset.card_le_one.mp Hcard.le _ hm' _ hmem
  have h₂ := new_response_rank_two_of_independence m y A l q.val.val N
    (compressed_responses_independent_via_single_edge_positions m y C A hprim hA l hl hln
      (allTripleRoots m y) q.val.val q.property a.val f₀ a.property.1 N hvis)
  have h₁ := (actual_unpaid_component_classification m y C A hA hprim l hl hln q.val q.property
    hdeg N Finset.Subset.rfl hbad).1
  omega

include C in
theorem two_vertex_component_static_face_at_most_one (q : ActivePairClasses m y)
    (hq : Nat.card (ActiveComponentVertices m y q.val) = 2)
    (a : ActiveComponentVertices m y q.val) :
    ∃ f₀ : S, ∀ f : S, m a.val ∈ faceEdges f.val → IsStaticFace m y f → f = f₀ := by
  classical
  obtain ⟨x,z,hxz,hpair⟩ := Nat.card_eq_two_iff.mp hq
  have hf (v : ActiveComponentVertices m y q.val) : v = x ∨ v = z := by
    have hm : v ∈ ({x,z} : Set (ActiveComponentVertices m y q.val)) := hpair.symm ▸ Set.mem_univ v
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hm
  have hp : Subsingleton ((componentPairGraph m y q.val).neighborSet a : Set _) := by
    constructor
    intro u v
    apply Subtype.ext
    rcases hf u.val with hu | hu <;> rcases hf v.val with hv | hv
    · exact hu.trans hv.symm
    · rcases hf a with ha | ha
      · exact False.elim ((show (componentPairGraph m y q.val).Adj a u.val from u.property).ne (ha.trans hu.symm))
      · exact False.elim ((show (componentPairGraph m y q.val).Adj a v.val from v.property).ne (ha.trans hv.symm))
    · rcases hf a with ha | ha
      · exact False.elim ((show (componentPairGraph m y q.val).Adj a v.val from v.property).ne (ha.trans hv.symm))
      · exact False.elim ((show (componentPairGraph m y q.val).Adj a u.val from u.property).ne (ha.trans hu.symm))
    · exact hu.trans hv.symm
  have hn : ∃ b : ActiveComponentVertices m y q.val, a ≠ b := by
    rcases hf a with ha | ha
    · exact ⟨z,ha ▸ hxz⟩
    · exact ⟨x,ha ▸ hxz.symm⟩
  obtain ⟨b,hab⟩ := hn
  let e := componentNeighborsEquivStaticFaces m y C q.val a
  let f₀ := e ⟨b,two_vertex_component_realPair m y C q hq a b hab⟩
  refine ⟨f₀.val,fun f hfa hs => ?_⟩
  let t : ↥(staticIncidentFaces m y a.val) := ⟨f,(mem_staticIncidentFaces m y a.val f).mpr ⟨hfa,hs⟩⟩
  have eq : t = f₀ := e.symm.injective (hp.elim _ _)
  exact congrArg Subtype.val eq

include C in
theorem two_vertex_deficit_double_hits_both_edges (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : RetainedActiveComponents m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val.val,
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (hbad : GloballyUnpaid m y A l q.val) (arc : DeficitArc m y A l q.val)
    (hq : Nat.card (ActiveComponentVertices m y q.val.val) = 2)
    (a : ActiveComponentVertices m y q.val.val) :
    ∃ z ∈ positionsInComponent m y q.val.val arc.row, z.snd = a.val := by
  obtain ⟨f₀,hf⟩ := two_vertex_component_static_face_at_most_one m y C q.val hq a
  exact deficit_double_row_hits_edge_with_unique_static_face m y C A l hA hprim hl hln
    q hdeg hbad arc a f₀ hf

#print axioms active_singleton_unique_edge
#print axioms singleton_deficit_witness_is_compressed
#print axioms deficit_positions_partition
#print axioms saturated_block_batch_exterior_lower
#print axioms no_all_singleton_deficit_circle
#print axioms two_vertex_component_realPair
#print axioms two_vertex_deficit_witness_is_compressed
#print axioms zero_budget_deficit_circle_has_two_vertex_node
#print axioms deficit_full_position_coverage
#print axioms zero_budget_circle_all_witnesses_compressed
#print axioms deficit_witness_only_double
#print axioms deficit_double_row_hits_edge_with_unique_static_face
#print axioms two_vertex_component_static_face_at_most_one
#print axioms two_vertex_deficit_double_hits_both_edges

end
end StrictHeronHall
