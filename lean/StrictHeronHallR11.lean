import StrictHeronHallR10
open scoped BigOperators
namespace StrictHeronHall
section Compress
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

abbrev IsStaticFace (f : S) : Prop := ∃ e : S, StaticIncidence m y e f

noncomputable def ordinaryRetained (T : Finset S) : Finset S := by
  classical
  exact Finset.univ.filter (fun f => f ∉ T.biUnion (tripleBlock m y) ∧
    ¬ twoColumnRow m f ∧ ¬ IsStaticFace m y f)

noncomputable def cleanSaturatedRoots (T : Finset S) : Finset S := by
  classical
  exact T.filter (fun r => SaturatedBlock m y r ∧ (twoRowsIn m (tripleBlock m y r)).card = 0)

theorem mem_ordinaryRetained (T : Finset S) (f : S) :
    f ∈ ordinaryRetained m y T ↔ f ∉ T.biUnion (tripleBlock m y) ∧
      ¬ twoColumnRow m f ∧ ¬ IsStaticFace m y f := by
  classical
  simp [ordinaryRetained]

theorem mem_cleanSaturatedRoots (T : Finset S) (r : S) :
    r ∈ cleanSaturatedRoots m y T ↔
      r ∈ T ∧ SaturatedBlock m y r ∧ (twoRowsIn m (tripleBlock m y r)).card = 0 := by
  classical
  simp [cleanSaturatedRoots]

abbrev CompressedIndex (T : Finset S) :=
  ↥(ordinaryRetained m y T) ⊕ ↥(cleanSaturatedRoots m y T)

/-- Retain ordinary rows as they are; compress a clean saturated block by
    its actual full-support left stress. The weight is fixed at the basepoint. -/
noncomputable def compressResidual (l : S → HP (Finset V)) (T : Finset S) :
    (S → K) →ₗ[K] (CompressedIndex m y T → K) where
  toFun u := Sum.elim (fun f => u f.val)
    (fun r => blockStressForm A l (tripleBlock m y r.val) u)
  map_add' u v := by
    funext i
    cases i with
    | inl f => rfl
    | inr r => exact map_add _ _ _
  map_smul' c u := by
    funext i
    cases i with
    | inl f => rfl
    | inr r => exact map_smul _ _ _

theorem compressResidual_apply_ordinary (l : S → HP (Finset V)) (T : Finset S)
    (u : S → K) (f : ↥(ordinaryRetained m y T)) :
    compressResidual m y A l T u (.inl f) = u f.val := rfl

theorem compressResidual_apply_block (l : S → HP (Finset V)) (T : Finset S)
    (u : S → K) (r : ↥(cleanSaturatedRoots m y T)) :
    compressResidual m y A l T u (.inr r) = ∑ f ∈ tripleBlock m y r.val, A (l f) * u f := rfl

theorem compressedIndex_card (T : Finset S) :
    Fintype.card (CompressedIndex m y T) =
      (ordinaryRetained m y T).card + (cleanSaturatedRoots m y T).card := by
  simp [CompressedIndex]

theorem compression_kills_unused (l : S → HP (Finset V)) (T : Finset S) :
    unusedResponseSpace m y A ≤ (compressResidual m y A l T).ker := by
  classical
  intro u hu
  apply LinearMap.mem_ker.mpr
  funext i
  cases i with
  | inl f =>
    exact unused_space_zero_on_three_column_row m y A hu
      ((mem_ordinaryRetained m y T f.val).mp f.property).2.1
  | inr r =>
    have hc := ((mem_cleanSaturatedRoots m y T r.val).mp r.property).2.2
    rw [compressResidual_apply_block]
    apply Finset.sum_eq_zero
    intro f hf
    have hnt : ¬ twoColumnRow m f := by
      intro ht
      have hh := Finset.card_pos.mpr ⟨f,(mem_twoRowsIn m _ f).mpr ⟨hf,ht⟩⟩
      omega
    rw [unused_space_zero_on_three_column_row m y A hu hnt,mul_zero]

theorem compression_kills_block_planes (l : S → HP (Finset V)) (T : Finset S)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    blockPlaneSum m y A l T ≤ (compressResidual m y A l T).ker := by
  intro u hu
  apply LinearMap.mem_ker.mpr
  funext i
  cases i with
  | inl f =>
    exact blockPlaneSum_supported m y A l T hu f.val
      ((mem_ordinaryRetained m y T f.val).mp f.property).1
  | inr r =>
    exact blockPlaneSum_stress m y A l T hdis r.val
      ((mem_cleanSaturatedRoots m y T r.val).mp r.property).1 hu

noncomputable def compressedResidualCore (l : S → HP (Finset V)) (T : Finset S) :
    (residualAllowedMap m y C A).range →ₗ[K] (CompressedIndex m y T → K) :=
  (compressResidual m y A l T).comp (residualAllowedMap m y C A).range.subtype

include C in
/-- Quotient rank bound through the same actual image, not through a
    separately chosen response space. -/
theorem compressed_rank_add_joint_le_residual
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (T : Finset S)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    Module.finrank K (compressedResidualCore m y C A l T).range +
      Module.finrank K ↥(unusedResponseSpace m y A ⊔ blockPlaneSum m y A l T) ≤
      Module.finrank K (residualAllowedMap m y C A).range := by
  classical
  let I := (residualAllowedMap m y C A).range
  let J := unusedResponseSpace m y A ⊔ blockPlaneSum m y A l T
  let D := compressedResidualCore m y C A l T
  have hJI : J ≤ I := block_joint_space_le_residual_range m y C A hprim hA l hl hn T
  have hJker : J ≤ (compressResidual m y A l T).ker :=
    sup_le (compression_kills_unused m y A l T) (compression_kills_block_planes m y A l T hdis)
  let j : J →ₗ[K] D.ker :=
    { toFun := fun u => ⟨⟨u.val,hJI u.property⟩, hJker u.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun q : D.ker => q.val.val) h)
  have hm := LinearMap.finrank_le_finrank_of_injective hj
  have he := D.finrank_range_add_finrank_ker
  change Module.finrank K D.range + Module.finrank K D.ker = Module.finrank K I at he
  change Module.finrank K D.range + Module.finrank K J ≤ Module.finrank K I
  omega

include C in
/-- Original equation (6), combined with the already verified upper bound
    rank(L)+1+F+Delta <= i+c. -/
theorem compressed_rank_budget (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (T : Finset S) [Nonempty S]
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    Module.finrank K (compressedResidualCore m y C A l T).range +
      Module.finrank K ↥(unusedResponseSpace m y A ⊔ blockPlaneSum m y A l T) +
      1 + Nat.card (StaticLabels m y) + staticSurplus m y ≤
      Nat.card (IsolatedActivePairClasses m y) + Nat.card (NontrivialPairClasses m y) := by
  have h := compressed_rank_add_joint_le_residual m y C A hprim hA l hl hn T hdis
  have k := residualAllowed_rank_budget_i_c m y C A hA
  omega

#print axioms compressedIndex_card
#print axioms compression_kills_unused
#print axioms compression_kills_block_planes
#print axioms compressed_rank_add_joint_le_residual
#print axioms compressed_rank_budget
end Compress

section Roots
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))

noncomputable def occupiedBlockFaces : Finset S := by
  classical
  exact Finset.univ.filter (fun f : S => (tripleBlockEdges m y f).Nonempty)

noncomputable def tripleBlockKeys : Finset (Finset S) :=
  (occupiedBlockFaces m y).image (tripleBlock m y)

private theorem key_has_rep (B : ↥(tripleBlockKeys m y)) :
    ∃ f ∈ occupiedBlockFaces m y, tripleBlock m y f = B.val := by
  exact Finset.mem_image.mp B.property

noncomputable def rootOfBlock (B : ↥(tripleBlockKeys m y)) : S :=
  Classical.choose (key_has_rep m y B)

theorem rootOfBlock_mem (B : ↥(tripleBlockKeys m y)) :
    rootOfBlock m y B ∈ occupiedBlockFaces m y ∧
      tripleBlock m y (rootOfBlock m y B) = B.val :=
  Classical.choose_spec (key_has_rep m y B)

noncomputable def allTripleRoots : Finset S :=
  Finset.univ.image (rootOfBlock m y)

theorem allTripleRoots_nontrivial (r : S) (hr : r ∈ allTripleRoots m y) :
    (tripleBlockEdges m y r).Nonempty := by
  obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hr
  exact (Finset.mem_filter.mp (rootOfBlock_mem m y B).1).2

theorem allTripleRoots_pairwise_disjoint (r : S) (hr : r ∈ allTripleRoots m y)
    (t : S) (ht : t ∈ allTripleRoots m y) (hne : r ≠ t) :
    Disjoint (tripleBlock m y r) (tripleBlock m y t) := by
  obtain ⟨Br,_,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨Bt,_,rfl⟩ := Finset.mem_image.mp ht
  rcases triple_blocks_eq_or_disjoint m y (rootOfBlock m y Br) (rootOfBlock m y Bt) with h | h
  · rw [(rootOfBlock_mem m y Br).2,(rootOfBlock_mem m y Bt).2] at h
    exact False.elim (hne (congrArg (rootOfBlock m y) (Subtype.ext h)))
  · exact h

theorem allTripleRoots_cover (f : S) (hf : (tripleBlockEdges m y f).Nonempty) :
    ∃ r ∈ allTripleRoots m y, f ∈ tripleBlock m y r := by
  let B : ↥(tripleBlockKeys m y) :=
    ⟨tripleBlock m y f,Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩⟩
  refine ⟨rootOfBlock m y B,Finset.mem_image.mpr ⟨B,Finset.mem_univ _,rfl⟩,?_⟩
  rw [(rootOfBlock_mem m y B).2]
  exact root_mem_tripleBlock m y f

theorem covered_triple_faces_iff (f : S) :
    f ∈ (allTripleRoots m y).biUnion (tripleBlock m y) ↔
      (tripleBlockEdges m y f).Nonempty := by
  constructor
  · intro hf
    obtain ⟨r,hr,hfr⟩ := Finset.mem_biUnion.mp hf
    have he : tripleBlock m y r = tripleBlock m y f := by
      rcases triple_blocks_eq_or_disjoint m y r f with h | h
      · exact h
      · exact False.elim (Finset.disjoint_left.mp h hfr (root_mem_tripleBlock m y f))
    obtain ⟨a,ha⟩ := allTripleRoots_nontrivial m y r hr
    have hp := (mem_tripleBlockEdges m y a r).mp ha
    rw [he] at hp
    exact ⟨a,(mem_tripleBlockEdges m y a f).mpr hp⟩
  · intro hf
    obtain ⟨r,hr,hfr⟩ := allTripleRoots_cover m y f hf
    exact Finset.mem_biUnion.mpr ⟨r,hr,hfr⟩

theorem tripleBlockEdges_pairwise_disjoint {r t : S}
    (h : Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    Disjoint (tripleBlockEdges m y r) (tripleBlockEdges m y t) := by
  rw [Finset.disjoint_left]
  intro a ha hd
  obtain ⟨_,f,hfr,haf⟩ := (mem_tripleBlockEdges m y a r).mp ha
  exact Finset.disjoint_left.mp h hfr (tripleBlockEdges_all_faces m y hd haf)

variable (C : PairContext m y)
include C in
theorem allTripleRoots_edges_partition :
    (allTripleRoots m y).biUnion (tripleBlockEdges m y) =
      @Finset.filter _ (IsolatedTripleEdge m y) (Classical.decPred _) Finset.univ := by
  classical
  ext a
  rw [Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro ⟨r,hr,ha⟩
    exact ⟨Finset.mem_univ _,((mem_tripleBlockEdges m y a r).mp ha).1⟩
  · rintro ⟨_,ha⟩
    have he : a ∈ tripleBlockEdges m y a := (mem_tripleBlockEdges m y a a).mpr
      ⟨ha,a,root_mem_tripleBlock m y a,C.matched a⟩
    obtain ⟨r,hr,har⟩ := allTripleRoots_cover m y a ⟨a,he⟩
    exact ⟨r,hr,(mem_tripleBlockEdges m y a r).mpr ⟨ha,a,har,C.matched a⟩⟩

include C in
theorem allTripleRoots_edges_count :
    letI := Classical.decPred (IsolatedTripleEdge m y)
    (∑ r ∈ allTripleRoots m y, (tripleBlockEdges m y r).card) =
      (Finset.univ.filter (IsolatedTripleEdge m y)).card := by
  classical
  have hcard := Finset.card_biUnion (t := tripleBlockEdges m y)
    (s := allTripleRoots m y) (by
      intro r hr t ht hne
      exact tripleBlockEdges_pairwise_disjoint m y
        (allTripleRoots_pairwise_disjoint m y r hr t ht hne))
  rw [← hcard,allTripleRoots_edges_partition m y C]

#print axioms covered_triple_faces_iff
#print axioms allTripleRoots_pairwise_disjoint
#print axioms allTripleRoots_edges_count
end Roots

section Partitions
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)

include C in
theorem triple_covered_face_not_static {f : S}
    (hf : f ∈ (allTripleRoots m y).biUnion (tripleBlock m y)) :
    ¬ IsStaticFace m y f := by
  have he := (covered_triple_faces_iff m y f).mp hf
  obtain ⟨a,ha⟩ := he
  obtain ⟨⟨ha,hi,_⟩,g,hg,hag⟩ := (mem_tripleBlockEdges m y a f).mp ha
  have hpath := (mem_tripleBlock m y g f).mp hg
  have hg0 : ¬ IsStaticFace m y g := by
    rintro ⟨e,h⟩
    exact isolated_active_avoids_static_faces m y C a ha hi e g h hag
  induction hpath with
  | refl => exact hg0
  | tail _ h _ =>
    obtain ⟨a,⟨ha,hi,_⟩,_,haf⟩ := h
    rintro ⟨e,he⟩
    exact isolated_active_avoids_static_faces m y C a ha hi e _ he haf

include C in
theorem two_column_face_not_static {f : S} (hf : twoColumnRow m f) :
    ¬ IsStaticFace m y f := by
  rintro ⟨e,he⟩
  obtain ⟨q,hq⟩ := hf
  obtain ⟨hq',hq''⟩ := Finset.mem_sdiff.mp hq
  exact unused_avoids_static_faces m y C hq'' e f he hq'

noncomputable def coveredResidualThreeRows : Finset S := by
  classical
  exact (allTripleRoots m y).biUnion
    (fun r => tripleBlock m y r \ twoRowsIn m (tripleBlock m y r))

theorem coveredResidualThreeRows_mem (f : S) :
    f ∈ coveredResidualThreeRows m y ↔
      f ∈ (allTripleRoots m y).biUnion (tripleBlock m y) ∧ ¬ twoColumnRow m f := by
  classical
  unfold coveredResidualThreeRows
  simp only [Finset.mem_biUnion,Finset.mem_sdiff,mem_twoRowsIn]
  constructor
  · rintro ⟨r,hr,hf,hn⟩
    exact ⟨⟨r,hr,hf⟩,fun he => hn ⟨hf,he⟩⟩
  · rintro ⟨⟨r,hr,hf⟩,hn⟩
    exact ⟨r,hr,hf,fun h => hn h.2⟩

theorem coveredResidualThreeRows_card :
    (coveredResidualThreeRows m y).card =
      ∑ r ∈ allTripleRoots m y,
        ((tripleBlock m y r).card - (twoRowsIn m (tripleBlock m y r)).card) := by
  classical
  let T := allTripleRoots m y
  have h := Finset.card_biUnion (s := T) (t := fun r => tripleBlock m y r \ twoRowsIn m (tripleBlock m y r)) (by
    intro r hr t ht hne
    change Disjoint (tripleBlock m y r \ twoRowsIn m (tripleBlock m y r))
      (tripleBlock m y t \ twoRowsIn m (tripleBlock m y t))
    exact (allTripleRoots_pairwise_disjoint m y r hr t ht hne).mono
      Finset.sdiff_subset Finset.sdiff_subset)
  change (coveredResidualThreeRows m y).card =
    ∑ r ∈ T, ((tripleBlock m y r).card - (twoRowsIn m (tripleBlock m y r)).card)
  unfold coveredResidualThreeRows
  rw [h]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.card_sdiff_of_subset (fun f hf => ((mem_twoRowsIn m _ _).mp hf).1)

include C in
/-- The exact paper count B+C+R+(2F+Delta)=n, before rewriting F by
    the separate degree-surplus identity. -/
theorem residual_row_count_exact :
    (coveredResidualThreeRows m y).card +
      (ordinaryRetained m y (allTripleRoots m y)).card + (twoRowsIn m Finset.univ).card +
      (2 * Nat.card (StaticLabels m y) + staticSurplus m y) = S.card := by
  classical
  let B := coveredResidualThreeRows m y
  let O := ordinaryRetained m y (allTripleRoots m y)
  let R := twoRowsIn m Finset.univ
  let P : Finset S := Finset.univ.filter (IsStaticFace m y)
  have hp : P.card = Nat.card (StaticFaces m y) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hOR : Disjoint (B ∪ O) R := by
    rw [Finset.disjoint_left]
    intro f hf hR
    have ht := ((mem_twoRowsIn m Finset.univ f).mp hR).2
    rcases Finset.mem_union.mp hf with h | h
    · exact ((coveredResidualThreeRows_mem m y f).mp h).2 ht
    · exact ((mem_ordinaryRetained m y _ f).mp h).2.1 ht
  have hBO : Disjoint B O := by
    rw [Finset.disjoint_left]
    intro f hf ho
    exact ((mem_ordinaryRetained m y _ f).mp ho).1
      ((coveredResidualThreeRows_mem m y f).mp hf).1
  have hP : Disjoint (B ∪ O ∪ R) P := by
    rw [Finset.disjoint_left]
    intro f hf hP
    have hs := (Finset.mem_filter.mp hP).2
    rcases Finset.mem_union.mp hf with hf | hf
    · rcases Finset.mem_union.mp hf with h | h
      · exact triple_covered_face_not_static m y C
          ((coveredResidualThreeRows_mem m y f).mp h).1 hs
      · exact ((mem_ordinaryRetained m y _ f).mp h).2.2 hs
    · exact two_column_face_not_static m y C ((mem_twoRowsIn m _ f).mp hf).2 hs
  have hall : B ∪ O ∪ R ∪ P = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro f
    by_cases hs : IsStaticFace m y f
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩))
    by_cases ht : twoColumnRow m f
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr ((mem_twoRowsIn m _ _).mpr ⟨Finset.mem_univ _,ht⟩))))
    by_cases hb : f ∈ (allTripleRoots m y).biUnion (tripleBlock m y)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inl ((coveredResidualThreeRows_mem m y f).mpr ⟨hb,ht⟩))))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inr ((mem_ordinaryRetained m y _ f).mpr ⟨hb,ht,hs⟩))))))
  have hh := congrArg Finset.card hall
  rw [Finset.card_union_of_disjoint hP,Finset.card_union_of_disjoint hOR,
    Finset.card_union_of_disjoint hBO,Finset.card_univ,Fintype.card_coe,hp,
    staticFaces_card_eq_twice_add_surplus m y C] at hh
  exact hh

theorem cleanSaturatedRoots_card_eq_sum_defect (T : Finset S) :
    (cleanSaturatedRoots m y T).card = ∑ r ∈ T, islandDefect m y r := by
  classical
  exact (Finset.sum_boole _ _).symm

#print axioms coveredResidualThreeRows_card
#print axioms residual_row_count_exact
end Partitions

section DegreeBudget
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)

noncomputable def activeSurplus : ℕ := by
  classical
  let := Fintype.ofFinite {e : S // ¬ StaticSelected m y e}
  exact ∑ e : {e : S // ¬ StaticSelected m y e}, (localEdgeDegree faceEdges S (m e.val) - 3)

include C in
theorem exact_static_active_surplus_balance
    (hactive3 : ∀ e : S, ¬ StaticSelected m y e → 3 ≤ localEdgeDegree faceEdges S (m e)) :
    Nat.card (StaticLabels m y) =
      (twoRowsIn m (Finset.univ : Finset S)).card + activeSurplus m y + staticSurplus m y := by
  classical
  let ds (e : S) := localEdgeDegree faceEdges S (m e)

  let Active := {e : S // ¬ StaticSelected m y e}
  let := Fintype.ofFinite (StaticLabels m y)
  let := Fintype.ofFinite Active
  let E : StaticLabels m y ⊕ Active ≃ S := Equiv.sumCompl (StaticSelected m y)
  have hcard : Nat.card (StaticLabels m y) + Nat.card Active = S.card := by
    have h := Nat.card_congr E
    rw [Nat.card_sum] at h
    exact h.trans (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])
  have hsum : (∑ e : S, ds e) + (twoRowsIn m (Finset.univ : Finset S)).card = 3 * S.card := by
    have hh := block_selected_incidence_count m y C (Finset.univ : Finset S)
    rw [Finset.card_univ,Fintype.card_coe] at hh
    have he : blockSelectedNeighbors m (Finset.univ : Finset S) = chosenEdges m := by
      ext q
      rw [mem_blockSelectedNeighbors]
      constructor
      · exact And.left
      · intro h
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨h,e,Finset.mem_univ _,C.matched e⟩
    have hbd (q : Finset V) : blockDeg (Finset.univ : Finset S) q = localEdgeDegree faceEdges S q :=
      unusedIncidentRows_card q
    rw [he] at hh
    simp only [hbd] at hh
    rw [← hh]
    congr 1
    change (∑ e : S, localEdgeDegree faceEdges S (m e)) =
      ∑ q ∈ (Finset.univ : Finset S).image m, localEdgeDegree faceEdges S q
    symm
    exact Finset.sum_image (fun a _ b _ h => C.inj h)

  have hsplit : (∑ e : S, ds e) =
      (∑ e : StaticLabels m y, ds e.val) + (∑ e : Active, ds e.val) := by
    have h := Fintype.sum_equiv E (fun e => ds (E e)) ds (fun _ => rfl)
    rw [Fintype.sum_sum_type] at h
    exact h.symm
  have hps : (∑ e : StaticLabels m y, ds e.val) =
      2 * Nat.card (StaticLabels m y) + staticSurplus m y := by
    have hh (e : StaticLabels m y) : ds e.val = 2 + (ds e.val - 2) := by
      have h := all_chosen_degree_at_least_two S m C.inj C.matched C.singular C.minimal
        (m e.val) (chosen_mem m e.val)
      change 2 ≤ ds e.val at h
      omega
    rw [Finset.sum_congr rfl (fun e _ => hh e),Finset.sum_add_distrib]
    simp [staticSurplus,ds,Nat.card_eq_fintype_card,Nat.mul_comm]
  have hqs : (∑ e : Active, ds e.val) = 3 * Nat.card Active + activeSurplus m y := by
    have hh (e : Active) : ds e.val = 3 + (ds e.val - 3) := by
      have h := hactive3 e.val e.property
      change 3 ≤ ds e.val at h
      omega
    rw [Finset.sum_congr rfl (fun e _ => hh e),Finset.sum_add_distrib]
    simp [Active,activeSurplus,ds,Nat.card_eq_fintype_card,Nat.mul_comm]
  omega

include C in
theorem residual_row_count_paper
    (hactive3 : ∀ e : S, ¬ StaticSelected m y e → 3 ≤ localEdgeDegree faceEdges S (m e)) :
    (coveredResidualThreeRows m y).card + (ordinaryRetained m y (allTripleRoots m y)).card +
      3 * (twoRowsIn m (Finset.univ : Finset S)).card + 2 * activeSurplus m y +
      3 * staticSurplus m y = S.card := by
  have h := residual_row_count_exact m y C
  have ht := exact_static_active_surplus_balance m y C hactive3
  omega


include C in
theorem active_threefold_lower_of_kernel_degree_budget
    (l : S → HP (Finset V)) (hln : ∀ f, l f ≠ 0)
    (hl : (HeronM m).transpose.mulVec l = 0)
    (hbudget : ∀ e, Finset.univ.sup (fun f : S => MvPolynomial.degreeOf e (l f)) +
      Finset.univ.sup (fun f : S => MvPolynomial.degreeOf e (y f)) ≤ localEdgeDegree faceEdges S e) :
    ∀ e : S, ¬ StaticSelected m y e → 3 ≤ localEdgeDegree faceEdges S (m e) := by
  intro e he
  have hd := all_chosen_degree_at_least_two S m C.inj C.matched C.singular C.minimal _
    (chosen_mem m e)
  by_contra! h
  have hde : localEdgeDegree faceEdges S (m e) = 2 := by omega
  exact he (fun f => (stationary_right_of_selected_degree_two S m C.tri C.inj C.matched
    C.singular C.minimal y l hln hl (m e) e rfl hde (hbudget _) f).2)

#print axioms active_threefold_lower_of_kernel_degree_budget

#print axioms exact_static_active_surplus_balance
#print axioms residual_row_count_paper
end DegreeBudget

section CanonicalBudget
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

include C in
theorem canonical_compressed_budget
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (b : S) (hb : StaticSelected m y b) [Nonempty S] :
    2 * Module.finrank K (compressedResidualCore m y C A l (allTripleRoots m y)).range +
      (coveredResidualThreeRows m y).card +
      (@Finset.filter _ (IsolatedTripleEdge m y) (Classical.decPred _) Finset.univ).card +
      2 * (unusedEdges S m).card + 2 + 2 * Nat.card (StaticLabels m y) +
      2 * staticSurplus m y ≤
      2 * (Nat.card (IsolatedActivePairClasses m y) + Nat.card (NontrivialPairClasses m y)) +
        (cleanSaturatedRoots m y (allTripleRoots m y)).card := by
  classical
  let T := allTripleRoots m y
  let U := unusedResponseSpace m y A
  let W := blockPlaneSum m y A l T
  have hr := compressed_rank_budget m y C A hprim hA l hl hn T
    (allTripleRoots_pairwise_disjoint m y)
  have hj := block_joint_rank_inequality m y C A hA l hl hn T b hb
    (allTripleRoots_nontrivial m y) (allTripleRoots_pairwise_disjoint m y)
  rw [Finset.sum_add_distrib] at hj
  have hB := coveredResidualThreeRows_card m y
  have hM := allTripleRoots_edges_count m y C
  have hD := cleanSaturatedRoots_card_eq_sum_defect m y T
  rw [hM] at hj
  have hBt : (coveredResidualThreeRows m y).card =
      ∑ r ∈ T, ((tripleBlock m y r).card - (twoRowsIn m (tripleBlock m y r)).card) := hB
  have hDt : (cleanSaturatedRoots m y (allTripleRoots m y)).card =
      ∑ r ∈ T, islandDefect m y r := hD
  have hPt : Module.finrank K (compressedResidualCore m y C A l (allTripleRoots m y)).range =
      Module.finrank K (compressedResidualCore m y C A l T).range := rfl
  have hU : Module.finrank K U = (unusedEdges S m).card := by
    unfold U unusedResponseSpace
    rw [finrank_span_eq_card (unused_response_linearIndependent m y C A hA),Fintype.card_coe]
  have hSup : Module.finrank K U ≤ Module.finrank K ↥(U ⊔ W) :=
    Submodule.finrank_mono le_sup_left
  change _ ≤ 2 * (Module.finrank K ↥(U ⊔ W) - (unusedEdges S m).card) + _ at hj
  change Module.finrank K (compressedResidualCore m y C A l T).range +
    Module.finrank K ↥(U ⊔ W) + 1 + Nat.card (StaticLabels m y) + staticSurplus m y ≤ _ at hr
  omega

#print axioms canonical_compressed_budget
end CanonicalBudget

end StrictHeronHall
