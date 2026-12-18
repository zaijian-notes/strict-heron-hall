import StrictHeronHallR9
open scoped BigOperators
namespace StrictHeronHall
section BlockCounts
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)

abbrev twoColumnRow (f : S) : Prop := (faceEdges f.val \ chosenEdges m).Nonempty

noncomputable def twoRowsIn (B : Finset S) : Finset S := by
  classical
  exact B.filter (twoColumnRow m)

theorem mem_twoRowsIn (B : Finset S) (f : S) :
    f ∈ twoRowsIn m B ↔ f ∈ B ∧ twoColumnRow m f := by
  classical
  simp [twoRowsIn]

include C in
theorem row_selected_card_add_indicator (f : S) :
    (faceEdges f.val ∩ chosenEdges m).card + (if twoColumnRow m f then 1 else 0) = 3 := by
  classical
  have h := Finset.card_inter_add_card_sdiff (faceEdges f.val) (chosenEdges m)
  rw [faceEdges_card (C.tri _ f.property)] at h
  by_cases ht : twoColumnRow m f
  · have ht' := ht
    obtain ⟨q,hq⟩ := ht
    rw [unused_edges_in_row_singleton S m C.tri C.inj C.matched C.singular C.minimal f q hq,
      Finset.card_singleton] at h
    simpa [ht'] using h
  · have hz : faceEdges f.val \ chosenEdges m = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp ht
    rw [hz,Finset.card_empty] at h
    simpa [ht] using h

noncomputable def blockDeg (B : Finset S) (q : Finset V) : ℕ := by
  classical
  exact (B.filter (fun f => q ∈ faceEdges f.val)).card

noncomputable def blockSelectedNeighbors (B : Finset S) : Finset (Finset V) :=
  selectedNeighbors faceEdges m (B.image Subtype.val)

theorem mem_blockSelectedNeighbors (B : Finset S) (q : Finset V) :
    q ∈ blockSelectedNeighbors m B ↔ q ∈ chosenEdges m ∧ ∃ f ∈ B, q ∈ faceEdges f.val := by
  classical
  simp only [blockSelectedNeighbors,selectedNeighbors,neighbors,chosenEdges,Finset.mem_inter,
    Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨⟨f,⟨g,hg,rfl⟩,hf⟩,hq⟩
    exact ⟨hq,g,hg,hf⟩
  · rintro ⟨hq,g,hg,hf⟩
    exact ⟨⟨g.val,⟨g,hg,rfl⟩,hf⟩,hq⟩

include C in
theorem blockSelectedNeighbors_strict (B : Finset S) (hB : B.Nonempty)
    (hproper : B ≠ Finset.univ) :
    B.card < (blockSelectedNeighbors m B).card := by
  classical
  have hsub : B.image Subtype.val ⊆ S := by
    intro f hf
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
    exact a.property
  have hss : B.image Subtype.val ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub,fun he => hproper ?_⟩
    apply Finset.eq_univ_of_forall
    intro f
    have hf : f.val ∈ B.image Subtype.val := he.symm ▸ f.property
    obtain ⟨g,hg,heq⟩ := Finset.mem_image.mp hf
    exact (Subtype.ext heq : g = f) ▸ hg
  have h := strict_internal_of_minimal faceEdges S m C.inj C.matched C.singular C.minimal
    _ hss (hB.image _)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
  exact h

include C in
theorem block_selected_incidence_count (B : Finset S) :
    (∑ q ∈ blockSelectedNeighbors m B, blockDeg B q) + (twoRowsIn m B).card = 3 * B.card := by
  classical
  have he : (∑ q ∈ blockSelectedNeighbors m B, blockDeg B q) =
      ∑ q ∈ chosenEdges m, blockDeg B q := by
    apply Finset.sum_subset
    · exact fun q hq => ((mem_blockSelectedNeighbors m B q).mp hq).1
    · intro q hq hn
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro f hf
      have hh := Finset.mem_filter.mp hf
      exact hn ((mem_blockSelectedNeighbors m B q).mpr ⟨hq,f,hh.1,hh.2⟩)
  rw [he]
  have hdeg (q : Finset V) :
      blockDeg B q = ∑ f ∈ B, (if q ∈ faceEdges f.val then 1 else 0 : ℕ) :=
    (Finset.sum_boole _ _).symm
  simp only [hdeg]
  rw [Finset.sum_comm]
  have hface (f : S) :
      (∑ q ∈ chosenEdges m, (if q ∈ faceEdges f.val then 1 else 0 : ℕ)) =
        (faceEdges f.val ∩ chosenEdges m).card := by
    rw [Finset.sum_boole]
    change ((chosenEdges m).filter (fun q => q ∈ faceEdges f.val)).card = _
    congr 1
    ext q
    simp [and_comm]
  simp only [hface]
  have h2 : (twoRowsIn m B).card = ∑ f ∈ B, (if twoColumnRow m f then 1 else 0 : ℕ) :=
    (Finset.sum_boole _ _).symm
  rw [h2,← Finset.sum_add_distrib]
  simp [row_selected_card_add_indicator m y C,Nat.mul_comm]

theorem interior_block_label_incidence {r a : S} (ha : a ∈ tripleBlockEdges m y r) :
    blockDeg (tripleBlock m y r) (m a) = 3 := by
  classical
  have he : ((tripleBlock m y r).filter (fun f => m a ∈ faceEdges f.val)) =
      unusedIncidentRows (m a) := by
    ext f
    rw [mem_unusedIncidentRows,Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨tripleBlockEdges_all_faces m y ha h,h⟩⟩
  unfold blockDeg
  rw [he,unusedIncidentRows_card]
  exact ((mem_tripleBlockEdges m y a r).mp ha).1.2.2

include C in
theorem nontrivial_tripleBlock_proper (r b : S)
    (hb : StaticSelected m y b) (hn : (tripleBlockEdges m y r).Nonempty) :
    tripleBlock m y r ≠ Finset.univ := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨hiso,f,hfr,haf⟩ := (mem_tripleBlockEdges m y a r).mp ha
  have avoid := isolated_active_avoids_static_faces m y C a hiso.1 hiso.2.1
  have noStatLink {f g : S} (h : TripleFaceLink m y f g) :
      ¬ ∃ e, StaticIncidence m y e g := by
    obtain ⟨a,⟨hac,hai,_⟩,_,hg⟩ := h
    rintro ⟨e,he⟩
    exact isolated_active_avoids_static_faces m y C a hac hai e g he hg
  have noStatPath {g : S} (h : TripleFaceReach m y f g) :
      ¬ ∃ e, StaticIncidence m y e g := by
    induction h with
    | refl =>
      rintro ⟨e,he⟩
      exact avoid e f he haf
    | tail _ h _ => exact noStatLink h
  intro he
  have hr := (mem_tripleBlock m y f r).mp hfr
  have hbr : TripleFaceReach m y b r := (mem_tripleBlock m y b r).mp (he.symm ▸ Finset.mem_univ b)
  exact noStatPath (hr.trans (tripleFaceReach_symm m y hbr)) ⟨b,C.matched b,hb⟩

include C in
/-- A saturated connected block has at most one two-selected face:
    strict Hall leaves at least two distinct selected exterior labels. -/
theorem saturated_block_two_rows_le_one (r b : S) (hb : StaticSelected m y b)
    (hpos : (tripleBlockEdges m y r).Nonempty)
    (hsat : (tripleBlock m y r).card = (tripleBlockEdges m y r).card + 1) :
    (twoRowsIn m (tripleBlock m y r)).card ≤ 1 := by
  classical
  let B := tripleBlock m y r
  let E := (tripleBlockEdges m y r).image m
  let N := blockSelectedNeighbors m B
  have hE : E ⊆ N := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    exact (mem_blockSelectedNeighbors m B _).mpr
      ⟨chosen_mem m a,((mem_tripleBlockEdges m y a r).mp ha).2⟩
  have hN : B.card < N.card :=
    blockSelectedNeighbors_strict m y C B ⟨r,root_mem_tripleBlock m y r⟩
      (nontrivial_tripleBlock_proper m y C r b hb hpos)
  have hcard : E.card = (tripleBlockEdges m y r).card :=
    Finset.card_image_of_injective _ C.inj
  have houter : 2 ≤ (N \ E).card := by
    have ht := Finset.card_sdiff_add_card_eq_card hE
    have hh : B.card = (tripleBlockEdges m y r).card + 1 := hsat
    omega
  have ha : (∑ q ∈ E, blockDeg B q) = 3 * E.card := by
    calc
      _ = ∑ q ∈ E, 3 := Finset.sum_congr rfl (fun q hq => by
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
        exact interior_block_label_incidence m y ha)
      _ = _ := by simp [Nat.mul_comm]
  have hp : (N \ E).card ≤ ∑ q ∈ N \ E, blockDeg B q := by
    rw [← show (∑ _q ∈ N \ E, 1) = (N \ E).card by simp]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨_,f,hf,hqf⟩ := (mem_blockSelectedNeighbors m B q).mp (Finset.mem_sdiff.mp hq).1
    exact Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hqf⟩⟩
  have hd := Finset.sum_sdiff (f := blockDeg B) hE
  have hcount := block_selected_incidence_count m y C B
  change (∑ q ∈ N, blockDeg B q) + (twoRowsIn m B).card = 3 * B.card at hcount
  change (twoRowsIn m B).card ≤ 1
  have hh : B.card = (tripleBlockEdges m y r).card + 1 := hsat
  omega


section Intersection
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

theorem unused_space_zero_on_three_column_row {u : S → K}
    (hu : u ∈ unusedResponseSpace m y A) {f : S} (hf : ¬ twoColumnRow m f) :
    u f = 0 := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
  rw [← hc,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro q _
  have hn : q.val ∉ faceEdges f.val := by
    intro h
    exact hf ⟨q.val,Finset.mem_sdiff.mpr ⟨h,(Finset.mem_sdiff.mp q.property).2⟩⟩
  simp [partial_response_zero_off_edge m y A q.val f hn]

theorem unused_space_zero_on_single_two_row_block
    (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0)
    (B : Finset S) (hcount : (twoRowsIn m B).card ≤ 1) (u : S → K)
    (hu : u ∈ unusedResponseSpace m y A) (ht : ∑ f ∈ B, A (l f) * u f = 0) :
    ∀ f ∈ B, u f = 0 := by
  classical
  intro f hf
  by_cases ht2 : twoColumnRow m f
  · have hf2 := (mem_twoRowsIn m B f).mpr ⟨hf,ht2⟩
    have hnon (g : S) (hg : g ∈ B) (hne : g ≠ f) : ¬ twoColumnRow m g := by
      intro ht3
      have hboth : 1 < (twoRowsIn m B).card := Finset.one_lt_card_iff.mpr
        ⟨g,f,(mem_twoRowsIn m B g).mpr ⟨hg,ht3⟩,hf2,hne⟩
      omega
    rw [Finset.sum_eq_single f (fun g hg hne => by
      rw [unused_space_zero_on_three_column_row m y A hu (hnon g hg hne),mul_zero])
      (by simp [hf])] at ht
    exact (mul_eq_zero.mp ht).resolve_left (hln f)
  · exact unused_space_zero_on_three_column_row m y A hu ht2

include C in
theorem saturation_annihilates_unused_intersection
    (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0) (r b : S)
    (hb : StaticSelected m y b) (hpos : (tripleBlockEdges m y r).Nonempty)
    (hsat : (tripleBlock m y r).card = (tripleBlockEdges m y r).card + 1)
    (u : S → K) (hu : u ∈ unusedResponseSpace m y A)
    (ht : ∑ f ∈ tripleBlock m y r, A (l f) * u f = 0) :
    ∀ f ∈ tripleBlock m y r, u f = 0 :=
  unused_space_zero_on_single_two_row_block m y A l hln _
    (saturated_block_two_rows_le_one m y C r b hb hpos hsat) u hu ht

#print axioms saturation_annihilates_unused_intersection
end Intersection


section Global
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

noncomputable def blockPlaneSum (l : S → HP (Finset V)) (T : Finset S) :
    Submodule K (S → K) :=
  ⨆ r : ↥T, blockStressPlane A l (tripleBlock m y r.val)

noncomputable def blockStressForm (l : S → HP (Finset V)) (B : Finset S) :
    (S → K) →ₗ[K] K where
  toFun u := ∑ f ∈ B, A (l f) * u f
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    change (∑ f ∈ B, A (l f) * (c * u f)) = c * _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem blockPlaneSum_supported (l : S → HP (Finset V)) (T : Finset S) :
    blockPlaneSum m y A l T ≤ rowsSupportedIn (K := K) (T.biUnion (tripleBlock m y)) := by
  apply iSup_le
  intro r u hu f hf
  exact ((blockStressPlane_mem A l _ u).mp hu).2 f
    (fun h => hf (Finset.mem_biUnion.mpr ⟨r.val,r.property,h⟩))

theorem blockPlaneSum_stress (l : S → HP (Finset V)) (T : Finset S)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → Disjoint (tripleBlock m y r) (tripleBlock m y t))
    (r : S) (hr : r ∈ T) :
    blockPlaneSum m y A l T ≤ (blockStressForm A l (tripleBlock m y r)).ker := by
  classical
  apply iSup_le
  intro t u hu
  have ⟨hz,hzoff⟩ := (blockStressPlane_mem A l _ u).mp hu
  change (∑ f ∈ tripleBlock m y r, A (l f) * u f) = 0
  by_cases he : r = t.val
  · rw [he]
    have heq : (∑ f ∈ tripleBlock m y t.val, A (l f) * u f) =
        ∑ f : S, A (l f) * u f := Finset.sum_subset (Finset.subset_univ _)
          (fun f _ hf => by rw [hzoff f hf,mul_zero])
    exact heq.trans hz
  · apply Finset.sum_eq_zero
    intro f hf
    have ho : f ∉ tripleBlock m y t.val :=
      fun ht => Finset.disjoint_left.mp (hdis r hr t.val t.property he) hf ht
    rw [hzoff f ho,mul_zero]

/-- Cardinality identity for saturation. A singleton with no incident
    triple-isolated edge also satisfies this identity; this predicate is kept
    separate so that such a degenerate block is not called saturated. -/
abbrev SaturatedBlockCard (r : S) : Prop :=
  (tripleBlock m y r).card = (tripleBlockEdges m y r).card + 1

/-- A saturated block in the paper's nontrivial sense: there is at least one
    triple-isolated edge in the block, and the block has exactly one extra face. -/
abbrev SaturatedBlock (r : S) : Prop :=
  (tripleBlockEdges m y r).Nonempty ∧ SaturatedBlockCard m y r

noncomputable def nonsaturatedRoots (T : Finset S) : Finset S := by
  classical
  exact T.filter (fun r => ¬ SaturatedBlock m y r)

noncomputable def eligibleOverlapRows (T : Finset S) : Finset S :=
  (nonsaturatedRoots m y T).biUnion (fun r => twoRowsIn m (tripleBlock m y r))

theorem eligibleOverlapRows_card (T : Finset S)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    (eligibleOverlapRows m y T).card =
      ∑ r ∈ nonsaturatedRoots m y T,
        (twoRowsIn m (tripleBlock m y r)).card := by
  classical
  unfold eligibleOverlapRows
  apply Finset.card_biUnion
  intro r hr t ht hne
  change Disjoint (twoRowsIn m (tripleBlock m y r)) (twoRowsIn m (tripleBlock m y t))
  rw [Finset.disjoint_left]
  intro f hf hg
  exact Finset.disjoint_left.mp (hdis r (Finset.mem_filter.mp hr).1 t
    (Finset.mem_filter.mp ht).1 hne) ((mem_twoRowsIn m _ _).mp hf).1 ((mem_twoRowsIn m _ _).mp hg).1

include C in
theorem blockPlaneSum_unused_overlap_supported
    (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0)
    (T : Finset S) (b : S) (hb : StaticSelected m y b)
    (hn : ∀ r ∈ T, (tripleBlockEdges m y r).Nonempty)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    unusedResponseSpace m y A ⊓ blockPlaneSum m y A l T ≤
      unusedResponseSpace m y A ⊓ rowsSupportedIn (K := K) (eligibleOverlapRows m y T) := by
  classical
  intro u hu
  refine ⟨hu.1,?_⟩
  intro f hf
  by_cases hfU : f ∈ T.biUnion (tripleBlock m y)
  · obtain ⟨r,hr,hfr⟩ := Finset.mem_biUnion.mp hfU
    by_cases ht : SaturatedBlock m y r
    · exact saturation_annihilates_unused_intersection m y C A l hln r b hb (hn r hr) ht.2 u hu.1
        (blockPlaneSum_stress m y A l T hdis r hr hu.2) f hfr
    · have he : ¬ twoColumnRow m f := by
        intro hh
        exact hf (Finset.mem_biUnion.mpr
          ⟨r,Finset.mem_filter.mpr ⟨hr,ht⟩,(mem_twoRowsIn m _ f).mpr ⟨hfr,hh⟩⟩)
      exact unused_space_zero_on_three_column_row m y A hu.1 he
  · exact blockPlaneSum_supported m y A l T hu.2 f hfU

include C in
theorem blockPlaneSum_unused_overlap_dimension (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0)
    (T : Finset S) (b : S) (hb : StaticSelected m y b)
    (hn : ∀ r ∈ T, (tripleBlockEdges m y r).Nonempty)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    2 * Module.finrank K ↥(unusedResponseSpace m y A ⊓ blockPlaneSum m y A l T) ≤
      (eligibleOverlapRows m y T).card := by
  have h := Submodule.finrank_mono (blockPlaneSum_unused_overlap_supported m y C A l hln T b hb hn hdis)
  have ht := unused_intersection_dimension m y C A hA (eligibleOverlapRows m y T)
  omega


private theorem weightedFaceAtom_off (l : S → HP (Finset V)) {f g : S} (h : g ≠ f) :
    weightedFaceAtom A l f g = 0 := by classical
  simp [weightedFaceAtom,Pi.single_eq_of_ne h]

theorem blockPlaneSum_rank_lower
    (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0) (T : Finset S)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t →
      Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    (∑ r ∈ T, ((tripleBlock m y r).card - 1)) ≤
      Module.finrank K (blockPlaneSum m y A l T) := by
  classical
  let I := Σ r : ↥T, ↥((tripleBlock m y r.val).erase r.val)
  let R := blockPlaneSum m y A l T
  let w (i : I) : R :=
    ⟨weightedFaceDiff A l i.2.val i.1.val,
      (le_iSup (fun q : ↥T => blockStressPlane A l (tripleBlock m y q.val)) i.1)
        (weightedFaceDiff_mem_block A l hln (Finset.mem_erase.mp i.2.property).2
          (root_mem_tripleBlock m y i.1.val))⟩
  have single_at (i j : I) (h : j ≠ i) : (w j).val i.2.val = 0 := by
    have hi := Finset.mem_erase.mp i.2.property
    have hj := Finset.mem_erase.mp j.2.property
    have hin1 : i.2.val ≠ j.1.val := by
      intro he
      by_cases hb : i.1 = j.1
      · exact hi.1 (he.trans (congrArg Subtype.val hb).symm)
      · exact Finset.disjoint_left.mp
          (hdis i.1.val i.1.property j.1.val j.1.property
            (fun k => hb (Subtype.ext k))) hi.2 (he.symm ▸ root_mem_tripleBlock m y j.1.val)
    have hin2 : i.2.val ≠ j.2.val := by
      intro he
      by_cases hb : i.1 = j.1
      · apply h
        exact Sigma.subtype_ext hb.symm he.symm
      · exact Finset.disjoint_left.mp
          (hdis i.1.val i.1.property j.1.val j.1.property
            (fun k => hb (Subtype.ext k))) hi.2 (he.symm ▸ hj.2)
    change weightedFaceDiff A l j.2.val j.1.val i.2.val = 0
    simp [weightedFaceDiff,weightedFaceAtom_off A l hin1,weightedFaceAtom_off A l hin2]
  have independent : LinearIndependent K w := by
    apply LinearIndependent.of_comp R.subtype
    apply linearIndependent_iff'.mpr
    intro s c hz i hi
    have he := congrFun hz i.2.val
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    rw [Finset.sum_eq_single i
      (fun j _ hne => by
        change c j * (w j).val i.2.val = 0
        rw [single_at i j hne,mul_zero]) (by simp [hi])] at he
    change c i * weightedFaceDiff A l i.2.val i.1.val i.2.val = 0 at he
    have hin := (Finset.mem_erase.mp i.2.property).1
    rw [weightedFaceDiff,Pi.sub_apply,weightedFaceAtom_off A l hin,sub_zero] at he
    simp only [weightedFaceAtom,Pi.single_eq_same] at he
    exact (mul_eq_zero.mp he).resolve_right (inv_ne_zero (hln _))
  have h := independent.fintype_card_le_finrank
  change Fintype.card I ≤ _ at h
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_coe,Finset.card_erase_of_mem (root_mem_tripleBlock m y _)] at h
  change (∑ x ∈ T.attach, ((tripleBlock m y x.val).card - 1)) ≤ _ at h
  have he : (∑ x ∈ T.attach, ((tripleBlock m y x.val).card - 1)) =
      ∑ r ∈ T, ((tripleBlock m y r).card - 1) := by
    refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb h
      exact Subtype.ext h
    · intro r hr
      exact ⟨⟨r,hr⟩,Finset.mem_attach _ _,rfl⟩
  exact he ▸ h


noncomputable def islandDefect (r : S) : ℕ := by
  classical
  exact if SaturatedBlock m y r ∧ (twoRowsIn m (tripleBlock m y r)).card = 0 then 1 else 0

private theorem local_double_budget (v a m0 : ℕ)
    (hvm : m0 + 1 ≤ v) (ha : a ≤ v) (hsat : v = m0 + 1 → a ≤ 1) :
    (v-a) + m0 + (if v ≠ m0 + 1 then a else 0) ≤
      2 * (v-1) + (if v = m0 + 1 ∧ a = 0 then 1 else 0) := by
  by_cases h : v = m0 + 1
  · have hh := hsat h
    by_cases hz : a = 0 <;> simp [h,hz] <;> omega
  · simp [h]
    omega

include C in
theorem block_joint_rank_inequality (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hln : ∀ f, l f ≠ 0) (T : Finset S) (b : S) (hb : StaticSelected m y b)
    (hn : ∀ r ∈ T, (tripleBlockEdges m y r).Nonempty)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    (∑ r ∈ T, ((tripleBlock m y r).card - (twoRowsIn m (tripleBlock m y r)).card +
        (tripleBlockEdges m y r).card)) ≤
      2 * (Module.finrank K ↥(unusedResponseSpace m y A ⊔ blockPlaneSum m y A l T) -
        (unusedEdges S m).card) + ∑ r ∈ T, islandDefect m y r := by
  classical
  let U := unusedResponseSpace m y A
  let W := blockPlaneSum m y A l T
  have hln' : ∀ f, A (l f) ≠ 0 := fun f h => hln f (hA (h.trans A.map_zero.symm))
  have hUi : Module.finrank K U = (unusedEdges S m).card := by
    unfold U unusedResponseSpace
    rw [finrank_span_eq_card (unused_response_linearIndependent m y C A hA),Fintype.card_coe]
  have hWi := blockPlaneSum_rank_lower m y A l hln' T hdis
  have hI := blockPlaneSum_unused_overlap_dimension m y C A hA l hln' T b hb hn hdis
  have hGrass := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hSup : Module.finrank K U ≤ Module.finrank K ↥(U ⊔ W) :=
    Submodule.finrank_mono le_sup_left
  have hlocal (r : S) (hr : r ∈ T) :
      ((tripleBlock m y r).card - (twoRowsIn m (tripleBlock m y r)).card +
        (tripleBlockEdges m y r).card) +
        (if ¬ SaturatedBlock m y r then (twoRowsIn m (tripleBlock m y r)).card else 0) ≤
      2 * ((tripleBlock m y r).card - 1) + islandDefect m y r := by
    have h0 := tripleBlock_column_count_le_rank m y C A hA l hl hln r b hb
    have h1 : 0 < (tripleBlock m y r).card := Finset.card_pos.mpr ⟨r,root_mem_tripleBlock m y r⟩
    have hle : (twoRowsIn m (tripleBlock m y r)).card ≤ (tripleBlock m y r).card :=
      Finset.card_le_card (fun f hf => ((mem_twoRowsIn m _ _).mp hf).1)
    have hs := saturated_block_two_rows_le_one m y C r b hb (hn r hr)
    have hh := local_double_budget (tripleBlock m y r).card (twoRowsIn m (tripleBlock m y r)).card
      (tripleBlockEdges m y r).card (by omega) hle hs
    have hn' : (tripleBlockEdges m y r).Nonempty := hn r hr
    simpa only [islandDefect,SaturatedBlock,SaturatedBlockCard,hn',true_and] using hh
  have hS := Finset.sum_le_sum (fun r hr => hlocal r hr)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hS
  have hE := eligibleOverlapRows_card m y T hdis
  unfold nonsaturatedRoots at hE
  rw [Finset.sum_filter] at hE
  change _ + (∑ r ∈ T, if ¬ SaturatedBlock m y r then _ else 0) ≤ _ at hS
  change (∑ r ∈ T, ((tripleBlock m y r).card - (twoRowsIn m (tripleBlock m y r)).card +
        (tripleBlockEdges m y r).card)) ≤
    2 * (Module.finrank K ↥(U ⊔ W) - (unusedEdges S m).card) +
      ∑ r ∈ T, islandDefect m y r
  change 2 * Module.finrank K ↥(U ⊓ W) ≤ _ at hI
  change _ ≤ Module.finrank K W at hWi
  rw [Finset.sum_add_distrib]
  omega


include C in
theorem block_joint_space_le_residual_range
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hln : ∀ f, l f ≠ 0) (T : Finset S) :
    unusedResponseSpace m y A ⊔ blockPlaneSum m y A l T ≤
      (residualAllowedMap m y C A).range := by
  refine sup_le ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    exact partial_response_mem_common_image m y C A hA q.val
      (unused_avoids_static_faces m y C (Finset.mem_sdiff.mp q.property).2)
  · apply iSup_le
    intro r
    exact entire_triple_block_plane_mem_image m y C A hprim hA l hl hln r.val

#print axioms block_joint_space_le_residual_range

#print axioms block_joint_rank_inequality

#print axioms blockPlaneSum_rank_lower
#print axioms blockPlaneSum_unused_overlap_supported
#print axioms blockPlaneSum_unused_overlap_dimension
end Global

#print axioms block_selected_incidence_count
#print axioms nontrivial_tripleBlock_proper
#print axioms saturated_block_two_rows_le_one
end BlockCounts
end StrictHeronHall
