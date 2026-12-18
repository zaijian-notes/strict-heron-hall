import StrictHeronHallR8
open scoped BigOperators
namespace StrictHeronHall

section Blocks
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

def IsolatedTripleEdge (a : S) : Prop :=
  (¬ StaticSelected m y a) ∧ (∀ b, ¬ RealPair m y a b) ∧
    localEdgeDegree faceEdges S (m a) = 3

/-- Two faces are linked exactly when an actual threefold isolated selected
    edge belongs to both. The link uses the same physical edge label. -/
def TripleFaceLink (f g : S) : Prop :=
  ∃ a : S, IsolatedTripleEdge m y a ∧ m a ∈ faceEdges f.val ∧ m a ∈ faceEdges g.val

abbrev TripleFaceReach (f g : S) := Relation.ReflTransGen (TripleFaceLink m y) f g

noncomputable def tripleBlock (r : S) : Finset S := by
  classical
  exact Finset.univ.filter (fun f => TripleFaceReach m y f r)

theorem mem_tripleBlock (f r : S) :
    f ∈ tripleBlock m y r ↔ TripleFaceReach m y f r := by
  classical
  simp [tripleBlock]

theorem root_mem_tripleBlock (r : S) : r ∈ tripleBlock m y r :=
  (mem_tripleBlock m y r r).mpr .refl

noncomputable def weightedFaceAtom (l : S → HP (Finset V)) (f : S) : S → K := by
  classical
  exact Pi.single f (A (l f))⁻¹

noncomputable def weightedFaceDiff (l : S → HP (Finset V)) (f g : S) : S → K :=
  weightedFaceAtom A l f - weightedFaceAtom A l g

theorem stress_weightedFaceAtom (l : S → HP (Finset V)) (f : S)
    (hf : A (l f) ≠ 0) : stressForm A l (weightedFaceAtom A l f) = 1 := by
  classical
  change (∑ b : S, A (l b) * Pi.single (M := fun _ : S => K) f (A (l f))⁻¹ b) = 1
  simp [Pi.single_apply,hf]

theorem stress_weightedFaceDiff (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0)
    (f g : S) : stressForm A l (weightedFaceDiff A l f g) = 0 := by
  simp [weightedFaceDiff,stress_weightedFaceAtom A l _ (hln _)]

private theorem weightedFaceAtom_off (l : S → HP (Finset V)) {f g : S} (h : g ≠ f) :
    weightedFaceAtom A l f g = 0 := by classical
  simp [weightedFaceAtom,Pi.single_eq_of_ne h]

include C in
theorem triple_face_link_diff_mem (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hn : ∀ f, l f ≠ 0) {f g : S} (h : TripleFaceLink m y f g) :
    weightedFaceDiff A l f g ∈ (residualAllowedMap m y C A).range := by
  obtain ⟨a,⟨ha,hi,hd⟩,hf,hg⟩ := h
  apply isolated_degree_three_stress_plane_mem_image m y C A hprim hA l hl hn a ha hi hd
  · exact stress_weightedFaceDiff A l (fun r h => hn r (hA (h.trans A.map_zero.symm))) f g
  · intro r hr
    have hrf : r ≠ f := fun he => hr (he.symm ▸ hf)
    have hrg : r ≠ g := fun he => hr (he.symm ▸ hg)
    simp [weightedFaceDiff, weightedFaceAtom_off A l hrf,weightedFaceAtom_off A l hrg]

include C in
theorem triple_face_path_diff_mem (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hn : ∀ f, l f ≠ 0) {f g : S} (h : TripleFaceReach m y f g) :
    weightedFaceDiff A l f g ∈ (residualAllowedMap m y C A).range := by
  induction h with
  | refl => simp [weightedFaceDiff]
  | @tail b c _ hbc ih =>
    have hbc' := triple_face_link_diff_mem m y C A hprim hA l hl hn hbc
    have hsum := (residualAllowedMap m y C A).range.add_mem ih hbc'
    simpa only [weightedFaceDiff,sub_add_sub_cancel] using hsum

/-- Supported vectors with vanishing global weighted stress. -/
def blockStressPlane (l : S → HP (Finset V)) (B : Finset S) : Submodule K (S → K) where
  carrier := { u | stressForm A l u = 0 ∧ ∀ f, f ∉ B → u f = 0 }
  zero_mem' := ⟨map_zero _,by simp⟩
  add_mem' := by
    rintro u v ⟨hu,hus⟩ ⟨hv,hvs⟩
    exact ⟨by rw [map_add,hu,hv,add_zero], fun f hf => by simp [hus f hf,hvs f hf]⟩
  smul_mem' := by
    rintro c u ⟨hu,hs⟩
    exact ⟨by rw [map_smul,hu,smul_zero],fun f hf => by simp [hs f hf]⟩

omit [DecidableEq V] in
theorem blockStressPlane_mem (l : S → HP (Finset V)) (B : Finset S) (u : S → K) :
    u ∈ blockStressPlane A l B ↔ stressForm A l u = 0 ∧ ∀ f, f ∉ B → u f = 0 := Iff.rfl

theorem weightedFaceDiff_mem_block (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0)
    {B : Finset S} {f g : S} (hf : f ∈ B) (hg : g ∈ B) :
    weightedFaceDiff A l f g ∈ blockStressPlane A l B := by
  refine ⟨stress_weightedFaceDiff A l hln f g,?_⟩
  intro r hr
  have hrf : r ≠ f := fun h => hr (h.symm ▸ hf)
  have hrg : r ≠ g := fun h => hr (h.symm ▸ hg)
  simp [weightedFaceDiff,weightedFaceAtom_off A l hrf,weightedFaceAtom_off A l hrg]

/-- An explicit expansion in root differences. This does not count the
    overlapping three-face planes separately. -/
theorem blockStressPlane_root_expansion (l : S → HP (Finset V)) (hln : ∀ f, A (l f) ≠ 0)
    (B : Finset S) (r : S) (u : S → K) (hu : u ∈ blockStressPlane A l B) :
    (∑ f ∈ B, (A (l f) * u f) • weightedFaceDiff A l f r) = u := by
  classical
  have ⟨hz,hu⟩ := (blockStressPlane_mem A l B u).mp hu
  have hB : (∑ f ∈ B, A (l f) * u f) = 0 := by
    have hh : (∑ f ∈ B, A (l f) * u f) = ∑ f : S, A (l f) * u f :=
      Finset.sum_subset (Finset.subset_univ _) (fun f _ hf => by rw [hu f hf,mul_zero])
    exact hh.trans hz
  simp only [weightedFaceDiff,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hB,zero_smul,sub_zero]
  funext f
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,weightedFaceAtom,Pi.single_apply]
  by_cases hf : f ∈ B
  · rw [Finset.sum_eq_single f (fun b _ hb => by simp [Ne.symm hb]) (by simp [hf])]
    simp only [ite_true]
    rw [mul_assoc,mul_left_comm, mul_inv_cancel₀ (hln f),mul_one]
  · have hz' : ∀ b ∈ B, A (l b) * u b * (if f = b then (A (l b))⁻¹ else 0) = 0 :=
      fun b hb => by
        have h : f ≠ b := fun h => hf (h.symm ▸ hb)
        simp [h]
    rw [Finset.sum_eq_zero hz',hu f hf]

include C in
theorem entire_triple_block_plane_mem_image
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hn : ∀ f, l f ≠ 0) (r : S) :
    blockStressPlane A l (tripleBlock m y r) ≤ (residualAllowedMap m y C A).range := by
  intro u hu
  have hln : ∀ f, A (l f) ≠ 0 := fun f h => hn f (hA (h.trans A.map_zero.symm))
  rw [← blockStressPlane_root_expansion A l hln _ r u hu]
  exact Submodule.sum_mem _ (fun f hf =>
    Submodule.smul_mem _ _ (triple_face_path_diff_mem m y C A hprim hA l hl hn
      ((mem_tripleBlock m y f r).mp hf)))


/-- Deleting a root coordinate is an isomorphism from the weighted
    hyperplane onto the other coordinates in its block. -/
noncomputable def blockStressPlaneEquivErase (l : S → HP (Finset V))
    (hln : ∀ f, A (l f) ≠ 0) (B : Finset S) (r : S) (hr : r ∈ B) :
    blockStressPlane A l B ≃ₗ[K] (↥(B.erase r) → K) := by
  classical
  let P := blockStressPlane A l B
  let cut : P →ₗ[K] (↥(B.erase r) → K) :=
    { toFun := fun u f => u.val f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective cut ⟨?_,?_⟩
  · intro u v he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have h := (blockStressPlane_mem A l B (u.val-v.val)).mp (P.sub_mem u.property v.property)
    apply stress_support_recovers_deleted_coordinate A l r (hln r) _ h.1
    intro f hf
    by_cases hb : f ∈ B
    · have hh := congrFun he ⟨f,Finset.mem_erase.mpr ⟨hf,hb⟩⟩
      exact sub_eq_zero.mpr hh
    · exact h.2 f hb
  · intro v
    let u : S → K := ∑ f : ↥(B.erase r),
      (A (l f.val) * v f) • weightedFaceDiff A l f.val r
    have hu : u ∈ P := Submodule.sum_mem _ (fun f _ =>
      Submodule.smul_mem _ _ (weightedFaceDiff_mem_block A l hln
        (Finset.mem_erase.mp f.property).2 hr))
    refine ⟨⟨u,hu⟩,?_⟩
    funext f
    change u f.val = v f
    have hfr : f.val ≠ r := (Finset.mem_erase.mp f.property).1
    simp only [u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,weightedFaceDiff,Pi.sub_apply,
      weightedFaceAtom,Pi.single_apply,ite_eq_right hfr,sub_zero]
    rw [Finset.sum_eq_single f (fun b _ hb => by
      have h : f.val ≠ b.val := fun he => hb (Subtype.ext he.symm)
      simp [h]) (by simp)]
    simp only [ite_true]
    rw [mul_assoc,mul_left_comm,mul_inv_cancel₀ (hln f.val),mul_one]

theorem blockStressPlane_finrank (l : S → HP (Finset V))
    (hln : ∀ f, A (l f) ≠ 0) (B : Finset S) (r : S) (hr : r ∈ B) :
    Module.finrank K (blockStressPlane A l B) = B.card - 1 := by
  classical
  rw [(blockStressPlaneEquivErase A l hln B r hr).finrank_eq,Module.finrank_pi,
    Fintype.card_coe,Finset.card_erase_of_mem hr]

include C in
theorem one_triple_block_rank_lower_bound
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hn : ∀ f, l f ≠ 0) (r : S) :
    (tripleBlock m y r).card - 1 ≤ Module.finrank K (residualAllowedMap m y C A).range := by
  have hln : ∀ f, A (l f) ≠ 0 := fun f h => hn f (hA (h.trans A.map_zero.symm))
  rw [← blockStressPlane_finrank A l hln _ r (root_mem_tripleBlock m y r)]
  exact Submodule.finrank_mono (entire_triple_block_plane_mem_image m y C A hprim hA l hl hn r)


include C in
theorem proper_selected_columns_independent (hA : Function.Injective A)
    (T : Finset S) (b : S) (hb : b ∉ T) :
    LinearIndependent K (fun a : ↥T => actualColumn m A a.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc a ha
  let u : S → K := ∑ i ∈ s, c i • Pi.single i.val 1
  have hu : (MappedHeronM m A).mulVec u = 0 := by
    change (MappedHeronM m A).mulVec (∑ i ∈ s, c i • Pi.single i.val 1) = 0
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul,Matrix.mulVec_single_one]
    change (∑ i ∈ s, c i • actualColumn m A i.val) = 0
    exact hc
  have hub : u b = 0 := by
    simp only [u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    have hn : b ≠ i.val := fun he => hb (he.symm ▸ i.property)
    simp [Pi.single_eq_of_ne hn]
  have huz := mapped_kernel_unique_at_coordinate m y C A hA b u hu hub
  have hh := congrFun huz a.val
  simp only [u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
  rw [Finset.sum_eq_single a (fun i _ hi => by
    have hn : a.val ≠ i.val := fun he => hi (Subtype.ext he.symm)
    simp [Pi.single_eq_of_ne hn]) (by simp [ha])] at hh
  simpa using hh

/-- All isolated triple columns meeting a block. Their entire
    neighborhoods are in the same block, not just the first face. -/
noncomputable def tripleBlockEdges (r : S) : Finset S := by
  classical
  exact Finset.univ.filter (fun a => IsolatedTripleEdge m y a ∧
    ∃ f ∈ tripleBlock m y r, m a ∈ faceEdges f.val)

theorem mem_tripleBlockEdges (a r : S) :
    a ∈ tripleBlockEdges m y r ↔ IsolatedTripleEdge m y a ∧
      ∃ f ∈ tripleBlock m y r, m a ∈ faceEdges f.val := by
  classical
  simp [tripleBlockEdges]

theorem tripleBlockEdges_all_faces {a r f : S} (ha : a ∈ tripleBlockEdges m y r)
    (hf : m a ∈ faceEdges f.val) : f ∈ tripleBlock m y r := by
  obtain ⟨ha,g,hg,hig⟩ := (mem_tripleBlockEdges m y a r).mp ha
  exact (mem_tripleBlock m y f r).mpr
    ((Relation.ReflTransGen.single (r := TripleFaceLink m y) ⟨a,ha,hf,hig⟩).trans
      ((mem_tripleBlock m y g r).mp hg))

include C in
theorem tripleBlock_column_count_le_rank (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (r b : S) (hb : StaticSelected m y b) :
    (tripleBlockEdges m y r).card ≤ (tripleBlock m y r).card - 1 := by
  classical
  let T := tripleBlockEdges m y r
  let B := tripleBlock m y r
  have hnot : b ∉ T := fun h => (mem_tripleBlockEdges m y b r).mp h |>.1.1 hb
  let v (a : ↥T) : blockStressPlane A l B :=
    ⟨actualColumn m A a.val,⟨stress_zero_on_actual_column m A l hl a.val, by
      intro f hf
      have h : m a.val ∉ faceEdges f.val :=
        fun h => hf (tripleBlockEdges_all_faces m y a.property h)
      simp [actualColumn,HeronM,jacobian,entry,h]⟩⟩
  have hI : LinearIndependent K v :=
    LinearIndependent.of_comp (blockStressPlane A l B).subtype
      (proper_selected_columns_independent m y C A hA T b hnot)
  have hln : ∀ f, A (l f) ≠ 0 := fun f h => hn f (hA (h.trans A.map_zero.symm))
  have hrank := hI.fintype_card_le_finrank
  rw [blockStressPlane_finrank A l hln B r (root_mem_tripleBlock m y r),Fintype.card_coe] at hrank
  exact hrank


theorem tripleFaceReach_symm {f g : S} (h : TripleFaceReach m y f g) :
    TripleFaceReach m y g f := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨a,ha,hf,hg⟩ := h
    exact (Relation.ReflTransGen.single (r := TripleFaceLink m y) ⟨a,ha,hg,hf⟩).trans ih

theorem triple_blocks_eq_or_disjoint (r t : S) :
    tripleBlock m y r = tripleBlock m y t ∨ Disjoint (tripleBlock m y r) (tripleBlock m y t) := by
  classical
  by_cases h : TripleFaceReach m y r t
  · left
    ext f
    simp only [mem_tripleBlock]
    exact ⟨fun hf => hf.trans h,fun hf => hf.trans (tripleFaceReach_symm m y h)⟩
  · right
    rw [Finset.disjoint_left]
    intro f hr ht
    exact h ((tripleFaceReach_symm m y ((mem_tripleBlock m y f r).mp hr)).trans
      ((mem_tripleBlock m y f t).mp ht))

include C in
/-- One independent rooted difference for every non-root face of every block.
    Disjoint blocks are combined in the very same response image. -/
theorem disjoint_triple_blocks_combined_rank
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hn : ∀ f, l f ≠ 0) (T : Finset S)
    (hdis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t →
      Disjoint (tripleBlock m y r) (tripleBlock m y t)) :
    (∑ r ∈ T, ((tripleBlock m y r).card - 1)) ≤
      Module.finrank K (residualAllowedMap m y C A).range := by
  classical
  let I := Σ r : ↥T, ↥((tripleBlock m y r.val).erase r.val)
  let R := (residualAllowedMap m y C A).range
  have hln : ∀ f, A (l f) ≠ 0 := fun f h => hn f (hA (h.trans A.map_zero.symm))
  let w (i : I) : R :=
    ⟨weightedFaceDiff A l i.2.val i.1.val,
      triple_face_path_diff_mem m y C A hprim hA l hl hn
        ((mem_tripleBlock m y i.2.val i.1.val).mp
         (Finset.mem_erase.mp i.2.property).2)⟩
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

#print axioms triple_blocks_eq_or_disjoint
#print axioms disjoint_triple_blocks_combined_rank


/-- A whole unused-edge support, as a set of actual face rows. -/
noncomputable def unusedIncidentRows (q : Finset V) : Finset S := by
  classical
  exact Finset.univ.filter (fun f : S => q ∈ faceEdges f.val)

theorem mem_unusedIncidentRows (q : Finset V) (f : S) :
    f ∈ unusedIncidentRows q ↔ q ∈ faceEdges f.val := by
  classical
  simp [unusedIncidentRows]

theorem unusedIncidentRows_card (q : Finset V) :
    (unusedIncidentRows (S := S) q).card = localEdgeDegree faceEdges S q := by
  classical
  have h := sum_incident_eq_localEdgeDegree faceEdges S q
  rw [Finset.sum_boole] at h
  exact h

noncomputable def unusedFullyIn (B : Finset S) : Finset (Finset V) := by
  classical
  exact (unusedEdges S m).filter (fun q => unusedIncidentRows q ⊆ B)

include C in
theorem unusedFullyIn_count (B : Finset S) :
    2 * (unusedFullyIn m B).card ≤ B.card := by
  classical
  let U := unusedFullyIn m B
  have hdis : (↑U : Set (Finset V)).PairwiseDisjoint (unusedIncidentRows (S := S)) := by
    intro q hq p hp hne
    change Disjoint (unusedIncidentRows (S := S) q) (unusedIncidentRows (S := S) p)
    rw [Finset.disjoint_left]
    intro f hf hg
    have hq' := (Finset.mem_filter.mp hq).1
    have hp' := (Finset.mem_filter.mp hp).1
    have hqf := Finset.mem_sdiff.mpr ⟨(mem_unusedIncidentRows q f).mp hf,
      (Finset.mem_sdiff.mp hq').2⟩
    have hpf := Finset.mem_sdiff.mpr ⟨(mem_unusedIncidentRows p f).mp hg,
      (Finset.mem_sdiff.mp hp').2⟩
    rw [unused_edges_in_row_singleton S m C.tri C.inj C.matched C.singular C.minimal f q hqf,
      Finset.mem_singleton] at hpf
    exact hne hpf.symm
  have hsub : U.biUnion (unusedIncidentRows (S := S)) ⊆ B :=
    Finset.biUnion_subset.mpr (fun q hq => (Finset.mem_filter.mp hq).2)
  have hsum : (∑ q ∈ U, 2) ≤ ∑ q ∈ U, (unusedIncidentRows (S := S) q).card := by
    apply Finset.sum_le_sum
    intro q hq
    rw [unusedIncidentRows_card]
    exact unused_edge_degree_at_least_two S m C.tri C.inj C.matched C.singular C.minimal q
      (Finset.mem_filter.mp hq).1
  have ht := hsum.trans ((Finset.card_biUnion hdis).symm.le.trans (Finset.card_le_card hsub))
  simpa [Nat.mul_comm, U] using ht

include C in
theorem unused_combination_obeys_whole_support (hA : Function.Injective A)
    (B : Finset S) (c : ↥(unusedEdges S m) → K)
    (h : ∀ f ∉ B,
      ∑ q : ↥(unusedEdges S m), c q * sharedResponse m y A (MvPolynomial.pderiv q.val) 0 f = 0)
    (q : ↥(unusedEdges S m)) (hq : c q ≠ 0) :
    unusedIncidentRows q.val ⊆ B := by
  classical
  intro f hf
  by_contra hfB
  have he := h f hfB
  have hqf := (mem_unusedIncidentRows q.val f).mp hf
  have hs := unused_edges_in_row_singleton S m C.tri C.inj C.matched C.singular C.minimal
    f q.val (Finset.mem_sdiff.mpr ⟨hqf,(Finset.mem_sdiff.mp q.property).2⟩)
  rw [Finset.sum_eq_single q] at he
  · exact hq ((mul_eq_zero.mp he).resolve_right
      (unused_response_nonzero_at_each_face m y C A hA q.val f
        (Finset.mem_sdiff.mp q.property).2 hqf))
  · intro p _ hp
    have hn : p.val ∉ faceEdges f.val := by
      intro h'
      have hpf := Finset.mem_sdiff.mpr ⟨h',(Finset.mem_sdiff.mp p.property).2⟩
      rw [hs,Finset.mem_singleton] at hpf
      exact hp (Subtype.ext hpf)
    rw [partial_response_zero_off_edge m y A p.val f hn,mul_zero]
  · simp


omit [DecidableEq V] in
def rowsSupportedIn (B : Finset S) : Submodule K (S → K) where
  carrier := { u | ∀ f ∉ B, u f = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv f hf
    change u f + v f = 0
    rw [hu f hf,hv f hf,add_zero]
  smul_mem' := fun c u hu f hf => by
    change c * u f = 0
    rw [hu f hf,mul_zero]

noncomputable def unusedResponseSpace : Submodule K (S → K) :=
  Submodule.span K (Set.range (fun q : ↥(unusedEdges S m) =>
    sharedResponse m y A (MvPolynomial.pderiv q.val) 0))

include C in
/-- The intersection dimension is bounded by unused edges whose whole
    support is available, and hence by half the available row count. -/
theorem unused_intersection_dimension (hA : Function.Injective A) (B : Finset S) :
    2 * Module.finrank K ↥(unusedResponseSpace m y A ⊓ rowsSupportedIn (K := K) B) ≤ B.card := by
  classical
  let Good := ↥(unusedFullyIn m B)
  let v (q : Good) := sharedResponse m y A (MvPolynomial.pderiv q.val) 0
  let W := Submodule.span K (Set.range v)
  have hW : unusedResponseSpace m y A ⊓ rowsSupportedIn B ≤ W := by
    intro u hu
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu.1
    have hcut (f : S) (hf : f ∉ B) :
        (∑ q : ↥(unusedEdges S m),
          c q * sharedResponse m y A (MvPolynomial.pderiv q.val) 0 f) = 0 := by
      have h := congrFun hc f
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
      exact h.trans (hu.2 f hf)
    rw [← hc]
    apply Submodule.sum_mem
    intro q _
    by_cases h : c q = 0
    · simp [h]
    · have hq := unused_combination_obeys_whole_support m y C A hA B c hcut q h
      let q' : Good := ⟨q.val,Finset.mem_filter.mpr ⟨q.property,hq⟩⟩
      exact Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_range_self q'))
  have hh := Submodule.finrank_mono hW
  let := Fintype.ofFinite (Set.range v)
  have hn := finrank_span_le_card (R := K) (Set.range v)
  rw [Set.toFinset_card] at hn
  have hz : Fintype.card (Set.range v) ≤ Fintype.card Good :=
    Fintype.card_le_of_surjective (Set.rangeFactorization v) Set.rangeFactorization_surjective
  have hcard : Fintype.card Good = (unusedFullyIn m B).card := Fintype.card_coe _
  have hb := unusedFullyIn_count m y C B
  change Module.finrank K W ≤ _ at hn
  omega

#print axioms unused_intersection_dimension

#print axioms unusedFullyIn_count
#print axioms unused_combination_obeys_whole_support

#print axioms proper_selected_columns_independent
#print axioms tripleBlock_column_count_le_rank

#print axioms blockStressPlane_finrank
#print axioms one_triple_block_rank_lower_bound

#print axioms triple_face_path_diff_mem
#print axioms blockStressPlane_root_expansion
#print axioms entire_triple_block_plane_mem_image
end Blocks
end StrictHeronHall
