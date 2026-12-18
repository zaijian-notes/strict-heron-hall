import StrictHeronHallR12
open scoped BigOperators
open MvPolynomial
namespace StrictHeronHall
section Expand
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

omit [DecidableEq V] in
theorem edgeVelocityDerivation_apply (v : S → HP (Finset V)) (p : HP (Finset V)) :
    edgeVelocityDerivation m v p = ∑ a : S, v a * pderiv (m a) p := by
  let ev : EdgeDerivation V →+ HP (Finset V) :=
    ⟨⟨fun D => D p,zero_apply (F := EdgeDerivation V) _⟩,fun D E => add_apply D E _⟩
  change ev (∑ a : S, v a • pderiv (m a)) = _
  rw [map_sum]
  rfl

theorem sharedResponse_edgeVelocity_expand (v : S → HP (Finset V)) (u : S → K) (f : S) :
    sharedResponse m y A (edgeVelocityDerivation m v) u f =
      (∑ a : S, A (v a) * actualPartialResponse m y A a f) +
        ∑ a : S, actualColumn m A a f * u a := by
  simp only [actualPartialResponse,actualColumn,sharedResponse,edgeVelocityDerivation_apply,
    map_sum,map_mul,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_assoc _ _ _

noncomputable def translationTerm (q : PairComponent m y) (f a : S) : K := by
  classical
  exact if InActiveComponent m y q a then actualPartialResponse m y A a f +
    (A (y a) / A (X (m a))) * actualColumn m A a f else 0

noncomputable def scalingTerm (q : PairComponent m y) (f a : S) : K := by
  classical
  exact if InActiveComponent m y q a then A (X (m a)) * actualPartialResponse m y A a f else 0

theorem translation_response_sum (q : PairComponent m y) (f : S) :
    sharedResponse m y A (translateComponent m y q) (translationCompensator m y A q) f =
      ∑ a : S, translationTerm m y A q f a := by
  classical
  unfold translateComponent
  rw [sharedResponse_edgeVelocity_expand,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : InActiveComponent m y q a <;> simp [translationTerm,translationCompensator,h,mul_comm]

theorem scaling_response_sum (q : PairComponent m y) (f : S) :
    sharedResponse m y A (scaleComponent m y q) 0 f =
      ∑ a : S, scalingTerm m y A q f a := by
  classical
  unfold scaleComponent
  rw [sharedResponse_edgeVelocity_expand]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : InActiveComponent m y q a <;> simp [scalingTerm,h]

theorem actualColumn_zero_off_edge (f a : S) (h : m a ∉ faceEdges f.val) :
    actualColumn m A a f = 0 := by
  simp [actualColumn,HeronM,jacobian,entry,h]

theorem actualColumn_ne_zero_on_edge (hA : Function.Injective A) (f a : S)
    (h : m a ∈ faceEdges f.val) : actualColumn m A a f ≠ 0 := by
  intro hz
  have hp : HeronM m f a = 0 := hA (hz.trans A.map_zero.symm)
  have hd := congrArg (pderiv (R := ℚ) (m a)) hp
  simp [HeronM,jacobian,derivative_entry,h] at hd

theorem translationTerm_zero_off_edge (q : PairComponent m y) (f a : S)
    (h : m a ∉ faceEdges f.val) : translationTerm m y A q f a = 0 := by
  classical
  simp [translationTerm,actualColumn_zero_off_edge m A f a h,actualPartialResponse,
    partial_response_zero_off_edge m y A (m a) f h]

theorem scalingTerm_zero_off_edge (q : PairComponent m y) (f a : S)
    (h : m a ∉ faceEdges f.val) : scalingTerm m y A q f a = 0 := by
  classical
  simp [scalingTerm,actualPartialResponse,partial_response_zero_off_edge m y A (m a) f h]

#print axioms sharedResponse_edgeVelocity_expand
#print axioms translation_response_sum
#print axioms scaling_response_sum
end Expand

section CompressedTerms
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

noncomputable def compressedPositions (T : Finset S) :
    CompressedIndex m y T → Finset (Sigma (fun _ : S => S))
  | .inl f => ({f.val} : Finset S).sigma (selectedRowLabels m)
  | .inr r => blockBoundaryPositions m y r.val

noncomputable def compressedPositionWeight (l : S → HP (Finset V)) (T : Finset S) :
    CompressedIndex m y T → S → K
  | .inl _, _ => 1
  | .inr _, f => A (l f)

theorem compressedPositionWeight_ne_zero (l : S → HP (Finset V)) (hn : ∀ f, A (l f) ≠ 0)
    (T : Finset S) (i : CompressedIndex m y T) (f : S) :
    compressedPositionWeight m y A l T i f ≠ 0 := by
  cases i <;> simp [compressedPositionWeight,hn]

theorem compressedPositions_incident (T : Finset S) (i : CompressedIndex m y T)
    (z : Sigma (fun _ : S => S)) (hz : z ∈ compressedPositions m y T i) :
    m z.snd ∈ faceEdges z.fst.val := by
  cases z with
  | mk f a =>
    cases i with
    | inl g =>
      exact (mem_selectedRowLabels m f a).mp (Finset.mem_sigma.mp hz).2
    | inr r =>
      exact ((mem_blockBoundaryPositions m y r.val f a).mp hz).2.1

theorem compress_sum_by_real_positions (l : S → HP (Finset V)) (T : Finset S)
    (t : S → S → K) (hoff : ∀ f a, m a ∉ faceEdges f.val → t f a = 0)
    (hi : ∀ f a, IsolatedTripleEdge m y a → t f a = 0)
    (i : CompressedIndex m y T) :
    compressResidual m y A l T (fun f => ∑ a : S, t f a) i =
      ∑ z ∈ compressedPositions m y T i, compressedPositionWeight m y A l T i z.fst * t z.fst z.snd := by
  classical
  cases i with
  | inl f =>
    change (∑ a : S, t f.val a) =
      ∑ z ∈ ({f.val} : Finset S).sigma (selectedRowLabels m), 1 * t z.fst z.snd
    rw [Finset.sum_sigma ({f.val} : Finset S) (selectedRowLabels m)
      (fun z => 1 * t z.fst z.snd),Finset.sum_singleton]
    simp only [one_mul]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun a _ hn =>
      hoff _ _ (fun h => hn ((mem_selectedRowLabels m f.val a).mpr h)))
  | inr r =>
    let B := tripleBlock m y r.val
    let E := tripleBlockEdges m y r.val
    change (∑ f ∈ B, A (l f) * ∑ a : S, t f a) =
      ∑ z ∈ B.sigma (fun f => selectedRowLabels m f \ E), A (l z.fst) * t z.fst z.snd
    rw [Finset.sum_sigma B (fun f => selectedRowLabels m f \ E)
      (fun z => A (l z.fst) * t z.fst z.snd)]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ hn
    by_cases h : m a ∈ faceEdges f.val
    · have hE : a ∈ E := by
        by_contra hh
        exact hn (Finset.mem_sdiff.mpr ⟨(mem_selectedRowLabels m f a).mpr h,hh⟩)
      rw [hi _ _ ((mem_tripleBlockEdges m y a r.val).mp hE).1,mul_zero]
    · rw [hoff _ _ h,mul_zero]

/-- Components used after eliminating triple-isolated columns. -/
def RetainedComponent (q : PairComponent m y) : Prop :=
  ∀ a, InActiveComponent m y q a → ¬ IsolatedTripleEdge m y a

theorem compressed_translation_terms (l : S → HP (Finset V)) (T : Finset S)
    (q : PairComponent m y) (hq : RetainedComponent m y q) (i : CompressedIndex m y T) :
    compressResidual m y A l T
        (sharedResponse m y A (translateComponent m y q) (translationCompensator m y A q)) i =
      ∑ z ∈ compressedPositions m y T i,
        compressedPositionWeight m y A l T i z.fst * translationTerm m y A q z.fst z.snd := by
  classical
  rw [show sharedResponse m y A (translateComponent m y q) (translationCompensator m y A q) =
    (fun f => ∑ a : S, translationTerm m y A q f a) from funext (translation_response_sum m y A q)]
  exact compress_sum_by_real_positions m y A l T _ (translationTerm_zero_off_edge m y A q)
    (fun f a h => by have hh : ¬ InActiveComponent m y q a := fun hm => hq a hm h; simp [translationTerm,hh]) i

theorem compressed_scaling_terms (l : S → HP (Finset V)) (T : Finset S)
    (q : PairComponent m y) (hq : RetainedComponent m y q) (i : CompressedIndex m y T) :
    compressResidual m y A l T (sharedResponse m y A (scaleComponent m y q) 0) i =
      ∑ z ∈ compressedPositions m y T i,
        compressedPositionWeight m y A l T i z.fst * scalingTerm m y A q z.fst z.snd := by
  classical
  rw [show sharedResponse m y A (scaleComponent m y q) 0 =
    (fun f => ∑ a : S, scalingTerm m y A q f a) from funext (scaling_response_sum m y A q)]
  exact compress_sum_by_real_positions m y A l T _ (scalingTerm_zero_off_edge m y A q)
    (fun f a h => by have hh : ¬ InActiveComponent m y q a := fun hm => hq a hm h; simp [scalingTerm,hh]) i


abbrev SingleComponentPosition (T : Finset S) (q : PairComponent m y)
    (i : CompressedIndex m y T) (z : Sigma (fun _ : S => S)) : Prop :=
  z ∈ compressedPositions m y T i ∧ InActiveComponent m y q z.snd ∧
  ∀ p ∈ compressedPositions m y T i, InActiveComponent m y q p.snd → p = z

noncomputable def compressedTranslation (l : S → HP (Finset V)) (T : Finset S)
    (q : PairComponent m y) : CompressedIndex m y T → K :=
  compressResidual m y A l T (sharedResponse m y A (translateComponent m y q)
    (translationCompensator m y A q))

noncomputable def compressedScaling (l : S → HP (Finset V)) (T : Finset S)
    (q : PairComponent m y) : CompressedIndex m y T → K :=
  compressResidual m y A l T (sharedResponse m y A (scaleComponent m y q) 0)

theorem compressed_responses_single_position (l : S → HP (Finset V)) (T : Finset S)
    (q : PairComponent m y) (hq : RetainedComponent m y q) (i : CompressedIndex m y T)
    (z : Sigma (fun _ : S => S)) (hz : SingleComponentPosition m y T q i z) :
    compressedTranslation m y A l T q i = compressedPositionWeight m y A l T i z.fst *
      (actualPartialResponse m y A z.snd z.fst +
       (A (y z.snd) / A (X (m z.snd))) * actualColumn m A z.snd z.fst) ∧
    compressedScaling m y A l T q i = compressedPositionWeight m y A l T i z.fst *
      (A (X (m z.snd)) * actualPartialResponse m y A z.snd z.fst) := by
  classical
  obtain ⟨hz,hqz,hu⟩ := hz
  constructor
  · rw [compressedTranslation,compressed_translation_terms m y A l T q hq,
      Finset.sum_eq_single z (fun p hp hne => by
        have hno : ¬ InActiveComponent m y q p.snd := fun hh => hne (hu p hp hh)
        simp [translationTerm,hno]) (by simp [hz])]
    simp [translationTerm,hqz]
  · rw [compressedScaling,compressed_scaling_terms m y A l T q hq,
      Finset.sum_eq_single z (fun p hp hne => by
        have hno : ¬ InActiveComponent m y q p.snd := fun hh => hne (hu p hp hh)
        simp [scalingTerm,hno]) (by simp [hz])]
    simp [scalingTerm,hqz]

include C in
theorem compressed_responses_nonzero_at_single_position (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : ∀ f, A (l f) ≠ 0) (T : Finset S)
    (q : PairComponent m y) (hq : RetainedComponent m y q) (i : CompressedIndex m y T)
    (z : Sigma (fun _ : S => S)) (hz : SingleComponentPosition m y T q i z) :
    compressedTranslation m y A l T q i ≠ 0 ∨ compressedScaling m y A l T q i ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨ha,hb⟩ := compressed_responses_single_position m y A l T q hq i z hz
  have hw := compressedPositionWeight_ne_zero m y A l hl T i z.fst
  have hx : A (X (m z.snd)) ≠ 0 := fun hz => X_ne_zero _ (hA (hz.trans A.map_zero.symm))
  have hy : A (y z.snd) ≠ 0 := fun hz => C.nonzero _ (hA (hz.trans A.map_zero.symm))
  have hc := actualColumn_ne_zero_on_edge m A hA z.fst z.snd
    (compressedPositions_incident m y T i z hz.1)
  have ht := hb.symm.trans h.2
  have hzero := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hw)).resolve_left hx
  have ha' := ha.symm.trans h.1
  rw [hzero,zero_add] at ha'
  exact (mul_ne_zero hw (mul_ne_zero (div_ne_zero hy hx) hc)) ha'

theorem compressed_responses_zero_without_position (l : S → HP (Finset V)) (T : Finset S)
    (q : PairComponent m y) (hq : RetainedComponent m y q) (i : CompressedIndex m y T)
    (hz : ∀ p ∈ compressedPositions m y T i, ¬ InActiveComponent m y q p.snd) :
    compressedTranslation m y A l T q i = 0 ∧ compressedScaling m y A l T q i = 0 := by
  classical
  constructor
  · rw [compressedTranslation,compressed_translation_terms m y A l T q hq]
    exact Finset.sum_eq_zero (fun p hp => by simp [translationTerm,hz p hp])
  · rw [compressedScaling,compressed_scaling_terms m y A l T q hq]
    exact Finset.sum_eq_zero (fun p hp => by simp [scalingTerm,hz p hp])

include C in
theorem compressed_responses_independent_via_single_edge_positions
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hln : ∀ f, l f ≠ 0) (T : Finset S) (q : PairComponent m y) (hq : RetainedComponent m y q)
    (a f₀ : S) (ha : ¬ StaticSelected m y a) (R : Finset (CompressedIndex m y T))
    (hvis : ∀ f : S, f ≠ f₀ → m a ∈ faceEdges f.val →
      ∃ i ∈ R, SingleComponentPosition m y T q i ⟨f,a⟩)
    (s t : K) (h : ∀ i ∈ R, s * compressedTranslation m y A l T q i +
      t * compressedScaling m y A l T q i = 0) :
    s = 0 ∧ t = 0 := by
  let x := A (X (m a))
  let z := A (y a) / x
  have hx : x ≠ 0 := fun hz => X_ne_zero _ (hA (hz.trans A.map_zero.symm))
  have hz : z ≠ 0 := div_ne_zero (fun hz => C.nonzero a (hA (hz.trans A.map_zero.symm))) hx
  have hln' (f : S) : A (l f) ≠ 0 := fun hz => hln f (hA (hz.trans A.map_zero.symm))
  have hr (f : S) (hf : f ≠ f₀) :
      (s*z) * actualColumn m A a f + (s+t*x) * actualPartialResponse m y A a f = 0 := by
    by_cases he : m a ∈ faceEdges f.val
    · obtain ⟨i,hi,hh⟩ := hvis f hf he
      obtain ⟨h1,h2⟩ := compressed_responses_single_position m y A l T q hq i ⟨f,a⟩ hh
      have h' := h i hi
      rw [h1,h2] at h'
      let d := compressedPositionWeight m y A l T i f
      have hd : d ≠ 0 := compressedPositionWeight_ne_zero m y A l hln' T i f
      change s * (d * (actualPartialResponse m y A a f + z * actualColumn m A a f)) +
        t * (d * (x * actualPartialResponse m y A a f)) = 0 at h'
      have h'' : d * ((s*z) * actualColumn m A a f +
        (s+t*x) * actualPartialResponse m y A a f) = 0 := by linear_combination h'
      exact (mul_eq_zero.mp h'').resolve_left hd
    · rw [actualColumn_zero_off_edge m A f a he]
      change (s*z) * 0 + (s+t*x) * sharedResponse m y A (pderiv (m a)) 0 f = 0
      rw [partial_response_zero_off_edge m y A _ _ he,mul_zero,mul_zero,add_zero]
  obtain ⟨hs,ht⟩ := active_responses_independent_with_one_row_deleted m y C A hprim hA a f₀ ha
    l hl (hln _) (s*z) (s+t*x) hr
  have hso := (mul_eq_zero.mp hs).resolve_right hz
  rw [hso,zero_add] at ht
  exact ⟨hso,(mul_eq_zero.mp ht).resolve_right hx⟩


theorem isolated_pair_component_singleton {a b : S} (ha : ∀ t, ¬ RealPair m y a t)
    (h : pairComponent m y a = pairComponent m y b) : b = a := by
  have hr : Relation.ReflTransGen (RealPair m y) a b :=
    @Quotient.exact _ (realPairSetoid m y) a b h
  clear h
  induction hr with
  | refl => rfl
  | @tail t u _ h ih =>
    subst t
    exact False.elim (ha u h)

theorem retained_component_of_noninternal {a : S} (ha : ¬ IsolatedTripleEdge m y a) :
    RetainedComponent m y (pairComponent m y a) := by
  intro b hb hbad
  have hh := isolated_pair_component_singleton m y hbad.2.1 hb.2
  exact ha (hh.symm ▸ hbad)

include C in
theorem canonical_position_active_and_noninternal
    (i : CompressedIndex m y (allTripleRoots m y)) (z : Sigma (fun _ : S => S))
    (hz : z ∈ compressedPositions m y (allTripleRoots m y) i) :
    ¬ StaticSelected m y z.snd ∧ ¬ IsolatedTripleEdge m y z.snd := by
  rcases z with ⟨f,a⟩
  cases i with
  | inl g =>
    have hg := (mem_ordinaryRetained m y _ g.val).mp g.property
    obtain ⟨h1,h2⟩ := Finset.mem_sigma.mp hz
    have he : f = g.val := Finset.mem_singleton.mp h1
    subst f
    have hinc := (mem_selectedRowLabels m _ _).mp h2
    refine ⟨fun h => hg.2.2 ⟨a,hinc,h⟩,?_⟩
    intro h
    have he : a ∈ tripleBlockEdges m y g.val := (mem_tripleBlockEdges m y a g.val).mpr
      ⟨h,g.val,root_mem_tripleBlock m y _,hinc⟩
    exact hg.1 ((covered_triple_faces_iff m y g.val).mpr ⟨a,he⟩)
  | inr r =>
    exact boundary_positions_active_and_not_internal_triple m y C r.val
      ((mem_cleanSaturatedRoots m y _ _).mp r.property).1 hz

include C in
theorem canonical_compressedPositions_card_three (i : CompressedIndex m y (allTripleRoots m y)) :
    (compressedPositions m y (allTripleRoots m y) i).card = 3 := by
  classical
  cases i with
  | inl f =>
    change (({f.val} : Finset S).sigma (selectedRowLabels m)).card = 3
    rw [Finset.card_sigma,Finset.sum_singleton]
    exact selectedRowLabels_card_three m y C f.val
      ((mem_ordinaryRetained m y _ f.val).mp f.property).2.1
  | inr r =>
    have hr := (mem_cleanSaturatedRoots m y _ r.val).mp r.property
    exact clean_saturated_boundary_card m y C r.val hr.2.1 hr.2.2

include C in
theorem canonical_positions_not_one_component (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (b : S) (hb : StaticSelected m y b) (i : CompressedIndex m y (allTripleRoots m y))
    (q : PairComponent m y) :
    ¬ ∀ z ∈ compressedPositions m y (allTripleRoots m y) i, pairComponent m y z.snd = q := by
  intro he
  cases i with
  | inl f =>
    apply ordinary_row_not_one_pairComponent m y C _ f q
    intro a ha
    exact he ⟨f.val,a⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_singleton_self _,ha⟩)
  | inr r =>
    have hr := (mem_cleanSaturatedRoots m y _ r.val).mp r.property
    exact compressed_block_not_one_pairComponent m y C A hA l hl hn r.val b hb
      (allTripleRoots_nontrivial m y r.val hr.1) hr.2.1 hr.2.2 q he

private theorem unique_label_in_three {G J : Type*} [DecidableEq G] [DecidableEq J]
    (B : Finset G) (lab : G → J) (hcard : B.card = 3)
    (hm : ¬ ∃ q, ∀ z ∈ B, lab z = q) :
    ∃ z ∈ B, ∀ p ∈ B, lab p = lab z → p = z := by
  obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := Finset.card_eq_three.mp hcard
  subst B
  by_cases h1 : lab a = lab b
  · have h2 : lab c ≠ lab a := by
      intro h
      apply hm
      refine ⟨lab a,?_⟩
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · rfl
      · exact h1.symm
      · exact h
    refine ⟨c,by simp,?_⟩
    intro p hp h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact False.elim (h2 h.symm)
    · exact False.elim (h2 (h1.trans h).symm)
    · rfl
  · by_cases h2 : lab a = lab c
    · refine ⟨b,by simp,?_⟩
      intro p hp h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact False.elim (h1 h)
      · rfl
      · exact False.elim (h1 (h2.trans h))
    · refine ⟨a,by simp,?_⟩
      intro p hp h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rfl
      · exact False.elim (h1 h.symm)
      · exact False.elim (h2 h.symm)

include C in
theorem canonical_compressed_row_has_single_position (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (b : S) (hb : StaticSelected m y b) (i : CompressedIndex m y (allTripleRoots m y)) :
    ∃ (q : PairComponent m y) (z : Sigma (fun _ : S => S)),
      RetainedComponent m y q ∧ SingleComponentPosition m y (allTripleRoots m y) q i z := by
  classical
  obtain ⟨z,hz,hu⟩ := unique_label_in_three (compressedPositions m y (allTripleRoots m y) i)
    (fun z => pairComponent m y z.snd) (canonical_compressedPositions_card_three m y C i)
    (fun ⟨q,h⟩ => canonical_positions_not_one_component m y C A hA l hl hn b hb i q h)
  have ⟨hactive,hint⟩ := canonical_position_active_and_noninternal m y C i z hz
  exact ⟨pairComponent m y z.snd,z,retained_component_of_noninternal m y hint,
    hz,⟨hactive,rfl⟩,fun p hp hh => hu p hp hh.2⟩

include C in
theorem canonical_compressed_row_has_response (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hn : ∀ f, l f ≠ 0)
    (b : S) (hb : StaticSelected m y b) (i : CompressedIndex m y (allTripleRoots m y)) :
    ∃ w ∈ (compressedResidualCore m y C A l (allTripleRoots m y)).range, w i ≠ 0 := by
  obtain ⟨q,z,hq,hz⟩ := canonical_compressed_row_has_single_position m y C A hA l hl hn b hb i
  have hln : ∀ f, A (l f) ≠ 0 := fun f h => hn f (hA (h.trans A.map_zero.symm))
  have ⟨ht,hs⟩ := synchronized_component_responses_mem_common_image m y C A hA q
  rcases compressed_responses_nonzero_at_single_position m y C A hA l hln _ q hq i z hz with h | h
  · exact ⟨_,⟨⟨_,ht⟩,rfl⟩,h⟩
  · exact ⟨_,⟨⟨_,hs⟩,rfl⟩,h⟩


theorem canonical_position_rows_distinct
    (i j : CompressedIndex m y (allTripleRoots m y)) (z w : Sigma (fun _ : S => S))
    (hz : z ∈ compressedPositions m y _ i) (hw : w ∈ compressedPositions m y _ j)
    (he : z.fst = w.fst) : i = j := by
  classical
  cases i with
  | inl f =>
    have hf : z.fst = f.val := Finset.mem_singleton.mp (Finset.mem_sigma.mp hz).1
    cases j with
    | inl g =>
      have hg : w.fst = g.val := Finset.mem_singleton.mp (Finset.mem_sigma.mp hw).1
      exact congrArg Sum.inl (Subtype.ext (hf.symm.trans (he.trans hg)))
    | inr r =>
      have hr : w.fst ∈ tripleBlock m y r.val := (Finset.mem_sigma.mp hw).1
      have hC := ((mem_ordinaryRetained m y _ f.val).mp f.property).1
      exact False.elim (hC (Finset.mem_biUnion.mpr
        ⟨r.val,((mem_cleanSaturatedRoots m y _ _).mp r.property).1,(he.symm.trans hf) ▸ hr⟩))
  | inr r =>
    have hr : z.fst ∈ tripleBlock m y r.val := (Finset.mem_sigma.mp hz).1
    cases j with
    | inl g =>
      have hg : w.fst = g.val := Finset.mem_singleton.mp (Finset.mem_sigma.mp hw).1
      have hC := ((mem_ordinaryRetained m y _ g.val).mp g.property).1
      exact False.elim (hC (Finset.mem_biUnion.mpr
        ⟨r.val,((mem_cleanSaturatedRoots m y _ _).mp r.property).1,(he.trans hg) ▸ hr⟩))
    | inr t =>
      have ht : w.fst ∈ tripleBlock m y t.val := (Finset.mem_sigma.mp hw).1
      by_cases h : r = t
      · exact congrArg Sum.inr h
      · have hd := allTripleRoots_pairwise_disjoint m y r.val
          ((mem_cleanSaturatedRoots m y _ _).mp r.property).1 t.val
          ((mem_cleanSaturatedRoots m y _ _).mp t.property).1 (fun he' => h (Subtype.ext he'))
        exact False.elim ((Finset.disjoint_left.mp hd hr) (he.symm ▸ ht))

include C in
theorem canonical_position_face_not_static
    (i : CompressedIndex m y (allTripleRoots m y)) (z : Sigma (fun _ : S => S))
    (hz : z ∈ compressedPositions m y _ i) : ¬ IsStaticFace m y z.fst := by
  cases i with
  | inl f =>
    have hf : z.fst = f.val := Finset.mem_singleton.mp (Finset.mem_sigma.mp hz).1
    rw [hf]
    exact ((mem_ordinaryRetained m y _ _).mp f.property).2.2
  | inr r =>
    apply triple_covered_face_not_static m y C
    exact Finset.mem_biUnion.mpr ⟨r.val,((mem_cleanSaturatedRoots m y _ _).mp r.property).1,
      (Finset.mem_sigma.mp hz).1⟩

noncomputable def placementOfLabel (a : S) :
    Finset (Sigma (fun _ : CompressedIndex m y (allTripleRoots m y) => Sigma (fun _ : S => S))) := by
  classical
  exact (Finset.univ.sigma (compressedPositions m y (allTripleRoots m y))).filter
    (fun z => z.snd.snd = a)

noncomputable def nonstaticIncidentFaces (a : S) : Finset S := by
  classical
  exact Finset.univ.filter (fun f : S => m a ∈ faceEdges f.val ∧ ¬ IsStaticFace m y f)

include C in
theorem retained_positions_le_nonstatic_incidence (a : S) :
    (placementOfLabel m y a).card ≤ (nonstaticIncidentFaces m y a).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun z => z.snd.fst)
  · intro z hz
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hz
    have hp := (Finset.mem_sigma.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ha ▸ compressedPositions_incident m y _ z.fst z.snd hp,
      canonical_position_face_not_static m y C z.fst z.snd hp⟩
  · rintro ⟨i,⟨f,b⟩⟩ hi ⟨j,⟨g,c⟩⟩ hj h
    obtain ⟨h1,ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨h2,hc⟩ := Finset.mem_filter.mp hj
    change f = g at h
    change b = a at ha
    change c = a at hc
    subst g
    subst b
    subst c
    have he := canonical_position_rows_distinct m y i j ⟨f,a⟩ ⟨f,a⟩
      (Finset.mem_sigma.mp h1).2 (Finset.mem_sigma.mp h2).2 rfl
    rw [he]

#print axioms canonical_position_rows_distinct
#print axioms retained_positions_le_nonstatic_incidence

#print axioms canonical_compressed_row_has_single_position
#print axioms canonical_compressed_row_has_response

#print axioms compressed_responses_single_position
#print axioms compressed_responses_nonzero_at_single_position
#print axioms compressed_responses_zero_without_position
#print axioms compressed_responses_independent_via_single_edge_positions

#print axioms compress_sum_by_real_positions
#print axioms compressed_translation_terms
#print axioms compressed_scaling_terms
end CompressedTerms

section IncrementalRank
variable {K : Type*} [Field K] {I : Type*} [Fintype I]

/-- Keep the coordinates indexed by a specified set of newly reached rows. -/
def restrictNewRows (B : Finset I) : (I → K) →ₗ[K] (↥B → K) where
  toFun u f := u f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Directions already counted vanish on new rows. Hence an honest projected
    rank on those rows is an increment, even if earlier columns are dependent. -/
theorem rank_increment_on_new_rows (B : Finset I) (H J : Submodule K (I → K))
    (hzero : ∀ u ∈ H, ∀ f ∈ B, u f = 0) :
    Module.finrank K H + Module.finrank K ↥(J.map (restrictNewRows (K := K) B)) ≤
      Module.finrank K ↥(H ⊔ J) := by
  let R := H ⊔ J
  let cut := restrictNewRows (K := K) B
  let L := cut.comp R.subtype
  let lift : H →ₗ[K] L.ker :=
    { toFun := fun u => ⟨⟨u.val, (show H ≤ R from le_sup_left) u.property⟩, by
        apply LinearMap.mem_ker.mpr
        funext f
        exact hzero u.val u.property f.val f.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hinj : Function.Injective lift := fun _ _ h =>
    Subtype.ext (congrArg (fun v : L.ker => v.val.val) h)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have hr : J.map cut ≤ L.range := by
    rintro v ⟨u,hu,rfl⟩
    exact ⟨⟨u,(show J ≤ R from le_sup_right) hu⟩,rfl⟩
  have h₂ := Submodule.finrank_mono hr
  have hd := L.finrank_range_add_finrank_ker
  change Module.finrank K L.range + Module.finrank K L.ker = Module.finrank K R at hd
  change Module.finrank K H + Module.finrank K ↥(J.map cut) ≤ Module.finrank K R
  omega


/-- Accumulate only the newly certified rank in each step of a row-exposure
    order; any repetitions in earlier coordinates are harmless. -/
theorem rank_sum_along_row_exposure
    (H J : ℕ → Submodule K (I → K)) (B : ℕ → Finset I)
    (hstep : ∀ k, H (k+1) = H k ⊔ J k)
    (hzero : ∀ k, ∀ u ∈ H k, ∀ f ∈ B k, u f = 0) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      Module.finrank K ↥((J k).map (restrictNewRows (K := K) (B k)))) ≤
      Module.finrank K (H n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ht := rank_increment_on_new_rows (B k) (H k) (J k) (hzero k)
    rw [← hstep k] at ht
    rw [Finset.sum_range_succ]
    omega

#print axioms rank_sum_along_row_exposure

#print axioms rank_increment_on_new_rows
end IncrementalRank

end StrictHeronHall
