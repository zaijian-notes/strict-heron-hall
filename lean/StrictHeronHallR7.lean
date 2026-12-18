import StrictHeronHallR6
open scoped BigOperators
open MvPolynomial
namespace StrictHeronHall

section Shared
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → MvPolynomial (Finset V) ℚ)
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : MvPolynomial (Finset V) ℚ →+* K)

/-- Differentiate one shared family of edge variables, not independent copies
    in different rows or different blocks. -/
abbrev EdgeDerivation (V : Type*) :=
  Derivation ℚ (MvPolynomial (Finset V) ℚ) (MvPolynomial (Finset V) ℚ)

noncomputable def sharedResponse (D : EdgeDerivation V) (u : S → K) (f : S) : K :=
  (∑ a : S, A (D (jacobian faceEdges f.val (m a))) * A (y a)) +
    ∑ a : S, A (jacobian faceEdges f.val (m a)) * u a

/-- The first-order form of the two actual equations in every static face.
    The static coordinate has no prescribed derivative of its own edge value. -/
def StaticJet (D : EdgeDerivation V) (u : S → K) : Prop :=
  ∀ (e f : S) (h : StaticIncidence m y e f),
    let L := incidenceMotion m y C h
    u e = u L.a + u L.b ∧
      (A (X (m L.b)) * u L.a + A (X (m L.a)) * u L.b) +
        (A (D (X (m L.b))) * A (y L.a) +
         A (D (X (m L.a))) * A (y L.b)) = 0

omit [DecidableEq V] in
private theorem deriv_mul (D : EdgeDerivation V) (x t : MvPolynomial (Finset V) ℚ) :
    D (x*t) = x * D t + D x * t := by
  simpa only [smul_eq_mul, mul_comm t] using D.leibniz x t

theorem actual_kernel_derivative_is_jet (D : EdgeDerivation V) :
    StaticJet m y C A D (fun a => A (D (y a))) := by
  intro e f h L
  have hsum : y e = y L.a + y L.b := by
    rw [L.left,L.right,L.static]
    ring
  have hzero : X (m L.b) * y L.a + X (m L.a) * y L.b = 0 := by
    rw [L.left,L.right]
    ring
  constructor
  · have ht := congrArg (fun p => A (D p)) hsum
    simpa only [map_add] using ht
  · have ht := congrArg (fun p => A (D p)) hzero
    simp only [map_add,deriv_mul,map_mul,map_zero] at ht
    linear_combination ht

theorem jet_difference_allowed (D : EdgeDerivation V) (hA : Function.Injective A)
    (u v : S → K) (hu : StaticJet m y C A D u) (hv : StaticJet m y C A D v) :
    (fun a => u a - v a) ∈ allowedMotion m y C A := by
  apply (allowedMotion_iff_static_face_equations m y C A hA _).mpr
  intro e f h L
  obtain ⟨hu1,hu2⟩ := hu e f h
  obtain ⟨hv1,hv2⟩ := hv e f h
  change u e = u L.a + u L.b at hu1
  change v e = v L.a + v L.b at hv1
  constructor
  · linear_combination hu1 - hv1
  · linear_combination hu2 - hv2

include C in
theorem derivative_kernel_identity (D : EdgeDerivation V) (f : S) :
    sharedResponse m y A D (fun a => A (D (y a))) f = 0 := by
  have hf := congrFun C.motion f
  change (∑ a : S, jacobian faceEdges f.val (m a) * y a) = 0 at hf
  have hd := congrArg (fun p => A (D p)) hf
  simp only [map_sum,deriv_mul,map_add,map_mul,map_zero] at hd
  rw [Finset.sum_add_distrib] at hd
  exact (add_comm _ _).trans hd

/-- All admissible jets map into one and the same image. The preimage is
    the prescribed jet minus the derivative of the actual polynomial kernel. -/
theorem sharedResponse_mem_common_image (D : EdgeDerivation V) (hA : Function.Injective A)
    (u : S → K) (hu : StaticJet m y C A D u) :
    sharedResponse m y A D u ∈ (residualAllowedMap m y C A).range := by
  have h := jet_difference_allowed m y C A D hA u _ hu
    (actual_kernel_derivative_is_jet m y C A D)
  refine ⟨⟨_,h⟩,?_⟩
  funext f
  change (∑ a : S, A (jacobian faceEdges f.val (m a)) * (u a - A (D (y a)))) =
    sharedResponse m y A D u f
  have hi := derivative_kernel_identity m y C A D f
  unfold sharedResponse at hi ⊢
  simp only [mul_sub,Finset.sum_sub_distrib]
  linear_combination -hi


private theorem face_exhausted {e f : S} (L : StaticFaceMotion m y e f) (g : S)
    (hg : m g ∈ faceEdges f.val) (hi : Function.Injective m) :
    g = e ∨ g = L.a ∨ g = L.b := by
  rw [L.face] at hg
  simpa only [Finset.mem_insert,Finset.mem_singleton,hi.eq_iff] using hg

theorem residual_static_row_zero (hA : Function.Injective A)
    (u : allowedMotion m y C A) {e f : S} (h : StaticIncidence m y e f) :
    residualAllowedMap m y C A u f = 0 := by
  classical
  let L := incidenceMotion m y C h
  have hact := staticMotion_ends_active m y C h L
  have hea : e ≠ L.a := fun he => hact.1 (he ▸ h.2)
  have heb : e ≠ L.b := fun he => hact.2 (he ▸ h.2)
  have hstat := (allowedMotion_iff_static_face_equations m y C A hA u.val).mp u.property e f h
  change u.val e = u.val L.a + u.val L.b ∧ _ = 0 at hstat
  let t (g : S) := A (jacobian faceEdges f.val (m g)) * u.val g
  change (∑ a : S, t a) = 0
  rw [sum_over_three_selected m (faceEdges f.val) e L.a L.b hea heb L.distinct
    (fun g => by rw [L.face]; simp [C.inj.eq_iff]) t (by
      intro g hg
      simp [t,jacobian,entry,hg])]
  have hef : m e ∈ faceEdges f.val := h.1
  have haf : m L.a ∈ faceEdges f.val := by rw [L.face]; simp
  have hbf : m L.b ∈ faceEdges f.val := by rw [L.face]; simp
  unfold t
  simp only [jacobian,entry,ite_eq_left hef,ite_eq_left haf,ite_eq_left hbf,map_sub,map_mul]
  rw [L.face, Finset.sum_insert (show m e ∉ ({m L.a,m L.b} : Finset (Finset V)) by
      simp [C.inj.ne hea,C.inj.ne heb]),Finset.sum_pair (C.inj.ne L.distinct)]
  simp only [map_add]
  rw [map_ofNat]
  linear_combination
    (A (X (m L.a)) + A (X (m L.b)) - A (X (m e))) * hstat.1 + 2 * hstat.2

theorem common_image_static_row_zero (hA : Function.Injective A) {v : S → K}
    (hv : v ∈ (residualAllowedMap m y C A).range) {e f : S}
    (h : StaticIncidence m y e f) : v f = 0 := by
  obtain ⟨u,rfl⟩ := hv
  exact residual_static_row_zero m y C A hA u h

def AvoidsStaticFaces (q : Finset V) : Prop :=
  ∀ e f : S, StaticIncidence m y e f → q ∉ faceEdges f.val

include C in
theorem unused_avoids_static_faces {q : Finset V} (hq : q ∉ chosenEdges m) :
    AvoidsStaticFaces m y q := by
  intro e f h hmem
  let L := incidenceMotion m y C h
  rw [L.face] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h' | h' | h' <;> rw [h'] at hq
  · exact hq (chosen_mem m e)
  · exact hq (chosen_mem m L.a)
  · exact hq (chosen_mem m L.b)

include C in
theorem isolated_active_avoids_static_faces (a : S)
    (ha : ¬ StaticSelected m y a) (hn : ∀ b, ¬ RealPair m y a b) :
    AvoidsStaticFaces m y (m a) := by
  intro e f h hmem
  let L := incidenceMotion m y C h
  rcases face_exhausted m y L a hmem C.inj with he | hp | hp
  · exact ha (he.symm ▸ h.2)
  · exact hn L.b ⟨e,f,h,L,Or.inl ⟨hp,rfl⟩⟩
  · exact hn L.a ⟨e,f,h,L,Or.inr ⟨hp,rfl⟩⟩

/-- A coordinate perturbation avoiding every static face needs no compensator. -/
theorem partial_response_mem_common_image (hA : Function.Injective A)
    (q : Finset V) (hq : AvoidsStaticFaces m y q) :
    sharedResponse m y A (pderiv q) 0 ∈ (residualAllowedMap m y C A).range := by
  apply sharedResponse_mem_common_image m y C A (pderiv q) hA
  intro e f h L
  have ha : m L.a ∈ faceEdges f.val := by rw [L.face]; simp
  have hb : m L.b ∈ faceEdges f.val := by rw [L.face]; simp
  have hn1 : m L.a ≠ q := fun he => hq e f h (he ▸ ha)
  have hn2 : m L.b ≠ q := fun he => hq e f h (he ▸ hb)
  simp [pderiv_X,hn1,hn2]

theorem isolated_column_mem_common_image (hA : Function.Injective A) (a : S)
    (ha : AvoidsStaticFaces m y (m a)) :
    (fun f : S => A (jacobian faceEdges f.val (m a))) ∈ (residualAllowedMap m y C A).range := by
  classical
  let u (b : S) : K := if b = a then 1 else 0
  have hu : u ∈ allowedMotion m y C A := by
    apply (allowedMotion_iff_static_face_equations m y C A hA u).mpr
    intro e f h L
    have h1 : e ≠ a := fun he => ha e f h (he ▸ h.1)
    have h2 : L.a ≠ a := fun he => ha e f h (he ▸ (show m L.a ∈ faceEdges f.val by rw [L.face]; simp))
    have h3 : L.b ≠ a := fun he => ha e f h (he ▸ (show m L.b ∈ faceEdges f.val by rw [L.face]; simp))
    simp [u,h1,h2,h3]
  refine ⟨⟨u,hu⟩,?_⟩
  funext f
  change (∑ b : S, A (jacobian faceEdges f.val (m b)) * u b) = _
  simp [u,Finset.sum_ite_eq']


theorem partial_response_zero_off_edge (q : Finset V) (f : S)
    (h : q ∉ faceEdges f.val) :
    sharedResponse m y A (pderiv q) 0 f = 0 := by
  simp [sharedResponse,jacobian,derivative_entry,h]

include C in
theorem unused_response_nonzero_at_each_face (hA : Function.Injective A)
    (q : Finset V) (f : S) (hq : q ∉ chosenEdges m) (hf : q ∈ faceEdges f.val) :
    sharedResponse m y A (pderiv q) 0 f ≠ 0 := by
  classical
  obtain ⟨b,hbf,hface⟩ := face_triple_of_unused S m C.tri C.inj C.matched
    C.singular C.minimal f q hf hq
  have hne (g : S) : m g ≠ q := fun h => hq (h ▸ chosen_mem m g)
  have hs (g : S) : m g ∈ faceEdges f.val ↔ g = f ∨ g = b := by
    rw [hface]
    simp [hne g,C.inj.eq_iff]
  have hb : m b ∈ faceEdges f.val := (hs b).mpr (Or.inr rfl)
  have hsum : y f + y b ≠ 0 := by
    intro hn
    have hj : (∑ g : S, entry (faceEdges f.val) (m g) * y g) = 0 :=
      congrFun C.motion f
    rw [sum_over_two_selected m (faceEdges f.val) f b hbf.symm hs _
      (fun g hg => by simp [entry,hg])] at hj
    simp only [entry,ite_eq_left (C.matched f),ite_eq_left hb] at hj
    have hp : ((2 : MvPolynomial (Finset V) ℚ) * (X (m f) - X (m b))) * y f = 0 := by
      linear_combination ((∑ a ∈ faceEdges f.val, X a) - 2 * X (m b)) * hn - hj
    have hdiff : (X (m f) - X (m b) : MvPolynomial (Finset V) ℚ) ≠ 0 := by
      intro hz
      have hp := congrArg (pderiv (R := ℚ) (m f)) hz
      simp [map_sub,pderiv_X_of_ne (C.inj.ne hbf)] at hp
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hdiff) (C.nonzero f)) hp
  have heq : sharedResponse m y A (pderiv q) 0 f = A (y f + y b) := by
    unfold sharedResponse
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    rw [sum_over_two_selected m (faceEdges f.val) f b hbf.symm hs _
      (fun g hg => by simp [jacobian,derivative_entry,hg])]
    simp [map_add,jacobian,derivative_entry,hf,C.matched f,hb,hne]
  exact fun hz => hsum (hA ((heq.symm.trans hz).trans A.map_zero.symm))

include C in
theorem unused_response_linearIndependent (hA : Function.Injective A) :
    LinearIndependent K (fun q : (unusedEdges S m) =>
      sharedResponse m y A (pderiv q.val) 0) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc q hq
  obtain ⟨hinc,hnot⟩ := Finset.mem_sdiff.mp q.property
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hinc
  let a : S := ⟨f,hf⟩
  have he : q.val ∈ faceEdges a.val := hef
  have hrow : (∑ i ∈ s, c i * sharedResponse m y A (pderiv i.val) 0 a) = 0 := by
    have hh := congrFun hc a
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hh
  have hone := unused_edges_in_row_singleton S m C.tri C.inj C.matched C.singular C.minimal
    a q.val (Finset.mem_sdiff.mpr ⟨he,hnot⟩)
  rw [Finset.sum_eq_single q] at hrow
  · exact (mul_eq_zero.mp hrow).resolve_right
      (unused_response_nonzero_at_each_face m y C A hA q.val a hnot he)
  · intro r _ hrq
    have har : r.val ∉ faceEdges a.val := by
      intro h
      have hmem := Finset.mem_sdiff.mpr ⟨h,(Finset.mem_sdiff.mp r.property).2⟩
      rw [hone,Finset.mem_singleton] at hmem
      exact hrq (Subtype.ext hmem)
    rw [partial_response_zero_off_edge m y A r.val a har,mul_zero]
  · exact fun hx => False.elim (hx hq)


/-- All unused-edge responses are independent inside the common image,
    so they contribute the full unused-edge count to its rank. -/
theorem unused_count_le_residual_rank (hA : Function.Injective A) :
    (unusedEdges S m).card ≤ Module.finrank K (residualAllowedMap m y C A).range := by
  classical
  let R := (residualAllowedMap m y C A).range
  let v (q : (unusedEdges S m)) : R :=
    ⟨sharedResponse m y A (pderiv q.val) 0, partial_response_mem_common_image m y C A hA q.val
      (unused_avoids_static_faces m y C (Finset.mem_sdiff.mp q.property).2)⟩
  have hi : LinearIndependent K v :=
    LinearIndependent.of_comp R.subtype (unused_response_linearIndependent m y C A hA)
  simpa using hi.fintype_card_le_finrank

/-- Exact diagonal velocity on the selected edge labels; injectivity of the
    actual matching means that one indeterminate receives exactly one velocity. -/
noncomputable def edgeVelocityDerivation (v : S → MvPolynomial (Finset V) ℚ) : EdgeDerivation V :=
  ∑ a : S, v a • pderiv (m a)

theorem edgeVelocityDerivation_X (hi : Function.Injective m)
    (v : S → MvPolynomial (Finset V) ℚ) (b : S) :
    edgeVelocityDerivation m v (X (m b)) = v b := by
  classical
  let evalAt : EdgeDerivation V →+ MvPolynomial (Finset V) ℚ :=
    ⟨⟨fun D => D (X (m b)), zero_apply (F := EdgeDerivation V) _⟩,
      fun D E => add_apply D E _⟩
  change evalAt (∑ a : S, v a • pderiv (m a)) = _
  rw [map_sum,Finset.sum_eq_single b]
  · change (v b • pderiv (R := ℚ) (m b)) (X (m b)) = _
    simp [smul_eq_mul]
  · intro a _ hab
    change (v a • pderiv (R := ℚ) (m a)) (X (m b)) = 0
    simp [smul_eq_mul,pderiv_X_of_ne (hi.ne hab.symm)]
  · simp

def InActiveComponent (q : PairComponent m y) (a : S) : Prop :=
  ¬ StaticSelected m y a ∧ pairComponent m y a = q

noncomputable def translateComponent (q : PairComponent m y) : EdgeDerivation V := by
  classical
  exact edgeVelocityDerivation m (fun a => if InActiveComponent m y q a then 1 else 0)

noncomputable def scaleComponent (q : PairComponent m y) : EdgeDerivation V := by
  classical
  exact edgeVelocityDerivation m
    (fun a => if InActiveComponent m y q a then X (m a) else 0)

noncomputable def translationCompensator (q : PairComponent m y) (a : S) : K := by
  classical
  exact if InActiveComponent m y q a then A (y a) / A (X (m a)) else 0

include C in
private theorem static_motion_component_sync (q : PairComponent m y) {e f : S}
    (h : StaticIncidence m y e f) (L : StaticFaceMotion m y e f) :
    ¬ InActiveComponent m y q e ∧
    (InActiveComponent m y q L.a ↔ InActiveComponent m y q L.b) := by
  have hp := motion_pairComponent_eq m y h L
  have hh := staticMotion_ends_active m y C h L
  exact ⟨fun he => he.1 h.2,
    ⟨fun ha => ⟨hh.2,hp.symm.trans ha.2⟩,fun hb => ⟨hh.1,hp.trans hb.2⟩⟩⟩

theorem translation_component_is_jet (hA : Function.Injective A) (q : PairComponent m y) :
    StaticJet m y C A (translateComponent m y q) (translationCompensator m y A q) := by
  classical
  intro e f h L
  have ⟨he,hiff⟩ := static_motion_component_sync m y C q h L
  have ha0 : A (X (m L.a)) ≠ 0 := fun h' => X_ne_zero _ (hA (h'.trans A.map_zero.symm))
  have hb0 : A (X (m L.b)) ≠ 0 := fun h' => X_ne_zero _ (hA (h'.trans A.map_zero.symm))
  have hza : A (y L.a) / A (X (m L.a)) = A L.z := by
    apply (div_eq_iff ha0).mpr
    rw [L.left,map_mul,mul_comm]
  have hzb : A (y L.b) / A (X (m L.b)) = -A L.z := by
    apply (div_eq_iff hb0).mpr
    rw [L.right,map_neg,map_mul,mul_comm,neg_mul]
  unfold translateComponent translationCompensator
  rw [edgeVelocityDerivation_X m C.inj,edgeVelocityDerivation_X m C.inj,ite_eq_right he]
  by_cases hp : InActiveComponent m y q L.a
  · simp only [hp,hiff.mp hp,ite_true,map_one,hza,hzb]
    constructor
    · ring
    · rw [L.left,L.right,map_mul,map_neg,map_mul]
      ring
  · have hb : ¬ InActiveComponent m y q L.b := fun h' => hp (hiff.mpr h')
    simp [hp,hb]

theorem scale_component_is_jet (q : PairComponent m y) :
    StaticJet m y C A (scaleComponent m y q) 0 := by
  classical
  intro e f h L
  have ⟨_,hiff⟩ := static_motion_component_sync m y C q h L
  unfold scaleComponent
  rw [edgeVelocityDerivation_X m C.inj,edgeVelocityDerivation_X m C.inj]
  by_cases hp : InActiveComponent m y q L.a
  · rw [ite_eq_left hp,ite_eq_left (hiff.mp hp),L.left,L.right,map_mul,map_neg,map_mul]
    constructor <;> simp
    ring
  · have hb : ¬ InActiveComponent m y q L.b := fun h' => hp (hiff.mpr h')
    simp [hp,hb]

theorem synchronized_component_responses_mem_common_image (hA : Function.Injective A)
    (q : PairComponent m y) :
    sharedResponse m y A (translateComponent m y q) (translationCompensator m y A q)
        ∈ (residualAllowedMap m y C A).range ∧
    sharedResponse m y A (scaleComponent m y q) 0 ∈ (residualAllowedMap m y C A).range :=
  ⟨sharedResponse_mem_common_image m y C A _ hA _ (translation_component_is_jet m y C A hA q),
   sharedResponse_mem_common_image m y C A _ hA _ (scale_component_is_jet m y C A q)⟩

#print axioms unused_count_le_residual_rank
#print axioms edgeVelocityDerivation_X
#print axioms synchronized_component_responses_mem_common_image

#print axioms unused_response_nonzero_at_each_face
#print axioms unused_response_linearIndependent

#print axioms residual_static_row_zero
#print axioms partial_response_mem_common_image
#print axioms isolated_column_mem_common_image

#print axioms actual_kernel_derivative_is_jet
#print axioms jet_difference_allowed
#print axioms derivative_kernel_identity
#print axioms sharedResponse_mem_common_image
end Shared
end StrictHeronHall
