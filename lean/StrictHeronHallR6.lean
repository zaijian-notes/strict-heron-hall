import StrictHeronHallR5
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open MvPolynomial
namespace StrictHeronHall
section Motion
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → MvPolynomial (Finset V) ℚ)
variable (C : PairContext m y)

/-- Edges impose equal normalized motion: real pairing within a face, or
    the static edge coupled to an actual active edge of the same face. -/
def MotionLink (a b : S) : Prop :=
  RealPair m y a b ∨ ∃ (f : S) (h : StaticIncidence m y a f),
    b = (incidenceMotion m y C h).a

abbrev MotionClass := Quotient (Relation.EqvGen.setoid (MotionLink m y C))

def motionClass (a : S) : MotionClass m y C :=
  @Quotient.mk _ (Relation.EqvGen.setoid (MotionLink m y C)) a

variable {K : Type*} [Field K] (A : MvPolynomial (Finset V) ℚ →+* K)

/-- The allowed velocities before imposing the remaining, nonstatic faces.
    Equalities are denominator-free; every occurrence uses the original y. -/
def allowedMotion : Submodule K (S → K) where
  carrier := {w | ∀ a b, MotionLink m y C a b → A (y a) * w b = A (y b) * w a}
  zero_mem' := by intro a b h; simp
  add_mem' := by
    intro u v hu hv a b h
    change A (y a) * (u b + v b) = A (y b) * (u a + v a)
    rw [mul_add,mul_add, hu _ _ h,hv _ _ h]
  smul_mem' := by
    intro c u hu a b h
    change A (y a) * (c * u b) = A (y b) * (c * u a)
    rw [mul_left_comm (A (y a)),mul_left_comm (A (y b)),hu _ _ h]

theorem allowedMotion_mem_iff (w : S → K) :
    w ∈ allowedMotion m y C A ↔
    ∀ a b, MotionLink m y C a b → A (y a) * w b = A (y b) * w a := Iff.rfl

private theorem mapped_motion_ne_zero (D : PairContext m y) (hA : Function.Injective A) (a : S) :
    A (y a) ≠ 0 := fun h => D.nonzero a (hA (h.trans A.map_zero.symm))

theorem allowedMotion_contains_base : (fun a => A (y a)) ∈ allowedMotion m y C A :=
  fun _ _ _ => mul_comm _ _

private theorem same_ratio_of_link (hA : Function.Injective A)
    (w : allowedMotion m y C A) {a b : S}
    (h : MotionLink m y C a b) : w.val a / A (y a) = w.val b / A (y b) := by
  apply (div_eq_div_iff (mapped_motion_ne_zero m y A C hA a)
    (mapped_motion_ne_zero m y A C hA b)).mpr
  have hs := (allowedMotion_mem_iff m y C A w.val).mp w.property a b h
  calc
    w.val a * A (y b) = A (y b) * w.val a := mul_comm _ _
    _ = A (y a) * w.val b := hs.symm
    _ = w.val b * A (y a) := mul_comm _ _

private theorem same_ratio_of_equiv (hA : Function.Injective A)
    (w : allowedMotion m y C A) {a b : S}
    (h : Relation.EqvGen (MotionLink m y C) a b) :
    w.val a / A (y a) = w.val b / A (y b) := by
  induction h with
  | rel a b h => exact same_ratio_of_link m y C A hA w h
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h k ih ik => exact ih.trans ik

/-- One scalar per actual motion class, with the inverse obtained by
    dividing each coordinate by its nonzero original polynomial kernel entry. -/
noncomputable def allowedMotionEquiv (hA : Function.Injective A) :
    (MotionClass m y C → K) ≃ₗ[K] allowedMotion m y C A where
  toFun q := ⟨fun a => A (y a) * q (motionClass m y C a), by
    intro a b h
    have he : motionClass m y C a = motionClass m y C b :=
      Quotient.sound (Relation.EqvGen.rel _ _ h)
    change A (y a) * (A (y b) * q (motionClass m y C b)) =
      A (y b) * (A (y a) * q (motionClass m y C a))
    rw [he,mul_left_comm]⟩
  invFun w := Quotient.lift (fun a => w.val a / A (y a))
    (fun _ _ h => same_ratio_of_equiv m y C A hA w h)
  left_inv q := by
    funext k
    refine Quotient.inductionOn k ?_
    intro a
    change (A (y a) * q (motionClass m y C a)) / A (y a) = _
    rw [mul_comm,mul_div_cancel_right₀ _ (mapped_motion_ne_zero m y A C hA a)]
    rfl
  right_inv w := by
    apply Subtype.ext
    funext a
    change A (y a) * (w.val a / A (y a)) = w.val a
    rw [mul_comm,div_mul_cancel₀ _ (mapped_motion_ne_zero m y A C hA a)]
  map_add' q r := by
    apply Subtype.ext
    funext a
    exact mul_add _ _ _
  map_smul' c q := by
    apply Subtype.ext
    funext a
    exact mul_left_comm _ _ _

theorem allowedMotion_finrank (hA : Function.Injective A) :
    Module.finrank K (allowedMotion m y C A) = Nat.card (MotionClass m y C) := by
  classical
  let := Fintype.ofFinite (MotionClass m y C)
  rw [← (allowedMotionEquiv m y C A hA).finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]


theorem static_face_linear_equations (D : PairContext m y) (hA : Function.Injective A) {e f : S}
    (L : StaticFaceMotion m y e f) (w : S → K) :
    (A (y L.a) * w L.b = A (y L.b) * w L.a ∧
     A (y L.a) * w e = A (y e) * w L.a) ↔
    (w e = w L.a + w L.b ∧
      A (X (m L.b)) * w L.a + A (X (m L.a)) * w L.b = 0) := by
  have ha := congrArg A L.left
  have hb := congrArg A L.right
  have he := congrArg A L.static
  simp only [map_mul,map_neg,map_sub] at ha hb he
  have hz : A L.z ≠ 0 := by
    intro hn
    apply mapped_motion_ne_zero m y A D hA L.a
    rw [ha,hn,mul_zero]
  have hsum : A (y e) = A (y L.a) + A (y L.b) := by
    linear_combination he - ha - hb
  constructor
  · rintro ⟨hab, hae⟩
    constructor
    · apply mul_left_cancel₀ (mapped_motion_ne_zero m y A D hA L.a)
      linear_combination hae - hab + w L.a * hsum
    · apply mul_left_cancel₀ hz
      rw [ha,hb] at hab
      linear_combination hab
  · rintro ⟨hs,hq⟩
    have hab : A (y L.a) * w L.b = A (y L.b) * w L.a := by
      rw [ha,hb]
      linear_combination A L.z * hq
    exact ⟨hab,by linear_combination A (y L.a) * hs + hab - w L.a * hsum⟩

theorem allowedMotion_iff_static_face_equations (hA : Function.Injective A) (w : S → K) :
    w ∈ allowedMotion m y C A ↔
    ∀ (e f : S) (h : StaticIncidence m y e f),
      let L := incidenceMotion m y C h
      w e = w L.a + w L.b ∧
        A (X (m L.b)) * w L.a + A (X (m L.a)) * w L.b = 0 := by
  classical
  constructor
  · intro hw e f h L
    have hw' := (allowedMotion_mem_iff m y C A w).mp hw
    apply (static_face_linear_equations m y A C hA L w).mp
    exact ⟨hw' _ _ (Or.inl ⟨e,f,h,L,Or.inl ⟨rfl,rfl⟩⟩),
      (hw' _ _ (Or.inr ⟨f,h,rfl⟩)).symm⟩
  · intro hw
    have all (e f : S) (h : StaticIncidence m y e f) (L : StaticFaceMotion m y e f) :
        (w e = w L.a + w L.b ∧
          A (X (m L.b)) * w L.a + A (X (m L.a)) * w L.b = 0) := by
      let T := incidenceMotion m y C h
      have hf := hw e f h
      change w e = w T.a + w T.b ∧ _ at hf
      have hleft_ne (Q : StaticFaceMotion m y e f) : Q.a ≠ e := by
        intro H
        have hcard := faceEdges_card (C.tri _ f.2)
        rw [Q.face,H] at hcard
        simp at hcard
        have hle : ({m e,m Q.b} : Finset (Finset V)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
      have hright_ne (Q : StaticFaceMotion m y e f) : Q.b ≠ e := by
        intro H
        have hcard := faceEdges_card (C.tri _ f.2)
        rw [Q.face,H] at hcard
        have hh : ({m e,m Q.a,m e} : Finset (Finset V)) = {m e,m Q.a} := by
          ext x; simp; tauto
        rw [hh] at hcard
        have hle : ({m e,m Q.a} : Finset (Finset V)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
      have hmatch (a : S) (ha : m a ∈ faceEdges f.1) (hne : a ≠ e) :
          a = T.a ∨ a = T.b := by
        rw [T.face] at ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with x | x | x
        · exact False.elim (hne (C.inj x))
        · exact Or.inl (C.inj x)
        · exact Or.inr (C.inj x)
      rcases hmatch L.a (by rw [L.face]; simp) (hleft_ne L) with ha | ha <;>
        rcases hmatch L.b (by rw [L.face]; simp) (hright_ne L) with hb | hb
      · exact False.elim (L.distinct (ha.trans hb.symm))
      · simpa only [ha,hb] using hf
      · rw [ha,hb,add_comm (w T.b),add_comm (A (X (m T.a)) * w T.b)]
        exact hf
      · exact False.elim (L.distinct (ha.trans hb.symm))
    intro a b hab
    rcases hab with ⟨e,f,h,L,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨f,h,rfl⟩
    · exact ((static_face_linear_equations m y A C hA L w).mpr (all _ _ h L)).1
    · exact ((static_face_linear_equations m y A C hA L w).mpr (all _ _ h L)).1.symm
    · exact ((static_face_linear_equations m y A C hA _ w).mpr (hw _ _ h)).2.symm

#print axioms allowedMotion_iff_static_face_equations

#print axioms allowedMotionEquiv
#print axioms allowedMotion_finrank
end Motion

section GraphBudget
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → MvPolynomial (Finset V) ℚ)
variable (C : PairContext m y)

def StaticSelected (a : S) : Prop := ∀ j, pderiv (m a) (y j) = 0

include C in
theorem staticMotion_ends_active {e f : S} (h : StaticIncidence m y e f)
    (L : StaticFaceMotion m y e f) :
    ¬ StaticSelected m y L.a ∧ ¬ StaticSelected m y L.b := by
  classical
  have ha : L.a ≠ e := by
    intro he
    have hc := faceEdges_card (C.tri _ f.2)
    rw [L.face,he] at hc
    simp at hc
    have hle := (Finset.card_insert_le (m e) ({m L.b} : Finset (Finset V)))
    simp at hle
    omega
  have hb : L.b ≠ e := by
    intro he
    have hc := faceEdges_card (C.tri _ f.2)
    rw [L.face,he] at hc
    have heq : ({m e,m L.a,m e} : Finset (Finset V)) = {m e,m L.a} := by
      ext x; simp; tauto
    rw [heq] at hc
    have hle := (Finset.card_insert_le (m e) ({m L.a} : Finset (Finset V)))
    simp at hle
    omega
  refine ⟨fun hs => ha ?_,fun hs => hb ?_⟩
  · exact unique_static_in_face S m C.tri C.inj C.matched C.singular C.minimal y C.nonzero
      C.motion e L.a f h.1 (by rw [L.face]; simp) h.2 hs
  · exact unique_static_in_face S m C.tri C.inj C.matched C.singular C.minimal y C.nonzero
      C.motion e L.b f h.1 (by rw [L.face]; simp) h.2 hs

include C in
theorem realPair_ends_active {a b : S} (h : RealPair m y a b) :
    ¬ StaticSelected m y a ∧ ¬ StaticSelected m y b := by
  rcases h with ⟨e,f,h,L,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact staticMotion_ends_active m y C h L
  · exact (staticMotion_ends_active m y C h L).symm

private noncomputable def leftTag (a : S) : MotionClass m y C ⊕ S := by
  classical
  exact if StaticSelected m y a then Sum.inl (motionClass m y C a) else Sum.inr a

private noncomputable def rightTag (a : S) : MotionClass m y C ⊕ S := by
  classical
  exact if StaticSelected m y a then Sum.inr a else Sum.inl (motionClass m y C a)

private theorem rightTag_eq_of_pair {a b : S} (h : RealPair m y a b) :
    rightTag m y C a = rightTag m y C b := by
  have ⟨ha,hb⟩ := realPair_ends_active m y C h
  simp only [rightTag,ite_eq_right ha,ite_eq_right hb]
  exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel a b (Or.inl h)))

private noncomputable def graphTag :
    S ⊕ PairComponent m y → MotionClass m y C ⊕ S
  | .inl a => leftTag m y C a
  | .inr q => Quotient.lift (rightTag m y C) (by
      intro a b h
      change Relation.ReflTransGen (RealPair m y) a b at h
      induction h with
      | refl => rfl
      | tail _ hl ih => exact ih.trans (rightTag_eq_of_pair m y C hl)) q

private theorem graphTag_eq_on_edge {a b : S ⊕ PairComponent m y}
    (h : (staticIncidenceGraph m y C).Adj a b) :
    graphTag m y C a = graphTag m y C b := by
  have key (e : S) (q : PairComponent m y)
      (h : RealIncidenceAdj m y C e q) :
      graphTag m y C (.inl e) = graphTag m y C (.inr q) := by
    obtain ⟨f,h,hq⟩ := h
    let L := incidenceMotion m y C h
    change pairComponent m y L.a = q at hq
    rw [← hq]
    change leftTag m y C e = rightTag m y C L.a
    have hact := (staticMotion_ends_active m y C h L).1
    have hstat : StaticSelected m y e := h.2
    simp only [leftTag,rightTag,ite_eq_left hstat,ite_eq_right hact]
    exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel e L.a
      (Or.inr ⟨f,h,rfl⟩)))
  cases a with
  | inl a =>
    cases b with
    | inl b => exact False.elim h
    | inr b => exact key a b h
  | inr a =>
    cases b with
    | inl b => exact (key b a h).symm
    | inr b => exact False.elim h

private theorem graphTag_eq_on_walk {a b : S ⊕ PairComponent m y}
    (w : (staticIncidenceGraph m y C).Walk a b) :
    graphTag m y C a = graphTag m y C b := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (graphTag_eq_on_edge m y C h).trans ih

private noncomputable def componentTag :
    (staticIncidenceGraph m y C).ConnectedComponent → MotionClass m y C ⊕ S :=
  Quot.lift (graphTag m y C) (fun _ _ ⟨w⟩ => graphTag_eq_on_walk m y C w)

private theorem componentTag_surjective : Function.Surjective (componentTag m y C) := by
  classical
  intro tag
  rcases tag with q | a
  · refine Quotient.inductionOn q ?_
    intro a
    by_cases h : StaticSelected m y a
    · refine ⟨(staticIncidenceGraph m y C).connectedComponentMk (.inl a),?_⟩
      change leftTag m y C a = _
      simp [leftTag,h,motionClass]
    · refine ⟨(staticIncidenceGraph m y C).connectedComponentMk (.inr (pairComponent m y a)),?_⟩
      change rightTag m y C a = _
      simp [rightTag,h,motionClass]
  · by_cases h : StaticSelected m y a
    · refine ⟨(staticIncidenceGraph m y C).connectedComponentMk (.inr (pairComponent m y a)),?_⟩
      change rightTag m y C a = _
      simp [rightTag,h]
    · refine ⟨(staticIncidenceGraph m y C).connectedComponentMk (.inl a),?_⟩
      change leftTag m y C a = _
      simp [leftTag,h]

/-- One unused vertex per selected edge is subtracted from the full
    forest count, rather than treating it as a genuine movement. -/
theorem motionClass_add_staticFaces_le_pairComponents :
    Nat.card (MotionClass m y C) + Nat.card (StaticFaces m y) ≤
      Nat.card (PairComponent m y) := by
  have h := Nat.card_le_card_of_surjective _ (componentTag_surjective m y C)
  have hcount := static_faces_forest_count m y C
  rw [Nat.card_sum] at h hcount
  omega

theorem allowedMotion_forest_budget {K : Type*} [Field K]
    (A : MvPolynomial (Finset V) ℚ →+* K) (hA : Function.Injective A) :
    Module.finrank K (allowedMotion m y C A) + Nat.card (StaticFaces m y) ≤
      Nat.card (PairComponent m y) := by
  rw [allowedMotion_finrank m y C A hA]
  exact motionClass_add_staticFaces_le_pairComponents m y C

#print axioms motionClass_add_staticFaces_le_pairComponents
#print axioms allowedMotion_forest_budget
end GraphBudget

section Residual
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → MvPolynomial (Finset V) ℚ)
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : MvPolynomial (Finset V) ℚ →+* K)

open scoped BigOperators

noncomputable def residualAllowedMap :
    allowedMotion m y C A →ₗ[K] (S → K) where
  toFun w f := ∑ a : S, A (jacobian faceEdges f.val (m a)) * w.val a
  map_add' u v := by
    funext f
    change (∑ a : S, A (jacobian faceEdges f.val (m a)) * (u.val a + v.val a)) =
      (∑ a : S, A (jacobian faceEdges f.val (m a)) * u.val a) +
       ∑ a : S, A (jacobian faceEdges f.val (m a)) * v.val a
    simp only [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext f
    change (∑ a : S, A (jacobian faceEdges f.val (m a)) * (c * v.val a)) =
       c * ∑ a : S, A (jacobian faceEdges f.val (m a)) * v.val a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => mul_left_comm _ _ _)

theorem residualAllowed_base_in_ker :
    (⟨fun a => A (y a), allowedMotion_contains_base m y C A⟩ : allowedMotion m y C A)
      ∈ (residualAllowedMap m y C A).ker := by
  apply LinearMap.mem_ker.mpr
  funext f
  have hf := congrFun C.motion f
  have hf' := congrArg A hf
  simp only [Matrix.mulVec, dotProduct,Pi.zero_apply,map_sum,map_mul,map_zero] at hf'
  change (∑ a : S, A (jacobian faceEdges f.val (m a)) * A (y a)) = 0
  exact hf'

/-- Rank loss of at least one is combined with the forest bound on the
    true response domain. This is the sum form, avoiding truncated subtraction. -/
theorem range_rank_plus_one_le_of_witness {T N : Type*} [AddCommGroup T]
    [Module K T] [Module.Finite K T] [AddCommGroup N] [Module K N]
    (D : T →ₗ[K] N) (z : T) (hz : z ≠ 0) (hk : z ∈ D.ker) :
    Module.finrank K D.range + 1 ≤ Module.finrank K T := by
  have hn : D.ker ≠ ⊥ := (Submodule.ne_bot_iff D.ker).mpr ⟨z,hk,hz⟩
  have hp : 1 ≤ Module.finrank K D.ker := Submodule.one_le_finrank_iff.mpr hn
  have h := D.finrank_range_add_finrank_ker
  omega

theorem residualAllowed_forest_rank_budget (hA : Function.Injective A) [Nonempty S] :
    Module.finrank K (residualAllowedMap m y C A).range + 1 +
      Nat.card (StaticFaces m y) ≤ Nat.card (PairComponent m y) := by
  classical
  let R := residualAllowedMap m y C A
  let z : allowedMotion m y C A :=
    ⟨fun a => A (y a), allowedMotion_contains_base m y C A⟩
  have hz : z ≠ 0 := by
    intro h
    let a : S := Classical.choice (inferInstance : Nonempty S)
    exact mapped_motion_ne_zero m y A C hA a
      (congrArg (fun k : allowedMotion m y C A => k.val a) h)
  have hk : z ∈ R.ker := residualAllowed_base_in_ker m y C A
  have hr := range_rank_plus_one_le_of_witness R z hz hk
  have hb := allowedMotion_forest_budget m y C A hA
  change Module.finrank K R.range + 1 + Nat.card (StaticFaces m y) ≤ _
  omega

#print axioms residualAllowed_base_in_ker
#print axioms residualAllowed_forest_rank_budget
end Residual

section Counting
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → MvPolynomial (Finset V) ℚ)
variable (C : PairContext m y)

abbrev StaticLabels := {e : S // StaticSelected m y e}

abbrev ActivePairClasses := {q : PairComponent m y //
  ∃ a : S, ¬ StaticSelected m y a ∧ pairComponent m y a = q}

theorem pairComponents_card_le :
    Nat.card (PairComponent m y) ≤
      Nat.card (ActivePairClasses m y) + Nat.card (StaticLabels m y) := by
  classical
  let p : ActivePairClasses m y ⊕ StaticLabels m y → PairComponent m y :=
    Sum.elim Subtype.val (fun a => pairComponent m y a)
  have hp : Function.Surjective p := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    by_cases h : StaticSelected m y a
    · exact ⟨.inr ⟨a,h⟩,rfl⟩
    · exact ⟨.inl ⟨pairComponent m y a,⟨a,h,rfl⟩⟩,rfl⟩
  simpa only [Nat.card_sum] using Nat.card_le_card_of_surjective p hp

include C in
noncomputable def staticFacesEquivSigma :
    StaticFaces m y ≃ Σ e : StaticLabels m y, { f : S // m e.val ∈ faceEdges f.val } := by
  classical
  let unpack (f : StaticFaces m y) := Classical.choose f.property
  have hunpack (f : StaticFaces m y) : StaticIncidence m y (unpack f) f.val :=
    Classical.choose_spec f.property
  refine
    { toFun := fun f => ⟨⟨unpack f,(hunpack f).2⟩,⟨f.val,(hunpack f).1⟩⟩
      invFun := fun h => ⟨h.2.val,⟨h.1.val,h.2.property,h.1.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := ?_ }
  rintro ⟨⟨a,ha⟩,f,hf⟩
  have hu : unpack ⟨f,⟨a,hf,ha⟩⟩ = a :=
    (unique_static_in_face S m C.tri C.inj C.matched C.singular C.minimal y C.nonzero
      C.motion _ a f (hunpack _).1 hf (hunpack _).2 ha).symm
  exact Sigma.subtype_ext (Subtype.ext hu) rfl

/-- Degree surplus exactly over static labels, not over all chosen edges. -/
noncomputable def staticSurplus : ℕ := by
  classical
  let := Fintype.ofFinite (StaticLabels m y)
  exact ∑ e : StaticLabels m y, (localEdgeDegree faceEdges S (m e.val) - 2)

include C in
theorem staticFaces_card_eq_twice_add_surplus :
    Nat.card (StaticFaces m y) = 2 * Nat.card (StaticLabels m y) + staticSurplus m y := by
  classical
  let := Fintype.ofFinite (StaticLabels m y)
  have hf (a : StaticLabels m y) :
      Fintype.card { f : S // m a.val ∈ faceEdges f.val } =
        localEdgeDegree faceEdges S (m a.val) := by
    have h := sum_incident_eq_localEdgeDegree faceEdges S (m a.val)
    rw [Finset.sum_boole] at h
    rw [Fintype.card_subtype]
    exact h
  have ha (a : StaticLabels m y) : 2 ≤ localEdgeDegree faceEdges S (m a.val) :=
    all_chosen_degree_at_least_two S m C.inj C.matched C.singular C.minimal _ (chosen_mem m a.val)
  rw [Nat.card_congr (staticFacesEquivSigma m y C), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [hf]
  have hb (a : StaticLabels m y) :
      localEdgeDegree faceEdges S (m a.val) = 2 + (localEdgeDegree faceEdges S (m a.val) - 2) :=
    by have := ha a; omega
  simp only [staticSurplus, Nat.card_eq_fintype_card]
  calc
    _ = ∑ a : StaticLabels m y, (2 + (localEdgeDegree faceEdges S (m a.val) - 2)) :=
      Finset.sum_congr rfl (fun a _ => hb a)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [Nat.mul_comm]

theorem residualAllowed_active_rank_budget {K : Type*} [Field K]
    (A : MvPolynomial (Finset V) ℚ →+* K) (hA : Function.Injective A) [Nonempty S] :
    Module.finrank K (residualAllowedMap m y C A).range + 1 +
      Nat.card (StaticLabels m y) + staticSurplus m y ≤ Nat.card (ActivePairClasses m y) := by
  have h := residualAllowed_forest_rank_budget m y C A hA
  have hc := pairComponents_card_le m y
  rw [staticFaces_card_eq_twice_add_surplus m y C] at h
  omega


/-- A nontrivial pairing component contains at least one genuine paired edge.
    The complementary active components are the isolated active edges. -/
def IsNontrivialPairClass (q : ActivePairClasses m y) : Prop :=
  ∃ a b : S, RealPair m y a b ∧ pairComponent m y a = q.val

abbrev NontrivialPairClasses := {q : ActivePairClasses m y // IsNontrivialPairClass m y q}
abbrev IsolatedActivePairClasses := {q : ActivePairClasses m y // ¬ IsNontrivialPairClass m y q}

theorem activePairClasses_card_split :
    Nat.card (ActivePairClasses m y) =
      Nat.card (NontrivialPairClasses m y) + Nat.card (IsolatedActivePairClasses m y) := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (IsNontrivialPairClass m y))]

theorem allowedMotion_active_dimension_budget {K : Type*} [Field K]
    (A : MvPolynomial (Finset V) ℚ →+* K) (hA : Function.Injective A) :
    Module.finrank K (allowedMotion m y C A) +
      Nat.card (StaticLabels m y) + staticSurplus m y ≤
      Nat.card (IsolatedActivePairClasses m y) + Nat.card (NontrivialPairClasses m y) := by
  have h := allowedMotion_forest_budget m y C A hA
  have hc := pairComponents_card_le m y
  rw [staticFaces_card_eq_twice_add_surplus m y C] at h
  rw [activePairClasses_card_split m y] at hc
  omega

/-- The manuscript's residual inequality rank(L) + 1 + F + Delta <= i + c. -/
theorem residualAllowed_rank_budget_i_c {K : Type*} [Field K]
    (A : MvPolynomial (Finset V) ℚ →+* K) (hA : Function.Injective A) [Nonempty S] :
    Module.finrank K (residualAllowedMap m y C A).range + 1 +
      Nat.card (StaticLabels m y) + staticSurplus m y ≤
      Nat.card (IsolatedActivePairClasses m y) + Nat.card (NontrivialPairClasses m y) := by
  have h := residualAllowed_active_rank_budget m y C A hA
  rw [activePairClasses_card_split m y] at h
  omega

#print axioms allowedMotion_active_dimension_budget
#print axioms residualAllowed_rank_budget_i_c

#print axioms staticFaces_card_eq_twice_add_surplus
#print axioms residualAllowed_active_rank_budget
end Counting

end StrictHeronHall
