import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! Strict Heron–Hall: foundational definitions and independently proved interfaces.
    This module does not assert the strict Heron–Hall main theorem. -/
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace StrictHeronHall
open MvPolynomial

section RealTriangles
variable {V : Type*} [DecidableEq V]

/-- Edges of a triangle are its actual unordered two-element subsets. -/
def faceEdges (t : Finset V) : Finset (Finset V) := t.powersetCard 2

theorem mem_faceEdges {t e : Finset V} :
    e ∈ faceEdges t ↔ e ⊆ t ∧ e.card = 2 :=
  Finset.mem_powersetCard

theorem faceEdges_card {t : Finset V} (h : t.card = 3) :
    (faceEdges t).card = 3 := by
  rw [faceEdges, Finset.card_powersetCard, h]
  decide

/-- The finite set of actual edges used anywhere in the family. -/
def actualEdges (F : Finset (Finset V)) : Finset (Finset V) :=
  F.biUnion faceEdges

theorem faceEdges_subset_actualEdges {F : Finset (Finset V)} {t : Finset V}
    (ht : t ∈ F) : faceEdges t ⊆ actualEdges F := by
  intro e he
  exact Finset.mem_biUnion.mpr ⟨t, ht, he⟩

theorem common_edges_at_most_one {t u : Finset V}
    (ht : t.card = 3) (hu : u.card = 3) (hne : t ≠ u)
    {e g : Finset V} (het : e ∈ faceEdges t) (heu : e ∈ faceEdges u)
    (hgt : g ∈ faceEdges t) (hgu : g ∈ faceEdges u) : e = g := by
  by_contra h
  have h₁ := mem_faceEdges.mp het
  have h₂ := mem_faceEdges.mp hgt
  have h₃ := mem_faceEdges.mp heu
  have h₄ := mem_faceEdges.mp hgu
  have hun : 3 ≤ (e ∪ g).card := by
    by_contra! hl
    have he : e ⊆ e ∪ g := Finset.subset_union_left
    have hg : g ⊆ e ∪ g := Finset.subset_union_right
    have eqe : e = e ∪ g := Finset.eq_of_subset_of_card_le he (by omega)
    have eqg : g = e ∪ g := Finset.eq_of_subset_of_card_le hg (by omega)
    exact h (eqe.trans eqg.symm)
  have hte : e ∪ g = t :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset h₁.1 h₂.1) (by omega)
  have hue : e ∪ g = u :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset h₃.1 h₄.1) (by omega)
  exact hne (hte.symm.trans hue)
end RealTriangles

section Matrix
variable {ι E : Type*} [DecidableEq E]

/-- Each edge label carries the same indeterminate in every occurrence. -/
noncomputable def normalizedAreaSq (t : Finset E) : MvPolynomial E ℚ :=
  (∑ a ∈ t, X a) ^ 2 - (2 : MvPolynomial E ℚ) * ∑ a ∈ t, (X a) ^ 2

noncomputable def entry (t : Finset E) (e : E) : MvPolynomial E ℚ :=
  if e ∈ t then (∑ a ∈ t, X a) - 2 * X e else 0

noncomputable def jacobian (T : ι → Finset E) : Matrix ι E (MvPolynomial E ℚ) :=
  fun f e => entry (T f) e

theorem pderiv_edge_sum (t : Finset E) (e : E) :
    pderiv e (∑ a ∈ t, (X a : MvPolynomial E ℚ)) =
      if e ∈ t then 1 else 0 := by
  simp [map_sum, pderiv_X, Pi.single_apply, eq_comm]

theorem pderiv_edge_sq_sum (t : Finset E) (e : E) :
    pderiv e (∑ a ∈ t, (X a : MvPolynomial E ℚ) ^ 2) =
      if e ∈ t then 2 * X e else 0 := by
  classical
  rw [map_sum]
  trans ∑ a ∈ t, if a = e then 2 * (X e : MvPolynomial E ℚ) else 0
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : a = e
    · subst a
      simp [pow_two, pderiv_mul, pderiv_X_self, two_mul]
    · simp [pow_two, pderiv_mul, pderiv_X_of_ne h, h]
  · simp

theorem pderiv_area_is_twice_entry (t : Finset E) (e : E) :
    pderiv e (normalizedAreaSq t) = 2 * entry t e := by
  unfold normalizedAreaSq entry
  rw [map_sub]
  rw [show (∑ a ∈ t, (X a : MvPolynomial E ℚ)) ^ 2 =
    (∑ a ∈ t, (X a : MvPolynomial E ℚ)) * (∑ a ∈ t, (X a : MvPolynomial E ℚ)) from pow_two _]
  rw [pderiv_mul, pderiv_mul, pderiv_edge_sum, pderiv_edge_sq_sum]
  have h2 : pderiv e (2 : MvPolynomial E ℚ) = 0 := by
    have h : (2 : MvPolynomial E ℚ) = 1 + 1 := by ring
    rw [h, map_add, pderiv_one, add_zero]
  by_cases he : e ∈ t
  · simp [he, h2]; ring
  · simp [he, h2]

def neighbors (T : ι → Finset E) (S : Finset ι) : Finset E :=
  S.biUnion T

def StrictHall (T : ι → Finset E) : Prop :=
  ∀ S : Finset ι, S.Nonempty → S.card < (neighbors T S).card

theorem strictHall_exists_matching (T : ι → Finset E) (h : StrictHall T) :
    ∃ m : ι → E, Function.Injective m ∧ ∀ f, m f ∈ T f := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp
  intro S
  by_cases hs : S.Nonempty
  · exact (h S hs).le
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- A nonzero selected square determinant certifies independence of all rows. -/
theorem rows_independent_of_matched_det [Fintype ι] [DecidableEq ι]
    (T : ι → Finset E) (m : ι → E)
    (h : Matrix.det (fun f g : ι => jacobian T f (m g)) ≠ 0) :
    LinearIndependent (MvPolynomial E ℚ) (jacobian T).row := by
  let A : Matrix ι ι (MvPolynomial E ℚ) := fun f g => jacobian T f (m g)
  let L : (E → MvPolynomial E ℚ) →ₗ[MvPolynomial E ℚ] (ι → MvPolynomial E ℚ) :=
    LinearMap.pi fun f => LinearMap.proj (m f)
  have hi : LinearIndependent (MvPolynomial E ℚ) A.row :=
    Matrix.linearIndependent_rows_of_det_ne_zero h
  exact LinearIndependent.of_comp L hi

/-- The exact generic algebraic conclusion; no rank test at a special point is substituted. -/
def GenericFullRowRank (T : ι → Finset E) : Prop :=
    LinearIndependent (MvPolynomial E ℚ) (jacobian T).row

end Matrix
#print axioms faceEdges_card
#print axioms common_edges_at_most_one
#print axioms pderiv_area_is_twice_entry
#print axioms strictHall_exists_matching
#print axioms rows_independent_of_matched_det

section Counting
variable {ι E : Type*} [DecidableEq E] (T : ι → Finset E)

def localEdgeDegree (S : Finset ι) (e : E) : ℕ :=
  (S.filter fun f => e ∈ T f).card

/-- Every row incidence is counted once on each side of the support graph. -/
theorem incidence_count (S : Finset ι) :
    (∑ f ∈ S, (T f).card) = ∑ e ∈ neighbors T S, localEdgeDegree T S e := by
  classical
  calc
    _ = ∑ f ∈ S, ∑ e ∈ neighbors T S, if e ∈ T f then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.sum_boole]
      congr 1
      ext e
      change (e ∈ T f) ↔ (e ∈ (neighbors T S).filter fun a => a ∈ T f)
      rw [Finset.mem_filter]
      exact ⟨fun he => ⟨Finset.mem_biUnion.mpr ⟨f, hf, he⟩, he⟩, And.right⟩
    _ = ∑ e ∈ neighbors T S, ∑ f ∈ S, if e ∈ T f then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_boole]
      rfl

/-- Equality of the number of actual edges and faces in a pure three-regular family. -/
theorem card_neighbors_of_trivalent (S : Finset ι)
    (hr : ∀ f ∈ S, (T f).card = 3)
    (hc : ∀ e ∈ neighbors T S, localEdgeDegree T S e = 3) :
    (neighbors T S).card = S.card := by
  have hi := incidence_count T S
  rw [Finset.sum_congr rfl hr, Finset.sum_congr rfl hc] at hi
  simp at hi
  omega

theorem strictBoundary_of_degree_drop (S : Finset ι)
    (hr : ∀ f ∈ S, (T f).card = 3)
    (hc : ∀ e ∈ neighbors T S, localEdgeDegree T S e ≤ 3)
    (hcross : ∃ e ∈ neighbors T S, localEdgeDegree T S e < 3) :
    S.card < (neighbors T S).card := by
  have hlt := Finset.sum_lt_sum hc hcross
  rw [← incidence_count T S, Finset.sum_congr rfl hr] at hlt
  simp at hlt
  omega

theorem localEdgeDegree_lt_of_outside [DecidableEq ι] {S B : Finset ι}
    (hSB : S ⊆ B) {e : E} {f : ι} (hB : f ∈ B) (hf : f ∉ S) (he : e ∈ T f) :
    localEdgeDegree T S e < localEdgeDegree T B e := by
  classical
  unfold localEdgeDegree
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ hSB, ?_⟩
  intro h
  have hmem : f ∈ B.filter (fun a => e ∈ T a) := Finset.mem_filter.mpr ⟨hB, he⟩
  rw [← h] at hmem
  exact hf (Finset.mem_filter.mp hmem).1

/-- A crossing incidence at every proper nonempty face cut implies strict Hall
on proper subfamilies of a pure three-regular family. -/
theorem proper_subfamily_strict_of_crossing [DecidableEq ι] (B : Finset ι)
    (hr : ∀ f ∈ B, (T f).card = 3)
    (hc : ∀ e ∈ neighbors T B, localEdgeDegree T B e = 3)
    (crossing : ∀ S : Finset ι, S ⊂ B → S.Nonempty →
      ∃ e ∈ neighbors T S, ∃ f ∈ B, f ∉ S ∧ e ∈ T f)
    (S : Finset ι) (hsB : S ⊂ B) (hs : S.Nonempty) :
    S.card < (neighbors T S).card := by
  classical
  apply strictBoundary_of_degree_drop T S (fun f hf => hr f (hsB.subset hf))
  · intro e he
    obtain ⟨f, hf, hfe⟩ := Finset.mem_biUnion.mp he
    have hB : e ∈ neighbors T B := Finset.mem_biUnion.mpr ⟨f, hsB.subset hf, hfe⟩
    rw [← hc e hB]
    unfold localEdgeDegree
    exact Finset.card_le_card (Finset.filter_subset_filter _ hsB.subset)
  · obtain ⟨e, he, f, hf, hn, hef⟩ := crossing S hsB hs
    have hB : e ∈ neighbors T B := Finset.mem_biUnion.mpr ⟨f, hf, hef⟩
    exact ⟨e, he, hc e hB ▸ localEdgeDegree_lt_of_outside T hsB.subset hf hn hef⟩
end Counting
#print axioms incidence_count
#print axioms card_neighbors_of_trivalent
#print axioms proper_subfamily_strict_of_crossing


section Reduction
variable {ι E : Type*} [DecidableEq ι] [DecidableEq E]

/-- A nonempty face subset admits an injective matching whose selected square
    determinant is identically zero. Note that the matching is part of the witness. -/
def SingularMatchedOn (T : ι → Finset E) (S : Finset ι) : Prop :=
  S.Nonempty ∧ ∃ m : S → E, Function.Injective m ∧
    (∀ f : S, m f ∈ T f.1) ∧
      Matrix.det (fun f g : S => jacobian T f.1 (m g)) = 0

theorem matching_on_of_strict (T : ι → Finset E) (B : Finset ι)
    (hH : ∀ S ⊆ B, S.Nonempty → S.card < (neighbors T S).card) :
    ∃ m : B → E, Function.Injective m ∧ ∀ f : B, m f ∈ T f.1 := by
  classical
  apply strictHall_exists_matching (fun f : B => T f.1)
  intro S hS
  let U := S.image Subtype.val
  have hUB : U ⊆ B := by
    intro x hx
    obtain ⟨f, _, h⟩ := Finset.mem_image.mp hx
    exact h ▸ f.2
  have hU : U.Nonempty := hS.image _
  have hcard : U.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have heq : neighbors T U = neighbors (fun f : B => T f.1) S := by
    ext e
    simp only [neighbors, U, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨f, ⟨g, hg, rfl⟩, hf⟩
      exact ⟨g, hg, hf⟩
    · rintro ⟨f, hf, he⟩
      exact ⟨f.1, ⟨f, hf, rfl⟩, he⟩
  simpa only [hcard, heq] using hH U hUB hU

/-- The exact remaining obstruction interface. This is a proposition, not an axiom.
    The paper's rank/zero-budget proof is needed to establish this property for real triangles. -/
def MinimalObstructionIsTrivalent (T : ι → Finset E) (B : Finset ι) : Prop :=
  ∀ S ⊆ B, SingularMatchedOn T S →
    (∀ U ⊆ B, SingularMatchedOn T U → S.card ≤ U.card) →
    ∀ e ∈ neighbors T S, localEdgeDegree T S e = 3

theorem no_singular_matched_of_minimal_trivalent
    (T : ι → Finset E) (B : Finset ι)
    (h3 : ∀ f ∈ B, (T f).card = 3)
    (hH : ∀ S ⊆ B, S.Nonempty → S.card < (neighbors T S).card)
    (hcore : MinimalObstructionIsTrivalent T B) :
    ∀ S ⊆ B, ¬ SingularMatchedOn T S := by
  classical
  intro S hS hbad
  let C := B.powerset.filter (SingularMatchedOn T)
  have hC : C.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hbad⟩⟩
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image C Finset.card hC
  obtain ⟨hUB, hUb⟩ := Finset.mem_filter.mp hU
  have hsub : U ⊆ B := Finset.mem_powerset.mp hUB
  have hdeg := hcore U hsub hUb (fun W hWB hW =>
    hmin W (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWB, hW⟩))
  have hcounts := card_neighbors_of_trivalent T U (fun f hf => h3 f (hsub hf)) hdeg
  exact (Nat.ne_of_lt (hH U hsub hUb.1)) hcounts.symm

theorem strict_generic_of_minimal_trivalent
    (T : ι → Finset E) (B : Finset ι) (hB : B.Nonempty)
    (h3 : ∀ f ∈ B, (T f).card = 3)
    (hH : ∀ S ⊆ B, S.Nonempty → S.card < (neighbors T S).card)
    (hcore : MinimalObstructionIsTrivalent T B) :
    GenericFullRowRank (fun f : B => T f.1) := by
  classical
  obtain ⟨m, hinj, hm⟩ := matching_on_of_strict T B hH
  apply rows_independent_of_matched_det (fun f : B => T f.1) m
  intro hd
  exact no_singular_matched_of_minimal_trivalent T B h3 hH hcore B (fun _ h => h)
    ⟨hB, m, hinj, hm, hd⟩

/-- The actual main statement, recorded as an unproved target and never assumed. -/
def StrictTriangleHallStatement (V : Type*) [DecidableEq V] : Prop :=
  ∀ F : Finset (Finset V), F.Nonempty →
    (∀ f ∈ F, f.card = 3) →
    (∀ S ⊆ F, S.Nonempty → S.card < (neighbors (faceEdges : Finset V → _) S).card) →
    GenericFullRowRank (fun f : F => faceEdges f.1)

end Reduction
#print axioms matching_on_of_strict
#print axioms no_singular_matched_of_minimal_trivalent
#print axioms strict_generic_of_minimal_trivalent


section CoefficientRows
variable {E I V : Type*} [DecidableEq E] [DecidableEq V]

/-- The coefficient in a given actual edge: the entire row is zero when the
    face omits that edge; inside the face the coefficient is -1 or +1. -/
theorem derivative_entry (t : Finset E) (e j : E) :
    pderiv e (entry t j) =
      if e ∈ t ∧ j ∈ t then (if j = e then -1 else 1) else 0 := by
  unfold entry
  by_cases hj : j ∈ t
  · simp only [hj, ite_true]
    rw [map_sub, pderiv_edge_sum, pderiv_mul]
    have h2 : pderiv e (2 : MvPolynomial E ℚ) = 0 := by
      have h : (2 : MvPolynomial E ℚ) = 1 + 1 := by ring
      rw [h, map_add, pderiv_one, add_zero]
    by_cases hje : j = e
    · subst j
      simp [h2, hj, pderiv_X_self]
      ring
    · simp [h2, hje, pderiv_X_of_ne hje]
  · simp [hj]

/-- Private selected columns make the derivative rows jointly independent.
    This is a support-level statement over the original shared-variable ring. -/
theorem coefficient_rows_independent_of_private [Fintype I] [DecidableEq I]
    (T : I → Finset E) (e : E) (w : I → E)
    (he : ∀ f, e ∈ T f) (hw : ∀ f, w f ∈ T f ∧ w f ≠ e)
    (hprivate : ∀ f g, f ≠ g → w g ∉ T f) :
    LinearIndependent (MvPolynomial E ℚ)
      (fun f : I => fun j : E => pderiv e (entry (T f) j)) := by
  classical
  let D : Matrix I I (MvPolynomial E ℚ) := fun f g => pderiv e (entry (T f) (w g))
  have hD : D = 1 := by
    apply Matrix.ext
    intro f g
    change pderiv e (entry (T f) (w g)) = (1 : Matrix I I (MvPolynomial E ℚ)) f g
    rw [derivative_entry]
    by_cases h : f = g
    · subst g
      simp [he, (hw f).1, (hw f).2]
    · simp [h, hprivate f g h, Matrix.one_apply]
  let L : (E → MvPolynomial E ℚ) →ₗ[MvPolynomial E ℚ] (I → MvPolynomial E ℚ) :=
    LinearMap.pi fun f => LinearMap.proj (w f)
  have hi : LinearIndependent (MvPolynomial E ℚ) D.row := by
    rw [hD]
    apply Matrix.linearIndependent_rows_of_det_ne_zero
    simp
  exact LinearIndependent.of_comp L hi

/-- For a collection of distinct real triangles all incident to e, one chosen
    actual non-e edge per triangle suffices; privacy follows from triangle geometry. -/
theorem real_coefficient_rows_independent [Fintype I] [DecidableEq I]
    (t : I → Finset V) (ht : ∀ f, (t f).card = 3) (hinj : Function.Injective t)
    (e : Finset V) (w : I → Finset V)
    (he : ∀ f, e ∈ faceEdges (t f))
    (hw : ∀ f, w f ∈ faceEdges (t f) ∧ w f ≠ e) :
    LinearIndependent (MvPolynomial (Finset V) ℚ)
      (fun f : I => fun j : Finset V => pderiv e (entry (faceEdges (t f)) j)) := by
  apply coefficient_rows_independent_of_private (fun f => faceEdges (t f)) e w he hw
  intro f g hfg h
  have htne : t f ≠ t g := fun hEq => hfg (hinj hEq)
  exact (hw g).2 ((common_edges_at_most_one (ht f) (ht g) htne
    (he f) (he g) h (hw g).1).symm)

end CoefficientRows
#print axioms derivative_entry
#print axioms coefficient_rows_independent_of_private
#print axioms real_coefficient_rows_independent


section PivotElimination
variable {ι E I K R : Type*} [DecidableEq ι] [DecidableEq E]

theorem entry_ne_zero_of_mem {t : Finset E} {e : E} (he : e ∈ t) :
    entry t e ≠ 0 := by
  intro h
  have hz := congrArg (pderiv (R := ℚ) e) h
  rw [derivative_entry] at hz
  norm_num [he] at hz

/-- Laplace elimination with a single nonzero row pivot, in a form that keeps
    the remaining row labels and their actual matched columns unchanged. -/
theorem det_zero_remove_private_pivot [DecidableEq I] [Fintype I] [DecidableEq K]
    [Fintype K] [CommRing R] [IsDomain R]
    (A : Matrix I I R) (q : Unit ⊕ K ≃ I)
    (hdiag : A (q (.inl ())) (q (.inl ())) ≠ 0)
    (hzero : ∀ k : K, A (q (.inl ())) (q (.inr k)) = 0) (hd : A.det = 0) :
    Matrix.det (fun a b : K => A (q (.inr a)) (q (.inr b))) = 0 := by
  classical
  let P : Matrix Unit Unit R := fun _ _ => A (q (.inl ())) (q (.inl ()))
  let C : Matrix K Unit R := fun k _ => A (q (.inr k)) (q (.inl ()))
  let D : Matrix K K R := fun a b => A (q (.inr a)) (q (.inr b))
  have hb : A.submatrix q q = Matrix.fromBlocks P 0 C D := by
    apply Matrix.ext
    intro a b
    cases a with
    | inl a =>
      cases a
      cases b with
      | inl b => cases b; rfl
      | inr b =>
        change A (q (.inl ())) (q (.inr b)) = 0
        exact hzero b
    | inr a =>
      cases b with
      | inl b => cases b; rfl
      | inr b => rfl
  have hz : (A.submatrix q q).det = 0 := (Matrix.det_submatrix_equiv_self q A).trans hd
  rw [hb, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique] at hz
  exact (mul_eq_zero.mp hz).resolve_left hdiag

def keepFace {S : Finset ι} (f : S) (g : S.erase f.1) : S :=
  ⟨g.1, (Finset.mem_erase.mp g.2).2⟩

def splitAtFace {S : Finset ι} (f : S) : Unit ⊕ ↥(S.erase f.1) ≃ S where
  toFun := Sum.elim (fun _ => f) (keepFace f)
  invFun g := if h : g.1 = f.1 then Sum.inl () else Sum.inr
    ⟨g.1, Finset.mem_erase.mpr ⟨h, g.2⟩⟩
  left_inv x := by
    cases x with
    | inl u => cases u; simp
    | inr g => simp [(Finset.mem_erase.mp g.2).1, keepFace]
  right_inv g := by
    by_cases h : g.1 = f.1
    · simp [h]
      exact Subtype.ext h.symm
    · simp [h, keepFace]

@[simp] theorem splitAtFace_left {S : Finset ι} (f : S) :
    splitAtFace f (.inl ()) = f := rfl

@[simp] theorem splitAtFace_right {S : Finset ι} (f : S) (g : S.erase f.1) :
    splitAtFace f (.inr g) = keepFace f g := rfl

/-- Every row of a minimal singular matched square has a second selected edge.
    The smaller square is formed by deleting the row and its own matched column. -/
theorem second_selected_edge_of_minimal (T : ι → Finset E) (S : Finset ι)
    (m : S → E) (hi : Function.Injective m) (hm : ∀ g : S, m g ∈ T g.1)
    (hd : Matrix.det (fun g h : S => jacobian T g.1 (m h)) = 0)
    (minimal : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn T U)
    (f : S) : ∃ g : S, g ≠ f ∧ m g ∈ T f.1 := by
  classical
  by_contra! hnone
  let A : Matrix S S (MvPolynomial E ℚ) := fun g h => jacobian T g.1 (m h)
  let q := splitAtFace f
  have hp : A (q (.inl ())) (q (.inl ())) ≠ 0 := entry_ne_zero_of_mem (hm f)
  have hz : ∀ g : S.erase f.1, A (q (.inl ())) (q (.inr g)) = 0 := by
    intro g
    have hn : keepFace f g ≠ f := fun h => (Finset.mem_erase.mp g.2).1 (congrArg Subtype.val h)
    change entry (T f.1) (m (keepFace f g)) = 0
    simp [entry, hnone (keepFace f g) hn]
  have hsmall := det_zero_remove_private_pivot A q hp hz hd
  have hn : (S.erase f.1).Nonempty := by
    by_contra h
    have hs : S.erase f.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have : IsEmpty (↥(S.erase f.1)) := ⟨fun g => by simpa [hs] using g.2⟩
    have hone : Matrix.det (fun a b : ↥(S.erase f.1) =>
        A (q (.inr a)) (q (.inr b))) = 1 := Matrix.det_isEmpty
    exact one_ne_zero (hone.symm.trans hsmall)
  apply minimal (S.erase f.1) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem f.2)
  refine ⟨hn, m ∘ keepFace f, hi.comp ?_, fun g => hm (keepFace f g), hsmall⟩
  intro g h hh
  exact Subtype.ext (congrArg (fun z : ↥S => z.val) hh)

end PivotElimination
#print axioms entry_ne_zero_of_mem
#print axioms det_zero_remove_private_pivot
#print axioms second_selected_edge_of_minimal


section MinimalStructure
variable {V : Type*} [DecidableEq V]

theorem nonzero_matched_delete_of_minimal {ι E : Type*} [DecidableEq ι] [DecidableEq E]
    (T : ι → Finset E) (S : Finset ι)
    (m : S → E) (hi : Function.Injective m) (hm : ∀ g : S, m g ∈ T g.1)
    (minimal : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn T U)
    (f : S) :
      Matrix.det (fun g h : ↥(S.erase f.1) =>
        jacobian T g.1 (m (keepFace f h))) ≠ 0 := by
  classical
  intro hd
  by_cases hn : (S.erase f.1).Nonempty
  · apply minimal (S.erase f.1) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem f.2)
    refine ⟨hn, m ∘ keepFace f, hi.comp ?_, fun g => hm (keepFace f g), hd⟩
    intro g h hh
    exact Subtype.ext (congrArg (fun z : ↥S => z.val) hh)
  · have hs : S.erase f.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have : IsEmpty (↥(S.erase f.1)) := ⟨fun g => by simpa [hs] using g.2⟩
    have hone : Matrix.det (fun g h : ↥(S.erase f.1) =>
        jacobian T g.1 (m (keepFace f h))) = 1 := Matrix.det_isEmpty
    exact one_ne_zero (hone.symm.trans hd)

/-- In a minimal singular matched square of distinct true triangles, the
    nonzero rows of the coefficient matrix for each actual edge are independent
    even after restricting to the originally selected columns. -/
theorem selected_coefficient_rows_of_minimal
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ g : S, m g ∈ faceEdges g.1)
    (hd : Matrix.det (fun g h : S => jacobian faceEdges g.1 (m h)) = 0)
    (minimal : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (e : Finset V)
    [Fintype {f : S // e ∈ faceEdges f.1}] :
    LinearIndependent (MvPolynomial (Finset V) ℚ)
      (fun f : {f : S // e ∈ faceEdges f.1} => fun g : S =>
        pderiv e (entry (faceEdges f.1.1) (m g))) := by
  classical
  let I := {f : S // e ∈ faceEdges f.1}
  have chooseEdge (f : I) : ∃ g : S, m g ∈ faceEdges f.1.1 ∧ m g ≠ e := by
    by_cases h : m f.1 = e
    · obtain ⟨g, hgf, hg⟩ := second_selected_edge_of_minimal faceEdges S m hi hm hd minimal f.1
      exact ⟨g, hg, fun heq => hgf (hi (heq.trans h.symm))⟩
    · exact ⟨f.1, hm f.1, h⟩
  choose w hw using chooseEdge
  let D : Matrix I I (MvPolynomial (Finset V) ℚ) :=
    fun f g => pderiv e (entry (faceEdges f.1.1) (m (w g)))
  have hD : D = 1 := by
    apply Matrix.ext
    intro f g
    change pderiv e (entry (faceEdges f.1.1) (m (w g))) =
      (1 : Matrix I I (MvPolynomial (Finset V) ℚ)) f g
    rw [derivative_entry]
    by_cases h : f = g
    · subst g
      simp [f.2, (hw f).1, (hw f).2]
    · have hne : f.1.1 ≠ g.1.1 := fun heq => h (Subtype.ext (Subtype.ext heq))
      have hpriv : m (w g) ∉ faceEdges f.1.1 := by
        intro ha
        exact (hw g).2 ((common_edges_at_most_one (htri _ f.1.2) (htri _ g.1.2) hne
          f.2 g.2 ha (hw g).1).symm)
      simp [h, hpriv, Matrix.one_apply]
  let L : (S → MvPolynomial (Finset V) ℚ) →ₗ[MvPolynomial (Finset V) ℚ]
      (I → MvPolynomial (Finset V) ℚ) :=
    LinearMap.pi fun f => LinearMap.proj (w f)
  have hli : LinearIndependent (MvPolynomial (Finset V) ℚ) D.row := by
    rw [hD]
    apply Matrix.linearIndependent_rows_of_det_ne_zero
    simp
  exact LinearIndependent.of_comp L hli

end MinimalStructure
#print axioms nonzero_matched_delete_of_minimal
#print axioms selected_coefficient_rows_of_minimal


section InternalHall
variable {ι E : Type*} [DecidableEq ι] [DecidableEq E]

def liftSubset {U S : Finset ι} (h : U ⊆ S) (f : U) : S := ⟨f.1, h f.2⟩

theorem liftSubset_injective {U S : Finset ι} (h : U ⊆ S) :
    Function.Injective (liftSubset h) := by
  intro a b hab
  exact Subtype.ext (congrArg (fun x : ↥S => x.1) hab)

def partitionFaces {U S : Finset ι} (hU : U ⊆ S) : (↥U ⊕ ↥(S \ U)) ≃ S where
  toFun := Sum.elim (liftSubset hU) (liftSubset Finset.sdiff_subset)
  invFun f := if h : f.1 ∈ U then .inl ⟨f.1,h⟩ else
    .inr ⟨f.1, Finset.mem_sdiff.mpr ⟨f.2,h⟩⟩
  left_inv x := by
    cases x with
    | inl f => simp [liftSubset, f.2]
    | inr f => simp [liftSubset, (Finset.mem_sdiff.mp f.2).2]
  right_inv f := by
    by_cases h : f.1 ∈ U <;> simp [h, liftSubset]

/-- Neighborhood seen by the columns of the selected square, not all edges. -/
def selectedNeighbors (T : ι → Finset E) {S : Finset ι} (m : S → E) (U : Finset ι) :
    Finset E := neighbors T U ∩ (Finset.univ.image m)

/-- Every nonempty proper face subset of a minimal singular matched square
    has strict internal Hall on the actually selected columns. -/
theorem strict_internal_of_minimal
    (T : ι → Finset E) (S : Finset ι) (m : S → E)
    (hi : Function.Injective m) (hm : ∀ g : S, m g ∈ T g.1)
    (hd : Matrix.det (fun g h : S => jacobian T g.1 (m h)) = 0)
    (minimal : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn T U)
    (U : Finset ι) (hU : U ⊂ S) (hn : U.Nonempty) :
    U.card < (selectedNeighbors T m U).card := by
  classical
  by_contra! hle
  let W := S \ U
  have hW : W ⊆ S := Finset.sdiff_subset
  let p : U → S := liftSubset hU.subset
  let q : W → S := liftSubset hW
  let M := (Finset.univ : Finset U).image (m ∘ p)
  have hMc : M.card = U.card := by
    rw [Finset.card_image_of_injective _ (hi.comp (liftSubset_injective hU.subset))]
    simp
  have hMN : M ⊆ selectedNeighbors T m U := by
    intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨f.1, f.2, hm (p f)⟩,
      Finset.mem_image.mpr ⟨p f, Finset.mem_univ _, rfl⟩⟩
  have hEq : M = selectedNeighbors T m U :=
    Finset.eq_of_subset_of_card_le hMN (hMc.symm ▸ hle)
  let A : Matrix S S (MvPolynomial E ℚ) := fun f g => jacobian T f.1 (m g)
  let A₁ : Matrix U U (MvPolynomial E ℚ) := A.submatrix p p
  let A₂ : Matrix W W (MvPolynomial E ℚ) := A.submatrix q q
  let C : Matrix W U (MvPolynomial E ℚ) := A.submatrix q p
  let e := partitionFaces hU.subset
  have hblock : A.submatrix e e = Matrix.fromBlocks A₁ 0 C A₂ := by
    apply Matrix.ext
    intro f g
    cases f with
    | inr f => cases g <;> rfl
    | inl f =>
      cases g with
      | inl g => rfl
      | inr g =>
        change entry (T f.1) (m (q g)) = 0
        have hnot : m (q g) ∉ T f.1 := by
          intro h
          have hgN : m (q g) ∈ selectedNeighbors T m U :=
            Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨f.1,f.2,h⟩,
              Finset.mem_image.mpr ⟨q g,Finset.mem_univ _,rfl⟩⟩
          rw [← hEq] at hgN
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hgN
          have hvq : p v = q g := hi hv
          exact (Finset.mem_sdiff.mp g.2).2 ((congrArg (fun x : ↥S => x.1) hvq) ▸ v.2)
        simp [entry,hnot]
  have hz : (A.submatrix e e).det = 0 := (Matrix.det_submatrix_equiv_self e A).trans hd
  rw [hblock, Matrix.det_fromBlocks_zero₁₂] at hz
  have hWn : W.Nonempty := by
    obtain ⟨a, haS, haU⟩ := Finset.exists_of_ssubset hU
    exact ⟨a, Finset.mem_sdiff.mpr ⟨haS, haU⟩⟩
  have hWlt : W.card < S.card := by
    obtain ⟨a, ha⟩ := hn
    have hWne : W ≠ S := by
      intro hEq
      have hw : a ∈ W := hEq.symm ▸ hU.subset ha
      exact (Finset.mem_sdiff.mp hw).2 ha
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hW,hWne⟩)
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · exact minimal U hU.subset (Finset.card_lt_card hU)
      ⟨hn, m ∘ p, hi.comp (liftSubset_injective hU.subset), fun a => hm (p a), h₁⟩
  · exact minimal W hW hWlt
      ⟨hWn, m ∘ q, hi.comp (liftSubset_injective hW), fun a => hm (q a), h₂⟩

end InternalHall
#print axioms strict_internal_of_minimal

end StrictHeronHall

