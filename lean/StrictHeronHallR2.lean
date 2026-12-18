import StrictHeronHallR1
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-! The adjugate layer is algebraic over the original shared edge variables.
      No specialization, assumed corank, or new axiom is used. -/
open scoped BigOperators Matrix
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace StrictHeronHall
open MvPolynomial

section Adjugate
variable {I K R : Type*} [DecidableEq I] [Fintype I] [CommRing R]

theorem det_private_pivot_factor [DecidableEq K] [Fintype K]
    (A : Matrix I I R) (q : Unit ⊕ K ≃ I)
    (hzero : ∀ k : K, A (q (.inl ())) (q (.inr k)) = 0) :
    A.det = A (q (.inl ())) (q (.inl ())) *
      Matrix.det (fun a b : K => A (q (.inr a)) (q (.inr b))) := by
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
  rw [← Matrix.det_submatrix_equiv_self q A, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique]

theorem diagonal_adjugate_eq_submatrix [DecidableEq K] [Fintype K]
    (A : Matrix I I R) (q : Unit ⊕ K ≃ I) :
    A.adjugate (q (.inl ())) (q (.inl ())) =
      Matrix.det (fun a b : K => A (q (.inr a)) (q (.inr b))) := by
  classical
  let i := q (.inl ())
  let B := A.updateRow i (Pi.single i 1)
  have hk (k : K) : q (.inr k) ≠ i := by
    intro h
    have : (Sum.inr k : Unit ⊕ K) = Sum.inl () := q.injective h
    cases this
  have hzero (k : K) : B (q (.inl ())) (q (.inr k)) = 0 := by
    change B i (q (.inr k)) = 0
    simp [B, hk k]
  have hone : B i i = 1 := by simp [B]
  have hb (a b : K) : B (q (.inr a)) (q (.inr b)) = A (q (.inr a)) (q (.inr b)) :=
    congrFun (Matrix.updateRow_ne (M := A) (b := Pi.single i 1) (hk a)) _
  change A.adjugate i i = _
  rw [Matrix.adjugate_apply]
  change B.det = _
  rw [det_private_pivot_factor B q hzero]
  change B i i * _ = _
  rw [hone, one_mul]
  simp_rw [hb]

theorem adjugate_column_kernel (A : Matrix I I R) (hdet : A.det = 0) (j : I) :
    A.mulVec (fun k => A.adjugate k j) = 0 := by
  have h : A * A.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
  funext i
  exact congrArg (fun M : Matrix I I R => M i j) h

variable [IsDomain R]

theorem mulVec_eq_zero_of_nonzero_det (A : Matrix I I R) (hdet : A.det ≠ 0)
    {v : I → R} (hv : A.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w : I → R => A.adjugate.mulVec w) hv
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h
  funext i
  have hi : A.det * v i = 0 := congrArg (fun f : I → R => f i) h
  exact (mul_eq_zero.mp hi).resolve_left hdet

/-- A nonzero principal cofactor makes projection to that coordinate injective
    on the kernel. This does not need inverses or an assumption on the rank. -/
theorem kernel_eq_zero_of_coordinate (A : Matrix I I R) (i : I)
    (hcof : A.adjugate i i ≠ 0) {v : I → R} (hv : A.mulVec v = 0)
    (hvi : v i = 0) : v = 0 := by
  let B := A.updateRow i (Pi.single i 1)
  have hb : B.det ≠ 0 := by simpa only [B, Matrix.adjugate_apply] using hcof
  apply mulVec_eq_zero_of_nonzero_det B hb
  funext k
  by_cases hk : k = i
  · subst k
    change B i ⬝ᵥ v = 0
    rw [show B i = Pi.single i 1 from Matrix.updateRow_self, single_dotProduct, hvi, mul_zero]
  · have hrow : ∀ j, B k j = A k j := fun j => congrFun (Matrix.updateRow_ne (M := A) (b := Pi.single i 1) hk) j
    simp only [Matrix.mulVec, dotProduct, hrow]
    exact congrArg (fun w : I → R => w k) hv

/-- Every adjugate entry is nonzero when all principal deletion determinants
    are nonzero and the full determinant vanishes. -/
theorem adjugate_full_support (A : Matrix I I R) (hdet : A.det = 0)
    (hcof : ∀ i, A.adjugate i i ≠ 0) (i j : I) : A.adjugate i j ≠ 0 := by
  intro h
  have hz := kernel_eq_zero_of_coordinate A i (hcof i) (adjugate_column_kernel A hdet j) h
  exact hcof j (congrArg (fun w : I → R => w j) hz)

/-- Polynomial, denominator-free rank-one identity for the adjugate. -/
theorem adjugate_rank_one_identity (A : Matrix I I R) (hdet : A.det = 0)
    (k : I) (hk : A.adjugate k k ≠ 0) (i j : I) :
    A.adjugate k k * A.adjugate i j = A.adjugate k j * A.adjugate i k := by
  let u : I → R := fun a => A.adjugate a j
  let v : I → R := fun a => A.adjugate a k
  let w : I → R := A.adjugate k k • u - A.adjugate k j • v
  have hw : A.mulVec w = 0 := by
    simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, u, v, adjugate_column_kernel A hdet]
  have hwk : w k = 0 := by simp [w,u,v,mul_comm]
  have h := kernel_eq_zero_of_coordinate A k hk hw hwk
  have hi : A.adjugate k k * A.adjugate i j - A.adjugate k j * A.adjugate i k = 0 :=
    congrArg (fun z : I → R => z i) h
  exact sub_eq_zero.mp hi

end Adjugate
#print axioms diagonal_adjugate_eq_submatrix
#print axioms kernel_eq_zero_of_coordinate
#print axioms adjugate_full_support
#print axioms adjugate_rank_one_identity

section Primitive
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R]

/-- After removing the gcd of a nonzero vector, its coordinates are primitive. -/
theorem split_gcd_vector (v : I → R) (j : I) (hj : v j ≠ 0) :
    ∃ c : R, ∃ u : I → R, c ≠ 0 ∧ IsUnit (Finset.univ.gcd u) ∧ ∀ i, v i = c * u i := by
  classical
  let c := Finset.univ.gcd v
  choose u hu using fun i : I => Finset.gcd_dvd (f := v) (Finset.mem_univ i)
  have h := Finset.gcd_mul_left' Finset.univ u c
  have hc : c ≠ 0 := by
    intro hz
    exact hj (by simpa [c, hz] using hu j)
  have hp : Associated c (c * Finset.univ.gcd u) := by
    have heq : (fun i => c * u i) = v := funext fun i => (hu i).symm
    rw [heq] at h
    exact h
  obtain ⟨t, ht⟩ := hp.dvd'
  have ht' : 1 = (Finset.univ.gcd u) * t :=
    mul_left_cancel₀ hc (by simpa only [mul_one, mul_assoc] using ht)
  exact ⟨c,u,hc,isUnit_iff_dvd_one.mpr ⟨t,ht'⟩,hu⟩

/-- A polynomial rank-one matrix with nonzero anchor factors into one scalar
    and two primitive vectors. The proof works directly in a gcd domain. -/
theorem primitive_rank_one_matrix (M : Matrix I I R) (k : I)
    (hk : M k k ≠ 0)
    (hrel : ∀ i j, M k k * M i j = M k j * M i k) :
    ∃ c : R, ∃ y l : I → R, c ≠ 0 ∧ IsUnit (Finset.univ.gcd y) ∧
      IsUnit (Finset.univ.gcd l) ∧ ∀ i j, M i j = c * y i * l j := by
  classical
  obtain ⟨a,y,ha,hpy,hy⟩ := split_gcd_vector (fun i => M i k) k hk
  have hyk : y k ≠ 0 := by
    intro h
    exact hk (by simp [hy k, h])
  have hr (i j : I) : y k * M i j = y i * M k j := by
    apply mul_left_cancel₀ ha
    calc
      a * (y k * M i j) = M k k * M i j := by rw [hy k, mul_assoc]
      _ = M k j * M i k := hrel i j
      _ = a * (y i * M k j) := by rw [hy i]; ac_rfl
  have hdiv (j : I) : y k ∣ M k j := by
    have hg : y k ∣ Finset.univ.gcd (fun i => y i * M k j) :=
      Finset.dvd_gcd (fun i _ => ⟨M i j,(hr i j).symm⟩)
    have hg' : y k ∣ Finset.univ.gcd y * M k j :=
      hg.trans (Finset.gcd_mul_right' Finset.univ y (M k j)).dvd
    obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp hpy
    exact hg'.trans ⟨z, by calc
      M k j = 1 * M k j := (one_mul _).symm
      _ = (Finset.univ.gcd y * M k j) * z := by rw [hz]; ac_rfl⟩
  choose u hu using hdiv
  have hproduct (i j : I) : M i j = y i * u j := by
    apply mul_left_cancel₀ hyk
    rw [hr i j, hu j]
    ac_rfl
  have huk : u k ≠ 0 := by intro h; exact hk (by simp [hproduct k k,h])
  obtain ⟨c,l,hc,hpl,hl⟩ := split_gcd_vector u k huk
  refine ⟨c,y,l,hc,hpy,hpl,?_⟩
  intro i j
  rw [hproduct i j,hl j]
  ac_rfl

end Primitive
#print axioms split_gcd_vector
#print axioms primitive_rank_one_matrix

section DegreeBound
variable {I E : Type*} [DecidableEq I] [Fintype I] [DecidableEq E]

theorem degreeOf_entry_le (t : Finset E) (e j : E) :
    degreeOf e (entry t j) ≤ if e ∈ t then 1 else 0 := by
  classical
  by_cases hj : j ∈ t
  · simp only [entry, hj, ite_true]
    have hv : ∀ a ∈ t, degreeOf e (X a : MvPolynomial E ℚ) ≤ if e ∈ t then 1 else 0 := by
      intro a ha
      by_cases h : e = a
      · subst a
        simp [ha]
      · simp [degreeOf_X_of_ne h]
    have hs : degreeOf e (∑ a ∈ t, (X a : MvPolynomial E ℚ)) ≤
        if e ∈ t then 1 else 0 :=
      (degreeOf_sum_le e t _).trans (Finset.sup_le hv)
    have hn : degreeOf e ((2 : MvPolynomial E ℚ) * X j) ≤ if e ∈ t then 1 else 0 := by
      rw [mul_comm]
      have h2 : (2 : MvPolynomial E ℚ) = C (2 : ℚ) := by
        rw [show (2 : ℚ) = 1 + 1 by ring, map_add, map_one]
        ring
      rw [h2]
      exact (degreeOf_mul_C_le _ _ _).trans (hv j hj)
    exact (degreeOf_sub_le _ _ _).trans (max_le hs hn)
  · simp [entry,hj]

theorem degreeOf_det_le_row_bounds (e : E) (A : Matrix I I (MvPolynomial E ℚ))
    (b : I → ℕ) (h : ∀ i j, degreeOf e (A i j) ≤ b i) :
    degreeOf e A.det ≤ ∑ i, b i := by
  classical
  rw [Matrix.det_apply']
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro σ _
  have hc : ((↑↑(Equiv.Perm.sign σ) : MvPolynomial E ℚ)) =
      C (↑↑(Equiv.Perm.sign σ) : ℚ) := by simp
  rw [hc, mul_comm]
  apply (degreeOf_mul_C_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  calc
    (∑ i, degreeOf e (A (σ i) i)) ≤ ∑ i, b (σ i) :=
      Finset.sum_le_sum (fun i _ => h (σ i) i)
    _ = ∑ i, b i := Equiv.sum_comp σ b

theorem degreeOf_adjugate_le_incident_rows
    (T : I → Finset E) (m : I → E) (e : E) (i j : I) :
    degreeOf e ((Matrix.adjugate (fun f g : I => jacobian T f (m g))) i j) ≤
      ∑ f, (if e ∈ T f then 1 else 0 : ℕ) := by
  classical
  let A : Matrix I I (MvPolynomial E ℚ) := fun f g => jacobian T f (m g)
  change degreeOf e (A.adjugate i j) ≤ _
  rw [Matrix.adjugate_apply]
  apply degreeOf_det_le_row_bounds
  intro f g
  by_cases hf : f = j
  · subst f
    rw [Matrix.updateRow_self]
    by_cases hg : g = i
    · simp [hg]
    · simp [hg]
  · rw [congrFun (Matrix.updateRow_ne hf) g]
    exact degreeOf_entry_le (T f) e (m g)

theorem sum_incident_eq_localEdgeDegree
    {ι : Type*} [DecidableEq ι] (T : ι → Finset E) (S : Finset ι) (e : E) :
    (∑ f : S, (if e ∈ T f.1 then 1 else 0 : ℕ)) = localEdgeDegree T S e := by
  classical
  rw [← Finset.sum_subtype S (fun f => Iff.rfl) (fun f => if e ∈ T f then (1 : ℕ) else 0)]
  rw [Finset.sum_boole]
  rfl

end DegreeBound
#print axioms degreeOf_entry_le
#print axioms degreeOf_det_le_row_bounds
#print axioms degreeOf_adjugate_le_incident_rows
#print axioms sum_incident_eq_localEdgeDegree


section Budget
variable {ι E : Type*} [DecidableEq ι] [DecidableEq E]

/-- Primitive means that only units divide every coordinate. -/
def PrimitivePolyVector {I : Type*} (v : I → MvPolynomial E ℚ) : Prop :=
  ∀ a : MvPolynomial E ℚ, (∀ i, a ∣ v i) → IsUnit a

/-- The adjugate of the minimal matched square has no zero entries. -/
theorem matched_adjugate_full_support
    (T : ι → Finset E) (S : Finset ι) (m : S → E)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ T f.1)
    (hd : Matrix.det (fun f g : S => jacobian T f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn T U)
    (i j : S) :
    (Matrix.adjugate (fun f g : S => jacobian T f.1 (m g))) i j ≠ 0 := by
  classical
  let A : Matrix S S (MvPolynomial E ℚ) := fun f g => jacobian T f.1 (m g)
  change A.adjugate i j ≠ 0
  apply adjugate_full_support A hd _ i j
  intro k
  have h := diagonal_adjugate_eq_submatrix A (splitAtFace k)
  change A.adjugate k k = _ at h
  rw [h]
  exact nonzero_matched_delete_of_minimal T S m hi hm hmin k

/-- Exact single-edge degree accounting for the primitive left and right
    kernel vectors, simultaneously for every edge of the original system. -/
theorem primitive_kernels_and_degree_budget
    (T : ι → Finset E) (S : Finset ι) (m : S → E) (k : S)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ T f.1)
    (hd : Matrix.det (fun f g : S => jacobian T f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn T U) :
    let A : Matrix S S (MvPolynomial E ℚ) := fun f g => jacobian T f.1 (m g)
    ∃ c : MvPolynomial E ℚ, ∃ y l : S → MvPolynomial E ℚ,
      c ≠ 0 ∧ (∀ f, y f ≠ 0 ∧ l f ≠ 0) ∧
      PrimitivePolyVector y ∧ PrimitivePolyVector l ∧
      A.mulVec y = 0 ∧ A.transpose.mulVec l = 0 ∧
      (∀ i j, A.adjugate i j = c * y i * l j) ∧
      (∀ e, (Finset.univ.sup (fun i => degreeOf e (l i))) +
        (Finset.univ.sup (fun i => degreeOf e (y i))) ≤ localEdgeDegree T S e) := by
  classical
  letI : StrongNormalizationMonoid (MvPolynomial E ℚ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid (MvPolynomial E ℚ) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  let A : Matrix S S (MvPolynomial E ℚ) := fun f g => jacobian T f.1 (m g)
  change ∃ c : MvPolynomial E ℚ, ∃ y l : S → MvPolynomial E ℚ,
      c ≠ 0 ∧ (∀ f, y f ≠ 0 ∧ l f ≠ 0) ∧
      PrimitivePolyVector y ∧ PrimitivePolyVector l ∧
      A.mulVec y = 0 ∧ A.transpose.mulVec l = 0 ∧
      (∀ i j, A.adjugate i j = c * y i * l j) ∧ _
  have hcof (i j : S) : A.adjugate i j ≠ 0 :=
    matched_adjugate_full_support T S m hi hm hd hmin i j
  obtain ⟨c,y,l,hc,hpy,hpl,hfac⟩ :=
    primitive_rank_one_matrix A.adjugate k (hcof k k)
      (adjugate_rank_one_identity A hd k (hcof k k))
  have hyn (i : S) : y i ≠ 0 := by intro h; exact hcof i k (by simp [hfac,h])
  have hln (i : S) : l i ≠ 0 := by intro h; exact hcof k i (by simp [hfac,h])
  have hY : PrimitivePolyVector y :=
    fun a ha => (isUnit_iff_dvd_one).mpr
      ((Finset.dvd_gcd (fun i _ => ha i)).trans (hpy.dvd (a := 1)))
  have hL : PrimitivePolyVector l :=
    fun a ha => (isUnit_iff_dvd_one).mpr
      ((Finset.dvd_gcd (fun i _ => ha i)).trans (hpl.dvd (a := 1)))
  have hyker : A.mulVec y = 0 := by
    have h := adjugate_column_kernel A hd k
    have hf : (fun i => A.adjugate i k) = (c * l k) • y := by
      funext i
      rw [hfac]
      change _ = (c * l k) * y i
      ac_rfl
    rw [hf,Matrix.mulVec_smul] at h
    funext i
    have hzero : (c * l k) * A.mulVec y i = 0 := congrArg (fun f : S → MvPolynomial E ℚ => f i) h
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hc (hln k))
  have hlker : A.transpose.mulVec l = 0 := by
    have hdt : A.transpose.det = 0 := Matrix.det_transpose A |>.trans hd
    have h := adjugate_column_kernel A.transpose hdt k
    have hf : (fun i => A.transpose.adjugate i k) = (c * y k) • l := by
      funext i
      rw [← Matrix.adjugate_transpose]
      change A.adjugate k i = (c * y k) * l i
      exact hfac k i
    rw [hf,Matrix.mulVec_smul] at h
    funext i
    have hzero : (c * y k) * A.transpose.mulVec l i = 0 :=
      congrArg (fun f : S → MvPolynomial E ℚ => f i) h
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hc (hyn k))
  refine ⟨c,y,l,hc,fun i => ⟨hyn i,hln i⟩,hY,hL,hyker,hlker,hfac,?_⟩
  intro e
  have hne : (Finset.univ : Finset S).Nonempty := ⟨k, Finset.mem_univ k⟩
  obtain ⟨i, _, hymax⟩ := Finset.exists_max_image (Finset.univ : Finset S)
    (fun i => degreeOf e (y i)) hne
  obtain ⟨j, _, hlmax⟩ := Finset.exists_max_image (Finset.univ : Finset S)
    (fun j => degreeOf e (l j)) hne
  have hyi : Finset.univ.sup (fun a => degreeOf e (y a)) ≤ degreeOf e (y i) :=
    Finset.sup_le hymax
  have hlj : Finset.univ.sup (fun a => degreeOf e (l a)) ≤ degreeOf e (l j) :=
    Finset.sup_le hlmax
  have hb := degreeOf_adjugate_le_incident_rows (fun f : S => T f.1) m e i j
  change degreeOf e (A.adjugate i j) ≤ _ at hb
  rw [hfac,degreeOf_mul_eq (mul_ne_zero hc (hyn i)) (hln j),
    degreeOf_mul_eq hc (hyn i),sum_incident_eq_localEdgeDegree] at hb
  omega

end Budget
#print axioms matched_adjugate_full_support
#print axioms primitive_kernels_and_degree_budget


section PositiveLeft
variable {V : Type*} [DecidableEq V]

/-- For every used edge, the full-support left vector has positive degree in
    that edge. Differentiation takes place in the original polynomial ring. -/
theorem positive_left_degree_of_incident
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (l : S → MvPolynomial (Finset V) ℚ) (hln : ∀ f, l f ≠ 0)
    (hl : Matrix.mulVec (fun g f : S => jacobian faceEdges f.1 (m g)) l = 0)
    (e : Finset V) (he : e ∈ neighbors faceEdges S) :
      0 < Finset.univ.sup (fun f : S => degreeOf e (l f)) := by
  classical
  by_contra! hz
  have hzero (f : S) : degreeOf e (l f) = 0 := by
    exact Nat.eq_zero_of_le_zero ((Finset.le_sup (Finset.mem_univ f)).trans hz)
  have hp (f : S) : pderiv e (l f) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) (hzero f))
  let I := {f : S // e ∈ faceEdges f.1}
  letI : Fintype I := Fintype.ofFinite I
  have hli := selected_coefficient_rows_of_minimal S m htri hi hm hd hmin e
  change LinearIndependent (MvPolynomial (Finset V) ℚ)
    (fun f : I => fun g : S => pderiv e (entry (faceEdges f.1.1) (m g))) at hli
  have hder (g : S) : (∑ f : S, l f * pderiv e (entry (faceEdges f.1) (m g))) = 0 := by
    have h0 : (∑ f : S, entry (faceEdges f.1) (m g) * l f) = 0 :=
      congrArg (fun u : S → MvPolynomial (Finset V) ℚ => u g) hl
    have hd0 := congrArg (pderiv (R := ℚ) e) h0
    simpa only [map_sum, pderiv_mul, hp, mul_zero, zero_mul, add_zero, zero_add, map_zero, mul_comm] using hd0
  have hlin : (∑ f : I, (l f.1) •
      (fun g : S => pderiv e (entry (faceEdges f.1.1) (m g)))) = 0 := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun f : S => e ∈ faceEdges f.1))
      (fun f => by simp) (fun f : S => l f * pderiv e (entry (faceEdges f.1) (m g)))]
    rw [Finset.sum_filter]
    convert hder g using 1
    apply Finset.sum_congr rfl
    intro f _
    by_cases hh : e ∈ faceEdges f.1
    · simp [hh]
    · simp [hh,derivative_entry]
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
  let a : I := ⟨⟨f,hf⟩,hef⟩
  exact hln a.1 ((linearIndependent_iff'.mp hli) Finset.univ
    (fun z : I => l z.1) hlin a (Finset.mem_univ a))

end PositiveLeft
#print axioms positive_left_degree_of_incident


section DegreeTwo
variable {V : Type*} [DecidableEq V]

theorem second_pderiv_zero_of_degree_le_one (e : Finset V) (p : MvPolynomial (Finset V) ℚ)
    (hp : degreeOf e p ≤ 1) :
    pderiv e (pderiv e p) = 0 := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_pderiv, coeff_pderiv]
  have hc : p.coeff (d + Finsupp.single e 1 + Finsupp.single e 1) = 0 := by
    by_contra h
    have hmem := MvPolynomial.mem_support_iff.mpr h
    have hh := (monomial_le_degreeOf e hmem).trans hp
    simp at hh
  simp [hc]

theorem second_pderiv_entry (e j : Finset V) (t : Finset (Finset V)) :
    pderiv e (pderiv e (entry t j)) = 0 := by
  apply second_pderiv_zero_of_degree_le_one
  exact (degreeOf_entry_le t e j).trans (by split <;> omega)

/-- An identically zero coefficient response forces every weight on an
    edge-incident row to vanish in the minimal selected square. -/
theorem active_coefficient_combination_zero
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (e : Finset V) (u : S → MvPolynomial (Finset V) ℚ)
    (h : ∀ g : S, (∑ f : S, u f * pderiv e (entry (faceEdges f.1) (m g))) = 0)
    (f : S) (hf : e ∈ faceEdges f.1) : u f = 0 := by
  classical
  let I := {f : S // e ∈ faceEdges f.1}
  letI : Fintype I := Fintype.ofFinite I
  have hli := selected_coefficient_rows_of_minimal S m htri hi hm hd hmin e
  change LinearIndependent (MvPolynomial (Finset V) ℚ)
    (fun f : I => fun g : S => pderiv e (entry (faceEdges f.1.1) (m g))) at hli
  have hlin : (∑ f : I, u f.1 •
      (fun g : S => pderiv e (entry (faceEdges f.1.1) (m g)))) = 0 := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun f : S => e ∈ faceEdges f.1))
      (fun f => by simp) (fun f : S => u f * pderiv e (entry (faceEdges f.1) (m g)))]
    rw [Finset.sum_filter]
    convert h g using 1
    apply Finset.sum_congr rfl
    intro r _
    by_cases hh : e ∈ faceEdges r.1
    · simp [hh]
    · simp [hh,derivative_entry]
  let a : I := ⟨f,hf⟩
  exact (linearIndependent_iff'.mp hli) Finset.univ
    (fun z : I => u z.1) hlin a (Finset.mem_univ a)

/-- The two-row column identity: a selected actual edge with exactly two
    incident real faces forces left degree at least two. -/
theorem selected_degree_two_forces_left_degree_two
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (l : S → MvPolynomial (Finset V) ℚ) (hln : ∀ f, l f ≠ 0)
    (hl : Matrix.mulVec (fun g f : S => jacobian faceEdges f.1 (m g)) l = 0)
    (e : Finset V) (j a b : S) (hj : m j = e) (hab : a ≠ b)
    (he : ∀ f : S, e ∈ faceEdges f.1 ↔ f = a ∨ f = b) :
      2 ≤ Finset.univ.sup (fun f : S => degreeOf e (l f)) := by
  classical
  by_contra! hdeg
  have hdeg' : Finset.univ.sup (fun f : S => degreeOf e (l f)) ≤ 1 := by omega
  have hl1 (f : S) : degreeOf e (l f) ≤ 1 :=
    (Finset.le_sup (Finset.mem_univ f)).trans hdeg'
  have h0 (g : S) : (∑ f : S, entry (faceEdges f.1) (m g) * l f) = 0 :=
    congrArg (fun u : S → MvPolynomial (Finset V) ℚ => u g) hl
  have hder (g : S) :
      (∑ f : S, pderiv e (l f) * pderiv e (entry (faceEdges f.1) (m g))) = 0 := by
    have hd0 := congrArg (fun p : MvPolynomial (Finset V) ℚ => pderiv e (pderiv e p)) (h0 g)
    simp only [map_sum, pderiv_mul, map_add, second_pderiv_entry,
      second_pderiv_zero_of_degree_le_one e _ (hl1 _), zero_mul, mul_zero, zero_add,
      add_zero, map_zero] at hd0
    have ht : (2 : MvPolynomial (Finset V) ℚ) * (∑ f : S,
        pderiv e (l f) * pderiv e (entry (faceEdges f.1) (m g))) = 0 := by
      rw [Finset.mul_sum]
      convert hd0 using 1
      apply Finset.sum_congr rfl
      intro f _
      ring
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  have ha : e ∈ faceEdges a.1 := (he _).mpr (Or.inl rfl)
  have hb : e ∈ faceEdges b.1 := (he _).mpr (Or.inr rfl)
  have hla := active_coefficient_combination_zero S m htri hi hm hd hmin e
    (fun f => pderiv e (l f)) hder a ha
  have hlb := active_coefficient_combination_zero S m htri hi hm hd hmin e
    (fun f => pderiv e (l f)) hder b hb
  have hpair : entry (faceEdges a.1) e * l a + entry (faceEdges b.1) e * l b = 0 := by
    have H : (∑ f ∈ ({a,b} : Finset S), entry (faceEdges f.1) e * l f) =
        entry (faceEdges a.1) e * l a + entry (faceEdges b.1) e * l b :=
      Finset.sum_pair hab
    rw [← H, ← hj]
    calc
      _ = ∑ f : S, entry (faceEdges f.1) (m j) * l f :=
        Finset.sum_subset (Finset.subset_univ _) (by
          intro f _ hn
          have hf : e ∉ faceEdges f.1 := fun h => hn (by simpa using (he f).mp h)
          simp [entry,hj,hf])
      _ = 0 := h0 j
  have hpair' := congrArg (pderiv (R := ℚ) e) hpair
  simp only [map_add,pderiv_mul,map_zero,hla,hlb,mul_zero,add_zero] at hpair'
  rw [derivative_entry,derivative_entry] at hpair'
  have hsum : l a + l b = 0 := by
    simp [ha,hb] at hpair'
    linear_combination -hpair'
  have hbound : l b = - l a := by linear_combination hsum
  rw [hbound] at hpair
  have hprod : l a * (entry (faceEdges a.1) e - entry (faceEdges b.1) e) = 0 := by
    linear_combination hpair
  have hentry := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (hln a))
  have ⟨w, hw, hwne⟩ : ∃ w ∈ faceEdges a.1, w ≠ e := by
    by_contra! hn
    have hsub : faceEdges a.1 ⊆ {e} := fun w hw => Finset.mem_singleton.mpr (hn w hw)
    have h := Finset.card_le_card hsub
    rw [faceEdges_card (htri _ a.2), Finset.card_singleton] at h
    omega
  have hbnot : w ∉ faceEdges b.1 := by
    intro h
    have htne : a.1 ≠ b.1 := fun heq => hab (Subtype.ext heq)
    exact hwne ((common_edges_at_most_one (htri _ a.2) (htri _ b.2)
      htne ha hb hw h).symm)
  have heq := congrArg (pderiv (R := ℚ) w) hentry
  rw [derivative_entry,derivative_entry] at heq
  simp [hw,ha,hwne.symm,hbnot] at heq

end DegreeTwo
#print axioms second_pderiv_zero_of_degree_le_one
#print axioms active_coefficient_combination_zero
#print axioms selected_degree_two_forces_left_degree_two


section StaticRight
variable {V : Type*} [DecidableEq V]

theorem degree_two_right_static
    (S : Finset (Finset V)) (e : Finset V)
    (y l : S → MvPolynomial (Finset V) ℚ) (hdeg : localEdgeDegree faceEdges S e = 2)
    (hleft : 2 ≤ Finset.univ.sup (fun f : S => degreeOf e (l f)))
    (hbudget : Finset.univ.sup (fun f : S => degreeOf e (l f)) +
      Finset.univ.sup (fun f : S => degreeOf e (y f)) ≤ localEdgeDegree faceEdges S e) :
    ∀ f : S, degreeOf e (y f) = 0 ∧ pderiv e (y f) = 0 := by
  classical
  intro f
  have hs : Finset.univ.sup (fun f : S => degreeOf e (y f)) = 0 := by omega
  have hf : degreeOf e (y f) ≤ Finset.univ.sup (fun g : S => degreeOf e (y g)) :=
    Finset.le_sup (f := fun g : S => degreeOf e (y g)) (Finset.mem_univ f)
  have hz : degreeOf e (y f) = 0 := by omega
  exact ⟨hz,pderiv_eq_zero_of_notMem_vars
    (fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) hz)⟩

end StaticRight
#print axioms degree_two_right_static


section Integrated
variable {V : Type*} [DecidableEq V]

/-- The degree-two selected-edge reduction in the form used in later modules:
    a size-two incidence filter supplies the two distinct left equations. -/
theorem stationary_right_of_selected_degree_two
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y l : S → MvPolynomial (Finset V) ℚ) (hln : ∀ f, l f ≠ 0)
    (hl : Matrix.mulVec (fun g f : S => jacobian faceEdges f.1 (m g)) l = 0)
    (e : Finset V) (j : S) (hj : m j = e)
    (hdeg : localEdgeDegree faceEdges S e = 2)
    (hbudget : Finset.univ.sup (fun f : S => degreeOf e (l f)) +
      Finset.univ.sup (fun f : S => degreeOf e (y f)) ≤ localEdgeDegree faceEdges S e) :
    ∀ f : S, degreeOf e (y f) = 0 ∧ pderiv e (y f) = 0 := by
  classical
  let D := S.filter fun f => e ∈ faceEdges f
  have hD : D.card = 2 := hdeg
  obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp hD
  have ha : a ∈ D := by rw [heq]; simp
  have hb : b ∈ D := by rw [heq]; simp
  let a' : S := ⟨a,(Finset.mem_filter.mp ha).1⟩
  let b' : S := ⟨b,(Finset.mem_filter.mp hb).1⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have H (f : S) : e ∈ faceEdges f.1 ↔ f = a' ∨ f = b' := by
    have hx : e ∈ faceEdges f.1 ↔ f.1 ∈ D :=
      ⟨fun h => Finset.mem_filter.mpr ⟨f.2,h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    rw [hx,heq,Finset.mem_insert,Finset.mem_singleton]
    exact or_congr
      ⟨fun h => Subtype.ext h, fun h => congrArg (fun z : ↥S => z.1) h⟩
      ⟨fun h => Subtype.ext h, fun h => congrArg (fun z : ↥S => z.1) h⟩
  exact degree_two_right_static S e y l hdeg
    (selected_degree_two_forces_left_degree_two S m htri hi hm hd hmin l hln hl e j a' b'
      hj hab' H) hbudget

/-- Differentiating any stationary right kernel coordinate yields the explicit
    coefficient equation in each original row. -/
theorem stationary_right_face_response {I E : Type*} [Fintype I] [DecidableEq E]
    (T : I → Finset E) (m : I → E) (y : I → MvPolynomial E ℚ)
    (hy : Matrix.mulVec (fun f g : I => jacobian T f (m g)) y = 0)
    (e : E) (hs : ∀ g, pderiv e (y g) = 0) (f : I) :
    (∑ g, pderiv e (entry (T f) (m g)) * y g) = 0 := by
  have hz : (∑ g, entry (T f) (m g) * y g) = 0 :=
    congrArg (fun w : I → MvPolynomial E ℚ => w f) hy
  have h := congrArg (pderiv (R := ℚ) e) hz
  simpa only [map_sum, pderiv_mul,hs,zero_mul,mul_zero,zero_add,add_zero,map_zero,mul_comm] using h

end Integrated
#print axioms stationary_right_of_selected_degree_two
#print axioms stationary_right_face_response

end StrictHeronHall

