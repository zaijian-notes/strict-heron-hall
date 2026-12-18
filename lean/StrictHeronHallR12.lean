import StrictHeronHallR11
import Mathlib.LinearAlgebra.Determinant
open scoped BigOperators
namespace StrictHeronHall
section Boundary
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)

noncomputable def selectedRowLabels (f : S) : Finset S := by
  classical
  exact Finset.univ.filter (fun a : S => m a ∈ faceEdges f.val)

theorem mem_selectedRowLabels (f a : S) :
    a ∈ selectedRowLabels m f ↔ m a ∈ faceEdges f.val := by
  classical
  simp [selectedRowLabels]

theorem selectedRowLabels_image (f : S) :
    (selectedRowLabels m f).image m = faceEdges f.val ∩ chosenEdges m := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_inter.mpr ⟨(mem_selectedRowLabels m f a).mp ha,chosen_mem m a⟩
  · intro h
    obtain ⟨ha,hq⟩ := Finset.mem_inter.mp h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨a,(mem_selectedRowLabels m f a).mpr ha,rfl⟩

include C in
theorem selectedRowLabels_card_three (f : S) (hf : ¬ twoColumnRow m f) :
    (selectedRowLabels m f).card = 3 := by
  have h := row_selected_card_add_indicator m y C f
  rw [← selectedRowLabels_image m f,Finset.card_image_of_injective _ C.inj] at h
  simpa [hf] using h

/-- A position is a face paired with one of its selected edge labels.
    Repeated physical edges in different faces remain distinct positions. -/
noncomputable def blockBoundaryPositions (r : S) : Finset (Sigma (fun _ : S => S)) :=
  (tripleBlock m y r).sigma (fun f => selectedRowLabels m f \ tripleBlockEdges m y r)

theorem mem_blockBoundaryPositions (r f a : S) :
    (⟨f,a⟩ : Sigma (fun _ : S => S)) ∈ blockBoundaryPositions m y r ↔
      f ∈ tripleBlock m y r ∧ m a ∈ faceEdges f.val ∧ a ∉ tripleBlockEdges m y r := by
  simp only [blockBoundaryPositions,Finset.mem_sigma,Finset.mem_sdiff,mem_selectedRowLabels]

theorem clean_block_has_no_two_column (r : S) (hr : (twoRowsIn m (tripleBlock m y r)).card = 0)
    (f : S) (hf : f ∈ tripleBlock m y r) : ¬ twoColumnRow m f := by
  intro h
  have hz := Finset.card_pos.mpr ⟨f,(mem_twoRowsIn m _ _).mpr ⟨hf,h⟩⟩
  omega

private theorem clean_block_card (r : S)
    (hclean : (twoRowsIn m (tripleBlock m y r)).card = 0) :
    ∀ f ∈ tripleBlock m y r, ¬ twoColumnRow m f :=
  fun f hf => clean_block_has_no_two_column m y r hclean f hf

include C in
theorem clean_saturated_boundary_card (r : S) (hsat : SaturatedBlock m y r)
    (hclean : (twoRowsIn m (tripleBlock m y r)).card = 0) :
    (blockBoundaryPositions m y r).card = 3 := by
  classical
  let B := tripleBlock m y r
  let E := tripleBlockEdges m y r
  have h1 (f : S) (hf : f ∈ B) : (selectedRowLabels m f).card = 3 :=
    selectedRowLabels_card_three m y C f (clean_block_card m y r hclean f hf)
  have hi (a : S) (ha : a ∈ E) :
      (B.filter (fun f => a ∈ selectedRowLabels m f)).card = 3 := by
    have ht := interior_block_label_incidence m y ha
    change (B.filter (fun f => m a ∈ faceEdges f.val)).card = 3 at ht
    have he : B.filter (fun f => a ∈ selectedRowLabels m f) =
        B.filter (fun f => m a ∈ faceEdges f.val) := by
      ext f; simp [mem_selectedRowLabels]
    rwa [he]
  have hinter : (∑ f ∈ B, (selectedRowLabels m f ∩ E).card) = 3 * E.card := by
    have g (f : S) : (selectedRowLabels m f ∩ E).card =
        ∑ a ∈ E, (if a ∈ selectedRowLabels m f then 1 else 0 : ℕ) := by
      rw [Finset.sum_boole]
      change (selectedRowLabels m f ∩ E).card = (E.filter (fun a => a ∈ selectedRowLabels m f)).card
      congr 1
      ext a
      simp [and_comm]
    simp only [g]
    rw [Finset.sum_comm]
    calc
      _ = ∑ a ∈ E, 3 := Finset.sum_congr rfl (fun a ha => by
        rw [Finset.sum_boole]
        exact hi a ha)
      _ = _ := by simp [Nat.mul_comm]
  have ht : (∑ f ∈ B, (selectedRowLabels m f ∩ E).card) +
      (∑ f ∈ B, (selectedRowLabels m f \ E).card) = 3 * B.card := by
    rw [← Finset.sum_add_distrib]
    simp only [Finset.card_inter_add_card_sdiff]
    calc
      _ = ∑ f ∈ B, 3 := Finset.sum_congr rfl h1
      _ = _ := by simp [Nat.mul_comm]
  have heq : B.card = E.card + 1 := hsat.2
  change (B.sigma (fun f => selectedRowLabels m f \ E)).card = 3
  rw [Finset.card_sigma]
  omega

noncomputable def boundaryLabels (r : S) : Finset S :=
  (blockBoundaryPositions m y r).image Sigma.snd

theorem mem_boundaryLabels (r a : S) :
    a ∈ boundaryLabels m y r ↔
      ∃ f ∈ tripleBlock m y r, m a ∈ faceEdges f.val ∧ a ∉ tripleBlockEdges m y r := by
  classical
  constructor
  · intro h
    obtain ⟨⟨f,b⟩,hb,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hf,ha,hn⟩ := (mem_blockBoundaryPositions m y r f b).mp hb
    exact ⟨f,hf,ha,hn⟩
  · rintro ⟨f,hf,ha,hn⟩
    exact Finset.mem_image.mpr ⟨⟨f,a⟩,(mem_blockBoundaryPositions m y r f a).mpr ⟨hf,ha,hn⟩,rfl⟩

include C in
theorem saturated_boundary_at_least_two_labels (r b : S)
    (hb : StaticSelected m y b) (hn : (tripleBlockEdges m y r).Nonempty)
    (hsat : SaturatedBlock m y r) : 2 ≤ (boundaryLabels m y r).card := by
  classical
  let I := tripleBlockEdges m y r
  let E := boundaryLabels m y r
  let B := tripleBlock m y r
  have heq : blockSelectedNeighbors m B = (I ∪ E).image m := by
    ext q
    rw [mem_blockSelectedNeighbors]
    constructor
    · rintro ⟨hch,f,hf,hq⟩
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hch
      refine Finset.mem_image.mpr ⟨a,?_,rfl⟩
      by_cases ha : a ∈ I
      · exact Finset.mem_union.mpr (Or.inl ha)
      · exact Finset.mem_union.mpr (Or.inr ((mem_boundaryLabels m y r a).mpr ⟨f,hf,hq,ha⟩))
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      refine ⟨chosen_mem m a,?_⟩
      rcases Finset.mem_union.mp ha with hi | he
      · exact ((mem_tripleBlockEdges m y a r).mp hi).2
      · obtain ⟨f,hf,haf,_⟩ := (mem_boundaryLabels m y r a).mp he
        exact ⟨f,hf,haf⟩
  have hd : Disjoint I E := by
    rw [Finset.disjoint_left]
    intro a hI hE
    obtain ⟨_,_,_,hn⟩ := (mem_boundaryLabels m y r a).mp hE
    exact hn hI
  have hn' : B.card < (blockSelectedNeighbors m B).card :=
    blockSelectedNeighbors_strict m y C B ⟨r,root_mem_tripleBlock m y r⟩
      (nontrivial_tripleBlock_proper m y C r b hb hn)
  rw [heq,Finset.card_image_of_injective _ C.inj,Finset.card_union_of_disjoint hd] at hn'
  have hs_card : B.card = I.card + 1 := hsat.2
  change 2 ≤ E.card
  omega

include C in
theorem boundary_positions_active_and_not_internal_triple
    (r : S) (hr : r ∈ allTripleRoots m y) {f a : S}
    (h : (⟨f,a⟩ : Sigma (fun _ : S => S)) ∈ blockBoundaryPositions m y r) :
    ¬ StaticSelected m y a ∧ ¬ IsolatedTripleEdge m y a := by
  obtain ⟨hf,ha,hn⟩ := (mem_blockBoundaryPositions m y r f a).mp h
  have hcov : f ∈ (allTripleRoots m y).biUnion (tripleBlock m y) :=
    Finset.mem_biUnion.mpr ⟨r,hr,hf⟩
  exact ⟨fun hs => triple_covered_face_not_static m y C hcov ⟨a,ha,hs⟩,
    fun hi => hn ((mem_tripleBlockEdges m y a r).mpr ⟨hi,f,hf,ha⟩)⟩


private theorem singleton_label_of_three_positions {I J : Type*} [DecidableEq I] [DecidableEq J]
    (P : Finset I) (lab : I → J) (hp : P.card = 3) (hl : 2 ≤ (P.image lab).card) :
    ∃ a ∈ P, ∀ b ∈ P, lab b = lab a → b = a := by
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp hp
  subst P
  by_cases h₁ : lab x = lab y
  · have h₂ : lab z ≠ lab x := by
      intro h
      simp [h₁, h.trans h₁] at hl
    refine ⟨z,by simp,?_⟩
    intro b hb h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact False.elim (h₂ h.symm)
    · exact False.elim (h₂ (h₁.trans h).symm)
    · rfl
  · by_cases h₂ : lab x = lab z
    · refine ⟨y,by simp,?_⟩
      intro b hb h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact False.elim (h₁ h)
      · rfl
      · exact False.elim (h₁ (h₂.trans h))
    · refine ⟨x,by simp,?_⟩
      intro b hb h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rfl
      · exact False.elim (h₁ h.symm)
      · exact False.elim (h₂ h.symm)

include C in
theorem clean_saturated_has_unique_boundary_face
    (r b : S) (hb : StaticSelected m y b)
    (hn : (tripleBlockEdges m y r).Nonempty)
    (hsat : SaturatedBlock m y r) (hc : (twoRowsIn m (tripleBlock m y r)).card = 0) :
    ∃ f ∈ tripleBlock m y r, ∃ a : S, m a ∈ faceEdges f.val ∧
      a ∉ tripleBlockEdges m y r ∧
      ∀ g ∈ tripleBlock m y r, m a ∈ faceEdges g.val → g = f := by
  classical
  obtain ⟨⟨f,a⟩,hf,huniq⟩ := singleton_label_of_three_positions (blockBoundaryPositions m y r)
    Sigma.snd (clean_saturated_boundary_card m y C r hsat hc)
    (saturated_boundary_at_least_two_labels m y C r b hb hn hsat)
  obtain ⟨hf,ha,he⟩ := (mem_blockBoundaryPositions m y r f a).mp hf
  refine ⟨f,hf,a,ha,he,?_⟩
  intro g hg hag
  exact congrArg Sigma.fst
    (huniq ⟨g,a⟩ ((mem_blockBoundaryPositions m y r g a).mpr ⟨hg,hag,he⟩) rfl)

#print axioms clean_saturated_has_unique_boundary_face

#print axioms clean_saturated_boundary_card
#print axioms saturated_boundary_at_least_two_labels
#print axioms boundary_positions_active_and_not_internal_triple
end Boundary

section QuadraticWitness
open MvPolynomial
variable {E : Type*} [DecidableEq E]

private theorem second_derivative_mul_atom (q x : E) (p : HP E)
    (hp : pderiv q (pderiv q p) = 0) :
    pderiv q (pderiv q (p * X x)) =
      if q = x then 2 * pderiv q p else 0 := by
  classical
  by_cases h : q = x
  · subst x
    simp [hp]; ring
  · have hh := pderiv_X_of_ne (R := ℚ) (Ne.symm h)
    simp [hh,hp,h]

/-- A genuinely unique position carrying q exposes its quadratic coefficient.
    No conclusion is drawn from the formal support of an uncombined sum. -/
theorem unique_position_quadratic_nonzero {I : Type*} (P : Finset I)
    (label : I → E) (c : I → HP E) (i : I) (hi : i ∈ P)
    (hu : ∀ j ∈ P, label j = label i → j = i)
    (hc : ∀ j ∈ P, pderiv (label i) (pderiv (label i) (c j)) = 0)
    (hne : pderiv (label i) (c i) ≠ 0) :
    (∑ j ∈ P, c j * X (label j)) ≠ 0 := by
  classical
  intro hz
  have h := congrArg (fun z => pderiv (label i) (pderiv (label i) z)) hz
  simp only [map_sum,map_zero] at h
  rw [Finset.sum_congr rfl (fun j hj => second_derivative_mul_atom _ _ _ (hc j hj))] at h
  rw [Finset.sum_eq_single i] at h
  · simp only [ite_true] at h
    exact (mul_ne_zero (by norm_num) hne) h
  · intro j hj hjne
    have hh : label i ≠ label j := fun he => hjne (hu j hj he.symm)
    rw [ite_eq_right hh]
  · exact fun h => False.elim (h hi)

#print axioms unique_position_quadratic_nonzero
end QuadraticWitness

section Ordinary
open MvPolynomial
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)

theorem pairComponent_signed_cross_ratio {a b : S}
    (h : pairComponent m y a = pairComponent m y b) :
    ∃ eps : ℚ, (eps = 1 ∨ eps = -1) ∧
      X (m a) * y b = MvPolynomial.C eps * (X (m b) * y a) := by
  have h' := static_pair_sign_propagates (fun g => X (m g)) y (RealPair m y)
    (fun a => X_ne_zero (m a)) (pairComponent_path m y h)
  rcases h' with hp | hn
  · exact ⟨1,Or.inl rfl,by simpa using hp⟩
  · exact ⟨-1,Or.inr rfl,by simpa using hn⟩

include C in
/-- An ordinary retained face cannot have all its physical edges in one
    pairing component. The proof uses an actual surviving quadratic term. -/
theorem ordinary_row_not_one_pairComponent (T : Finset S)
    (f : ↥(ordinaryRetained m y T)) (q : PairComponent m y) :
    ¬ ∀ a ∈ selectedRowLabels m f.val, pairComponent m y a = q := by
  classical
  intro h
  let a : S := f.val
  let B := selectedRowLabels m f.val
  have ha : a ∈ B := (mem_selectedRowLabels m f.val a).mpr (C.matched f.val)
  have sel (g : S) (hg : g ∈ B) :
      ∃ eps : ℚ, (eps = 1 ∨ eps = -1) ∧
        X (m a) * y g = MvPolynomial.C eps * (X (m g) * y a) :=
    pairComponent_signed_cross_ratio m y ((h a ha).trans (h g hg).symm)
  let eps (g : S) : ℚ :=
    if g = a then 1 else if hg : g ∈ B then Classical.choose (sel g hg) else 0
  have ea : eps a = 1 := by simp [eps]
  have cross (g : S) (hg : g ∈ B) :
      X (m a) * y g = MvPolynomial.C (eps g) * (X (m g) * y a) := by
    by_cases he : g = a
    · subst g
      simp [ea]
    · simpa only [eps,ite_eq_right he,dite_eq_left hg] using (Classical.choose_spec (sel g hg)).2
  let p (g : S) := MvPolynomial.C (eps g) * HeronM m f.val g
  have hrow : ∑ g ∈ B, HeronM m f.val g * y g = 0 := by
    have hs : (∑ g ∈ B, HeronM m f.val g * y g) = ∑ g : S, HeronM m f.val g * y g :=
      Finset.sum_subset (Finset.subset_univ _) (fun g _ hg => by
        have he : m g ∉ faceEdges f.val.val := fun h' => hg ((mem_selectedRowLabels m f.val g).mpr h')
        simp [HeronM,jacobian,entry,he])
    exact hs.trans (congrFun C.motion f.val)
  have hp : (∑ g ∈ B, p g * X (m g)) * y a = 0 := by
    rw [Finset.sum_mul,← mul_zero (X (m a) : HP (Finset V)),← hrow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    unfold p
    linear_combination -HeronM m f.val g * cross g hg
  have hp0 := (mul_eq_zero.mp hp).resolve_right (C.nonzero a)
  apply unique_position_quadratic_nonzero B m p a ha (fun g _ h => C.inj h) ?_ ?_ hp0
  · intro g _
    simp [p,HeronM,jacobian,second_pderiv_entry]
  · simp [p,HeronM,jacobian,ea,derivative_entry,C.matched f.val,a]

#print axioms ordinary_row_not_one_pairComponent
end Ordinary

section Cofactor
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

include C in
/-- Internal columns keep their independence after deleting any one row of
    the block, because every column is in its full-support zero-sum plane. -/
theorem block_internal_columns_independent_delete (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hn : ∀ f, l f ≠ 0) (r b f : S) (hb : StaticSelected m y b) :
    LinearIndependent K (fun a : ↥(tripleBlockEdges m y r) =>
      fun g : ↥((tripleBlock m y r).erase f) => actualColumn m A a.val g.val) := by
  classical
  let T := tripleBlockEdges m y r
  let B := tripleBlock m y r
  have hnot : b ∉ T := fun he => ((mem_tripleBlockEdges m y b r).mp he).1.1 hb
  have hI := proper_selected_columns_independent m y C A hA T b hnot
  apply linearIndependent_iff'.mpr
  intro t c hc a ha
  let u : S → K := ∑ a ∈ t, c a • actualColumn m A a.val
  have hw : stressForm A l u = 0 := by
    simp only [u,map_sum,map_smul,stress_zero_on_actual_column m A l hl,smul_zero,
      Finset.sum_const_zero]
  have hzero : ∀ g : S, g ≠ f → u g = 0 := by
    intro g hg
    by_cases hB : g ∈ B
    · simpa only [u,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using
        congrFun hc ⟨g,Finset.mem_erase.mpr ⟨hg,hB⟩⟩
    · have ho (a : ↥T) : m a.val ∉ faceEdges g.val :=
        fun h => hB (tripleBlockEdges_all_faces m y a.property h)
      simp [u,Finset.sum_apply,actualColumn,HeronM,jacobian,entry,ho]
  have hz := stress_support_recovers_deleted_coordinate A l f
    (fun h => hn f (hA (h.trans A.map_zero.symm))) u hw hzero
  exact (linearIndependent_iff'.mp hI) t c hz a ha

noncomputable def blockSquareDelete (r f : S)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r)) :
    Matrix ↥((tripleBlock m y r).erase f) ↥((tripleBlock m y r).erase f) (HP (Finset V)) :=
  fun g a => HeronM m g.val (eq a).val

include C in
theorem blockSquareDelete_det_ne_zero (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hn : ∀ f, l f ≠ 0) (r b f : S) (hb : StaticSelected m y b)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r)) :
    (blockSquareDelete m y r f eq).det ≠ 0 := by
  classical
  let B := (blockSquareDelete m y r f eq).map A
  have hI : LinearIndependent K B.col :=
    (block_internal_columns_independent_delete m y C A hA l hl hn r b f hb).comp eq eq.injective
  have hker : B.mulVecLin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff.mpr hI
  intro h
  have hd := congrArg A h
  rw [RingHom.map_det, A.map_zero] at hd
  have hdet : B.mulVecLin.det = 0 := Matrix.det_mulVecLin B |>.trans hd
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet) hker

/-- The square deletion exists without any change to the shared variables. -/
noncomputable def saturatedBlockDeletionEquiv (r f : S)
    (hf : f ∈ tripleBlock m y r) (hs : SaturatedBlock m y r) :
    ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r) := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_coe,Fintype.card_coe,Finset.card_erase_of_mem hf]
  have hs_card : (tripleBlock m y r).card = _ := hs.2
  omega

#print axioms block_internal_columns_independent_delete
#print axioms blockSquareDelete_det_ne_zero
end Cofactor

section LocalStress
open MvPolynomial
variable {E I : Type*} [DecidableEq E] [DecidableEq I] [Fintype I]

theorem partial_det_zero_of_stationary_entries (q : E) (M : Matrix I I (HP E))
    (h : ∀ i j, pderiv q (M i j) = 0) : pderiv q M.det = 0 := by
  have hh := degreeOf_det_le_row_bounds q M (fun _ => 0)
    (fun i j => (degreeOf_zero_of_pderiv_zero q _ (h i j)).le)
  simp only [Finset.sum_const_zero] at hh
  exact pderiv_eq_zero_of_notMem_vars
    (fun hn => mem_vars_iff_degreeOf_ne_zero.mp hn (Nat.eq_zero_of_le_zero hh))

theorem partial_adjugate_zero_of_stationary_entries (q : E) (M : Matrix I I (HP E))
    (h : ∀ i j, pderiv q (M i j) = 0) (i j : I) : pderiv q (M.adjugate i j) = 0 := by
  rw [Matrix.adjugate_apply]
  apply partial_det_zero_of_stationary_entries
  intro a b
  rw [Matrix.updateRow_apply]
  by_cases hh : a = j
  · rw [ite_eq_left hh]
    by_cases hb : b = i
    · subst b
      simp
    · simp [Pi.single_eq_of_ne hb]
  · exact (by rw [ite_eq_right hh]; exact h a b)

noncomputable def cofactorStressRest (M : Matrix I I (HP E)) (row : I → HP E) : I → HP E :=
  -(Matrix.vecMul row M.adjugate)

omit [DecidableEq E] in
theorem cofactorStressRest_solves (M : Matrix I I (HP E)) (row : I → HP E) :
    Matrix.vecMul (cofactorStressRest M row) M + M.det • row = 0 := by
  rw [cofactorStressRest,Matrix.neg_vecMul,Matrix.vecMul_vecMul,Matrix.adjugate_mul,
    Matrix.vecMul_smul,Matrix.vecMul_one,neg_add_cancel]

theorem cofactorStressRest_second_partial_zero (q : E) (M : Matrix I I (HP E))
    (row : I → HP E) (h : ∀ i j, pderiv q (M i j) = 0)
    (hr : ∀ i, pderiv q (pderiv q (row i)) = 0) (j : I) :
    pderiv q (pderiv q (cofactorStressRest M row j)) = 0 := by
  simp only [cofactorStressRest,Pi.neg_apply,Matrix.vecMul,dotProduct,map_neg,map_sum]
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  have ha := partial_adjugate_zero_of_stationary_entries q M h i j
  simp [ha,hr i]

#print axioms partial_adjugate_zero_of_stationary_entries
#print axioms cofactorStressRest_solves
#print axioms cofactorStressRest_second_partial_zero
end LocalStress

section ActualCofactor
open MvPolynomial
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))

theorem block_deleted_entries_stationary_at_unique_label (r f a : S)
    (huniq : ∀ g ∈ tripleBlock m y r, m a ∈ faceEdges g.val → g = f)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r))
    (i j : ↥((tripleBlock m y r).erase f)) :
    pderiv (m a) (blockSquareDelete m y r f eq i j) = 0 := by
  have hi := Finset.mem_erase.mp i.property
  have h : m a ∉ faceEdges i.val.val := fun hh => hi.1 (huniq i.val hi.2 hh)
  simp [blockSquareDelete,HeronM,jacobian,derivative_entry,h]

theorem block_deleted_cofactor_stress_partial_controls (r f a : S)
    (huniq : ∀ g ∈ tripleBlock m y r, m a ∈ faceEdges g.val → g = f)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r)) :
    let M := blockSquareDelete m y r f eq
    let row (j : ↥((tripleBlock m y r).erase f)) := HeronM m f (eq j).val
    pderiv (m a) M.det = 0 ∧ ∀ j,
      pderiv (m a) (pderiv (m a) (cofactorStressRest M row j)) = 0 := by
  classical
  intro M row
  have hM := block_deleted_entries_stationary_at_unique_label m y r f a huniq eq
  refine ⟨partial_det_zero_of_stationary_entries _ _ hM,?_⟩
  exact cofactorStressRest_second_partial_zero _ _ _ hM
    (fun j => second_pderiv_entry _ _ _)

#print axioms block_deleted_cofactor_stress_partial_controls
end ActualCofactor

section LocalWeights
open MvPolynomial
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))

/-- Polynomial stress localized to one block. Choosing a deleted row
    makes its own coefficient independent of its unique boundary edge. -/
noncomputable def localCofactorWeight (r f : S)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r))
    (g : S) : HP (Finset V) := by
  classical
  let M := blockSquareDelete m y r f eq
  let row (j : ↥((tripleBlock m y r).erase f)) := HeronM m f (eq j).val
  exact if g = f then M.det
    else if h : g ∈ (tripleBlock m y r).erase f then cofactorStressRest M row ⟨g,h⟩ else 0

theorem localCofactorWeight_at_deleted (r f : S)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r)) :
    localCofactorWeight m y r f eq f = (blockSquareDelete m y r f eq).det := by
  simp [localCofactorWeight]

theorem localCofactorWeight_at_remaining (r f : S)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r))
    (g : ↥((tripleBlock m y r).erase f)) :
    localCofactorWeight m y r f eq g.val =
      cofactorStressRest (blockSquareDelete m y r f eq)
        (fun j => HeronM m f (eq j).val) g := by
  simp [localCofactorWeight,(Finset.mem_erase.mp g.property).1,g.property]

theorem localCofactorWeight_annihilates_internal (r f : S)
    (hf : f ∈ tripleBlock m y r)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r))
    (a : S) (ha : a ∈ tripleBlockEdges m y r) :
    (∑ g ∈ tripleBlock m y r, localCofactorWeight m y r f eq g * HeronM m g a) = 0 := by
  classical
  let B := tripleBlock m y r
  let M := blockSquareDelete m y r f eq
  let rr (j : ↥(B.erase f)) := HeronM m f (eq j).val
  let j := eq.symm ⟨a,ha⟩
  have hj : (eq j).val = a := congrArg Subtype.val (eq.apply_symm_apply ⟨a,ha⟩)
  have h := congrFun (cofactorStressRest_solves M rr) j
  change (∑ g : ↥(B.erase f), cofactorStressRest M rr g * HeronM m g.val (eq j).val) +
    M.det * HeronM m f (eq j).val = 0 at h
  rw [hj] at h
  have hsum : (∑ g : ↥(B.erase f), cofactorStressRest M rr g * HeronM m g.val a) =
      ∑ g ∈ B.erase f, localCofactorWeight m y r f eq g * HeronM m g a := by
    rw [← Finset.sum_attach (B.erase f) (fun g => localCofactorWeight m y r f eq g * HeronM m g a)]
    apply Finset.sum_congr rfl
    intro g _
    rw [localCofactorWeight_at_remaining]
  rw [hsum] at h
  rw [← Finset.sum_erase_add B (fun g => localCofactorWeight m y r f eq g * HeronM m g a) hf,
    localCofactorWeight_at_deleted]
  exact h

theorem localCofactorWeight_partial_controls (r f a : S)
    (huniq : ∀ g ∈ tripleBlock m y r, m a ∈ faceEdges g.val → g = f)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r)) :
    pderiv (m a) (localCofactorWeight m y r f eq f) = 0 ∧
      ∀ g ∈ tripleBlock m y r, pderiv (m a)
        (pderiv (m a) (localCofactorWeight m y r f eq g)) = 0 := by
  obtain ⟨hd,hr⟩ := block_deleted_cofactor_stress_partial_controls m y r f a huniq eq
  refine ⟨by rw [localCofactorWeight_at_deleted]; exact hd,?_⟩
  intro g hg
  by_cases he : g = f
  · subst g
    rw [localCofactorWeight_at_deleted,hd,map_zero]
  · let z : ↥((tripleBlock m y r).erase f) := ⟨g,Finset.mem_erase.mpr ⟨he,hg⟩⟩
    change pderiv (m a) (pderiv (m a) (localCofactorWeight m y r f eq z.val)) = 0
    rw [localCofactorWeight_at_remaining]
    exact hr z


variable (C : PairContext m y)
include C in
theorem local_weighted_boundary_zero (r f : S) (hf : f ∈ tripleBlock m y r)
    (eq : ↥((tripleBlock m y r).erase f) ≃ ↥(tripleBlockEdges m y r)) :
    (∑ z ∈ blockBoundaryPositions m y r,
      localCofactorWeight m y r f eq z.fst * HeronM m z.fst z.snd * y z.snd) = 0 := by
  classical
  let B := tripleBlock m y r
  let E := tripleBlockEdges m y r
  let mu := localCofactorWeight m y r f eq
  let v (g a : S) := mu g * HeronM m g a * y a
  have hrow (g : S) : ∑ a : S, v g a = 0 := by
    have hc : (∑ a : S, HeronM m g a * y a) = 0 := congrFun C.motion g
    have hh : (∑ a : S, v g a) = mu g * ∑ a : S, HeronM m g a * y a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    rw [hh,hc,mul_zero]
  have hv (g : S) :
      (∑ a ∈ selectedRowLabels m g \ E, v g a) =
        -(∑ a ∈ E, v g a) := by
    have ht := Finset.sum_sdiff (f := v g) (Finset.subset_univ E)
    rw [hrow g] at ht
    have he : (∑ a ∈ selectedRowLabels m g \ E, v g a) =
        ∑ a ∈ Finset.univ \ E, v g a := by
      apply Finset.sum_subset
      · intro a ha
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp ha).2⟩
      · intro a ha hn
        have hh : m a ∉ faceEdges g.val := fun he =>
          hn (Finset.mem_sdiff.mpr ⟨(mem_selectedRowLabels m g a).mpr he,(Finset.mem_sdiff.mp ha).2⟩)
        simp [v,HeronM,jacobian,entry,hh]
    rw [he]
    linear_combination ht
  change (∑ z ∈ B.sigma (fun g => selectedRowLabels m g \ E), v z.fst z.snd) = 0
  rw [← Finset.sum_sigma']
  simp only [hv,Finset.sum_neg_distrib,neg_eq_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  simp only [v,mu,← Finset.sum_mul]
  change (∑ g ∈ tripleBlock m y r, localCofactorWeight m y r f eq g * HeronM m g a) * y a = 0
  rw [localCofactorWeight_annihilates_internal m y r f hf eq a ha,zero_mul]

include C in
theorem compressed_block_not_one_pairComponent
    {K : Type*} [Field K] (A : HP (Finset V) →+* K) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (r b : S) (hb : StaticSelected m y b)
    (hn : (tripleBlockEdges m y r).Nonempty)
    (hs : SaturatedBlock m y r) (hc : (twoRowsIn m (tripleBlock m y r)).card = 0)
    (q : PairComponent m y) :
    ¬ ∀ z ∈ blockBoundaryPositions m y r, pairComponent m y z.snd = q := by
  classical
  intro hall
  obtain ⟨f,hf,a,ha,he,hu⟩ :=
    clean_saturated_has_unique_boundary_face m y C r b hb hn hs hc
  let B := blockBoundaryPositions m y r
  let i : Sigma (fun _ : S => S) := ⟨f,a⟩
  have hi : i ∈ B := (mem_blockBoundaryPositions m y r f a).mpr ⟨hf,ha,he⟩
  let eq := saturatedBlockDeletionEquiv m y r f hf hs
  let mu := localCofactorWeight m y r f eq
  have hmu : mu f ≠ 0 := by
    change localCofactorWeight m y r f eq f ≠ 0
    rw [localCofactorWeight_at_deleted]
    exact blockSquareDelete_det_ne_zero m y C A hA l hl hln r b f hb eq
  have ⟨hmu1,hmu2⟩ := localCofactorWeight_partial_controls m y r f a hu eq
  have hsel (g : ↥B) : ∃ eps : ℚ, (eps = 1 ∨ eps = -1) ∧
      X (m a) * y g.val.snd = MvPolynomial.C eps * (X (m g.val.snd) * y a) :=
    pairComponent_signed_cross_ratio m y ((hall i hi).trans (hall _ g.property).symm)
  let eps (g : Sigma (fun _ : S => S)) : ℚ :=
    if g = i then 1 else if hg : g ∈ B then Classical.choose (hsel ⟨g,hg⟩) else 0
  have hei : eps i = 1 := by simp [eps]
  have hcross (g : Sigma (fun _ : S => S)) (hg : g ∈ B) :
      X (m a) * y g.snd = MvPolynomial.C (eps g) * (X (m g.snd) * y a) := by
    by_cases h : g = i
    · subst g
      simp [hei,i]
    · simpa only [eps,ite_eq_right h,dite_eq_left hg] using (Classical.choose_spec (hsel ⟨g,hg⟩)).2
  let coeff (g : Sigma (fun _ : S => S)) := MvPolynomial.C (eps g) * (mu g.fst * HeronM m g.fst g.snd)
  have hz : (∑ g ∈ B, coeff g * X (m g.snd)) * y a = 0 := by
    have h := local_weighted_boundary_zero m y C r f hf eq
    change ∑ g ∈ B, mu g.fst * HeronM m g.fst g.snd * y g.snd = 0 at h
    rw [Finset.sum_mul,← mul_zero (X (m a) : HP (Finset V)),← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    unfold coeff
    linear_combination -(mu g.fst * HeronM m g.fst g.snd) * hcross g hg
  have hz0 := (mul_eq_zero.mp hz).resolve_right (C.nonzero a)
  apply unique_position_quadratic_nonzero B (fun z => m z.snd) coeff i hi ?_ ?_ ?_ hz0
  · rintro ⟨g,c⟩ hg h
    have hca : c = a := C.inj h
    subst c
    have ht := (mem_blockBoundaryPositions m y r g a).mp hg
    have hgf := hu g ht.1 ht.2.1
    subst g
    rfl
  · rintro ⟨g,c⟩ hg
    have ht := (mem_blockBoundaryPositions m y r g c).mp hg
    have hJ2 : pderiv (m a) (pderiv (m a) (HeronM m g c)) = 0 :=
      second_pderiv_entry _ _ _
    by_cases hg' : g = f
    · subst g
      have h1 : pderiv (m a) (mu f) = 0 := hmu1
      change pderiv (m a) (pderiv (m a) (MvPolynomial.C (eps ⟨f,c⟩) *
        (mu f * HeronM m f c))) = 0
      simp [h1,hJ2]
    · have hf0 : m a ∉ faceEdges g.val := fun h => hg' (hu g ht.1 h)
      have hJ1 : pderiv (m a) (HeronM m g c) = 0 := by
        simp [HeronM,jacobian,derivative_entry,hf0]
      have h2 : pderiv (m a) (pderiv (m a) (mu g)) = 0 := hmu2 g ht.1
      change pderiv (m a) (pderiv (m a) (MvPolynomial.C (eps ⟨g,c⟩) *
        (mu g * HeronM m g c))) = 0
      simp [hJ1,h2]
  · have h1 : pderiv (m a) (mu f) = 0 := hmu1
    change pderiv (m a) (MvPolynomial.C (eps i) * (mu f * HeronM m f a)) ≠ 0
    simp [hei,h1,HeronM,jacobian,derivative_entry,ha,hmu]

#print axioms local_weighted_boundary_zero
#print axioms compressed_block_not_one_pairComponent

#print axioms localCofactorWeight_annihilates_internal
#print axioms localCofactorWeight_partial_controls
end LocalWeights

end StrictHeronHall
