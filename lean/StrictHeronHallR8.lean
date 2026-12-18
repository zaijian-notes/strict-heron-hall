import StrictHeronHallR7
open scoped BigOperators
open MvPolynomial
namespace StrictHeronHall

section Polynomial
variable {E : Type*}
abbrev HP (E : Type*) := MvPolynomial E ℚ

theorem degreeOf_pderiv_lt_of_ne_zero (q : E) (p : HP E) (h : pderiv q p ≠ 0) :
    degreeOf q (pderiv q p) < degreeOf q p := by
  classical
  have key (a : E →₀ ℕ) (ha : a ∈ (pderiv q p).support) :
      a q + 1 ≤ degreeOf q p := by
    rw [mem_support_iff,coeff_pderiv] at ha
    have hm : a + Finsupp.single q 1 ∈ p.support :=
      mem_support_iff.mpr (fun hz => ha (by rw [hz,zero_mul]))
    simpa using (degreeOf_le_iff.mp (le_refl (degreeOf q p))) _ hm
  have hpos : 0 < degreeOf q p := by
    by_contra! hn
    have hz : pderiv q p = 0 := pderiv_eq_zero_of_notMem_vars
      (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm (by omega))
    exact h hz
  have hb : degreeOf q (pderiv q p) ≤ degreeOf q p - 1 :=
    degreeOf_le_iff.mpr (fun a ha => by have := key a ha; omega)
  omega

theorem degreeOf_zero_of_pderiv_zero (q : E) (p : HP E) (h : pderiv q p = 0) :
    degreeOf q p = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro a ha
  by_contra! hh
  let n := a - Finsupp.single q 1
  have hl : Finsupp.single q 1 ≤ a := Finsupp.single_le_iff.mpr (by omega)
  have hk : n + Finsupp.single q 1 = a := tsub_add_cancel_of_le hl
  have hc := congrArg (fun z : HP E => z.coeff n) h
  change (pderiv q p).coeff n = (0 : HP E).coeff n at hc
  rw [coeff_pderiv,hk] at hc
  have he : p.coeff a * (↑(n q) + 1) = 0 := by simpa using hc
  have hn : (↑(n q) + 1 : ℚ) ≠ 0 := by positivity
  exact (mem_support_iff.mp ha) ((mul_eq_zero.mp he).resolve_right hn)

/-- Distinct affine coefficients with common derivative -1 are relatively
    prime. A common factor divides their nonzero, derivative-zero difference,
    so is itself derivative-zero; differentiating either product gives a unit. -/
theorem isRelPrime_of_equal_unit_partial (q : E) (p r : HP E)
    (hp : pderiv q p = -1) (hr : pderiv q r = -1) (hpr : p ≠ r) :
    IsRelPrime p r := by
  intro g hg hk
  have hdiff : pderiv q (p-r) = 0 := by simp [map_sub,hp,hr]
  have hd : g ∣ p-r := dvd_sub hg hk
  obtain ⟨t,ht⟩ := hd
  have hne : g*t ≠ 0 := ht ▸ sub_ne_zero.mpr hpr
  have hdeg := degreeOf_zero_of_pderiv_zero q (p-r) hdiff
  rw [ht,degreeOf_mul_eq (fun h => hne (by simp [h])) (fun h => hne (by simp [h]))] at hdeg
  have hstatic : pderiv q g = 0 := pderiv_eq_zero_of_notMem_vars
    (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm (by omega))
  obtain ⟨s,hs⟩ := hg
  have h := congrArg (pderiv q) hs
  rw [hp,Derivation.leibniz,hstatic] at h
  simp only [smul_eq_mul,mul_zero,add_zero] at h
  exact isUnit_of_dvd_unit ⟨pderiv q s,h⟩ (isUnit_one.neg)

theorem dvd_of_dvd_mul_pair_of_isRelPrime (a b c d : HP E)
    (hab : IsRelPrime a b) (ha : d ∣ a*c) (hb : d ∣ b*c) : d ∣ c := by
  classical
  let := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid (HP E)))
  have hu : IsUnit (gcd a b) := hab (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  exact ((dvd_gcd ha hb).trans (gcd_mul_right' c a b).dvd).trans
    (by simpa only [one_mul] using mul_dvd_mul (isUnit_iff_dvd_one.mp hu) (dvd_refl c))

/-- A primitive vector cannot have a nonzero logarithmic derivative
    shared by all its coordinates. This proof stays in the polynomial ring. -/
theorem primitive_equal_log_deriv_zero {I : Type*} [Fintype I] (q : E)
    (v : I → HP E) (hp : PrimitivePolyVector v) (hne : ∀ a, v a ≠ 0)
    (h : ∀ a b, v b * pderiv q (v a) = v a * pderiv q (v b)) :
    ∀ a, pderiv q (v a) = 0 := by
  classical
  let := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid (HP E)))
  intro a
  by_contra hn
  have hv : v a ∣ Finset.univ.gcd (fun b => v b * pderiv q (v a)) :=
    Finset.dvd_gcd (fun b _ => ⟨pderiv q (v b), h a b⟩)
  have hu : IsUnit (Finset.univ.gcd v) :=
    hp _ (fun b => Finset.gcd_dvd (Finset.mem_univ b))
  have hdv : v a ∣ pderiv q (v a) := by
    apply hv.trans ((Finset.gcd_mul_right' Finset.univ v _).dvd.trans ?_)
    simpa only [one_mul] using mul_dvd_mul (isUnit_iff_dvd_one.mp hu)
      (dvd_refl (pderiv q (v a)))
  obtain ⟨z,hz⟩ := hdv
  have hzn : z ≠ 0 := fun hh => hn (by simp [hz,hh])
  have hdeg := degreeOf_pderiv_lt_of_ne_zero q (v a) hn
  rw [hz,degreeOf_mul_eq (hne a) hzn] at hdeg
  omega

#print axioms degreeOf_pderiv_lt_of_ne_zero
#print axioms degreeOf_zero_of_pderiv_zero
#print axioms isRelPrime_of_equal_unit_partial
#print axioms primitive_equal_log_deriv_zero
end Polynomial

section Heron
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)

noncomputable abbrev HeronM : Matrix S S (HP (Finset V)) := fun f a => jacobian faceEdges f.val (m a)

include C in
theorem actual_column_two_incident_faces (a : S) :
    ∃ f g : S, f ≠ g ∧ m a ∈ faceEdges f.val ∧ m a ∈ faceEdges g.val := by
  classical
  have h := all_chosen_degree_at_least_two S m C.inj C.matched C.singular C.minimal _ (chosen_mem m a)
  have he := sum_incident_eq_localEdgeDegree faceEdges S (m a)
  rw [Finset.sum_boole] at he
  let F : Finset S := Finset.univ.filter (fun f : S => m a ∈ faceEdges f.val)
  have hF : F.card = localEdgeDegree faceEdges S (m a) := by
    rw [← he]
    congr 1
  have h2 : 1 < F.card := by omega
  obtain ⟨f,g,hf,hg,hfg⟩ := Finset.one_lt_card_iff.mp h2
  exact ⟨f,g,hfg,(Finset.mem_filter.mp hf).2,(Finset.mem_filter.mp hg).2⟩

include C in
theorem incident_column_entries_relPrime {a f g : S}
    (hfg : f ≠ g) (hf : m a ∈ faceEdges f.val) (hg : m a ∈ faceEdges g.val) :
    IsRelPrime (HeronM m f a) (HeronM m g a) := by
  apply isRelPrime_of_equal_unit_partial (m a)
  · simp [HeronM,jacobian,derivative_entry,hf]
  · simp [HeronM,jacobian,derivative_entry,hg]
  · intro hc
    have hh : faceEdges f.val ⊆ faceEdges g.val := by
      intro q hq
      by_cases he : q = m a
      · rwa [he]
      · by_contra hn
        have hd := congrArg (pderiv (R := ℚ) q) hc
        simp [HeronM,jacobian,derivative_entry,hq,hf,hn,Ne.symm he] at hd
    have hcard := faceEdges_card (C.tri _ f.property)
    have hsz : 1 < (faceEdges f.val).card := by omega
    obtain ⟨e,b,he,hb,heb⟩ := Finset.one_lt_card_iff.mp hsz
    exact hfg (Subtype.ext (two_edges_determine_triangle heb (C.tri _ f.property)
      (C.tri _ g.property) he hb (hh he) (hh hb)))

include C in
theorem primitive_remove_one_coordinate (a : S) (hprim : PrimitivePolyVector y) :
    PrimitivePolyVector (fun b : {b : S // b ≠ a} => y b.val) := by
  classical
  intro d hd
  obtain ⟨f,g,hfg,hf,hg⟩ := actual_column_two_incident_faces m y C a
  have hrow (r : S) : d ∣ HeronM m r a * y a := by
    let u (b : S) := HeronM m r b * y b
    have heq : ∑ b : S, u b = 0 := congrFun C.motion r
    have ht := Finset.sum_erase_add Finset.univ u (Finset.mem_univ a)
    rw [heq] at ht
    have hs : d ∣ ∑ b ∈ (Finset.univ : Finset S).erase a, u b :=
      Finset.dvd_sum (fun b hb => dvd_mul_of_dvd_right
        (hd ⟨b,(Finset.mem_erase.mp hb).1⟩) _)
    have hu : u a = -(∑ b ∈ (Finset.univ : Finset S).erase a, u b) := by
      linear_combination ht
    change d ∣ u a
    rw [hu]
    exact dvd_neg.mpr hs
  have hy : d ∣ y a := dvd_of_dvd_mul_pair_of_isRelPrime _ _ _ _
    (incident_column_entries_relPrime m y C hfg hf hg) (hrow f) (hrow g)
  exact hprim d (fun b => if hb : b = a then hb.symm ▸ hy else hd ⟨b,hb⟩)

include C in
theorem partial_zero_at_removed_of_zero_else (a : S)
    (h : ∀ b : S, b ≠ a → pderiv (m a) (y b) = 0) :
    pderiv (m a) (y a) = 0 := by
  classical
  let q := m a
  let u (b : S) := HeronM m a b * y b
  have heq : ∑ b : S, u b = 0 := congrFun C.motion a
  have ht := Finset.sum_erase_add Finset.univ u (Finset.mem_univ a)
  rw [heq] at ht
  have hu : u a = -(∑ b ∈ (Finset.univ : Finset S).erase a, u b) := by
    linear_combination ht
  have hdu : degreeOf q (u a) ≤ 1 := by
    rw [hu,degreeOf_neg]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le ?_)
    intro b hb
    have hdeg : degreeOf q (y b) = 0 :=
      degreeOf_zero_of_pderiv_zero q _ (h b (Finset.mem_erase.mp hb).1)
    have hentry : degreeOf q (HeronM m a b) ≤ 1 := by
      have h' := degreeOf_entry_le (faceEdges a.val) q (m b)
      simpa [q,HeronM,jacobian,C.matched a] using h'
    exact (degreeOf_mul_le q _ _).trans (by omega)
  have hd : pderiv q (HeronM m a a) = -1 := by
    simp [q,HeronM,jacobian,derivative_entry,C.matched a]
  have hnn : (pderiv q (HeronM m a a)) ≠ 0 := by rw [hd]; norm_num
  have hpos := degreeOf_pderiv_lt_of_ne_zero q _ hnn
  have hnon : HeronM m a a ≠ 0 := fun hz => hnn (by simp [hz])
  change degreeOf q (HeronM m a a * y a) ≤ 1 at hdu
  rw [degreeOf_mul_eq hnon (C.nonzero a)] at hdu
  change pderiv q (y a) = 0
  exact pderiv_eq_zero_of_notMem_vars
    (fun hn => mem_vars_iff_degreeOf_ne_zero.mp hn (by omega))

#print axioms primitive_remove_one_coordinate
#print axioms partial_zero_at_removed_of_zero_else
end Heron

section FieldBridge
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

noncomputable abbrev MappedHeronM : Matrix S S K := (HeronM m).map A

noncomputable def actualColumn (a : S) : S → K :=
  fun f => A (HeronM m f a)

noncomputable def actualPartialResponse (a : S) : S → K :=
  sharedResponse m y A (pderiv (m a)) 0

include C in
theorem mapped_kernel_unique_at_coordinate (hA : Function.Injective A)
    (b : S) (v : S → K) (hv : (MappedHeronM m A).mulVec v = 0) (hb : v b = 0) :
    v = 0 := by
  classical
  apply kernel_eq_zero_of_coordinate (MappedHeronM m A) b ?_ hv hb
  have h := congrArg (fun M : Matrix S S K => M b b) (A.map_adjugate (HeronM m))
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply] at h
  rw [← h]
  exact fun hz => matched_adjugate_full_support faceEdges S m C.inj C.matched C.singular C.minimal b b
    (hA (hz.trans A.map_zero.symm))

include C in
theorem column_response_proportional_off_edge_log_deriv (hA : Function.Injective A)
    (a b : S) (hb : b ≠ a) (c : K)
    (hprop : actualPartialResponse m y A a = c • actualColumn m A a) :
    ∀ r : S, r ≠ a →
      y b * pderiv (m a) (y r) = y r * pderiv (m a) (y b) := by
  classical
  let M := MappedHeronM m A
  let Y (r : S) := A (y r)
  let D (r : S) := A (pderiv (m a) (y r))
  have hY : M.mulVec Y = 0 := by
    funext f
    change ((HeronM m).map A).mulVec (A ∘ y) f = 0
    rw [← A.map_mulVec (HeronM m) y f]
    have hf := congrFun C.motion f
    rw [hf]
    exact A.map_zero
  have hD : M.mulVec D = -(actualPartialResponse m y A a) := by
    funext f
    have h := derivative_kernel_identity m y C A (pderiv (m a)) f
    change (∑ r : S, A (pderiv (m a) (HeronM m f r)) * A (y r)) +
      M.mulVec D f = 0 at h
    change _ = -actualPartialResponse m y A a f
    simp only [actualPartialResponse,sharedResponse,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    linear_combination h
  let ka : S → K := Pi.single a 1
  let u := D + c • ka
  have hu : M.mulVec u = 0 := by
    change M.mulVec (D + c • ka) = 0
    rw [Matrix.mulVec_add,Matrix.mulVec_smul, hD,
      show M.mulVec ka = actualColumn m A a from Matrix.mulVec_single_one _ _,hprop,neg_add_cancel]
  let z := Y b • u - u b • Y
  have hz : M.mulVec z = 0 := by
    change M.mulVec (Y b • u - u b • Y) = 0
    simp [Matrix.mulVec_sub,Matrix.mulVec_smul,hu,hY]
  have hzb : z b = 0 := by
    change Y b * u b - u b * Y b = 0
    ring
  have hzall := mapped_kernel_unique_at_coordinate m y C A hA b z hz hzb
  intro r hr
  have hz' := congrFun hzall r
  change Y b * (D r + c * ka r) - (D b + c * ka b) * Y r = 0 at hz'
  simp only [ka,Pi.single_eq_of_ne hr,Pi.single_eq_of_ne hb,mul_zero,add_zero] at hz'
  apply hA
  simp only [map_mul]
  exact (sub_eq_zero.mp hz').trans (mul_comm _ _)

include C in
theorem activity_excludes_column_proportionality (hprim : PrimitivePolyVector y)
    (hA : Function.Injective A) (a : S) (hact : ¬ StaticSelected m y a) :
    ∀ c : K, actualPartialResponse m y A a ≠ c • actualColumn m A a := by
  classical
  intro c hc
  have hf (b : S) (hb : b ≠ a) (r : S) (hr : r ≠ a) :=
    column_response_proportional_off_edge_log_deriv m y C A hA a b hb c hc r hr
  have hd := primitive_equal_log_deriv_zero (m a) (fun b : {b : S // b ≠ a} => y b.val)
    (primitive_remove_one_coordinate m y C a hprim) (fun b => C.nonzero b.val)
    (fun r b => hf b.val b.property r.val r.property)
  have hall (r : S) (hr : r ≠ a) : pderiv (m a) (y r) = 0 := hd ⟨r,hr⟩
  apply hact
  intro r
  by_cases hr : r = a
  · subst r
    exact partial_zero_at_removed_of_zero_else m y C a hall
  · exact hall r hr

include C in
theorem active_column_response_independent (hprim : PrimitivePolyVector y)
    (hA : Function.Injective A) (a : S) (hact : ¬ StaticSelected m y a)
    (s t : K) (h : s • actualColumn m A a + t • actualPartialResponse m y A a = 0) :
    s = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    by_contra ht
    apply activity_excludes_column_proportionality m y C A hprim hA a hact (-s/t)
    funext f
    have hf := congrFun h f
    change s * actualColumn m A a f + t * actualPartialResponse m y A a f = 0 at hf
    change actualPartialResponse m y A a f = (-s/t) * actualColumn m A a f
    field_simp
    linear_combination hf
  subst t
  refine ⟨?_,rfl⟩
  have hc : actualColumn m A a a ≠ 0 := by
    intro hz
    have hp : HeronM m a a = 0 := hA (hz.trans A.map_zero.symm)
    have hd := congrArg (pderiv (R := ℚ) (m a)) hp
    simp [HeronM,jacobian,derivative_entry,C.matched a] at hd
  have hh := congrFun h a
  change s * actualColumn m A a a + 0 * actualPartialResponse m y A a a = 0 at hh
  exact (mul_eq_zero.mp (by simpa using hh)).resolve_right hc

#print axioms mapped_kernel_unique_at_coordinate
#print axioms activity_excludes_column_proportionality
#print axioms active_column_response_independent
end FieldBridge

section Stress
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)

noncomputable def stressForm (l : S → HP (Finset V)) : (S → K) →ₗ[K] K where
  toFun u := ∑ f : S, A (l f) * u f
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    change (∑ f : S, A (l f) * (c * u f)) = c * _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem stress_zero_on_actual_column (l : S → HP (Finset V))
    (hl : (HeronM m).transpose.mulVec l = 0) (a : S) :
    stressForm A l (actualColumn m A a) = 0 := by
  change (∑ f : S, A (l f) * A (HeronM m f a)) = 0
  have h := congrFun hl a
  change (∑ f : S, HeronM m f a * l f) = 0 at h
  have hh := congrArg A h
  simp only [map_sum,map_mul,map_zero] at hh
  simpa only [mul_comm] using hh

omit [DecidableEq V] in
theorem stress_zero_on_mapped_mulVec' (M : Matrix S S K) (l : S → HP (Finset V))
    (hl : ∀ a, ∑ f : S, A (l f) * M f a = 0) (u : S → K) :
    stressForm A l (M.mulVec u) = 0 := by
  change (∑ f : S, A (l f) * ∑ a : S, M f a * u a) = 0
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hl,zero_mul,Finset.sum_const_zero]

include C in
theorem stress_zero_on_actual_partial (l : S → HP (Finset V))
    (hl : (HeronM m).transpose.mulVec l = 0) (a : S) :
    stressForm A l (actualPartialResponse m y A a) = 0 := by
  let u (b : S) := A (pderiv (m a) (y b))
  have heq : actualPartialResponse m y A a = -((MappedHeronM m A).mulVec u) := by
    funext f
    have h := derivative_kernel_identity m y C A (pderiv (m a)) f
    change _ + (MappedHeronM m A).mulVec u f = 0 at h
    change _ = -((MappedHeronM m A).mulVec u f)
    simp only [actualPartialResponse,sharedResponse,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    linear_combination h
  rw [heq,map_neg]
  have hs := stress_zero_on_mapped_mulVec' A (MappedHeronM m A) l
    (fun b => stress_zero_on_actual_column m A l hl b) u
  rw [hs,neg_zero]

/-- Full-support stress recovers a deleted coordinate from all the remaining
    coordinates on its zero-sum hyperplane. -/
theorem stress_support_recovers_deleted_coordinate (l : S → HP (Finset V)) (f : S)
    (hl : A (l f) ≠ 0) (u : S → K) (hs : stressForm A l u = 0)
    (hz : ∀ g, g ≠ f → u g = 0) : u = 0 := by
  classical
  change (∑ g : S, A (l g) * u g) = 0 at hs
  rw [Finset.sum_eq_single f (fun g _ hg => by rw [hz g hg,mul_zero]) (by simp)] at hs
  have hf := (mul_eq_zero.mp hs).resolve_left hl
  funext g
  by_cases h : g = f
  · simpa [h] using hf
  · exact hz g h

include C in
theorem active_responses_independent_with_one_row_deleted
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (a f : S) (hact : ¬ StaticSelected m y a) (l : S → HP (Finset V))
    (hl : (HeronM m).transpose.mulVec l = 0) (hf : l f ≠ 0)
    (s t : K) (h : ∀ g : S, g ≠ f →
      s * actualColumn m A a g + t * actualPartialResponse m y A a g = 0) :
    s = 0 ∧ t = 0 := by
  apply active_column_response_independent m y C A hprim hA a hact
  refine stress_support_recovers_deleted_coordinate A l f
      (fun hz => hf (hA (hz.trans A.map_zero.symm))) _ ?_ h
  rw [map_add,map_smul,map_smul,stress_zero_on_actual_column m A l hl,
    stress_zero_on_actual_partial m y C A l hl,smul_zero,smul_zero,add_zero]


include C in
/-- On a true three-face neighborhood of an isolated active edge, every vector
    in the stress-weighted zero-sum plane is a linear combination of the actual
    column and its parameter response. -/
theorem isolated_degree_three_stress_plane_span
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hln : ∀ f, l f ≠ 0) (a : S) (hact : ¬ StaticSelected m y a)
    (_hiso : ∀ b, ¬ RealPair m y a b) (hdeg : localEdgeDegree faceEdges S (m a) = 3)
    (u : S → K) (hs : stressForm A l u = 0)
    (hu : ∀ f : S, m a ∉ faceEdges f.val → u f = 0) :
    ∃ c d : K, c • actualColumn m A a + d • actualPartialResponse m y A a = u := by
  classical
  let N : Finset S := Finset.univ.filter (fun f : S => m a ∈ faceEdges f.val)
  have hN : N.card = 3 := by
    have he := sum_incident_eq_localEdgeDegree faceEdges S (m a)
    rw [Finset.sum_boole,hdeg] at he
    convert he using 1
  obtain ⟨f,g,k,hfg,hfk,hgk,hN⟩ := Finset.card_eq_three.mp hN
  have hmem (r : S) : m a ∈ faceEdges r.val ↔ r = f ∨ r = g ∨ r = k := by
    have h : r ∈ N ↔ m a ∈ faceEdges r.val := by simp [N]
    rw [hN] at h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h.symm
  let v := actualColumn m A a
  let w := actualPartialResponse m y A a
  have hv (r : S) (hr : m a ∉ faceEdges r.val) : v r = 0 := by
    simp [v,actualColumn,HeronM,jacobian,entry,hr]
  have hw (r : S) (hr : m a ∉ faceEdges r.val) : w r = 0 :=
    partial_response_zero_off_edge m y A (m a) r hr
  have hvf : v f ≠ 0 := by
    intro hz
    have hp : HeronM m f a = 0 := hA (hz.trans A.map_zero.symm)
    have hd := congrArg (pderiv (R := ℚ) (m a)) hp
    simp [HeronM,jacobian,derivative_entry,(hmem f).mpr (Or.inl rfl)] at hd
  let det := v f * w g - v g * w f
  have hdet : det ≠ 0 := by
    intro hz
    have h := active_responses_independent_with_one_row_deleted m y C A hprim hA a k
      hact l hl (hln k) (w f) (-v f) (by
        intro r hr
        by_cases ht : m a ∈ faceEdges r.val
        · rcases (hmem r).mp ht with h | h | h
          · rw [h]; change w f * v f + -v f * w f = 0; ring
          · rw [h]; change w f * v g + -v f * w g = 0
            change v f * w g - v g * w f = 0 at hz
            linear_combination -hz
          · exact False.elim (hr h)
        · change w f * v r + -v f * w r = 0
          rw [hv r ht,hw r ht]; ring)
    exact hvf (neg_eq_zero.mp h.2)
  let c := (u f * w g - u g * w f) / det
  let d := (v f * u g - v g * u f) / det
  have hmatchF : c * v f + d * w f = u f := by
    unfold c d
    field_simp
    unfold det
    ring
  have hmatchG : c * v g + d * w g = u g := by
    unfold c d
    field_simp
    unfold det
    ring
  have hcomb : c • v + d • w = u := by
    have hzero := stress_support_recovers_deleted_coordinate A l k
      (fun hz => hln k (hA (hz.trans A.map_zero.symm))) (c • v + d • w - u) (by
        rw [map_sub,map_add,map_smul,map_smul,hs]
        change c • stressForm A l (actualColumn m A a) +
          d • stressForm A l (actualPartialResponse m y A a) - 0 = 0
        rw [stress_zero_on_actual_column m A l hl,stress_zero_on_actual_partial m y C A l hl]
        simp) (by
        intro r hr
        change c * v r + d * w r - u r = 0
        by_cases ht : m a ∈ faceEdges r.val
        · rcases (hmem r).mp ht with h | h | h
          · rw [h,hmatchF,sub_self]
          · rw [h,hmatchG,sub_self]
          · exact False.elim (hr h)
        · simp [hv r ht,hw r ht,hu r ht])
    exact sub_eq_zero.mp hzero
  exact ⟨c, d, hcomb⟩

include C in
/-- In particular, the stress-weighted zero-sum plane of a degree-three isolated
    active edge lies in the global allowed-response image. -/
theorem isolated_degree_three_stress_plane_mem_image
    (hprim : PrimitivePolyVector y) (hA : Function.Injective A)
    (l : S → HP (Finset V)) (hl : (HeronM m).transpose.mulVec l = 0)
    (hln : ∀ f, l f ≠ 0) (a : S) (hact : ¬ StaticSelected m y a)
    (hiso : ∀ b, ¬ RealPair m y a b) (hdeg : localEdgeDegree faceEdges S (m a) = 3)
    (u : S → K) (hs : stressForm A l u = 0)
    (hu : ∀ f : S, m a ∉ faceEdges f.val → u f = 0) :
    u ∈ (residualAllowedMap m y C A).range := by
  obtain ⟨c, d, hcomb⟩ :=
    isolated_degree_three_stress_plane_span m y C A hprim hA l hl hln a hact hiso hdeg u hs hu
  rw [← hcomb]
  have havoid := isolated_active_avoids_static_faces m y C a hact hiso
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (isolated_column_mem_common_image m y C A hA a havoid))
    (Submodule.smul_mem _ _ (partial_response_mem_common_image m y C A hA _ havoid))

#print axioms isolated_degree_three_stress_plane_span
#print axioms isolated_degree_three_stress_plane_mem_image

#print axioms stress_zero_on_actual_column
#print axioms stress_zero_on_actual_partial
#print axioms active_responses_independent_with_one_row_deleted
end Stress

end StrictHeronHall
