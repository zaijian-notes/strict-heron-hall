import StrictHeronHallR3
open scoped BigOperators Matrix
open MvPolynomial
namespace StrictHeronHall

theorem nonstationary_of_static_pair {E : Type*} [DecidableEq E] (a b : E) (hab : a ≠ b)
    (z : MvPolynomial E ℚ) (hz : z ≠ 0)
    (ha : pderiv a (X b * z) = 0) :
    pderiv a (X a * z) ≠ 0 := by
  have h : X b * pderiv a z = 0 := by
    simpa [pderiv_mul,pderiv_X,Pi.single_apply,hab.symm,hab] using ha
  have hz' := (mul_eq_zero.mp h).resolve_left (X_ne_zero b)
  simpa [pderiv_mul,pderiv_X,hz'] using hz

theorem unique_static_in_face {V : Type*} [DecidableEq V]
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y : S → MvPolynomial (Finset V) ℚ) (hyn : ∀ f, y f ≠ 0)
    (hy : Matrix.mulVec (fun f g : S => jacobian faceEdges f.1 (m g)) y = 0)
    (e e' f : S) (he : m e ∈ faceEdges f.1) (he' : m e' ∈ faceEdges f.1)
    (hs : ∀ j, pderiv (m e) (y j) = 0) (hs' : ∀ j, pderiv (m e') (y j) = 0) :
    e' = e := by
  classical
  obtain ⟨a,b,hab,_,_,ht,z,hza,hzb,_⟩ :=
    stationary_face_polynomial_ratio S m htri hi hm hd hmin y hyn hy e f he hs
  have hz : z ≠ 0 := by
    intro hh
    exact hyn a (by simp [hza,hh])
  have h : e' = e ∨ e' = a ∨ e' = b := by
    simpa [ht,hi.eq_iff] using he'
  rcases h with h | h | h
  · exact h
  · subst e'
    exact False.elim (nonstationary_of_static_pair (m a) (m b) (hi.ne hab) z hz
      (by simpa only [hzb,map_neg,neg_eq_zero] using hs' b) (by simpa [hza] using hs' a))
  · subst e'
    exact False.elim (nonstationary_of_static_pair (m b) (m a) (hi.ne hab.symm) z hz
      (by simpa [hza] using hs' a) (by simpa only [hzb,map_neg,neg_eq_zero] using hs' b))

/-- A link here is an actual *single face* pairing two active edges,
    not a ratio link between different faces through one static edge. -/
def StaticPairLink {E R : Type*} [CommRing R] (x y : E → R)
    (genuinePair : E → E → Prop) (a b : E) : Prop :=
  genuinePair a b ∧ ∃ z, y a = x a * z ∧ y b = -(x b * z)

/-- Along any path of genuine pairings, normalized motions differ by a sign.
    The sign is retained (not an arbitrary unit) and no division is needed. -/
theorem static_pair_sign_propagates {E R : Type*} [CommRing R] [IsDomain R]
    (x y : E → R) (genuinePair : E → E → Prop) (hx : ∀ a, x a ≠ 0)
    {a b : E} (h : Relation.ReflTransGen (StaticPairLink x y genuinePair) a b) :
    x a * y b = x b * y a ∨ x a * y b = -(x b * y a) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact Or.inl rfl
  | single h =>
    obtain ⟨_,z,ha,hb⟩ := h
    exact Or.inr (by rw [ha,hb]; ring)
  | @trans a b c _ _ h₁ h₂ =>
    have key (s t : R) (hs : x a * y b = s * (x b * y a))
        (ht : x b * y c = t * (x c * y b)) :
        x a * y c = (s*t)*(x c*y a) := by
      apply mul_left_cancel₀ (hx b)
      calc
        x b * (x a * y c) = x a * (x b * y c) := by ring
        _ = (t*x c)*(x a*y b) := by rw [ht]; ring
        _ = x b * ((s*t)*(x c*y a)) := by rw [hs]; ring
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (by simpa using key 1 1 (by simpa) (by simpa))
    · exact Or.inr (by simpa using key 1 (-1) (by simpa) (by simpa))
    · exact Or.inr (by simpa using key (-1) 1 (by simpa) (by simpa))
    · exact Or.inl (by simpa using key (-1) (-1) (by simpa) (by simpa))

/-- A simple cycle identity cannot have a difference pair present on only one side.
    This is the factor obstruction for auxiliary ratio links (not physical pair links). -/
theorem ratio_cycle_pair_must_repeat {I E : Type*} [DecidableEq E]
    (B : Finset I) (l r l' r' : I → E) (i : I) (hi : i ∈ B)
    (hne : l i ≠ r i) (hne' : ∀ j ∈ B, l' j ≠ r' j)
    (u : Units (MvPolynomial E ℚ))
    (heq : (∏ j ∈ B, (X (l j) - X (r j) : MvPolynomial E ℚ)) =
      (u : MvPolynomial E ℚ) * ∏ j ∈ B, (X (l' j) - X (r' j))) :
    ∃ j ∈ B, ({l i,r i} : Finset E) = {l' j,r' j} := by
  classical
  have hd : (X (l i) - X (r i) : MvPolynomial E ℚ) ∣
      ∏ j ∈ B, (X (l j) - X (r j)) := Finset.dvd_prod_of_mem _ hi
  rw [heq] at hd
  apply difference_divisor_in_product B l' r' _ _ hne hne'
  have hp := prime_edge_difference (l i) (r i) hne
  exact (hp.dvd_mul.mp hd).resolve_left (fun hh => hp.not_isUnit (isUnit_of_dvd_unit hh u.isUnit))

/-- Multiply the exact polynomial responses at the cycle vertices and cancel the
    nonzero common motion product. A permutation describes the successor map. -/
theorem cycle_product_of_responses {I R : Type*} [Fintype I] [CommRing R] [IsDomain R]
    (next : I ≃ I) (A B v : I → R) (hv : ∀ i, v i ≠ 0)
    (h : ∀ i, A i * v i = B i * v (next i)) :
    ∏ i, A i = ∏ i, B i := by
  classical
  have hπ : (∏ i, v (next i)) = ∏ i, v i := Equiv.prod_comp next v
  have h' := Finset.prod_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => h i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,hπ] at h'
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hv i)) h'

#print axioms cycle_product_of_responses
#print axioms nonstationary_of_static_pair
#print axioms unique_static_in_face
#print axioms static_pair_sign_propagates
#print axioms ratio_cycle_pair_must_repeat
end StrictHeronHall
