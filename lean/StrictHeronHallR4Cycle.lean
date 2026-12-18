import StrictHeronHallR4Forest
open scoped BigOperators Matrix
open MvPolynomial
namespace StrictHeronHall

/-- A fully selected static face, with the ordering of its two active edges
    retained and its exact signed common motion polynomial. -/
structure StaticFaceMotion {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
    (m : S → Finset V) (y : S → MvPolynomial (Finset V) ℚ) (e f : S) where
  a : S
  b : S
  distinct : a ≠ b
  face : faceEdges f.1 = {m e,m a,m b}
  z : MvPolynomial (Finset V) ℚ
  left : y a = X (m a) * z
  right : y b = -(X (m b) * z)
  static : y e = (X (m a) - X (m b)) * z

theorem static_face_motion_exists {V : Type*} [DecidableEq V]
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y : S → MvPolynomial (Finset V) ℚ) (hyn : ∀ f, y f ≠ 0)
    (hy : Matrix.mulVec (fun f g : S => jacobian faceEdges f.1 (m g)) y = 0)
    (e f : S) (hef : m e ∈ faceEdges f.1) (hs : ∀ j, pderiv (m e) (y j) = 0) :
    Nonempty (StaticFaceMotion m y e f) := by
  obtain ⟨a,b,hab,_,_,hface,z,ha,hb,he⟩ :=
    stationary_face_polynomial_ratio S m htri hi hm hd hmin y hyn hy e f hef hs
  exact ⟨⟨a,b,hab,hface,z,ha,hb,he⟩⟩

#print axioms static_face_motion_exists
theorem alternating_static_motion_cycle_false {I V : Type*} [Fintype I] [Nonempty I]
    [DecidableEq V] (next : I ≃ I)
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y : S → MvPolynomial (Finset V) ℚ) (hyn : ∀ f, y f ≠ 0)
    (hy : Matrix.mulVec (fun f g : S => jacobian faceEdges f.1 (m g)) y = 0)
    (st F G : I → S) (hs : Function.Injective st)
    (hFG : ∀ i, F i ≠ G i) (hstat : ∀ i j, pderiv (m (st i)) (y j) = 0)
    (L : ∀ i, StaticFaceMotion m y (st i) (F i))
    (R : ∀ i, StaticFaceMotion m y (st i) (G i))
    (genuinePair : S → S → Prop)
    (path : ∀ i, Relation.ReflTransGen (StaticPairLink (fun a => X (m a)) y genuinePair)
      (R i).a (L (next i)).a) : False := by
  classical
  have hn (i : I) : (L i).z ≠ 0 := by
    intro h
    exact hyn (L i).a (by simp [(L i).left,h])
  have resp (i : I) : ∃ ε : Units (MvPolynomial (Finset V) ℚ),
      (X (m (L i).a) - X (m (L i).b)) * (L i).z =
        ((ε : MvPolynomial (Finset V) ℚ) * (X (m (R i).a) - X (m (R i).b))) *
          (L (next i)).z := by
    have hsign := static_pair_sign_propagates (fun a => X (m a)) y genuinePair
      (fun a => X_ne_zero (m a)) (path i)
    rw [(R i).left,(L (next i)).left] at hsign
    have hst := (L i).static.symm.trans (R i).static
    have hne : (X (m (R i).a) * X (m (L (next i)).a) : MvPolynomial (Finset V) ℚ) ≠ 0 :=
      mul_ne_zero (X_ne_zero _) (X_ne_zero _)
    rcases hsign with hh | hh
    · have hq : (L (next i)).z = (R i).z := by
        apply mul_left_cancel₀ hne
        linear_combination hh
      exact ⟨1,by simpa [hq] using hst⟩
    · have hq : (L (next i)).z = -(R i).z := by
        apply mul_left_cancel₀ hne
        linear_combination hh
      refine ⟨-1,?_⟩
      rw [hq]
      norm_num only [Units.val_neg,Units.val_one]
      linear_combination hst
  choose ε hε using resp
  apply no_real_static_ratio_cycle next (m ∘ st) (fun i => (F i).1) (fun i => (G i).1)
    (fun i => m (L i).a) (fun i => m (L i).b)
    (fun i => m (R i).a) (fun i => m (R i).b) (hi.comp hs) ?_ ?_ ?_ ?_
    (fun i => hi.ne (L i).distinct) (fun i => hi.ne (R i).distinct)
    ε (fun i => (L i).z) hn hε
  · intro i
    exact ⟨htri _ (F i).2,by simp [(L i).face],by simp [(L i).face]⟩
  · intro i
    exact ⟨htri _ (G i).2,by simp [(R i).face],by simp [(R i).face]⟩
  · exact fun i h => hFG i (Subtype.ext h)
  · intro i j h
    have hFG' : F i = G j := Subtype.ext h
    have hh : m (st j) ∈ faceEdges (F i).1 := by rw [hFG',(R j).face]; simp
    exact congrArg m (unique_static_in_face S m htri hi hm hd hmin y hyn hy
      (st i) (st j) (F i) (by simp [(L i).face]) hh (hstat i) (hstat j)).symm

#print axioms alternating_static_motion_cycle_false
end StrictHeronHall
