import StrictHeronHallR4Cycle
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Equiv.Fin.Rotate
open MvPolynomial
open scoped Sym2
namespace StrictHeronHall

section Graph
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → MvPolynomial (Finset V) ℚ)

/-- An actual static incidence, including the genuine face that labels it. -/
def StaticIncidence (e f : S) : Prop :=
  m e ∈ faceEdges f.1 ∧ ∀ j, pderiv (m e) (y j) = 0

/-- The active-edge pairing relation uses both orientations of each genuine face. -/
def RealPair (a b : S) : Prop :=
  ∃ e f : S, StaticIncidence m y e f ∧
    ∃ L : StaticFaceMotion m y e f, (a = L.a ∧ b = L.b) ∨ (a = L.b ∧ b = L.a)

theorem realPair_symm {a b : S} : RealPair m y a b → RealPair m y b a := by
  rintro ⟨e,f,h,L,⟨ha,hb⟩ | ⟨ha,hb⟩⟩
  · exact ⟨e,f,h,L,Or.inr ⟨hb,ha⟩⟩
  · exact ⟨e,f,h,L,Or.inl ⟨hb,ha⟩⟩

theorem realPair_link {a b : S} (h : RealPair m y a b) :
    StaticPairLink (fun a => X (m a)) y (RealPair m y) a b := by
  refine ⟨h,?_⟩
  rcases h with ⟨e,f,h,L,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact ⟨L.z,L.left,L.right⟩
  · exact ⟨-L.z,by simpa using L.right,by simpa using L.left⟩

/-- Connected components of the actual pairing graph, including isolated vertices. -/
def realPairSetoid : Setoid S where
  r := Relation.ReflTransGen (RealPair m y)
  iseqv := ⟨fun _ => .refl, by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail h hab ih => exact (Relation.ReflTransGen.single (realPair_symm m y hab)).trans ih,
    fun h g => h.trans g⟩

abbrev PairComponent := Quotient (realPairSetoid m y)

def pairComponent (a : S) : PairComponent m y :=
  @Quotient.mk _ (realPairSetoid m y) a

theorem pairComponent_path {a b : S} (h : pairComponent m y a = pairComponent m y b) :
    Relation.ReflTransGen (StaticPairLink (fun a => X (m a)) y (RealPair m y)) a b := by
  have hh : Relation.ReflTransGen (RealPair m y) a b := @Quotient.exact _ (realPairSetoid m y) a b h
  clear h
  induction hh with
  | refl => exact .refl
  | tail h hab ih => exact ih.tail (realPair_link m y hab)

/-- Minimal singular square and its nonvanishing polynomial motion. -/
structure PairContext where
  tri : ∀ f ∈ S, f.card = 3
  inj : Function.Injective m
  matched : ∀ f : S, m f ∈ faceEdges f.1
  singular : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0
  minimal : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U
  nonzero : ∀ f, y f ≠ 0
  motion : Matrix.mulVec (fun f g : S => jacobian faceEdges f.1 (m g)) y = 0

noncomputable def incidenceMotion (C : PairContext m y) {e f : S}
    (h : StaticIncidence m y e f) : StaticFaceMotion m y e f :=
  Classical.choice (static_face_motion_exists S m C.tri C.inj C.matched C.singular C.minimal
    y C.nonzero C.motion e f h.1 h.2)

/-- Right endpoint of a face-labeled incidence in the component graph. -/
noncomputable def incidenceComponent (C : PairContext m y) {e f : S}
    (h : StaticIncidence m y e f) : PairComponent m y :=
  pairComponent m y (incidenceMotion m y C h).a

theorem motion_pairComponent_eq {e f : S} (h : StaticIncidence m y e f)
    (L : StaticFaceMotion m y e f) : pairComponent m y L.a = pairComponent m y L.b :=
  @Quotient.sound _ (realPairSetoid m y) _ _
    (.single ⟨e,f,h,L,Or.inl ⟨rfl,rfl⟩⟩)

/-- The face-labeled static-to-component multigraph admits no alternating cycle
    with distinct static vertices and distinct entering/leaving faces at each vertex.
    Length one is allowed and excludes parallel incidences. -/
theorem static_incidence_no_cycle {I : Type*} [Fintype I] [Nonempty I]
    (C : PairContext m y) (next : I ≃ I) (st F G : I → S)
    (hst : Function.Injective st) (hFG : ∀ i, F i ≠ G i)
    (hL : ∀ i, StaticIncidence m y (st i) (F i))
    (hR : ∀ i, StaticIncidence m y (st i) (G i))
    (hwalk : ∀ i, incidenceComponent m y C (hR i) =
      incidenceComponent m y C (hL (next i))) : False := by
  exact alternating_static_motion_cycle_false next S m C.tri C.inj C.matched C.singular
    C.minimal y C.nonzero C.motion st F G hst hFG (fun i => (hL i).2)
    (fun i => incidenceMotion m y C (hL i)) (fun i => incidenceMotion m y C (hR i))
    (RealPair m y) (fun i => pairComponent_path m y (hwalk i))

theorem no_parallel_static_incidences (C : PairContext m y) {e f g : S}
    (h : StaticIncidence m y e f) (k : StaticIncidence m y e g)
    (hc : incidenceComponent m y C h = incidenceComponent m y C k) : f = g := by
  by_contra hn
  exact static_incidence_no_cycle m y C (Equiv.refl Unit) (fun _ => e)
    (fun _ => f) (fun _ => g) (fun i j _ => Subsingleton.elim i j) (fun _ => hn)
    (fun _ => h) (fun _ => k) (fun _ => hc.symm)


/-- The right endpoint at a specified face is independent of how its two
    active edges are ordered in the motion tuple. -/
theorem incidenceComponent_eq_of_motion (C : PairContext m y) {e f : S}
    (h : StaticIncidence m y e f) (L : StaticFaceMotion m y e f) :
    incidenceComponent m y C h = pairComponent m y L.a := by
  classical
  let T := incidenceMotion m y C h
  change pairComponent m y T.a = pairComponent m y L.a
  have hmem : m L.a ∈ ({m e,m T.a,m T.b} : Finset (Finset V)) := by
    rw [← T.face,L.face]
    simp
  have hne : L.a ≠ e := by
    intro he
    have hcard := faceEdges_card (C.tri _ f.2)
    rw [L.face,he] at hcard
    simp at hcard
    have hc : ({m e,m L.b} : Finset (Finset V)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with hh | hh | hh
  · exact False.elim (hne (C.inj hh))
  · rw [C.inj hh]
  · rw [C.inj hh]
    exact motion_pairComponent_eq m y h T

/-- Unlabeled adjacency in the actual static-edge/component incidence graph.
    The face label can be recovered uniquely from the endpoints. -/
def RealIncidenceAdj (C : PairContext m y) (e : S) (K : PairComponent m y) : Prop :=
  ∃ (f : S) (h : StaticIncidence m y e f), incidenceComponent m y C h = K

theorem real_incidence_face_unique (C : PairContext m y) (e : S) (K : PairComponent m y)
    (h : RealIncidenceAdj m y C e K) :
    ∃! f : S, ∃ h' : StaticIncidence m y e f, incidenceComponent m y C h' = K := by
  obtain ⟨f,hf,hK⟩ := h
  refine ⟨f,⟨hf,hK⟩,?_⟩
  rintro g ⟨hg,hK'⟩
  exact no_parallel_static_incidences m y C hg hf (hK'.trans hK.symm)

/-- Alternating cycles in the actual simple incidence graph are impossible.
    The adjacent component vertices are distinct at each static vertex. -/
theorem real_incidence_adj_no_cycle {I : Type*} [Fintype I] [Nonempty I]
    (C : PairContext m y) (next : I ≃ I) (st : I → S) (K : I → PairComponent m y)
    (hst : Function.Injective st) (hK : ∀ i, K i ≠ K (next i))
    (hL : ∀ i, RealIncidenceAdj m y C (st i) (K i))
    (hR : ∀ i, RealIncidenceAdj m y C (st i) (K (next i))) : False := by
  classical
  choose F hf hF using hL
  choose G hg hG using hR
  refine static_incidence_no_cycle m y C next st F G hst ?_ hf hg ?_
  · intro i he
    apply hK i
    have he' : ∀ (f g : S) (h : f = g) (p : StaticIncidence m y (st i) f)
        (q : StaticIncidence m y (st i) g),
        incidenceComponent m y C p = incidenceComponent m y C q := by
      intro f g h p q
      subst g
      rfl
    exact (hF i).symm.trans ((he' _ _ he _ _).trans (hG i))
  · intro i
    exact (hG i).trans (hF (next i)).symm


/-- The simple graph obtained after the incidence-label uniqueness theorem. -/
def staticIncidenceGraph (C : PairContext m y) :
    SimpleGraph (S ⊕ PairComponent m y) where
  Adj a b := match a, b with
    | .inl e, .inr K => RealIncidenceAdj m y C e K
    | .inr K, .inl e => RealIncidenceAdj m y C e K
    | _, _ => False
  symm := ⟨by rintro (a|a) (b|b) <;> exact id⟩
  loopless := ⟨by rintro (a|a) <;> exact id⟩

private def vertexSide : S ⊕ PairComponent m y → ℕ
  | .inl _ => 1
  | .inr _ => 0

private theorem staticAdj_side {C : PairContext m y} {a b : S ⊕ PairComponent m y}
    (h : (staticIncidenceGraph m y C).Adj a b) :
    vertexSide m y a + vertexSide m y b = 1 := by
  cases a <;> cases b <;> simp_all [staticIncidenceGraph,vertexSide]

private theorem no_cycle_from_component (C : PairContext m y) (k : PairComponent m y)
    (w : (staticIncidenceGraph m y C).Walk (.inr k) (.inr k)) (hw : w.IsCycle) : False := by
  classical
  have parity (j : ℕ) (hj : j ≤ w.length) :
      vertexSide m y (w.getVert j) = j % 2 := by
    induction j with
    | zero => simp [vertexSide]
    | succ j ih =>
      have ha := staticAdj_side m y (w.adj_getVert_succ (show j < w.length by omega))
      have hb := ih (by omega)
      omega
  have heven : w.length % 2 = 0 := by simpa [vertexSide] using (parity _ le_rfl).symm
  let n := w.length / 2
  have hn : w.length = 2 * n := by dsimp [n]; omega
  have hlong := hw.three_le_length
  have hn2 : 2 ≤ n := by omega
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hleft (i : Fin n) : ∃ e : S, w.getVert (2*i.val+1) = .inl e := by
    have hp := parity (2*i.val+1) (by have := i.isLt; omega)
    cases h : w.getVert (2*i.val+1) with
    | inl e => exact ⟨e,rfl⟩
    | inr q => simp [h,vertexSide] at hp
  have hright (i : Fin n) : ∃ q : PairComponent m y, w.getVert (2*i.val) = .inr q := by
    have hp := parity (2*i.val) (by have := i.isLt; omega)
    cases h : w.getVert (2*i.val) with
    | inl e => simp [h,vertexSide] at hp
    | inr q => exact ⟨q,rfl⟩
  choose st hst using hleft
  choose K hK using hright
  have hinj (z : ℕ) (hz : z < w.length) (t : ℕ) (ht : t < w.length)
      (h : w.getVert z = w.getVert t) : z = t := hw.getVert_injOn' hz ht h
  have hrotVal (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
    let : NeZero n := i.neZero
    rw [finRotate_apply, Fin.val_add]
    change (i.val + (1 % n)) % n = (i.val + 1) % n
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hnext (i : Fin n) :
      w.getVert (2*i.val+2) = .inr (K (finRotate n i)) := by
    have hi := i.isLt
    by_cases hl : i.val + 1 < n
    · have hr : (finRotate n i).val = i.val + 1 := by
        rw [hrotVal, Nat.mod_eq_of_lt hl]
      have hnum : 2*i.val+2 = 2*(finRotate n i).val := by rw [hr]; omega
      rw [hnum,hK]
    · have hn' : n = i.val + 1 := by omega
      have hr : (finRotate n i).val = 0 := by
        rw [hrotVal, ← hn', Nat.mod_self]
      have hnum : 2*i.val+2 = w.length := by omega
      have hzero : w.getVert (2*(finRotate n i).val) = .inr k := by
        rw [hr]; exact w.getVert_zero
      exact (congrArg w.getVert hnum).trans (w.getVert_length.trans
        (hzero.symm.trans (hK _)))
  apply real_incidence_adj_no_cycle m y C (finRotate n) st K
  · intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have hh := hinj (2*i.val+1) (by omega) (2*j.val+1) (by omega)
      ((hst i).trans ((congrArg Sum.inl h).trans (hst j).symm))
    omega
  · intro i h
    have hi := i.isLt
    have hj := (finRotate n i).isLt
    have hh := hinj (2*i.val) (by omega) (2*(finRotate n i).val) (by omega)
      ((hK i).trans ((congrArg Sum.inr h).trans (hK _).symm))
    have hr : (finRotate n i).val = i.val := by omega
    by_cases hl : i.val + 1 < n
    · have hrot : (finRotate n i).val = i.val + 1 := by
        rw [hrotVal, Nat.mod_eq_of_lt hl]
      omega
    · have hn' : n = i.val + 1 := by omega
      have hrot : (finRotate n i).val = 0 := by
        rw [hrotVal, ← hn', Nat.mod_self]
      omega
  · intro i
    have hi := i.isLt
    have h := w.adj_getVert_succ (i := 2*i.val) (by omega)
    rw [hK,hst] at h
    exact h
  · intro i
    have hi := i.isLt
    have h := w.adj_getVert_succ (i := 2*i.val+1) (by omega)
    rw [hst,show 2*i.val+1+1 = 2*i.val+2 by omega,hnext] at h
    exact h

theorem static_incidence_graph_acyclic (C : PairContext m y) :
    (staticIncidenceGraph m y C).IsAcyclic := by
  classical
  intro v w hw
  cases v with
  | inr k => exact no_cycle_from_component m y C k w hw
  | inl e =>
    have hlong := hw.three_le_length
    have ha := w.adj_getVert_succ (i := 0) (by omega)
    rw [w.getVert_zero] at ha
    cases h : w.getVert 1 with
    | inl f => rw [h] at ha; exact ha
    | inr k =>
      have hk : Sum.inr k ∈ w.support := h ▸ w.getVert_mem_support 1
      exact no_cycle_from_component m y C k (w.rotate _ hk) (hw.rotate hk)


/-- Euler's vertex-edge identity for the actual incidence forest.
    This version keeps isolated vertices, so no non-isolation assumption is needed. -/
theorem static_incidence_graph_count (C : PairContext m y) :
    (staticIncidenceGraph m y C).edgeSet.ncard +
      Nat.card (staticIncidenceGraph m y C).ConnectedComponent =
      Nat.card (S ⊕ PairComponent m y) :=
  (static_incidence_graph_acyclic m y C).ncard_edgeSet_add_card_connectedComponent


abbrev StaticFaces := { f : S // ∃ e : S, StaticIncidence m y e f }

private theorem incidence_static_unique (C : PairContext m y) {e e' f : S}
    (he : StaticIncidence m y e f) (he' : StaticIncidence m y e' f) : e = e' :=
  (unique_static_in_face S m C.tri C.inj C.matched C.singular C.minimal y C.nonzero
    C.motion e e' f he.1 he'.1 he.2 he'.2).symm

/-- Every graph edge is labeled by exactly one genuine face, and conversely
    every face meeting a static edge labels exactly one graph edge. -/
noncomputable def staticFacesEquivGraphEdges (C : PairContext m y) :
    StaticFaces m y ≃ (staticIncidenceGraph m y C).edgeSet := by
  classical
  let st (f : StaticFaces m y) := Classical.choose f.2
  have hst (f : StaticFaces m y) : StaticIncidence m y (st f) f.1 :=
    Classical.choose_spec f.2
  let K (f : StaticFaces m y) := incidenceComponent m y C (hst f)
  let encode (f : StaticFaces m y) : (staticIncidenceGraph m y C).edgeSet :=
    ⟨s(Sum.inl (st f), Sum.inr (K f)), by
      change RealIncidenceAdj m y C (st f) (K f)
      exact ⟨f.1,hst f,rfl⟩⟩
  refine Equiv.ofBijective encode ⟨?_,?_⟩
  · intro f g h
    have hh := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases hh with ⟨hs,hk⟩ | ⟨hs,hk⟩
    · apply Subtype.ext
      have hs' := Sum.inl.inj hs
      have hk' := Sum.inr.inj hk
      have aux : ∀ (e e' : S) (p : StaticIncidence m y e f.1)
          (q : StaticIncidence m y e' g.1), e = e' →
          incidenceComponent m y C p = incidenceComponent m y C q → f.1 = g.1 := by
        intro e e' p q he hc
        subst e'
        exact no_parallel_static_incidences m y C p q hc
      exact aux _ _ (hst f) (hst g) hs' hk'
    · cases hs
  · rintro ⟨p,hp⟩
    revert hp
    induction p using Sym2.inductionOn with
    | mk a b =>
      cases a with
      | inl e =>
        cases b with
        | inl e' => intro h; exact False.elim h
        | inr q =>
          intro h
          obtain ⟨f,hf,hq⟩ := h
          let f' : StaticFaces m y := ⟨f,⟨e,hf⟩⟩
          refine ⟨f', Subtype.ext ?_⟩
          have aux : ∀ (e' : S) (p : StaticIncidence m y e' f),
              e' = e → s(Sum.inl e', Sum.inr (incidenceComponent m y C p)) =
                s(Sum.inl e, Sum.inr q) := by
            intro e' p he
            subst e'
            rw [show p = hf from Subsingleton.elim _ _,hq]
          exact aux _ (hst f') (incidence_static_unique m y C (hst f') hf)
      | inr q =>
        cases b with
        | inr q' => intro h; exact False.elim h
        | inl e =>
          intro h
          obtain ⟨f,hf,hq⟩ := h
          let f' : StaticFaces m y := ⟨f,⟨e,hf⟩⟩
          refine ⟨f', Subtype.ext ?_⟩
          apply Sym2.eq_iff.mpr
          right
          have aux : ∀ (e' : S) (p : StaticIncidence m y e' f),
              e' = e → incidenceComponent m y C p = q := by
            intro e' p he
            subst e'
            exact hq
          have he := incidence_static_unique m y C (hst f') hf
          exact ⟨congrArg Sum.inl he,congrArg Sum.inr (aux _ (hst f') he)⟩

theorem static_faces_forest_count (C : PairContext m y) :
    Nat.card (StaticFaces m y) +
      Nat.card (staticIncidenceGraph m y C).ConnectedComponent =
      Nat.card (S ⊕ PairComponent m y) := by
  rw [Nat.card_congr (staticFacesEquivGraphEdges m y C)]
  simpa [Set.ncard_def] using static_incidence_graph_count m y C

#print axioms staticFacesEquivGraphEdges
#print axioms static_faces_forest_count

#print axioms static_incidence_graph_count

#print axioms static_incidence_graph_acyclic

#print axioms incidenceComponent_eq_of_motion
#print axioms real_incidence_face_unique
#print axioms real_incidence_adj_no_cycle
#print axioms realPair_link
#print axioms pairComponent_path
#print axioms motion_pairComponent_eq
#print axioms static_incidence_no_cycle
#print axioms no_parallel_static_incidences
end Graph
end StrictHeronHall
