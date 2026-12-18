import StrictHeronHallR21
import Mathlib.LinearAlgebra.Matrix.Rank

namespace StrictHeronHall
noncomputable section
open scoped Matrix

section FaceConnectivity
variable {I E : Type*} [DecidableEq I] [DecidableEq E]

/-- The face-overlap graph: adjacency is sharing one actual edge label. -/
def faceOverlapGraph (T : I → Finset E) (F : Finset I) : SimpleGraph F where
  Adj f g := f ≠ g ∧ ∃ e, e ∈ T f.val ∧ e ∈ T g.val
  symm := ⟨fun _ _ ⟨hne,e,hf,hg⟩ => ⟨hne.symm,e,hg,hf⟩⟩
  loopless := ⟨fun _ ⟨hne,_⟩ => hne rfl⟩

theorem faceOverlap_connected_crosses (T : I → Finset E) (F : Finset I)
    (hconn : (faceOverlapGraph T F).Connected)
    (U : Finset I) (hUF : U ⊂ F) (hU : U.Nonempty) :
    ∃ e ∈ neighbors T U, ∃ f ∈ F, f ∉ U ∧ e ∈ T f := by
  classical
  by_contra! hnone
  have stays {a b : F} (hp : (faceOverlapGraph T F).Walk a b) : a.val ∈ U → b.val ∈ U := by
    induction hp with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      obtain ⟨_,e,he,he'⟩ := hab
      have hm : e ∈ neighbors T U := Finset.mem_biUnion.mpr ⟨a.val,ha,he⟩
      by_contra hb
      exact hnone e hm b.val b.property hb he'
  obtain ⟨a,ha⟩ := hU
  have hmiss : (F \ U).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt hUF)
  obtain ⟨b,hb⟩ := hmiss
  obtain ⟨hbF,hbU⟩ := Finset.mem_sdiff.mp hb
  have hpre := ((SimpleGraph.connected_iff _).mp hconn).1
  obtain ⟨p⟩ := hpre ⟨a,hUF.subset ha⟩ ⟨b,hbF⟩
  exact hbU (stays p ha)

/-- On a connected pure three-regular incidence family, every nonempty
proper face set satisfies strict Hall. -/
theorem strict_hall_of_proper_connected_trivalent (T : I → Finset E) (F : Finset I)
    (hrow : ∀ f ∈ F, (T f).card = 3)
    (hcol : ∀ e ∈ neighbors T F, localEdgeDegree T F e = 3)
    (hconn : (faceOverlapGraph T F).Connected)
    (U : Finset I) (hUF : U ⊂ F) (hU : U.Nonempty) :
    U.card < (neighbors T U).card :=
  proper_subfamily_strict_of_crossing T F hrow hcol
    (faceOverlap_connected_crosses T F hconn) U hUF hU

/-- The literal bipartite incidence graph, without extra isolated edges. -/
def actualFaceEdgeGraph (T : I → Finset E) (F : Finset I) :
    SimpleGraph (F ⊕ ↥(neighbors T F)) where
  Adj u v := match u,v with
    | .inl f, .inr e => e.val ∈ T f.val
    | .inr e, .inl f => e.val ∈ T f.val
    | _,_ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

/-- Any path in the genuine face-edge incidence graph yields a path in
the face graph after choosing an incident face for each edge. -/
theorem overlap_connected_of_incidence_connected (T : I → Finset E) (F : Finset I)
    (hconn : (actualFaceEdgeGraph T F).Connected) : (faceOverlapGraph T F).Connected := by
  classical
  have pick (e : ↥(neighbors T F)) : ∃ f : F, e.val ∈ T f.val := by
    obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp e.property
    exact ⟨⟨f,hf⟩,he⟩
  let face (u : F ⊕ ↥(neighbors T F)) : F := Sum.elim id (fun e => Classical.choose (pick e)) u
  let G := faceOverlapGraph T F
  have hstep (f : F) (e : ↥(neighbors T F)) (h : e.val ∈ T f.val) :
      G.Reachable f (face (.inr e)) := by
    by_cases q : f = face (.inr e)
    · exact q ▸ SimpleGraph.Reachable.refl f
    · have ht : G.Adj f (face (.inr e)) := ⟨q,e.val,h,Classical.choose_spec (pick e)⟩
      exact ht.reachable
  have lift (u v : F ⊕ ↥(neighbors T F)) (h : (actualFaceEdgeGraph T F).Adj u v) :
      G.Reachable (face u) (face v) := by
    cases u with
    | inl f =>
      cases v with
      | inl g => exact False.elim h
      | inr e => exact hstep f e h
    | inr e =>
      cases v with
      | inl f => exact (hstep f e h).symm
      | inr d => exact False.elim h
  have connect {u v : F ⊕ ↥(neighbors T F)} (p : (actualFaceEdgeGraph T F).Walk u v) :
      G.Reachable (face u) (face v) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (lift _ _ h).trans ih
  obtain ⟨hpre,hn⟩ := (SimpleGraph.connected_iff _).mp hconn
  refine (SimpleGraph.connected_iff _).mpr ⟨?_,⟨face (Classical.choice hn)⟩⟩
  intro a b
  obtain ⟨p⟩ := hpre (.inl a) (.inl b)
  exact connect p

end FaceConnectivity

section CubicRank
variable {V : Type*} [DecidableEq V]

/-- The full Heron matrix over the fraction field, with just the actual
edges as columns. Rows/columns retain the original shared variables. -/
def genericActualHeron (F : Finset (Finset V)) :
    Matrix F ↥(neighbors faceEdges F) (FractionRing (HP (Finset V))) :=
  fun f e => algebraMap _ _ (jacobian faceEdges f.val e.val)

theorem proper_connected_cubic_has_nonzero_matched_minor (F U : Finset (Finset V))
    (htri : ∀ f ∈ F, f.card = 3)
    (hcol : ∀ e ∈ neighbors faceEdges F, localEdgeDegree faceEdges F e = 3)
    (hconn : (faceOverlapGraph faceEdges F).Connected)
    (hUF : U ⊂ F) (hU : U.Nonempty) :
    ∃ m : U → Finset V, Function.Injective m ∧ (∀ f, m f ∈ faceEdges f.val) ∧
      (Matrix.det (fun f g : U => jacobian faceEdges f.val (m g))) ≠ 0 := by
  have hHall (B : Finset (Finset V)) (hBU : B ⊆ U) (hB : B.Nonempty) :
      B.card < (neighbors faceEdges B).card :=
    strict_hall_of_proper_connected_trivalent faceEdges F
      (fun f hf => faceEdges_card (htri f hf)) hcol hconn B (lt_of_le_of_lt hBU hUF) hB
  obtain ⟨m,hm,hmT⟩ := matching_on_of_strict faceEdges U hHall
  exact ⟨m,hm,hmT,strict_triangle_every_matched_minor_nonzero U hU
    (fun f hf => htri f (hUF.subset hf)) hHall m hm hmT⟩

/-- The matched minor of a proper subfamily is a literal submatrix of
the original family after embedding its polynomials into their fraction field. -/
theorem proper_connected_cubic_card_le_generic_rank (F U : Finset (Finset V))
    (htri : ∀ f ∈ F, f.card = 3)
    (hcol : ∀ e ∈ neighbors faceEdges F, localEdgeDegree faceEdges F e = 3)
    (hconn : (faceOverlapGraph faceEdges F).Connected)
    (hUF : U ⊂ F) : U.card ≤ (genericActualHeron F).rank := by
  classical
  by_cases hU : U.Nonempty
  · obtain ⟨m,_,hm,hd⟩ := proper_connected_cubic_has_nonzero_matched_minor F U htri hcol hconn hUF hU
    let rows (f : U) : F := ⟨f.val,hUF.subset f.property⟩
    let cols (f : U) : ↥(neighbors faceEdges F) :=
      ⟨m f,Finset.mem_biUnion.mpr ⟨f.val,hUF.subset f.property,hm f⟩⟩
    let A : HP (Finset V) →+* FractionRing (HP (Finset V)) := algebraMap _ _
    let B : Matrix U U (HP (Finset V)) := fun f g => jacobian faceEdges f.val (m g)
    have hA : Function.Injective A := IsFractionRing.injective _ _
    have he : (genericActualHeron F).submatrix rows cols = B.map A := rfl
    have hD : (B.map A).det ≠ 0 := by
      change (A.mapMatrix B).det ≠ 0
      rw [← RingHom.map_det A B]
      exact fun hz => hd (hA (hz.trans A.map_zero.symm))
    have hr := Matrix.rank_submatrix_le (genericActualHeron F) rows cols
    rw [he, Matrix.rank_of_det_ne_zero hD, Fintype.card_coe] at hr
    exact hr
  · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    simp [he]

/-- Connected real three-regular Heron families have generic corank at
most one, without assuming any nonvanishing for equality cases. -/
theorem connected_cubic_heron_generic_rank_ge_card_sub_one
    (F : Finset (Finset V))
    (htri : ∀ f ∈ F, f.card = 3)
    (hcol : ∀ e ∈ neighbors faceEdges F, localEdgeDegree faceEdges F e = 3)
    (hconn : (faceOverlapGraph faceEdges F).Connected) :
    F.card - 1 ≤ (genericActualHeron F).rank := by
  classical
  obtain ⟨a⟩ := ((SimpleGraph.connected_iff _).mp hconn).2
  rw [← Finset.card_erase_of_mem a.property]
  exact proper_connected_cubic_card_le_generic_rank F (F.erase a.val)
    htri hcol hconn (Finset.erase_ssubset a.property)

theorem connected_incidence_cubic_heron_generic_rank_ge_card_sub_one
    (F : Finset (Finset V))
    (htri : ∀ f ∈ F, f.card = 3)
    (hcol : ∀ e ∈ neighbors faceEdges F, localEdgeDegree faceEdges F e = 3)
    (hconn : (actualFaceEdgeGraph faceEdges F).Connected) :
    F.card - 1 ≤ (genericActualHeron F).rank :=
  connected_cubic_heron_generic_rank_ge_card_sub_one F htri hcol
    (overlap_connected_of_incidence_connected faceEdges F hconn)

theorem connected_cubic_heron_left_nullity_le_one
    (F : Finset (Finset V))
    (htri : ∀ f ∈ F, f.card = 3)
    (hcol : ∀ e ∈ neighbors faceEdges F, localEdgeDegree faceEdges F e = 3)
    (hconn : (faceOverlapGraph faceEdges F).Connected) :
    Module.finrank (FractionRing (HP (Finset V))) ((genericActualHeron F).transpose.mulVecLin.ker) ≤ 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (genericActualHeron F).transpose.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  have hd := connected_cubic_heron_generic_rank_ge_card_sub_one F htri hcol hconn
  omega

end CubicRank

#print axioms faceOverlap_connected_crosses
#print axioms strict_hall_of_proper_connected_trivalent
#print axioms overlap_connected_of_incidence_connected
#print axioms proper_connected_cubic_has_nonzero_matched_minor
#print axioms proper_connected_cubic_card_le_generic_rank
#print axioms connected_cubic_heron_generic_rank_ge_card_sub_one
#print axioms connected_incidence_cubic_heron_generic_rank_ge_card_sub_one
#print axioms connected_cubic_heron_left_nullity_le_one

end
end StrictHeronHall

