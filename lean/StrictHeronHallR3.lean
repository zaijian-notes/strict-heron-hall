import StrictHeronHallR2
open scoped BigOperators Matrix
open MvPolynomial
namespace StrictHeronHall
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

section Unused
variable {V : Type*} [DecidableEq V]

/-- Selected edge labels, not independent per-face copies. -/
def chosenEdges {S : Finset (Finset V)} (m : S → Finset V) : Finset (Finset V) :=
  Finset.univ.image m

def unusedEdges (S : Finset (Finset V)) (m : S → Finset V) : Finset (Finset V) :=
  neighbors faceEdges S \ chosenEdges m

def rowsWithUnused (S : Finset (Finset V)) (m : S → Finset V) : Finset (Finset V) :=
  S.filter fun f => (faceEdges f \ chosenEdges m).Nonempty

theorem chosen_mem {S : Finset (Finset V)} (m : S → Finset V) (f : S) :
    m f ∈ chosenEdges m :=
  Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩

/-- A true triangular row that contains an unselected edge has exactly two
    selected edges, with an explicit description of its three actual edges. -/
theorem face_triple_of_unused (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (f : S) (e : Finset V) (he : e ∈ faceEdges f.1) (hu : e ∉ chosenEdges m) :
    ∃ g : S, g ≠ f ∧ faceEdges f.1 = {e, m f, m g} := by
  classical
  obtain ⟨g,hgf,hg⟩ := second_selected_edge_of_minimal faceEdges S m hi hm hd hmin f
  have hef : e ≠ m f := fun h => hu (h ▸ chosen_mem m f)
  have heg : e ≠ m g := fun h => hu (h ▸ chosen_mem m g)
  have hfg : m f ≠ m g := fun h => hgf (hi h).symm
  have hsub : ({e,m f,m g} : Finset (Finset V)) ⊆ faceEdges f.1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact he
    · exact hm f
    · exact hg
  have hcard : ({e,m f,m g} : Finset (Finset V)).card = 3 := by
    simp [hef,heg,hfg]
  exact ⟨g,hgf,(Finset.eq_of_subset_of_card_le hsub (by rw [faceEdges_card (htri _ f.2),hcard])).symm⟩

theorem sum_over_two_selected {I E P : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    [AddCommMonoid P] (m : I → E) (t : Finset E) (a b : I) (hab : a ≠ b)
    (hs : ∀ g : I, m g ∈ t ↔ g = a ∨ g = b)
    (u : I → P) (hzero : ∀ g : I, m g ∉ t → u g = 0) :
    (∑ g : I, u g) = u a + u b := by
  classical
  have hpair : (∑ g ∈ ({a,b} : Finset I), u g) = u a + u b := Finset.sum_pair hab
  rw [← hpair]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro g _ hg
  apply hzero
  intro hv
  exact hg (by simpa using (hs g).mp hv)

theorem no_unused_stationary
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y : S → MvPolynomial (Finset V) ℚ) (hyn : ∀ f, y f ≠ 0)
    (hy : Matrix.mulVec (fun f g : S => jacobian faceEdges f.1 (m g)) y = 0)
    (e : Finset V) (he : e ∈ unusedEdges S m) :
    ¬ ∀ j : S, pderiv e (y j) = 0 := by
  classical
  intro hstat
  obtain ⟨hused, hnot⟩ := Finset.mem_sdiff.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hused
  let a : S := ⟨f,hf⟩
  obtain ⟨b,hba,hface⟩ := face_triple_of_unused S m htri hi hm hd hmin a e hef hnot
  have hab : a ≠ b := Ne.symm hba
  have hae : m a ≠ e := fun h => hnot (h ▸ chosen_mem m a)
  have hbe : m b ≠ e := fun h => hnot (h ▸ chosen_mem m b)
  have hs (g : S) : m g ∈ faceEdges a.1 ↔ g = a ∨ g = b := by
    rw [hface]
    have hge : m g ≠ e := fun h => hnot (h ▸ chosen_mem m g)
    simp [hge,hi.eq_iff]
  have hA : (∑ g : S, entry (faceEdges a.1) (m g) * y g) = 0 :=
    congrArg (fun p : S → MvPolynomial (Finset V) ℚ => p a) hy
  have hD := stationary_right_face_response (fun f : S => faceEdges f.1) m y hy e hstat a
  rw [sum_over_two_selected m (faceEdges a.1) a b hab hs _
    (fun g hg => by simp [entry,hg])] at hA
  rw [sum_over_two_selected m (faceEdges a.1) a b hab hs _
    (fun g hg => by simp [derivative_entry,hg])] at hD
  have hsum : y a + y b = 0 := by
    have hea : e ∈ faceEdges a.1 := hef
    simpa [derivative_entry,hea,hm a,(hs b).mpr (Or.inr rfl),hae,hbe] using hD
  have hbneg : y b = -y a := by linear_combination hsum
  have hbc : m b ∈ faceEdges a.1 := (hs b).mpr (Or.inr rfl)
  have hdiff : (X (m a) - X (m b) : MvPolynomial (Finset V) ℚ) ≠ 0 := by
    intro h
    have h' := congrArg (pderiv (R := ℚ) (m a)) h
    have hne : m b ≠ m a := fun k => hba (hi k)
    simp [map_sub,pderiv_X_of_ne hne] at h'
  simp only [entry,hm a,hbc,ite_true] at hA
  rw [hbneg] at hA
  have hp : ((2 : MvPolynomial (Finset V) ℚ) * (X (m a) - X (m b))) * y a = 0 := by
    linear_combination -hA
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hdiff) (hyn a)) hp

theorem unused_edge_degree_at_least_two
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (e : Finset V) (he : e ∈ unusedEdges S m) :
    2 ≤ localEdgeDegree faceEdges S e := by
  classical
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp he).1
  let k : S := ⟨f,hf⟩
  obtain ⟨c,y,l,hc,hn,hpy,hpl,hy,hl,hfac,hbudget⟩ :=
    primitive_kernels_and_degree_budget faceEdges S m k hi hm hd hmin
  have hp := positive_left_degree_of_incident S m htri hi hm hd hmin l (fun j => (hn j).2) hl
    e (Finset.mem_sdiff.mp he).1
  have hq : 0 < Finset.univ.sup (fun j : S => degreeOf e (y j)) := by
    by_contra! hz
    apply no_unused_stationary S m htri hi hm hd hmin y (fun j => (hn j).1) hy e he
    intro j
    have hle : degreeOf e (y j) ≤ Finset.univ.sup (fun a : S => degreeOf e (y a)) :=
      Finset.le_sup (f := fun a : S => degreeOf e (y a)) (Finset.mem_univ j)
    have hzj : degreeOf e (y j) = 0 := by omega
    exact pderiv_eq_zero_of_notMem_vars (fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) hzj)
  have hbud := hbudget e
  omega
end Unused
#print axioms face_triple_of_unused
#print axioms no_unused_stationary
#print axioms unused_edge_degree_at_least_two

section IncidenceBudget
variable {V : Type*} [DecidableEq V]

theorem unused_incidence_double_count (S : Finset (Finset V)) (m : S → Finset V) :
    (∑ e ∈ unusedEdges S m, localEdgeDegree faceEdges S e) =
      ∑ f ∈ S, (faceEdges f \ chosenEdges m).card := by
  classical
  calc
    _ = ∑ e ∈ unusedEdges S m, ∑ f ∈ S, (if e ∈ faceEdges f then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_boole]
      rfl
    _ = ∑ f ∈ S, ∑ e ∈ unusedEdges S m, (if e ∈ faceEdges f then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.sum_boole]
      apply congrArg Finset.card
      ext e
      simp only [Finset.mem_filter, unusedEdges, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_,hnot⟩,he⟩
        exact ⟨he,hnot⟩
      · rintro ⟨he,hnot⟩
        exact ⟨⟨Finset.mem_biUnion.mpr ⟨f,hf,he⟩,hnot⟩,he⟩

theorem unused_edges_in_row_singleton
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (f : S) (e : Finset V) (he : e ∈ faceEdges f.1 \ chosenEdges m) :
      faceEdges f.1 \ chosenEdges m = {e} := by
  classical
  obtain ⟨b,hb,hface⟩ :=
    face_triple_of_unused S m htri hi hm hd hmin f e (Finset.mem_sdiff.mp he).1
      (Finset.mem_sdiff.mp he).2
  ext j
  constructor
  · intro h
    obtain ⟨hj,hnot⟩ := Finset.mem_sdiff.mp h
    rw [hface] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · simp
    · exact (hnot (chosen_mem m f)).elim
    · exact (hnot (chosen_mem m b)).elim
  · intro h
    have h' : j = e := Finset.mem_singleton.mp h
    simpa [h'] using he

/-- The total unseen incidences equal the number of two-selected-edge rows. -/
theorem sum_unused_eq_rowsWithUnused
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U) :
      (∑ e ∈ unusedEdges S m, localEdgeDegree faceEdges S e) = (rowsWithUnused S m).card := by
  classical
  rw [unused_incidence_double_count,rowsWithUnused]
  have hbool : (∑ f ∈ S, (if (faceEdges f \ chosenEdges m).Nonempty then 1 else 0 : ℕ)) =
      (S.filter fun f => (faceEdges f \ chosenEdges m).Nonempty).card := by
    simpa using (Finset.sum_boole (R := ℕ) (fun f : Finset V =>
      (faceEdges f \ chosenEdges m).Nonempty) S)
  rw [← hbool]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases h : (faceEdges f \ chosenEdges m).Nonempty
  · obtain ⟨e,he⟩ := h
    have hs := unused_edges_in_row_singleton S m htri hi hm hd hmin ⟨f,hf⟩ e he
    change faceEdges f \ chosenEdges m = {e} at hs
    simp [hs]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem rowsWithUnused_eq_two_chosen
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U) :
    rowsWithUnused S m = S.filter (fun f => (faceEdges f ∩ chosenEdges m).card = 2) := by
  classical
  ext f
  simp only [rowsWithUnused,Finset.mem_filter]
  refine and_congr_right fun hf => ?_
  have hc := Finset.card_sdiff_add_card_inter (faceEdges f) (chosenEdges m)
  rw [faceEdges_card (htri f hf)] at hc
  constructor
  · rintro ⟨e,he⟩
    have hs := unused_edges_in_row_singleton S m htri hi hm hd hmin ⟨f,hf⟩ e he
    change faceEdges f \ chosenEdges m = {e} at hs
    rw [hs,Finset.card_singleton] at hc
    omega
  · intro he
    have h : (faceEdges f \ chosenEdges m).card ≠ 0 := by omega
    exact Finset.card_ne_zero.mp h

/-- The strict Hall proof's budget R ≥ 2U. -/
theorem two_unused_le_two_chosen
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U) :
      2 * (unusedEdges S m).card ≤
        (S.filter (fun f => (faceEdges f ∩ chosenEdges m).card = 2)).card := by
  classical
  rw [← rowsWithUnused_eq_two_chosen S m htri hi hm hd hmin,
    ← sum_unused_eq_rowsWithUnused S m htri hi hm hd hmin]
  calc
    _ = ∑ e ∈ unusedEdges S m, (2 : ℕ) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun e he => unused_edge_degree_at_least_two S m htri hi hm hd hmin e he)

end IncidenceBudget
#print axioms unused_incidence_double_count
#print axioms unused_edges_in_row_singleton
#print axioms rowsWithUnused_eq_two_chosen
#print axioms two_unused_le_two_chosen


section ChosenBudget
variable {V : Type*} [DecidableEq V]

theorem chosen_subset_neighbors (S : Finset (Finset V)) (m : S → Finset V)
    (hm : ∀ f : S, m f ∈ faceEdges f.1) :
    chosenEdges m ⊆ neighbors faceEdges S := by
  intro e he
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_biUnion.mpr ⟨a.1,a.2,hm a⟩

theorem chosen_edge_degree_at_least_two_of_left
    (S : Finset (Finset V)) (m : S → Finset V)
    (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (l : S → MvPolynomial (Finset V) ℚ) (hln : ∀ f, l f ≠ 0)
    (hl : Matrix.mulVec (fun g f : S => jacobian faceEdges f.1 (m g)) l = 0)
    (k : S) : 2 ≤ localEdgeDegree faceEdges S (m k) := by
  classical
  by_contra! hdeg
  let F := (Finset.univ : Finset S).filter fun f => m k ∈ faceEdges f.1
  have hF : F.card = localEdgeDegree faceEdges S (m k) := by
    have h := sum_incident_eq_localEdgeDegree faceEdges S (m k)
    rw [Finset.sum_boole] at h
    exact h
  have hks : ({k} : Finset S) ⊆ F := by
    intro f hf
    have h : f = k := Finset.mem_singleton.mp hf
    subst f
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm k⟩
  have hB : ({k} : Finset S) = F := Finset.eq_of_subset_of_card_le hks (by
    rw [Finset.card_singleton,hF]
    omega)
  have hcol : (∑ f : S, entry (faceEdges f.1) (m k) * l f) = 0 :=
    congrArg (fun v : S → MvPolynomial (Finset V) ℚ => v k) hl
  have hprod : entry (faceEdges k.1) (m k) * l k = 0 := by
    calc
      _ = ∑ f ∈ ({k} : Finset S), entry (faceEdges f.1) (m k) * l f := by simp
      _ = ∑ f ∈ F, entry (faceEdges f.1) (m k) * l f := by rw [hB]
      _ = ∑ f : S, entry (faceEdges f.1) (m k) * l f := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro f _ h
        have hn : m k ∉ faceEdges f.1 := fun he =>
          h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
        simp [entry,hn]
      _ = 0 := hcol
  exact (mul_ne_zero (entry_ne_zero_of_mem (hm k)) (hln k)) hprod

theorem all_chosen_degree_at_least_two
    (S : Finset (Finset V)) (m : S → Finset V)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (e : Finset V) (he : e ∈ chosenEdges m) : 2 ≤ localEdgeDegree faceEdges S e := by
  classical
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨_,_,l,_,hn,_,_,_,hl,_,_⟩ :=
    primitive_kernels_and_degree_budget faceEdges S m k hi hm hd hmin
  exact chosen_edge_degree_at_least_two_of_left S m hm l (fun f => (hn f).2) hl k

def twiceChosenEdges (S : Finset (Finset V)) (m : S → Finset V) : Finset (Finset V) :=
  (chosenEdges m).filter (fun e => localEdgeDegree faceEdges S e = 2)

def highChosenSurplus (S : Finset (Finset V)) (m : S → Finset V) : ℕ :=
  ∑ e ∈ chosenEdges m, (localEdgeDegree faceEdges S e - 3)

theorem chosen_plus_unused_incidence (S : Finset (Finset V)) (m : S → Finset V)
    (hm : ∀ f : S, m f ∈ faceEdges f.1) :
    (∑ e ∈ chosenEdges m, localEdgeDegree faceEdges S e) +
      (∑ e ∈ unusedEdges S m, localEdgeDegree faceEdges S e) =
      ∑ f ∈ S, (faceEdges f).card := by
  classical
  have hdis : Disjoint (chosenEdges m) (unusedEdges S m) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hu
    exact (Finset.mem_sdiff.mp hu).2 he
  rw [← Finset.sum_union hdis]
  have hunion : chosenEdges m ∪ unusedEdges S m = neighbors faceEdges S := by
    ext e
    simp only [Finset.mem_union, unusedEdges, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h,_⟩)
      · exact chosen_subset_neighbors S m hm h
      · exact h
    · intro h
      by_cases hc : e ∈ chosenEdges m
      · exact Or.inl hc
      · exact Or.inr ⟨h,hc⟩
  rw [hunion,← incidence_count]

/-- The second incidence budget in the paper: D = R + H. -/
theorem degree_two_budget_identity
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U) :
      (twiceChosenEdges S m).card = (rowsWithUnused S m).card + highChosenSurplus S m := by
  classical
  have h1 := chosen_plus_unused_incidence S m hm
  rw [sum_unused_eq_rowsWithUnused S m htri hi hm hd hmin,
    Finset.sum_congr rfl (fun f hf => faceEdges_card (htri f hf))] at h1
  have hmcard : (chosenEdges m).card = S.card := by
    unfold chosenEdges
    rw [Finset.card_image_of_injective _ hi]
    simp
  have h2 :
      (∑ e ∈ chosenEdges m, localEdgeDegree faceEdges S e) +
      (twiceChosenEdges S m).card = 3 * S.card + highChosenSurplus S m := by
    unfold twiceChosenEdges highChosenSurplus
    have hbool : (∑ e ∈ chosenEdges m, (if localEdgeDegree faceEdges S e = 2 then 1 else 0 : ℕ)) =
        ((chosenEdges m).filter (fun e => localEdgeDegree faceEdges S e = 2)).card := by
      simpa using (Finset.sum_boole (R := ℕ) (fun e : Finset V =>
        localEdgeDegree faceEdges S e = 2) (chosenEdges m))
    rw [← hbool, ← Finset.sum_add_distrib]
    have h3 : (3 : ℕ) * S.card = ∑ e ∈ chosenEdges m, (3 : ℕ) := by simp [hmcard,mul_comm]
    rw [h3,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have hdeg := all_chosen_degree_at_least_two S m hi hm hd hmin e he
    split <;> omega
  simp at h1
  omega

end ChosenBudget
#print axioms chosen_edge_degree_at_least_two_of_left
#print axioms chosen_plus_unused_incidence
#print axioms degree_two_budget_identity


section StaticFace
variable {E : Type*} [DecidableEq E]

/-- Solves the original three-term row equation and its stationary derivative
    without splitting any actual edge variable. -/
theorem static_three_edge_ratio
    (e a b : E) (hab : a ≠ b)
    (ye ya yb : MvPolynomial E ℚ)
    (hder : ye = ya + yb)
    (hrow : (X a + X b - X e) * ye + (X e + X b - X a) * ya +
      (X e + X a - X b) * yb = 0) :
    ∃ z : MvPolynomial E ℚ, ya = X a * z ∧ yb = -(X b * z) ∧ ye = (X a - X b) * z := by
  have hmix2 : (2 : MvPolynomial E ℚ) * ((X b)*ya + (X a)*yb) = 0 := by
    rw [hder] at hrow
    linear_combination hrow
  have hmix := (mul_eq_zero.mp hmix2).resolve_left (by norm_num)
  have hdiv : (X a : MvPolynomial E ℚ) ∣ X b * ya := by
    refine ⟨-yb,?_⟩
    linear_combination hmix
  have ha : (X a : MvPolynomial E ℚ) ∣ ya :=
    ((MvPolynomial.prime_X (R := ℚ) (i := a)).dvd_mul.mp hdiv).resolve_left
      (fun h => hab (MvPolynomial.X_dvd_X.mp h))
  obtain ⟨z,hz⟩ := ha
  have hsum : X a * (X b * z + yb) = 0 := by
    rw [hz] at hmix
    linear_combination hmix
  have hby : yb = -(X b * z) := by
    have ht := (mul_eq_zero.mp hsum).resolve_left (X_ne_zero a)
    linear_combination ht
  exact ⟨z,hz,hby,by rw [hder,hz,hby]; ring⟩
end StaticFace
#print axioms static_three_edge_ratio


section StaticSelected
variable {V : Type*} [DecidableEq V]

theorem stationary_selected_row_has_no_unused
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y : S → MvPolynomial (Finset V) ℚ) (hyn : ∀ f, y f ≠ 0)
    (hy : Matrix.mulVec (fun f g : S => jacobian faceEdges f.1 (m g)) y = 0)
    (e : Finset V) (he : e ∈ chosenEdges m)
    (hstat : ∀ j : S, pderiv e (y j) = 0)
    (a : S) (hea : e ∈ faceEdges a.1) : faceEdges a.1 ⊆ chosenEdges m := by
  classical
  intro u hu
  by_contra hun
  obtain ⟨b,hba,hface⟩ := face_triple_of_unused S m htri hi hm hd hmin a u hu hun
  have hab : a ≠ b := Ne.symm hba
  have hua : u ≠ m a := fun h => hun (h ▸ chosen_mem m a)
  have hub : u ≠ m b := fun h => hun (h ▸ chosen_mem m b)
  have hmab : m a ≠ m b := fun h => hab (hi h)
  have hme : e ≠ u := fun h => hun (h ▸ he)
  have hel : e = m a ∨ e = m b := by
    simpa [hface,hme] using hea
  have hs (g : S) : m g ∈ faceEdges a.1 ↔ g = a ∨ g = b := by
    rw [hface]
    have hgu : m g ≠ u := fun h => hun (h ▸ chosen_mem m g)
    simp [hgu,hi.eq_iff]
  have hbc : m b ∈ faceEdges a.1 := (hs b).mpr (Or.inr rfl)
  have hA : (∑ g : S, entry (faceEdges a.1) (m g) * y g) = 0 :=
    congrArg (fun p : S → MvPolynomial (Finset V) ℚ => p a) hy
  have hD := stationary_right_face_response (fun f : S => faceEdges f.1) m y hy e hstat a
  rw [sum_over_two_selected m (faceEdges a.1) a b hab hs _
    (fun g hg => by simp [entry,hg])] at hA
  rw [sum_over_two_selected m (faceEdges a.1) a b hab hs _
    (fun g hg => by simp [derivative_entry,hg])] at hD
  have hEq : y b = y a := by
    rcases hel with h | h
    · have h' : -y a + y b = 0 := by
        simpa [derivative_entry,hea,hm a,hbc,h,hmab.symm,neg_one_mul] using hD
      linear_combination h'
    · have h' : y a + -y b = 0 := by
        simpa [derivative_entry,hea,hm a,hbc,h,hmab,neg_one_mul] using hD
      linear_combination -h'
  have ht : (∑ j ∈ faceEdges a.1, (X j : MvPolynomial (Finset V) ℚ)) =
      X u + X (m a) + X (m b) := by
    rw [hface]
    simp [hua,hub,hmab,Finset.sum_insert,add_assoc]
  have hpair : ((2 : MvPolynomial (Finset V) ℚ) * X u) * y a = 0 := by
    simp only [entry,hm a,hbc,ite_true,ht,hEq] at hA
    linear_combination hA
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (X_ne_zero u)) (hyn a)) hpair

theorem sum_over_three_selected {I E P : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    [AddCommMonoid P] (m : I → E) (t : Finset E) (a b c : I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : ∀ g : I, m g ∈ t ↔ g = a ∨ g = b ∨ g = c)
    (u : I → P) (hzero : ∀ g : I, m g ∉ t → u g = 0) :
    (∑ g : I, u g) = u a + u b + u c := by
  classical
  have htr : (∑ g ∈ ({a,b,c} : Finset I), u g) = u a + u b + u c := by
    simp [Finset.sum_insert,hab,hac,hbc,add_assoc]
  rw [← htr]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro g _ hg
  apply hzero
  intro hv
  exact hg (by simpa using (hs g).mp hv)

/-- In a face through a stationary selected edge, the two remaining selected
    motions factor with a common polynomial z. No division is needed. -/
theorem stationary_face_polynomial_ratio
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y : S → MvPolynomial (Finset V) ℚ) (hyn : ∀ f, y f ≠ 0)
    (hy : Matrix.mulVec (fun f g : S => jacobian faceEdges f.1 (m g)) y = 0)
    (e f : S) (hef : m e ∈ faceEdges f.1)
    (hstat : ∀ j : S, pderiv (m e) (y j) = 0) :
    ∃ a b : S, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ faceEdges f.1 = {m e,m a,m b} ∧
      ∃ z : MvPolynomial (Finset V) ℚ, y a = X (m a) * z ∧
        y b = -(X (m b) * z) ∧ y e = (X (m a) - X (m b)) * z := by
  classical
  have hall := stationary_selected_row_has_no_unused S m htri hi hm hd hmin y hyn hy
    (m e) (chosen_mem m e) hstat f hef
  have hcard2 : ((faceEdges f.1).erase (m e)).card = 2 := by
    rw [Finset.card_erase_of_mem hef,faceEdges_card (htri _ f.2)]
  obtain ⟨u,v,huv,ht⟩ := Finset.card_eq_two.mp hcard2
  have hu : u ∈ (faceEdges f.1).erase (m e) := by rw [ht]; simp
  have hv : v ∈ (faceEdges f.1).erase (m e) := by rw [ht]; simp
  have hue := (Finset.mem_erase.mp hu).1
  have hve := (Finset.mem_erase.mp hv).1
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (hall (Finset.mem_erase.mp hu).2)
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (hall (Finset.mem_erase.mp hv).2)
  have hab : a ≠ b := fun h => huv (congrArg m h)
  have hae : a ≠ e := fun h => hue (congrArg m h)
  have hbe : b ≠ e := fun h => hve (congrArg m h)
  have hface : faceEdges f.1 = {m e,m a,m b} := by
    rw [← Finset.insert_erase hef,ht]
  have hs (g : S) : m g ∈ faceEdges f.1 ↔ g = e ∨ g = a ∨ g = b := by
    simp [hface,hi.eq_iff]
  have ha := (hs a).mpr (Or.inr (Or.inl rfl))
  have hb := (hs b).mpr (Or.inr (Or.inr rfl))
  have hA : (∑ g : S, entry (faceEdges f.1) (m g) * y g) = 0 :=
    congrArg (fun p : S → MvPolynomial (Finset V) ℚ => p f) hy
  have hD := stationary_right_face_response (fun g : S => faceEdges g.1) m y hy (m e) hstat f
  rw [sum_over_three_selected m (faceEdges f.1) e a b hae.symm hbe.symm hab hs _
    (fun g hg => by simp [entry,hg])] at hA
  rw [sum_over_three_selected m (faceEdges f.1) e a b hae.symm hbe.symm hab hs _
    (fun g hg => by simp [derivative_entry,hg])] at hD
  have hye : y e = y a + y b := by
    have h : -y e + y a + y b = 0 := by
      simpa [derivative_entry,hef,ha,hb,hue,hve,neg_one_mul] using hD
    linear_combination -h
  have hsum : (∑ j ∈ faceEdges f.1, (X j : MvPolynomial (Finset V) ℚ)) =
      X (m e) + X (m a) + X (m b) := by
    rw [hface]
    simp [Finset.sum_insert,huv,hue.symm,hve.symm,add_assoc]
  have herm : (X (m a) + X (m b) - X (m e)) * y e +
       (X (m e) + X (m b) - X (m a)) * y a +
       (X (m e) + X (m a) - X (m b)) * y b = 0 := by
    simp only [entry,hef,ha,hb,ite_true,hsum] at hA
    linear_combination hA
  exact ⟨a,b,hab,hae,hbe,hface,
    static_three_edge_ratio (m e) (m a) (m b) huv (y e) (y a) (y b) hye herm⟩

end StaticSelected
#print axioms stationary_selected_row_has_no_unused
#print axioms stationary_face_polynomial_ratio


section StaticBudget
variable {V : Type*} [DecidableEq V]

noncomputable def stationaryChosenEdges {S : Finset (Finset V)} (m : S → Finset V)
    (y : S → MvPolynomial (Finset V) ℚ) : Finset (Finset V) :=
  (chosenEdges m).filter (fun e => Finset.univ.sup (fun j : S => degreeOf e (y j)) = 0)

theorem twice_chosen_subset_stationary
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y l : S → MvPolynomial (Finset V) ℚ) (hln : ∀ f, l f ≠ 0)
    (hl : Matrix.mulVec (fun g f : S => jacobian faceEdges f.1 (m g)) l = 0)
    (hbudget : ∀ e, Finset.univ.sup (fun f : S => degreeOf e (l f)) +
      Finset.univ.sup (fun f : S => degreeOf e (y f)) ≤ localEdgeDegree faceEdges S e) :
      twiceChosenEdges S m ⊆ stationaryChosenEdges m y := by
  classical
  intro e he
  obtain ⟨hch,hdeg⟩ := Finset.mem_filter.mp he
  obtain ⟨j,_,hje⟩ := Finset.mem_image.mp hch
  have h := stationary_right_of_selected_degree_two S m htri hi hm hd hmin
    y l hln hl e j hje hdeg (hbudget e)
  have hsup : Finset.univ.sup (fun f : S => degreeOf e (y f)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le (fun f _ => (h f).1.le))
  exact Finset.mem_filter.mpr ⟨hch,hsup⟩

/-- Stationary-edge count after choosing the primitive right vector.
    F = R + H + Δ, where Δ counts stationary edges outside the degree-two set. -/
theorem stationary_count_identity
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y l : S → MvPolynomial (Finset V) ℚ) (hln : ∀ f, l f ≠ 0)
    (hl : Matrix.mulVec (fun g f : S => jacobian faceEdges f.1 (m g)) l = 0)
    (hbudget : ∀ e, Finset.univ.sup (fun f : S => degreeOf e (l f)) +
      Finset.univ.sup (fun f : S => degreeOf e (y f)) ≤ localEdgeDegree faceEdges S e) :
    (stationaryChosenEdges m y).card = (rowsWithUnused S m).card + highChosenSurplus S m +
      (stationaryChosenEdges m y \ twiceChosenEdges S m).card := by
  classical
  have hsub := twice_chosen_subset_stationary S m htri hi hm hd hmin y l hln hl hbudget
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [degree_two_budget_identity S m htri hi hm hd hmin] at h
  omega
end StaticBudget
#print axioms twice_chosen_subset_stationary
#print axioms stationary_count_identity


section DifferenceFactors
variable {E : Type*} [DecidableEq E]

/-- Edge differences are prime: a triangular change of polynomial coordinates
    takes X_a to X_a - X_b and fixes the other variables. -/
theorem prime_edge_difference (a b : E) (hab : a ≠ b) :
    Prime (X a - X b : MvPolynomial E ℚ) := by
  classical
  let F : MvPolynomial E ℚ →ₐ[ℚ] MvPolynomial E ℚ :=
    aeval (fun i => if i = a then X a - X b else X i)
  let G : MvPolynomial E ℚ →ₐ[ℚ] MvPolynomial E ℚ :=
    aeval (fun i => if i = a then X a + X b else X i)
  have hFG : F.comp G = AlgHom.id ℚ (MvPolynomial E ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = a
    · subst i
      simp [F,G,hab.symm]
    · simp [F,G,h]
  have hGF : G.comp F = AlgHom.id ℚ (MvPolynomial E ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = a
    · subst i
      simp [F,G,hab.symm]
    · simp [F,G,h]
  let Q := AlgEquiv.ofAlgHom F G hFG hGF
  have hp : Prime (Q (X a : MvPolynomial E ℚ)) :=
    (MulEquiv.prime_iff Q.toMulEquiv).mpr (prime_X (R := ℚ) (i := a))
  change Prime (F (X a)) at hp
  simpa [F] using hp

/-- Divisibility between two nonzero differences forces the same unordered
    variable pair. Evaluations separate different pairs without extra algebra. -/
theorem edge_difference_dvd_same_pair (a b c d : E) (hab : a ≠ b) (hcd : c ≠ d)
    (h : (X a - X b : MvPolynomial E ℚ) ∣ X c - X d) :
    ({a,b} : Finset E) = {c,d} := by
  classical
  obtain ⟨q,hq⟩ := h
  have hc : c ∈ ({a,b} : Finset E) := by
    by_contra hn
    have hca : c ≠ a := fun h' => hn (by simp [h'])
    have hcb : c ≠ b := fun h' => hn (by simp [h'])
    let v : E → ℚ := fun i => if i = c then 1 else 0
    have eq := congrArg (MvPolynomial.eval v) hq
    simp [v,hca.symm,hcb.symm,hcd.symm] at eq
  have hd : d ∈ ({a,b} : Finset E) := by
    by_contra hn
    have hda : d ≠ a := fun h' => hn (by simp [h'])
    have hdb : d ≠ b := fun h' => hn (by simp [h'])
    let v : E → ℚ := fun i => if i = d then 1 else 0
    have eq := congrArg (MvPolynomial.eval v) hq
    simp [v,hda.symm,hdb.symm,hcd] at eq
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hc
    · exact hd
  · rw [Finset.card_pair hab,Finset.card_pair hcd]

/-- A difference dividing a product must be represented by some pair in it. -/
theorem difference_divisor_in_product {I : Type*} (B : Finset I)
    (l r : I → E) (a b : E) (hab : a ≠ b) (hne : ∀ j ∈ B, l j ≠ r j)
    (hd : (X a - X b : MvPolynomial E ℚ) ∣ ∏ j ∈ B, (X (l j) - X (r j))) :
    ∃ j ∈ B, ({a,b} : Finset E) = {l j,r j} := by
  classical
  have hp := prime_edge_difference a b hab
  obtain ⟨j,hj,hjdiv⟩ := hp.exists_mem_finset_dvd hd
  exact ⟨j,hj,edge_difference_dvd_same_pair a b (l j) (r j) hab (hne j hj) hjdiv⟩
end DifferenceFactors
#print axioms prime_edge_difference
#print axioms edge_difference_dvd_same_pair
#print axioms difference_divisor_in_product

end StrictHeronHall

