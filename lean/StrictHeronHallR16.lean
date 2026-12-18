import StrictHeronHallR15

open scoped BigOperators
namespace StrictHeronHall
noncomputable section
open Function

/-- A finite successor system without fixed points contains a simple directed cycle. -/
theorem finite_successor_cycle {α : Type*} [Finite α] [Nonempty α]
    (f : α → α) (hne : ∀ x, f x ≠ x) :
    ∃ x : α, 2 ≤ minimalPeriod f x ∧
      Function.Injective (fun i : Fin (minimalPeriod f x) => f^[i.val] x) := by
  let a := Classical.choice (inferInstance : Nonempty α)
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] a)
  have aux (u v : ℕ) (h : u < v) (e : f^[u] a = f^[v] a) :
      f^[u] a ∈ periodicPts f := by
    refine ⟨v-u, by omega, ?_⟩
    change f^[v-u] (f^[u] a) = f^[u] a
    rw [← iterate_add_apply, Nat.sub_add_cancel h.le, ← e]
  have hper : ∃ x, x ∈ periodicPts f := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_, aux i j h he⟩
    · exact ⟨_, aux j i h he.symm⟩
  obtain ⟨x,hx⟩ := hper
  have hp := minimalPeriod_pos_iff_mem_periodicPts.mpr hx
  have h1 : minimalPeriod f x ≠ 1 := by
    intro h
    have hh := isPeriodicPt_minimalPeriod f x
    rw [h] at hh
    exact hne x (by simpa [IsPeriodicPt, IsFixedPt] using hh)
  exact ⟨x, by omega, fun i j h => Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)⟩

section Scheduling

variable {Q I K : Type*} [Fintype I] [Field K] [DecidableEq I]
variable [Fintype Q] [DecidableEq Q]

def scheduledRows (supp : Q → Finset I) (P : Finset Q) : Finset I := P.biUnion supp

def scheduledSpace (J : Q → Submodule K (I → K)) (P : Finset Q) : Submodule K (I → K) :=
  P.sup J

omit [Fintype I] in
/-- The inductive invariant uses actual increments of a single rank. -/
theorem global_rank_payment_of_batches (supp : Q → Finset I)
    (J : Q → Submodule K (I → K)) (b : Q → ℕ)
    (batch : ∀ P : Finset Q, P ≠ Finset.univ →
      ∃ B : Finset Q, B.Nonempty ∧ Disjoint P B ∧
        (scheduledRows supp (P ∪ B) \ scheduledRows supp P).card +
          2 * Module.finrank K (scheduledSpace J P) ≤
          2 * Module.finrank K (scheduledSpace J (P ∪ B)) + ∑ q ∈ B, b q) :
    (scheduledRows supp Finset.univ).card ≤
      2 * Module.finrank K (scheduledSpace J Finset.univ) + ∑ q, b q := by
  classical
  have go (n : ℕ) : ∀ P : Finset Q, (Finset.univ \ P).card = n →
      (scheduledRows supp Finset.univ).card + 2 * Module.finrank K (scheduledSpace J P) +
        (∑ q ∈ P, b q) ≤
      2 * Module.finrank K (scheduledSpace J Finset.univ) + (∑ q, b q) +
        (scheduledRows supp P).card := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hn
      by_cases he : P = Finset.univ
      · subst P; omega
      obtain ⟨B,hBn,hdis,hpay⟩ := batch P he
      have hrows : scheduledRows supp P ⊆ scheduledRows supp (P ∪ B) := by
        intro i hi
        obtain ⟨p,hp,hpi⟩ := Finset.mem_biUnion.mp hi
        exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_union_left _ hp,hpi⟩
      have hrc := Finset.card_sdiff_add_card_eq_card hrows
      have hb := Finset.sum_union hdis (f := b)
      have hss : (Finset.univ \ (P ∪ B)) ⊂ (Finset.univ \ P) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hp =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hp)⟩
        · obtain ⟨x,hx⟩ := hBn
          have hxp : x ∉ P := fun hh => Finset.disjoint_left.mp hdis hh hx
          intro hEq
          have hc : x ∈ Finset.univ \ (P ∪ B) := by
            rw [hEq]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hxp⟩
          exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _ hx)
      have hlt := Finset.card_lt_card hss
      rw [hn] at hlt
      have ht := ih _ hlt (P ∪ B) rfl
      omega
  have hh := go _ ∅ rfl
  have e : scheduledRows supp (∅ : Finset Q) = ∅ := by simp [scheduledRows]
  simp only [Finset.sum_empty, Finset.card_empty, add_zero,e] at hh
  omega

omit [Fintype Q] in
theorem scheduled_rank_single_step (supp : Q → Finset I)
    (J : Q → Submodule K (I → K))
    (hz : ∀ q u, u ∈ J q → ∀ i ∉ supp q, u i = 0)
    (P : Finset Q) (q : Q) :
    Module.finrank K (scheduledSpace J P) +
    Module.finrank K ((J q).map (restrictNewRows (K := K) (supp q \ scheduledRows supp P))) ≤
        Module.finrank K (scheduledSpace J (P ∪ {q})) := by
  rw [show scheduledSpace J (P ∪ {q}) = scheduledSpace J P ⊔ J q by
    unfold scheduledSpace
    rw [Finset.sup_union, Finset.sup_singleton]]
  apply rank_increment_on_new_rows
  intro u hu i hi
  have hle : scheduledSpace J P ≤ LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K) := by
    apply Finset.sup_le
    intro x hx v hv
    apply LinearMap.mem_ker.mpr
    exact hz x v hv i (fun hh => (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr ⟨x,hx,hh⟩))
  exact LinearMap.mem_ker.mp (hle hu)

omit [Fintype Q] in
theorem scheduled_paid_singleton (supp : Q → Finset I)
    (J : Q → Submodule K (I → K)) (b : Q → ℕ)
    (hz : ∀ q u, u ∈ J q → ∀ i ∉ supp q, u i = 0)
    (P : Finset Q) (q : Q) (hq : q ∉ P)
    (hp : (supp q \ scheduledRows supp P).card ≤
      2 * Module.finrank K ((J q).map (restrictNewRows (K := K) (supp q \ scheduledRows supp P))) + b q) :
    ∃ B : Finset Q, B.Nonempty ∧ Disjoint P B ∧
      (scheduledRows supp (P ∪ B) \ scheduledRows supp P).card +
        2 * Module.finrank K (scheduledSpace J P) ≤
        2 * Module.finrank K (scheduledSpace J (P ∪ B)) + ∑ v ∈ B, b v := by
  refine ⟨{q},Finset.singleton_nonempty q,Finset.disjoint_singleton_right.mpr hq,?_⟩
  have he : scheduledRows supp (P ∪ {q}) \ scheduledRows supp P =
      supp q \ scheduledRows supp P := by
    ext x
    simp [scheduledRows]
  rw [he,Finset.sum_singleton]
  have hh := scheduled_rank_single_step supp J hz P q
  omega

end Scheduling
section ActualSchedule

variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable (C : PairContext m y)
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K)
variable (l : S → HP (Finset V))

abbrev RetainedActiveComponents := {q : ActivePairClasses m y // RetainedComponent m y q.val}

noncomputable instance retainedActiveComponentsFintype : Fintype (RetainedActiveComponents m y) :=
  Fintype.ofFinite _

noncomputable def retainedSupport (q : RetainedActiveComponents m y) : Finset (CanonicalRows m y) :=
  componentResponseSupport m y A l q.val.val

noncomputable def retainedResponsePair (q : RetainedActiveComponents m y) :
    Fin 2 → (CanonicalRows m y → K) :=
  ![compressedTranslation m y A l (allTripleRoots m y) q.val.val,
    compressedScaling m y A l (allTripleRoots m y) q.val.val]

noncomputable def retainedSpace (q : RetainedActiveComponents m y) :
    Submodule K (CanonicalRows m y → K) :=
  Submodule.span K (Set.range (retainedResponsePair m y A l q))

theorem retained_map_rank_eq (q : RetainedActiveComponents m y)
    (N : Finset (CanonicalRows m y)) :
    Module.finrank K ((retainedSpace m y A l q).map (restrictNewRows (K := K) N)) =
      newResponseRank m y A l q.val.val N := by
  unfold retainedSpace newResponseRank
  rw [Submodule.map_span, ← Set.range_comp]
  have e : (⇑(restrictNewRows (K := K) N) ∘ retainedResponsePair m y A l q) =
      newResponsePair m y A l q.val.val N := by
    funext j
    fin_cases j <;> rfl
  rw [e]

theorem retainedSpace_zero_off_support (q : RetainedActiveComponents m y)
    (u : CanonicalRows m y → K) (hu : u ∈ retainedSpace m y A l q)
    (i : CanonicalRows m y) (hi : i ∉ retainedSupport m y A l q) : u i = 0 := by
  have hz := not_or.mp (fun h => hi ((mem_componentResponseSupport m y A l _ i).mpr h))
  push Not at hz
  have hh : retainedSpace m y A l q ≤ LinearMap.ker (LinearMap.proj i : (CanonicalRows m y → K) →ₗ[K] K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases j
    · exact hz.1
    · exact hz.2
  exact LinearMap.mem_ker.mp (hh hu)

include C in
theorem retainedSpace_le_compressed_core (hA : Function.Injective A)
    (q : RetainedActiveComponents m y) :
    retainedSpace m y A l q ≤ (compressedResidualCore m y C A l (allTripleRoots m y)).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨ht,hs⟩ := synchronized_component_responses_mem_common_image m y C A hA q.val.val
  fin_cases j
  · exact ⟨⟨_, ht⟩,rfl⟩
  · exact ⟨⟨_, hs⟩,rfl⟩

include C in
theorem retained_support_covers_all_rows (hA : Function.Injective A)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (b : S) (hb : StaticSelected m y b) :
    ∀ i : CanonicalRows m y, ∃ q : RetainedActiveComponents m y, i ∈ retainedSupport m y A l q := by
  intro i
  obtain ⟨q,z,hret,hz⟩ := canonical_compressed_row_has_single_position m y C A hA l hl hln b hb i
  let r : ActivePairClasses m y := ⟨q,⟨z.snd,hz.2.1.1,hz.2.1.2⟩⟩
  have hfn : ∀ f, A (l f) ≠ 0 := fun f h => hln f (hA (h.trans A.map_zero.symm))
  exact ⟨⟨r,hret⟩,(mem_componentResponseSupport m y A l _ i).mpr
    (compressed_responses_nonzero_at_single_position m y C A hA l hfn _ q hret i z hz)⟩

include C in
/-- The witness row of a deficit cannot have been covered. Its target is still
    unprocessed, in the same actual finite set of retained components. -/
theorem deficit_target_outside_processed (hA : Function.Injective A) (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : RetainedActiveComponents m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val.val, 3 ≤ localEdgeDegree faceEdges S (m a.val))
    (D : Finset (RetainedActiveComponents m y))
    (prior : Finset (CanonicalRows m y))
    (hprior : ∀ t ∈ D, retainedSupport m y A l t ⊆ prior)
    (hbad : 2 * newResponseRank m y A l q.val.val (retainedSupport m y A l q \ prior) +
      positionBudget m y q.val.val < (retainedSupport m y A l q \ prior).card) :
    ∃ arc : DeficitArc m y A l q.val,
      (⟨arc.target,arc.target_retained⟩ : RetainedActiveComponents m y) ∉ D ∧
      arc.row ∉ prior ∧ GloballyUnpaid m y A l q.val := by
  classical
  have hh := unpaid_is_global_and_uses_entire_support m y C A hA hprim l hl hln q.val q.property
    hdeg _ Finset.sdiff_subset hbad
  let arc := chooseDeficitArc m y C A hA hprim l hl hln q.val q.property hdeg hh.2
  have hm : arc.row ∈ retainedSupport m y A l q \ prior := by
    unfold retainedSupport
    rw [hh.1]
    exact arc.row_mem
  have hn := (Finset.mem_sdiff.mp hm).2
  exact ⟨arc,fun ht => hn (hprior _ ht arc.target_supports),hn,hh.2⟩

include C in
/-- If no remaining component pays individually, a simple directed cycle of
actual deficit arrows survives, with every witness still unexposed. -/
theorem actual_remaining_deficit_cycle (hA : Function.Injective A) (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (hdeg : ∀ (q : RetainedActiveComponents m y) (a : ActiveComponentVertices m y q.val.val),
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (D : Finset (RetainedActiveComponents m y))
    (prior : Finset (CanonicalRows m y))
    (hprior : ∀ t ∈ D, retainedSupport m y A l t ⊆ prior)
    (hne : ∃ q : RetainedActiveComponents m y, q ∉ D)
    (hbad : ∀ q : RetainedActiveComponents m y, q ∉ D →
      2 * newResponseRank m y A l q.val.val (retainedSupport m y A l q \ prior) +
        positionBudget m y q.val.val < (retainedSupport m y A l q \ prior).card) :
    ∃ (k : ℕ) (cyc : Fin k → RetainedActiveComponents m y)
      (arc : ∀ i, DeficitArc m y A l (cyc i).val),
      2 ≤ k ∧ Function.Injective cyc ∧ (∀ i, cyc i ∉ D) ∧
      (∀ i, (arc i).row ∉ prior ∧ GloballyUnpaid m y A l (cyc i).val) ∧
      Function.Injective (fun i => (arc i).row) ∧
      (∀ (i j : Fin k), j.val = i.val + 1 → (arc i).target = (cyc j).val) ∧
      (∀ (i j : Fin k), i.val + 1 = k → j.val = 0 → (arc i).target = (cyc j).val) := by
  classical
  let T := {q : RetainedActiveComponents m y // q ∉ D}
  let _ : Nonempty T := ⟨⟨Classical.choose hne,Classical.choose_spec hne⟩⟩
  have get (u : T) := deficit_target_outside_processed m y C A l hA hprim hl hln
    u.val (hdeg u.val) D prior hprior (hbad u.val u.property)
  let ar (u : T) := Classical.choose (get u)
  have har (u : T) := Classical.choose_spec (get u)
  let f (u : T) : T := ⟨⟨(ar u).target,(ar u).target_retained⟩,(har u).1⟩
  have hf (u : T) : f u ≠ u :=
    fun h => (ar u).different (congrArg (fun x : T => x.val.val) h)
  obtain ⟨x,hk,hinj⟩ := finite_successor_cycle f hf
  let k := Function.minimalPeriod f x
  let u (i : Fin k) : T := f^[i.val] x
  let cyc (i : Fin k) := (u i).val
  have hci : Function.Injective cyc := fun _ _ e => hinj (Subtype.ext e)
  let aa (i : Fin k) : DeficitArc m y A l (cyc i).val := ar (u i)
  refine ⟨k,cyc,aa,hk,hci,fun i => (u i).property,fun i => (har (u i)).2,?_,?_,?_⟩
  · intro i j e
    by_contra hn
    exact distinct_deficit_sources_distinct_witness m y C A l _ _
      (fun h => hn (hci (Subtype.ext h))) (aa i) (aa j) e
  · intro i j h
    have hstep : f (u i) = u j := by
      change f (f^[i.val] x) = f^[j.val] x
      rw [h, Nat.add_comm, Function.iterate_add_apply]
      rfl
    exact congrArg (fun v : T => v.val.val) hstep
  · intro i j hi hj
    have hstep : f (u i) = u j := by
      change f (f^[i.val] x) = f^[j.val] x
      rw [hj, Function.iterate_zero, id_eq]
      have he := Function.isPeriodicPt_minimalPeriod f x
      change f^[k] x = x at he
      rw [← hi, Nat.add_comm, Function.iterate_add_apply] at he
      exact he
    exact congrArg (fun v : T => v.val.val) hstep

noncomputable local instance retainedComponentDecEq :
    DecidableEq (RetainedActiveComponents m y) := Classical.decEq _

noncomputable local instance canonicalRowsDecEqR16 :
    DecidableEq (CanonicalRows m y) := Classical.decEq _

noncomputable def actualScheduledRows (D : Finset (RetainedActiveComponents m y)) :
    Finset (CanonicalRows m y) := scheduledRows (retainedSupport m y A l) D

noncomputable def actualScheduledSpace (D : Finset (RetainedActiveComponents m y)) :
    Submodule K (CanonicalRows m y → K) := scheduledSpace (retainedSpace m y A l) D

noncomputable def actualComponentBudget (q : RetainedActiveComponents m y) : ℕ :=
  positionBudget m y q.val.val

def ActualPaidBatch (D B : Finset (RetainedActiveComponents m y)) : Prop :=
  B.Nonempty ∧ Disjoint D B ∧
    (actualScheduledRows m y A l (D ∪ B) \ actualScheduledRows m y A l D).card +
      2 * Module.finrank K (actualScheduledSpace m y A l D) ≤
        2 * Module.finrank K (actualScheduledSpace m y A l (D ∪ B)) +
        ∑ q ∈ B, actualComponentBudget m y q

include C in
/-- Once an all-deficit stage is paid by a batch, no further rank accounting
is needed: both individually paid stages and batch stages use the same image. -/
theorem actual_global_payment_of_cycle_batches (hA : Function.Injective A)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (a : S) (ha : StaticSelected m y a)
    (batch : ∀ D : Finset (RetainedActiveComponents m y), D ≠ Finset.univ →
      (∀ q : RetainedActiveComponents m y, q ∉ D →
        2 * newResponseRank m y A l q.val.val
          (retainedSupport m y A l q \ actualScheduledRows m y A l D) +
          actualComponentBudget m y q <
          (retainedSupport m y A l q \ actualScheduledRows m y A l D).card) →
        ∃ B, ActualPaidBatch m y A l D B) :
    Fintype.card (CanonicalRows m y) ≤
      2 * Module.finrank K (compressedResidualCore m y C A l (allTripleRoots m y)).range +
        ∑ q : RetainedActiveComponents m y, actualComponentBudget m y q := by
  have hcur := global_rank_payment_of_batches (retainedSupport m y A l)
    (retainedSpace m y A l) (actualComponentBudget m y) (by
      intro D hD
      by_cases hbad : ∀ q : RetainedActiveComponents m y, q ∉ D →
        2 * newResponseRank m y A l q.val.val
          (retainedSupport m y A l q \ actualScheduledRows m y A l D) +
          actualComponentBudget m y q <
          (retainedSupport m y A l q \ actualScheduledRows m y A l D).card
      · exact batch D hD hbad
      · push Not at hbad
        obtain ⟨q,hq,hpay⟩ := hbad
        apply scheduled_paid_singleton (retainedSupport m y A l) (retainedSpace m y A l)
          (actualComponentBudget m y) (retainedSpace_zero_off_support m y A l) D q hq
        rw [retained_map_rank_eq]
        exact hpay)
  have hr : scheduledRows (retainedSupport m y A l) Finset.univ = Finset.univ := by
    ext i
    constructor
    · intro _
      exact Finset.mem_univ i
    · intro _
      obtain ⟨q,hq⟩ := retained_support_covers_all_rows m y C A l hA hl hln a ha i
      exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ q,hq⟩
  have he : scheduledSpace (retainedSpace m y A l) Finset.univ ≤
      (compressedResidualCore m y C A l (allTripleRoots m y)).range :=
    Finset.sup_le (fun q _ => retainedSpace_le_compressed_core m y C A l hA q)
  have hm := Submodule.finrank_mono he
  rw [hr,Finset.card_univ] at hcur
  exact hcur.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) _)

end ActualSchedule
#print axioms finite_successor_cycle
#print axioms global_rank_payment_of_batches
#print axioms scheduled_paid_singleton
#print axioms retained_map_rank_eq
#print axioms retainedSpace_zero_off_support
#print axioms retainedSpace_le_compressed_core
#print axioms retained_support_covers_all_rows
#print axioms deficit_target_outside_processed
#print axioms actual_remaining_deficit_cycle
#print axioms actual_global_payment_of_cycle_batches
end
end StrictHeronHall

