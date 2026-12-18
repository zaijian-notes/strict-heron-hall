import StrictHeronHallR16

open scoped BigOperators
namespace StrictHeronHall
noncomputable section

section OrderedBatch
variable {I Row K : Type*} [LinearOrder I] [Fintype Row] [DecidableEq Row] [Field K]

/-- On a single ordered batch, each row counts once, and each projected
rank genuinely increases the accumulated rank, including its baseline. -/
theorem ordered_batch_accounting (supp : I → Finset Row)
    (J : I → Submodule K (Row → K)) (prior : Finset Row)
    (H : Submodule K (Row → K)) (P : Finset I)
    (hH : ∀ u ∈ H, ∀ i ∉ prior, u i = 0)
    (hJ : ∀ q u, u ∈ J q → ∀ i ∉ supp q, u i = 0) :
    let fresh := fun q => supp q \ (prior ∪ (P.filter (· < q)).biUnion supp)
    (∑ q ∈ P, (fresh q).card) = ((P.biUnion supp) \ prior).card ∧
    Module.finrank K H +
      (∑ q ∈ P, Module.finrank K ((J q).map (restrictNewRows (K := K) (fresh q)))) ≤
        Module.finrank K ↥(H ⊔ P.sup J) := by
  let N (B : Finset I) (q : I) := supp q \ (prior ∪ (B.filter (· < q)).biUnion supp)
  change (∑ q ∈ P, (N P q).card) = ((P.biUnion supp) \ prior).card ∧
    Module.finrank K H + (∑ q ∈ P, Module.finrank K ((J q).map (restrictNewRows (K := K) (N P q)))) ≤
      Module.finrank K ↥(H ⊔ P.sup J)
  induction P using Finset.induction_on_max with
  | empty =>
    simp
    exact Submodule.finrank_mono le_sup_left
  | insert a B hmax ih =>
    have ha : a ∉ B := fun h => (lt_irrefl a) (hmax a h)
    have hNa : N (insert a B) a = supp a \ (prior ∪ B.biUnion supp) := by
      dsimp [N]
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl _), Finset.filter_true_of_mem hmax]
    have hNB (i : I) (hi : i ∈ B) : N (insert a B) i = N B i := by
      dsimp [N]
      rw [Finset.filter_insert, ite_eq_right (not_lt_of_ge (hmax i hi).le)]
    have hcard : ((insert a B).biUnion supp \ prior).card =
        (N (insert a B) a).card + (B.biUnion supp \ prior).card := by
      have e : (insert a B).biUnion supp \ prior =
          N (insert a B) a ∪ (B.biUnion supp \ prior) := by
        rw [hNa,Finset.biUnion_insert]
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      have hd : Disjoint (N (insert a B) a) (B.biUnion supp \ prior) := by
        rw [hNa]
        exact Finset.disjoint_left.mpr (fun i h₁ h₂ =>
          (Finset.mem_sdiff.mp h₁).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h₂).1))
      rw [e,Finset.card_union_of_disjoint hd]
    constructor
    · rw [Finset.sum_insert ha,hcard]
      congr 1
      exact (Finset.sum_congr rfl (fun i hi => congrArg Finset.card (hNB i hi))).trans ih.1
    · have hcut (u : Row → K) (hu : u ∈ H ⊔ B.sup J)
          (i : Row) (hi : i ∈ N (insert a B) a) : u i = 0 := by
        rw [hNa] at hi
        have hn := (Finset.mem_sdiff.mp hi).2
        have hle : H ⊔ B.sup J ≤ (LinearMap.proj i : (Row → K) →ₗ[K] K).ker := by
          apply sup_le
          · intro u hu
            exact LinearMap.mem_ker.mpr (hH u hu i (fun hh => hn (Finset.mem_union_left _ hh)))
          · apply Finset.sup_le
            intro q hq u hu
            exact LinearMap.mem_ker.mpr (hJ q u hu i (fun hh =>
              hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hh⟩))))
        exact LinearMap.mem_ker.mp (hle hu)
      have hstep := rank_increment_on_new_rows _ (H ⊔ B.sup J) (J a) hcut
      rw [Finset.sum_insert ha, Finset.sup_insert]
      have e : H ⊔ (J a ⊔ B.sup J) = (H ⊔ B.sup J) ⊔ J a := by ac_rfl
      rw [e]
      have eqB : (∑ q ∈ B, Module.finrank K ((J q).map (restrictNewRows (K := K) (N (insert a B) q)))) =
          ∑ q ∈ B, Module.finrank K ((J q).map (restrictNewRows (K := K) (N B q))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hNB i hi]
      rw [eqB]
      have h := ih.2
      omega

end OrderedBatch

section ActualOrderedBatch
variable {V : Type*} [DecidableEq V] {S : Finset (Finset V)}
variable (m : S → Finset V) (y : S → HP (Finset V))
variable {K : Type*} [Field K] (A : HP (Finset V) →+* K) (l : S → HP (Finset V))

local instance : DecidableEq (RetainedActiveComponents m y) := Classical.decEq _
local instance : DecidableEq (CanonicalRows m y) := Classical.decEq _

theorem actualScheduledSpace_zero_off_rows
    (D : Finset (RetainedActiveComponents m y))
    (u : CanonicalRows m y → K) (hu : u ∈ actualScheduledSpace m y A l D)
    (i : CanonicalRows m y) (hi : i ∉ actualScheduledRows m y A l D) : u i = 0 := by
  have he : actualScheduledSpace m y A l D ≤
      (LinearMap.proj i : (CanonicalRows m y → K) →ₗ[K] K).ker := by
    apply Finset.sup_le
    intro q hq v hv
    apply LinearMap.mem_ker.mpr
    apply retainedSpace_zero_off_support m y A l q v hv i
    intro h
    exact hi (Finset.mem_biUnion.mpr ⟨q,hq,h⟩)
  exact LinearMap.mem_ker.mp (he hu)

theorem actual_ordered_cycle_pays_batch
    {I : Type*} [Fintype I] [LinearOrder I] (next : I ≃ I) (last : I)
    (hk : 2 ≤ Fintype.card I)
    (hup : ∀ i, i ≠ last → i < next i) (hwrap : next last < last)
    (D : Finset (RetainedActiveComponents m y))
    (cyc : I → RetainedActiveComponents m y) (hinj : Function.Injective cyc)
    (hnD : ∀ i, cyc i ∉ D)
    (arc : ∀ i, DeficitArc m y A l (cyc i).val)
    (hnext : ∀ i, (arc i).target = (cyc (next i)).val)
    (hw : Function.Injective (fun i => (arc i).row))
    (hprior : ∀ i, (arc i).row ∉ actualScheduledRows m y A l D)
    (hs : ∀ i, (retainedSupport m y A l (cyc i)).card = actualComponentBudget m y (cyc i) + 3)
    (hpos : 0 < actualComponentBudget m y (cyc last)) :
    ActualPaidBatch m y A l D (Finset.univ.image cyc) := by
  let B := (Finset.univ : Finset I).image cyc
  let supp := retainedSupport m y A l ∘ cyc
  let J := retainedSpace m y A l ∘ cyc
  let prior := actualScheduledRows m y A l D
  let H := actualScheduledSpace m y A l D
  let b := actualComponentBudget m y ∘ cyc
  let w (i : I) := (arc i).row
  let r (i : I) := Module.finrank K ((J i).map (restrictNewRows (K := K) (cycleNewRows supp prior i)))
  have ht (i : I) : w i ∈ supp i ∧ w i ∈ supp (next i) := by
    refine ⟨(arc i).row_mem, ?_⟩
    change _ ∈ componentResponseSupport m y A l (cyc (next i)).val.val
    rw [← hnext]
    exact (arc i).target_supports
  have he (i j : I) (h : w i ∈ supp j) : j = i ∨ j = next i := by
    rcases (arc i).support_only_endpoints _ (cyc j).property h with e | e
    · exact Or.inl (hinj (Subtype.ext (Subtype.ext e)))
    · rw [hnext] at e
      exact Or.inr (hinj (Subtype.ext (Subtype.ext e)))
  have hr (i : I) (h : (cycleNewRows supp prior i).Nonempty) : 1 ≤ r i := by
    change 1 ≤ Module.finrank K ((retainedSpace m y A l (cyc i)).map
      (restrictNewRows (K := K) (cycleNewRows supp prior i)))
    rw [retained_map_rank_eq]
    by_contra! h'
    have h0 := new_response_rank_zero_no_rows m y A l (cyc i).val.val
      (cycleNewRows supp prior i) Finset.sdiff_subset (by omega)
    exact (Finset.card_ne_zero.mpr h) h0
  have hsumpos : 0 < ∑ i, b i :=
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)|>.mpr ⟨last,Finset.mem_univ _,hpos⟩
  have hpay := ordered_cycle_rank_payment next last hk hup hwrap supp prior b r w hw ht he
    hprior hs hr (fun _ => hpos)
  rw [ite_eq_right (Nat.ne_of_gt hsumpos), add_zero] at hpay
  have hacc := ordered_batch_accounting supp J prior H (Finset.univ : Finset I)
    (actualScheduledSpace_zero_off_rows m y A l D)
    (fun i => retainedSpace_zero_off_support m y A l (cyc i))
  have hrank : Module.finrank K H + (∑ i, r i) ≤
      Module.finrank K (actualScheduledSpace m y A l (D ∪ B)) := by
    have e : actualScheduledSpace m y A l (D ∪ B) = H ⊔ Finset.univ.sup J := by
      change (D ∪ B).sup (retainedSpace m y A l) = _
      rw [Finset.sup_union]
      congr 1
      exact Finset.sup_image Finset.univ cyc (retainedSpace m y A l)
    rw [e]
    exact hacc.2
  have hrows : (∑ i, (cycleNewRows supp prior i).card) =
      (actualScheduledRows m y A l (D ∪ B) \ prior).card := by
    have hss : actualScheduledRows m y A l (D ∪ B) \ prior =
        (Finset.univ.biUnion supp) \ prior := by
      change ((D ∪ B).biUnion (retainedSupport m y A l)) \ prior = _
      rw [Finset.union_biUnion, Finset.union_comm]
      change (B.biUnion (retainedSupport m y A l) ∪ prior) \ prior = _
      rw [Finset.union_sdiff_self]
      congr 1
      exact Finset.image_biUnion
    rw [hss]
    exact hacc.1
  have hb : (∑ i, b i) = ∑ q ∈ B, actualComponentBudget m y q :=
    (Finset.sum_image (s := (Finset.univ : Finset I)) (f := actualComponentBudget m y)
      hinj.injOn).symm
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hnB : B.Nonempty := by
    obtain ⟨i⟩ := hI
    exact ⟨cyc i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  refine ⟨hnB,Finset.disjoint_left.mpr ?_,?_⟩
  · intro q hq hqB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hqB
    exact hnD i hq
  · change (actualScheduledRows m y A l (D ∪ B) \ prior).card + 2 * Module.finrank K H ≤
        2 * Module.finrank K (actualScheduledSpace m y A l (D ∪ B)) + ∑ q ∈ B, actualComponentBudget m y q
    rw [← hrows, ← hb]
    omega

structure ActualDeficitCircle (k : ℕ) where
  nodes : Fin k → RetainedActiveComponents m y
  simple : Function.Injective nodes
  arrow : ∀ i, DeficitArc m y A l (nodes i).val
  successor : ∀ i, (arrow i).target = (nodes (finRotate k i)).val
  distinctRows : Function.Injective (fun i => (arrow i).row)
  unpaid : ∀ i, GloballyUnpaid m y A l (nodes i).val

def NoZeroBudgetDeficitCircle : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ circle : ActualDeficitCircle m y A l k,
    ∃ i, 0 < actualComponentBudget m y (circle.nodes i)

theorem actual_deficit_circle_positive_pays
    {n : ℕ} (hn : 1 ≤ n) (circle : ActualDeficitCircle m y A l (n+1))
    (D : Finset (RetainedActiveComponents m y))
    (hnD : ∀ i, circle.nodes i ∉ D)
    (hprior : ∀ i, (circle.arrow i).row ∉ actualScheduledRows m y A l D)
    (hs : ∀ i, (retainedSupport m y A l (circle.nodes i)).card =
      actualComponentBudget m y (circle.nodes i) + 3)
    (p : Fin (n+1)) (hp : 0 < actualComponentBudget m y (circle.nodes p)) :
    ∃ B, ActualPaidBatch m y A l D B := by
  let last := Fin.last n
  let rot := Equiv.addRight (p-last)
  have he : rot last = p := by
    change last + (p-last) = p
    abel
  have hcomm (i : Fin (n+1)) : rot (finRotate (n+1) i) = finRotate (n+1) (rot i) := by
    rw [finRotate_apply,finRotate_apply]
    change i + 1 + (p-last) = i + (p-last) + 1
    abel
  have hup (i : Fin (n+1)) (hi : i ≠ last) : i < finRotate (n+1) i := by
    rw [finRotate_apply]
    change i.val < (i+1).val
    rw [Fin.val_add_one,ite_eq_right hi]
    omega
  have hwrap : finRotate (n+1) last < last := by
    change finRotate (n+1) (Fin.last n) < Fin.last n
    rw [finRotate_last]
    exact hn
  let cyc := circle.nodes ∘ rot
  let ar (i : Fin (n+1)) : DeficitArc m y A l (cyc i).val := circle.arrow (rot i)
  have hnext (i : Fin (n+1)) : (ar i).target = (cyc (finRotate (n+1) i)).val := by
    change (circle.arrow (rot i)).target = (circle.nodes (rot (finRotate (n+1) i))).val
    rw [hcomm, circle.successor]
  have hpos : 0 < actualComponentBudget m y (cyc last) := by simpa [cyc,he] using hp
  have hcard : 2 ≤ Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin]; omega
  refine ⟨Finset.univ.image cyc, actual_ordered_cycle_pays_batch m y A l (finRotate (n+1)) last
    hcard hup hwrap D cyc (circle.simple.comp rot.injective) (fun i => hnD (rot i))
    ar hnext (circle.distinctRows.comp rot.injective) (fun i => hprior (rot i))
    (fun i => hs (rot i)) hpos⟩

variable (C : PairContext m y)
include C in
theorem actual_global_payment_of_no_zero_budget_circle (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (hdeg : ∀ (q : RetainedActiveComponents m y) (a : ActiveComponentVertices m y q.val.val),
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (a : S) (ha : StaticSelected m y a)
    (hzero : NoZeroBudgetDeficitCircle m y A l) :
    Fintype.card (CanonicalRows m y) ≤
      2 * Module.finrank K (compressedResidualCore m y C A l (allTripleRoots m y)).range +
        ∑ q : RetainedActiveComponents m y, actualComponentBudget m y q := by
  apply actual_global_payment_of_cycle_batches m y C A l hA hl hln a ha
  intro D hD hbad
  let prior := actualScheduledRows m y A l D
  have hprior : ∀ t ∈ D, retainedSupport m y A l t ⊆ prior :=
    fun t ht z hz => Finset.mem_biUnion.mpr ⟨t,ht,hz⟩
  have hne : ∃ q : RetainedActiveComponents m y, q ∉ D := by
    by_contra! h
    exact hD (Finset.eq_univ_of_forall h)
  obtain ⟨k,cyc,ar,hk,hinj,hnD,hdata,hw,hsucc,hwrap⟩ :=
    actual_remaining_deficit_cycle m y C A l hA hprim hl hln hdeg D prior hprior hne (by
      intro q hq
      convert hbad q hq using 2 <;> try rfl
      · apply congrArg (fun N : Finset (CanonicalRows m y) => 2 * newResponseRank m y A l q.val.val N)
        apply Finset.ext
        intro z
        simp only [Finset.mem_sdiff]
        rfl
      · apply Finset.ext
        intro z
        simp only [Finset.mem_sdiff]
        rfl)
  cases k with
  | zero => omega
  | succ n =>
    have hnext (i : Fin (n+1)) : (ar i).target = (cyc (finRotate (n+1) i)).val := by
      by_cases hh : i = Fin.last n
      · apply hwrap
        · subst i; rfl
        · rw [hh,finRotate_last]; rfl
      · apply hsucc
        rw [finRotate_apply, Fin.val_add_one, ite_eq_right hh]
    let circle : ActualDeficitCircle m y A l (n+1) :=
      ⟨cyc,hinj,ar,hnext,hw,fun i => (hdata i).2⟩
    obtain ⟨p,hp⟩ := hzero (n+1) hk circle
    have hs (i : Fin (n+1)) : (retainedSupport m y A l (cyc i)).card =
        actualComponentBudget m y (cyc i) + 3 :=
      (actual_unpaid_component_classification m y C A hA hprim l hl hln
        (cyc i).val (cyc i).property (hdeg (cyc i)) _ Finset.Subset.rfl (hdata i).2).2.1
    exact actual_deficit_circle_positive_pays m y A l (by omega) circle D hnD
      (fun i => (hdata i).1) hs p hp

include C in
/-- A zero-budget bad node has exactly two units of vertices plus active
surplus; together with activity this leaves only (1,1) and (2,0). -/
theorem zero_budget_deficit_node_counts (hA : Function.Injective A)
    (hprim : PrimitivePolyVector y)
    (hl : (HeronM m).transpose.mulVec l = 0) (hln : ∀ f, l f ≠ 0)
    (q : RetainedActiveComponents m y)
    (hdeg : ∀ a : ActiveComponentVertices m y q.val.val,
      3 ≤ localEdgeDegree faceEdges S (m a.val))
    (hbad : GloballyUnpaid m y A l q.val)
    (hzero : actualComponentBudget m y q = 0) :
    let v := Nat.card (ActiveComponentVertices m y q.val.val)
    let h := vertexSurplus m y q.val.val
    let N := retainedSupport m y A l q
    newResponseRank m y A l q.val.val N = 1 ∧ N.card = 3 ∧
    (rawComponentSlots m y q.val.val).card = 4 ∧
    (v = 1 ∧ h = 1 ∨ v = 2 ∧ h = 0) := by
  let N := retainedSupport m y A l q
  have hc := actual_unpaid_component_classification m y C A hA hprim l hl hln
    q.val q.property hdeg N Finset.Subset.rfl hbad
  have hz : positionBudget m y q.val.val = 0 := hzero
  have h₃ := hc.2.1
  have h₄ := hc.2.2.2.1
  rw [hz] at h₃ h₄
  have hi := Finset.card_image_iff.mpr (slotPair_injOn_used m y q.val.val N)
  have hs := Finset.card_le_card (used_slots_image_subset_raw m y C q.val.val N)
  rw [hi,hc.2.2.1,h₄] at hs
  have hcap := raw_component_cap m y C q.val hdeg
  rw [hz] at hcap
  have hraw : (rawComponentSlots m y q.val.val).card = 4 := Nat.le_antisymm hcap hs
  have hcount := raw_component_slot_count m y C q.val.val hdeg
  rw [hraw] at hcount
  have vg := (componentPairGraph_connected m y C q.val).card_vert_le_card_edgeSet_add_one
  have vg' : Nat.card (ActiveComponentVertices m y q.val.val) ≤
      (componentPairGraph m y q.val.val).edgeSet.ncard + 1 := by simpa [Set.ncard_def] using vg
  obtain ⟨e,he,hEq⟩ := q.val.property
  have hn : Nonempty (ActiveComponentVertices m y q.val.val) := ⟨⟨e,he,hEq⟩⟩
  have hv : 0 < Nat.card (ActiveComponentVertices m y q.val.val) := Nat.card_pos
  unfold positionBudget at hz
  exact ⟨hc.1,h₃,hraw,by omega⟩

end ActualOrderedBatch
#print axioms ordered_batch_accounting
#print axioms actualScheduledSpace_zero_off_rows
#print axioms actual_ordered_cycle_pays_batch
#print axioms actual_deficit_circle_positive_pays
#print axioms actual_global_payment_of_no_zero_budget_circle
#print axioms zero_budget_deficit_node_counts

end
end StrictHeronHall
