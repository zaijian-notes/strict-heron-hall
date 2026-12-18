import StrictHeronHallR3

/-! Close the arithmetic and the F=0 branch independently of the geometric
    compression stage. The open stationary-core exclusion is an explicit premise. -/
open scoped BigOperators
open MvPolynomial
namespace StrictHeronHall

/-- The integer arithmetic at the end of the strict Hall paper after the
    combined rank count has no zero-budget circle loss. -/
theorem terminal_rank_budget_contradiction
    (n F R H Δ i t c V m j B C d p P U : ℤ)
    (hU : 0 ≤ U) (hΔ : 0 ≤ Δ)
    (hF : F = R + H + Δ)
    (ht : t = c - F - Δ)
    (hV : V = n - F - i - 2 * c)
    (hm : m = i - j)
    (hBC : B + C = n - 3 * R - 2 * H - 3 * Δ)
    (hp : B + m - d ≤ 2 * p)
    (hP : C + d - V - H + j ≤ 2 * P)
    (hRank : U + p + P ≤ i + t - 1) : False := by
  omega

section NoStatic
variable {V : Type*} [DecidableEq V]

theorem minimal_is_trivalent_of_empty_stationary
    (S : Finset (Finset V)) (m : S → Finset V)
    (htri : ∀ f ∈ S, f.card = 3)
    (hi : Function.Injective m) (hm : ∀ f : S, m f ∈ faceEdges f.1)
    (hd : Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U)
    (y l : S → MvPolynomial (Finset V) ℚ) (hln : ∀ f, l f ≠ 0)
    (hl : Matrix.mulVec (fun g f : S => jacobian faceEdges f.1 (m g)) l = 0)
    (hbudget : ∀ e, Finset.univ.sup (fun f : S => degreeOf e (l f)) +
      Finset.univ.sup (fun f : S => degreeOf e (y f)) ≤ localEdgeDegree faceEdges S e)
    (hF : stationaryChosenEdges m y = ∅) :
    ∀ e ∈ neighbors faceEdges S, localEdgeDegree faceEdges S e = 3 := by
  classical
  have hcount := stationary_count_identity S m htri hi hm hd hmin y l hln hl hbudget
  simp [hF] at hcount
  have hR : (rowsWithUnused S m).card = 0 := by omega
  have hH : highChosenSurplus S m = 0 := by omega
  have hRU := two_unused_le_two_chosen S m htri hi hm hd hmin
  rw [← rowsWithUnused_eq_two_chosen S m htri hi hm hd hmin, hR] at hRU
  have hU : (unusedEdges S m).card = 0 := by omega
  have hU' := Finset.card_eq_zero.mp hU
  have hstat := twice_chosen_subset_stationary S m htri hi hm hd hmin y l hln hl hbudget
  intro e he
  have hsel : e ∈ chosenEdges m := by
    by_contra h
    have hx : e ∈ unusedEdges S m := Finset.mem_sdiff.mpr ⟨he,h⟩
    rw [hU'] at hx
    exact Finset.notMem_empty e hx
  have hlow := all_chosen_degree_at_least_two S m hi hm hd hmin e hsel
  have hne : localEdgeDegree faceEdges S e ≠ 2 := by
    intro hh
    have hm2 : e ∈ twiceChosenEdges S m := Finset.mem_filter.mpr ⟨hsel,hh⟩
    have hx := hstat hm2
    rw [hF] at hx
    exact Finset.notMem_empty e hx
  have hhigh : localEdgeDegree faceEdges S e - 3 ≤ highChosenSurplus S m := by
    unfold highChosenSurplus
    exact Finset.single_le_sum (fun f _ => Nat.zero_le (localEdgeDegree faceEdges S f - 3)) hsel
  omega

/-- Exact explicit interface for the remaining stationary-core exclusion.
    No instance or axiom of this proposition is declared here. -/
def ExcludeStationaryCore (V : Type*) [DecidableEq V] : Prop :=
  ∀ (S : Finset (Finset V)) (_ : S.Nonempty) (m : S → Finset V),
    (∀ f ∈ S, f.card = 3) →
    Function.Injective m → (∀ f : S, m f ∈ faceEdges f.1) →
    (Matrix.det (fun f g : S => jacobian faceEdges f.1 (m g)) = 0) →
    (∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U) →
    ∀ y l : S → MvPolynomial (Finset V) ℚ,
      (∀ f, y f ≠ 0 ∧ l f ≠ 0) →
      PrimitivePolyVector y → PrimitivePolyVector l →
      (Matrix.mulVec (fun f g : S => jacobian faceEdges f.1 (m g)) y = 0) →
      (Matrix.mulVec (fun g f : S => jacobian faceEdges f.1 (m g)) l = 0) →
      (∀ e, Finset.univ.sup (fun f : S => degreeOf e (l f)) +
        Finset.univ.sup (fun f : S => degreeOf e (y f)) ≤ localEdgeDegree faceEdges S e) →
      stationaryChosenEdges m y = ∅

/-- All reductions outside the stationary-core contradiction are end-to-end.
    This remains conditional on establishing that exclusion theorem. -/
theorem strict_triangle_hall_of_exclude_stationary (h : ExcludeStationaryCore V) :
    StrictTriangleHallStatement V := by
  classical
  intro B hne htri hHall
  apply strict_generic_of_minimal_trivalent faceEdges B hne
    (fun f hf => faceEdges_card (htri f hf)) hHall
  intro S hSB hbad hmin
  obtain ⟨hS,m,hi,hm,hd⟩ := hbad
  obtain ⟨a,ha⟩ := hS
  let k : S := ⟨a,ha⟩
  have hmin' : ∀ U ⊆ S, U.card < S.card → ¬ SingularMatchedOn faceEdges U :=
    fun U hUS hlt hb => (Nat.not_le_of_lt hlt) (hmin U (hUS.trans hSB) hb)
  have ht : ∀ f ∈ S, f.card = 3 := fun f hf => htri f (hSB hf)
  obtain ⟨_,y,l,_,hn,hpy,hpl,hy,hl,_,hbudget⟩ :=
    primitive_kernels_and_degree_budget faceEdges S m k hi hm hd hmin'
  have hF := h S ⟨a,ha⟩ m ht hi hm hd hmin' y l hn hpy hpl hy hl hbudget
  exact minimal_is_trivalent_of_empty_stationary S m ht hi hm hd hmin' y l
    (fun i => (hn i).2) hl hbudget hF

end NoStatic
#print axioms terminal_rank_budget_contradiction
#print axioms minimal_is_trivalent_of_empty_stationary
#print axioms strict_triangle_hall_of_exclude_stationary
end StrictHeronHall

