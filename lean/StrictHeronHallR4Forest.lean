import StrictHeronHallR4
open scoped BigOperators
open MvPolynomial
namespace StrictHeronHall

theorem two_edges_determine_triangle {V : Type*} [DecidableEq V]
    {a b t u : Finset V} (hab : a ≠ b) (ht : t.card = 3) (hu : u.card = 3)
    (ha : a ∈ faceEdges t) (hb : b ∈ faceEdges t)
    (ha' : a ∈ faceEdges u) (hb' : b ∈ faceEdges u) : t = u := by
  obtain ⟨hat,hca⟩ := mem_faceEdges.mp ha
  obtain ⟨hbt,hcb⟩ := mem_faceEdges.mp hb
  have hu₁ : a ∪ b ⊆ t := Finset.union_subset hat hbt
  have hu₂ : a ∪ b ⊆ u := Finset.union_subset (mem_faceEdges.mp ha').1 (mem_faceEdges.mp hb').1
  have hlt : a.card < (a ∪ b).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
    intro h
    have hsub : b ⊆ a := h ▸ (Finset.subset_union_right : b ⊆ a ∪ b)
    exact hab (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hc : 3 ≤ (a ∪ b).card := by omega
  exact (Finset.eq_of_subset_of_card_le hu₁ (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le hu₂ (by omega))

/-- Algebraic forest obstruction for an alternating ratio cycle: each side of
    a transition comes from a real face. Each such face has exactly its displayed
    static edge, each cycle static edge is distinct, and the two faces at a
    transition are distinct. The latter requirements are cycle incidence data,
    not claims about the existence of a global cycle model. -/
theorem no_real_static_ratio_cycle {I V : Type*} [Fintype I] [Nonempty I]
    [DecidableEq V] (next : I ≃ I)
    (s F G a b c d : I → Finset V)
    (hs : Function.Injective s)
    (hF : ∀ i, (F i).card = 3 ∧ a i ∈ faceEdges (F i) ∧ b i ∈ faceEdges (F i))
    (hG : ∀ i, (G i).card = 3 ∧ c i ∈ faceEdges (G i) ∧ d i ∈ faceEdges (G i))
    (hFG : ∀ i, F i ≠ G i)
    (hstat : ∀ i j, F i = G j → s i = s j)
    (hab : ∀ i, a i ≠ b i) (hcd : ∀ i, c i ≠ d i)
    (ε : I → Units (MvPolynomial (Finset V) ℚ))
    (v : I → MvPolynomial (Finset V) ℚ) (hv : ∀ i, v i ≠ 0)
    (h : ∀ i, (X (a i) - X (b i)) * v i =
      ((ε i : MvPolynomial (Finset V) ℚ) * (X (c i) - X (d i))) * v (next i)) :
    False := by
  classical
  have he := cycle_product_of_responses next (fun i => X (a i) - X (b i))
    (fun i => (ε i : MvPolynomial (Finset V) ℚ) * (X (c i) - X (d i))) v hv h
  rw [Finset.prod_mul_distrib] at he
  have hed : (∏ j : I, (X (a j) - X (b j) : MvPolynomial (Finset V) ℚ)) =
      ((∏ j : I, ε j : Units (MvPolynomial (Finset V) ℚ)) :
        MvPolynomial (Finset V) ℚ) * ∏ j : I, (X (c j) - X (d j)) := by
    simpa using he
  let i : I := Classical.choice inferInstance
  obtain ⟨j,_,hpair⟩ := ratio_cycle_pair_must_repeat Finset.univ a b c d i
    (Finset.mem_univ _) (hab i) (fun j _ => hcd j) (∏ j, ε j) hed
  have h₁ : a i ∈ faceEdges (G j) := by
    have hm : a i ∈ ({c j,d j} : Finset (Finset V)) := by rw [← hpair]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm |> fun hm =>
      (show a i = c j ∨ a i = d j from by simpa using hm).elim
        (fun eq => eq.symm ▸ (hG j).2.1) (fun eq => eq.symm ▸ (hG j).2.2)
  have h₂ : b i ∈ faceEdges (G j) := by
    have hm : b i ∈ ({c j,d j} : Finset (Finset V)) := by rw [← hpair]; simp
    exact (show b i = c j ∨ b i = d j from by simpa using hm).elim
        (fun eq => eq.symm ▸ (hG j).2.1) (fun eq => eq.symm ▸ (hG j).2.2)
  have hf := two_edges_determine_triangle (hab i) (hF i).1 (hG j).1
    (hF i).2.1 (hF i).2.2 h₁ h₂
  exact hFG i ((hs (hstat i j hf)) ▸ hf)

#print axioms two_edges_determine_triangle
#print axioms no_real_static_ratio_cycle
end StrictHeronHall
