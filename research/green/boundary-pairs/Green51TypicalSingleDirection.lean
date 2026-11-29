import Green51CrossingHyperplanes
import Green51BinomialError

/-! # Most exceptional rows have one missing sum and a small outside part -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Finset Green51ProfileLaws Green51EventCounts Green51DirectionCounts Green51MatchingProfiles Green51HyperplaneRoots
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

noncomputable def missing (B : Finset V) := hits (dirs V) miss B

omit [Module F V] in
theorem mem_missing (B : Finset V) (u : V) : u ∈ missing B ↔ u≠0 ∧ u∉B+B := by
  have step (P : V → Finset V → Prop) : u ∈ hits (dirs V) P B ↔ u∈dirs V ∧ P u B := by
    simp [hits]
  unfold missing
  rw [step]
  simp [dirs,miss]

theorem small_row (large : 1<Fintype.card V) (B : Finset V) (bad : B ∈ badPatterns V) :
    B.card ≤ Fintype.card V / 2 := by
  classical
  obtain ⟨u,h⟩ := (hit_row large B).2 (Or.inr bad)
  obtain ⟨hu,missed⟩ := (mem_missing B u).1 h
  have ct := matching_profile u hu B.card
  by_contra! big
  rw [Nat.choose_eq_zero_of_lt big,zero_mul,card_eq_zero] at ct
  have yes : B∈slice u B.card := by simp [slice,missed]
  simp [ct] at yes

theorem sole_missing (B : Finset V) (bad : B∈badPatterns V) (one : (missing B).card=1) :
    ∃ u:V, u≠0 ∧ B+B=univ.erase u := by
  classical
  obtain ⟨u,step⟩ := card_eq_one.mp one
  have yes : u∈missing B := step.symm ▸ mem_singleton_self _
  obtain ⟨hu,missed⟩ := (mem_missing B u).1 yes
  have ne : B≠∅ := fun eq => (mem_filter.mp bad).2 ((hyperplane_recognition B).2 (Or.inl eq))
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr ne
  have zero : (0:V)∈B+B := by simpa only [ZModModule.add_self] using add_mem_add hz hz
  refine ⟨u,hu,?_⟩
  ext v
  simp only [mem_erase,mem_univ,and_true]
  constructor
  · exact fun mem eq => missed (eq ▸ mem)
  · intro neq
    by_contra fail
    have h := (mem_missing B v).2 ⟨fun eq => fail (eq.symm ▸ zero),fail⟩
    exact neq (mem_singleton.mp (step ▸ h))

noncomputable def goodRows (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] :
    Finset (Finset V) := (badPatterns V).filter fun B => (missing B).card=1 ∧ B.card+1<Fintype.card V/2

theorem multiple (q : ℕ) (sz : Fintype.card V=8*q) :
    (univ.filter fun B : Finset V => 2≤(missing B).card).card ≤ (8*q-1).choose 2 * 7^(2*q) := by
  have eq := second q sz
  have dirsCard : (dirs V).card=8*q-1 := by simp [dirs,card_erase_of_mem,sz]
  rw [←dirsCard,←eq,moment,total_by_point,card_filter]
  apply sum_le_sum
  intro B _
  split_ifs with h
  · exact Nat.choose_pos h
  · exact Nat.zero_le _

theorem near_top_weight (m : ℕ) : weight m {m-1,m} ≤ (m+1)*2^m := by
  classical
  by_cases hm : m=0
  · simp [weight,hm]
  have up : m-1≠m := by omega
  rw [weight,Finset.sum_pair up,Nat.choose_self,one_mul,Nat.choose_symm (by omega : 1≤m)]
  rw [Nat.choose_one_right,Nat.add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) (by omega))) _

theorem clean_mass (q : ℕ) (sz : Fintype.card V=8*q) :
    (badPatterns V).card ≤ (goodRows V).card + (8*q-1).choose 2 * 7^(2*q) +
      (8*q-1)*((4*q+1)*2^(4*q)) := by
  classical
  have nz : 0<Fintype.card V := Fintype.card_pos
  have large : 1<Fintype.card V := by omega
  let K : Finset ℕ := {4*q-1,4*q}
  let M := univ.filter fun B : Finset V => 2≤(missing B).card
  have sub : badPatterns V ⊆ (goodRows V ∪ M) ∪ badRows V K := by
    intro B hb
    have non := (hit_row large B).2 (Or.inr hb)
    have pos : 0<(missing B).card := card_pos.mpr non
    by_cases multi : 2≤(missing B).card
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,multi⟩))
    by_cases thin : B.card+1<Fintype.card V/2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb,by omega,thin⟩))
    · have bound := small_row large B hb
      have hK : B.card∈K := by simp only [K,mem_insert,mem_singleton]; omega
      exact mem_union_right _ (mem_filter.mpr ⟨hb,hK⟩)
  have a := (card_le_card sub).trans (card_union_le ..)
  have b := card_union_le (goodRows V) M
  have c := multiple q sz
  have h : (badRows V K).card ≤ (8*q-1)*weight (4*q) K := by
    have h := (histogram q sz K).1
    omega
  have e := h.trans (Nat.mul_le_mul_left (8*q-1) (near_top_weight (4*q)))
  change M.card ≤ _ at c
  omega
end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.missing
#print axioms Green51BoundaryPairs.mem_missing
#print axioms Green51BoundaryPairs.small_row
#print axioms Green51BoundaryPairs.sole_missing
#print axioms Green51BoundaryPairs.goodRows
#print axioms Green51BoundaryPairs.multiple
#print axioms Green51BoundaryPairs.near_top_weight
#print axioms Green51BoundaryPairs.clean_mass
