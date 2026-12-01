import Green51FrobeniusWordPresence

/-! # the rank law and exact cover criterion for moving Frobenius shears -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs Green51PunctureUnions
open scoped Classical Pointwise

namespace Green51FrobeniusCubicOrbit

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem affine_frequencies (m : ℕ) (card : Fintype.card K=2^m) (s : ℕ) (room : 2*s+6*Nat.sqrt m ≤ m)
    (hm : 2 ≤ m) (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) (w : I → F) :
    |frequency (fun i => polynomial (u i) (b i) (z i) e) w-
      (if w-parityVector K I∈(modelMap u b).range then 1/(2:ℝ)^Module.finrank F (modelMap u b).range else 0)| ≤
      1/((2:ℝ)^m-1)+2/(2:ℝ)^s := by
  rw [←image_mass]
  exact frequency_bound m card s room hm u b z nu e w

theorem physical_zero (f : I → K → K) :
    0 < frequency f 0 ↔ ∃ p : K×K,p.1≠0 ∧ ∀ i,p∉graph (f i)+graph (f i) := by
  classical
  have cq : (1:ℝ)<Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have den : 0<((Fintype.card K:ℝ)-1)*(Fintype.card K:ℝ) := by positivity
  rw [frequency,div_pos_iff_of_pos_right den,Nat.cast_pos,Finset.card_pos]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨nh,hw⟩ := (mem_kept _ _ _).mp hp
    refine ⟨p,nh,fun i hit => ?_⟩
    have at_i := congrFun hw i
    simpa [membershipWord,hit] using at_i
  · rintro ⟨p,nh,missing⟩
    refine ⟨p,(mem_kept _ _ _).mpr ⟨nh,?_⟩⟩
    funext i
    simp [membershipWord,missing i]

theorem omission_iff (m : ℕ) (card : Fintype.card K=2^m) (room : 2*(Fintype.card I+3)+6*Nat.sqrt m ≤ m)
    (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) :
    (∃ p : K×K,p.1≠0 ∧ ∀ i,p∉graph (polynomial (u i) (b i) (z i) e)+graph (polynomial (u i) (b i) (z i) e)) ↔
      -parityVector K I∈(modelMap u b).range := by
  rw [←physical_zero]
  simpa only [zero_sub] using word_present m card room u b z nu e 0

theorem odd_omission (m : ℕ) (dim : Module.finrank F K=m) (odd : Odd m)
    (room : 2*(Fintype.card I+3)+6*Nat.sqrt m ≤ m) (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) :
    ∃ p : K×K,p.1≠0 ∧ ∀ i,p∉graph (polynomial (u i) (b i) (z i) e)+graph (polynomial (u i) (b i) (z i) e) := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  apply (omission_iff m card room u b z nu e).mpr
  have parity : parityVector K I=0 := by
    funext i
    change Algebra.trace F K 1+1=0
    rw [Green51CubicOmissions.odd_trace dim odd,CharTwo.add_self_eq_zero]
  rw [parity,neg_zero]
  exact Submodule.zero_mem _

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.affine_frequencies
#print axioms Green51FrobeniusCubicOrbit.physical_zero
#print axioms Green51FrobeniusCubicOrbit.omission_iff
#print axioms Green51FrobeniusCubicOrbit.odd_omission
