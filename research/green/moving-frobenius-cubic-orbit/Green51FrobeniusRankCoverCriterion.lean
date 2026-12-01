import Green51FrobeniusCubicGraphCover

/-! # the effective rank needed to cover all nonvertical displacements -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs Green51PunctureUnions
open scoped Classical Pointwise

namespace Green51FrobeniusCubicOrbit

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem rank_support (m : ℕ) (card : Fintype.card K=2^m) (u b z : I → K) (nu : ∀ i,u i≠0)
    (room : 2*(Module.finrank F (modelMap u b).range+3)+6*Nat.sqrt m ≤ m) (e : ℕ) (w : I → F) :
    0 < frequency (fun i => polynomial (u i) (b i) (z i) e) w ↔ w-parityVector K I∈(modelMap u b).range := by
  have hm : 2 ≤ m := by omega
  constructor
  · intro pos
    by_contra off
    let j := e+m-2
    have eq : j+2=e+m := by dsimp [j];omega
    have zero := off_image u b z nu j w off
    simp_rw [eq,periodic m e card] at zero
    linarith
  · intro ins
    have h := affine_frequencies m card (Module.finrank F (modelMap u b).range+3) room hm u b z nu e w
    rw [if_pos ins] at h
    have close := (abs_lt.mp (h.trans_lt (row_loss room))).1
    linarith

theorem rank_omission (m : ℕ) (card : Fintype.card K=2^m) (u b z : I → K) (nu : ∀ i,u i≠0)
    (room : 2*(Module.finrank F (modelMap u b).range+3)+6*Nat.sqrt m ≤ m) (e : ℕ) :
    (∃ p : K×K,p.1≠0 ∧ ∀ i,p∉graph (polynomial (u i) (b i) (z i) e)+graph (polynomial (u i) (b i) (z i) e)) ↔
      -parityVector K I∈(modelMap u b).range := by
  rw [←physical_zero]
  simpa only [zero_sub] using rank_support m card u b z nu room e 0

theorem odd_cover_rank (m : ℕ) (dim : Module.finrank F K=m) (odd : Odd m) (u b z : I → K)
    (nu : ∀ i,u i≠0) (e : ℕ)
    (cover : ∀ p : K×K,p.1≠0 → ∃ i,p∈graph (polynomial (u i) (b i) (z i) e)+graph (polynomial (u i) (b i) (z i) e)) :
    m < 2*(Module.finrank F (modelMap u b).range+3)+6*Nat.sqrt m := by
  by_contra! room
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have parity : parityVector K I=0 := by
    funext i
    change Algebra.trace F K 1+1=0
    rw [Green51CubicOmissions.odd_trace dim odd,CharTwo.add_self_eq_zero]
  obtain ⟨p,nh,missing⟩ := (rank_omission m card u b z nu room e).mpr (by rw [parity,neg_zero];exact Submodule.zero_mem _)
  obtain ⟨i,hit⟩ := cover p nh
  exact missing i hit

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.rank_support
#print axioms Green51FrobeniusCubicOrbit.rank_omission
#print axioms Green51FrobeniusCubicOrbit.odd_cover_rank
