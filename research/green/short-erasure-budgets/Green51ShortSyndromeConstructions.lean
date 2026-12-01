import Green51ShortErasurePacking

/-! # Sharp finite lengths of two- and three-erasure syndrome lists -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51ShortErasureBudgets

theorem pair_syndrome_iff (n b : ℕ) :
    (∃ H : Fin n → Fin b → F, detects H 2) ↔ n+1≤2^b := by
  classical
  constructor
  · rintro ⟨H,h⟩
    exact pair_length H h
  · intro h
    let V := Fin b → F
    have count : Fintype.card {x : V // x≠0} = 2^b-1 := by
      rw [Fintype.card_subtype_compl (fun x : V => x=0)]
      simp [V,Fintype.card_fun,ZMod.card]
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin n) ≤ Fintype.card {x : V // x≠0} by rw [Fintype.card_fin,count];omega)
    exact ⟨fun i => (f i).val,(detects_two _).2 ⟨fun i => (f i).property,fun i j eq => f.injective (Subtype.ext eq)⟩⟩

theorem triple_syndrome_iff (n b : ℕ) (positive : 0<n) :
    (∃ H : Fin n → Fin (b+1) → F, detects H 3) ↔ n≤2^b := by
  classical
  constructor
  · rintro ⟨H,h⟩
    have ub := triple_length H positive h
    rw [pow_succ] at ub
    omega
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin n)≤Fintype.card (Fin b → F) by simpa [Fintype.card_fun,ZMod.card] using h)
    let H : Fin n → Fin (b+1) → F := fun i => Fin.cons 1 (f i)
    have head (i : Fin n) : H i 0=1 := by simp [H]
    have tail (i : Fin n) (j : Fin b) : H i j.succ=f i j := by simp [H]
    refine ⟨H,(detects_three H).2 ⟨(detects_two H).2 ⟨?_,?_⟩,?_⟩⟩
    · intro i eq
      have e := congrFun eq 0
      simpa [head] using e
    · intro i j eq
      apply f.injective
      funext k
      simpa only [tail] using congrFun eq k.succ
    · intro i j k eq
      have e := congrFun eq 0
      simpa [head,ZModModule.add_self] using e

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.pair_syndrome_iff
#print axioms Green51ShortErasureBudgets.triple_syndrome_iff
