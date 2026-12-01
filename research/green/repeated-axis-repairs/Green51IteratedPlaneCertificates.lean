import Green51SparseOmissionContraction

/-! # Exact small roots after finitely many pairs of directions -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51RepeatedAxes

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

theorem iterated_budget (D : Finset (K × K)) (zero : 0 ∉ D) (t : ℕ) (i : ℕ) (it : i ≤ t) :
    ∃ W : Finset (K × K),W.card ≤ 2*i*Fintype.card K ∧ Disjoint (W+W) D ∧
      (holes D W).card * (Fintype.card K)^i ≤ (4*t*D.card)^i * (Fintype.card K)^2 := by
  let q := Fintype.card K
  induction i with
  | zero =>
    refine ⟨∅,by simp,by simp,?_⟩
    have c := card_le_univ (holes D (∅ : Finset (K × K)))
    simpa only [pow_zero,mul_one,one_mul,pow_two,Fintype.card_prod] using c
  | succ i ih =>
    obtain ⟨W,cw,safe,loss⟩ := ih (by omega)
    obtain ⟨C,_,cc,clean,cut⟩ := contract D W zero safe i cw
    refine ⟨C,cc,clean,?_⟩
    have fac : 4*(i+1)*D.card ≤ 4*t*D.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ it)
    have lower := cut.trans (Nat.mul_le_mul_right _ fac)
    change (holes D C).card*q^(i+1) ≤ (4*t*D.card)^(i+1)*q^2
    calc _ = ((holes D C).card*q)*q^i := by ring
         _ ≤ ((4*t*D.card)*(holes D W).card)*q^i := Nat.mul_le_mul_right _ lower
         _ = (4*t*D.card)*((holes D W).card*q^i) := by ring
         _ ≤ (4*t*D.card)*((4*t*D.card)^i*q^2) := Nat.mul_le_mul_left _ loss
         _ = _ := by ring

theorem repeated_plane (D : Finset (K × K)) (zero : 0 ∉ D) (t : ℕ)
    (small : (4*t*D.card)^t * (Fintype.card K)^2 < (Fintype.card K)^t) :
    ∃ W : Finset (K × K),W+W=Dᶜ ∧ W.card ≤ 2*t*Fintype.card K := by
  obtain ⟨W,cost,safe,loss⟩ := iterated_budget D zero t t le_rfl
  have empty : holes D W=∅ := by
    apply card_eq_zero.mp
    by_contra! non
    have h := Nat.mul_le_mul_right ((Fintype.card K)^t) (show 1 ≤ (holes D W).card by omega)
    rw [one_mul] at h
    exact (not_lt_of_ge (h.trans loss)) small
  refine ⟨W,Subset.antisymm (fun x hx => mem_compl.mpr (disjoint_left.mp safe hx)) ?_,cost⟩
  intro x hx
  by_contra miss
  have h : x ∈ holes D W := mem_sdiff.mpr ⟨hx,miss⟩
  rw [empty] at h
  exact notMem_empty x h

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.iterated_budget
#print axioms Green51RepeatedAxes.repeated_plane
