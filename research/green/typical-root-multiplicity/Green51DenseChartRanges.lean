import Green51ReciprocalAxisSeeds

/-! # A partial-chart domain at the first dyadic capacity above a prescribed cardinality -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

theorem tight_range {q : ℕ} (qp : 0<q) (d : ℕ) (large : 32*q≤d) :
    ∃ m : ℕ, 3 ≤ m ∧ q*(6+2^m)≤d ∧ d≤q*(4*2^m) ∧ q*(4*2^m)<2*d := by
  induction d,large using Nat.le_induction with
  | base =>
    exact ⟨3,by decide,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  | succ d base ih =>
    obtain ⟨m,hm,lo,hi,tw⟩ := ih
    by_cases space : d+1≤q*(4*2^m)
    · exact ⟨m,hm,by omega,space,by omega⟩
    · have endpt : d=q*(4*2^m) := by omega
      have eight := Nat.pow_le_pow_right (by decide : 0<2) hm
      have inc : 6+2^(m+1)≤4*2^m := by rw [pow_succ]; omega
      have up : q*(4*2^(m+1))=2*d := by rw [pow_succ,endpt]; ring
      refine ⟨m+1,by omega,(Nat.mul_le_mul_left q inc).trans (by omega),by omega,by omega⟩

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.tight_range
