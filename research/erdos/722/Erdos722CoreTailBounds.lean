import Erdos722UnmarkedCoreTails

/-! # Global count estimates for the common core of an unmarked class -/
namespace Erdos722.UnmarkedClassLaw
open ConjugacyCensus
noncomputable section

theorem global_class_bounds (n : ℕ) :
    (n-21)^5≤1440*Nat.card (Slice n) ∧ 1440*Nat.card (Slice n)≤(n+51)^5 := by
  have fit : 21≤n+21 := by omega
  let d := n+21
  let (r : Residues) : Finite (Simplex ((d-residueWeight r)/6)) :=
    Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin 6) _)
  let (r : Residues) : Finite (Bucket d r) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (Slice d) := Finite.of_equiv _ (buckets d).symm
  have h := Nat.card_le_card_of_injective (fun p : CoreTail (n+21) 21 => p.val) Subtype.val_injective
  rw [core_tail_card,if_pos fit,show n+21-21=n by omega] at h
  constructor
  · by_cases hn : 21≤n
    · exact (class_bounds hn).1
    · rw [Nat.sub_eq_zero_of_le (by omega)];simp
  · calc 1440*Nat.card (Slice n) ≤ 1440*Nat.card (Slice (n+21)) := Nat.mul_le_mul_left _ h
         _ ≤ _ := (class_bounds fit).2

theorem core_tail_bounds (d k : ℕ) :
    (d-k-21)^5≤1440*Nat.card (CoreTail d k) ∧
      1440*Nat.card (CoreTail d k)≤(d-k+51)^5 := by
  rw [core_tail_card]
  split_ifs with hk
  · exact global_class_bounds _
  · simp [Nat.sub_eq_zero_of_le (show d≤k by omega)]

#print axioms global_class_bounds
#print axioms core_tail_bounds
end
end Erdos722.UnmarkedClassLaw
