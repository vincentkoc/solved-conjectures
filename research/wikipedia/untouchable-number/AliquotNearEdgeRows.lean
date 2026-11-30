import AliquotPrimeGapPacking

/-! Counting distinct odd outputs with an extremal preimage near the quadratic bound. -/
namespace UntouchableNumber.InverseEdge

open Finset

noncomputable def edgeRows (N H : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (2*N) (4*N+1)).filter fun m => Odd m ∧ ∃ z,
    IsGreatest {n : ℕ | aliquot n=m} z ∧
    4*z ≤ (m-1)^2 ∧ (m-1)^2 ≤ 4*z+H^2

theorem row_supply (P : Finset ℕ) {N H : ℕ} (large : 64 ≤ N)
    (inside : ∀ p ∈ P, N < p ∧ p ≤ 2*N ∧ p.Prime) :
    ∃ b : ℕ, P.card ≤ (edgeRows N H).card+b+1 ∧ b*H ≤ N := by
  classical
  obtain ⟨b,count,bound⟩ := gap_packing (H:=H) P inside
  refine ⟨b,?_,bound⟩
  have transfer : (shortStarts P N H).card ≤ (edgeRows N H).card := by
    apply card_le_card_of_injOn (fun p => p+following p+1)
    · intro p h
      change p+following p+1 ∈ edgeRows N H
      obtain ⟨mem,short⟩ := mem_filter.mp h
      obtain ⟨pp,cap⟩ := mem_filter.mp mem
      obtain ⟨pn,p2,prime⟩ := inside p pp
      obtain ⟨next,order⟩ := following_spec p
      have big : 64 ≤ p := by omega
      have greatest := consecutive_max prime next order (fun _ => following_min) big
      obtain ⟨a,pa⟩ := prime.odd_of_ne_two (by omega)
      obtain ⟨c,qc⟩ := next.odd_of_ne_two (by omega)
      have gap : following p-p ≤ H := by omega
      have delta := Nat.sub_add_cancel order.le
      have form : 4*(p*following p)+(following p-p)^2=(p+following p)^2 := by
        nlinarith [congrArg (fun z : ℕ => z^2) delta,
          congrArg (fun z : ℕ => z*p) delta]
      have power := Nat.pow_le_pow_left gap 2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,⟨a+c+1,by omega⟩,p*following p,
        greatest,by simpa only [Nat.add_sub_cancel] using (show 4*(p*following p) ≤ (p+following p)^2 by omega),
        by simpa only [Nat.add_sub_cancel] using (show (p+following p)^2 ≤ 4*(p*following p)+H^2 by omega)⟩
    · intro p _ q _ eq
      change p+following p+1=q+following q+1 at eq
      rcases lt_trichotomy p q with lt|h|lt
      · have := following_mono lt.le
        omega
      · exact h
      · have := following_mono lt.le
        omega
  omega

#print axioms UntouchableNumber.InverseEdge.row_supply

end UntouchableNumber.InverseEdge
