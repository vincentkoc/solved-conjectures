import LehmerTotientWitnessStructure

/-! # Bounding the next prime factor of a composite Lehmer witness -/

open Finset
namespace LehmerTotient.WitnessCounts

theorem cofactor_deficit {m : ℕ} (pos : 0 < m) :
    m.minFac*(m-m.totient) ≤ m.primeFactors.card*m := by
  classical
  let T := Ioc 0 m
  let bad := T.filter fun a ↦ ¬ m.Coprime a
  have cover : bad ⊆ m.primeFactors.biUnion (fun p ↦ T.filter (p ∣ ·)) := by
    intro a ha
    obtain ⟨mem,no⟩ := mem_filter.mp ha
    obtain ⟨p,hp,pm,pa⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pm,pos.ne'⟩,mem_filter.mpr ⟨mem,pa⟩⟩
  have cardinal := (card_le_card cover).trans (card_biUnion_le ..)
  have eqT : T = Ico 1 (1+m) := by ext a; simp [T];omega
  have good : (T.filter m.Coprime).card=m.totient := by
    rw [eqT,Nat.filter_coprime_Ico_eq_totient]
  have count := card_filter_add_card_filter_not (s:=T) m.Coprime
  rw [good] at count
  change m.totient + bad.card = T.card at count
  have tc : T.card=m := by simp [T]
  have bc : m-m.totient=bad.card := by omega
  rw [bc]
  calc
    _ ≤ m.minFac*(∑ p ∈ m.primeFactors,(T.filter (p ∣ ·)).card) :=
      Nat.mul_le_mul_left _ cardinal
    _ = ∑ p ∈ m.primeFactors,m.minFac*(m/p) := by simp [T,mul_sum,Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ _p ∈ m.primeFactors,m := by
      apply sum_le_sum
      intro p hp
      have fac := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
        (Nat.dvd_of_mem_primeFactors hp)
      exact (Nat.mul_le_mul_right _ fac).trans (Nat.mul_div_le m p)
    _ = _ := by simp

theorem next_prime_bound {d m : ℕ} (dm : IsWitness (d*m)) (hm : 1 < m) :
    m.minFac ≤ (d+1)*m.primeFactors.card := by
  obtain ⟨k,hk,eq⟩ := multiple_index dm
  have excess := cofactor_excess dm hm hk eq
  have cop := Nat.coprime_of_squarefree_mul (witness_squarefree dm)
  rw [Nat.totient_mul cop] at eq
  have mul := Nat.mul_le_mul_right m.totient excess
  have ht := Nat.totient_le m
  have sub : m-m.totient + m.totient=m := Nat.sub_add_cancel ht
  have diff : m ≤ (d+1)*(m-m.totient) := by nlinarith only [eq,mul,sub,congrArg (d*·) sub]
  have h0 := Nat.mul_le_mul_left m.minFac diff
  have h1 := Nat.mul_le_mul_left (d+1) (cofactor_deficit (by omega : 0 < m))
  apply Nat.le_of_mul_le_mul_right (c:=m) _ (by omega)
  nlinarith only [h0,h1]

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.cofactor_deficit
#print axioms LehmerTotient.WitnessCounts.next_prime_bound
