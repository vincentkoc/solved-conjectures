import CunninghamJonesGridBudget
import CunninghamJonesParameterLacunarity

/-! The dyadic gaps between exceptional Jones parameters bound their total
bit budget. Intervals (t,2t] attached to distinct such parameters are disjoint. -/
namespace CunninghamChain.JonesOrderGrid
open Finset JonesParameterGap
open scoped Classical
noncomputable section

def active (T : ℕ) := (range (T+1)).filter exceptional

theorem parameter_mass (T : ℕ) : ∑ t∈active T,t ≤ 2*T := by
  let cell := fun t : ℕ => Ioc t (2*t)
  have split : (active T : Set ℕ).PairwiseDisjoint cell := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro x xa xb
    have ea := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2
    have ia := mem_Ioc.mp xa
    have ib := mem_Ioc.mp xb
    rcases lt_or_gt_of_ne ne with h|h
    · have := exceptional_gap ea eb h
      omega
    · have := exceptional_gap eb ea h
      omega
  have sub : (active T).biUnion cell ⊆ Icc 1 (2*T) := by
    intro x hx
    obtain ⟨t,ht,mem⟩ := mem_biUnion.mp hx
    have bound := mem_range.mp (mem_filter.mp ht).1
    have := mem_Ioc.mp mem
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have size (t : ℕ) : (cell t).card=t := by simp [cell,Nat.card_Ioc];omega
  have result := card_le_card sub
  simpa only [card_biUnion split,size,Nat.card_Icc,add_tsub_cancel_right] using result

def ramified (m : ℕ) := m.primeFactors ∪ m.totient.primeFactors

theorem prime_factor_card {m L : ℕ} (pos : 0 < m) (bd : m ≤ 2^L) :
    m.primeFactors.card ≤ 2*L := by
  apply le_trans _ (prime_bit_sum pos bd)
  calc
    _ = ∑ _p∈m.primeFactors,1 := by simp
    _ ≤ _ := sum_le_sum fun _ _ => Nat.le_add_left 1 _

theorem ramified_card {m L : ℕ} (pos : 0 < m) (bd : m ≤ 2^L) :
    (ramified m).card ≤ 4*L := by
  have a := prime_factor_card pos bd
  have b := prime_factor_card (Nat.totient_pos.mpr pos) ((Nat.totient_le m).trans bd)
  exact (card_union_le ..).trans (by omega)

theorem parameter_size {t : ℕ} (ht : 3 ≤ t) (odd : Odd t) :
    6 ≤ jonesConstant t ∧ jonesConstant t ≤ 2^t ∧ jonesConstant t%4=2 := by
  have div : 3 ∣ 2^t+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have eq := Nat.div_mul_cancel div
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have tw : 2∣2^t := dvd_pow_self 2 (by omega)
  obtain ⟨x,hx⟩ := tw
  unfold jonesConstant
  omega

#print axioms parameter_mass
#print axioms ramified_card
#print axioms parameter_size
end
end CunninghamChain.JonesOrderGrid
