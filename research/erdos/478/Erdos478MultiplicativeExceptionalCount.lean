import Erdos478UniformPowerObstruction
import Erdos478AffineBoxPrimeWeight

/-! Across all primes, the number with a bounded nonzero multiplicative
relation is O(B^(s+1)) at fixed dimension and gap cutoff. -/
namespace Erdos478.MultiplicativeErasures
open Finset AffineEndpointSets
open scoped Classical
noncomputable section

theorem prime_factor_count {n C H : ℕ} (pos : 0<n) (ht : n≤C^H) :
    n.primeFactors.card≤C*H := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    _=∏ _∈n.primeFactors,2 := by simp
    _≤∏ p∈n.primeFactors,p := prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _≤n := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd n)
    _≤C^H := ht
    _≤(2^C)^H := Nat.pow_le_pow_left C.lt_two_pow_self.le _
    _=_ := (pow_mul ..).symm

theorem short_relation_count (s K : ℕ) : ∃ C : ℕ,∀ B (P : Finset ℕ),
    (∀ p∈P,p.Prime ∧ ShortRelation s K p B) → P.card≤C*(B+1)^(s+1) := by
  obtain ⟨V,c,_,pos,ht,divides⟩ := uniform_word_obstruction s K
  refine ⟨2^s*c,?_⟩
  intro B P all
  let E := (weightsBox s B).erase 0
  have cover : P⊆E.biUnion (fun a => (V a).primeFactors) := by
    intro p hp
    obtain ⟨pr,ex⟩ := all p hp
    obtain ⟨a,nz,small,dv⟩ := divides p B pr ex
    exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨nz,Fintype.mem_piFinset.mpr (fun i =>
      mem_Icc.mpr (by have := small i;omega))⟩,Nat.mem_primeFactors.mpr ⟨pr,dv,(pos a nz).ne'⟩⟩
  have box : (weightsBox s B).card=(2*B+1)^s := by
    rw [weightsBox,Fintype.card_piFinset_const,Int.card_Icc]
    congr 1;omega
  calc
    _≤(E.biUnion (fun a => (V a).primeFactors)).card := card_le_card cover
    _≤∑ a∈E,(V a).primeFactors.card := card_biUnion_le
    _≤∑ _∈E,c*(B+1) := by
      apply sum_le_sum
      intro a ha
      have zz := mem_erase.mp ha
      apply prime_factor_count (pos _ zz.1) (ht _ _ ?_)
      intro i
      have lohi := mem_Icc.mp (Fintype.mem_piFinset.mp zz.2 i)
      omega
    _=E.card*(c*(B+1)) := by simp
    _≤(2*(B+1))^s*(c*(B+1)) := Nat.mul_le_mul_right _
      ((card_erase_le ..).trans (box ▸ Nat.pow_le_pow_left (by omega) _))
    _=_ := by rw [mul_pow,pow_succ];ring

#print axioms prime_factor_count
#print axioms short_relation_count
end
end Erdos478.MultiplicativeErasures
