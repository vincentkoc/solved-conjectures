import Erdos478ReductionOfSignedProducts
import Erdos478JointProductExtremizer

/-! # Equality in the joint product bound over all sufficiently large prime fields -/
namespace Erdos478.SignedProducts.JointExamples

open Finset IntegerModels

/-- Common denominator for the signed inverses of the first eight primes. -/
private def D : ℤ := 9699690
private def A : Finset ℤ := {-184294110,-164894730,-4849845,-3233230,-1939938,-570570,-510510,510510,570570,19399380,29099070,48498450,164894730,184294110}
private def B : Finset ℤ := {-184294110,-164894730,-570570,-510510,510510,570570,746130,881790,1385670,67897830,106696590,126095970,164894730,184294110}
private def M : ℤ := 33964318980692100

attribute [local instance 2000] Finset.decidableDforallFinset Finset.decidableDExistsFinset
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2500000 in
private theorem model :
    (∀ x∈A,∃ y∈A,x*y= -(D*D)) ∧ (∀ x∈B,∃ y∈B,x*y=D*D) ∧
    (∀ n∈A∪B,n≠0 ∧ |n|≤M) ∧ (∀ n∈numerators A B,|n|≤M) ∧
    (∀ n∈signedNumerators (numerators A B),|n|≤M) ∧
    (A∪B).card=20 ∧ (numerators A B).card=150 ∧ (signedNumerators (numerators A B)).card=186 := by
  decide +kernel

theorem attained_large_prime {p : ℕ} [Fact p.Prime] (large : 67928637961384200<p) :
    ∃ E O : Finset (ZMod p), Reflected E O ∧ (∀ x∈E∪O,-x≠x) ∧
      (E∪O).card=20 ∧ (products E O).card=150 ∧ (signs (products E O)).card=186 := by
  have pl : 67928637961384200<(p:ℤ) := by exact_mod_cast large
  have lim : 2*M<(p:ℤ) := pl
  have d : (D:ZMod p)≠0 := by
    intro h
    have z := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
      (show |D|<(p:ℤ) from lt_trans (by decide : |D|<67928637961384200) pl)
    exact (by decide : D≠0) z
  have dd : ((D*D:ℤ):ZMod p)≠0 := by rw [Int.cast_mul]; exact mul_ne_zero d d
  obtain ⟨even,odd,points,pb,sb,sz,ps,ss⟩ := model
  refine ⟨reduce D A,reduce D B,reduce_reflected D d A B even odd,?_,?_,?_,?_⟩
  · intro x hx
    rw [reduce_union] at hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    have nz : (n:ZMod p)≠0 := fun h => (points n hn).1
      (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h)
        ((points n hn).2.trans_lt ((by decide : M<67928637961384200).trans pl)))
    have two : (2:ZMod p)≠0 := fun eq => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq))
    intro h
    have z : 2*((n:ZMod p)/D)=0 := by rw [two_mul]; simpa only [h] using neg_add_cancel ((n:ZMod p)/D)
    exact (mul_ne_zero two (div_ne_zero nz d)) z
  · rw [reduce_union,reduce_card D d _ (fun n hn => (points n hn).2) lim,sz]
  · rw [reduce_products,reduce_card _ dd _ pb lim,ps]
  · rw [reduce_products,reduce_signs,reduce_card _ dd _ sb lim,ss]

#print axioms attained_large_prime
end Erdos478.SignedProducts.JointExamples
