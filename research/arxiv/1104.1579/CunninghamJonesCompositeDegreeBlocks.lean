import CunninghamJonesCompositePrimeBands

/-! Odd cofactors and a distinguished large prime give disjoint blocks of composite degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical
noncomputable section

def compositeDegree (k : ℕ) (L : ℕ→ℕ) (j : ℕ) : Prop :=
  ∃ m q : ℕ, 1 < m ∧ Odd m ∧ sufficientOrder L q ∧ m^k ≤ q ∧ j=m*q

theorem composite_degree_not_prime {k j : ℕ} {L : ℕ→ℕ} (h : compositeDegree k L j) :
    Odd j ∧ ¬j.Prime := by
  obtain ⟨m,q,hp,ho,hq,_,rfl⟩ := h
  exact ⟨ho.mul hq.2.1,Nat.not_prime_mul (by omega) hq.1.ne_one⟩

def cofactorBlock (i : ℕ) := (Ico (4^i) (2*4^i)).image (fun u : ℕ => 2*u+1)

theorem cofactor_block_card (i : ℕ) : (cofactorBlock i).card=4^i := by
  rw [cofactorBlock,card_image_of_injective _ (by intro x y eq;change 2*x+1=2*y+1 at eq;omega)]
  simp [Nat.card_Ico]
  omega

theorem cofactor_block_bounds {i m : ℕ} (h : m∈cofactorBlock i) :
    4^i < m ∧ m < 4^(i+1) ∧ Odd m := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨l,r⟩ := mem_Ico.mp hu
  rw [pow_succ]
  exact ⟨by omega,by omega,⟨u,rfl⟩⟩

theorem cofactor_block_unique {i j m : ℕ} (h : m∈cofactorBlock i) (g : m∈cofactorBlock j) : i=j := by
  have a := cofactor_block_bounds h
  have b := cofactor_block_bounds g
  rcases lt_trichotomy i j with lt|eq|lt
  · have := Nat.pow_le_pow_right (by decide : 0<4) (show i+1≤j by omega);omega
  · exact eq
  · have := Nat.pow_le_pow_right (by decide : 0<4) (show j+1 ≤ i by omega);omega

theorem large_factor_unique {m q m' q' : ℕ} (p : q.Prime) (p' : q'.Prime)
    (lt : m < q) (lt' : m' < q') (mp : 0 < m) (mp' : 0 < m') (h : m*q=m'*q') :
    m=m' ∧ q=q' := by
  have div : q∣m'*q' := by rw [←h];exact dvd_mul_left q m
  have div' : q'∣m*q := by rw [h];exact dvd_mul_left q' m'
  have eq : q=q' := by
    by_contra neq
    have n := (p.dvd_mul.mp div).resolve_right (fun d => neq ((Nat.prime_dvd_prime_iff_eq p p').mp d))
    have n' := (p'.dvd_mul.mp div').resolve_right (fun d => neq ((Nat.prime_dvd_prime_iff_eq p' p).mp d).symm)
    have := Nat.le_of_dvd mp' n
    have := Nat.le_of_dvd mp n'
    omega
  subst q'
  exact ⟨Nat.eq_of_mul_eq_mul_right p.pos h,rfl⟩

def degreeBlock (L : ℕ→ℕ) (n i : ℕ) :=
  ((cofactorBlock i) ×ˢ (divisorPrimeBand L n (4*n-i-1))).image (fun z => z.1*z.2)

theorem degree_block_data {L : ℕ→ℕ} {k n i m q : ℕ} (kp : 0 < k)
    (il : i < n/k) (hm : m∈cofactorBlock i) (hq : q∈divisorPrimeBand L n (4*n-i-1)) :
    1 < m ∧ Odd m ∧ sufficientOrder L q ∧ m^k ≤ q ∧ m < q ∧ m*q ≤ 4^(4*n) := by
  have m0 := cofactor_block_bounds hm
  obtain ⟨base,threshold⟩ := mem_filter.mp hq
  obtain ⟨inrange,good⟩ := mem_filter.mp base
  have upper := Nat.lt_succ_iff.mp (mem_range.mp inrange)
  have e : (i+1)*k≤n := (Nat.le_div_iff_mul_le kp).mp (by omega)
  have small : i+1≤n := (Nat.le_mul_of_pos_right _ kp).trans e
  have mpow : m^k≤4^(2*n) := by
    calc _ ≤ (4^(i+1))^k := Nat.pow_le_pow_left m0.2.1.le _
         _ = 4^((i+1)*k) := (pow_mul ..).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have lt : m < q := m0.2.1.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : i+1≤2*n)).trans threshold.le)
  have prod := Nat.mul_le_mul m0.2.1.le upper
  rw [←pow_add,show i+1+(4*n-i-1)=4*n by omega] at prod
  exact ⟨(by have hpos : 0<4^i := by positivity
             omega),m0.2.2,good,mpow.trans threshold.le,lt,prod⟩

#print axioms large_factor_unique
#print axioms degree_block_data
end
end CunninghamChain.JonesFactorCounting
