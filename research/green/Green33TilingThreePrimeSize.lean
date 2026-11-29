import Mathlib

/-! Three distinct prime factors already make the totient too large
for the reflected tiling's inclusion-exclusion error. -/
namespace Green33TotientObstruction
open Finset

theorem three_prime_size (m:ℕ) (large:3≤ m.primeFactors.card) :
    2^m.primeFactors.card≤ m.totient ∧ 2*2^m.primeFactors.card< m := by
  let S:=m.primeFactors
  have mpos:0< m:=by
    by_contra! h;have eq:m=0:=by omega
    simp [eq] at large
  have big:∃ q∈S,5≤q:=by
    by_contra! no
    have sub:S⊆{2,3}:=by
      intro q hq
      have pr:=Nat.prime_of_mem_primeFactors hq
      have le:=no q hq
      interval_cases q <;> norm_num at *
    have card: S.card≤2:=(card_le_card sub).trans (card_le_two)
    exact (by change 3≤S.card at large;omega : False)
  obtain ⟨q,mem,q5⟩:=big
  let T:=S.erase q
  have pp (p:ℕ) (hp:p∈S):p.Prime:=Nat.prime_of_mem_primeFactors hp
  have eqcard:T.card+1=S.card:=card_erase_add_one mem
  have coarse:2^T.card≤∏ p∈T,p:=by
    rw [←prod_const];apply prod_le_prod (fun _ _=>Nat.zero_le _)
    exact fun p hp=>(pp p (mem_erase.mp hp).2).two_le
  have allprod:q*(∏ p∈T,p)=∏ p∈S,p:=mul_prod_erase S (fun i=>i) mem
  have rad:(∏ p∈S,p)≤ m:=Nat.le_of_dvd mpos (Nat.prod_primeFactors_dvd m)
  have twice:2*2^S.card< m:=by
    rw [←eqcard,pow_succ]
    have grow:=Nat.mul_le_mul_left q coarse
    rw [allprod] at grow
    have pow:0<2^T.card:=by positivity
    nlinarith only [grow,rad,Nat.mul_le_mul_right (2^T.card) q5,pow]
  have simple (V:Finset ℕ) (sub:V⊆S) (no:2∉V):2^V.card≤∏ p∈V,(p-1):=by
    rw [←prod_const];apply prod_le_prod (fun _ _=>Nat.zero_le _)
    intro p hp;have ge:=(pp p (sub hp)).two_le
    have ne:p≠2:=fun e=>no (e ▸ hp)
    omega
  have capacity:2^S.card≤∏ p∈S,(p-1):=by
    by_cases two:2∈S
    · have t:2∈T:=mem_erase.mpr ⟨by omega,two⟩
      let V:=T.erase 2
      have v:V.card+1=T.card:=card_erase_add_one t
      have base:=simple V (fun _ h=>(mem_erase.mp (mem_erase.mp h).2).2) (notMem_erase _ _)
      have one: (∏ p∈V,(p-1))=∏ p∈T,(p-1):=by
        simpa only [Nat.reduceSub,one_mul] using mul_prod_erase T (fun i=>i-1) t
      have outer:=mul_prod_erase S (fun i:ℕ=>i-1) mem
      rw [←eqcard,←v,pow_succ,pow_succ,←outer]
      change _≤(q-1)*(∏ p∈T,(p-1))
      rw [←one]
      have more:=Nat.mul_le_mul (show 4≤q-1 by omega) base
      omega
    exact simple S (Subset.rfl) two
  have divpos:0< m/(∏ p∈S,p):=Nat.div_pos rad (prod_pos (fun p hp=>(pp p hp).pos))
  have phi:(∏ p∈S,(p-1))≤ m.totient:=by
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact Nat.le_mul_of_pos_left _ divpos
  exact ⟨capacity.trans phi,twice⟩

theorem totient_square {m:ℕ} (pos:0< m) : (m^2).totient=m*m.totient := by
  have h:=Nat.totient_gcd_mul_totient_mul m m
  rw [Nat.gcd_self,←pow_two] at h
  have t:=Nat.totient_pos.mpr pos
  nlinarith only [h,t]

#print axioms three_prime_size
end Green33TotientObstruction
