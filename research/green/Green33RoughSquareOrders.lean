import Green33TilingPrimeMass
import Green33EvenSquareOrders

/-! Uniform prime-factor tests, including arbitrarily large squarefree
roots with any prescribed number of prime divisors. -/
namespace Green33TilingObstruction
open Finset
open scoped Classical Pointwise

theorem rough_minimum (m:ℕ) [NeZero m] (large:12< m)
    (rough:∀ p∈m.primeFactors,4*m.primeFactors.card^2≤p)
    (D:Finset (ZMod (2*m^2))) (full:D+D=univ) : 2*m+1≤D.card := by
  let k:=m.primeFactors.card
  obtain ⟨q,pr,dv⟩:=Nat.exists_prime_and_dvd (show m≠1 by omega)
  have kpos:0<k:=card_pos.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩⟩
  have kp:(0:ℝ)<k:=by exact_mod_cast kpos
  have term (p:ℕ) (hp:p∈m.primeFactors) : 1/Real.sqrt (2*(p:ℝ))≤(3:ℝ)/(8*k):=by
    have bound:4*(k:ℝ)^2≤p:=by exact_mod_cast rough p hp
    have ppos:(0:ℝ)<p:=by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    have root:=Real.sq_sqrt (show 0≤2*(p:ℝ) by positivity)
    have h:8*(k:ℝ)≤3*Real.sqrt (2*p):=by nlinarith only [bound,root,kp,Real.sqrt_nonneg (2*(p:ℝ)),sq_nonneg (8*k-3*Real.sqrt (2*p))]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [h])
  have mass:primeMass m≤3/8:=by
    have total:=sum_le_sum term
    rw [sum_const,nsmul_eq_mul] at total
    change primeMass m≤_
    calc
      _ ≤ (k:ℝ)*(3/(8*k)) := total
      _ = _ := by field_simp
  apply prime_mass_minimum m (by omega) _ D full
  have pos:(0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
  have big:(12:ℝ)< m:=by exact_mod_cast large
  nlinarith only [big,mul_le_mul_of_nonneg_left mass pos.le]

theorem arbitrarily_many_divisors (r:ℕ) (pos:0<r) (N:ℕ) :
    ∃ m:ℕ+,N< m.val ∧ Squarefree m.val ∧ m.val.primeFactors.card=r ∧
      ∀ D:Finset (ZMod (2*m.val^2)),D+D=univ → 2*m.val+1≤D.card := by
  let L:=max (N+13) (4*r^2)
  obtain ⟨P,sub,card⟩:=(Nat.infinite_setOfPred_prime.sdiff (range L).finite_toSet).exists_subset_card_eq r
  have primes (p:ℕ) (hp:p∈P):p.Prime:=(sub hp).1
  have far (p:ℕ) (hp:p∈P):L≤p:=by
    have h: p∉range L:=(sub hp).2
    exact Nat.le_of_not_gt (fun lt=>h (mem_range.mpr lt))
  let M:=∏ p∈P,p
  have mp:0<M:=Finset.prod_pos (fun p h=>(primes p h).pos)
  have factors:M.primeFactors=P:=Nat.primeFactors_prod primes
  obtain ⟨q,hq⟩:=card_pos.mp (card ▸ pos : 0<P.card)
  have lb:L≤M:=(far q hq).trans (Nat.le_of_mem_primeFactors (factors ▸ hq))
  have hl:N+13≤L:=le_max_left ..
  have size:M.primeFactors.card=r:=by rw [factors,card]
  have sf:Squarefree M:=by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f:=fun p:ℕ=>p)
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr ne)
    exact fun p hp=>(primes p hp).squarefree
  refine ⟨⟨M,mp⟩,by change N<M;omega,sf,size,?_⟩
  let _ : NeZero M:=⟨mp.ne'⟩
  intro D full
  apply rough_minimum M (by omega) _ D full
  intro p hp
  rw [size]
  exact (le_max_right ..).trans (far p (factors ▸ hp))

#print axioms rough_minimum
#print axioms arbitrarily_many_divisors
end Green33TilingObstruction
