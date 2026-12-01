import HosoyaInertSquarefreeCarrier
import HosoyaPrimeParameterClasses

/-! Positive integer divisors at sums of two squares on affine upper-diagonal
index progressions in the canonical Lucas–Fibonacci sequence. -/

namespace Arxiv.«2211.10788».SquareSumIndices
open Finset Function

def NormHit (m r d : ℕ) : Prop := ∃ x y : ℕ, m∣lucasFibonacciSum (r+d*(x^2+y^2))

theorem rank_bound (m d : ℕ) [NeZero m] : 0<fibonacciStepRank m d ∧ fibonacciStepRank m d ≤ m^2 := by
  let pair (n : ℕ) : ZMod m × ZMod m := (Nat.fib n,Nat.fib (n+1))
  let step (v : ZMod m × ZMod m) := (v.2,v.1+v.2)
  have inj : Injective step := by
    rintro ⟨a,b⟩ ⟨c,e⟩ he
    change (b,a+b)=(e,c+e) at he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    exact Prod.ext (add_right_cancel h) rfl
  have iter : Semiconj pair Nat.succ step := fun n => Prod.ext rfl (by simp [pair,step,Nat.fib_add_two])
  let t := minimalPeriod step (pair 0)
  have tp : 0<t := minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts (pair 0))
  have tc : t ≤ m^2 := by simpa [t,Fintype.card_prod,ZMod.card,pow_two] using minimalPeriod_le_card (f:=step) (x:=pair 0)
  have he := (iter.iterate_right (d*t) 0).trans ((isPeriodicPt_minimalPeriod step (pair 0)).const_mul d).eq
  rw [Nat.succ_iterate] at he
  have hit : m∣Nat.fib (d*t) := (ZMod.natCast_eq_zero_iff ..).mp (by simpa [pair] using congrArg Prod.fst he)
  exact ⟨(Nat.find_spec (p:=fun k => 0<k ∧ m∣Nat.fib (d*k)) _).1,
    (Nat.find_min' (p:=fun k => 0<k ∧ m∣Nat.fib (d*k)) _ ⟨tp,hit⟩).trans tc⟩

theorem norm_hit_at_root {m r d s : ℕ} [NeZero m] (hs : m∣lucasFibonacciSum (r+d*s)) :
    NormHit m r d ↔ passes s (fibonacciStepRank m d)=true := by
  rw [passes_iff (rank_bound m d).1]
  exact exists_congr fun x => exists_congr fun y => upper_divisor_parameter_class hs (x^2+y^2)

/-- An effective test for all positive divisors, offsets and steps, including
the constant progression. The rank search and the root search are bounded. -/
theorem norm_hit_iff {m : ℕ} [NeZero m] (r d : ℕ) :
    NormHit m r d ↔ ∃ s<fibonacciStepRank m d, m∣lucasFibonacciSum (r+d*s) ∧
      passes s (fibonacciStepRank m d)=true := by
  constructor
  · rintro ⟨x,y,h⟩
    let e := fibonacciStepRank m d
    let t := x^2+y^2
    have root := (upper_divisor_parameter_class h (t%e)).mpr (Nat.mod_modEq t e)
    exact ⟨t%e,Nat.mod_lt _ (rank_bound m d).1,root,(norm_hit_at_root root).mp ⟨x,y,h⟩⟩
  · rintro ⟨s,_,root,test⟩
    exact (norm_hit_at_root root).mpr test

/-- Every successful divisibility class has one bounded represented carrier and
arbitrarily large prime multipliers 1 modulo four witnessing the same divisor. -/
theorem norm_hit_prime_witnesses {m r d : ℕ} [NeZero m] (hit : NormHit m r d) :
    ∃ C : ℕ, 0<C ∧ C≤(fibonacciStepRank m d)^2 ∧ NormSum C ∧
      ∀ B : ℕ, ∃ p>B,p.Prime ∧ p ≡ 1 [MOD 4] ∧ NormSum (C*p) ∧ m∣lucasFibonacciSum (r+d*(C*p)) := by
  obtain ⟨s,_,root,test⟩ := (norm_hit_iff r d).mp hit
  have ep := (rank_bound m d).1
  have cert := (norm_residue_iff ep).mp ((passes_iff ep).mp test)
  obtain ⟨C,cp,div,norm,all⟩ := classTest_prime_ray ep cert
  have gb := Nat.le_of_dvd ep (Nat.gcd_dvd_right s (fibonacciStepRank m d))
  have gp := Nat.gcd_pos_of_pos_right s ep
  refine ⟨C,cp,(Nat.le_of_dvd (pow_pos gp 2) div).trans (Nat.pow_le_pow_left gb 2),norm,?_⟩
  intro B
  obtain ⟨p,big,pr,split,res,repr⟩ := all B
  exact ⟨p,big,pr,split,repr,(upper_divisor_parameter_class root (C*p)).mpr res⟩

#print axioms rank_bound
#print axioms norm_hit_at_root
#print axioms norm_hit_iff
#print axioms norm_hit_prime_witnesses

end Arxiv.«2211.10788».SquareSumIndices
