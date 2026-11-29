import HosoyaRoughGapCost
import NeighboringLucasFibonacciPrimes

/-! On a multiple of 24 the two surviving values multiply to eleven times a Fibonacci
square minus one. The complete product avoids the same small primes. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset

/-- A pair of neighboring terms with no prime divisor below the dyadic cutoff occurs
in every interval of the indicated length, in the candidate class zero modulo 24. -/
theorem paired_dyadic_gap {h : ℕ} (hh : 2≤h) (a : ℕ) :
    ∃ m, a< m+2 ∧ m+2≤a+gapLength h ∧ 24∣m+2 ∧
      valueLimit h≤(lucasFibonacciSum (m+2)).minFac ∧
      valueLimit h≤(lowerNeighborAtAddTwo m).minFac ∧
      valueLimit h≤(11*(Nat.fib (m+2))^2-1).minFac := by
  let Y := valueLimit h
  let R := radius h
  let M := returnStep Y R
  let W := parameterWindow Y (depthParameter h)
  have Mp : 0<M := return_step_pos ..
  have div24 : 24∣M := dvd_mul_right ..
  have Mlarge := Nat.le_of_dvd Mp div24
  have six : 6≤R := by
    dsimp [R];rw [radius_power]
    exact (by decide : 6≤2^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨_,level,_⟩ := sieve_level_parameters hh
  obtain ⟨k,kp,bound,avoid⟩ := translated_parameter_survivor hh (a/M)
  let t := a/M+k
  have tp : 0<t := Nat.add_pos_right _ kp
  have high := Nat.le_mul_of_pos_right M tp
  let m := M*t-2
  have idx : M*t=m+2 := by dsimp [m];omega
  have inside : a< m+2 := by
    rw [←idx,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul Mp).mp (by dsimp [t];omega)
  have out : m+2≤a+gapLength h := by
    rw [←idx]
    change M*(a/M+k)≤a+M*W
    rw [Nat.mul_add,Nat.mul_comm M (a/M)]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.mul_le_mul_left M bound.le)
  have even24 : 24∣m+2 := idx ▸ dvd_mul_of_dvd_left div24 t
  have exclude (p : ℕ) (pr : p.Prime) (py : p<Y) :
      ¬(p∣lucasFibonacciSum (m+2) ∨ p∣lowerNeighborAtAddTwo m) := by
    have : Fact p.Prime := ⟨pr⟩
    intro hit
    obtain ⟨q,mem,bad⟩ := either_hit_forces_residue py six level idx hit
    exact avoid q mem bad
  let U := lucasFibonacciSum (m+2)
  let V := lowerNeighborAtAddTwo m
  have fibp := Nat.fib_pos.mpr (by omega : 0< m+2)
  have U1 : 1<U := by dsimp [U,lucasFibonacciSum];omega
  have V1 : 1<V := by dsimp [V,lowerNeighborAtAddTwo];omega
  have prod1 : 1<U*V := by nlinarith only [U1,V1,mul_le_mul U1.le V1.le (Nat.zero_le _) (Nat.zero_le _)]
  have rough (x : ℕ) (hx : 1<x) (no : ∀ p : ℕ,p.Prime → p<Y → ¬p∣x) : Y≤x.minFac := by
    by_contra! less
    exact no _ (Nat.minFac_prime (by omega)) less x.minFac_dvd
  have evenm : Even m := by
    obtain ⟨b,eq⟩ := even24
    exact ⟨12*b-1,by omega⟩
  have eq := lucasFibonacciSum_mul_lowerNeighbor m
  rw [evenm.neg_one_pow] at eq
  have mul : U*V+1=11*(Nat.fib (m+2))^2 := by
    exact_mod_cast (by linarith only [eq] : (U:ℤ)*V+1=11*(Nat.fib (m+2):ℤ)^2)
  have id : 11*(Nat.fib (m+2))^2-1=U*V := by omega
  refine ⟨m,inside,out,even24,rough U U1 (fun p pr py dv => exclude p pr py (Or.inl dv)),
    rough V V1 (fun p pr py dv => exclude p pr py (Or.inr dv)),?_⟩
  rw [id]
  exact rough _ prod1 fun p pr py dv => exclude p pr py (pr.dvd_mul.mp dv)

#print axioms paired_dyadic_gap
end Arxiv.«2211.10788».NeighborRoughGaps
