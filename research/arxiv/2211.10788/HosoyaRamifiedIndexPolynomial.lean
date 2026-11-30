import HosoyaProjectiveRoots

/-! Exact polynomial factorizations at the two exceptional characteristics. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial
open scoped Polynomial
noncomputable section

private theorem reduced_form (p r d : ℕ) :
    (upperIndexPolynomial r d).map (Int.castRingHom (ZMod p)) =
      upperIndexForm (X : (ZMod p)[X]) 1 d r := by
  change (mapRingHom (Int.castRingHom (ZMod p))) (upperIndexForm X 1 d r)=_
  rw [upperIndexForm_map];simp

theorem polynomial_eleven (r d : ℕ) :
    (upperIndexPolynomial r d).map (Int.castRingHom (ZMod 11)) =
      (4:(ZMod 11)[X])^r*(X+4)^d := by
  rw [reduced_form]
  have base (k : ℕ) : (lucasFibonacciSum k : (ZMod 11)[X]) = 4^k := by
    have h : (lucasFibonacciSum k : ZMod 11)=4^k := by
      simpa [upperIndexForm] using upperIndexForm_mod_eleven 0 1 k 0
    simpa only [map_natCast,map_pow,show C (4:ZMod 11)=(4:(ZMod 11)[X]) from map_ofNat _ _] using congrArg (C (R:=ZMod 11)) h
  induction d generalizing r with
  | zero => simp [upperIndexForm,base]
  | succ d ih => rw [upperIndexForm,ih,ih,pow_succ (4:(ZMod 11)[X]),pow_succ]; ring

theorem polynomial_five (r d : ℕ) :
    (upperIndexPolynomial r (d+1)).map (Int.castRingHom (ZMod 5)) =
      (X+3)^d*((lucasFibonacciSum r : (ZMod 5)[X])*(X+3)+((d:(ZMod 5)[X])+1)*(3:(ZMod 5)[X])^r) := by
  rw [reduced_form]
  have step (k : ℕ) : (lucasFibonacciSum (k+1) : (ZMod 5)[X])=3*(lucasFibonacciSum k : (ZMod 5)[X])+3^k := by
    have h : (lucasFibonacciSum (k+1) : ZMod 5)=3*(lucasFibonacciSum k : ZMod 5)+3^k := by
      simpa [upperIndexForm,mul_comm] using upperIndexForm_mod_five 0 1 k 0
    simpa only [map_natCast,map_add,map_mul,map_pow,show C (3:ZMod 5)=(3:(ZMod 5)[X]) from map_ofNat _ _] using congrArg (C (R:=ZMod 5)) h
  induction d generalizing r with
  | zero => rw [upperIndexForm,upperIndexForm,upperIndexForm,step]; push_cast;ring
  | succ d ih =>
    rw [upperIndexForm,ih,ih,step,pow_succ (3:(ZMod 5)[X]),pow_succ (X+3)]
    push_cast
    ring

#print axioms polynomial_eleven
#print axioms polynomial_five
end
end Arxiv.«2211.10788».IndexFactorCensus
