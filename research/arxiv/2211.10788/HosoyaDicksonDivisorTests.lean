import NeighboringLucasFibonacciPrimes
import Mathlib.RingTheory.Polynomial.Dickson

/-! Polynomial preimage tests for a divisor of a Hosoya diagonal value. -/
namespace Arxiv.«2211.10788».DicksonDivisors
open Polynomial

noncomputable def D {R : Type*} [CommRing R] (k : ℕ) (x : R) : R := (dickson 1 (1:R) k).eval x

private lemma step {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    D (n+2) x=x*D (n+1) x-D n x := by simp [D,dickson_add_two]

theorem trace_value (n : ℕ) : D n (-3:ℤ)=2+5*(-1)^n*(Nat.fib n:ℤ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [D,dickson_zero]
  | one => norm_num [D,dickson_one]
  | more n h₀ h₁ =>
    rw [step,h₀,h₁,Nat.fib_add_two,Nat.cast_add,pow_add (-1:ℤ) n 2,pow_succ (-1:ℤ) n]
    have sign : ((-1:ℤ)^n)^2=1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    have cass := congrArg (fun a : ℤ => (-1:ℤ)^n*a) (fib_pair_norm n)
    nlinarith only [cass,sign]

theorem map_D {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) (x : R) :
    f (D k x)=D k (f x) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [D,dickson_zero]; exact map_ofNat f 2
  | one => simp [D,dickson_one]
  | more k h₀ h₁ => rw [step,step,map_sub,map_mul,h₀,h₁]

/-- A common divisor condition measured by a single Dickson trace. -/
theorem product_trace (m : ℕ) :
    11*D (m+2) (-3:ℤ)-27 =
      5*(-1)^m*((lucasFibonacciSum (m+2):ℤ)*lowerNeighborAtAddTwo m) := by
  rw [trace_value,lucasFibonacciSum_mul_lowerNeighbor,pow_add]
  have sign : ((-1:ℤ)^m)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  nlinarith only [sign]

theorem upper_trace_multiple (n : ℕ) :
    11*D n (-3:ℤ)-27 = 5*(-1)^n*(lucasFibonacciSum n:ℤ)*
      (4*(Nat.fib n:ℤ)-Nat.fib (n+1)) := by
  rw [trace_value]
  have sign : ((-1:ℤ)^n)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have cass := congrArg (fun a : ℤ => (-1:ℤ)^n*a) (fib_pair_norm n)
  simp only [lucasFibonacciSum,Nat.fib_add_two,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [sign,cass]

lemma D_comp_comm {R : Type*} [CommRing R] (k n : ℕ) (x : R) :
    D k (D n x) = D n (D k x) := by
  have eq := congrArg (fun p : R[X] => p.eval x) (dickson_one_one_comp_comm R k n)
  simpa only [D,eval_comp] using eq

/-- Any modulus dividing an upper value transfers preimages of −3 to preimages
of the second trace, for all Dickson degrees. -/
theorem upper_preimage {q n : ℕ} (dv : q∣lucasFibonacciSum n) (k : ℕ) (x : ZMod q)
    (root : D k x = -3) : 11*D k (D n x)=27 := by
  have val : (lucasFibonacciSum n:ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr dv
  have eq := congrArg (Int.castRingHom (ZMod q)) (upper_trace_multiple n)
  rw [D_comp_comm,root]
  simp only [map_sub,map_mul,map_ofNat,map_D,map_neg,Int.coe_castRingHom,Int.cast_natCast,val,
    mul_zero,zero_mul] at eq
  linear_combination eq

/-- The same preimage test applies at every lower-diagonal counter. -/
theorem lower_preimage {q m : ℕ} (dv : q∣lowerNeighborAtAddTwo m) (k : ℕ) (x : ZMod q)
    (root : D k x = -3) : 11*D k (D (m+2) x)=27 := by
  have val : (lowerNeighborAtAddTwo m:ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr dv
  have eq := congrArg (Int.castRingHom (ZMod q)) (product_trace m)
  rw [D_comp_comm,root]
  simp only [map_sub,map_mul,map_ofNat,map_D,map_neg,Int.coe_castRingHom,Int.cast_natCast,val,
    mul_zero] at eq
  linear_combination eq

private lemma D_three {R : Type*} [CommRing R] (x : R) : D 3 x=x^3-3*x := by
  rw [show 3=1+2 by decide,step,show 1+1=0+2 by decide,step]
  simp [D,dickson_zero,dickson_one]
  ring

def cubicObstruction (q : ℕ) : Prop :=
  (∃ x : ZMod q,x^3-3*x+3=0) ∧ ∀ y : ZMod q,11*y^3-33*y-27≠0

/-- The cubic residue test excludes the modulus as a divisor at any index. -/
theorem cubic_excludes {q : ℕ} (ob : cubicObstruction q) (n : ℕ) :
    ¬q∣lucasFibonacciSum n ∧ ¬q∣lowerNeighborAtAddTwo n := by
  obtain ⟨⟨x,first⟩,no⟩ := ob
  have root : D 3 x = -3 := by rw [D_three];linear_combination first
  refine ⟨fun hit => no (D n x) ?_,fun hit => no (D (n+2) x) ?_⟩
  · have eq := upper_preimage hit 3 x root
    rw [D_three] at eq
    linear_combination eq
  · have eq := lower_preimage hit 3 x root
    rw [D_three] at eq
    linear_combination eq

theorem cubic_353 : cubicObstruction 353 := by
  refine ⟨⟨207,by decide⟩,?_⟩
  decide +kernel

private lemma D_five {R : Type*} [CommRing R] (x : R) : D 5 x=x^5-5*x^3+5*x := by
  calc
    D 5 x = x*(x*D 3 x-D 2 x)-D 3 x := by rw [step 3 x, step 2 x]
    _ = x^5-5*x^3+5*x := by
      rw [D_three,step 0 x]
      simp [D,dickson_zero,dickson_one]
      ring

/-- At 881 both cubics have a root. The degree-five test excludes the
prime on both diagonals. -/
theorem quintic_881 :
    (∃ x : ZMod 881, D 3 x = -3) ∧ ¬cubicObstruction 881 ∧ ∀ n, ¬881∣lucasFibonacciSum n ∧ ¬881∣lowerNeighborAtAddTwo n := by
  have source : D 5 (100:ZMod 881) = -3 := by rw [D_five]; decide
  have obstruction : ∀ y : ZMod 881, 11*(y^5-5*y^3+5*y)≠27 := by decide +kernel
  refine ⟨⟨707,by rw [D_three]; decide⟩,fun h => h.2 346 (by decide),fun n => ⟨fun hu => ?_,fun hl => ?_⟩⟩
  · exact obstruction _ (by simpa only [D_five] using upper_preimage hu 5 100 source)
  · exact obstruction _ (by simpa only [D_five] using lower_preimage hl 5 100 source)

#print axioms map_D
#print axioms D_comp_comm
#print axioms quintic_881
#print axioms cubic_excludes
#print axioms cubic_353
#print axioms lower_preimage
#print axioms upper_trace_multiple
#print axioms upper_preimage
#print axioms trace_value
#print axioms product_trace
end Arxiv.«2211.10788».DicksonDivisors
