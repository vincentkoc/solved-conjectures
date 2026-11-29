import HosoyaDicksonRootModels
import Erdos478SimultaneousModularWitness

/-! Two regular primes separating the two degree-five Hosoya root tests. -/
namespace Arxiv.«2211.10788».QuinticTests
open Polynomial Finset DicksonModels Erdos478 Erdos478.FrobeniusCounts
noncomputable section

theorem dickson_five {R : Type*} [CommRing R] (a : R) :
    dickson 1 a 5 = X^5-5*C a*X^3+5*(C a)^2*X := by
  norm_num [dickson]
  ring

private def value {R : Type*} [CommRing R] (x : R) (b : Bool) :=
  if b then x^5-605*x^3+73205*x-395307 else x^5-5*x^3+5*x+3

private theorem eval_form {R : Type*} [CommRing R] (x : R) (b : Bool) :
    (model R 5 b).eval x = value x b := by
  cases b <;> norm_num [model,value,dickson_five,eval_ofNat] <;> ring

private def rawCount (p : ℕ) [NeZero p] (b : Bool) :=
  (univ.filter (fun x : ZMod p => value x b=0)).card

private theorem count_correct (p : ℕ) [NeZero p] (b : Bool) :
    primeRoots (model ℤ 5 b) p = rawCount p b := by
  let s := univ.filter (fun x : ZMod p => value x b=0)
  let e : RootPairs.solutions (model ℤ 5 b) (ZMod p) ≃ s :=
    Equiv.subtypeEquivRight fun x => by simp [s,←eval_map,model_map,eval_form]
  exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard s)

/-- At 61 only the target has roots. At 211 only the source has roots. -/
theorem quintic_witness_counts (b : Bool) :
    primeRoots (model ℤ 5 b) 61 = (if b then 5 else 0) ∧
    primeRoots (model ℤ 5 b) 211 = (if b then 0 else 5) := by
  simp only [count_correct]
  cases b <;> decide +kernel

theorem quintic_separable {K : Type*} [Field K] (a c : K)
    (h : 5*(4*a^5-c^2) ≠ 0) : (dickson 1 a 5-C c).Separable := by
  let P := dickson 1 a 5
  let S : K[X] := X^4-3*C a*X^2+(C a)^2
  let B := -(X^2-4*C a)*S
  have hd : P.derivative=5*S := by
    dsimp [P,S]
    rw [dickson_five]
    have dz : ((C a)^2).derivative=0 := by rw [←C_pow,derivative_C]
    simp [derivative_mul,C_ofNat,dz]
    ring
  have cert : (5*(P+C c))*(P-C c)+B*(P-C c).derivative=C (5*(4*a^5-c^2)) := by
    rw [derivative_sub,derivative_C,sub_zero,hd]
    dsimp only [B,S,P]
    rw [dickson_five]
    simp only [map_mul,map_sub,map_pow,C_ofNat]
    ring
  let d := 5*(4*a^5-c^2)
  refine ⟨C d⁻¹*(5*(P+C c)),C d⁻¹*B,?_⟩
  calc
    _ = C d⁻¹*((5*(P+C c))*(P-C c)+B*(P-C c).derivative) := by dsimp [P]; ring
    _ = 1 := by rw [cert,←C_mul,inv_mul_cancel₀ h,C_1]

local instance : Fact (Nat.Prime 61) := ⟨by decide⟩
local instance : Fact (Nat.Prime 211) := ⟨by norm_num⟩

theorem regular_at_61 (b : Bool) : (model (ZMod 61) 5 b).Separable := by
  cases b <;> simp only [model,Bool.false_eq_true,if_false,if_true] <;>
    exact quintic_separable _ _ (by decide +kernel)

theorem regular_at_211 (b : Bool) : (model (ZMod 211) 5 b).Separable := by
  cases b <;> simp only [model,Bool.false_eq_true,if_false,if_true] <;>
    exact quintic_separable _ _ (by decide +kernel)

#print axioms quintic_witness_counts
#print axioms quintic_separable
#print axioms regular_at_61
#print axioms regular_at_211
end
end Arxiv.«2211.10788».QuinticTests
