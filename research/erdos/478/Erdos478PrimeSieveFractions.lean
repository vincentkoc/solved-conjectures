import Erdos478PrimeSieveRefinement
import Erdos478DivergentPrimeLoss

/-! Convert exact reduced-class counts into the conditional contraction
of the fraction of survivors. -/

namespace Erdos478.PrimeLengthSieve
open Finset
noncomputable section

def survivorFraction {M : ℕ} (s : Finset (ZMod M)ˣ) : ℝ := s.card/(M.totient:ℝ)

theorem survivor_fraction_nonneg {M : ℕ} (s : Finset (ZMod M)ˣ) : 0≤survivorFraction s := by
  unfold survivorFraction
  positivity

theorem lifted_fraction_exact {m n : ℕ} [NeZero m] [NeZero n] (h : m∣n) (s : Finset (ZMod m)ˣ) :
    survivorFraction (liftedClasses h s)=survivorFraction s := by
  unfold survivorFraction
  apply (div_eq_div_iff (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne')
    (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne')).mpr
  exact_mod_cast lifted_classes_ratio h s

private theorem scaled_fraction_bound {a b A B x : ℝ} (pa : 0<A) (pb : 0<B) (px : 0<x)
    (step : x*b≤a*((x-1)*B)) : b/(A*B) ≤ (1-1/x)*(a/A) := calc
  _ = (x*b)/(x*(A*B)) := by field_simp
  _ ≤ (a*((x-1)*B))/(x*(A*B)) := div_le_div_of_nonneg_right step (by positivity)
  _ = _ := by field_simp

theorem refined_fraction_bound {M q : ℕ} [NeZero M] [hp : Fact q.Prime] (large : 5≤q)
    (cop : M.Coprime (q^2)) (period : q-1∣M) (s : Finset (ZMod M)ˣ) :
    survivorFraction (primeRefinement cop s) ≤ (1-primeLoss q)*survivorFraction s := by
  have bound := prime_refinement_contracts large cop period s
  have four : 1≤4*q := by omega
  have realBound := (Nat.cast_le (α:=ℝ)).mpr bound
  push_cast [Nat.cast_sub four] at realBound
  unfold survivorFraction primeLoss
  simp only [hp.out,large,and_self,if_true,Nat.totient_mul cop,Nat.cast_mul]
  apply scaled_fraction_bound (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)))
    (by exact_mod_cast Nat.totient_pos.mpr (sq_pos_of_pos hp.out.pos)) (by positivity)
  exact realBound

theorem exponential_contraction {a b t l : ℝ} (an : 0≤a) (prior : a≤Real.exp (-t))
    (step : b≤(1-l)*a) : b≤Real.exp (-(t+l)) := calc
  b ≤ (1-l)*a := step
  _ ≤ Real.exp (-l)*a := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-l)]) an
  _ ≤ Real.exp (-l)*Real.exp (-t) := mul_le_mul_of_nonneg_left prior (Real.exp_pos _).le
  _ = _ := by rw [←Real.exp_add]; congr 1; ring

#print axioms survivorFraction
#print axioms survivor_fraction_nonneg
#print axioms lifted_fraction_exact
#print axioms refined_fraction_bound
#print axioms exponential_contraction
end
end Erdos478.PrimeLengthSieve
