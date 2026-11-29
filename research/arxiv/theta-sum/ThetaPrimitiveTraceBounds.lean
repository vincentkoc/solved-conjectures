import ThetaPrimitiveConductorTrace

/-! Absolute primitive-character trace at an integer and its negative. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveTraceBounds
open Finset DirichletCharacter ArithmeticFunction ThetaPrimitiveConductorTrace ThetaPrimitiveMomentLower
open scoped ArithmeticFunction.Moebius
noncomputable section
local notation "Char" => DirichletCharacter ℂ

def trace (q : ℕ) (a : ℤ) := exactSum (fun χ : Char q => χ (a:ZMod q)) q
def weight (d : ℕ) (a : ℤ) : ℝ := if (a:ZMod d)=1 then (d.totient:ℝ) else 0

theorem nonneg (d : ℕ) (a : ℤ) : 0≤weight d a := by unfold weight;split_ifs <;> positivity

theorem bound (q : ℕ) [NeZero q] (a : ℤ) :
    ‖trace q a‖≤∑ x∈q.divisorsAntidiagonal,weight x.2 a := by
  by_cases ha : IsCoprime a (q:ℤ)
  · rw [trace,unit_trace ha]
    apply (norm_sum_le ..).trans
    apply sum_le_sum;intro x _
    have hμ : ‖(μ x.1:ℂ)‖≤1 := by
      rw [Complex.norm_intCast];exact_mod_cast (abs_moebius_le_one (n:=x.1))
    unfold weight
    split_ifs
    · simpa only [norm_mul,Complex.norm_natCast,one_mul] using
        mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg x.2.totient (α:=ℝ))
    · simp
  · have hn : ¬IsUnit (a:ZMod q) := fun hu => ha ((ZMod.coe_int_isUnit_iff_isCoprime a q).mp hu).symm
    simp only [trace,exactSum,MulChar.map_nonunit _ hn,ite_self,Finset.sum_const_zero,norm_zero]
    exact sum_nonneg (fun x _ => nonneg _ _)

theorem parity (q : ℕ) [NeZero q] (a : ℤ) :
    2*∑ χ∈good q,χ (a:ZMod q)=trace q a-trace q (-a) := by
  classical
  have sub : ∑ χ∈good q,χ (a:ZMod q)=∑ χ : Char q, if χ∈good q then χ (a:ZMod q) else 0 := by
    rw [←sum_filter];simp
  rw [sub,mul_sum,trace,trace,exactSum,exactSum,←sum_sub_distrib]
  apply sum_congr rfl;intro χ _
  simp only [mem_good,Int.cast_neg]
  simp only [DirichletCharacter.IsPrimitive]
  by_cases hp : χ.conductor=q
  · rcases χ.even_or_odd with he|ho
    · simp [he.not_odd,hp,he.eval_neg]
    · simp [ho,hp,ho.eval_neg];ring
  · simp [hp]

theorem odd_bound (q : ℕ) [NeZero q] (a : ℤ) :
    ‖2*∑ χ∈good q,χ (a:ZMod q)‖≤∑ x∈q.divisorsAntidiagonal,(weight x.2 a+weight x.2 (-a)) := by
  rw [parity,sum_add_distrib]
  exact (norm_sub_le ..).trans (add_le_add (bound q a) (bound q (-a)))

#print axioms bound
#print axioms parity
#print axioms odd_bound
end
end Arxiv.«2501.03234».ThetaPrimitiveTraceBounds
