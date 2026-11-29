import HosoyaOddQuadraticFrobenius
/-! Averaging the free imaginary sign leaves one product of two quadratic characters. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem sign_average {n : ℕ} [NeZero n] (h5 : 5∣n) (h11 : 11∣n) (f : Motion n → ℝ) :
    uniform (Motion n × ℤˣ) (fun q => if q.2=1 ∧ signProduct h5 h11 q.1≠1 then 0 else f q.1)=
      (3*uniform (Motion n) f+uniform (Motion n) (fun M => (signProduct h5 h11 M:ℝ)*f M))/4 := by
  have signs : (univ : Finset ℤˣ)={1,-1} := by
    ext j
    simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using Int.units_eq_one_or j
  have row (M : Motion n) : (∑ s : ℤˣ, if s=1 ∧ signProduct h5 h11 M≠1 then 0 else f M)=
      (3*f M+(signProduct h5 h11 M:ℝ)*f M)/2 := by
    rw [signs,sum_insert (by decide : (1:ℤˣ)∉({-1}:Finset ℤˣ)),sum_singleton]
    rcases signProduct_cases h5 h11 M with h|h <;> simp [h] <;> ring
  have two : Fintype.card ℤˣ=2 := by
    change (univ : Finset ℤˣ).card=2
    rw [signs]; decide
  change (∑ q : Motion n × ℤˣ, _)/(Fintype.card (Motion n × ℤˣ):ℝ)=
    (3*((∑ M,f M)/(Fintype.card (Motion n):ℝ))+
      (∑ M,(signProduct h5 h11 M:ℝ)*f M)/(Fintype.card (Motion n):ℝ))/4
  rw [Fintype.sum_prod_type,Fintype.card_prod,two,Nat.cast_mul,Nat.cast_ofNat]
  simp_rw [row]
  rw [←sum_div,sum_add_distrib,←mul_sum]
  ring

#print axioms sign_average
end
end Arxiv.«2211.10788».OddHosoyaAction
