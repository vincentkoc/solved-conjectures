import HosoyaPrimeRootReciprocals
import HosoyaPolynomialLocalExclusion

/-! The collision primes force unbounded total local loss for every nonlinear integer polynomial. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Polynomial Finset
open scoped Classical
noncomputable section

def lossAt (P : ℤ[X]) (q : ℕ) : ℝ := if h : q.Prime then @lost P q ⟨h.ne_zero⟩ else 0

theorem lossAt_prime (P : ℤ[X]) (q : ℕ) [Fact q.Prime] : lossAt P q=lost P q := by
  simp [lossAt,(Fact.out : q.Prime)]

theorem unbounded_loss (P : ℤ[X]) (deg : 2≤P.natDegree) (Y : ℝ) :
    ∃ S : Finset ℕ, (∀ q∈S, 2 < q ∧ q.Prime) ∧ Y < ∑ q∈S,lossAt P q := by
  obtain ⟨A,B,mon,irr,collision⟩ := collision_witness P deg
  let c : ℝ := (2*A.natDegree:ℝ)*(2*P.natDegree:ℝ)
  have block (D : ℕ) : ∃ S : Finset ℕ, (∀ q∈S, max D 2 < q ∧ q.Prime) ∧ 1≤c*(∑ q∈S,lossAt P q) := by
    obtain ⟨S,good,mass⟩ := reciprocal_block A mon irr (max (max D 2) B)
    refine ⟨S,fun q hq => ⟨lt_of_le_of_lt (le_max_left ..) (good _ hq).1,(good _ hq).2.1⟩,?_⟩
    have point (q : ℕ) (hq : q∈S) : (q:ℝ)⁻¹≤(2*P.natDegree:ℝ)*lossAt P q := by
      obtain ⟨big,pr,y,hy⟩ := good q hq
      let _ : Fact q.Prime := ⟨pr⟩
      obtain ⟨x,hx⟩ := collision q (lt_of_le_of_lt (le_max_right ..) big) y hy
      rw [lossAt_prime]
      exact gap_of_collision P deg hx
    have le := sum_le_sum point
    rw [←mul_sum] at le
    exact mass.trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by dsimp [c];ring))
  have many (n : ℕ) : ∃ S : Finset ℕ, (∀ q∈S, 2 < q ∧ q.Prime) ∧ (n:ℝ)≤c*(∑ q∈S,lossAt P q) := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨S,good,high⟩ := ih
      obtain ⟨T,next,extra⟩ := block (S.sup id)
      have dis : Disjoint S T := disjoint_left.mpr (fun q hs ht =>
        (not_lt_of_ge (show q ≤ max (S.sup id) 2 from (le_sup (f:=id) hs).trans (le_max_left ..))) (next _ ht).1)
      refine ⟨S∪T,fun q h => (mem_union.mp h).elim (good q) (fun hq => ⟨(le_max_right ..).trans_lt (next _ hq).1,(next _ hq).2⟩),?_⟩
      rw [sum_union dis,mul_add,Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (c*Y)
  obtain ⟨S,good,high⟩ := many n
  refine ⟨S,good,?_⟩
  by_contra! low
  have cpos : 0≤c := by dsimp [c];positivity
  linarith [mul_le_mul_of_nonneg_left low cpos]

#print axioms unbounded_loss
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
