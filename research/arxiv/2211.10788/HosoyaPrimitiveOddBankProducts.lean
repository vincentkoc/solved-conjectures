import HosoyaPrimitivePairLocalFactors
import HosoyaPrimeIndexEulerLimit

/-! The two exceptional odd characters give a rational correction to the simultaneous primitive density. -/
namespace Arxiv.«2211.10788».SimultaneousPrimitive
open Finset OddHosoyaAction OddHosoyaAction.QuadraticCRT AlmostPrimeSupport Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem corrected_product (s : Finset Nat.Primes) (h5 : five∈s) (h11 : eleven∈s) :
    ((∏ q∈s,(1-loss q.val))+
      ∏ q∈s,(if q=five ∨ q=eleven then -loss q.val else 1-loss q.val))/4 =
      (3871/15457:ℝ)*∏ q∈s,(1-loss q.val) := by
  let O := (s.erase five).erase eleven
  have ne : five≠eleven := fun h => (by decide : (5:ℕ)≠11) (congrArg Subtype.val h)
  have inc : eleven∈s.erase five := mem_erase.mpr ⟨ne.symm,h11⟩
  have factor (f : Nat.Primes → ℝ) : (∏ q∈s,f q)=(∏ q∈O,f q)*f eleven*f five := by
    rw [←prod_erase_mul s f h5,←prod_erase_mul (s.erase five) f inc]
  let f (q : Nat.Primes) := if q=five ∨ q=eleven then -loss q.val else 1-loss q.val
  have rest : (∏ q∈O,f q)=∏ q∈O,(1-loss q.val) := by
    apply prod_congr rfl
    intro q h
    have out := mem_erase.mp h
    exact if_neg (not_or.mpr ⟨(mem_erase.mp out.2).1,out.1⟩)
  change ((∏ q∈s,(1-loss q.val))+(∏ q∈s,f q))/4=_
  rw [factor (fun q => 1-loss q.val),factor f,rest]
  simp only [f,or_true,true_or,if_true]
  norm_num [loss,five,eleven]
  ring

def weight {s : Finset Nat.Primes} (i : s) (M : Motion (degree 0 i)) :=
  keep (degree 0 i) M.fixedCount

theorem weight_mean {s : Finset Nat.Primes} (i : s) :
    uniform (Motion (degree 0 i)) (weight i)=1-loss (primeAt i) := by
  have aux (n : ℕ) [NeZero n] (eq : n=primeAt i) :
      uniform (Motion n) (fun M => keep n M.fixedCount)=1-loss (primeAt i) := by
    subst n
    exact local_mean
  exact aux _ (by simp [degree])

theorem twist_mean {s : Finset Nat.Primes} (i : s) (odd : Odd (primeAt i)) :
    uniform (Motion (degree 0 i)) (fun M => twist 0 i M*weight i M)=
      if i.val=five ∨ i.val=eleven then -loss (primeAt i) else 1-loss (primeAt i) := by
  unfold twist
  by_cases tag : i.val=five ∨ i.val=eleven
  · simp only [tag,if_true,weight]
    have aux (n : ℕ) [NeZero n] (eq : n=primeAt i) (h : primeAt i∣n) :
        uniform (Motion n) (fun M => slopeChar h M*keep n M.fixedCount)= -loss (primeAt i) := by
      subst n
      exact local_twist odd
    exact aux _ (by simp [degree]) _
  · simp only [tag,if_false,one_mul]
    exact weight_mean i

#print axioms corrected_product
#print axioms twist_mean
end
end Arxiv.«2211.10788».SimultaneousPrimitive
