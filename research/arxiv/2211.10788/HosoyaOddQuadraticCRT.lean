import HosoyaOddWeightedSurvival
import HosoyaOddQuadraticMean
import HosoyaOddCoprimeMotions

/-! The two exceptional character factors in a Chinese remainder decomposition. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem slopeChar_reduce {l d n : ℕ} [Fact l.Prime] (h : d∣n) (k : l∣d) (M : Motion n) :
    slopeChar k (M.reduce h)=slopeChar (k.trans h) M := by
  exact congrArg (fun m : Motion l => ((quadraticChar (ZMod l) m.slope.val : ℤ) : ℝ))
    (Motion.reduce_trans h k M)

namespace QuadraticCRT
def five : Nat.Primes := ⟨5,by decide⟩
def eleven : Nat.Primes := ⟨11,by decide⟩
abbrev primeAt {t : Finset Nat.Primes} (i : t) := i.val.val
instance {t : Finset Nat.Primes} (i : t) : Fact (primeAt i).Prime := ⟨i.val.property⟩

variable {t : Finset Nat.Primes} (r : ℕ)
abbrev degree (i : t) := (primeAt i)^(r+1)
abbrev modulus (t : Finset Nat.Primes) (r : ℕ) := ∏ i : t,degree r i
theorem divides (i : t) : degree r i∣modulus t r := dvd_prod_of_mem _ (mem_univ i)
theorem baseDivides (i : t) : primeAt i∣degree r i := dvd_pow_self _ (Nat.succ_ne_zero r)
theorem coprime : Pairwise (fun i j : t => (degree r i).Coprime (degree r j)) := by
  intro i j diff
  exact (((Nat.coprime_primes i.val.property j.val.property).mpr
    (fun e => diff (Subtype.ext (Subtype.ext e)))).pow_left _).pow_right _

def twist (i : t) (M : Motion (degree r i)) : ℝ :=
  if i.val=five ∨ i.val=eleven then slopeChar (baseDivides r i) M else 1

theorem twists (h5 : five∈t) (h11 : eleven∈t) (M : Motion (modulus t r)) :
    (∏ i : t,twist r i (M.reduce (divides r i)))=
      (signProduct ((baseDivides r ⟨five,h5⟩).trans (divides r ⟨five,h5⟩))
        ((baseDivides r ⟨eleven,h11⟩).trans (divides r ⟨eleven,h11⟩)) M:ℝ) := by
  let a : t := ⟨five,h5⟩
  let b : t := ⟨eleven,h11⟩
  let : Fact (primeAt a).Prime := ⟨a.val.property⟩
  let : Fact (primeAt b).Prime := ⟨b.val.property⟩
  have ne : a≠b := fun h => (by decide : (5:ℕ)≠11) (congrArg primeAt h)
  let C := fun i : t => slopeChar ((baseDivides r i).trans (divides r i)) M
  have eq (i : t) : twist r i (M.reduce (divides r i))=
      (if i=a then C a else 1)*(if i=b then C b else 1) := by
    by_cases ha : i=a
    · subst i
      rw [twist,if_pos (Or.inl (rfl : a.val=five)),if_pos rfl,if_neg ne,mul_one]
      exact slopeChar_reduce ..
    by_cases hb : i=b
    · subst i
      rw [twist,if_pos (Or.inr (rfl : b.val=eleven)),if_neg ha,if_pos rfl,one_mul]
      exact slopeChar_reduce ..
    have h5' : i.val≠five := fun h => ha (Subtype.ext h)
    have h11' : i.val≠eleven := fun h => hb (Subtype.ext h)
    simp [twist,ha,hb,h5',h11']
  simp_rw [eq]
  rw [prod_mul_distrib]
  simp only [prod_ite_eq',mem_univ,if_true]
  change (_:ℝ)*_=(((_ : ℤ)*_ : ℤ):ℝ)
  rw [Int.cast_mul]
  rfl

#print axioms twists
end QuadraticCRT
end
end Arxiv.«2211.10788».OddHosoyaAction
