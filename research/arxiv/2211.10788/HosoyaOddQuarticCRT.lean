import HosoyaOddQuarticPrimeLaw
import HosoyaOddQuadraticProduct

/-! The two positive character factors in the quartic residual over a finite odd Euler product. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.QuarticCRT
open Finset Erdos478.FrobeniusCounts QuadraticCRT
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {s : Finset Nat.Primes} (r : ℕ)

def positiveFactor (i : s) (M : Motion (degree r i)) : ℝ :=
  if i.val=five ∨ i.val=eleven then 1+slopeChar (baseDivides r i) M else 1

theorem prefix_product (h5 : five∈s) (h11 : eleven∈s) (M : Motion (modulus s r)) :
    (∏ i : s, positiveFactor r i (M.reduce (divides r i)))=
      (1+slopeChar (l:=5) ((baseDivides r ⟨five,h5⟩).trans (divides r ⟨five,h5⟩)) M)*
      (1+slopeChar (l:=11) ((baseDivides r ⟨eleven,h11⟩).trans (divides r ⟨eleven,h11⟩)) M) := by
  let a : s := ⟨five,h5⟩
  let b : s := ⟨eleven,h11⟩
  let : Fact (primeAt a).Prime := ⟨a.val.property⟩
  let : Fact (primeAt b).Prime := ⟨b.val.property⟩
  have ne : a≠b := fun h => (by decide : (5:ℕ)≠11) (congrArg primeAt h)
  let C := fun i : s => 1+slopeChar ((baseDivides r i).trans (divides r i)) M
  have eq (i : s) : positiveFactor r i (M.reduce (divides r i))=
      (if i=a then C a else 1)*(if i=b then C b else 1) := by
    by_cases ha : i=a
    · subst i
      rw [positiveFactor,if_pos (Or.inl (rfl : a.val=five)),if_pos rfl,if_neg ne,mul_one,slopeChar_reduce]
    by_cases hb : i=b
    · subst i
      rw [positiveFactor,if_pos (Or.inr (rfl : b.val=eleven)),if_neg ha,if_pos rfl,one_mul,slopeChar_reduce]
    have h5' : i.val≠five := fun h => ha (Subtype.ext h)
    have h11' : i.val≠eleven := fun h => hb (Subtype.ext h)
    simp [positiveFactor,ha,hb,h5',h11']
  simp_rw [eq]
  rw [prod_mul_distrib]
  simp only [prod_ite_eq',mem_univ,if_true,C,a,b]
  rfl

def localPass (v : ℕ → ℝ) (l : Nat.Primes) : ℝ :=
  if l=five ∨ l=eleven then 1-2*v l.val else 1-v l.val

theorem local_mean (A : Erdos478.RootMoments.PrimeAverage) (i : s) (odd : Odd (primeAt i)) :
    uniform (Motion (degree r i)) (fun M => positiveFactor r i M*motionSurvival (primeAt i) (r+1) M)=
    localPass (fun l => truncMass l (r+1)) i.val := by
  by_cases tag : i.val=five ∨ i.val=eleven
  · let V := motionSurvival (primeAt i) (r+1)
    let χ := slopeChar (baseDivides r i)
    have eq : (fun M => positiveFactor r i M*motionSurvival (primeAt i) (r+1) M)=V+(fun M => χ M*V M) := by
      funext M
      change positiveFactor r i M*V M=V M+χ M*V M
      rw [positiveFactor,if_pos tag,add_mul,one_mul]
    rw [eq,map_add,localPass,if_pos tag]
    change uniform _ (motionSurvival _ _)+uniform _ (fun M => slopeChar _ M*motionSurvival _ _ M)=_
    rw [motion_survival_mean A odd,weighted_survival odd r A]
    ring
  · simpa only [positiveFactor,localPass,if_neg tag,one_mul] using motion_survival_mean A odd (r+1)

#print axioms prefix_product
#print axioms local_mean
end
end Arxiv.«2211.10788».OddHosoyaAction.QuarticCRT
