import HosoyaSplitConductorCharacters
import HosoyaSplitFiniteDegreeSum

/-! Closed finite product for the split contribution, including the dyadic,
fifth and eleventh conductor corrections. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset OddHosoyaAction
open scoped Classical
noncomputable section

private theorem sector_sum (S : Finset Nat.Primes) (a b c : S) (ba : b≠a) (ca : c≠a) (cb : c≠b)
    (qc : prime S c=11) (k : ℕ) (v : Bool) :
    let F := fun p => 1-truncMass p (k+1)
    (∑ f : S → State (k+1),∏ l,sector a b c (prime S) v l (f l)) =
      (if v then 2*F 2-5/4 else 1/2)*(2*F 5-1)*(if v then 2*F 11-1 else F 11)*
        ∏ l∈remaining a b c,F (prime S l) := by
  let F := fun p => 1-truncMass p (k+1)
  let M (l : S) := ∑ s : State (k+1), sector a b c (prime S) v l s
  have da : M a=(if v then 2*F 2-5/4 else 1/2) := by
    cases v
    · simpa only [M,sector,eq_self,if_true,twoWeight,Bool.false_eq_true,if_false] using dyadic_odd_short k
    · simpa only [M,sector,eq_self,if_true,twoWeight,F] using dyadic_even_short k
  have db : M b=2*F 5-1 := by
    simpa only [M,sector,ba,if_false,eq_self,if_true,conductorWeight,F] using ramified_odd_sum (p:=5) (by decide) (k+1)
  have dc : M c=(if v then 2*F 11-1 else F 11) := by
    cases v
    · simpa only [M,sector,ca,cb,if_false,Bool.false_eq_true,and_false,qc,F] using sum_states (p:=11) (by decide) (k+1)
    · simpa only [M,sector,ca,cb,if_false,eq_self,true_and,if_true,conductorWeight,F] using ramified_odd_sum (p:=11) (by decide) (k+1)
  have tail : (∏ l∈remaining a b c,M l)=∏ l∈remaining a b c,F (prime S l) := by
    apply prod_congr rfl
    intro l hl
    obtain ⟨x,y,z⟩ := remaining_ne hl
    simpa only [M,sector,x,y,z,if_false,false_and,F] using sum_states l.val.property (k+1)
  rw [←Fintype.prod_sum]
  change (∏ l,M l)=_
  rw [prod_three a b c ba ca cb M,da,db,dc,tail]

def mass (S : Finset Nat.Primes) (h2 : pTwo∈S) (h5 : pFive∈S) (h11 : pEleven∈S) (v : ℕ → ℝ) : ℝ :=
  ((2*(1-v 5)-1)/2)*((1-v 11)/2+(2*(1-v 2)-5/4)*(2*(1-v 11)-1))*
    ∏ l∈remaining (⟨pTwo,h2⟩ : S) ⟨pFive,h5⟩ ⟨pEleven,h11⟩,(1-v (prime S l))

theorem finite_product (S : Finset Nat.Primes) (h2 : pTwo∈S) (h5 : pFive∈S) (h11 : pEleven∈S) (k : ℕ) :
    fieldSum S (k+1)=mass S h2 h5 h11 (fun l => truncMass l (k+1)) := by
  let a : S := ⟨pTwo,h2⟩
  let b : S := ⟨pFive,h5⟩
  let c : S := ⟨pEleven,h11⟩
  have ba : b≠a := fun h => (by decide : (5:ℕ)≠2) (congrArg (prime S) h)
  have ca : c≠a := fun h => (by decide : (11:ℕ)≠2) (congrArg (prime S) h)
  have cb : c≠b := fun h => (by decide : (11:ℕ)≠5) (congrArg (prime S) h)
  let G (v : Bool) (f : S → State (k+1)) := ∏ l,sector a b c (prime S) v l (f l)
  have entry (f : S → State (k+1)) : coeff S f*(Module.finrank ℚ (TestField (conductor S f) (shortOrder S f)):ℝ)⁻¹ =
      (1/2:ℝ)*(G false f+G true f) := by
    unfold coeff conductor shortOrder
    rw [corrected_weight S f]
    have h := sector_product S h2 h5 h11 f
    change _=1/2*((∏ l,sector a b c (prime S) false l (f l))+(∏ l,sector a b c (prime S) true l (f l)))
    rw [←h]
    ring
  unfold fieldSum
  simp_rw [entry]
  rw [←mul_sum,sum_add_distrib]
  have r (v : Bool) := sector_sum S a b c ba ca cb rfl k v
  change 1/2*((∑ f,G false f)+∑ f,G true f)=_
  rw [r false,r true]
  simp only [Bool.false_eq_true,if_false,if_true,mass,a,b,c]
  ring

#print axioms finite_product
end
end Arxiv.«2211.10788».HosoyaSplitDensity
