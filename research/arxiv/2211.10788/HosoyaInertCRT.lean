import HosoyaOddQuadraticProduct

/-! Factorization of the inert survival weight across odd auxiliary primes. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Inert
open Finset Erdos478.FrobeniusCounts QuadraticCRT
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {s : Finset Nat.Primes} (r : ℕ)

def factor (i : s) (M : Motion (degree r i)) : ℝ :=
  (if i.val=five then 1-slopeChar (baseDivides r i) M else 1)*
  (if i.val=eleven then 3-slopeChar (baseDivides r i) M else 1)

theorem factor_product (h5 : five∈s) (h11 : eleven∈s) (M : Motion (modulus s r)) :
    (∏ i : s, factor r i (M.reduce (divides r i)))=
      (1-slopeChar (l:=5) ((baseDivides r ⟨five,h5⟩).trans (divides r ⟨five,h5⟩)) M)*
      (3-slopeChar (l:=11) ((baseDivides r ⟨eleven,h11⟩).trans (divides r ⟨eleven,h11⟩)) M) := by
  let a : s := ⟨five,h5⟩
  let b : s := ⟨eleven,h11⟩
  let χ := fun i : s => slopeChar ((baseDivides r i).trans (divides r i)) M
  have eq (i : s) : factor r i (M.reduce (divides r i))=
      (if i=a then 1-χ a else 1)*(if i=b then 3-χ b else 1) := by
    have ea : i.val=five ↔ i=a := ⟨fun e => Subtype.ext e,fun e => e ▸ rfl⟩
    have eb : i.val=eleven ↔ i=b := ⟨fun e => Subtype.ext e,fun e => e ▸ rfl⟩
    simp only [factor,slopeChar_reduce,ea,eb]
    by_cases h : i=a
    · subst i; by_cases k : a=b <;> simp [k,χ]
    · by_cases k : i=b
      · subst i; simp [h,χ]
      · simp [h,k]
  simp_rw [eq]
  rw [prod_mul_distrib]
  simp only [prod_ite_eq',mem_univ,if_true,χ,a,b]
  rfl

def localValue (v : ℕ → ℝ) (l : Nat.Primes) : ℝ :=
  if l=five then 1 else if l=eleven then 3-2*v l.val else 1-v l.val

theorem local_average (A : Erdos478.RootMoments.PrimeAverage) (i : s) (odd : Odd (primeAt i)) :
    uniform (Motion (degree r i)) (fun M => factor r i M*motionSurvival (primeAt i) (r+1) M)=
    localValue (fun l => truncMass l (r+1)) i.val := by
  let V := motionSurvival (primeAt i) (r+1)
  let χ := slopeChar (baseDivides r i)
  have m (a : ℝ) : uniform (Motion (degree r i)) (fun M => (a - χ M)*V M)=
      a*(1-truncMass (primeAt i) (r+1))+truncMass (primeAt i) (r+1) := by
    have eq : (fun M => (a-χ M)*V M)=a • V-(fun M => χ M*V M) := by
      funext M; change _=a*V M-_ ; ring
    rw [eq,map_sub,map_smul]
    change a*uniform _ (motionSurvival _ _)-uniform _ (fun M => slopeChar _ M*motionSurvival _ _ M)=_
    rw [motion_survival_mean A odd,weighted_survival odd r A]; ring
  have diff : five≠eleven := fun e => (by decide : (5:ℕ)≠11) (congrArg Subtype.val e)
  by_cases h : i.val=five
  · have e : i.val≠eleven := h ▸ diff
    simp only [factor,localValue,if_pos h,if_neg e,mul_one]
    change uniform _ (fun M => (1-χ M)*V M)=_
    rw [m]; ring
  by_cases e : i.val=eleven
  · simp only [factor,localValue,if_neg h,if_pos e,one_mul]
    change uniform _ (fun M => (3-χ M)*V M)=_
    rw [m]; change 3*(1-truncMass _ _)+truncMass _ _=3-2*truncMass _ _; ring
  simpa only [factor,localValue,if_neg h,if_neg e,one_mul] using motion_survival_mean A odd (r+1)

#print axioms factor_product
#print axioms local_average
end
end Arxiv.«2211.10788».OddHosoyaAction.Inert
