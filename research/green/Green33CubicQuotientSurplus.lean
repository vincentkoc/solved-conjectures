import Green33TernaryCharacterWindow
import Green33OppositeSurplusPair
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! A cubic character sees an integral squared parameter even when
only the quotient, rather than the full group, is killed by three. -/
namespace Green33CrossDilation
open Finset Green33ReflectionRigidity Green33Multiplicity Green33TernaryDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem cubic_pair (χ:AddChar G ℂ) (cube:∀ a,χ a^3=1) (a:G) :
    χ (-a)=(χ a)^2 ∧ χ a+χ (-a)=(if χ a=1 then 3 else 0)-1 := by
  have neg:χ (-a)=(χ a)^2:=by
    calc χ (-a)=χ (-a)*(χ a)^3:=by rw [cube,mul_one]
         _=(χ (-a)*χ a)*(χ a)^2:=by ring
         _=_:=by rw [←χ.map_add_eq_mul,neg_add_cancel,χ.map_zero_eq_one,one_mul]
  refine ⟨neg,?_⟩
  rw [neg]
  by_cases eq:χ a=1
  · rw [if_pos eq,eq];norm_num
  rw [if_neg eq]
  have p:(χ a-1)*((χ a)^2+χ a+1)=0:=by linear_combination cube a
  have fac:=(mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr eq)
  linear_combination fac

omit [Fintype G] in
theorem cubic_integer (D:Finset G) (stable:reflectedPart D 0=D)
    (χ:AddChar G ℂ) (cube:∀ a,χ a^3=1) :
    (parameter D χ:ℂ)=2*amplitude D χ+1 := by
  have total:=sum_congr (s₁:=D) rfl (fun a _=>(cubic_pair χ cube a).2)
  simp only [sum_add_distrib,reflected_sum D stable (fun a=>χ a),sum_sub_distrib,
    ←sum_filter,sum_const,nsmul_eq_mul,mul_one] at total
  simp only [parameter,Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast,amplitude]
  linear_combination -total

omit [AddCommGroup G] in
private theorem weighted {I:Type} (S:Finset I) (f:I→G) (χ:G→ℂ):
    (∑ z:G,((S.filter (fun x=>f x=z)).card:ℂ)*χ z)=∑ x∈S,χ (f x):=by
  simp only [card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
  rw [sum_comm];simp

theorem squared_cubic_character (D:Finset G) (s:G) (stable:reflectedPart D 0=D)
    (χ:AddChar G ℂ) (nz:χ≠0) (cube:∀ a,χ a^3=1)
    (prof:∀ z,reps D z+diagonalReps D z=
      (if z=0 then D.card+1 else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    (parameter D χ)^2=4*(D.card:ℤ)+13 ∨ (parameter D χ)^2=4*(D.card:ℤ)-11 := by
  let x:=amplitude D χ
  have r:(∑ z:G,(reps D z:ℂ)*χ z)=x^2:=by
    unfold reps;rw [weighted]
    simp only [x,amplitude,sum_product,χ.map_add_eq_mul,pow_two,sum_mul,mul_sum]
    exact sum_comm
  have d:(∑ z:G,(diagonalReps D z:ℂ)*χ z)=x:=by
    unfold diagonalReps;rw [weighted]
    change (∑ a∈D,χ (a+a))=∑ a∈D,χ a
    rw [←reflected_sum D stable (fun a=>χ a)]
    apply sum_congr rfl;intro a _
    rw [χ.map_add_eq_mul,←sq,←(cubic_pair χ cube a).1]
  have pt (z:G): (reps D z:ℂ)*χ z+(diagonalReps D z:ℂ)*χ z =
      2*χ z+(if z=0 then (D.card:ℂ)-1 else 0)+
        (if z=s then 2*χ s else 0)+(if z=-s then 2*χ (-s) else 0):=by
    have h:=congrArg (fun n:ℕ=>(n:ℂ)) (prof z)
    push_cast at h
    have atom (a:G): (if z=a then (2:ℂ) else 0)*χ z=if z=a then 2*χ a else 0:=by
      by_cases eq:z=a <;> simp [eq]
    have center:(if z=0 then (D.card:ℂ)+1 else 2)*χ z =
        2*χ z+(if z=0 then (D.card:ℂ)-1 else 0):=by
      by_cases eq:z=0 <;> simp [eq] <;> ring
    rw [←add_mul,h,add_mul,add_mul,atom,atom,center]
  have total:=sum_congr (s₁:=(univ:Finset G)) rfl (fun z _=>pt z)
  simp only [sum_add_distrib,r,d,←mul_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr nz,mul_zero,
    sum_ite_eq',mem_univ,if_true,zero_add] at total
  have p:= (cubic_pair χ cube s).2
  have integ:=cubic_integer D stable χ cube
  change (parameter D χ:ℂ)=2*x+1 at integ
  by_cases one:χ s=1
  · left
    have eq:((parameter D χ:ℤ):ℂ)^2=4*(D.card:ℂ)+13:=by
      rw [integ];rw [if_pos one] at p;linear_combination 4*total+8*p
    exact_mod_cast eq
  · right
    have eq:((parameter D χ:ℤ):ℂ)^2=4*(D.card:ℂ)-11:=by
      rw [integ];rw [if_neg one] at p;linear_combination 4*total+8*p
    exact_mod_cast eq

#print axioms cubic_pair
#print axioms cubic_integer
#print axioms squared_cubic_character
end Green33CrossDilation
