import Green33TernaryCharacterWindow

/-! The first two traces of the character parameters count the
identity label and the ordered opposite pairs of the set. -/
namespace Green33TernaryDeficit
open Finset Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem amplitude_traces (D:Finset G) (stable:reflectedPart D 0=D) :
    (∑ χ,amplitude D χ)=(Fintype.card G:ℂ)*(if 0∈D then 1 else 0) ∧
      (∑ χ,(amplitude D χ)^2)=(Fintype.card G:ℂ)*D.card := by
  have negmem (a:G) (ha:a∈D) : -a∈D:=by
    have h:a∈reflectedPart D 0:=stable.symm ▸ ha
    simpa only [zero_sub] using (mem_filter.mp h).2
  constructor
  · unfold amplitude
    rw [sum_comm]
    simp only [AddChar.sum_apply_eq_ite,sum_ite_eq',mul_ite,mul_one,mul_zero]
  have expand (χ:AddChar G ℂ):(amplitude D χ)^2=∑ a∈D,∑ b∈D,χ (a+b):=by
    simp only [amplitude,pow_two,sum_mul,mul_sum,χ.map_add_eq_mul]
    exact sum_comm
  rw [sum_congr rfl (fun χ _=>expand χ),sum_comm]
  have row (a:G) (ha:a∈D):(∑ χ:AddChar G ℂ,∑ b∈D,χ (a+b))=(Fintype.card G:ℂ):=by
    rw [sum_comm]
    simp only [AddChar.sum_apply_eq_ite,add_eq_zero_iff_neg_eq,sum_ite_eq,negmem a ha,if_true]
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul,mul_comm]

theorem parameter_traces (D:Finset G) (stable:reflectedPart D 0=D) (ternary:∀ a:G,a+a+a=0) :
    let e:ℤ:=if 0∈D then 1 else 0
    (∑ χ,parameter D χ)=(Fintype.card G:ℤ)*(2*e+1) ∧
      (∑ χ,(parameter D χ)^2)=(Fintype.card G:ℤ)*(4*(D.card:ℤ)+4*e+1) := by
  let e:ℤ:=if 0∈D then 1 else 0
  have ec:(e:ℂ)=if 0∈D then 1 else 0:=by dsimp only [e];split_ifs <;> norm_num
  obtain ⟨first,second⟩:=amplitude_traces D stable
  rw [←ec] at first
  have f:(∑ χ:AddChar G ℂ,(parameter D χ:ℂ))=(Fintype.card G:ℂ)*(2*(e:ℂ)+1):=by
    simp only [parameter_eq D stable ternary,sum_add_distrib,←mul_sum,first,sum_const,
      card_univ,AddChar.card_eq,nsmul_eq_mul,mul_one]
    ring
  have point (χ:AddChar G ℂ) : (parameter D χ:ℂ)^2=4*(amplitude D χ)^2+4*amplitude D χ+1:=by
    rw [parameter_eq D stable ternary χ];ring
  have g:(∑ χ:AddChar G ℂ,(parameter D χ:ℂ)^2)=(Fintype.card G:ℂ)*(4*(D.card:ℂ)+4*(e:ℂ)+1):=by
    simp only [point,sum_add_distrib,←mul_sum,first,second,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,mul_one]
    ring
  change (∑ χ,parameter D χ)=(Fintype.card G:ℤ)*(2*e+1) ∧ _
  constructor
  · exact_mod_cast f
  · change (∑ χ,(parameter D χ)^2)=(Fintype.card G:ℤ)*(4*(D.card:ℤ)+4*e+1)
    exact_mod_cast g

#print axioms amplitude_traces
#print axioms parameter_traces
end Green33TernaryDeficit
