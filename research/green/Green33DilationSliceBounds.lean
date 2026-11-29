import Green33LocalizedDilationEnergy
import Green33AsymmetricFibers

/-! Cauchy--Schwarz gives a lower bound on the mass of differences
in a dilation image, localized to any union of output cosets. A bounded
difference profile gives the complementary upper bounds. -/
namespace Green33EvenOrderDefect
open Finset Green33TailEnergy Green33AsymmetricGap
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem slice_floor (A U:Finset G) (φ:G→+G) (support:∀ a∈A,∀ b:G,a+φ b∈U) :
    Fintype.card G*A.card^2≤U.card*(∑ t:G,diffReps A (φ t)):=by
  let f:=labeled A univ φ
  have zero (z:G) (out:z∉U):f z=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ab,eq⟩:=mem_filter.mp hp
    exact out (eq ▸ support p.1 (mem_product.mp ab).1 p.2)
  have mass:(∑ z∈U,f z)=A.card*Fintype.card G:=by
    rw [sum_subset (subset_univ U) (fun z _ out=>zero z out)]
    simpa only [f,card_univ] using labeled_mass A univ φ
  have du (t:G):diffReps (univ:Finset G) t=Fintype.card G:=by simp [←finish_card]
  have energy:(∑ z∈U,f z^2)=Fintype.card G*(∑ t:G,diffReps A (φ t)):=by
    rw [sum_subset (subset_univ U) (fun z _ out=>by rw [zero z out];rfl)]
    simpa only [f,du,←mul_sum] using labeled_energy A univ φ
  have cs:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=f)
  rw [mass,energy] at cs
  by_contra! lt
  have bad:=Nat.mul_lt_mul_of_pos_left lt (Fintype.card_pos (α:=G))
  nlinarith only [cs,bad]

theorem slice_roof (A D:Finset G) (φ:G→+G) (s:G)
    (bd:∀ t,diffReps D t≤2+(if t=0 then D.card else 0)+(if t=s then 2 else 0)) :
    (∑ z,(labeled A D φ z)^2)≤2*(∑ t:G,diffReps A (φ t))+(D.card+2)*A.card := by
  rw [labeled_energy]
  have cap (t:G):diffReps A (φ t)≤A.card:=by rw [←finish_card];exact card_filter_le _ _
  have each (t:G):diffReps D t*diffReps A (φ t)≤2*diffReps A (φ t)+
      (if t=0 then D.card*A.card else 0)+(if t=s then 2*A.card else 0):=by
    have up:=Nat.mul_le_mul_right (diffReps A (φ t)) (bd t)
    have ac:=cap t
    have kc:=Nat.mul_le_mul_left D.card ac
    split_ifs at up ⊢ <;> nlinarith only [up,ac,kc]
  apply (sum_le_sum (s:=univ) (fun z _=>each z)).trans_eq
  simp only [sum_add_distrib,←mul_sum,sum_ite_eq',mem_univ,if_true];ring

theorem image_budget (D:Finset G) (φ:G→+G) (s:G) (B:ℕ)
    (fiber:∀ z:G,(univ.filter (fun x=>φ x=z)).card≤B)
    (bd:∀ t,diffReps D t≤2+(if t=0 then D.card else 0)+(if t=s then 2 else 0)) :
    (∑ t:G,diffReps D (φ t))≤2*Fintype.card G+B*(D.card+2):=by
  have sum:=sum_le_sum (s:=univ) (fun x _=>bd (φ x))
  simp only [sum_add_distrib,←sum_filter,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at sum
  have p:=Nat.mul_le_mul_right D.card (fiber 0)
  have h:=fiber s
  nlinarith only [sum,p,h]

#print axioms slice_floor
#print axioms slice_roof
#print axioms image_budget
end Green33EvenOrderDefect
