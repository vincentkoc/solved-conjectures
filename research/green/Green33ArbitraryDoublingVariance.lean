import Green33CollisionDifferenceBudget
import Green33SecondFourthCorrelation

/-! A lower variance bound for the second dilation. Off the origin,
only the positive difference surplus and the doubling kernel can reduce
the diagonal contribution. -/
namespace Green33QuadraticDeficit
open Finset Green33TailEnergy Green33EvenOrderDefect Green33DilatedProfile Green33Multiplicity
open Green33TorsionDeficit Green33ReflectionRigidity Green33CrossDilation
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem signed_lower (a b p q:ℝ) (a0:-2≤a) (b0:-2≤b)
    (ap:a≤p) (bq:b≤q) (p0:0≤p) (q0:0≤q): -2*(p+q)≤a*b:=by
  rcases le_total 0 a with pos|neg
  · have h:=mul_le_mul_of_nonneg_left b0 pos
    linarith only [h,ap,q0]
  rcases le_total 0 b with pos|neg'
  · have h:=mul_le_mul_of_nonneg_right a0 pos
    linarith only [h,bq,p0]
  · linarith only [mul_nonneg_of_nonpos_of_nonpos neg neg',p0,q0]

theorem variance_floor (D:Finset G) (c:G) (st:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H):
    let k:ℝ:=D.card
    let T:ℝ:=(twoTorsion G).card
    (k-2)^2-2*((T+1)*(H+4)+T*k)≤∑ z:G,((dilated D z:ℝ)-2)^2 := by
  let k:ℝ:=D.card
  let T:ℝ:=(twoTorsion G).card
  let h (t:G):ℝ:=diffReps D t
  let η:=surplus D c
  let φ:=doubling G
  let f (z:G):ℝ:=dilated D z
  obtain ⟨mass,off⟩:=surplus_budget D c st full H bd
  have hn (t:G):0≤h t:=Nat.cast_nonneg _
  have ep (t:G):0≤η t:=abs_nonneg _
  have h0:h 0=k:=by dsimp only [h,k];rw [shifted_diff D c st,add_zero,←card_reflectedPart,st]
  have eφ:(∑ t:G,η (φ t))≤T*(∑ t:G,η t):=by
    have fiber (z:G):(univ.filter (fun t:G=>t+t=z)).card≤(twoTorsion G).card:=by
      change (groupFiber (doubling G) z).card≤_
      rw [doubling_fiber_count];split_ifs <;> omega
    simpa only [zero_add,φ,T,doubling,AddMonoidHom.add_apply,AddMonoidHom.id_apply] using pull_weight (twoTorsion G).card fiber 0 η ep
  have kernel:(∑ t:G,if φ t=0 then k else 0)=T*k:=by
    rw [←sum_filter,sum_const,nsmul_eq_mul];rfl
  have pt (t:G):(if t=0 then (k-2)^2 else 0)-2*(η t+η (φ t)+(if φ t=0 then k else 0))≤
      (h t-2)*(h (φ t)-2):=by
    by_cases eq:t=0
    · subst t;simp only [if_true,map_zero,h0,←sq]
      linarith only [ep 0,Nat.cast_nonneg (α:=ℝ) D.card,show 0≤k from Nat.cast_nonneg _]
    · rw [if_neg eq,zero_sub]
      have a:=off t
      rw [if_neg eq,add_zero] at a
      have b:=off (φ t)
      have budget:0≤(if φ t=0 then k else 0):=by split_ifs <;> positivity
      have l:=signed_lower (h t-2) (h (φ t)-2) (η t) (η (φ t)+(if φ t=0 then k else 0))
        (by linarith only [hn t]) (by linarith only [hn (φ t)])
        (by linarith only [a]) (by linarith only [b]) (ep t) (add_nonneg (ep _) budget)
      linarith only [l]
  have sum:=sum_le_sum (s:=univ) (fun t _=>pt t)
  simp only [sum_sub_distrib,←mul_sum,sum_add_distrib,sum_ite_eq',mem_univ,if_true,kernel] at sum
  have fm:(∑ z:G,f z)=k^2:=by dsimp only [f,k];exact_mod_cast dilated_mass D
  have hm:(∑ z:G,h z)=k^2:=by dsimp only [h,k];exact_mod_cast slope_mass D id id
  have image:k^2≤∑ t:G,h (φ t):=by
    have l:=slice_floor D univ φ (fun _ _ _=>mem_univ _)
    rw [card_univ] at l
    dsimp only [k,h];exact_mod_cast Nat.le_of_mul_le_mul_left l (Fintype.card_pos (α:=G))
  have en:(∑ z:G,f z^2)=∑ t:G,h t*h (φ t):=by
    have v:=labeled_energy D D φ
    change (∑ z:G,(slopeCount D twice z)^2)=_ at v
    simp only [double_count] at v
    dsimp only [f,h];exact_mod_cast v
  have unfold1:(∑ z:G,(f z-2)^2)=(∑ z:G,f z^2)-4*(∑ z:G,f z)+(∑ _z:G,(4:ℝ)):=by
    simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib];exact sum_congr rfl (fun _ _=>by ring)
  have unfold2:(∑ t:G,(h t-2)*(h (φ t)-2))=(∑ t:G,h t*h (φ t))-2*(∑ t:G,h t)-
      2*(∑ t:G,h (φ t))+(∑ _t:G,(4:ℝ)):=by
    simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib];exact sum_congr rfl (fun _ _=>by ring)
  change (k-2)^2-2*((T+1)*(H+4)+T*k)≤∑ z:G,(f z-2)^2
  rw [unfold1,en,fm]
  rw [unfold2,hm] at sum
  change (∑ t:G,η t)≤(H:ℝ)+4 at mass
  have times:=mul_le_mul_of_nonneg_left mass (show 0≤T from Nat.cast_nonneg _)
  linarith only [sum,image,mass,times,eφ]

#print axioms variance_floor
end Green33QuadraticDeficit
