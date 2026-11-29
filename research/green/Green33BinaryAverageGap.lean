import Green33BinaryCertificateTolerance

/-! One rare and T-1 ordinary binary cosets give exactly the proportions
used to certify a uniform positive gap. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation
open scoped Classical

theorem average_gap {I:Type} [Fintype I] [DecidableEq I] (u:Fin 2) (j:Fin 60) (valid:use j=true)
    (a:I) (order:Fintype.card I=quotientCard u) (Q:ℝ) (qp:0<Q) (L:I→ℝ) (R:ℝ) :
    let w:=weights u j
    let p:=density (level j)
    let h:=rightFactor u
    let T:ℝ:=quotientCard u
    let δ:=Q/10^6
    (∀ i:I,(Q/T)*(if i=a then typical w.rare p h else typical w.other p h)-4400*δ≤L i) →
    Q*crossTypical w p h-3300*δ≤R → (∑ i,L i)+R≤32768*δ → False := by
  let T:ℝ:=quotientCard u
  let w:=weights u j
  let p:=density (level j)
  let h:=rightFactor u
  let δ:=Q/10^6
  let A:=typical w.rare p h
  let B:=typical w.other p h
  let C:=crossTypical w p h
  have c:(Fintype.card I:ℝ)=T:=by dsimp only [T];exact_mod_cast order
  have tp:0<T:=by fin_cases u <;> norm_num [T,quotientCard]
  have small:T≤4:=by fin_cases u <;> norm_num [T,quotientCard]
  have dp:0≤δ:=by dsimp only [δ];positivity
  change (∀ i,(Q/T)*(if i=a then A else B)-4400*δ≤L i) →
    Q*C-3300*δ≤R → (∑ i,L i)+R≤32768*δ → False
  intro localBound crossBound budget
  have count:(∑ i:I,if i=a then A else B)=A+(T-1)*B:=by
    have eq:=sum_erase_add univ (fun i:I=>if i=a then A else B) (mem_univ a)
    have rest:(∑ i∈univ.erase a,if i=a then A else B)=((univ.erase a).card:ℝ)*B:=by
      calc _=∑ _i∈univ.erase a,B:=sum_congr rfl (fun i hi=>if_neg (ne_of_mem_erase hi))
           _=_:=by simp
    have erase:=card_erase_add_one (mem_univ a)
    rw [card_univ] at erase
    have real:((univ.erase a).card:ℝ)+1=T:=by rw [←c];exact_mod_cast erase
    rw [rest,if_pos rfl] at eq
    rw [←eq];linear_combination B*real
  have left:=sum_le_sum (s:=(univ:Finset I)) (fun i _=>localBound i)
  simp only [sum_sub_distrib,←mul_sum,count,sum_const,card_univ,nsmul_eq_mul,c] at left
  have mark:T≤A+(T-1)*B+T*C:=real_margin u j valid
  have prod:=mul_le_mul_of_nonneg_left mark (le_of_lt (div_pos qp tp))
  have simpQ:Q/T*T=Q:=div_mul_cancel₀ _ tp.ne'
  rw [mul_add,←mul_assoc,simpQ] at prod
  have tiny:=mul_le_mul_of_nonneg_right small dp
  change _≤32768*δ at budget
  dsimp only [δ] at *
  linarith only [prod,left,crossBound,budget,tiny,qp]

#print axioms average_gap
end Green33EvenOrderDefect
