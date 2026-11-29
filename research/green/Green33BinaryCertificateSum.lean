import Green33BinaryCertificateTolerance
import Green33EvenOrderDoublingCosets

/-! Sum the pointwise integer certificate over binary cells. Each
quadratic cost is charged to its own cell, while the three pair and
mixed moments are charged only once on the whole group. -/
namespace Green33EvenOrderDefect
open Finset
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K]

def classOf (a i:K):Fin 2:=if i=a then 0 else 1
noncomputable def localPrice (a:ColorWeight) (n x y:ℝ):ℝ:=
  a.offset+a.mean*n+a.left*x+a.right*y-a.energy*n^2
noncomputable def mixedPrice (w:Weights) (n x y:ℝ):ℝ:=
  w.pair*(x*y)+w.crossL*(n*x)+w.crossR*(n*y)

theorem summed_cost (u:Fin 2) (j:Fin 60) (valid:use j=true) (π:G→+K) (a:K)
    (g:G→ℕ) (x y:G→Fin 2):
    let w:=weights u j
    let X (z:G):ℝ:=(x z).val
    let Y (z:G):ℝ:=rightBit u (y z)
    let bad:=univ.filter (fun z:G=>(g z:ℤ)%5≠predicted u j (classOf a (π z)) (x z) (y z))
    (∑ i:K,∑ z∈groupFiber π i,localPrice (color w (classOf a i)) (g z) (X z) (Y z))+
      (∑ z:G,mixedPrice w (g z) (X z) (Y z))≤32768*(bad.card:ℝ) := by
  let w:=weights u j
  let X (z:G):ℝ:=(x z).val
  let Y (z:G):ℝ:=rightBit u (y z)
  let ok (z:G):Prop:=(g z:ℤ)%5=predicted u j (classOf a (π z)) (x z) (y z)
  let L (z:G):ℝ:=localPrice (color w (classOf a (π z))) (g z) (X z) (Y z)
  let P (z:G):ℝ:=mixedPrice w (g z) (X z) (Y z)
  have pt (z:G):L z+P z≤ if ok z then (0:ℝ) else 32768:=by
    have cost:=integer_cost u j (classOf a (π z)) (x z) (y z) (g z) valid
    have real:=Int.cast_le (R:=ℝ) |>.mpr cost
    dsimp only [base,slope] at real
    by_cases h:ok z
    · rw [if_pos h,add_zero] at real;rw [if_pos h]
      push_cast at real;dsimp only [L,P,localPrice,mixedPrice,w,X,Y];linarith only [real]
    · rw [if_neg h] at real;rw [if_neg h]
      push_cast at real;dsimp only [L,P,localPrice,mixedPrice,w,X,Y];linarith only [real]
  have tot:=sum_le_sum (s:=univ) (fun z _=>pt z)
  have groups:(∑ i:K,∑ z∈groupFiber π i,localPrice (color w (classOf a i)) (g z) (X z) (Y z))=∑ z:G,L z:=by
    calc _=∑ i:K,∑ z∈groupFiber π i,L z:=by
           apply sum_congr rfl;intro i _;apply sum_congr rfl;intro z hz
           dsimp only [L];rw [(mem_filter.mp hz).2]
         _=_:=by simpa only [groupFiber] using sum_fiberwise_of_maps_to (s:=(univ:Finset G))
                   (t:=(univ:Finset K)) (g:=π) (fun _ _=>mem_univ _) L
  change (∑ i:K,∑ z∈groupFiber π i,localPrice (color w (classOf a i)) (g z) (X z) (Y z))+
    (∑ z:G,P z)≤32768*((univ.filter (fun z:G=>¬ok z)).card:ℝ)
  rw [groups];rw [sum_add_distrib] at tot
  apply tot.trans_eq
  calc (∑ z:G,if ok z then (0:ℝ) else 32768)=∑ z:G,if ¬ok z then (32768:ℝ) else 0:=by
           apply sum_congr rfl;intro z _;by_cases h:ok z <;> simp [h]
       _=_:=by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

#print axioms summed_cost
end Green33EvenOrderDefect
