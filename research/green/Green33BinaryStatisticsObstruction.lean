import Green33BinaryCertificateSum
import Green33BinaryAverageGap

/-! A distribution-free obstruction from the stated first moments,
local squared moments, mixed moments and exceptional-site count. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem statistics_obstruction (u:Fin 2) (j:Fin 60) (valid:use j=true) (π:G→+K) (onto:Function.Surjective π)
    (a:K) (order:Fintype.card K=quotientCard u) (g:G→ℕ) (x y:G→Fin 2) :
    let Q:ℝ:=Fintype.card G
    let δ:=Q/10^6
    let T:ℝ:=quotientCard u
    let p:=density (level j)
    let h:=rightFactor u
    let W:=groupFiber π
    let X (z:G):ℝ:=(x z).val
    let Y (z:G):ℝ:=rightBit u (y z)
    (∀ i:K, |(∑ z∈W i,(g z:ℝ))-2*(W i).card|≤δ ∧
      |(∑ z∈W i,X z)-p*(W i).card|≤δ ∧ |(∑ z∈W i,Y z)-h*p*(W i).card|≤δ ∧
      (∑ z∈W i,(g z:ℝ)^2)≤6*(W i).card+δ) →
    |(∑ z:G,X z*Y z)-h*p^2*Q|≤δ →
    |(∑ z:G,(g z:ℝ)*X z)-2*p*Q|≤δ → |(∑ z:G,(g z:ℝ)*Y z)-2*h*p*Q|≤δ →
    ((univ.filter (fun z:G=>(g z:ℤ)%5≠predicted u j (classOf a (π z)) (x z) (y z))).card:ℝ)≤δ → False := by
  let Q:ℝ:=Fintype.card G
  let δ:=Q/10^6
  let T:ℝ:=quotientCard u
  let p:=density (level j)
  let h:=rightFactor u
  let W:=groupFiber π
  let w:=weights u j
  let X (z:G):ℝ:=(x z).val
  let Y (z:G):ℝ:=rightBit u (y z)
  let L (i:K):ℝ:=∑ z∈W i,localPrice (color w (classOf a i)) (g z) (X z) (Y z)
  let R:ℝ:=∑ z:G,mixedPrice w (g z) (X z) (Y z)
  dsimp only
  intro cells pairs left right bad
  have qp:0<Q:=by dsimp only [Q];exact_mod_cast Fintype.card_pos
  have dp:0≤δ:=by dsimp only [δ];positivity
  have tp:0<T:=by dsimp only [T];rw [←order];positivity
  apply average_gap u j valid a order Q qp L R
  · intro i
    have vol:T*((W i).card:ℝ)=Q:=by dsimp only [T,W,Q];rw [←order];exact_mod_cast equal_fibers π onto i
    have div:Q/T=(W i).card:=(div_eq_iff tp.ne').mpr (by linarith only [vol])
    obtain ⟨gm,xm,ym,en⟩:=cells i
    have price:=local_tolerance u j (classOf a i) (W i).card p h _ _ _ _ δ dp gm xm ym en
    change (Q/T)*(if i=a then typical w.rare p h else typical w.other p h)-4400*δ≤L i
    rw [div]
    have tag:typical (color w (classOf a i)) p h=(if i=a then typical w.rare p h else typical w.other p h):=by
      by_cases eq:i=a <;> simp [classOf,eq,color]
    rw [←tag]
    dsimp only [L,localPrice];simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
    dsimp only at price
    change (W i).card*typical (color w (classOf a i)) p h-4400*δ≤_ at price
    linarith only [price]
  · have price:=cross_tolerance u j Q p h _ _ _ δ pairs left right
    change Q*crossTypical w p h-3300*δ≤R
    dsimp only [R,mixedPrice];simp only [sum_add_distrib,←mul_sum]
    exact price
  · have pt:=summed_cost u j valid π a g x y
    exact pt.trans (mul_le_mul_of_nonneg_left bad (by norm_num))

#print axioms statistics_obstruction
end Green33EvenOrderDefect
