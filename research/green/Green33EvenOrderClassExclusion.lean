import Green33BinaryBadSites
import Green33ExactBinaryColors
import Green33BinaryStatisticsObstruction
import Green33EvenOrderCrossMoments
import Green33BinaryLevelMass

/-! Every regular residue class is excluded at squared deficit one by
its binary-coset certificate. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation Green33DilatedProfile Green33ReflectionRigidity
open Green33Multiplicity Green33TorsionDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem right_real (u y:Fin 2):(rightBit u y:ℝ)=rightFactor u*(y.val:ℝ):=by
  fin_cases u <;> simp [rightBit,rightFactor]

theorem regular_one_excluded (D:Finset G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (odd:D.card%2=1) (size:D.card^2=2*Fintype.card G+1) (regular:D.card%3≠1)
    (big:10^36≤D.card) : False := by
  let _ : Fintype (DoubleQuot G):=Fintype.ofFinite _
  let π:=projection G
  let j:Fin 60:=⟨D.card%60,Nat.mod_lt _ (by decide)⟩
  let k:ℝ:=D.card
  let Q:ℝ:=Fintype.card G
  let r:=level j
  let p:=density r
  let δ:=Q/10^6
  let f:=dilated D
  let g:=slopeCount D fourfold
  let X:=indicator f r
  have hk:10^36≤k:=by dsimp only [k];exact_mod_cast big
  have vol:k^2=2*Q+1:=by dsimp only [k,Q];exact_mod_cast size
  have qpos:0<Q:=by dsimp only [Q];exact_mod_cast Fintype.card_pos
  have weaken:Q/10^8≤δ:=by dsimp only [δ];linarith
  have low:r≤1:=by dsimp [r,level,j];omega
  have phase:2*D.card%3=r:=by dsimp [r,level,j];omega
  have valid:use j=true:=by simpa only [use,decide_eq_true_eq,j] using (show (D.card%60)%2=1 ∧ (D.card%60)%3≠1 by omega)
  obtain ⟨u,s,a,tc,order,twiceS,ps,snz,prof,colors⟩:=exact_colors D st full odd size
  let T:=quotientCard u
  let W:=groupFiber π
  let tag (z:G):=classOf a (π z)
  let Y (z:G):ℝ:=rightBit u (upperBit f r (z-s))
  let h:=rightFactor u
  let E:=3-fixedCount u
  have yEq (z:G):Y z=h*X (z-s):=right_real _ _
  have ec:E≤2:=by fin_cases u <;> decide
  have tors:(twoTorsion G).card≤4:=by rw [tc];fin_cases u <;> decide
  have ord:T=2 ∨ T=4:=by fin_cases u <;> decide
  have tp:0<(T:ℝ):=by rcases ord with v|v <;> rw [v] <;> norm_num
  have onto:Function.Surjective π:=QuotientAddGroup.mk'_surjective _
  have balance (z:G):(T:ℤ)*(cell D π (π z)).card-D.card=bias u j (tag z):=by
    have eq:=colors (π z)
    dsimp only [tag,classOf];split_ifs at eq ⊢ <;> exact eq
  have absB (i:DoubleQuot G):
      (T:ℝ)*(cell D π i).card-D.card=1 ∨ (T:ℝ)*(cell D π i).card-D.card= -1 ∨
      (T:ℝ)*(cell D π i).card-D.card=3 ∨ (T:ℝ)*(cell D π i).card-D.card= -3:=by
    have v:=congrArg (fun n:ℤ=>(n:ℝ)) (colors i)
    push_cast at v
    change (T:ℝ)*(cell D π i).card-D.card=_ at v
    rw [v]
    by_cases eq:i=a <;> by_cases hu:u=0 <;> by_cases hm:(D.card%60)%4=1 <;>
      simp [eq,bias,rareBias,hu,hm] <;> omega
  have atm:=regular_levels D st full tors r low phase big size
  have mixed (v:G):|weightedBit f g r v-2*p*Q|≤δ:=
    (even_order_cross D s (fixedCount u) E r low phase ec st full prof tors big size v).trans weaken
  have bp:=bad_site_bound D s u tag tc twiceS size prof balance
  have off:=atm.2.2.1
  let B:=univ.filter (fun z:G=>(g z:ℤ)%5≠predicted u j (tag z) (upperBit f r z) (upperBit f r (z-s)))
  have badR:(B.card:ℝ)≤3*k+2*((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ):=by dsimp only [B,k];exact_mod_cast bp
  change ((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ)≤120*k at off
  have grow:=mul_nonneg (show 0≤k by linarith) (sub_nonneg.mpr hk)
  have small:(B.card:ℝ)≤δ:=by dsimp only [δ];linarith only [badR,off,hk,grow,vol]
  apply statistics_obstruction u j valid π onto a order g (upperBit f r) (fun z=>upperBit f r (z-s))
  · intro i
    have c:=equal_fibers π onto i
    rw [order] at c
    have vc:(T:ℝ)*(W i).card=Q:=by dsimp only [T,W,Q];exact_mod_cast c
    have div:Q/T=(W i).card:=(div_eq_iff tp.ne').mpr (by linarith only [vc])
    obtain ⟨fm,gm,ge⟩:=local_fourth_moments D π onto projection_binary s (fixedCount u) E ec st prof
      big size tors T order ord i (absB i)
    have x:=level_mass_in_cell f r (W i) k Q T tp hk vol vc fm atm.2.1
    change |(∑ z∈W i,(g z:ℝ))-2*(W i).card|≤δ ∧ |(∑ z∈W i,X z)-p*(W i).card|≤δ ∧
      |(∑ z∈W i,Y z)-h*p*(W i).card|≤δ ∧ (∑ z∈W i,(g z:ℝ)^2)≤6*(W i).card+δ
    change |(∑ z∈W i,(g z:ℝ))-2*Q/T|≤Q/10^8 at gm
    change (∑ z∈W i,(g z:ℝ)^2)≤6*Q/T+Q/10^8 at ge
    rw [mul_div_assoc,div] at gm ge
    refine ⟨gm.trans weaken,x,?_,by linarith only [ge,weaken]⟩
    have sh:(∑ z∈W i,X (z-s))=∑ z∈W i,X z:=shift_in_cell π i s ps X
    simp only [yEq,←mul_sum,sh]
    change |(∑ z∈W i,X z)-p*(W i).card|≤δ at x
    by_cases hu:u=0
    · simpa only [h,rightFactor,if_pos hu,one_mul] using x
    · simp [h,rightFactor,hu,δ,Q] <;> positivity
  · change |(∑ z:G,X z*Y z)-h*p^2*Q|≤δ
    by_cases hu:u=0
    · have nz:s≠0:=snz hu
      have eq (z:G):Y z=X (z+ -s):=by simp only [yEq,h,rightFactor,if_pos hu,one_mul,sub_eq_add_neg]
      simp only [eq,h,rightFactor,if_pos hu,one_mul]
      rw [show (∑ z:G,X z*X (z+ -s))=(upperPairs f r (-s):ℝ) from bit_pairs f r (-s)]
      exact (atm.2.2.2 (-s) (neg_ne_zero.mpr nz)).trans weaken
    · have eq (z:G):Y z=0:=by simp [yEq,h,rightFactor,hu]
      simp [eq,h,rightFactor,hu,δ,Q] <;> positivity
  · simpa only [weightedBit,add_zero,X,indicator] using mixed 0
  · change |(∑ z:G,(g z:ℝ)*Y z)-2*h*p*Q|≤δ
    by_cases hu:u=0
    · have eq (z:G):Y z=X (z+ -s):=by simp only [yEq,h,rightFactor,if_pos hu,one_mul,sub_eq_add_neg]
      simp only [eq,h,rightFactor,if_pos hu,mul_one]
      exact mixed (-s)
    · have eq (z:G):Y z=0:=by simp [yEq,h,rightFactor,hu]
      simp [eq,h,rightFactor,hu,δ,Q] <;> positivity
  · exact small

#print axioms regular_one_excluded
end Green33EvenOrderDefect
