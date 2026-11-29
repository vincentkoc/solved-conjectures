import Green33CharacterExpansions

/-! A signed spectrum with zero diagonal controls the number of
ordered pairs whose difference belongs to a prescribed set. -/
namespace Green33Primitive
open Finset
open scoped Classical ComplexConjugate
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def projectedPairs {H:Type} [AddCommGroup H] (π:H→+G) (A:Finset H) (T:Finset G):ℕ:=
  ((A×ˢA).filter (fun v=>π (v.1-v.2)∈T)).card

def pairsIn (A T:Finset G):ℕ:=projectedPairs (AddMonoidHom.id G) A T

private theorem centered_sum {I:Type} [Fintype I] (w x:I→ℝ) (C B:ℝ) (pos:0≤B)
    (zero:∑ i,w i=0) (cost:(∑ i,|w i|)≤C) (box:∀ i,0≤x i ∧ x i≤B) :
    |2*∑ i,w i*x i|≤C*B := by
  have eq:2*(∑ i,w i*x i)=∑ i,w i*(2*x i-B):=by
    calc
      _=2*(∑ i,w i*x i)-(∑ i,w i)*B:=by rw [zero,zero_mul,sub_zero]
      _=_:=by rw [mul_sum,sum_mul,←sum_sub_distrib];apply sum_congr rfl;intro i _;ring
  rw [eq]
  calc
    _≤∑ i,|w i*(2*x i-B)|:=abs_sum_le_sum_abs ..
    _≤∑ i,|w i| *B:=by
      apply sum_le_sum;intro i _
      rw [abs_mul];apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_le];constructor <;> linarith [(box i).1,(box i).2]
    _≤_:=by rw [←sum_mul];exact mul_le_mul_of_nonneg_right cost pos

omit [DecidableEq G] in
private theorem character_pairs (A:Finset G) (χ:AddChar G ℂ) :
    (∑ a∈A,∑ b∈A,χ (a-b))=((‖∑ a∈A,χ a‖^2:ℝ):ℂ) := by
  calc
    _=(∑ a∈A,χ a)*conj (∑ a∈A,χ a):=by
      simp only [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,
        ←mul_sum,←sum_mul,map_sum]
    _=_:=by rw [Complex.mul_conj'];push_cast;rfl

theorem projected_interval {H:Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (π:H→+G) (A:Finset H) (T:Finset G) (missing:0∉T) (C B:ℝ) (pos:0≤B)
    (exp:expansion (fun x=>if x∈T then 1 else 0) C)
    (bias:∀ χ:AddChar G ℂ,χ≠0 → ‖∑ a∈A,χ (π a)‖^2≤B) :
    let μ:ℝ:=T.card/(Fintype.card G:ℝ);
    -(C*B)≤2*((projectedPairs π A T:ℝ)-μ*A.card^2) ∧
      2*((projectedPairs π A T:ℝ)-μ*A.card^2+μ*B)≤C*B := by
  let μ:ℝ:=T.card/(Fintype.card G:ℝ)
  obtain ⟨I,_,w,χ,fx,cost⟩:=exp
  have zero:(∑ i,w i)=0:=by
    have e:=fx 0
    simp only [if_neg missing,AddChar.map_zero_eq_one,mul_one,←Complex.ofReal_sum] at e
    exact_mod_cast e.symm
  let triv (i:I):ℝ:=if χ i=0 then w i else 0
  have mean:∑ i,triv i=μ:=by
    have e:=Finset.sum_congr (s₁:=(univ:Finset G)) rfl (fun x _=>fx x)
    rw [sum_comm] at e
    simp only [←mul_sum,AddChar.sum_eq_ite] at e
    have main:(∑ x:G,(if x∈T then 1 else 0:ℂ))=(T.card:ℂ):=by simp
    rw [main] at e
    have sum:(T.card:ℂ)=(∑ i,(triv i:ℂ))*(Fintype.card G:ℂ):=by
      rw [sum_mul,e];apply sum_congr rfl;intro i _
      by_cases h:χ i=0 <;> simp [triv,h]
    rw [←Complex.ofReal_sum] at sum
    dsimp [μ];apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast sum.symm
  have counts:((projectedPairs π A T:ℕ):ℂ)=∑ a∈A,∑ b∈A,(if π (a-b)∈T then (1:ℂ) else 0):=by
    rw [←sum_product (f:=fun v:H×H=>if π (v.1-v.2)∈T then (1:ℂ) else 0)]
    simp [projectedPairs]
  let energy (i:I):ℝ:=‖∑ a∈A,χ i (π a)‖^2
  have real_sum:(projectedPairs π A T:ℝ)=∑ i,w i*energy i:=by
    have e:((projectedPairs π A T:ℕ):ℂ)=∑ i,(w i:ℂ)*(energy i:ℂ):=by
      rw [counts]
      simp_rw [fx]
      have swap (a:H): (∑ b∈A,∑ i,(w i:ℂ)*χ i (π (a-b)))=∑ i,∑ b∈A,(w i:ℂ)*χ i (π (a-b)):=sum_comm
      simp_rw [swap]
      rw [sum_comm];apply sum_congr rfl;intro i _
      simp_rw [←mul_sum]
      change (w i:ℂ)*(∑ a∈A,∑ b∈A,(χ i |>.compAddMonoidHom π) (a-b))=_
      rw [character_pairs];rfl
    exact_mod_cast e
  have atzero (i:I) (h:χ i=0):energy i=(A.card:ℝ)^2:=by simp [energy,h]
  let cut (v:ℝ) (i:I):ℝ:=if χ i=0 then v else energy i
  have box (v:ℝ) (hv:0≤v) (vb:v≤B) (i:I):0≤cut v i ∧ cut v i≤B:=by
    by_cases h:χ i=0
    · simpa [cut,h] using And.intro hv vb
    simpa [cut,h,energy] using bias _ h
  have cut_sum (v:ℝ):∑ i,w i*cut v i=(projectedPairs π A T:ℝ)-μ*(A.card:ℝ)^2+μ*v:=by
    rw [real_sum,←mean,sum_mul,sum_mul,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    by_cases h:χ i=0 <;> simp [cut,triv,h,atzero]
  have lo:=centered_sum w (cut 0) C B pos zero cost (box 0 le_rfl pos)
  have hi:=centered_sum w (cut B) C B pos zero cost (box B pos le_rfl)
  rw [cut_sum,mul_zero,add_zero,abs_le] at lo
  rw [cut_sum,abs_le] at hi
  exact ⟨lo.1,hi.2⟩


theorem difference_interval (A T:Finset G) (missing:0∉T) (C B:ℝ) (pos:0≤B)
    (exp:expansion (fun x=>if x∈T then 1 else 0) C)
    (bias:∀ χ:AddChar G ℂ,χ≠0 → ‖∑ a∈A,χ a‖^2≤B) :
    let μ:ℝ:=T.card/(Fintype.card G:ℝ);
    -(C*B)≤2*((pairsIn A T:ℝ)-μ*A.card^2) ∧
      2*((pairsIn A T:ℝ)-μ*A.card^2+μ*B)≤C*B := by
  exact projected_interval (AddMonoidHom.id G) A T missing C B pos exp bias

#print axioms projected_interval
#print axioms difference_interval
end Green33Primitive
