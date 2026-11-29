import Green33FifthPatternCertificates
import Green33DilatedShiftBudget

/-! Summing the bit-pattern certificate uses one level count, the
two pair differences and the three cross moments with the output. -/
namespace Green33CrossDilation
open Finset Green33DilatedProfile
open scoped Classical
variable {G:Type} [Fintype G] [AddCommGroup G]

def upperBit (f:G→ℕ) (r:ℕ) (z:G):Fin 2:=if f z=r+3 then 1 else 0
def indicator (f:G→ℕ) (r:ℕ) (z:G):ℝ:=(upperBit f r z).val
def weightedBit (f g:G→ℕ) (r:ℕ) (v:G):ℝ:=∑ z:G,(g z:ℝ)*indicator f r (z+v)

theorem translated (h:G→ℝ) (v:G):(∑ z:G,h (z+v))=∑ z:G,h z:=
  Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _=>rfl)

omit [AddCommGroup G] in
private theorem sum_ind (p:G→Prop) [DecidablePred p] :
    (∑ z:G,if p z then (1:ℝ) else 0)=((univ.filter p).card:ℝ):=by rw [←sum_filter];simp

omit [AddCommGroup G] in
theorem bit_mass (f:G→ℕ) (r:ℕ):(∑ z:G,indicator f r z)=((univ.filter (fun z=>f z=r+3)).card:ℝ):=by
  rw [←sum_ind]
  apply sum_congr rfl;intro z _
  dsimp only [indicator,upperBit];split_ifs <;> norm_num

theorem bit_pairs (f:G→ℕ) (r:ℕ) (v:G):(∑ z:G,indicator f r z*indicator f r (z+v))=(upperPairs f r v:ℝ):=by
  classical
  unfold upperPairs;rw [←sum_ind]
  apply sum_congr rfl;intro z _
  dsimp only [indicator,upperBit];split_ifs <;> simp_all

def exceptionCount (f g:G→ℕ) (r:ℕ) (e:Fin 2) (k:Fin 15) (s:G):ℕ:=
  (univ.filter (fun z=>g z%5≠residue e k (upperBit f r (z-s)) (upperBit f r z) (upperBit f r (z+s)))).card

theorem sum_certificate (f g:G→ℕ) (r:ℕ) (e:Fin 2) (k:Fin 15) (s:G) (use:eligible e k=true) :
    let w:=row e k
    let Q:ℝ:=Fintype.card G
    let N:ℝ:=(univ.filter (fun z=>f z=r+3)).card
    (w.l:ℝ)*Q+(2*w.ends+w.middle)*N+w.far*(upperPairs f r (s+s):ℝ)+2*w.near*(upperPairs f r s:ℝ)≤
      2*(∑ z:G,(g z:ℝ)^2)-w.a*(∑ z:G,(g z:ℝ))-w.b*(weightedBit f g r (-s)+weightedBit f g r s)-
        w.c*weightedBit f g r 0+2048*(exceptionCount f g r e k s:ℝ) := by
  let w:=row e k
  let I:=indicator f r
  let x (z:G):=I (z-s)
  let t (z:G):=I (z+s)
  let b (z:G):ℝ:=if g z%5=residue e k (upperBit f r (z-s)) (upperBit f r z) (upperBit f r (z+s)) then 0 else 1
  have pt (z:G) :
      (w.l:ℝ)+w.ends*x z+w.ends*t z+w.middle*I z+w.far*(x z*t z)+w.near*(x z*I z)+w.near*(I z*t z) ≤
      2*(g z:ℝ)^2-w.a*(g z:ℝ)-w.b*((g z:ℝ)*x z)-w.b*((g z:ℝ)*t z)-w.c*((g z:ℝ)*I z)+2048*b z:=by
    have h:=certified_cost e k (upperBit f r (z-s)) (upperBit f r z) (upperBit f r (z+s)) (g z) use
    dsimp only [tilt,floorValue] at h
    have real:=Int.cast_le (R:=ℝ) |>.mpr h
    push_cast at real
    dsimp only [w,x,t,I,indicator,b]
    split_ifs at real ⊢ <;> ring_nf at real ⊢ <;> exact real
  have xl:(∑ z:G,x z)=∑ z:G,I z:=by simpa only [x,sub_eq_add_neg] using translated I (-s)
  have tr:(∑ z:G,t z)=∑ z:G,I z:=translated I s
  have far:(∑ z:G,x z*t z)=(upperPairs f r (s+s):ℝ):=by
    rw [←bit_pairs]
    simpa only [x,t,I,sub_eq_add_neg,←add_assoc,neg_add_cancel_right] using
      translated (fun z=>indicator f r z*indicator f r (z+(s+s))) (-s)
  have near:(∑ z:G,x z*I z)=(upperPairs f r s:ℝ):=by
    rw [←bit_pairs]
    simpa only [x,I,sub_eq_add_neg,neg_add_cancel_right] using translated (fun z=>indicator f r z*indicator f r (z+s)) (-s)
  have yz:(∑ z:G,I z*t z)=(upperPairs f r s:ℝ):=bit_pairs f r s
  have xm:(∑ z:G,(g z:ℝ)*x z)=weightedBit f g r (-s):=by simp only [x,I,weightedBit,sub_eq_add_neg]
  have ym:(∑ z:G,(g z:ℝ)*I z)=weightedBit f g r 0:=by simp only [I,weightedBit,add_zero]
  have zm:(∑ z:G,(g z:ℝ)*t z)=weightedBit f g r s:=rfl
  have bm:(∑ z:G,b z)=(exceptionCount f g r e k s:ℝ):=by
    unfold exceptionCount;rw [←sum_ind]
    apply sum_congr rfl;intro z _;dsimp only [b];split_ifs <;> simp_all
  have total:=sum_le_sum (s:=univ) (fun z _=>pt z)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,
    xl,tr,far,near,yz,xm,ym,zm,bm] at total
  have mass:=bit_mass f r
  change (∑ z:G,I z)=_ at mass
  rw [mass] at total
  dsimp only [w] at total
  dsimp only
  linarith only [total]

#print axioms bit_mass
#print axioms bit_pairs
#print axioms sum_certificate
end Green33CrossDilation
