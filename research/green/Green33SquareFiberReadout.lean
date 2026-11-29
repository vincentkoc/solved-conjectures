import Green33IntegralFourierOffsets
import Green33SparseSquareBlocks
import Green33AbelianDefectCounts

/-! A fixed fiber, chosen away from zero, detects the square-root
index v when the size is close to v². -/
namespace Green33SquareRootSieve
open Finset Green33CoreSpectrum Green33ReflectionRigidity
open scoped Pointwise Classical
variable {G K:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- One sign pattern approximates every fiber. All integer readouts are
congruent to the negative of the basis cardinality modulo the quotient order. -/
theorem real_readout_congruent (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (π:G→+K) (onto:Function.Surjective π) (half:∀ z:K,∃ u,u+u=z) (non:1 < Fintype.card K)
    (v W:ℝ) (wn:0 ≤ W) (big:W+2 ≤ v)
    (mass:(A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card+4+|(A.card:ℝ)-(v:ℝ)^2| ≤ W) :
    ∃ S:Finset (Freq K),∀ a:K,∃ z:ℤ,(Fintype.card K:ℤ)∣z+A.card ∧ ‖(z:ℂ)-v*mask (pattern S) a-mask (offset half S) a‖ ≤
      (Fintype.card (Freq K)*((W+2)/2))/v := by
  classical
  obtain ⟨w,center⟩:=half (π c)
  have high:1 < Fintype.card (AddChar K ℂ):=by rwa [AddChar.card_eq]
  obtain ⟨χ,hχ⟩:=Fintype.exists_ne_of_one_lt_card high 0
  have : Nonempty (Freq K):=⟨⟨χ,hχ⟩⟩
  let f:=twice half
  let x (j:Freq K):ℝ:=(coeff A π w j.val).re
  have law (j:Freq K):|x j^2+x (f j)-(v:ℝ)^2| ≤ W := by
    have b:=centered_law A c stable π onto w center j.val j.property
    change |x j^2+x (f j)-A.card| ≤ _ at b
    rw [show x j^2+x (f j)-(v:ℝ)^2=(x j^2+x (f j)-A.card)+((A.card:ℝ)-(v:ℝ)^2) by ring]
    exact (abs_add_le ..).trans ((add_le_add b le_rfl).trans mass)
  obtain ⟨σ,unit,rate⟩:=sign_expansion_bounded f x v W wn big law
  let S:=univ.filter (fun j=>σ j=1)
  have pat:pattern S=σ:=by funext j;rcases unit j with h|h <;> norm_num [pattern,S,h]
  refine ⟨S,fun a=>?_⟩
  let z:ℤ:=(Fintype.card K:ℤ)*pop A π w a-A.card
  have data:mask x a=(z:ℂ) := by
    dsimp only [mask,x,z]
    simp_rw [coeff_real A c stable π w center]
    push_cast
    exact centered_inversion A π w a
  refine ⟨z,⟨(pop A π w a:ℤ),by dsimp [z];ring⟩,?_⟩
  have point (j:Freq K):|x j-pattern S j*v-offset half S j| ≤ (W+2)/2/v := by
    simpa only [offset,pat,f,neg_div,sub_neg_eq_add] using rate j
  have err:=mask_error x (pattern S) (offset half S) v _ point a
  rw [data] at err
  convert err using 1 <;> push_cast <;> ring

/-- The phase in every fiber is integral. Using the same signs for the
leading and constant terms gives inverse-scale error at every chosen fiber. -/
theorem real_readout (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (π:G→+K) (onto:Function.Surjective π) (half:∀ z:K,∃ u,u+u=z) (non:1 < Fintype.card K)
    (v W:ℝ) (wn:0 ≤ W) (big:W+2 ≤ v)
    (mass:(A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card+4+|(A.card:ℝ)-(v:ℝ)^2| ≤ W) :
    ∃ S:Finset (Freq K),∀ a:K,∃ z:ℤ,‖(z:ℂ)-v*mask (pattern S) a-mask (offset half S) a‖ ≤
      (Fintype.card (Freq K)*((W+2)/2))/v := by
  obtain ⟨S,all⟩:=real_readout_congruent A c stable π onto half non v W wn big mass
  refine ⟨S,fun a=>?_⟩
  obtain ⟨z,_,h⟩:=all a
  exact ⟨z,h⟩

/-- For a witness size within D of a v², a fixed odd prime divisor gives a
Fourier approximation with error Oₚ((H+D+1)/v), uniform in all witnesses.
The threshold on v is linear in the two error parameters. -/
theorem class_tube_readout (a:ℕ) (ap:0 < a) {p:ℕ} (prime:p.Prime) (odd:Odd p) :
    let pn:ℕ+:=⟨p,prime.pos⟩
    let half:=cyclic_half pn odd
    let J:=Fintype.card (Freq (ZMod pn))
    ∃ C:ℕ,∀ H D v k:ℕ,C*(H+D+1) ≤ v → k≤a*v^2+D → a*v^2≤k+D → Green33AbelianDefect.occursAt H p k →
      ∃ S:Finset (Freq (ZMod pn)),nearInteger ((Real.sqrt (a:ℝ):ℂ)*mask (pattern S) 1) (mask (offset half S) 1)
        ((J:ℝ)*(((H:ℝ)+D+6)/2)) v := by
  let pn:ℕ+:=⟨p,prime.pos⟩
  obtain ⟨R,cut⟩:=Green33AbelianDefect.reflection_uniform
  refine ⟨R+7,?_⟩
  intro H D v k large upper lower ⟨q,ex,dv⟩
  have hr:R+D≤v ∧ 4*H+1+D≤v:=by constructor <;> nlinarith only [large,Nat.zero_le (R*H),Nat.zero_le (R*D)]
  have enough:H+D+6≤v:=by nlinarith only [large,Nat.zero_le (R*H),Nat.zero_le (R*D)]
  obtain ⟨G,g,f,d,A,full,size,order,budget⟩:=ex
  have vp:1 ≤ v:=by omega
  have v2:v ≤ v^2:=by simpa [pow_two] using Nat.mul_le_mul_left v vp
  have vk:v^2 ≤ a*v^2:=by simpa using Nat.mul_le_mul_right (v^2) ap
  obtain ⟨c,stable⟩:=cut H G A (by rw [size];apply max_le <;> omega) full (by rwa [size,order])
  obtain ⟨π,onto⟩:=Green33AbelianDefect.prime_quotient G prime (order ▸ dv)
  have lo:(H:ℝ)+D+4+2 ≤ v := by exact_mod_cast (show H+D+4+2 ≤ v by omega)
  let s:=Real.sqrt (a:ℝ)*(v:ℝ)
  have ar:1 ≤ Real.sqrt (a:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast ap)
  have vs:(v:ℝ) ≤ s:=by simpa [s] using mul_le_mul_of_nonneg_right ar (Nat.cast_nonneg (α:=ℝ) v)
  have ss:s^2=(a:ℝ)*v^2:=by dsimp [s];rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have di:|(A.card:ℝ)-s^2|≤D:=by
    rw [ss,size]
    have u:(k:ℝ)≤(a:ℝ)*v^2+D:=by exact_mod_cast upper
    have l:(a:ℝ)*v^2≤k+D:=by exact_mod_cast lower
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have mass:(A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card+4+|(A.card:ℝ)-s^2| ≤ H+D+4 := by
    rw [full,sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero]
    have bg:(A.card:ℝ)^2≤2*Fintype.card G+H:=by rw [size,order];exact_mod_cast budget
    linarith only [bg,di]
  have non:1 < Fintype.card (ZMod pn):=by rw [ZMod.card];exact prime.one_lt
  obtain ⟨S,all⟩:=real_readout (K:=ZMod pn) A c stable π onto (cyclic_half pn odd) non s (H+D+4)
    (by positivity) (lo.trans vs) mass
  obtain ⟨z,hz⟩:=all 1
  refine ⟨S,z,?_⟩
  let J:ℝ:=Fintype.card (Freq (ZMod pn))
  change ‖(z:ℂ)-s*mask (pattern S) 1-mask (offset (cyclic_half pn odd) S) 1‖ ≤ J*((H+D+4+2)/2)/s at hz
  have hr:J*((H+D+4+2)/2)/s ≤ J*((H+D+6)/2)/v := by
    rw [show (H:ℝ)+D+4+2=H+D+6 by ring]
    apply div_le_div_of_nonneg_left (by dsimp [J];positivity) (by exact_mod_cast vp) vs
  have id:((v:ℕ):ℂ)*((Real.sqrt (a:ℝ):ℂ)*mask (pattern S) 1)=(s:ℂ)*mask (pattern S) 1 := by
    dsimp [s];push_cast;ring
  rw [id]
  exact hz.trans hr

theorem class_readout (H a:ℕ) (ap:0 < a) {p:ℕ} (prime:p.Prime) (odd:Odd p) :
    let pn:ℕ+:=⟨p,prime.pos⟩
    let half:=cyclic_half pn odd
    let J:=Fintype.card (Freq (ZMod pn))
    ∃ L:ℕ,∀ v:ℕ,L ≤ v → Green33AbelianDefect.occursAt H p (a*v^2) →
      ∃ S:Finset (Freq (ZMod pn)),nearInteger ((Real.sqrt (a:ℝ):ℂ)*mask (pattern S) 1) (mask (offset half S) 1)
        ((J:ℝ)*(((H:ℝ)+6)/2)) v := by
  obtain ⟨C,readout⟩:=class_tube_readout a ap prime odd
  refine ⟨C*(H+1),fun v high ex=>?_⟩
  simpa using readout H 0 v (a*v^2) (by simpa using high) (by omega) (by omega) ex

#print axioms real_readout_congruent
#print axioms real_readout
#print axioms class_tube_readout
#print axioms class_readout
end Green33SquareRootSieve
