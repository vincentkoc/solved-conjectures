import Green33MooreSingleBitTests
import Green33MooreFifthCoefficients
import Green33FifthPatternAverage

/-! The regular fifth-power test fails only at original labels,
quintuple images, and the exceptional levels of the second dilation. -/
namespace Green33TopOrders
open Finset Green33CrossDilation Green33EvenOrderDefect Green33DilatedProfile
open Green33Multiplicity Green33ReflectionRigidity
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def badBits (f g:G→ℕ) (j:Fin 15) (r:ℕ):Finset G:=
  univ.filter fun z=>(g z:ZMod 5)≠bitResidue j (upperBit f r z)

theorem summed_test (j:Fin 15) (ok:regularTest j=true) (r:ℕ) (f g:G→ℕ):
    let t:=test j
    t.constant*(Fintype.card G:ℝ)+t.bit*((univ.filter (fun z=>f z=r+3)).card:ℝ)+
      t.mean*(∑ z:G,(g z:ℝ))+t.mixed*weightedBit f g r 0≤
      t.energy*(∑ z:G,(g z:ℝ)^2)+6*((badBits f g j r).card:ℝ) :=by
  let t:=test j
  let I:=indicator f r
  let B (z:G):ℝ:=if z∈badBits f g j r then 1 else 0
  have pt (z:G):(t.constant:ℝ)+t.bit*I z+t.mean*(g z:ℝ)+t.mixed*((g z:ℝ)*I z)≤t.energy*(g z:ℝ)^2+6*B z:=by
    have v:=moore_cost j (upperBit f r z) (g z) ok
    dsimp only at v
    have c:=Int.cast_le (R:=ℝ) |>.mpr v
    push_cast at c
    by_cases yes:(g z:ZMod 5)=bitResidue j (upperBit f r z) <;>
      simp [B,badBits,yes,t,I,indicator] at c ⊢ <;> linarith only [c]
  have bm:(∑ z:G,B z)=((badBits f g j r).card:ℝ):=by simp [B]
  have N:(∑ z:G,I z)=((univ.filter (fun z=>f z=r+3)).card:ℝ):=bit_mass f r
  have mix:(∑ z:G,(g z:ℝ)*I z)=weightedBit f g r 0:=by simp only [weightedBit,I,add_zero]
  have h:=sum_le_sum (s:=univ) (fun z _=>pt z)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,N,mix,bm] at h
  dsimp only;dsimp only [t] at h;linarith only [h]

theorem few_bad_bits (D:Finset G) (two:Function.Bijective (twice:G→G))
    (size:2*Fintype.card G=D.card^2+1)
    (prof:∀ z:G,reps D z+diagonalReps D z=if z=0 then D.card+1 else 2):
    let j:Fin 15:=⟨D.card%15,Nat.mod_lt _ (by decide)⟩
    let r:=2*j.val%3
    let f:=dilated D
    (badBits f (slopeCount D fourfold) j r).card≤
      2*D.card+(univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card := by
  let j:Fin 15:=⟨D.card%15,Nat.mod_lt _ (by decide)⟩
  let r:=2*j.val%3
  let f:=dilated D
  let O:=univ.filter (fun z:G=>f z≠r ∧ f z≠r+3)
  let F:=D.image (fun z:G=>5 • z)
  have k:(j.val:ZMod 5)=D.card:=by apply ZMod.val_injective;simp only [j,ZMod.val_natCast];omega
  have q5:2*(Fintype.card G:ZMod 5)=(D.card:ZMod 5)^2+1:=by exact_mod_cast congrArg (fun n:ℕ=>(n:ZMod 5)) size
  have inc:badBits f (slopeCount D fourfold) j r⊆D∪F∪O:=by
    intro z hz
    by_contra out
    simp only [mem_union,not_or] at out
    have five:(D.filter (fun a=>5 • a=z)).card=0:=by
      apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr
      intro a ha;obtain ⟨d,eq⟩:=mem_filter.mp ha;exact out.1.2 (mem_image.mpr ⟨_,d,eq⟩)
    have v:=exact_coefficient D 1 two prof z
    simp only [Nat.cast_one,if_neg out.1.1,mul_zero,add_zero,five,Nat.cast_zero,sub_zero] at v
    have val:f z=r+3*(upperBit f r z).val:=by
      by_cases eq:f z=r+3
      · simp [upperBit,eq]
      · have lower:f z=r:=by simpa [O,eq] using out.2
        simp [upperBit,lower]
    apply (mem_filter.mp hz).2
    rw [v];unfold bitResidue;rw [k]
    change (4*(Fintype.card G:ZMod 5)+4*((D.card:ZMod 5)+1-2)-4*D.card+2)*D.card-
      2*((D.card:ZMod 5)+1-2)*(f z:ℕ)=2*(D.card:ZMod 5)^3-2*((D.card:ZMod 5)-1)*((r:ZMod 5)+3*((upperBit f r z).val:ZMod 5))
    rw [val];push_cast
    linear_combination 2*(D.card:ZMod 5)*q5
  have le:=card_le_card inc
  have a:=card_union_le D F
  have b:=card_union_le (D∪F) O
  have im:F.card≤D.card:=card_image_le
  change (badBits f (slopeCount D fourfold) j r).card≤2*D.card+O.card
  omega

#print axioms summed_test
#print axioms few_bad_bits
end Green33TopOrders
