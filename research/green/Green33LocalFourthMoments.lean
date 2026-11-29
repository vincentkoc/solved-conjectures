import Green33BinaryLocalizedCounts
import Green33BoundedDilationFibers
import Green33SliceNormalization
import Green33EvenOrderQuotientSize

/-! On each binary coset the first moments of both dilations and the
second moment of the fourth dilation satisfy the certificate tolerances. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation Green33DilatedProfile Green33ReflectionRigidity
open Green33TailEnergy Green33Multiplicity Green33TorsionDeficit Green33AsymmetricGap
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [Fintype G] in
theorem one_difference_bound (D:Finset G) (s:G) (u E:ℕ) (ec:E≤2) (st:reflectedPart D 0=D)
    (prof:∀ t,reps D t+diagonalReps D t=(if t=0 then D.card+u else 2)+(if t=s then E else 0)) (t:G):
    diffReps D t≤2+(if t=0 then D.card else 0)+(if t=s then 2 else 0):=by
  by_cases zero:t=0
  · have cap:diffReps D t≤D.card:=by rw [←finish_card];exact card_filter_le _ _
    rw [if_pos zero];omega
  have h:=prof t
  rw [if_neg zero] at h ⊢
  rw [shifted_diff D 0 st,zero_add];split_ifs at h ⊢ <;> omega

theorem local_fourth_moments (D:Finset G) (π:G→+K) (onto:Function.Surjective π) (bin:∀ i:K,i+i=0)
    (s:G) (u E:ℕ) (ec:E≤2) (st:reflectedPart D 0=D)
    (prof:∀ t,reps D t+diagonalReps D t=(if t=0 then D.card+u else 2)+(if t=s then E else 0))
    (big:10^36≤D.card) (size:D.card^2=2*Fintype.card G+1) (tors:(twoTorsion G).card≤4)
    (T:ℕ) (order:Fintype.card K=T) (choice:T=2 ∨ T=4) (w:K)
    (balance:let d:ℝ:=(cell D π w).card
             T*d-D.card=1 ∨ T*d-D.card= -1 ∨ T*d-D.card=3 ∨ T*d-D.card= -3):
    let Q:ℝ:=Fintype.card G
    let W:=groupFiber π w
    let f:=dilated D
    let g:=slopeCount D fourfold
    |(∑ z∈W,(f z:ℝ))-2*Q/T|≤Q/10^8 ∧ |(∑ z∈W,(g z:ℝ))-2*Q/T|≤Q/10^8 ∧
      (∑ z∈W,(g z:ℝ)^2)≤6*Q/T+Q/10^8 := by
  let A:=cell D π w
  let C:=D\A
  let W:=groupFiber π w
  let φ:=(doubling G).comp (doubling G)
  let f:=dilated D
  let g:=slopeCount D fourfold
  let Q:ℝ:=Fintype.card G
  let k:ℝ:=D.card
  have two (x:G):π (doubling G x)=0:=by change π (x+x)=0;rw [map_add,bin]
  have four (x:G):π (φ x)=0:=two _
  have cf:=localized_moments D π (doubling G) two w
  have cg:=localized_moments D π φ four w
  have a: (∑ z∈W,f z)=A.card*D.card:=by
    simpa only [W,f,A,←double_count,slopeCount,labeled,doubling,twice,AddMonoidHom.add_apply,AddMonoidHom.id_apply] using cf.1
  have b:(∑ z∈W,g z)=A.card*D.card:=cg.1
  have roof:=binary_slice_energy D π onto φ four w s 16 (four_fibers 4 tors)
    (one_difference_bound D s u E ec st prof)
  dsimp only at roof
  rw [←cg.2,order] at roof
  have pos:1≤T:=by omega
  have real:((T:ℝ)-1)*(∑ z∈W,(g z:ℝ)^2)+2*T*(C.card:ℝ)^2≤
      ((T:ℝ)-1)*(2*(2*Q+16*(k+2))+(k+2)*A.card):=by
    have h:=Nat.cast_le (α:=ℝ) |>.mpr roof
    push_cast [Nat.cast_sub pos] at h
    exact h
  have comp:(C.card:ℝ)+A.card=k:=by dsimp only [k,C];exact_mod_cast card_sdiff_add_card_eq_card (show A⊆D from filter_subset _ _)
  have out:=slice_normalization k Q A.card C.card _ T choice (by dsimp [k];exact_mod_cast big)
    (by dsimp only [k,Q];exact_mod_cast size) comp balance real
  have am:(∑ z∈W,(f z:ℝ))=(A.card:ℝ)*k:=by dsimp only [k];exact_mod_cast a
  have bm:(∑ z∈W,(g z:ℝ))=(A.card:ℝ)*k:=by dsimp only [k];exact_mod_cast b
  change |(∑ z∈W,(f z:ℝ))-2*Q/T|≤Q/10^8 ∧ |(∑ z∈W,(g z:ℝ))-2*Q/T|≤Q/10^8 ∧ _
  rw [am,bm,mul_comm (A.card:ℝ) k]
  exact ⟨out.2,out.2,out.1⟩

#print axioms one_difference_bound
#print axioms local_fourth_moments
end Green33EvenOrderDefect
