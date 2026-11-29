import Green33LocalFourthMoments
import Green33EvenOrderRegularLevels

/-! The unconditional mixed correlation only costs the size of one
doubling fiber. No independence between a mixed moment and a binary
coset is needed. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation Green33DilatedProfile Green33ReflectionRigidity
open Green33Multiplicity Green33TorsionDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem even_order_cross (D:Finset G) (s:G) (u E r:ℕ) (low:r≤1) (phase:2*D.card%3=r)
    (ec:E≤2) (st:reflectedPart D 0=D) (full:D+D=univ)
    (prof:∀ t,reps D t+diagonalReps D t=(if t=0 then D.card+u else 2)+(if t=s then E else 0))
    (tors:(twoTorsion G).card≤4) (big:10^36≤D.card) (size:D.card^2=2*Fintype.card G+1) (v:G):
    |weightedBit (dilated D) (slopeCount D fourfold) r v-2*density r*(Fintype.card G:ℝ)|≤(Fintype.card G:ℝ)/10^8 := by
  let f:=dilated D
  let g:=slopeCount D fourfold
  let k:ℝ:=D.card
  let Q:ℝ:=Fintype.card G
  let φ:=(doubling G).comp (doubling G)
  have hk:10^36≤k:=by dsimp only [k];exact_mod_cast big
  have vol:k^2=2*Q+1:=by dsimp only [k,Q];exact_mod_cast size
  have parts:=regular_levels D st full tors r low phase big size
  obtain ⟨a,_,top⟩:=exists_max_image univ f univ_nonempty
  have cap:=inner_fiber_cap D st (f a) 4 (fun z=>top z (mem_univ _)) tors
  have h:=cross_budget D fourfold twice 0 (-v) st full 1 (4*f a) (by omega) cap
  let Z:=∑ z:G,(g z:ℝ)*f (z+v)
  have re:Z=(∑ z:G,(g (z+ -v):ℝ)*f z):=by
    simpa only [Z,add_neg_cancel_right] using translated (fun z=>(g (z+ -v):ℝ)*f z) v
  have corr:|Z-2*k^2|≤(4*(f a:ℝ))*(2*k+5):=by
    rw [re];simp only [double_count,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    convert h using 1 <;> dsimp only [k] <;> ring
  have bd:=one_difference_bound D s u E ec st prof
  have er:=slice_roof D D φ s bd
  have im:=image_budget D φ s 16 (four_fibers 4 tors) bd
  have en:(∑ z:G,(g z)^2)≤4*D.card^2:=by
    change (∑ z:G,(labeled D D φ z)^2)≤_
    have large:=Nat.mul_le_mul_right D.card (show 100≤D.card by omega)
    nlinarith only [er,im,large,size,big]
  have energy:(∑ z:G,(g z:ℝ)^2)≤4*k^2:=by dsimp only [k];exact_mod_cast en
  have mass:(∑ z:G,(g z:ℝ))=k^2:=by
    have m:=labeled_mass D D φ
    rw [←pow_two] at m
    change (∑ z:G,(labeled D D φ z:ℝ))=(D.card:ℝ)^2
    exact_mod_cast m
  have y:=weighted_transfer f g r v (10^12) (by norm_num)
  rw [mass] at y
  have young:2*10^12*|Z-r*k^2-3*weightedBit f g r v|≤4*k^2+(10^12)^2*(480*k):=
    y.trans (add_le_add energy (mul_le_mul_of_nonneg_left parts.2.1 (by positivity)))
  exact weighted_normalization k Q _ Z _ r low hk vol (by linarith only [parts.1 a]) corr young

#print axioms even_order_cross
end Green33EvenOrderDefect
