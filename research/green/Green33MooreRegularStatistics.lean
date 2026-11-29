import Green33AutomorphismEnergyBounds
import Green33FifthAtomEstimates
import Green33FifthWeightedMoments
import Green33EvenOrderDoublingCosets

/-! Mean, energy and upper-atom correlation of the fourth dilation at
the exact odd-budget counting bound. -/
namespace Green33TopOrders
open Finset Green33Multiplicity Green33ReflectionRigidity Green33EvenOrderDefect
open Green33DilatedProfile Green33CrossDilation Green33FifthDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exact_regular_statistics (D:Finset G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (bij:Function.Bijective (twice:G→G)) (r:ℕ) (low:r≤1) (phase:2*D.card%3=r)
    (big:10^30≤D.card) (size:2*Fintype.card G=D.card^2+1) (off:∀ z:G,z≠0 → reps D z≤2):
    let f:=dilated D
    let g:=slopeCount D fourfold
    let Q:ℝ:=Fintype.card G
    let k:ℝ:=D.card
    ((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ)≤70*k ∧
    |((univ.filter (fun z=>f z=r+3)).card:ℝ)-density r*Q|≤Q/1000000 ∧
    (∑ z:G,(g z:ℝ))=k^2 ∧ (∑ z:G,(g z:ℝ)^2)≤6*Q ∧
    |weightedBit f g r 0-2*density r*Q|≤Q/1000000 := by
  let f:=dilated D
  let g:=slopeCount D fourfold
  let k:ℝ:=D.card
  let Q:ℝ:=Fintype.card G
  let φ:=(doubling G).comp (doubling G)
  have hk:10^30≤k:=by dsimp only [k];exact_mod_cast big
  have kp:0≤k:=by linarith
  have grow:=mul_nonneg kp (sub_nonneg.mpr hk)
  have vol:2*Q=k^2+1:=by dsimp only [k,Q];exact_mod_cast size
  have cert:=regular_certificate D 0 st full 3 1 (by omega) (singleton_double_fiber bij.1) r low phase
  simp only [Nat.cast_one,Nat.cast_ofNat] at cert
  have cost:1*k*(3*((3:ℝ)+4)+5)+4*k*(3+6)+4≤70*k:=by linarith
  have mean:=cert.2.1.trans cost
  change |k^2-r*Q-3*((univ.filter (fun z=>f z=r+3)).card:ℝ)|≤70*k at mean
  have bits:|((univ.filter (fun z=>f z=r+3)).card:ℝ)-density r*Q|≤Q/1000000:=by
    obtain ⟨a,b⟩:=abs_le.mp mean
    unfold density
    apply abs_le.mpr;constructor <;> linarith only [a,b,vol,grow,hk]
  have point (z:G):3*indicator f r z=(if f z=r+3 then (3:ℝ) else 0):=by
    by_cases eq:f z=r+3 <;> simp [indicator,upperBit,eq]
  have err:(∑ z:G,((f z:ℝ)-r-3*indicator f r z)^2)≤280*k:=by
    simp only [point];exact cert.2.2.2.trans (by linarith only [cost])
  obtain ⟨u,_,maximal⟩:=exists_max_image univ f univ_nonempty
  have cap:10^10*(f u:ℝ)≤k:=by
    by_cases huge:r+3≤f u
    · have dev:= (cert.2.2.1 u huge).trans cost
      change ((f u:ℝ)-r-3)^2≤70*k at dev
      have rr:(r:ℝ)≤1:=by exact_mod_cast low
      have sq:=sq_nonneg ((f u:ℝ)-r-3-10^14)
      linarith only [dev,sq,rr,hk]
    · have small:(f u:ℝ)≤3:=by exact_mod_cast (show f u≤3 by omega)
      linarith only [hk,small]
  have en:= (automorphic_moments D φ (bij.comp bij) st off).2
  change (∑ z:G,(g z:ℝ)^2)≤k^2+4*Q at en
  have mass:(∑ z:G,(g z:ℝ))=k^2:=by dsimp only [k];rw [pow_two];exact_mod_cast labeled_mass D D φ
  refine ⟨cert.1.trans cost,bits,mass,by linarith only [en,vol],?_⟩
  let Z:=∑ z:G,(g z:ℝ)*f (z+(0:G))
  have h:=second_fourth_cross D 0 st full bij 3 (f u) (by omega) (fun z=>maximal z (mem_univ _))
  have corr:|Z-2*k^2|≤(f u:ℝ)*(2*k+7):=by
    dsimp only [Z,g,f,k];simp only [add_zero, fourth_count D _ bij.1] at h ⊢
    convert h using 1; push_cast; ring
  have y:=weighted_transfer f g r 0 (10^10) (by norm_num)
  rw [mass] at y
  have young:2*10^10*|Z-r*k^2-3*weightedBit f g r 0|≤k^2+4*Q+(10^10)^2*(280*k):=
    y.trans (add_le_add en (mul_le_mul_of_nonneg_left err (by positivity)))
  have scale:=mul_le_mul_of_nonneg_right cap (show 0≤2*k+7 by linarith)
  obtain ⟨za,zb⟩:=abs_le.mp corr
  have ua:=le_abs_self (Z-r*k^2-3*weightedBit f g r 0)
  have ub:=neg_le_abs (Z-r*k^2-3*weightedBit f g r 0)
  change |weightedBit f g r 0-2*density r*Q|≤Q/1000000
  interval_cases r <;> norm_num [density] at * <;> apply abs_le.mpr <;> constructor <;>
    linarith only [vol,hk,grow,scale,za,zb,young,ua,ub]

#print axioms exact_regular_statistics
end Green33TopOrders
