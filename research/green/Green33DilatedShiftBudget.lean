import Green33DilatedAtomPairs

/-! A simultaneous difference estimate for the upper atom of the labeled
dilation counts, including its diagonal correlation. -/
namespace Green33DilatedProfile
open Finset Green33ReflectionRigidity
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem upper_difference_budget (D:Finset G) (c v:G)
    (stable:reflectedPart D c=D) (full:D+D=univ)
    (H T:ℕ) (bd:D.card^2≤2*Fintype.card G+H)
    (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T)
    (r:ℕ) (low:r≤1) (phase:2*D.card%3=r) :
    let k:ℝ:=D.card
    let q:ℝ:=Fintype.card G
    let cap:ℝ:=T*k*(3*((H:ℝ)+4)+5)+4*k*(H+6)+4
    |9*(upperPairs (dilated D) r v:ℝ)-(2-(r:ℝ))^2*q-(if v=0 then k^2 else 0)| ≤
      39*cap+2*((H:ℝ)+2) := by
  dsimp only
  let k:ℝ:=D.card
  let q:ℝ:=Fintype.card G
  let err:ℝ:=T*k*(3*((H:ℝ)+4)+5)
  let cap:ℝ:=err+4*k*(H+6)+4
  let w:ℝ:=if v=0 then k^2 else 0
  have ec : err ≤ cap := by
    change err≤err+4*k*(H+6)+4
    have h:0≤4*k*((H:ℝ)+6):=by dsimp [k];positivity
    linarith
  let dots:ℝ:=∑ z:G,(dilated D (z+v):ℝ)*dilated D z
  have corr:|dots-(2*k^2+w)|≤cap := (correlation_budget D c v stable full H T bd fiber).trans ec
  let M:ℝ:=(univ.filter (fun z=>dilated D z=r+3)).card
  let P:ℝ:=upperPairs (dilated D) r v
  have cert:=regular_certificate D c stable full H T bd fiber r low phase
  have mean:|k^2-r*q-3*M|≤cap:=cert.2.1
  have b:|dots-((r:ℝ)^2*q+6*r*M+9*P)|≤36*cap:=
    (atom_pair_budget (dilated D) r low v).trans ((mul_le_mul_of_nonneg_left cert.2.2.2 (by norm_num : (0:ℝ)≤9)).trans_eq (by dsimp [cap,err,k];ring))
  have up:k^2≤2*q+H:=by dsimp [k,q];exact_mod_cast bd
  have down:2*q≤k^2+2:=by dsimp [k,q];exact_mod_cast order_bound D full
  have nonneg:0≤(H:ℝ):=by positivity
  change |9*P-(2-(r:ℝ))^2*q-w| ≤ 39*cap+2*((H:ℝ)+2)
  obtain ⟨b₁,b₂⟩:=abs_le.mp b
  obtain ⟨c₁,c₂⟩:=abs_le.mp corr
  obtain ⟨m₁,m₂⟩:=abs_le.mp mean
  have cap0:0≤cap:=(abs_nonneg _).trans mean
  interval_cases r <;> apply abs_le.mpr <;> constructor <;>
    push_cast at * <;> linarith only [b₁,b₂,c₁,c₂,m₁,m₂,up,down,nonneg,cap0]

#print axioms upper_difference_budget
end Green33DilatedProfile
