import Green33UniformAbelianCorrelation
import Green33DilatedAtomPairs

/-! Two-atom approximation and its translated correlations with a
uniform error depending additively on the doubling kernel and the deficit. -/
namespace Green33QuadraticDeficit
open Finset Green33ReflectionRigidity Green33DilatedProfile
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem two_atom_budget (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H T:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T)
    (r:ℕ) (low:r≤1) (phase:2*D.card%3=r) :
    let k:ℝ:=D.card
    let q:ℝ:=Fintype.card G
    let cost:ℝ:=(k+H+4)*(5*T+2*((H:ℝ)+4))+4*k*(H+6)+4
    ((univ.filter (fun z:G=>dilated D z≠r ∧ dilated D z≠r+3)).card:ℝ)≤cost ∧
      |k^2-r*q-3*((univ.filter (fun z:G=>dilated D z=r+3)).card:ℝ)|≤cost ∧
      (∀ z,r+3≤dilated D z → ((dilated D z:ℝ)-r-3)^2≤cost) ∧
      (∑ z:G,((dilated D z:ℝ)-r-(if dilated D z=r+3 then 3 else 0))^2)≤4*cost := by
  dsimp only
  let f:=dilated D
  have mag:(∑ z:G,(f z:ℝ))=(D.card:ℝ)^2:=by exact_mod_cast dilated_mass D
  have congr (z:G): f z%3=r ↔ (f z:ZMod 3)=2*(D.card:ZMod 3):=by
    have tag:((2*D.card:ℕ):ZMod 3)=2*(D.card:ZMod 3):=by push_cast;rfl
    rw [←tag]
    constructor
    · intro h;apply ZMod.val_injective;simpa only [ZMod.val_natCast,phase] using h
    · intro h;simpa only [ZMod.val_natCast,phase] using congrArg ZMod.val h
  have equal:(univ.filter (fun z=>f z%3≠r))=
      (univ.filter (fun z=>(f z:ZMod 3)≠2*(D.card:ZMod 3))):=by ext z;simp [congr z]
  have bad:(univ.filter (fun z=>f z%3≠r)).card≤D.card*(H+6):=by
    rw [equal];exact residue_budget D c full stable H bd
  have badR:((univ.filter (fun z=>f z%3≠r)).card:ℝ)≤(D.card:ℝ)*(H+6):=by exact_mod_cast bad
  have corr:=all_shift_correlation D c 0 stable full H T bd fiber
  simp only [add_zero,if_true,←sq,show ∀ x:ℝ,2*x^2+x^2=3*x^2 by intro x;ring] at corr
  have fromEnergy:=(abs_le.mp corr).2
  have volume:2*(Fintype.card G:ℝ)≤(D.card:ℝ)^2+2:=by exact_mod_cast order_bound D full
  have hist:=histogram_certificate f r low
  dsimp only at hist
  rw [mag] at hist
  let cost:ℝ:=((D.card:ℝ)+H+4)*(5*T+2*((H:ℝ)+4))+4*D.card*(H+6)+4
  have cap:(∑ z:G,(f z:ℝ)^2)-(2*r+3)*(D.card:ℝ)^2+(r:ℝ)*(r+3)*(Fintype.card G)+
      4*((univ.filter (fun z=>f z%3≠r)).card:ℝ)≤cost:=by
    dsimp only [cost]
    change (∑ z:G,(f z:ℝ)^2)-3*(D.card:ℝ)^2≤_ at fromEnergy
    interval_cases r <;> norm_num <;> linarith only [fromEnergy,badR,volume]
  exact ⟨hist.1.trans cap,hist.2.1.trans cap,fun z hz=>(hist.2.2.1 z hz).trans cap,hist.2.2.2.trans (by linarith only [cap])⟩

theorem two_atom_shift (D:Finset G) (c v:G)
    (stable:reflectedPart D c=D) (full:D+D=univ)
    (H T:ℕ) (bd:D.card^2≤2*Fintype.card G+H)
    (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T)
    (r:ℕ) (low:r≤1) (phase:2*D.card%3=r) :
    let k:ℝ:=D.card
    let q:ℝ:=Fintype.card G
    let cap:ℝ:=(k+H+4)*(5*T+2*((H:ℝ)+4))+4*k*(H+6)+4
    |9*(upperPairs (dilated D) r v:ℝ)-(2-(r:ℝ))^2*q-(if v=0 then k^2 else 0)| ≤
      39*cap+2*((H:ℝ)+2) := by
  dsimp only
  let k:ℝ:=D.card
  let q:ℝ:=Fintype.card G
  let err:ℝ:=(k+H+4)*(5*T+2*((H:ℝ)+4))
  let cap:ℝ:=err+4*k*(H+6)+4
  let w:ℝ:=if v=0 then k^2 else 0
  have ec : err ≤ cap := by
    change err≤err+4*k*(H+6)+4
    have h:0≤4*k*((H:ℝ)+6):=by dsimp [k];positivity
    linarith
  let dots:ℝ:=∑ z:G,(dilated D (z+v):ℝ)*dilated D z
  have corr:|dots-(2*k^2+w)|≤cap := (all_shift_correlation D c v stable full H T bd fiber).trans ec
  let M:ℝ:=(univ.filter (fun z=>dilated D z=r+3)).card
  let P:ℝ:=upperPairs (dilated D) r v
  have cert:=two_atom_budget D c stable full H T bd fiber r low phase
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

#print axioms two_atom_budget
#print axioms two_atom_shift
end Green33QuadraticDeficit
