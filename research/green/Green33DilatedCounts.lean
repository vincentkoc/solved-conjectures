import Green33DilatedHistogramLaw
import Green33AbelianBoundedDefect
import Green33ParitySlideCoordinates

/-! Quantitative two-atom laws in the size classes zero and two modulo three. -/
namespace Green33DilatedProfile
open Finset Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem regular_certificate (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H T:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T)
    (r:ℕ) (low:r≤1) (phase:2*D.card%3=r) :
    let k:ℝ:=D.card
    let q:ℝ:=Fintype.card G
    let cost:ℝ:=T*k*(3*((H:ℝ)+4)+5)+4*k*(H+6)+4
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
  have fromEnergy:=(abs_le.mp (energy_budget D c stable full H T bd fiber)).2
  have volume:2*(Fintype.card G:ℝ)≤(D.card:ℝ)^2+2:=by exact_mod_cast order_bound D full
  have hist:=histogram_certificate f r low
  dsimp only at hist
  rw [mag] at hist
  let cost:ℝ:=T*(D.card:ℝ)*(3*((H:ℝ)+4)+5)+4*D.card*(H+6)+4
  have cap:(∑ z:G,(f z:ℝ)^2)-(2*r+3)*(D.card:ℝ)^2+(r:ℝ)*(r+3)*(Fintype.card G)+
      4*((univ.filter (fun z=>f z%3≠r)).card:ℝ)≤cost:=by
    dsimp only [cost]
    change (∑ z:G,(f z:ℝ)^2)-3*(D.card:ℝ)^2≤_ at fromEnergy
    interval_cases r <;> norm_num <;> linarith only [fromEnergy,badR,volume]
  exact ⟨hist.1.trans cap,hist.2.1.trans cap,fun z hz=>(hist.2.2.1 z hz).trans cap,hist.2.2.2.trans (by linarith only [cap])⟩

theorem cyclic_fiber (q:ℕ+) (z:ZMod q) : (univ.filter (fun h:ZMod q=>h+h=z)).card≤2:=by
  simpa using Green33ParitySlides.double_bad (v:=q) ({z}:Finset (ZMod q))

#print axioms regular_certificate
#print axioms cyclic_fiber
end Green33DilatedProfile
