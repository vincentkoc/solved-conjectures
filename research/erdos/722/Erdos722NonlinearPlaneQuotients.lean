import Erdos722FourColourQuotientAxes
import Erdos722CommonLineRealization

/-! # Descent of a Latin defect through a four-point binary quotient -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions LatinFillings PathTransport
open scoped Classical
noncomputable section

theorem axis_injective_at (q : Quasigroup) (x : Word) (j : Fin 3) {w : Fibre}
    (eq : value q (x+Pi.single j w)=value q x) : w=0 := by
  have raw := congrArg symbols eq
  fin_cases j
  · have recovered : x 0+w=x 0 := symbols.injective ((q.prop.1 _ _) (by simpa [value,Pi.single,Function.update] using raw))
    exact add_eq_left.mp recovered
  · have recovered : x 1+w=x 1 := symbols.injective ((q.prop.2.1 _ _) (by simpa [value,Pi.single,Function.update] using raw))
    exact add_eq_left.mp recovered
  · have recovered : x 2+w=x 2 := symbols.injective ((q.prop.2.2 _ _) (by simpa [value,Pi.single,Function.update] using raw))
    exact add_eq_left.mp recovered

def twistVector (f : Fibre → Fibre) := f (1,0)+f (0,1)+f (1,1)

theorem quotient_kills_twist (q : Quasigroup) (P : Word →+ Fibre) (onto : Function.Surjective P)
    (f : Fibre → Fibre) (h0 : f 0=0) (atP : ∀ x,defect q x=defect q 0+f (P x)) (j : Fin 3) :
    P (Pi.single j (twistVector f))=0 := by
  let A : Fibre →+ Fibre := {
    toFun z := P (Pi.single j z)
    map_zero' := by simp
    map_add' z v := by simp only [Pi.single_add,map_add] }
  have ax (t w : Fibre) (nz : w≠0) : f (t+A w)≠f t+w := by
    intro eq
    obtain ⟨x,rfl⟩ := onto t
    have delta := atP (x+Pi.single j w)
    rw [map_add] at delta
    change defect q (x+Pi.single j w)=defect q 0+f (P x+A w) at delta
    rw [eq,←add_assoc,←atP x] at delta
    have add : total (x+Pi.single j w)=total x+w := (totalHom.map_add ..).trans (congrArg (total x+·) (total_single j w))
    unfold defect at delta
    rw [add,←add_assoc] at delta
    exact nz (axis_injective_at q x j (add_right_cancel (add_right_cancel delta)))
  have nt := normalized_quotient f h0
  change A (twistVector f)=0
  rw [map_columns A]
  apply nonlinear_axis
  intro t w nw
  simpa only [←nt,←map_columns] using ax t w nw

#print axioms axis_injective_at
#print axioms quotient_kills_twist
end
end Erdos722.PlaneSpectrum
