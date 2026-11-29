import Erdos722IndexTwoLocalPeriods

/-! # A common killed direction for every axis of a nonlinear four-colour quotient -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions

/-- A normalized function on the four-point fibre, specified by its three nonzero inputs. -/
def table (a b c x : Fibre) : Fibre :=
  if x=0 then 0 else if x=(1,0) then a else if x=(0,1) then b else c

/-- A binary linear map, given by the two column vectors. -/
def columns (u v x : Fibre) : Fibre :=
  (if x.1=0 then 0 else u)+(if x.2=0 then 0 else v)

theorem columns_add : ∀ u v x y,columns u v (x+y)=columns u v x+columns u v y := by decide +kernel

/-- Along a quasigroup axis, no nonzero shift may equal the defect increment caused by it.
For nonlinear quotient tables the sum of the three entries gives an explicit common direction
in the kernel of every allowed axis map. -/
theorem nonlinear_axis : ∀ a b c u v : Fibre,
    (∀ t x : Fibre,x≠0 → table a b c (t+columns u v x)≠table a b c t+x) →
    columns u v (a+b+c)=0 := by decide +kernel

theorem zero_twist_iff_additive : ∀ a b c : Fibre,a+b+c=0 ↔
    ∀ x y,table a b c (x+y)=table a b c x+table a b c y := by decide +kernel

theorem map_columns (F : Fibre →+ Fibre) (x : Fibre) : F x=columns (F (1,0)) (F (0,1)) x := by
  rcases (by decide +kernel : ∀ y : Fibre,y=0 ∨ y=(1,0) ∨ y=(0,1) ∨ y=(1,0)+(0,1)) x with rfl|rfl|rfl|rfl
  · simp [columns]
  · simp [columns]
  · simp [columns]
  · rw [map_add]
    simp [columns]

theorem normalized_quotient (f : Fibre → Fibre) (zero : f 0=0) :
    f=table (f (1,0)) (f (0,1)) (f (1,1)) := by
  funext x
  rcases (by decide +kernel : ∀ y : Fibre,y=0 ∨ y=(1,0) ∨ y=(0,1) ∨ y=(1,1)) x with rfl|rfl|rfl|rfl
  · simpa [table] using zero
  · simp [table,Prod.ext_iff]
  · simp [table,Prod.ext_iff]
  · simp [table,Prod.ext_iff]

#print axioms nonlinear_axis
end Erdos722.PlaneSpectrum
