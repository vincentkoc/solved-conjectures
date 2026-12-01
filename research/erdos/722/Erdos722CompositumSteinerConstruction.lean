import Erdos722UnlabelledPencilComposition
import Erdos722CompositumDegreeOrders
import Erdos722DirectionCosetComponents

/-! The two input Steiner systems live on the very same finite labels.
The third is built from their block incidences by the defined operation. -/
namespace Erdos722.CompositumPencils
open Finset OnePoint SublinePencils QuadraticCircleRigidity
open scoped Classical

theorem labelled_composition (p n a b : ℕ) [hp : Fact p.Prime] (pn : 0<n) (pa : 0<a) (pb : 0<b)
    (da : a∣n) (db : b∣n) :
    ∃ D C : Finset (Finset (Fin (p^n+1))),D.IsBlockDesign 3 (p^a+1) ∧ C.IsBlockDesign 3 (p^b+1) ∧
      (compose D C).IsBlockDesign 3 (p^(a.lcm b)+1) := by
  let K := GaloisField p n
  let : Fintype K := Fintype.ofFinite K
  have k : Fintype.card K=p^n := Nat.card_eq_fintype_card.symm.trans (GaloisField.card p n pn.ne')
  obtain ⟨E,e⟩ := scalar_at_degree p pa da k
  obtain ⟨F,f⟩ := scalar_at_degree p pb db k
  let : Fintype E := Fintype.ofFinite _
  let : Fintype F := Fintype.ofFinite _
  let : Fintype (E⊔F : Subfield K) := Fintype.ofFinite _
  have join := (lattice_orders p E F pa pb da db k e f).1
  have num : Fintype.card (OnePoint K)=p^n+1 := by change Fintype.card (Option K)=_;rw [Fintype.card_option,k]
  let l := (Fintype.equivFinOfCardEq num).symm
  refine ⟨Sublines.blocks E.subtype l,Sublines.blocks F.subtype l,?_,?_,?_⟩
  · simpa only [←Nat.card_eq_fintype_card,e] using Sublines.blocks_isBlockDesign E.subtype l
  · simpa only [←Nat.card_eq_fintype_card,f] using Sublines.blocks_isBlockDesign F.subtype l
  · simpa only [←Nat.card_eq_fintype_card,join] using compose_isBlockDesign E F l

theorem five_nine_sixty_five (m : ℕ) (hm : 0<m) :
    ∃ D C : Finset (Finset (Fin (2^(6*m)+1))),D.IsBlockDesign 3 5 ∧ C.IsBlockDesign 3 9 ∧
      (compose D C).IsBlockDesign 3 65 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact labelled_composition 2 (6*m) 2 3 (Nat.mul_pos (by decide) hm) (by decide) (by decide)
    (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

theorem comps_at_degrees {K : Type*} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (E F : Subfield K) {a b n : ℕ} (pa : 0<a) (pb : 0<b) (da : a∣n) (db : b∣n)
    (k : Fintype.card K=p^n) (e : Nat.card E=p^a) (f : Nat.card F=p^b) :
    Nat.card (directionClasses E F)*((p^a-1)*(p^b-1))=(p^(a.lcm b)-1)*(p^(a.gcd b)-1) := by
  obtain ⟨j,i⟩ := lattice_orders p E F pa pb da db k e f
  simpa only [classes_card,e,f,j,i] using component_index_product E F

theorem three_direction_classes {K : Type*} [Field K] [Fintype K] [CharP K 2] (E F : Subfield K) {n : ℕ}
    (da : 2∣n) (db : 3∣n) (k : Fintype.card K=2^n) (e : Nat.card E=4) (f : Nat.card F=8) :
    Nat.card (directionClasses E F)=3 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := comps_at_degrees 2 E F (a:=2) (b:=3) (by decide) (by decide) da db k e f
  change Nat.card (directionClasses E F)*21=63 at h
  omega

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.labelled_composition
#print axioms Erdos722.CompositumPencils.five_nine_sixty_five
#print axioms Erdos722.CompositumPencils.comps_at_degrees
#print axioms Erdos722.CompositumPencils.three_direction_classes
