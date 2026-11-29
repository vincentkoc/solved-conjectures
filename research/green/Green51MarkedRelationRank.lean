import Green51ShortenedRelations
import Green51PuncturedRelationCount

/-! # A puncture preserves the affine rank of the sixteen-point relation -/

open Finset Green50Downsets Green51PairedTypes Green51TenDimensions
open scoped Classical Pointwise
namespace Green51SaturationBounds
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

private theorem fifteen_mul (a : G) : (15:ℕ) • a=a := by
  change (7*2+1:ℕ) • a=a
  rw [add_nsmul,mul_nsmul,two_nsmul,ZModModule.add_self];simp

theorem erase_directions {B : Finset G} (bs : B.card=16) (total : (∑y∈B,y)=0) {x : G} (hx : x∈B) :
    directions (B.erase x)=directions B := by
  let D := B.erase x
  let L := directions D
  have n : D.card=15 := by rw [card_erase_of_mem hx,bs]
  have dx : (∑y∈D,y)=x := by
    have sum := B.add_sum_erase id hx
    change x+(∑y∈D,y)=(∑y∈B,y) at sum
    exact add_left_cancel ((sum.trans total).trans (ZModModule.add_self x).symm)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<D.card by omega)
  have base (y) (hy : y∈D) : y+a∈L := Submodule.subset_span (add_mem_add hy ha)
  have xr : x+a∈L := by
    have h := Submodule.sum_mem L (t:=D) (f:=fun y => y+a) base
    rwa [sum_add_distrib,sum_const,n,dx,fifteen_mul] at h
  have all (y) (hy : y∈B) : y+a∈L := by
    by_cases eq : y=x
    · exact eq ▸ xr
    · exact base y (mem_erase.mpr ⟨eq,hy⟩)
  apply le_antisymm (Submodule.span_mono (add_subset_add (erase_subset _ _) (erase_subset _ _)))
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨y,hy,w,hw,rfl⟩ := mem_add.mp hz
  change y+w∈L
  simpa only [add_add_add_comm y a w a,ZModModule.add_self,add_zero] using L.add_mem (all y hy) (all w hw)

theorem marked_multiplicity {B : Finset G} (bs : B.card=16) (free : ¬FlatAt B 0)
    (total : (∑s∈B,s)=0) {x : G} (hit : x∈B) :
    (representations (B.erase x) 7 x).card+1=2^(14-Module.finrank F (directions B)) := by
  rw [←erase_directions bs total hit]
  exact punctured_count bs free total hit

end Green51SaturationBounds
#print axioms Green51SaturationBounds.marked_multiplicity
