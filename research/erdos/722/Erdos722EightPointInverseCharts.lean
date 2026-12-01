import Erdos722BinaryFieldEightTable
import Erdos722FoldedCoverIncidence

/-! The inverse-chart offset for a normalized additive map of the cubic binary field. -/

namespace Erdos722.OctetCharts
open Finset OnePoint FoldedSystems

def linearImage (b c x : Octet) : Octet :=
  (if x.bits.val.testBit 0 then 1 else 0)+(if x.bits.val.testBit 1 then b else 0)+
    (if x.bits.val.testBit 2 then c else 0)

def offsetTable : Fin 8 → Fin 8 → ℕ := ![![0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,3,1,2],
  ![0,0,0,0,5,7,6,4],
  ![0,0,1,4,0,0,0,5],
  ![0,0,2,6,0,0,7,3],
  ![0,0,0,7,1,6,0,0],
  ![0,0,3,5,4,2,0,0]]

def offset (b c : Octet) := digit (offsetTable b.bits c.bits)

def centeredInverse (b c x : Octet) : Octet :=
  (linearImage b c x⁻¹-offset b c)⁻¹-(-(offset b c))⁻¹

theorem basis_coordinates : ∀ x : Octet,linearImage (digit 2) (digit 4) x=x := by decide +kernel

theorem represent_additive (e : Equiv.Perm Octet) (e0 : e 0=0) (e1 : e 1=1)
    (add : ∀ x y,e (x+y)=e x+e y) (x : Octet) : e x=linearImage (e (digit 2)) (e (digit 4)) x := by
  calc
    _ = e (linearImage (digit 2) (digit 4) x) := congrArg e (basis_coordinates x).symm
    _ = _ := by
      unfold linearImage
      rw [add,add]
      split_ifs <;> simp only [e0,e1]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem offsets_certified : ∀ b c : Octet,(∀ x : Octet,linearImage b c x=0 → x=0) →
    ∀ x y : Octet,centeredInverse b c (x+y)=centeredInverse b c x+centeredInverse b c y := by
  decide +kernel

theorem normalized_octet_row (e : Equiv.Perm Octet) (e0 : e 0=0) (e1 : e 1=1)
    (add : ∀ x y,e (x+y)=e x+e y) :
    ∃ s : Octet,carriesRow e (↑(0:Octet)) (↑s) := by
  let b := e (digit 2)
  let c := e (digit 4)
  let s := offset b c
  have eq (x : Octet) : e x=linearImage b c x := represent_additive e e0 e1 add x
  have ker (x : Octet) (hx : linearImage b c x=0) : x=0 :=
    e.injective ((eq x).trans (hx.trans e0.symm))
  let L : Octet →+ Octet := AddMonoidHom.mk' (centeredInverse b c) (offsets_certified b c ker)
  have atom (x : Octet) : (e x-s)⁻¹=L x⁻¹+(-s)⁻¹ := by
    change (e x-s)⁻¹=((linearImage b c (x⁻¹)⁻¹-s)⁻¹-(-s)⁻¹)+(-s)⁻¹
    rw [inv_inv,eq,sub_add_cancel]
  refine ⟨s,fun B hb ↦ ?_⟩
  obtain ⟨card,flat⟩ := (mem_row _ _).mp hb
  change (∑ x∈B,(x-0)⁻¹)=0 at flat
  simp only [sub_zero] at flat
  rw [mem_row,card_map,and_iff_right card,sum_map]
  change (∑ x∈B,(e x-s)⁻¹)=0
  simp_rw [atom]
  rw [sum_add_distrib,←map_sum,flat,map_zero,zero_add,sum_const,card,
    show 4=2+2 by decide,add_nsmul,CharTwo.add_self_eq_zero]

#print axioms basis_coordinates
#print axioms represent_additive
#print axioms offsets_certified
#print axioms normalized_octet_row
end Erdos722.OctetCharts
