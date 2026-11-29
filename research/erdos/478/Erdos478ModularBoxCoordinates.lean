import Erdos478BoxAffineDependence
import Mathlib.Data.ZMod.Basic

/-! Transfer a bounded relation on box coordinates to any additive modular
image, with arbitrary origin, strides, wraparound and omitted positions. -/
namespace Erdos478.AffineEndpointSets
open Finset
noncomputable section

def InBox (p r H : ℕ) (W : Finset ℕ) : Prop :=
  ∃ (o : ZMod p) (g : Fin r → ZMod p),∀ x∈W,∃ c : Fin r → ℕ,
    (∀ j,c j≤H) ∧ (x:ZMod p)=o+∑ j,(c j:ZMod p)*g j

theorem box_endpoint_relation {p r H : ℕ} {W : Finset ℕ} (box : InBox p r H W)
    (x : Fin (r+1) → ℕ) (z : ℕ) (mem : ∀ i,x i∈W) (last : z∈W) :
    ∃ a : Fin (r+1) → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤coefficientBound r H) ∧
      ∑ i,(a i:ZMod p)*x i=(∑ i,(a i:ZMod p))*z := by
  obtain ⟨o,g,rep⟩ := box
  have rows (i : Fin (r+1)) := rep _ (mem i)
  choose c short coords using rows
  obtain ⟨v,cap,centre⟩ := rep _ last
  obtain ⟨a,nz,bound,zero⟩ := box_dependence r H c v short cap
  refine ⟨a,nz,bound,?_⟩
  have vanish (j : Fin r) : ∑ i,(a i:ZMod p)*((c i j:ZMod p)-v j)=0 := by
    have h := congrArg (Int.castRingHom (ZMod p)) (zero j)
    simpa only [map_sum,map_mul,map_sub,map_zero,Int.coe_castRingHom,Int.cast_natCast] using h
  have offset (i : Fin (r+1)) : (x i:ZMod p)-z=∑ j,((c i j:ZMod p)-v j)*g j := by
    rw [coords,centre]
    simp_rw [sub_mul]
    rw [sum_sub_distrib];ring
  have diff : ∑ i,(a i:ZMod p)*((x i:ZMod p)-z)=0 := calc
    _=∑ i,∑ j,((a i:ZMod p)*((c i j:ZMod p)-v j))*g j := by
      simp_rw [offset,mul_sum,mul_assoc]
    _=∑ j,(∑ i,(a i:ZMod p)*((c i j:ZMod p)-v j))*g j := by
      rw [sum_comm];simp_rw [sum_mul]
    _=0 := by simp only [vanish,zero_mul,sum_const_zero]
  simpa only [mul_sub,sum_sub_distrib,←sum_mul,sub_eq_zero] using diff

theorem prescribed_points_span_one (p r : ℕ) (x : Fin r → ℕ) (z : ℕ) :
    InBox p r 1 (insert z (univ.image x)) := by
  classical
  refine ⟨z,fun i => (x i:ZMod p)-z,?_⟩
  intro y mem
  rcases mem_insert.mp mem with rfl|inside
  · exact ⟨fun _ => 0,fun _ => Nat.zero_le 1,by simp⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp inside
    refine ⟨fun j => if j=i then 1 else 0,fun j => by change (if j=i then 1 else 0)≤1;split <;> decide,?_⟩
    simp [ite_mul]

#print axioms prescribed_points_span_one
#print axioms box_endpoint_relation
end
end Erdos478.AffineEndpointSets
