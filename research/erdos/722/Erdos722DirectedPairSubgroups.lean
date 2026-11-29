import Erdos722CyclePairRecovery

/-! # Every ordered pair contributes one attainable subgroup, distinct from the block detectors -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def cycleFamily (g : Gauge d) := (univ : Finset (Cube d)).offDiag.image fun p => jointCut g (pointCycle p.1 p.2)

theorem cycle_as_local (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : Block d)
    {i j : Fin 4} (ne : i≠j) :
    localPoints g B (cycleCodes i j)=jointCut g (pointCycle (siteOrder d B i).val (siteOrder d B j).val) := by
  rw [←cycle_at_block hd g u B i j]
  exact (joint_iff_ker ..).mpr (congrArg (fun K : AddSubgroup Word => K.comap (restriction B)) (cycle_kernel ne))

theorem label_pair (hd : 3≤d) {x y : Cube d} (xy : x≠y) :
    ∃ B : Block d,∃ i j : Fin 4,i≠j ∧ (siteOrder d B i).val=x ∧ (siteOrder d B j).val=y := by
  obtain ⟨B,hx,hy,_⟩ := block_pair_outside hd x y
  obtain ⟨i,hi⟩ := (siteOrder d B).surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := (siteOrder d B).surjective ⟨y,hy⟩
  have a := congrArg Subtype.val hi
  have b := congrArg Subtype.val hj
  exact ⟨B,i,j,fun h => xy (a.symm.trans (h ▸ b)),a,b⟩

theorem cycle_count (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    (cycleFamily g).card=2^d*(2^d-1) ∧ cycleFamily g⊆reached hd (cosets g u) := by
  constructor
  · unfold cycleFamily
    rw [card_image_of_injOn]
    · simp [offDiag_card,Cube,Nat.mul_sub_one]
    · rintro ⟨x,y⟩ xy ⟨a,b⟩ ab h
      obtain ⟨r,s⟩ := point_cycle_unique hd g (mem_offDiag.mp xy).2.2 (mem_offDiag.mp ab).2.2 h
      exact Prod.ext r s
  · rintro K hk
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp hk
    obtain ⟨B,i,j,ne,rfl,rfl⟩ := label_pair hd (mem_offDiag.mp mem).2.2
    rw [←cycle_as_local hd g u B ne]
    obtain ⟨ord,allow⟩ := cycle_membership i j ne
    apply (reachable_iff_certificate hd g u _ ((ordered_onto ord).comp (restriction_onto B))).mpr
    exact Or.inl ⟨B,_,ordered_onto ord,(allowed_iff ..).mp allow,fun _ => rfl⟩

set_option maxRecDepth 20000
attribute [local irreducible] detectors localPlanes

theorem detector_cycle_disjoint (hd : 3≤d) (g : Gauge d) : Disjoint (detectedFamily g) (cycleFamily g) := by
  apply disjoint_left.mpr
  intro K a b
  obtain ⟨⟨B,p⟩,mem,rfl⟩ := mem_image.mp a
  have det := (detector_spec (mem_product.mp mem).2).2.2.2
  obtain ⟨⟨x,y⟩,xy,eq⟩ := mem_image.mp b
  have ker := (joint_iff_ker ..).mp eq
  have eqn (z : Scalars d) : rowMap (pointCycle x y) z=0 ↔ scalarRead B z=0 :=
    (same_probe ker z).trans (detects_iff _ _ det z)
  have sub : B.val⊆{x,y} := by
    intro t ht
    have inside := (kernel_reads_site hd B t).mpr ht
    simpa only [mem_insert,mem_singleton] using (cycle_reads (mem_offDiag.mp xy).2.2 t).mp (fun z hz => inside z ((eqn z).mp hz))
  have le := card_le_card sub
  have small : ({x,y} : Finset (Cube d)).card≤2 := (card_insert_le ..).trans (by simp)
  have four := (((cubeRule d).mem_blocks B.val).mp B.prop).1
  omega

#print axioms cycle_count
#print axioms detector_cycle_disjoint
end
end Erdos722.PlaneSpectrum