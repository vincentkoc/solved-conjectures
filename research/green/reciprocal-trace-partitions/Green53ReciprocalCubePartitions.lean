import Green53TraceColourCoordinates
import Green51ReciprocalColourMultiplicity

/-! # Balanced partitions with full self-sumsets and large polynomial decoding error -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51ReciprocalCubes Green51ReciprocalColours Green53PolynomialColours
open scoped Topology Pointwise Classical

namespace Green53TraceColours

noncomputable def bit (n : ℕ) (x : Cube (n+4)) : F :=
  Algebra.trace F (E n) ((coordinates n).symm x)⁻¹

def cell (n : ℕ) (i : Fin 2) : Set (Cube (n+4)) := {x | bit n x=i}

theorem partition (n : ℕ) : (⋃ i,cell n i)=Set.univ ∧ Pairwise (Function.onFun Disjoint (cell n)) := by
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨bit n x,rfl⟩
  · intro i j distinct
    exact Set.disjoint_left.mpr (fun _ hi hj => distinct (hi.symm.trans hj))

theorem full_sumsets (n : ℕ) (i : Fin 2) : cell n i+cell n i=Set.univ := by
  classical
  let _ : Fintype (E n) := Fintype.ofFinite _
  have hq : 16 ≤ Fintype.card (E n) := by
    rw [coord_card]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤n+4)
  apply Set.eq_univ_of_forall
  intro x
  have cover := both_colours (K := E n) (c := 1) one_ne_zero hq (i:F)
  have member : (coordinates n).symm x ∈ colour (1:E n) i+colour (1:E n) i := by
    rw [cover]
    trivial
  obtain ⟨y,hy,z,hz,yz⟩ := Set.mem_add.mp member
  refine Set.mem_add.mpr ⟨coordinates n y,?_,coordinates n z,?_,?_⟩
  · simpa only [cell,bit,Set.mem_setOf_eq,LinearEquiv.symm_apply_apply,one_mul] using
      (show Algebra.trace F (E n) (1*y⁻¹)=i from hy)
  · simpa only [cell,bit,Set.mem_setOf_eq,LinearEquiv.symm_apply_apply,one_mul] using
      (show Algebra.trace F (E n) (1*z⁻¹)=i from hz)
  · rw [←map_add,yz,LinearEquiv.apply_symm_apply]

theorem decoder_distance {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [Fintype (Module.Dual F V)] (d : ℕ)
    (P : ∀ n,Cube (n+4) → V)
    (degrees : ∀ n (l : Module.Dual F V),Degree d (fun x => l (P n x))) (g : ℕ → V → F) :
    Tendsto (fun n => (errors (bit n) (fun x => g n (P n x)):ℝ)/(2:ℝ)^(n+4)) atTop (𝓝 (1/2:ℝ)) := by
  classical
  let _ : ∀ n,Fintype (E n) := fun _ => Fintype.ofFinite _
  have grows : Tendsto (fun n => Fintype.card (E n)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b,fun n hn => by rw [coord_card];exact hn.trans ((by omega : n≤n+4).trans (show n+4 < 2^(n+4) from Nat.lt_two_pow_self).le)⟩
  have transfer := decoded_distance d E grows (fun _ => 1) (fun _ => one_ne_zero)
    (fun n y => P n (coordinates n y)) (fun n l => degree_pullback (coordinates n).toLinearMap.toAddMonoidHom (degrees n l)) g
  convert transfer using 1
  funext n
  have er := errors_equiv (coordinates n).toEquiv (bit n) (fun x => g n (P n x))
  simp only [Function.comp_def,bit,LinearEquiv.coe_toEquiv,LinearEquiv.symm_apply_apply] at er
  rw [er.symm,coord_card]
  push_cast
  simp only [one_mul]

end Green53TraceColours

#print axioms Green53TraceColours.partition
#print axioms Green53TraceColours.full_sumsets
#print axioms Green53TraceColours.decoder_distance
