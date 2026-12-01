import CunninghamJonesOddFieldLayers
import CunninghamJonesDyadicProductFields

/-! Gcd intersections and lcm composita for arbitrary odd-degree Jones fields. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module
open scoped Classical
noncomputable section

theorem odd_layer_intersection {h k : ℕ} (hp : 0<h) (kp : 0<k) :
    oddLayer h⊓oddLayer k=oddLayer (h.gcd k) := by
  let E := oddLayer h⊓oddLayer k
  have gp := Nat.gcd_pos_of_pos_left k hp
  have sub : oddLayer (h.gcd k)≤E := le_inf ((layer_inclusion gp hp).mpr (Nat.gcd_dvd_left ..))
    ((layer_inclusion gp kp).mpr (Nat.gcd_dvd_right ..))
  have dh : finrank ℚ_[2] E∣h := (odd_layer_degree hp) ▸
    IntermediateField.finrank_dvd_of_le_right (show E≤oddLayer h from inf_le_left)
  have dk : finrank ℚ_[2] E∣k := (odd_layer_degree kp) ▸
    IntermediateField.finrank_dvd_of_le_right (show E≤oddLayer k from inf_le_right)
  let : FiniteDimensional ℚ_[2] E := FiniteDimensional.of_finrank_pos (Nat.pos_of_dvd_of_pos dh hp)
  apply Eq.symm
  apply IntermediateField.eq_of_le_of_finrank_le sub
  rw [odd_layer_degree gp]
  exact Nat.le_of_dvd gp (Nat.dvd_gcd dh dk)

theorem odd_layer_bank {ι : Type*} (S : Finset ι) (f : ι → ℕ) (pos : ∀ i∈S, 0<f i) :
    S.sup (fun i => oddLayer (f i))=oddLayer (S.lcm f) := by
  let E := S.sup (fun i => oddLayer (f i))
  let d := S.lcm f
  have dp : 0<d := Nat.pos_of_dvd_of_pos (S.lcm_dvd_prod f) (Finset.prod_pos pos)
  have sub : E≤oddLayer d := Finset.sup_le (fun i hi => (layer_inclusion (pos i hi) dp).mpr (Finset.dvd_lcm hi))
  let : FiniteDimensional ℚ_[2] (oddLayer d) := FiniteDimensional.of_finrank_pos ((odd_layer_degree dp).symm ▸ dp)
  apply IntermediateField.eq_of_le_of_finrank_le sub
  rw [odd_layer_degree dp]
  have dv : d∣finrank ℚ_[2] E := by
    apply Finset.lcm_dvd
    intro i hi
    rw [←odd_layer_degree (pos i hi)]
    exact IntermediateField.finrank_dvd_of_le_right (Finset.le_sup (f:=fun i => oddLayer (f i)) hi)
  exact Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (IntermediateField.finrank_dvd_of_le_right sub)
    ((odd_layer_degree dp).symm ▸ dp)) dv

theorem odd_products {ι : Type*} (S : Finset ι) (m j : ι → ℕ)
    (ev : ∀ i∈S, Even (m i)) (od : ∀ i∈S, Odd (j i)) :
    let P := S.prod (fun i => finiteLocal (m i) (j i))
    let d := S.lcm (fun i => orderOf (2:ZMod (j i)))
    localSplitting P=oddLayer d ∧ finrank ℚ_[2] P.SplittingField=d := by
  let f := fun i => orderOf (2:ZMod (j i))
  have pos : ∀ i∈S, 0<f i := fun i hi => odd_order_pos (od i hi)
  have id : localSplitting (S.prod (fun i => finiteLocal (m i) (j i)))=oddLayer (S.lcm f) := by
    rw [splitting_product S _ (fun i hi => ((finite_monic (m:=m i) (od i hi).pos).map embedTwo).ne_zero),
      ←odd_layer_bank S f pos]
    exact Finset.sup_congr rfl (fun i hi => odd_field_is_layer (ev i hi) (od i hi))
  exact ⟨id,(canonical_degree _).trans (id ▸ odd_layer_degree
    (Nat.pos_of_dvd_of_pos (S.lcm_dvd_prod f) (Finset.prod_pos pos)))⟩

theorem odd_pair_intersection_field {m n j k : ℕ} (ev : Even m) (ew : Even n)
    (oj : Odd j) (ok : Odd k) :
    localSplitting (finiteLocal m j)⊓localSplitting (finiteLocal n k)=
      oddLayer ((orderOf (2:ZMod j)).gcd (orderOf (2:ZMod k))) := by
  rw [odd_field_is_layer ev oj,odd_field_is_layer ew ok,odd_layer_intersection (odd_order_pos oj) (odd_order_pos ok)]

#print axioms odd_layer_intersection
#print axioms odd_products
#print axioms odd_pair_intersection_field
end
end CunninghamChain.JonesFactorCounting.TameFields
