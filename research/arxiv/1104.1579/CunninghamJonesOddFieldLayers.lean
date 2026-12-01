import CunninghamJonesOddRootPermutation
import CunninghamJonesTameConductorOrders

/-! Classify the actual odd-degree Jones fields by their residue degrees. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module
open scoped Classical
noncomputable section

abbrev oddLayer (n : ℕ) := localSplitting (finiteLocal 0 (tameConductor n))

theorem odd_parameter_degree {m j : ℕ} (ev : Even m) (od : Odd j) :
    finrank ℚ_[2] (localSplitting (finiteLocal m j))=orderOf (2:ZMod j) :=
  (canonical_degree _).symm.trans (odd_canonical_degree ev od)

theorem odd_order_pos {j : ℕ} (od : Odd j) : 0<orderOf (2:ZMod j) := by
  let : NeZero j := ⟨od.pos.ne'⟩
  have h := orderOf_pos (ZMod.unitOfCoprime 2 od.coprime_two_left)
  simpa only [←orderOf_units,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using h

theorem odd_layer_degree {n : ℕ} (np : 0<n) : finrank ℚ_[2] (oddLayer n)=n :=
  (odd_parameter_degree (by decide : Even 0) (conductor_odd np)).trans (order_two_mersenne np)

theorem reference_mono {j k : ℕ} (oj : Odd j) (ok : Odd k) (dv : j∣k) :
    localSplitting (finiteLocal 0 j)≤localSplitting (finiteLocal 0 k) := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  apply IntermediateField.subset_adjoin
  apply (zero_reference_roots ok.pos x).mpr
  rcases (zero_reference_roots oj.pos x).mp hx with h|⟨p,ne⟩
  · exact Or.inl h
  · obtain ⟨c,rfl⟩ := dv
    exact Or.inr ⟨by rw [pow_mul,p,one_pow],ne⟩

theorem odd_field_is_layer {m j : ℕ} (ev : Even m) (od : Odd j) :
    localSplitting (finiteLocal m j)=oddLayer (orderOf (2:ZMod j)) := by
  let n := orderOf (2:ZMod j)
  have np : 0<n := odd_order_pos od
  have modEq := (order_mod_conductor j n).mp (dvd_refl _)
  have dv : j∣tameConductor n := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp modEq.symm
  let : FiniteDimensional ℚ_[2] (oddLayer n) := FiniteDimensional.of_finrank_pos ((odd_layer_degree np).symm ▸ np)
  rw [even_zero_splitting ev od]
  apply IntermediateField.eq_of_le_of_finrank_le (reference_mono od (conductor_odd np) dv)
  change finrank ℚ_[2] (oddLayer n)≤_
  rw [odd_layer_degree np,odd_parameter_degree (by decide : Even 0) od]

theorem layer_inclusion {h k : ℕ} (hp : 0<h) (kp : 0<k) : oddLayer h≤oddLayer k ↔ h∣k := by
  constructor
  · intro sub
    simpa only [odd_layer_degree hp,odd_layer_degree kp] using IntermediateField.finrank_dvd_of_le_right sub
  · intro dv
    exact reference_mono (conductor_odd hp) (conductor_odd kp) ((conductor_dvd hp).mpr dv)

#print axioms odd_field_is_layer
#print axioms layer_inclusion
end
end CunninghamChain.JonesFactorCounting.TameFields
