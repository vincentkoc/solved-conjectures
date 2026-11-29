import Mathlib

/-! # Accumulated cost of previously used labels and intersecting forbidden edges -/

open scoped Pointwise

open Real
namespace Green51BalancedOmissions

noncomputable def collision_allowance (N a r k D : ℝ) : ℝ :=
  r*(N-a)*k/D^2+r^2*N*k^2/D^3

theorem envelope_step {N a r k j D : ℝ} (hN : 0<N) (ar : a≤N) (rpos : 0≤r) (jp : 0≤j)
    (jk : j≤k) (dp : 0<D) (space : D ≤ a-j) :
    1-r*j/(a-j)+(r*(N-a)*j/D+r^2*N*j^2/D^2)/(a-j) ≤
      exp (-r*j/N+collision_allowance N a r k D) := by
  have aj : 0<a-j := dp.trans_le space
  have gain := div_le_div_of_nonneg_left (mul_nonneg rpos jp) aj (by linarith only [ar,jp] : a-j≤N)
  have positive : 0 ≤ r*(N-a)*j/D+r^2*N*j^2/D^2 := by
    have s : 0 ≤ N-a := sub_nonneg.mpr ar
    positivity
  have worst : (r*(N-a)*j/D+r^2*N*j^2/D^2)/(a-j) ≤ collision_allowance N a r k D := by
    calc _ ≤ (r*(N-a)*j/D+r^2*N*j^2/D^2)/D := div_le_div_of_nonneg_left positive dp space
         _ ≤ (r*(N-a)*k/D+r^2*N*k^2/D^2)/D := by
           have s : 0 ≤ N-a := sub_nonneg.mpr ar
           gcongr
         _ = _ := by unfold collision_allowance;ring
  have exp := add_one_le_exp (-r*j/N+collision_allowance N a r k D)
  calc _ ≤ 1-r*j/N+collision_allowance N a r k D := add_le_add (sub_le_sub_left gain 1) worst
       _ = -r*j/N+collision_allowance N a r k D+1 := by ring
       _ ≤ _ := exp

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.collision_allowance
#print axioms Green51BalancedOmissions.envelope_step
