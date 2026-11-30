import CunninghamEndpointSearchSound
import CunninghamSeedThreeCertificates
import CunninghamEventualBalancedIrreducibility
import CunninghamPrimePowerRationalRoots
import CunninghamInfiniteSharedLinearChains

/-! Three is the smallest positive leading coefficient of an integral linear
seed giving two entire irreducible Jones polynomial chains over ℚ. -/
namespace CunninghamChain.EndpointSearch
open Polynomial LinearRoots LargeGap

private def outer (k : Bool) : ℤ := if k then -3 else 3

private theorem canonical_endpoint (k : Bool) : gapEndpoint 3 k=endpoint (outer k) := by
  cases k <;> simp [gapEndpoint,gapQuadratic,endpoint,outer,near,third,sign,
    ←C_mul_X_pow_eq_monomial] <;> ring

theorem three_iterates (k : Bool) (n : ℕ) : Irreducible (term k 3 (-3) n) := by
  by_cases big : 3≤n
  · apply balanced_iterate_of_rigidity (a:=3) (by decide) k (by omega)
    rw [canonical_endpoint]
    change ∀ G : ℤ[X], G.natDegree≤n+2 →
      G*reflect (n+2) G=sparse (outer k) (n+2)*reflect (n+2) (sparse (outer k) (n+2)) →
      ∃ s : ℤ, s^2=1 ∧ (G=C s*sparse (outer k) (n+2) ∨ reflect (n+2) G=C s*sparse (outer k) (n+2))
    cases k
    · exact rigidity_of_check 3 (by decide) (by omega) 34 minus_three_checked
    · exact rigidity_of_check (-3) (by decide) (by omega) 85 plus_three_checked
  have deg : (term k 3 (-3) n).natDegree=1+n := by
    have d : (C (3:ℤ)*X+C (-3)).natDegree=1 := natDegree_linear (by decide)
    rw [term,natDegree_map_eq_of_injective Int.cast_injective,
      (polynomialTerm_shape k _ (by omega) n).1,d]
  by_cases hn : n=0
  · apply irreducible_of_degree_eq_one
    rw [← Nat.cast_one,degree_eq_iff_natDegree_eq_of_pos (by decide : 0<1),deg,hn]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc,deg];constructor <;> omega
  intro x root
  have bad := ((prime_power_rational_roots (p:=3) (e:=1) (by decide) (by omega : 0<n) k x).mp
    (by simpa using root)).1
  omega

theorem least_shared_linear_coefficient :
    IsLeast {a : ℤ | 0<a ∧ ∃ b : ℤ, ∀ (k : Bool) (n : ℕ), Irreducible (term k a b n)} 3 := by
  refine ⟨⟨by decide,-3,three_iterates⟩,?_⟩
  rintro a ⟨pos,b,all⟩
  obtain ⟨bound,rfl⟩ := infinite_shared_seed_necessary pos all
  by_contra! low
  obtain rfl : a=2 := by omega
  exact reducible_second_at_two_three (all false 3)

#print axioms three_iterates
#print axioms least_shared_linear_coefficient

end CunninghamChain.EndpointSearch
