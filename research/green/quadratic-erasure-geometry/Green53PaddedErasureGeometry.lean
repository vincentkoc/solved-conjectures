import Green53ExactErasedDirections
import Green53ProjectedFlatRanks
import Green53BalancedProjection

/-! # Sharp count and flat dimensions for erasures in every larger cube -/

open scoped Pointwise

open Green53CommonShiftSpace Green53QuadraticProfiles Green53PolynomialColours Green53ColourProducts
open scoped Pointwise Classical
namespace Green53ErasedGeometry

local notation "F" => ZMod 2

theorem padded_erasure_geometry (u j : ℕ) (hu : 0<u) : ∃ k, 2*k=(u+1+j)*(u+1+j+1) ∧
    ∀ n, k≤n → ∃ (q : Binary n → Binary (u+1+j)) (Y : Set (Binary (u+1+j))) (H : Submodule F (Binary n)),
    (∀ i,Degree 2 (fun x => q x i)) ∧ uniform_fibres q ∧ selected_doubles q Set.univ=(H : Set (Binary n)) ∧
    Module.finrank F H=n-k ∧ Nat.card {v // v∉Y}=2^u ∧
    Nat.card (selected_doubles q Y)=(1+(2^u-1)*2^j)*2^(n-k) ∧
    FlatRanks (selected_doubles q Y) (u+(n-k)) (max u j+(n-k)) := by
  obtain ⟨k,dim,q,Y,degree,bal,full,removed,count,ranks⟩ := erased_quadratic_directions u j hu
  refine ⟨k,dim,fun n le => ?_⟩
  obtain ⟨L,onto⟩ := projection_exists (U:=Binary k) n (by simpa [Binary] using le)
  have ker : Module.finrank F L.ker=n-k := by
    have rk : Module.finrank F (Binary k)=k := by simp [Binary]
    have h := projection_codimension L onto
    rw [rk] at h
    exact Nat.eq_sub_of_add_eq h
  refine ⟨q ∘ L,Y,L.ker,fun i => pullback_degree (degree i) L,projection_balance q bal L onto,?_,ker,removed,?_,?_⟩
  · rw [padded_kernel q L onto,full]
    rfl
  · rw [padded_kernel q L onto,projection_count L onto,count,ker]
  · rw [padded_kernel q L onto,←ker]
    exact projection_ranks L onto ranks

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.padded_erasure_geometry
