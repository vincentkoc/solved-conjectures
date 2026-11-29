import Green53UniformCommonDifferenceModels
import Green53TriangularQuadraticMaps

/-! # Balanced colours in triangular dimension with no common nonzero direction -/

open scoped Pointwise

open Green53PolynomialColours Green53CommonShiftSpace
open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2

def empty_balanced : BalancedModel (Binary 0) (Binary 0) where
  value := fun _ => 0
  polar := 0
  quadratic := by simp
  balanced := by
    intro y
    obtain rfl : y=0 := Subsingleton.elim _ _
    simp [Binary,Nat.card_eq_fintype_card]
  trivial := fun a _ => Subsingleton.elim a 0
  zero_fibre := ⟨⊤,fun _ => by simp⟩

theorem balanced_models (d : ℕ) : ∃ n, 2*n=d*(d+1) ∧
    Nonempty (BalancedModel (Binary n) (Binary d)) := by
  induction d with
  | zero => exact ⟨0,rfl,⟨empty_balanced⟩⟩
  | succ d ih =>
    obtain ⟨n,dim,⟨E⟩⟩ := ih
    let U := F × (Binary d × Binary n)
    let V := F × Binary d
    let m := 1+d+n
    let e : U ≃ₗ[F] Binary m := (Module.finBasisOfFinrankEq F U (n:=m) (by
      simp [U,Binary,m,Module.finrank_prod,Nat.add_assoc])).equivFun
    let j : V ≃ₗ[F] Binary (d+1) := (Module.finBasisOfFinrankEq F V (n:=d+1) (by
      simp [V,Binary,Module.finrank_prod,Nat.add_comm])).equivFun
    refine ⟨m,?_,⟨transport_balanced (extend_balanced E) e j⟩⟩
    dsimp only [m];nlinarith

theorem balanced_directions (d : ℕ) :
    ∃ (n : ℕ) (f : Binary n → Binary d), 2*n=d*(d+1) ∧
      (∀ i, Degree 2 (fun x => f x i)) ∧
      (∀ y, Nat.card {x // f x=y} * 2^d = 2^n) ∧ common_directions f={0} := by
  obtain ⟨n,dim,⟨E⟩⟩ := balanced_models d
  refine ⟨n,E.value,dim,quadratic_coordinates E.value E.polar E.quadratic,?_,?_⟩
  · intro y
    simpa [Binary,Nat.card_eq_fintype_card] using E.balanced y
  · apply Set.Subset.antisymm E.trivial
    rintro _ rfl x
    exact ⟨x,rfl,by rw [add_zero]⟩

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.empty_balanced
#print axioms Green53QuadraticProfiles.balanced_models
#print axioms Green53QuadraticProfiles.balanced_directions
