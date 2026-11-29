import Green53BalancedQuadraticExtremizers
import Green53CommonColourDoubles
import Green53AffineFibreWeights

/-! # Sharp quadratic order of the common codimension in every sufficiently large cube -/

open scoped Pointwise

open Finset Green53PolynomialColours Green53CommonShiftSpace
open scoped Classical Pointwise
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2

theorem balanced_common_codimension (d : ℕ) :
    ∃ k, 2*k=d*(d+1) ∧ ∀ n, k ≤ n →
      ∃ (f : Binary n → Binary d) (H : Submodule F (Binary n)),
        (∀ i, Degree 2 (fun x => f x i)) ∧
        (∀ y, Nat.card {x // f x=y} * 2^d = 2^n) ∧
        (⋂ y : Binary d, ({x | f x=y} : Set (Binary n)) + {x | f x=y}) = (H : Set (Binary n)) ∧
        Module.finrank F H + k = n ∧
        ∃ Z : Submodule F (Binary n), (∀ x, f x=0 ↔ x∈Z) ∧ Module.finrank F Z + d = n := by
  classical
  obtain ⟨k,size,⟨E⟩⟩ := balanced_models d
  refine ⟨k,size,fun n large => ?_⟩
  let Z := Binary (n-k)
  let e : (Binary k × Z) ≃ₗ[F] Binary n := (Module.finBasisOfFinrankEq F _ (n:=n) (by
    simp [Z,Binary,Module.finrank_prod];omega)).equivFun
  let L := (LinearMap.fst F (Binary k) Z).comp e.symm.toLinearMap
  have onto : Function.Surjective L := fun x => ⟨e (x,0),by simp [L]⟩
  let f := E.value ∘ L
  have bal' : ∀ y, Nat.card {x // f x=y} * 2^d = 2^n := by
    intro y
    let k' : {x // f x=y} ≃ {p : Binary k × Z // E.value p.1=y} :=
      e.symm.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
    have c := Nat.card_congr (k'.trans (padding_fibre E.value y))
    rw [Nat.card_prod] at c
    have bal : Nat.card {x // E.value x=y} * 2^d = 2^k := by
      simpa [Binary,Nat.card_eq_fintype_card] using E.balanced y
    have cz : Nat.card Z=2^(n-k) := by simp [Z,Binary,Nat.card_eq_fintype_card]
    rw [c,cz,mul_right_comm,bal,← pow_add,Nat.add_sub_of_le large]
  refine ⟨f,L.ker,fun i => pullback_degree (quadratic_coordinates _ _ E.quadratic i) L,bal',?_,?_,?_⟩
  · rw [shared_doubles f ((uniform_surjective E.value E.balanced).comp onto),common_pullback E.value L onto]
    ext z
    change L z ∈ common_directions E.value ↔ L z=0
    refine ⟨fun h => E.trivial h,?_⟩
    intro hz x
    exact ⟨x,rfl,by rw [hz,add_zero]⟩
  · have rk := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rk
    simpa [Binary,Nat.add_comm] using rk

  · obtain ⟨Q,mem⟩ := E.zero_fibre
    let W := Q.comap L
    have eq' (x) : f x=0 ↔ x∈W := mem (L x)
    refine ⟨W,eq',?_⟩
    have h := bal' 0
    let e' : {x // f x=0} ≃ W := (Equiv.refl _).subtypeEquiv eq'
    rw [Nat.card_congr e', Module.natCard_eq_pow_finrank (K := F) (V := W),Nat.card_zmod,← pow_add] at h
    exact Nat.pow_right_injective (by decide) h

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.balanced_common_codimension
