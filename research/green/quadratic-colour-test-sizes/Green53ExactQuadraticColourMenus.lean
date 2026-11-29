import Green53MinimalQuadraticTestModels
import Green53ProductTestCriterion
import Green53BalancedProjection

/-! # Exact criterion for arbitrary selections in balanced quadratic tensor partitions -/

open scoped Pointwise

open Green53QuadraticProfiles Green53PolynomialColours Green53CommonShiftSpace
open scoped Classical Pointwise
namespace Green53ColourProducts

local notation "F" => ZMod 2

theorem exact_quadratic_menus (s : ℕ) (hs : 0<s) :
    ∃ k, 2*k=s*(s+1) ∧ ∀ r n, r*k≤n →
      ∃ (q : Binary n → Fin r → Binary s) (tag : Binary s → Fin s)
        (H : Submodule F (Binary n)),
        (∀ i j,Degree 2 (fun x => q x i j)) ∧ uniform_fibres q ∧
        (∀ j,∃ a b, a≠b ∧ tag a=j ∧ tag b=j) ∧
        (∃ j a b, a≠b ∧ ∀ v,tag v=j ↔ v=a ∨ v=b) ∧ Module.finrank F H+r*k=n ∧
        ∀ Y : Set (Fin r → Binary s), selected_doubles q Y=(H : Set (Binary n)) ↔
          ∀ i j,∃ y∈Y,tag (y i)=j := by
  classical
  obtain ⟨k,size,⟨E⟩⟩ := class_models s hs
  refine ⟨k,size,fun r n le => ?_⟩
  let U := Fin r → Binary k
  have rk : Module.finrank F U=r*k := by simp [U,Binary,Module.finrank_pi_fintype]
  obtain ⟨L,onto⟩ := projection_exists (U:=U) n (rk ▸ le)
  let f := E.value
  let g : U → Fin r → Binary s := product_map f
  have deg := quadratic_coordinates E.value E.polar E.quadratic
  refine ⟨g ∘ L,E.label,L.ker,fun i j => pullback_degree (product_degree f deg i j) L,
    projection_balance g (product_balance f E.balanced) L onto,E.pairs,E.rare,?_,?_⟩
  · simpa [rk] using projection_codimension L onto
  · intro Y
    rw [projected_test_iff g L onto Y,show g=product_map f from rfl,
      product_test_iff f (uniform_surjective f E.balanced) Y]
    constructor
    · intro tests i j
      obtain ⟨v,⟨y,hy,e⟩,eq'⟩ := (E.complete _).mp (tests i) j
      exact ⟨y,hy,(congrArg E.label e).trans eq'⟩
    · intro cover i
      apply (E.complete _).mpr
      intro j
      obtain ⟨y,hy,h⟩ := cover i j
      exact ⟨y i,⟨y,hy,rfl⟩,h⟩

end Green53ColourProducts

#print axioms Green53ColourProducts.exact_quadratic_menus
