import Green53ProductColourSupports
import Green53BalancedQuadraticExtremizers
import Green53AffineFibreWeights

/-! # Balance and coordinate degree for independent copies of a quadratic colouring -/

open scoped Pointwise

open Green53QuadraticProfiles Green53PolynomialColours Green53CommonShiftSpace
namespace Green53ColourProducts

variable {ι U V : Type*}

def product_fibre (f : U → V) (y : ι → V) :
    {x // product_map f x=y} ≃ ((i : ι) → {a // f a=y i}) where
  toFun x i := ⟨x.val i,congrFun x.property i⟩
  invFun a := ⟨fun i => (a i).val,funext fun i => (a i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_balance [Fintype ι] [Fintype U] [Fintype V]
    (f : U → V) (bal : uniform_fibres f) : uniform_fibres (product_map (ι := ι) f) := by
  classical
  intro y
  rw [Nat.card_congr (product_fibre f y)]
  have counts (i : ι) :
      Fintype.card {a // f a=y i} * Fintype.card V = Fintype.card U := by
    simpa only [Nat.card_eq_fintype_card] using bal (y i)
  simp only [Nat.card_eq_fintype_card,Fintype.card_pi,Fintype.card_fun]
  simpa only [Finset.prod_const,Finset.card_univ,Finset.prod_mul_distrib] using
    Finset.prod_congr rfl (s₁ := Finset.univ) (s₂ := Finset.univ) (fun i _ => counts i)

theorem product_degree [AddCommGroup U] [Module (ZMod 2) U] {s k : ℕ}
    (f : U → Binary s) (deg : ∀ j,Degree k (fun x => f x j)) (i : ι) (j : Fin s) :
    Degree k (fun x : ι → U => product_map f x i j) :=
  pullback_degree (deg j) (LinearMap.proj i : (ι → U) →ₗ[ZMod 2] U)

end Green53ColourProducts

#print axioms Green53ColourProducts.product_fibre
#print axioms Green53ColourProducts.product_balance
#print axioms Green53ColourProducts.product_degree
