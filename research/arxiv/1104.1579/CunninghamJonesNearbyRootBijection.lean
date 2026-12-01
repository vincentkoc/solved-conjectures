import CunninghamJonesDyadicUnitBalls

/-! Counting roots identifies the unique perturbed root in each
disjoint unit ball and transfers separation to the perturbed polynomial. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial
open scoped Classical
noncomputable section

def unitSeparated (P : LocalPolynomial) := ∀ x∈P.rootSet Dyadic,∀ y∈P.rootSet Dyadic,
  x≠y → 1≤‖x-y‖

theorem nearby_bijection {P Q : LocalPolynomial} (qm : Q.Monic) (sep : P.Separable)
    (degree : Q.natDegree=P.natDegree) (away : unitSeparated P)
    (small : ∀ x∈P.rootSet Dyadic, ‖(Q.map (algebraMap ℚ_[2] Dyadic)).eval x‖<1) :
    ∃ f : P.rootSet Dyadic ≃ Q.rootSet Dyadic,
      (∀ x, ‖x.val-(f x).val‖<1) ∧ unitSeparated Q := by
  have chooseNear (x : P.rootSet Dyadic) : ∃ y : Q.rootSet Dyadic, ‖x.val-y.val‖<1 := by
    obtain ⟨y,mem,hy⟩ := near_root_of_small_value Q qm x (small _ x.property)
    exact ⟨⟨y,mem⟩,hy⟩
  choose lift near using chooseNear
  have inj : Function.Injective lift := by
    intro x y eq
    by_contra ne
    have lt := close_trans (near x) (show ‖(lift x).val-y.val‖<1 by rw [eq,norm_sub_rev];exact near y)
    exact (not_lt_of_ge (away _ x.property _ y.property (fun v => ne (Subtype.ext v)))) lt
  have qcard : Fintype.card (Q.rootSet Dyadic)≤Q.natDegree := by
    simpa only [Set.ncard_eq_toFinset_card',Set.toFinset_card] using Q.ncard_rootSet_le Dyadic
  have pcard := Polynomial.card_rootSet_eq_natDegree (K:=Dyadic) sep (IsAlgClosed.splits _)
  have eqn := Nat.le_antisymm (Fintype.card_le_of_injective lift inj) (qcard.trans_eq (degree.trans pcard.symm))
  let f := Equiv.ofBijective lift ((Fintype.bijective_iff_injective_and_card lift).mpr ⟨inj,eqn⟩)
  refine ⟨f,near,?_⟩
  intro a ha b hb ne
  obtain ⟨x,hx⟩ := f.surjective (⟨a,ha⟩ : Q.rootSet Dyadic)
  obtain ⟨y,hy⟩ := f.surjective (⟨b,hb⟩ : Q.rootSet Dyadic)
  have ex : (lift x).val=a := congrArg Subtype.val hx
  have ey : (lift y).val=b := congrArg Subtype.val hy
  have nx : ‖x.val-a‖<1 := by rw [←ex];exact near x
  have ny : ‖b-y.val‖<1 := by rw [norm_sub_rev,←ey];exact near y
  by_contra! ab
  have xy : x.val≠y.val := fun e => ne (congrArg Subtype.val (hx.symm.trans ((congrArg f (Subtype.ext e)).trans hy)))
  exact (not_lt_of_ge (away _ x.property _ y.property xy)) (close_trans (close_trans nx ab) ny)

#print axioms nearby_bijection
end
end CunninghamChain.JonesFactorCounting.TameFields
