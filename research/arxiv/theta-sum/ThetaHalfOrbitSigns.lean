import ThetaHalfOrbitCarry

/-! Odd representatives as a signed half-orbit of a primitive root. -/
namespace Arxiv.«2501.03234».ThetaHalfOrbitSigns
open Finset ThetaDiagonal ThetaHalfOrbitCarry
noncomputable section
variable {p m : ℕ} [Fact p.Prime] [NeZero m]

def bit (x : U p) : ℤ := if rep x%2=1 then 0 else 1
def liftOdd (x : U p) : U p := if rep x%2=1 then x else -x

omit [Fact p.Prime] in
theorem bit_sq (x : U p) : bit x^2=bit x := by unfold bit;split <;> norm_num
omit [Fact p.Prime] in
theorem sign_bit (x : U p) : sign x=1-2*bit x := by unfold sign bit;split <;> norm_num

theorem half_power {g : U p} (hg : orderOf g=2*m) : g^m = -1 := by
  have hm := NeZero.pos m
  have h₁ : g^m≠1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hg] at hd
    have := Nat.le_of_dvd hm hd
    omega
  have h₂ : g^(m*2)=1 := by rw [Nat.mul_comm,←hg,pow_orderOf_eq_one]
  have eqn : (((g^m : U p) : ZMod p))^2=1 := by
    have h : (g^m)^2=1 := by rw [←pow_mul];exact h₂
    exact congrArg (fun x : U p => (x : ZMod p)) h
  rcases sq_eq_one_iff.mp eqn with h|h
  · exact False.elim (h₁ (Units.ext h))
  · exact Units.ext h

omit [Fact p.Prime] in
private theorem lift_eq {a b : U p} (h : liftOdd a=liftOdd b) : a=b ∨ a= -b := by
  unfold liftOdd at h
  split_ifs at h <;> simp_all
  exact Or.inr (neg_eq_iff_eq_neg.mp h)

theorem lifted_injective {g : U p} (hg : orderOf g=2*m) :
    Function.Injective (fun i : ZMod m => liftOdd (g^i.val)) := by
  intro i j h
  have hi := ZMod.val_lt i
  have hj := ZMod.val_lt j
  rcases lift_eq h with a|b
  · apply ZMod.val_injective _
    apply pow_injOn_Iio_orderOf _ _ a <;> change _ < orderOf g <;> rw [hg] <;> omega
  · have e : g^i.val=g^(j.val+m) := by rw [pow_add,half_power hg];simpa using b
    have im : i.val=j.val+m := by
      apply pow_injOn_Iio_orderOf _ _ e <;> change _ < orderOf g <;> rw [hg] <;> omega
    omega

theorem parametrize {g : U p} (hg : orderOf g=2*m) (hp : p=2*m+1) (f : U p → ℤ) :
    (∑ x∈oddReps p,f x)=∑ i : ZMod m,f (liftOdd (g^i.val)) := by
  classical
  have ho : p%2=1 := by omega
  let s := univ.image (fun i : ZMod m => liftOdd (g^i.val))
  have hsub : s⊆oddReps p := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    unfold liftOdd
    split_ifs with h
    · exact h
    · have hz : sign (-(g^i.val))=1 := by rw [sign_neg ho];simp [sign,h]
      unfold sign at hz
      split_ifs at hz <;> omega
  have he : s=oddReps p := by
    apply eq_of_subset_of_card_le hsub
    rw [card_oddReps ho,show s.card=m by
      dsimp [s];rw [card_image_of_injective _ (lifted_injective hg),card_univ,ZMod.card]]
    omega
  rw [←he]
  exact sum_image (Set.injOn_of_injective (lifted_injective hg))

theorem carry_product {g : U p} (hg : orderOf g=2*m) (ho : p%2=1) (i j : ZMod m) :
    sign (g^i.val*g^j.val)=carry i j*sign (g^(i+j).val) := by
  rw [←pow_add]
  unfold carry
  split_ifs with h
  · simp [ZMod.val_add_of_lt h]
  · rw [ZMod.val_add_val_of_le (le_of_not_gt h),pow_add,half_power hg]
    simp [sign_neg ho]

theorem sign_lifts (ho : p%2=1) (x y : U p) :
    sign (liftOdd x*liftOdd y)=(1-2*bit x)*(1-2*bit y)*sign (x*y) := by
  unfold liftOdd bit
  split_ifs <;> simp [sign_neg ho]

theorem matrix {g : U p} (hg : orderOf g=2*m) (hp : p=2*m+1) :
    S p=2*∑ i : ZMod m,∑ j : ZMod m,carry i j*(1-2*bit (g^i.val))*
      (1-2*bit (g^j.val))*(1-2*bit (g^(i+j).val)) := by
  have ho : p%2=1 := by omega
  rw [S_eq_odd_square ho,parametrize hg hp]
  congr 1;apply sum_congr rfl;intro i _
  rw [parametrize hg hp]
  apply sum_congr rfl;intro j _
  rw [mul_comm (liftOdd _) (liftOdd _),sign_lifts ho,carry_product hg ho,sign_bit]
  ring

#print axioms half_power
#print axioms matrix
end
end Arxiv.«2501.03234».ThetaHalfOrbitSigns
