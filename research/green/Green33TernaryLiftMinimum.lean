import Green33CyclicBasisMinimum
import Green33TernaryDigitMasks

/-! Exactly 2^r copies of the unrestricted kernel budget are necessary and
sufficient when the low r ternary digits of every label are zero or one. -/
namespace Green33DiagonalLift
open Finset Green33ForcedLift
open scoped Pointwise

def ternaryOrder (r : ℕ) : ℕ+ := ⟨3^r,by positivity⟩

def ternaryMask (r : ℕ) : Finset (ZMod (ternaryOrder r)) :=
  (digits r).image fun a : ℕ => (a : ZMod (ternaryOrder r))

theorem mask_member (r : ℕ) (x : ZMod (ternaryOrder r)) : x∈ternaryMask r ↔ x.val∈digits r := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have small : a<(ternaryOrder r).val := by have h:=digit_bound r a ha;change a<3^r;omega
    rwa [ZMod.val_natCast_of_lt small]
  · intro hx
    exact mem_image.mpr ⟨x.val,hx,ZMod.natCast_zmod_val x⟩

theorem mask_card (r : ℕ) : (ternaryMask r).card=2^r := by
  unfold ternaryMask
  rw [card_image_of_injOn,digit_card]
  intro a ha b hb eq
  have bound (v : ℕ) (inside : v∈digits r) : v<(ternaryOrder r).val := by
    have h:=digit_bound r v inside;change v<3^r;omega
  simpa only [ZMod.val_natCast_of_lt (bound a ha),ZMod.val_natCast_of_lt (bound b hb)] using congrArg ZMod.val eq

theorem mask_full (r : ℕ) : ternaryMask r+ternaryMask r=univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨a,ha,b,hb,sum⟩ := digit_split r z.val z.val_lt
  exact mem_add.mpr ⟨a,mem_image_of_mem _ ha,b,mem_image_of_mem _ hb,by rw [←Nat.cast_add,sum,ZMod.natCast_zmod_val]⟩

theorem mask_isolated (r : ℕ) : isolatedDoubles (ternaryMask r) := by
  rintro z hz x hx y hy equality
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  have aa := digit_bound r a ha
  have bb := digit_bound r b hb
  have cc := digit_bound r c hc
  have small : a+b<(ternaryOrder r).val := by change a+b<3^r;omega
  have other : c+c<(ternaryOrder r).val := by change c+c<3^r;omega
  change (a:ZMod (ternaryOrder r))+b=c+c at equality
  rw [←Nat.cast_add,←Nat.cast_add] at equality
  have sum := congrArg ZMod.val equality
  rw [ZMod.val_natCast_of_lt small,ZMod.val_natCast_of_lt other] at sum
  obtain ⟨rfl,rfl⟩ := digit_diagonal r a ha b hb c hc sum
  exact Or.inl ⟨rfl,rfl⟩

theorem ternary_minimum (r : ℕ) (n : ℕ+) :
    maskedMinimum (ternaryOrder r) n (ternaryMask r) = 2^r*cyclicMinimum n := by
  rw [cyclic_minimum_formula _ _ _ (mask_full r) (mask_isolated r),mask_card]

theorem ternary_budget (r : ℕ) (n : ℕ+) (k : ℕ) :
    (∃ A : Finset (ZMod ((ternaryOrder r).val*n.val)), A+A=univ ∧
      (∀ a∈A, (reduction (ternaryOrder r) n a).val∈digits r) ∧ A.card≤k) ↔
      ∃ B : Finset (ZMod n), B+B=univ ∧ 2^r*B.card≤k := by
  simpa only [mask_member,mask_card] using
    cyclic_diagonal_budget (ternaryOrder r) n (ternaryMask r) (mask_full r) (mask_isolated r) k

#print axioms mask_member
#print axioms mask_card
#print axioms mask_full
#print axioms mask_isolated
#print axioms ternary_minimum
#print axioms ternary_budget
end Green33DiagonalLift
