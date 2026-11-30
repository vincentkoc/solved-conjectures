import Green51BernoulliSubsetCalculus
import Green51SliceWeightProducts
import Green51SliceRepresentationMasks

/-! # Joint generating function for Bernoulli representation counts -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green39WeightedSubsetAverage Green51UniformSliceSpectrum Green53BasisHoles Green51PopularLayers
open scoped Classical Pointwise

theorem bernoulli_weight_inventory {n : ℕ} {a b : Cube n} (ha : a≠0) (hb : b≠0) (ne : a≠b)
    {p : ℝ} (hp : p<1) (u v : ℝ) :
    expect p univ (fun A => u^(representatives A a).card*v^(representatives A b).card)=
    (1-p)^(Fintype.card (Cube n))*
      (inventory (p/(1-p)) u v)^(Fintype.card (Cube n)/4) := by
  let N := Fintype.card (Cube n)
  have hn : 1-p≠0 := ne_of_gt (sub_pos.mpr hp)
  have weight (A : Finset (Cube n)) :
      p^A.card*(1-p)^(N-A.card)=(1-p)^N*(p/(1-p))^A.card := by
    have h := A.card_le_univ
    calc _ = ((1-p)^(N-A.card)*(1-p)^A.card)*(p^A.card/(1-p)^A.card) := by
              field_simp
         _ = _ := by rw [←pow_add,Nat.sub_add_cancel h,div_pow]
  rw [←mask_generating_function ha hb ne,←subset_weight_identity]
  unfold expect avg
  rw [powerset_univ,card_univ,mul_sum]
  apply sum_congr rfl
  intro A _
  change p^A.card*(1-p)^(N-A.card)*_ = _
  rw [weight]
  ring

theorem omission_inventory {n : ℕ} {a b : Cube (n+2)} (ha : a≠0) (hb : b≠0) (ne : a≠b)
    {p : ℝ} (hp : p<1) (v : ℝ) :
    expect p univ (fun A => (0:ℝ)^(representatives A a).card*v^(representatives A b).card)=
      ((1-p)^4+4*p*(1-p)^3+(2+2*v^2)*p^2*(1-p)^2)^(2^n) := by
  have sz : Fintype.card (Cube (n+2))=4*2^n := by
    simp [Cube,Fintype.card_pi,ZMod.card,pow_add,mul_comm]
  rw [bernoulli_weight_inventory ha hb ne hp,sz,Nat.mul_div_cancel_left _ (by decide : 0<4),pow_mul,←mul_pow]
  congr 1
  have hn : 1-p≠0 := ne_of_gt (sub_pos.mpr hp)
  simp only [inventory,zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),
    mul_zero,zero_mul,add_zero]
  field_simp [hn] <;> ring

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.bernoulli_weight_inventory
#print axioms Green51GrowingOmissionLaw.omission_inventory
