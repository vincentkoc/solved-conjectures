import Green51GraphExpectationPowers
import Green51AvoidanceTupleMoments

/-! # The rank sum giving the second moment of the number of surviving graphs -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Module Green53BasisHoles
open scoped Classical

abbrev Trial (n r k : ℕ) := Fin k → Cube n × Cube r

noncomputable def pop (n r k : ℕ) : ℝ := ((2:ℝ)^(n+r))^k
noncomputable def family (n r : ℕ) : ℝ := (2:ℝ)^(r*n)
noncomputable def ranksum (n r k : ℕ) : ℝ := ∑ f : Hom n r,
  (ratio r (r-finrank (ZMod 2) f.range))^k

theorem sample_count (n r k : ℕ) : (Fintype.card (Trial n r k):ℝ)=pop n r k := by
  simp [Trial,pop,Cube,Fintype.card_fun,pow_add,ZMod.card]

theorem first_moment (n r k : ℕ) :
    ∑ a : Trial n r k,((witnesses (graph (n:=n) (r:=r)) a).card:ℝ)=pop n r k*graphMean n r k := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (first_count k (graph (n:=n) (r:=r)))
  push_cast at h
  rw [h]
  have each (f : Hom n r) : ((graph f)ᶜ.card:ℝ)=clear r*(2:ℝ)^(n+r) :=
    (div_eq_iff (by positivity)).mp (avoid_one f)
  simp_rw [each]
  simp only [sum_const,card_univ,nsmul_eq_mul,map_count,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  unfold pop graphMean
  ring

theorem second_moment (n k : ℕ) {r : ℕ} (hr : 0< r) :
    ∑ a : Trial n r k,((witnesses (graph (n:=n) (r:=r)) a).card:ℝ)^2=
      pop n r k*((clear r)^k)^2*family n r*ranksum n r k := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (second_count k (graph (n:=n) (r:=r)))
  push_cast at h
  rw [h]
  have each (f g : Hom n r) : (((graph f∪graph g)ᶜ.card:ℕ):ℝ)^k=
      (pop n r k*((clear r)^k)^2)*(ratio r (r-finrank (ZMod 2) (f-g).range))^k := by
    rw [(div_eq_iff (by positivity)).mp (avoid_two hr f g)]
    unfold pop
    simp only [mul_pow,←pow_mul]
    rw [Nat.mul_comm 2 k]
    ring
  have same (f : Hom n r) :
      ∑ g : Hom n r, (ratio r (r-finrank (ZMod 2) (f-g).range))^k=ranksum n r k := by
    let e : Hom n r ≃ Hom n r := {
      toFun := fun x => f-x
      invFun := fun x => f-x
      left_inv := fun x => sub_sub_cancel f x
      right_inv := fun x => sub_sub_cancel f x }
    exact e.sum_comp (fun g => (ratio r (r-finrank (ZMod 2) g.range))^k)
  simp_rw [each,←mul_sum,same]
  simp only [sum_const,card_univ,nsmul_eq_mul,map_count,Nat.cast_pow,Nat.cast_ofNat,family]
  ring

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.sample_count
#print axioms Green51FixedCodimensionFlats.first_moment
#print axioms Green51FixedCodimensionFlats.second_moment
