import Erdos722ConditionedCommonBlockLaw
import Erdos722SteinerSphereUpperBound
import Mathlib.Data.Nat.Choose.Bounds

/-! At block size twice the design rank, the conditional contribution of intersection size i loses i powers of the order. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

theorem sphere_denominator {v k i : ℕ} (large : 4*k≤v) :
    v^(k-i) ≤ 2^(k-i)*(k-i).factorial*(v-k).choose (k-i) := by
  have base : v≤2*(v-k+1-(k-i)) := by omega
  calc
    _ ≤ (2*(v-k+1-(k-i)))^(k-i) := Nat.pow_le_pow_left base _
    _ = _ := mul_pow _ _ _
    _ ≤ 2^(k-i)*(v-k).descFactorial (k-i) :=
      Nat.mul_le_mul_left _ ((v-k).pow_sub_le_descFactorial _)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose];ac_rfl

theorem rank_choices {v t k i : ℕ} {T : Finset (Finset (Fin v))} (e : T.IsBlockDesign t k)
    (hi : i≤t) (tk : t≤k) (B : Finset (Fin v)) (sb : B.card=k) :
    (neighbors T B i).card ≤ k.choose i*v^(t-i) := by
  have pos : 0<(k-i).choose (t-i) := Nat.choose_pos (by omega)
  have lim := sphere_flag_bound e hi B
  rw [sb] at lim
  have base : (v-i).choose (t-i)≤v^(t-i) :=
    (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  exact (Nat.le_mul_of_pos_left _ pos).trans (lim.trans (Nat.mul_le_mul_left _ base))

theorem conditional_rank_decay {v t i : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) {A B : Finset (Fin v)}
    (ha : A∈D) (hb : B∈T) (hi : i≤t) (large : 4*(2*t)≤v) :
    v^i*(∑ g∈imageFibre A B,(neighbors (winners D T g) B i).card) ≤
      (2*t).choose i*2^(2*t-i)*(2*t-i).factorial*(imageFibre A B).card := by
  let k := 2*t
  let b := k.choose i
  let m := (v-k).choose (k-i)
  let c := 2^(k-i)*(k-i).factorial
  let f := (imageFibre A B).card
  let x := (neighbors D A i).card
  let y := (neighbors T B i).card
  let z := ∑ g∈imageFibre A B,(neighbors (winners D T g) B i).card
  have law : b*m*z=x*y*f := by
    simpa only [b,m,z,x,y,f,k,Fintype.card_fin] using conditioned_common_rank (A:=A) d.1 e.1 (e.1 B hb) i
  have hx : x≤b*v^(t-i) := rank_choices d hi (by omega) A (d.1 A ha)
  have hy : y≤b*v^(t-i) := rank_choices e hi (by omega) B (e.1 B hb)
  have scale : v^i*v^(t-i)*v^(t-i)=v^(k-i) := by
    rw [←pow_add,←pow_add]
    congr 1
    dsimp [k];omega
  have cap : v^(k-i)≤c*m := sphere_denominator large
  have pos : 0<b*m := Nat.mul_pos (Nat.choose_pos (by dsimp [k];omega))
    (Nat.choose_pos (by dsimp [k];omega))
  change v^i*z≤_
  suffices v^i*z≤b*c*f by simpa only [b,c,k,mul_assoc] using this
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = v^i*(b*m*z) := by ring
    _ = v^i*(x*y*f) := by rw [law]
    _ ≤ v^i*((b*v^(t-i))*(b*v^(t-i))*f) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy))
    _ = (b*b)*(v^i*v^(t-i)*v^(t-i))*f := by ring
    _ ≤ (b*b)*(c*m)*f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale.le.trans cap))
    _ = _ := by ring

#print axioms sphere_denominator
#print axioms rank_choices
#print axioms conditional_rank_decay
end
end Erdos722.PoissonOverlap
