import Green51TwoRowAvoidance
import Green51RandomDerivativeSizes

/-! # Exact diagonal and off-diagonal products of omitted row sizes -/

open scoped Pointwise

open Finset Green51TypicalGraphDoubles
namespace Green51GraphDoubleCovariance
open scoped Classical
local notation "F" => ZMod 2
variable {X Y : Type*} [Fintype X] [AddCommGroup X] [Module F X]
  [Fintype Y] [AddCommGroup Y] [Module F Y] [DecidableEq Y]

noncomputable def omitted (f : X→Y) (a : X) := univ \ row_values f a

def diagonal_total (s q : ℕ) : ℝ := (q:ℝ)^(s/2)*q*
  (((q-1:ℕ):ℝ)^(s/2)+((q-1:ℕ):ℝ)*((q-2:ℕ):ℝ)^(s/2))

theorem image_complement {I : Type*} [Fintype I] (f : I→Y) :
    univ \ univ.image f=misses f := by ext y;simp [misses]

theorem same_direction {a : X} (ha : a≠0) :
    (∑ f : X→Y, ((omitted f a).card:ℝ)^2)=diagonal_total (Fintype.card X) (Fintype.card Y) := by
  classical
  obtain ⟨R,E,step,sz⟩ := additive_chart ha
  let q := Fintype.card Y
  let r := Fintype.card ↥R
  have hh : Fintype.card X/2=r := by dsimp [r];rw [Fintype.card_coe];omega
  have row := row_sum (Y:=Y) E step (fun T => ((univ \ T).card:ℝ)^2)
  simp only [image_complement,Nat.cast_pow] at row
  unfold omitted
  rw [row,diagonal_total,hh,mul_assoc]
  apply congrArg ((Fintype.card Y:ℝ)^r*·)
  exact_mod_cast (missing_second (I:=↥R) (Y:=Y))

theorem cast_joint (a b : X) (u v : Y) :
    (∑ f : X→Y, if u∈omitted f a ∧ v∈omitted f b then 1 else 0)=(joint_misses a b u v).card := by
  classical
  simp only [joint_misses,card_filter,omitted,mem_sdiff,mem_univ,true_and]

theorem different_directions {a b : X} (ha : a≠0) (hb : b≠0) (ne : a≠b) :
    (∑ f : X→Y, (omitted f a).card*(omitted f b).card)=
      (Fintype.card Y)^2*(proper_squares Y).card^(Fintype.card X/4) := by
  classical
  have expand (f : X→Y) : (omitted f a).card*(omitted f b).card=
      ∑ u : Y, ∑ v : Y, if u∈omitted f a ∧ v∈omitted f b then 1 else 0 := by
    have cnt (D : Finset Y) : D.card=∑ y : Y, if y∈D then 1 else 0 := by simp
    rw [cnt (omitted f a),cnt (omitted f b),sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    by_cases hu : u∈omitted f a <;> simp [hu]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑ u : Y, ∑ v : Y, (joint_misses a b u v).card := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      exact sum_congr rfl fun v _ => cast_joint a b u v
    _ = _ := by simp [joint_count ha hb ne,pow_two];ring

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.omitted
#print axioms Green51GraphDoubleCovariance.diagonal_total
#print axioms Green51GraphDoubleCovariance.image_complement
#print axioms Green51GraphDoubleCovariance.same_direction
#print axioms Green51GraphDoubleCovariance.cast_joint
#print axioms Green51GraphDoubleCovariance.different_directions
