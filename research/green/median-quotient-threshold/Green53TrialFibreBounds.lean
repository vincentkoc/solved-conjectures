import Green53WeightedSecondMoment
import Green53IndependentArrayTests

/-! # Mass of the common complement of two fibres -/

open scoped Pointwise

open Finset
namespace Green53MedianQuotientThreshold
open scoped Classical
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

noncomputable def flag (P : Ω→Prop) (x : Ω) : ℝ := if P x then 1 else 0

theorem flag_mean (P : Ω→Prop) : avg (flag P)=mass P := avg_indicator P

theorem atom_mass (a : Ω) : mass (fun x => x=a)=1/(Fintype.card Ω:ℝ) := by
  classical
  rw [mass_finset _ {a} (by simp),card_singleton,Nat.cast_one]

theorem avoid_two (P Q : Ω→Prop) : mass (fun x => ¬P x ∧ ¬Q x)=
    1-mass P-mass Q+mass (fun x => P x ∧ Q x) := by
  have eqn : flag (fun x => ¬P x ∧ ¬Q x)=fun x =>
      1+((-1)*flag P x+((-1)*flag Q x+flag (fun x => P x ∧ Q x) x)) := by
    funext x
    by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [flag,hp,hq]
  rw [←flag_mean,eqn,avg_add,avg_const,avg_add,avg_mul,avg_add,avg_mul,
    flag_mean,flag_mean,flag_mean]
  ring

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.flag
#print axioms Green53MedianQuotientThreshold.flag_mean
#print axioms Green53MedianQuotientThreshold.atom_mass
#print axioms Green53MedianQuotientThreshold.avoid_two
