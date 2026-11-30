import Green51UniqueNormalRecovery
import Green51HyperplaneBayesSuccess

/-! # Unique identification among the hyperplanes of an observed sumset -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green53BasisHoles Green51HiddenFlatSampling Green51ConditionalPlaneRanks Green51FlatMultiplicityLaw Module
open scoped Classical Pointwise
attribute [local instance] matrixFintype

noncomputable def uniqueScore {d : ℕ} (h : ℕ) (D : Finset (Cube d)) : ℝ :=
  (2:ℝ)^h*(isolated h D).card/((avoiding D).card*Fintype.card (Fin h → Cube d))

theorem isolated_balance {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (hp : 0< h) :
    (2^h-1)*(isolated h D).card*Nat.card (normalSpace D w →ₗ[ZMod 2] Cube h)=
      (avoiding D).card*Nat.card (Embed (normalSpace D w) h)*Fintype.card (Fin h → Cube d) := by
  let y : Cube h := fun _ => 1
  have nz : y≠0 := fun eqn => (one_ne_zero : (1:ZMod 2)≠0) (congrFun eqn ⟨0,hp⟩)
  have balance := pointed_balance (V:=normalSpace D w) nz
  have v := admissible_count D hw
  rw [show Fintype.card (normalSpace D w)-1=(avoiding D).card by omega] at balance
  rw [Nat.card_eq_fintype_card,Nat.mul_assoc,unique_events D hw hp,←Nat.mul_assoc]
  rw [←balance]

theorem identification_identity {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (hp : 0< h)
    (pos : 0<(avoiding D).card) (room : finrank (ZMod 2) (normalSpace D w)≤ h) :
    ((2:ℝ)^h-1)*uniqueScore h D=(2:ℝ)^h*iidFull (finrank (ZMod 2) (normalSpace D w)) h := by
  have p : 1≤2^h := Nat.two_pow_pos h
  have raw := congrArg (fun k : ℕ => (k:ℝ)) (isolated_balance D hw hp)
  push_cast [Nat.cast_sub p] at raw
  have nz : (0:ℝ)< Nat.card (normalSpace D w →ₗ[ZMod 2] Cube h) := by
    rw [uniform_linear_count]
    positivity
  rw [←injection_fraction h room,uniqueScore]
  push_cast
  field_simp [ne_of_gt nz,ne_of_gt (Nat.cast_pos.mpr pos : (0:ℝ)<(avoiding D).card)]
  first | linear_combination raw | linear_combination (2:ℝ)^h * raw

theorem identification_product {d m : ℕ} (c : ℕ) (D : Finset (Cube d)) {w : Cube d} (hw : w∈D)
    (dim : finrank (ZMod 2) (normalSpace D w)=m+1) (pos : 0<(avoiding D).card) :
    uniqueScore (m+1+c) D=finiteProduct c m := by
  have e := identification_identity D hw (h:=m+1+c) (by omega) pos (by omega)
  rw [dim,full_product] at e
  have step : finiteProduct c (m+1)=finiteProduct c m*(1-(1/2:ℝ)^(m+1+c)) := by
    unfold finiteProduct
    rw [prod_range_succ,show c+1+m=m+1+c by omega]
  have nz : 1<(2:ℝ)^(m+1+c) := one_lt_pow₀ (by norm_num) (by omega)
  rw [step,one_div_pow] at e
  have z : (2:ℝ)^(m+1+c)≠0 := by positivity
  apply (mul_left_cancel₀ (sub_ne_zero.mpr nz.ne'))
  calc
    _ = (2:ℝ)^(m+1+c)*(finiteProduct c m*(1-1/2^(m+1+c))) := e
    _ = _ := by field_simp <;> ring

noncomputable def physicalUnique {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) : ℝ :=
  ((univ.filter (fun a : Fin h → Cube (n+2) => (votes (fun S : ↥(surviving A) => S.val) a).card=1)).card:ℝ)/
    ((contained 1 A:ℝ)*(2*(2:ℝ)^n)^h)

theorem physical_unique {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) :
    physicalUnique h A=uniqueScore h (A+A)ᶜ := by
  have size : Fintype.card (Fin h → Cube (n+2))=2^h*(2*2^n)^h := by
    rw [Fintype.card_fun,Fintype.card_fin,space_size,←mul_pow]
    congr 1
    ring
  unfold physicalUnique uniqueScore isolated
  rw [avoiding_complement,size]
  change _=(2:ℝ)^h*_/((contained 1 A:ℝ)*_)
  push_cast
  by_cases hz : contained 1 A=0
  · simp [hz]
  · field_simp <;> ring

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.isolated_balance
#print axioms Green51AdaptiveFlatIdentification.identification_identity
#print axioms Green51AdaptiveFlatIdentification.identification_product
#print axioms Green51AdaptiveFlatIdentification.physical_unique
