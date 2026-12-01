import Mathlib

/-! A common geometric-sum period for all monic quartics with nonzero constant in characteristic seven. -/
namespace CunninghamChain.JonesQuarticTest
open Polynomial Finset

theorem divides_common_power {K : Type*} [Field K] (A B : K[X]) (ne : A ≠ 0)
    (contains : ∀ f : K[X], Irreducible f → f ∣ A → f ∣ B) : A ∣ B^A.natDegree := by
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (ne rfl).elim
  | unit u hu => exact hu.dvd
  | mul a i ha hi ih =>
    have left := contains i hi (dvd_mul_right i a)
    have right := ih ha (fun f hf dv => contains f hf (dv.trans (dvd_mul_left a i)))
    rw [natDegree_mul hi.ne_zero ha,pow_add]
    exact mul_dvd_mul (left.trans (dvd_pow_self B hi.natDegree_pos.ne')) right

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem power_period_multiple {K : Type*} [CommRing K] (x : K) {a b : ℕ} (h : a ∣ b) :
    x^a-1 ∣ x^b-1 := by
  obtain ⟨k,rfl⟩:=h
  rw [pow_mul]
  exact sub_one_dvd_pow_sub_one _ _

theorem divides_small_period {b : ℕ} (period : ∀ e, 0<e → e≤4 → 7^e-1 ∣ b) {f : (ZMod 7)[X]} (irr : Irreducible f) (small : f.natDegree ≤ 4)
    (nx : ¬ f ∣ X) : f ∣ X^b-1 := by
  let e := f.natDegree
  have ep : 0 < e := irr.natDegree_pos
  have small' : e ≤ 4 := small
  have expdiv := period e ep small'
  have all := (irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=e)).1 (dvd_refl _)
  rw [show Nat.card (ZMod 7)=7 by simp] at all
  have pos : 0 < 7^e := by positivity
  have factor : (X:(ZMod 7)[X])^(7^e)-X = X*(X^(7^e-1)-1) := by
    rw [mul_sub,mul_one,←pow_succ',Nat.sub_add_cancel pos]
  rw [factor] at all
  have smallDv : f ∣ X^(7^e-1)-1 := (irr.prime.dvd_or_dvd all).resolve_left nx
  exact smallDv.trans (power_period_multiple (a:=7^e-1) (b:=b) (X:(ZMod 7)[X]) expdiv)

theorem quartic_geometric_period {b : ℕ} (period : ∀ e, 0<e → e≤4 → 7^e-1 ∣ b) {A : (ZMod 7)[X]} (nz : A ≠ 0) (deg : A.natDegree ≤ 4)
    (unit : A.coeff 0 ≠ 0) : (X-1)*A ∣ X^(b*7)-1 := by
  have nz1 : (X-1:(ZMod 7)[X]) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:ZMod 7))
  have nd : (X-1:(ZMod 7)[X]).natDegree=1 := by simpa using (natDegree_X_sub_C (1:ZMod 7))
  have noX : ¬ (X:(ZMod 7)[X]) ∣ (X-1)*A := by simp [X_dvd_iff,coeff_mul,unit]
  have all : (X-1)*A ∣ (X^b-1)^((X-1)*A).natDegree := by
    apply divides_common_power _ _ (mul_ne_zero nz1 nz)
    intro f hf h
    have e : f.natDegree ≤ 4 := by
      rcases hf.prime.dvd_or_dvd h with a | b
      · have := natDegree_le_of_dvd a nz1
        omega
      · exact (natDegree_le_of_dvd b nz).trans deg
    apply divides_small_period period hf e
    intro hx
    have assoc := hf.associated_of_dvd irreducible_X hx
    exact noX (assoc.symm.dvd.trans h)
  have le : ((X-1)*A).natDegree ≤ 7 := by rw [natDegree_mul nz1 nz,nd];omega
  have power := all.trans (pow_dvd_pow (X^b-1) le)
  have eq : (X^b-1:(ZMod 7)[X])^7 = X^(b*7)-1 := by
    calc
      _ = (X^b)^7-(1:(ZMod 7)[X])^7 := sub_pow_char _ _
      _ = _ := by rw [one_pow,←pow_mul]
  exact eq ▸ power

theorem periodic_sum_difference_of_period {b : ℕ} (period : ∀ e, 0<e → e≤4 → 7^e-1 ∣ b) {A : (ZMod 7)[X]} (nz : A ≠ 0) (deg : A.natDegree ≤ 4)
    (unit : A.coeff 0 ≠ 0) (n : ℕ) :
    A ∣ (∑ i ∈ range n,X^i) - ∑ i ∈ range (n%(b*7)), X^i := by
  let s:=n%(b*7)
  have nrep : s+(b*7)*(n/(b*7))=n := Nat.mod_add_div n _
  have dv := (quartic_geometric_period period nz deg unit).trans
    (power_period_multiple (a:=(b*7)) (b:=(b*7)*(n/(b*7))) (X:(ZMod 7)[X]) (show (b*7) ∣ (b*7)*(n/(b*7)) from dvd_mul_right ..))
  have step : (X-1)*A ∣ X^n-X^s := by
    have eq : (X:(ZMod 7)[X])^n-X^s=X^s*(X^((b*7)*(n/(b*7)))-1) := by
      rw [mul_sub,mul_one,←pow_add,nrep]
    exact eq ▸ dvd_mul_of_dvd_right dv _
  apply (mul_dvd_mul_iff_left (show (X-1:(ZMod 7)[X]) ≠ 0 by simpa using (X_sub_C_ne_zero (1:ZMod 7)))).mp
  simpa only [mul_sub,mul_geom_sum,sub_sub_sub_cancel_right] using step

theorem periodic_sum_difference {A : (ZMod 7)[X]} (nz : A ≠ 0) (deg : A.natDegree ≤ 4)
    (unit : A.coeff 0 ≠ 0) (n : ℕ) :
    A ∣ (∑ i ∈ range n,X^i) - ∑ i ∈ range (n%957600), X^i := by
  have arith : ∀ e : ℕ, 0<e → e≤4 → 7^e-1 ∣ 136800 := by
    intro e pos bound
    interval_cases e <;> decide
  exact periodic_sum_difference_of_period arith nz deg unit n

#print axioms periodic_sum_difference
end CunninghamChain.JonesQuarticTest
