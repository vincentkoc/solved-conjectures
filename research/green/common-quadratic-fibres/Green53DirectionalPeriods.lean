import Green53CommonShiftSteps

/-! # Period spaces of nonzero directional derivatives -/

open scoped Pointwise

open Green53PolynomialColours
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U]

def periods (f : U → F) : Submodule F U where
  carrier := {a | ∀ x, f (x+a)=f x}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb x; rw [← add_assoc,hb,ha]
  smul_mem' := by
    intro c a ha
    rcases (show ∀ z : F, z=0 ∨ z=1 from by decide) c with rfl | rfl <;> simp [ha]

theorem mem_periods_iff (f : U → F) (a : U) : a ∈ periods f ↔ ¬changes f a := by
  change (∀ x, f (x+a)=f x) ↔ ¬∃ x, f (x+a)≠f x
  push_neg
  rfl

theorem derivative_period_growth (f : U → F) {a : U} (active : changes f a) :
    periods f < periods (step f a) := by
  classical
  have le : periods f ≤ periods (step f a) := by
    intro b hb x
    change ∀ x, f (x+b) = f x at hb
    simp only [step,if_pos active,fwdDiff]
    rw [add_right_comm x b a,hb,hb]
  apply lt_of_le_of_ne le
  intro e
  have mem : a ∈ periods (step f a) := by
    intro x
    simp only [step,if_pos active,fwdDiff,add_assoc,ZModModule.add_self,add_zero]
    rw [ZModModule.sub_eq_add,ZModModule.sub_eq_add,add_comm]
  exact (mem_periods_iff f a).mp (e ▸ mem) active

variable [Fintype U]

noncomputable def effective_degree (f : U → F) (d : ℕ) :=
  min d (Module.finrank F (U ⧸ periods f))

theorem active_degree_decreases {f : U → F} {d : ℕ} (deg : Degree d f) {a : U}
    (active : changes f a) :
    effective_degree (step f a) (budget f d a) < effective_degree f d := by
  have rk := Submodule.finrank_lt_finrank_of_lt (derivative_period_growth f active)
  have old := (periods f).finrank_quotient_add_finrank
  have new_ := (periods (step f a)).finrank_quotient_add_finrank
  have dp : 0 < d := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    obtain ⟨x,hx⟩ := active
    exact hx ((deg (x+a)).trans (deg x).symm)
  simp only [effective_degree,budget,if_pos active]
  omega

noncomputable def period_weight (f : U → F) (d : ℕ) := 2^(effective_degree f d)-1

theorem period_weight_drop {f : U → F} {d : ℕ} (deg : Degree d f) {a : U}
    (active : changes f a) :
    2*period_weight (step f a) (budget f d a)+1 ≤ period_weight f d := by
  have rank := active_degree_decreases deg active
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt rank)
  rw [pow_succ] at pow
  have pos := Nat.two_pow_pos (effective_degree (step f a) (budget f d a))
  unfold period_weight
  omega

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.periods
#print axioms Green53CommonShiftSpace.mem_periods_iff
#print axioms Green53CommonShiftSpace.derivative_period_growth
#print axioms Green53CommonShiftSpace.effective_degree
#print axioms Green53CommonShiftSpace.active_degree_decreases
#print axioms Green53CommonShiftSpace.period_weight
#print axioms Green53CommonShiftSpace.period_weight_drop
