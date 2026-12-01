import Green100GraphDifferenceEnergy
import Green100ShiftAdditivityTests

/-! For an affine enumeration of a cyclic group the coefficient in the
energy versus additive-test inequality is attained. Translation by a
nonzero element fails every additive test. -/

open Finset Green100DifferenceLabels Green100GraphDifferenceEnergy
  Green100CyclicTranslationDefects Green100ShiftAdditivityTests

namespace Green100ShiftTestSharpness

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem affine_label (a : ZMod n) (h x : ZMod n) :
    label (Equiv.addRight a) h x=h-a := by
  simp only [label,Equiv.coe_addRight,Equiv.addRight_symm]
  abel

theorem affine_energy (a : ZMod n) :
    (graph (Equiv.addRight a)).addEnergy (graph (Equiv.addRight a))=n^3 := by
  rw [energy]
  have count (h y : ZMod n) : (fibre (label (Equiv.addRight a) h) y).card =
      if h-a=y then n else 0 := by
    by_cases eq : h-a=y <;> simp [fibre,affine_label,eq]
  simp only [count,ite_pow,zero_pow (by decide : (2:ℕ)≠0),sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  change n*n^2=n^3
  ring

theorem all_fail (hn : 1 < n) (a : ZMod n) :
    (failures (shift (Equiv.addRight a))).card=n^2 := by
  have nz : (1:ZMod n)≠0 := by
    intro eq
    have := congrArg ZMod.val eq
    simp [ZMod.val_one'' (by omega : n≠1)] at this
  have sh (y : ZMod n) : shift (Equiv.addRight a) y = y+1 := by
    simp only [shift,Equiv.addRight_symm,Equiv.coe_addRight]
    abel
  have never (u v : ZMod n) : shift (Equiv.addRight a) (u+v) ≠
      shift (Equiv.addRight a) u+shift (Equiv.addRight a) v := by
    simp only [sh]
    intro h
    apply nz
    linear_combination -h
  simp [failures,never,Fintype.card_prod,pow_two]

end Green100ShiftTestSharpness
