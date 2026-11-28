import Green33RobustCyclicLift

/-! Least representatives and binary carries in the cyclic group of order twice the quotient. -/
open Green33RobustLifts
namespace Green33TwoSheetTrades
abbrev Upstairs (m : ℕ+) := ZMod (m*(2 : ℕ+)).val
abbrev proj (m : ℕ+) : Upstairs m →+ ZMod m := projection m 2
noncomputable abbrev sheets (m : ℕ+) : ZMod 2 ≃+ (proj m).ker := kernelEquiv m 2

def base {m : ℕ+} (a : ZMod m) : Upstairs m := a.val

theorem base_right (m : ℕ+) : Function.RightInverse (base (m:=m)) (proj m) := by
  intro a
  change (ZMod.castHom (show m.val ∣ (m*(2 : ℕ+)).val from dvd_mul_right _ _) (ZMod m)) (a.val : Upstairs m)=a
  rw [map_natCast,ZMod.natCast_zmod_val]

/-- The carry depends only on the two least quotient representatives. -/
def carry {m : ℕ+} (a b : ZMod m) : ZMod 2 := if a.val+b.val < m.val then 0 else 1

private theorem base_no_carry {m : ℕ+} (a b : ZMod m) :
    base a+base b=base (a+b) ↔ a.val+b.val < m.val := by
  have small : a.val+b.val<(m*(2 : ℕ+)).val := by
    change _ < m.val*2
    have ha := a.val_lt
    have hb := b.val_lt
    omega
  change (a.val : Upstairs m)+b.val=((a+b).val : Upstairs m) ↔ _
  rw [←Nat.cast_add]
  constructor
  · intro h
    have eq := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt small,ZMod.val_natCast_of_lt (by have := (a+b).val_lt; change _ < m.val*2; omega)] at eq
    exact eq ▸ (a+b).val_lt
  · intro lt
    rw [ZMod.val_add,Nat.mod_eq_of_lt lt]

noncomputable def pack {m : ℕ+} (a : ZMod m) (h : ZMod 2) : Upstairs m :=
  base a+(sheets m h : Upstairs m)

theorem pack_right {m : ℕ+} (a : ZMod m) (h : ZMod 2) : proj m (pack a h)=a := by
  rw [pack,map_add,base_right m a,AddMonoidHom.mem_ker.mp (sheets m h).property,add_zero]

theorem pack_injective {m : ℕ+} (a : ZMod m) : Function.Injective (pack a) := by
  intro x y e
  exact (sheets m).injective (Subtype.ext (add_left_cancel e))

theorem pack_surjective {m : ℕ+} (y : Upstairs m) :
    ∃ t : ZMod 2, pack (proj m y) t=y := by
  let z : (proj m).ker := ⟨y-base (proj m y),by rw [AddMonoidHom.mem_ker,map_sub,base_right m,sub_self]⟩
  exact ⟨(sheets m).symm z,by rw [pack,AddEquiv.apply_symm_apply]; change _+(y-_)=y; abel⟩

theorem base_sum {m : ℕ+} (a b : ZMod m) : base a+base b=pack (a+b) (carry a b) := by
  obtain ⟨t,ht⟩ := pack_surjective (base a+base b)
  rw [map_add,base_right m,base_right m] at ht
  have bits : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
  by_cases small : a.val+b.val < m.val
  · rw [carry,if_pos small,pack,map_zero,AddSubgroup.coe_zero,add_zero]
    exact (base_no_carry a b).mpr small
  · rw [carry,if_neg small]
    rcases bits t with rfl|rfl
    · simp only [pack,map_zero,AddSubgroup.coe_zero,add_zero] at ht
      exact False.elim (small ((base_no_carry a b).mp ht.symm))
    · exact ht.symm

theorem pack_sum {m : ℕ+} (a b : ZMod m) (u v : ZMod 2) :
    pack a u+pack b v=pack (a+b) (u+v+carry a b) := by
  have h := base_sum a b
  simp only [pack,map_add,AddSubgroup.coe_add] at h ⊢
  linear_combination (norm := abel) h
#print axioms base_right
#print axioms pack_sum
#print axioms pack_surjective
end Green33TwoSheetTrades
