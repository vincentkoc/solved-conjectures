import FormalConjectures.Arxiv.«1104.1579».CunninghamChain
import Mathlib

/-! A fixed terminal divisor and the single reduced class modulo each
odd sifting divisor for the second term of either Cunningham chain. -/
namespace CunninghamChain.LinearPrefix
open Finset

def next (first : Bool) (p : ℕ) := if first then 2*p+1 else 2*p-1
def five (first : Bool) : ZMod 5 := if first then 3 else 2

theorem canonical (first : Bool) (p : ℕ) :
    next first p=(if first then firstKindTerm p 1 else secondKindTerm p 1) ∧
    next first (next first p)=(if first then firstKindTerm p 2 else secondKindTerm p 2) := by
  cases first <;> exact ⟨rfl,rfl⟩

theorem terminal_five (first : Bool) {p : ℕ} (hp : 3≤p) (res : (p:ZMod 5)=five first) :
    ¬5∣next first p ∧ 5∣next first (next first p) ∧ ¬(next first (next first p)).Prime := by
  have pe : p%5=(if first then 3 else 2) := by
    cases first
    · simpa [five,ZMod.val_natCast,show (2:ZMod 5).val=2 by decide] using congrArg ZMod.val res
    · simpa [five,ZMod.val_natCast,show (3:ZMod 5).val=3 by decide] using congrArg ZMod.val res
  have stop : 5∣next first (next first p) := by cases first <;> simp [next] at * <;> omega
  have gt : 5<next first (next first p) := by cases first <;> simp [next] <;> omega
  refine ⟨?_,stop,fun pr => ?_⟩
  · cases first <;> simp [next] at * <;> omega
  · rcases (Nat.dvd_prime pr).mp stop with h|h <;> omega

private def inverseTwo (d : ℕ) (odd : Nat.Coprime 2 d) : (ZMod d)ˣ := (ZMod.unitOfCoprime 2 odd)⁻¹

def root (first : Bool) (d : ℕ) (odd : Nat.Coprime 2 d) : ZMod d :=
  if first then -((inverseTwo d odd : (ZMod d)ˣ):ZMod d) else ((inverseTwo d odd : (ZMod d)ˣ):ZMod d)

theorem root_iff (first : Bool) {p d : ℕ} (hp : 0<p) (odd : Nat.Coprime 2 d) :
    d∣next first p ↔ (p:ZMod d)=root first d odd := by
  have id : (2:ZMod d)*((inverseTwo d odd : (ZMod d)ˣ):ZMod d)=1 := by
    simp [inverseTwo]
  have can : IsUnit (2:ZMod d) := by simpa using (ZMod.unitOfCoprime 2 odd).isUnit
  rw [←ZMod.natCast_eq_zero_iff]
  cases first
  · simp only [next,root,Bool.false_eq_true,if_false,Nat.cast_sub (by omega : 1≤2*p),Nat.cast_mul,Nat.cast_two,Nat.cast_one]
    rw [sub_eq_zero,←id]
    exact can.mul_right_inj
  · simp only [next,root,if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one]
    constructor
    · intro h
      apply can.mul_right_inj.mp
      linear_combination h+id
    · intro h
      rw [h];linear_combination -id

def combined (first : Bool) (d : ℕ) (odd : Nat.Coprime 2 d) (fiveFree : Nat.Coprime 5 d) : ZMod (5*d) :=
  (ZMod.chineseRemainder fiveFree).symm (five first,root first d odd)

theorem combined_unit (first : Bool) (d : ℕ) (odd : Nat.Coprime 2 d) (fiveFree : Nat.Coprime 5 d) :
    IsUnit (combined first d odd fiveFree) := by
  have h5 : IsUnit (five first) := by cases first <;> decide
  have hroot : IsUnit (root first d odd) := by
    cases first <;> simp [root,Units.isUnit]
  exact (Prod.isUnit_iff.mpr ⟨h5,hroot⟩).map (ZMod.chineseRemainder fiveFree).symm.toMonoidHom

theorem combined_iff (first : Bool) {p d : ℕ} (hp : 0<p) (odd : Nat.Coprime 2 d)
    (fiveFree : Nat.Coprime 5 d) :
    (p:ZMod (5*d))=combined first d odd fiveFree ↔ (p:ZMod 5)=five first ∧ d∣next first p := by
  rw [root_iff _ hp odd,combined,RingEquiv.eq_symm_apply]
  simp [Prod.ext_iff]

#print axioms terminal_five
#print axioms combined_iff
end CunninghamChain.LinearPrefix
