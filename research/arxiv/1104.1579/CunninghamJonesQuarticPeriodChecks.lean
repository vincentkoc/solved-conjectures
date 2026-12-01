import CunninghamJonesQuarticHornerSieve
import CunninghamJonesUniversalQuadraticTest

/-! Jones constants occupy three nonzero classes modulo seven. -/
namespace CunninghamChain.JonesQuarticTest
open Polynomial Finset JonesDegreeTests
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def excluded (s : Four (ZMod 7)) : Bool :=
  decide (s ≠ (-1,0,0,0) ∧ s ≠ (-2,0,0,0) ∧ s ≠ (-6,0,0,0))

def clearAt (n : ℕ) : Prop :=
  ∀ a b c d : ZMod 7, a ≠ 0 → excluded (remainderState a b c d n) = true

theorem parameter_seven {t : ℕ} (odd : Odd t) :
    (jonesConstant t : ZMod 7)=1 ∨ (jonesConstant t : ZMod 7)=2 ∨ (jonesConstant t : ZMod 7)=6 := by
  have rel := congrArg (fun z : ℕ => (z:ZMod 7)) (parameter_relation odd)
  push_cast at rel
  have exp : (2:ZMod 7)^t = (2:ZMod 7)^(t%3) := by
    conv_lhs => rw [← Nat.mod_add_div t 3,pow_add,pow_mul,show (2:ZMod 7)^3=1 by decide,one_pow,mul_one]
  rw [exp] at rel
  have all : ∀ m : ZMod 7, ∀ r : Fin 3, 3*m=2*(2^(r:ℕ)+1) → m=1 ∨ m=2 ∨ m=6 := by decide
  exact all _ ⟨t%3,Nat.mod_lt _ (by decide)⟩ rel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem degree_twelve_clear : clearAt 12 := by
  unfold clearAt
  decide +kernel

theorem incompatible {t : ℕ} (odd : Odd t) {s : Four (ZMod 7)} (ok : excluded s = true) :
    s ≠ (-(jonesConstant t:ZMod 7),0,0,0) := by
  have h := of_decide_eq_true ok
  rcases parameter_seven odd with e|e|e
  · rw [e]; exact h.1
  · rw [e]; exact h.2.1
  · rw [e]; exact h.2.2
#print axioms degree_twelve_clear
end CunninghamChain.JonesQuarticTest
