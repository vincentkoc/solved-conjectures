import Green33TernaryBasisGap
import Green33ProperTriplingPeak
import Green33ArbitraryTorsionEnergy
import Green33VariablePeakTradeoff

/-! The cubic deficit scale applies to all ordinary abelian bases
in the singular size class if doubling has bounded fibers. No bound on
tripling fibers is needed. -/
namespace Green33TernaryDeficit
open Finset Green33ReflectionRigidity Green33DilatedProfile
open scoped Classical Pointwise

theorem reflected_singular_bound {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (T:ℕ) (two:∀ t:G,(univ.filter (fun y:G=>y+y=t)).card≤T)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (size:D.card%3=1) :
    D.card≤10000*(T+1)*(H+6)^3 ∨ D.card≤16000*(T+1)^2*(H+6)^2 := by
  let d:=H+6
  let t:=T+1
  have tpos:1≤t:=by dsimp [t];omega
  have dpos:1≤d:=by dsimp [d];omega
  by_cases big:256*t^2*d≤D.card
  · by_cases ternary:∀ x:G,x+x+x=0
    · have onto:Function.Surjective (fun x:G=>x+x):=by
        intro x
        exact ⟨-x,by simpa only [neg_neg] using eq_neg_of_add_eq_zero_left (ternary (-x))⟩
      obtain ⟨A,card,st,af⟩:=Green33FifthDeficit.centered_translate D c stable full onto
      have small:=reflected_ternary_gap A st af ternary H (card ▸ bd)
      right
      rw [card] at small
      exact small.le.trans (Nat.mul_le_mul_right _ (by nlinarith only [Nat.mul_le_mul_left t tpos,tpos] : 100≤16000*t^2))
    · push Not at ternary
      obtain ⟨u,nonzero⟩:=ternary
      have ts:t≤t^2:=by nlinarith only [Nat.mul_le_mul_left t tpos]
      have chain:64*t*d≤D.card:=(Nat.mul_le_mul_right d (by omega:64*t≤256*t^2)).trans big
      let k:ℝ:=D.card
      let a (z:G):=|(dilated D z:ℝ)-2|
      obtain ⟨mass,energy,pairs⟩:=torsion_energy T two D c stable full H bd size
      have positive:0<k:=by
        have h:1≤D.card:=by omega
        dsimp only [k];exact_mod_cast h
      have result:=variable_peak_tradeoff a k d t positive (by exact_mod_cast dpos) (by exact_mod_cast tpos)
        (by dsimp only [k];exact_mod_cast big) (fun _=>abs_nonneg _)
        (by simpa only [a,k,d,Nat.cast_add,Nat.cast_ofNat,mul_assoc] using mass)
        (by simpa only [a,k,d,t,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using energy)
        (by simpa only [a,k,d,t,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using pairs)
        (fun z=>by simpa only [a,k,t,Nat.cast_add,Nat.cast_one] using proper_peak_gap u nonzero T two D c z stable full H bd chain)
      dsimp only [k] at result
      change D.card≤10000*t*d^3 ∨ D.card≤16000*t^2*d^2
      exact_mod_cast result
  · right
    have ds:d≤d^2:=by nlinarith only [Nat.mul_le_mul_left d dpos]
    change D.card≤16000*t^2*d^2
    exact (not_le.mp big).le.trans (Nat.mul_le_mul (by omega:256*t^2≤16000*t^2) ds)

#print axioms reflected_singular_bound
end Green33TernaryDeficit
