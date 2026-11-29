import Green33PeriodicCovers
import Green33PrimeDensitySieve
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Periodic covers for integral solutions of a fixed inhomogeneous square equation. -/
namespace Green33PeriodicDeficit
open Finset Green33OrderSieve
open scoped Classical
theorem quadratic_periodic (u e:ℤ) (non:u≠0) :
    PeriodicNull (fun k=>∃ z:ℤ,z^2=(k:ℤ)*u^2+e) := by
  intro ε ep
  obtain ⟨S,ok,bound⟩:=sparse_period_above (M:=4) 3 u.natAbs (by decide) (show 0 < ε/2 by positivity)
  let bad (k:ℕ):Prop:=∃ z:ℤ,z^2=(k:ℤ)*u^2+e
  have each (p:ℕ) (hp:p∈S):∃ j:ℕ,∀ k,bad k → (k:ZMod p)≠ -(j:ℕ) := by
    obtain ⟨prime,red,large⟩:=ok p hp
    haveI:Fact p.Prime:=⟨prime⟩
    have un:(u:ZMod p)≠0 := by
      intro eq
      have dv:=Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp eq)
      exact (not_le_of_gt large) (Nat.le_of_dvd (Int.natAbs_pos.mpr non) dv)
    let x:ZMod p:=(e+1)/(u:ZMod p)^2
    refine ⟨x.val,?_⟩
    intro k hk eq
    rw [ZMod.natCast_zmod_val] at eq
    obtain ⟨z,quad⟩:=hk
    have q:(z:ZMod p)^2=(k:ZMod p)*(u:ZMod p)^2+e := by exact_mod_cast congrArg (Int.cast : ℤ→ZMod p) quad
    rw [eq] at q
    have minus:(z:ZMod p)^2= -1 := by
      rw [q];dsimp [x];field_simp;ring
    exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨(z:ZMod p),by rw [←minus];ring⟩ (show p%4=3 from red)
  choose v hv using each
  let shiftValue (p:ℕ):ℕ:=if hp:p∈S then v p hp else 0
  obtain ⟨b,cert⟩:=coprime_shift S (fun p hp=>(ok p hp).1) shiftValue bad (by
    intro k hk p hp;simpa [shiftValue,hp] using hv p hp k hk)
  have pos:0 < period S:=prod_pos (fun p hp=>(ok p hp).1.pos)
  obtain ⟨B,size,inside⟩:=reduced_cover bad (period S) b pos cert
  refine ⟨period S,pos,B,?_,inside⟩
  have a:(B.card:ℝ) ≤ 2*(period S).totient:=by exact_mod_cast size
  linarith
#print axioms quadratic_periodic
end Green33PeriodicDeficit
