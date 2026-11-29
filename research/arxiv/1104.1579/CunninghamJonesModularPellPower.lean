import CunninghamJonesDyadicPellRank
import Mathlib.Data.ZMod.Basic

/-! Binary evaluation of the Pell coordinates modulo a fixed modulus. -/
namespace CunninghamChain.JonesPellGap

def binaryPair (M : ℕ) (n : ℕ) : ZMod M × ZMod M :=
  if n=0 then (1,0) else
    let p := binaryPair M (n/2)
    let x := p.1*p.1+3*p.2*p.2
    let y := 2*p.1*p.2
    if n%2=0 then (x,y) else (2*x+3*y,x+2*y)
termination_by n

private theorem doubled (m : ℕ) :
    xx (m+m)=xx m*xx m+3*yy m*yy m ∧ yy (m+m)=2*xx m*yy m := by
  constructor
  · exact Pell.xn_add _ _ _
  · change Pell.yn _ (m+m)=_
    rw [Pell.yn_add];change xx m*yy m+yy m*xx m=_;ring

theorem binaryPair_spec (M n : ℕ) : binaryPair M n=((xx n:ZMod M),(yy n:ZMod M)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n=0
    · subst n;rw [binaryPair];simp [xx,yy]
    let k := n/2
    have sm : n/2 < n := by omega
    rw [binaryPair,if_neg zero,ih _ sm]
    obtain ⟨dx,dy⟩ := doubled k
    split_ifs with even
    · have eq : n=k+k := by dsimp [k];omega
      rw (config:={occs:=.pos [1]}) [show xx n=xx (k+k) by rw [←eq],show yy n=yy (k+k) by rw [←eq],dx,dy]
      push_cast
      rfl
    · have eq : n=k+k+1 := by dsimp [k];omega
      have sx : xx n=2*xx (k+k)+3*yy (k+k) := by rw [eq,xx,Pell.xn_succ];change xx _*2+3*yy _=_;ring
      have sy : yy n=xx (k+k)+2*yy (k+k) := by rw [eq,yy,Pell.yn_succ];change xx _+yy _*2=_;ring
      rw [sx,sy,dx,dy]
      push_cast;rfl

#print axioms binaryPair_spec
end CunninghamChain.JonesPellGap
