import ThetaHalfOrbitScan

/-! Tail-recursive evaluation of the half-orbit residue with four integer registers. -/
namespace Arxiv.«2501.03234».ThetaThirtyTwoLinearScan
open ThetaDiagonal ThetaHalfOrbitScan

def step (p a n : ℕ) (s : State) : State :=
  let f := evenBit s.power
  ⟨s.power*a%p,s.evenCount+f,s.indexSum+(n:ℤ)*f,s.squareCount+f*evenBit (s.power*s.power%p)⟩

def walk (p a : ℕ) : ℕ → ℕ → State → State
  | 0,_,s => s
  | left+1,n,s => walk p a left (n+1) (step p a n s)

theorem finish (p a n k : ℕ) : walk p a k n (scan p a n)=scan p a (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change walk p a k (n+1) (scan p a (n+1))=_
    rw [ih,show n+1+k=n+(k+1) by omega]

def output (p a m : ℕ) : ℤ :=
  let s := walk p a m 0 ⟨1,0,0,0⟩
  2*m+8*(s.indexSum+s.evenCount*(s.evenCount+1)-2*s.squareCount)-4*m*s.evenCount

theorem eval_eq (p a m : ℕ) : output p a m=ThetaHalfOrbitScan.output p a m := by
  unfold output ThetaHalfOrbitScan.output
  have h := finish p a 0 m
  simpa only [scan,Nat.zero_add] using congrArg
    (fun s : State => 2*(m:ℤ)+8*(s.indexSum+s.evenCount*(s.evenCount+1)-2*s.squareCount)-4*m*s.evenCount) h

theorem original {p m : ℕ} [Fact p.Prime] [NeZero m] {g : U p} (hg : orderOf g=2*m) (hp : p=2*m+1) :
    S p ≡ output p (rep g) m [ZMOD 32] := by
  rw [eval_eq]
  exact ThetaHalfOrbitScan.original hg hp

#print axioms original
end Arxiv.«2501.03234».ThetaThirtyTwoLinearScan
