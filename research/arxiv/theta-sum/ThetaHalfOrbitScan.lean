import ThetaHalfOrbitThirtyTwo

/-! Integer recurrence for the residue modulo 32, with its one-pass sum invariant. -/
namespace Arxiv.«2501.03234».ThetaHalfOrbitScan
open Finset ThetaDiagonal ThetaHalfOrbitSigns ThetaHalfOrbitTerms ThetaHalfOrbitThirtyTwo
def evenBit (x : ℕ) : ℤ := if x%2=1 then 0 else 1

structure State where
  power : ℕ
  evenCount : ℤ
  indexSum : ℤ
  squareCount : ℤ
  deriving DecidableEq, Repr

def scan (p a : ℕ) : ℕ → State
  | 0 => ⟨1,0,0,0⟩
  | n+1 =>
    let s := scan p a n
    let f := evenBit s.power
    ⟨s.power*a%p,s.evenCount+f,s.indexSum+(n:ℤ)*f,s.squareCount+f*evenBit (s.power*s.power%p)⟩

def output (p a m : ℕ) : ℤ :=
  let s := scan p a m
  2*m+8*(s.indexSum+s.evenCount*(s.evenCount+1)-2*s.squareCount)-4*m*s.evenCount

variable {p m : ℕ} [Fact p.Prime] [NeZero m]

theorem invariant (g : U p) (n : ℕ) :
    scan p (rep g) n=⟨rep (g^n),∑ i∈range n,bit (g^i),
        ∑ i∈range n,(i:ℤ)*bit (g^i),∑ i∈range n,bit (g^i)*bit ((g^i)^2)⟩ := by
  have h1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  induction n with
  | zero => simp [scan,rep,h1]
  | succ n ih =>
    simp only [scan,ih,sum_range_succ,pow_succ g n]
    have mul_rep (x y : U p) : rep (x*y)=rep x*rep y%p := ZMod.val_mul _ _
    have sqbit : evenBit (rep (g^n)*rep (g^n)%p)=bit ((g^n)^2) := by
      rw [←mul_rep,←pow_two];rfl
    rw [sqbit,mul_rep]
    rfl

private theorem indices (f : ℕ → ℤ) : (∑ i : ZMod m,f i.val)=∑ n∈range m,f n := by
  exact sum_nbij' ZMod.val (fun n : ℕ => (n : ZMod m)) (fun a _ => mem_range.mpr (ZMod.val_lt a))
    (fun _ _ => mem_univ _) (fun a _ => ZMod.natCast_zmod_val a)
    (fun n hn => by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]) (fun _ _ => rfl)

theorem original {g : U p} (hg : orderOf g=2*m) (hp : p=2*m+1) :
    S p ≡ output p (rep g) m [ZMOD 32] := by
  have h := ThetaHalfOrbitThirtyTwo.original hg hp
  unfold output
  rw [invariant g m]
  simpa only [residue,moment,count,bits,overlap,indices (m:=m) (fun n => bit (g^n)),
    indices (m:=m) (fun n => (n:ℤ)*bit (g^n)),
    indices (m:=m) (fun n => bit (g^n)*bit ((g^n)^2))] using h

#print axioms invariant
#print axioms original
end Arxiv.«2501.03234».ThetaHalfOrbitScan
