import Mathlib

/-! Quadratic certificates for the fifth-power residue patterns. Each
row is checked on all eight bit patterns and on every nonnegative count. -/
namespace Green33CrossDilation

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  l : ℤ
  ends : ℤ
  middle : ℤ
  far : ℤ
  near : ℤ
deriving DecidableEq

/-- The row is indexed by the parity of k and the residue of k modulo fifteen. -/
def row : ℕ → ℕ → Row
  | 0, 0 => ⟨4, -2, 8, 0, 12, -16, -22, 4⟩
  | 0, 2 => ⟨8, 0, 0, 0, -6, 0, 6, 0⟩
  | 0, 3 => ⟨0, -2, 0, -92, 92, 94, -62, -54⟩
  | 0, 5 => ⟨0, -6, 0, 2, 54, 16, -78, -64⟩
  | 0, 6 => ⟨0, 2, 2, 8, -8, 16, 24, -16⟩
  | 0, 8 => ⟨8, 2, -2, -8, 8, 4, -26, -4⟩
  | 0, 12 => ⟨0, 0, 0, 18, -16, 0, 46, 0⟩
  | 0, 14 => ⟨10, -2, 0, 0, -6, -12, 8, 12⟩
  | 1, 0 => ⟨0, 0, 0, -20, 38, 22, -54, -8⟩
  | 1, 2 => ⟨8, 2, -2, -8, 8, 4, -26, -4⟩
  | 1, 3 => ⟨0, 0, 0, -82, 84, 84, -54, -54⟩
  | 1, 5 => ⟨0, 0, 4, 32, -24, -32, -14, 30⟩
  | 1, 8 => ⟨0, 0, 0, 2, 30, 30, -54, -54⟩
  | 1, 9 => ⟨4, -2, 8, 0, 12, -16, -22, 4⟩
  | 1, 11 => ⟨0, 10, 0, 8, -8, 0, -34, 0⟩
  | 1, 12 => ⟨0, -2, 0, -92, 92, 94, -62, -54⟩
  | 1, 14 => ⟨0, -6, 0, 2, 54, 16, -78, -64⟩
  | _, _ => ⟨0,0,0,0,0,0,0,0⟩

def eligible (e k:ℕ):Bool:=
  decide (2*k%3≤1 ∧ ((e=0 ∧ k≠9 ∧ k≠11) ∨ (e=1 ∧ k≠6)))

def tilt (w:Row) (x y z:ℕ):ℤ:=w.a+w.b*(x+z)+w.c*y
def floorValue (w:Row) (x y z:ℕ):ℤ:=w.l+w.ends*(x+z)+w.middle*y+w.far*x*z+w.near*(x*y+y*z)
def residue (e k x y z:ℕ):ℕ:=
  let r:=2*k%3
  (2*k*(k^2+e+3)+(4+3*(k+e))*(r+3*y)+(r+3*x)+(r+3*z))%5

/-- Nine times the gap between the certificate's predicted lower
bound and its maximum possible mean. -/
def margin (w:Row) (r:ℕ):ℤ:=
  let m:=2-(r:ℤ)
  9*w.l+3*m*(2*w.ends+w.middle)+m^2*(w.far+2*w.near)-108+
    18*w.a+6*m*(2*w.b+w.c)

set_option maxRecDepth 12000 in
private theorem small_values :
    ∀ (e:Fin 2) (k:Fin 15) (x y z:Fin 2) (n:Fin 32), eligible e k=true →
      n.val%5=residue e k x y z →
      floorValue (row e k) x y z ≤ 2*(n.val:ℤ)^2-tilt (row e k) x y z*n.val := by decide

private theorem weights :
    ∀ (e:Fin 2) (k:Fin 15) (x y z:Fin 2),
      tilt (row e k) x y z≤30 ∧ floorValue (row e k) x y z≤512 := by decide

theorem positive_margin :
    ∀ (e:Fin 2) (k:Fin 15), eligible e k=true → 2 ≤ margin (row e k) (2*k.val%3) := by decide

theorem certified_cost (e:Fin 2) (k:Fin 15) (x y z:Fin 2) (n:ℕ) (use:eligible e k=true) :
    floorValue (row e k) x y z≤2*(n:ℤ)^2-tilt (row e k) x y z*n+
      (if n%5=residue e k x y z then 0 else 2048) := by
  obtain ⟨hc,hl⟩:=weights e k x y z
  have nn:0≤(n:ℤ):=by positivity
  have mult:=mul_le_mul_of_nonneg_right hc nn
  by_cases small:n<32
  · by_cases ok:n%5=residue e k x y z
    · rw [if_pos ok,add_zero];exact small_values e k x y z ⟨n,small⟩ use ok
    · rw [if_neg ok];nlinarith only [mult,hl,sq_nonneg (n:ℤ),show (n:ℤ)≤31 by omega]
  · have h:32≤(n:ℤ):=by omega
    have sq:=mul_nonneg (sub_nonneg.mpr h) (show 0≤(n:ℤ)+32 by omega)
    split_ifs <;> nlinarith only [mult,hl,sq,h,mul_nonneg nn (sub_nonneg.mpr h)]

#print axioms positive_margin
#print axioms certified_cost
end Green33CrossDilation
