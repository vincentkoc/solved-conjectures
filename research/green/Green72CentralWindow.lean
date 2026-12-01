import Mathlib

/-! Three lifts of a residue pair in the Hall–Jackson–Sudbery–Wild window. -/
namespace Green72CentralWindow

def farX (p h a : ℤ) := if a≤h then a+p else a-p

def farY (p h b : ℤ) := if b≤h then b else b+p

def nearY (p h b : ℤ) := if b≤h then b+p else b

def corner (p h a b : ℤ) (i : Fin 3) : ℤ × ℤ :=
  if i=0 then (farX p h a,farY p h b)
  else if i=1 then (a,farY p h b)
  else (farX p h a,nearY p h b)

theorem bounds {p h a b : ℤ} (hp : p=2*h+1)
    (ha : 0<a ∧ a<p) (hb : 0<b ∧ b<p) (i : Fin 3) :
    let z := corner p h a b i
    0≤z.1+h ∧ z.1+h<2*p ∧ 0≤z.2 ∧ z.2<2*p := by
  fin_cases i <;> simp [corner,farX,farY,nearY] <;> split_ifs <;> omega

theorem residues (p : ℕ) (h a b : ℤ) (i : Fin 3) :
    ((corner p h a b i).1 : ZMod p) = (a : ZMod p) ∧
    ((corner p h a b i).2 : ZMod p) = (b : ZMod p) := by
  fin_cases i <;> simp only [corner] <;> norm_num [farX,farY,nearY]

theorem injective {p h a b : ℤ} (hp : 0<p) :
    Function.Injective (corner p h a b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [corner,farX,farY,nearY] <;> split_ifs <;> omega

theorem axis_or_diagonal {p h a b : ℤ} (i j : Fin 3) :
    let x := corner p h a b i
    let y := corner p h a b j
    x.1=y.1 ∨ x.2=y.2 ∨ x.2-x.1=y.2-y.1 ∨ x.2+x.1=y.2+y.1 := by
  fin_cases i <;> fin_cases j <;> simp [corner,farX,farY,nearY] <;> split_ifs <;> omega

#print axioms Green72CentralWindow.farX
#print axioms Green72CentralWindow.farY
#print axioms Green72CentralWindow.nearY
#print axioms Green72CentralWindow.corner
#print axioms Green72CentralWindow.bounds
#print axioms Green72CentralWindow.residues
#print axioms Green72CentralWindow.injective
#print axioms Green72CentralWindow.axis_or_diagonal
end Green72CentralWindow
