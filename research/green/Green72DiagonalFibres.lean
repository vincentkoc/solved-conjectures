import Green72CentralWindow

/-! A doubled diagonal through one hyperbola residue class misses its reflected partner. -/
namespace Green72DiagonalFibres
open Green72CentralWindow

def rising (z : ℤ × ℤ) := z.2-z.1

def falling (z : ℤ × ℤ) := z.2+z.1

theorem rising_separate {p h a b : ℤ} (hp : p=2*h+1)
    (pos : 0<p) {i j : Fin 3} (ij : i≠j)
    (same : rising (corner p h a b i) = rising (corner p h a b j)) (k : Fin 3) :
    rising (corner p h a b i) ≠ rising (corner p h (p-b) (p-a) k) := by
  have ca : (p-a≤h) ↔ ¬a≤h := by omega
  have cb : (p-b≤h) ↔ ¬b≤h := by omega
  clear hp
  by_cases al : a≤h <;> by_cases bl : b≤h <;>
    fin_cases i <;> fin_cases j <;> simp at ij <;>
    fin_cases k <;> simp [rising,corner,farX,farY,nearY,al,bl,ca,cb] at same ⊢ <;> omega

theorem falling_separate {p h a b : ℤ} (pos : 0<p) {i j : Fin 3} (ij : i≠j)
    (same : falling (corner p h a b i) = falling (corner p h a b j)) (k : Fin 3) :
    falling (corner p h a b i) ≠ falling (corner p h b a k) := by
  by_cases al : a≤h <;> by_cases bl : b≤h <;>
    fin_cases i <;> fin_cases j <;> simp at ij <;>
    fin_cases k <;> simp [falling,corner,farX,farY,nearY,al,bl] at same ⊢ <;> omega

theorem three_corners {p h a b : ℤ} (hp : 0<p) {i j k : Fin 3}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let P := corner p h a b i
    let Q := corner p h a b j
    let R := corner p h a b k
    (Q.1-P.1)*(R.2-P.2) ≠ (Q.2-P.2)*(R.1-P.1) := by
  by_cases al : a≤h <;> by_cases bl : b≤h <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [corner,farX,farY,nearY,al,bl] at ij ik jk ⊢ <;> ring_nf <;> nlinarith [sq_pos_of_pos hp]

#print axioms Green72DiagonalFibres.rising
#print axioms Green72DiagonalFibres.falling
#print axioms Green72DiagonalFibres.rising_separate
#print axioms Green72DiagonalFibres.falling_separate
#print axioms Green72DiagonalFibres.three_corners
end Green72DiagonalFibres
