import Green72HyperbolaSecants
import Green72DiagonalFibres

/-! Integral lifts, reduction modulo the prime, and propagation of a linear form along a line. -/
namespace Green72ThreeCornerLift
open Green72CentralWindow Green72DiagonalFibres

def aligned (A B C : ℤ × ℤ) :=
  (B.1-A.1)*(C.2-A.2) = (B.2-A.2)*(C.1-A.1)

theorem propagate {A B C : ℤ × ℤ} (ab : A≠B) (line : aligned A B C)
    (l m : ℤ) (same : l*A.1+m*A.2=l*B.1+m*B.2) :
    l*A.1+m*A.2=l*C.1+m*C.2 := by
  unfold aligned at line
  let d := l*A.1+m*A.2-(l*C.1+m*C.2)
  have u : (B.1-A.1)*d=0 := by dsimp [d];linear_combination (C.1-A.1)*same-m*line
  have v : (B.2-A.2)*d=0 := by dsimp [d];linear_combination (C.2-A.2)*same+l*line
  by_cases x : B.1=A.1
  · have y : B.2≠A.2 := fun h => ab (Prod.ext x.symm h.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr y))
  · exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr x))

variable {p : ℕ} [Fact p.Prime]

def point (h : ℤ) (a b : ZMod p) (i : Fin 3) :=
  corner p h a.val b.val i

theorem residue (h : ℤ) (a b : ZMod p) (i : Fin 3) :
    ((point h a b i).1 : ZMod p)=a ∧ ((point h a b i).2 : ZMod p)=b := by
  simpa [point] using residues p h a.val b.val i

theorem val_bounds {a : ZMod p} (ha : a≠0) :
    0<(a.val:ℤ) ∧ (a.val:ℤ)<p := by
  exact ⟨by exact_mod_cast ZMod.val_pos.mpr ha,by exact_mod_cast a.val_lt⟩

theorem neg_coord {a : ZMod p} (ha : a≠0) :
    ((-a).val:ℤ)=(p:ℤ)-a.val := by
  rw [ZMod.neg_val,if_neg ha,Nat.cast_sub (Nat.le_of_lt a.val_lt)]

theorem eq_components {h : ℤ} {a b u v : ZMod p} {i j : Fin 3}
    (same : point h a b i=point h u v j) : a=u ∧ b=v ∧ i=j := by
  have ha := (residue h a b i).1
  have hb := (residue h a b i).2
  rw [same,(residue h u v j).1] at ha
  rw [same,(residue h u v j).2] at hb
  subst u
  subst v
  exact ⟨rfl,rfl,injective (by exact_mod_cast (Fact.out : p.Prime).pos) same⟩

#print axioms Green72ThreeCornerLift.aligned
#print axioms Green72ThreeCornerLift.propagate
#print axioms Green72ThreeCornerLift.point
#print axioms Green72ThreeCornerLift.residue
#print axioms Green72ThreeCornerLift.val_bounds
#print axioms Green72ThreeCornerLift.neg_coord
#print axioms Green72ThreeCornerLift.eq_components
end Green72ThreeCornerLift
