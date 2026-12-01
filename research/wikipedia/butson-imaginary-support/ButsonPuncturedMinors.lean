import ButsonCrossParity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Every doubly punctured minor of the binary phase matrix has determinant one. -/

set_option pp.fullNames true

open Finset Matrix
namespace ButsonHadamardMatrix.ImaginarySupport

/-- A linear combination of rows avoiding two specified indices cannot vanish on
all columns except the reference column and one discarded column. -/
theorem punctured_kernel {n b t : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (r s c d : Fin n) (sr : s≠r)
    (u : Fin t ↪ Fin n) (ur : ∀ a, u a≠r) (us : ∀ a, u a≠s)
    (x : Fin t → ZMod 2)
    (h : ∀ j, j≠c → j≠d → ∑ a, x a*crossMask M r c (u a) j=0) :
    ∀ a, x a=0 := by
  let g (j : Fin n) := ∑ a, x a*crossMask M r c (u a) j
  have off (j : Fin n) (hd : j≠d) : g j=0 := by
    by_cases eqn : j=c
    · subst j; simp [g,cross_col]
    · exact h j eqn hd
  have sg : ∑ j, g j=0 := by
    dsimp [g]
    rw [sum_comm]
    simp only [←mul_sum,even_cross hm hn,mul_zero,sum_const_zero]
  have gd : ∑ j, g j=g d := sum_eq_single d (fun j _ hj => off j hj) (by simp)
  have gz (j : Fin n) : g j=0 := by
    by_cases e : j=d
    · exact e ▸ gd.symm.trans sg
    · exact off j e
  have cmp (k : Fin n) (hk : k≠r) :
      ∑ a, x a*(if u a=k then (0:ZMod 2) else 1)=0 := by
    have z : ∑ j, g j*crossMask M r c k j=0 := by simp [gz]
    dsimp [g] at z
    simp_rw [sum_mul] at z
    rw [sum_comm] at z
    simpa only [mul_assoc,←mul_sum,cross_gram hm hn r c _ k (ur _) hk] using z
  have total : ∑ a, x a=0 := by simpa [us] using cmp s sr
  intro a
  have p := cmp (u a) (ur a)
  simp only [u.injective.eq_iff,mul_ite,mul_zero,mul_one] at p
  have rest : ∑ i ∈ univ.erase a, x i=0 := by
    calc
      _ = ∑ i ∈ univ.erase a, (if i=a then (0:ZMod 2) else x i) := by
        apply sum_congr rfl
        intro i hi
        rw [if_neg (ne_of_mem_erase hi)]
      _ = 0 := by simpa using (sum_erase_add univ (fun i => if i=a then (0:ZMod 2) else x i) (mem_univ a)).trans p
  have ident := sum_erase_add univ x (mem_univ a)
  rwa [rest,zero_add,total] at ident

/-- After any independent choices of two deleted rows and columns, every ordering
of the remaining square binary minor has odd determinant. -/
theorem punctured_determinant {n b t : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (r s c d : Fin n) (sr : s≠r)
    (u v : Fin t ↪ Fin n) (ur : ∀ a, u a≠r) (us : ∀ a, u a≠s)
    (cover : ∀ j, j≠c → j≠d → ∃ a, v a=j) :
    (Matrix.of (fun i j => crossMask M r c (u i) (v j))).det=1 := by
  let A := Matrix.of (fun i j => crossMask M r c (u i) (v j))
  have ind : LinearIndependent (ZMod 2) A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h
    apply punctured_kernel hm hn r s c d sr u ur us g
    intro j jc jd
    obtain ⟨a,rfl⟩ := cover j jc jd
    have e := congrFun h a
    simpa [A,Matrix.row,Finset.sum_apply] using e
  have unit := Matrix.linearIndependent_rows_iff_isUnit.mp ind
  have nz : A.det ≠ 0 := (unit.map Matrix.detMonoidHom).ne_zero
  change A.det=1
  have dich (z : ZMod 2) : z=0 ∨ z=1 := by revert z; decide
  exact (dich _).resolve_left nz

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.punctured_determinant
