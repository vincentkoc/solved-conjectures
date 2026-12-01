import CunninghamJonesFourthCyclicWitness
import CunninghamJonesAffineOrbitMarks

/-! Retaining every coefficient of a reflected polynomial witness in the
cyclic norm equation, so consecutive marked coefficients can be tested. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra Polynomial
open scoped Polynomial

theorem cyclic_correlations_eq {j : ℕ} {f g : ℤ[X]} (fd : f.natDegree≤j) (gd : g.natDegree≤j)
    (eq : f*reflect j f=g*reflect j g) :
    let F := foldPoly (j+1) f
    let G := foldPoly (j+1) g
    F*scale (-1) F=G*scale (-1) G := by
  let F := foldPoly (j+1) f
  let G := foldPoly (j+1) g
  let e : Cyc ℤ (j+1) := single (j:ZMod (j+1)) 1
  let ei : Cyc ℤ (j+1) := single (-(j:ZMod (j+1))) 1
  have unit : ei*e=1 := by simp [ei,e,single_mul_single,one_def]
  have same := congrArg (foldPoly (j+1)) eq
  simp only [map_mul,fold_reflect f fd,fold_reflect g gd] at same
  have weighted : e*(F*scale (-1) F)=e*(G*scale (-1) G) := by simpa [e,F,G,mul_left_comm] using same
  have cancel := congrArg (ei*·) weighted
  simpa only [←mul_assoc,unit,one_mul] using cancel

theorem jones_fold_all (m j : ℕ) : foldPoly (j+1) (jonesSumPolynomial (m+1) j)=
    (m:Cyc ℤ (j+1))+ones (j+1) := by
  classical
  ext i
  rw [fold_coeff _ (jonesSumPolynomial_shape (m+1) j).1.le]
  have cast : (m:Cyc ℤ (j+1))=single 0 (m:ℤ) := by
    ext x
    simp [AddMonoidAlgebra.coeff_natCast,Finsupp.single_apply]
  by_cases z : i=0
  · subst i
    simp [jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,cast]
  · have pos : 0 < i.val := Nat.pos_of_ne_zero (fun eq => z (by
      calc i = (i.val : ZMod (j+1)) := (ZMod.natCast_zmod_val i).symm
           _ = 0 := by rw [eq];rfl))
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have less : k<j := by have := ZMod.val_lt i;omega
    simp [jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,hk,less,cast,coeff_one,Ne.symm z]

theorem full_mark_mass {j : ℕ} (g : ℤ[X]) (gd : g.natDegree≤j)
    (gs : g.eval 1=(342:ℤ)+j)
    (gp : g*reflect j g=jonesSumPolynomial 342 j*reflect j (jonesSumPolynomial 342 j)) :
    let H := foldPoly (j+1) g-ones (j+1)
    H*scale (-1) H=341^2 := by
  have corr := cyclic_correlations_eq gd (jonesSumPolynomial_shape 342 j).1.le gp
  dsimp only at corr
  rw [jones_fold_all 341 j] at corr
  apply mass_centered _ 341 _ corr
  rw [fold_sum g gd,gs]
  push_cast
  ring

#print axioms cyclic_correlations_eq
#print axioms jones_fold_all
#print axioms full_mark_mass
end CunninghamChain.CyclicJones
