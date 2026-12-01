import CunninghamJonesCyclicCentering
import CunninghamJonesReflectedFactors
import CunninghamJonesConsecutiveConstants

/-! A reducible Jones polynomial in the surviving fourth-parameter class yields
an integral circulant sequence with two prescribed adjacent entries. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra Polynomial
open scoped Polynomial

private theorem fold_jones (j : ℕ) : foldPoly (j+1) (jonesSumPolynomial 342 j)=341+ones (j+1) := by
  classical
  ext i
  rw [fold_coeff _ (jonesSumPolynomial_shape 342 j).1.le]
  have h := ZMod.val_lt i
  by_cases z : i=0
  · subst i
    simp [jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,
      show (341:Cyc ℤ (j+1))=single 0 341 from rfl]
  · have pos : 0 < i.val := Nat.pos_of_ne_zero (fun eq => z (by
      calc i = (i.val : ZMod (j+1)) := (ZMod.natCast_zmod_val i).symm
           _ = 0 := by rw [eq]; rfl))
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have less : k<j := by omega
    simp [jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,hk,less,
      show (341:Cyc ℤ (j+1))=single 0 341 from rfl,Ne.symm z]

theorem fourth_split {j : ℕ} (hj : 0<j) (cls : 30∣j+1)
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ A*B=jonesSumPolynomial 342 j ∧ A.coeff 0=18 ∧ B.coeff 0=19 := by
  have gcd : j.Coprime (342:ℕ).totient := by
    change j.Coprime 108
    rw [show 108=2^2*3^3 by decide, Nat.coprime_mul_iff_right]
    have c₂ : j.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    have c₃ : j.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    exact ⟨c₂.pow_right _,c₃.pow_right _⟩
  obtain ⟨u,hu,eq,_,_,A,B,ha,ab,a₀,b₀⟩ :=
    JonesRoughDegrees.consecutive_split_of_reducible (by decide : 3≤342) hj gcd red
  have ue : u=18 := by
    rcases lt_trichotomy u 18 with lo|same|hi
    · nlinarith [Nat.mul_le_mul (by omega : u≤17) (by omega : u+1≤18)]
    · exact same
    · nlinarith [Nat.mul_le_mul (by omega : 19≤u) (by omega : 20≤u+1)]
  subst u
  have hb := ha.of_mul_monic_left (ab ▸ (jonesSumPolynomial_shape 342 j).2 hj)
  exact ⟨A,B,ha,hb,ab,a₀,b₀⟩

theorem fourth_witness {j : ℕ} (hj : 0<j) (cls : 30∣j+1)
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    ∃ h : Cyc ℤ (j+1), h.coeff 0=17 ∧ h.coeff (-1)=18 ∧ h*scale (-1) h=341^2 := by
  obtain ⟨A,B,ha,hb,ab,a₀,b₀⟩ := fourth_split hj cls red
  obtain ⟨g,gd,gl,gr,gs,gp⟩ := JonesReflection.reflected_witness ha hb ab
  let G := foldPoly (j+1) g
  refine ⟨G-ones (j+1),?_,?_,?_⟩
  · simp [G,fold_coeff g gd,gl,a₀]
  · simp [G,fold_coeff g gd,ZMod.val_neg_one,gr,b₀]
  have hfold := congrArg (foldPoly (j+1)) gp
  simp only [map_mul,fold_reflect g gd,fold_reflect _ (jonesSumPolynomial_shape 342 j).1.le,
    fold_jones] at hfold
  let e : Cyc ℤ (j+1) := single (j:ZMod (j+1)) 1
  let ei : Cyc ℤ (j+1) := single (-(j:ZMod (j+1))) 1
  have einv : ei*e=1 := by simp [ei,e,single_mul_single,one_def]
  have hh : e*(G*scale (-1) G)=e*((341+ones (j+1))*scale (-1) (341+ones (j+1))) := by
    simpa [e,G,mul_left_comm] using hfold
  have cc := congrArg (ei*·) hh
  rw [←mul_assoc,einv,one_mul,←mul_assoc,einv,one_mul] at cc
  apply mass_centered G 341 _ cc
  rw [show G=foldPoly (j+1) g from rfl,fold_sum g gd,gs]
  push_cast
  ring

#print axioms fourth_witness
end CunninghamChain.CyclicJones
