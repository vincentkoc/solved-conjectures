import Mathlib

/-! The mixed resultant controls changes in a monic factorization. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

theorem mixed_constant {R : Type*} [CommRing R] [Nontrivial R] {A B U V : R[X]}
    (a : A.Monic) (b : B.Monic) (u : U.Monic) (v : V.Monic)
    (du : U.natDegree=A.natDegree) (dv : B.natDegree=V.natDegree)
    (same : A*B=U*V) : A.resultant V * (A.coeff 0-U.coeff 0)=0 := by
  have diff {F G : R[X]} (f : F.Monic) (g : G.Monic) (eq : F.natDegree=G.natDegree) :
      (F-G).degree < (F.natDegree : WithBot ℕ) := by
    rw [← degree_eq_natDegree f.ne_zero]
    apply degree_sub_lt_left _ f.ne_zero (f.trans g.symm)
    rw [degree_eq_natDegree f.ne_zero,degree_eq_natDegree g.ne_zero,eq]
  let p : R[X]_A.natDegree := ⟨A-U, mem_degreeLT.mpr (diff a u du.symm)⟩
  let q : R[X]_V.natDegree := ⟨B-V, mem_degreeLT.mpr (by rw [← dv];exact diff b v dv)⟩
  have vanish : (A.sylvesterMap V le_rfl le_rfl) (p,q)=0 := by
    apply Subtype.ext
    change A*(B-V)+V*(A-U)=0
    linear_combination same
  have adj := LinearMap.congr_fun (adjSylvester_comp_sylveserMap A V le_rfl le_rfl) (p,q)
  rw [LinearMap.comp_apply,vanish,map_zero] at adj
  have first := congrArg (fun x : R[X]_A.natDegree × R[X]_V.natDegree => x.1.val.coeff 0) adj.symm
  simpa [p,Polynomial.coeff_smul] using first

theorem factor_resultant_dvd {A B : ℤ[X]} (a : A.Monic) (b : B.Monic)
    (ap : 0<A.natDegree) (bp : 0<B.natDegree) :
    A.resultant B ∣ (A*B).resultant (A*B).derivative := by
  have dn : (A*B).natDegree=A.natDegree+B.natDegree := natDegree_mul a.ne_zero b.ne_zero
  have der := natDegree_derivative (A*B)
  have size : A.derivative.natDegree+B.natDegree=(A*B).derivative.natDegree := by
    rw [natDegree_derivative,der,dn];omega
  rw [dn,resultant_mul_left _ _ _ _ le_rfl]
  apply dvd_mul_of_dvd_left
  have step := resultant_add_mul_right A (A.derivative*B) B.derivative A.natDegree
    (A*B).derivative.natDegree (by rw [natDegree_derivative B,der,dn];omega) le_rfl
  rw [← derivative_mul] at step
  rw [step,← size,resultant_mul_right _ _ _ _ le_rfl]
  exact dvd_mul_left _ _

#print axioms mixed_constant
#print axioms factor_resultant_dvd
end CunninghamChain.JonesFactorCounting
