import CunninghamJonesCyclicCorrelation

/-! Folding a polynomial of degree below the cyclic period retains all its coefficients. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra Polynomial
open scoped Polynomial

noncomputable def foldPoly (N : ℕ) : ℤ[X] →+* Cyc ℤ N :=
  eval₂RingHom singleZeroRingHom (single 1 1)

theorem fold_coeff {j : ℕ} (f : ℤ[X]) (small : f.natDegree≤j) (i : ZMod (j+1)) :
    (foldPoly (j+1) f).coeff i=f.coeff i.val := by
  classical
  change (eval₂ singleZeroRingHom (single 1 1 : Cyc ℤ (j+1)) f).coeff i=_
  rw [eval₂_eq_sum_range' _ (by omega : f.natDegree<j+1)]
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,single_pow,one_pow,
    nsmul_eq_mul,mul_one]
  have term (n : ℕ) :
      (singleZeroRingHom (f.coeff n) * single (n : ZMod (j+1)) (1:ℤ)).coeff i =
        if (n : ZMod (j+1))=i then f.coeff n else 0 := by
    change (single 0 (f.coeff n)*single (n:ZMod (j+1)) 1).coeff i=_
    simp [single_mul_single,Finsupp.single_apply]
  simp_rw [term]
  rw [Finset.sum_eq_single i.val]
  · simp
  · intro n hn ne
    have h : (n:ZMod (j+1))≠i := fun eq => ne (by
      simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)] using congrArg ZMod.val eq)
    simp [h]
  · intro bad
    exact False.elim (bad (Finset.mem_range.mpr (ZMod.val_lt i)))

theorem fold_sum {j : ℕ} (f : ℤ[X]) (small : f.natDegree≤j) :
    ∑ i : ZMod (j+1), (foldPoly (j+1) f).coeff i=f.eval 1 := by
  simp_rw [fold_coeff f small]
  rw [eval_eq_sum_range' (by omega : f.natDegree<j+1)]
  change (∑ i : Fin (j+1), f.coeff i.val)=_
  rw [Fin.sum_univ_eq_sum_range]
  simp

theorem fold_reflect {j : ℕ} (f : ℤ[X]) (small : f.natDegree≤j) :
    foldPoly (j+1) (reflect j f)=single (j:ZMod (j+1)) 1*scale (-1) (foldPoly (j+1) f) := by
  classical
  have bound : (reflect j f).natDegree≤j := natDegree_reflect_le.trans (max_le le_rfl small)
  ext i
  have iv := ZMod.val_lt i
  have jv : (j : ZMod (j+1)).val=j := ZMod.val_natCast_of_lt (by omega)
  rw [fold_coeff _ bound,coeff_reflect,revAt_le (by omega),coeff_single_mul_apply,
    one_mul,adj_coeff,fold_coeff f small]
  congr 1
  rw [show -( -(j : ZMod (j+1))+i)=(j : ZMod (j+1))-i by ring,
    ZMod.val_sub (by omega),jv]

#print axioms fold_coeff
#print axioms fold_reflect
end CunninghamChain.CyclicJones
