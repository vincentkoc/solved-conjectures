import Erdos478IteratedEndpointSums
import Erdos478ModularProgressionCertificate

/-! An integral obstruction for arbitrary affine relations among factorial
collision endpoints. The last gap exceeds the product of the earlier degrees. -/
namespace Erdos478.AffineEndpointSets
open Polynomial EffectiveResolvent ProgressionErasures LocalSpacing
noncomputable section
variable {I R : Type*} [CommRing R]

def relationValue (P : I → R[X]) (d : I → ℕ) (w : I → R) (L : List I)
    (last : R[X]) (k : ℕ) (c : R) : R :=
  last.resultant ((wordPoly P d w L).comp (C c*X)) k (wordDegree d L)

theorem relationValue_map {S : Type*} [CommRing S] (φ : R →+* S) (P : I → R[X]) (d : I → ℕ)
    (w : I → R) (L : List I) (last : R[X]) (k : ℕ) (c : R) :
    φ (relationValue P d w L last k c)=
      relationValue (fun i => (P i).map φ) d (fun i => φ (w i)) L (last.map φ) k (φ c) := by
  rw [relationValue,relationValue,←resultant_map_map,Polynomial.map_comp,map_word,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]

theorem relationValue_nonzero {K : Type*} [Field K] (P : I → K[X]) (d : I → ℕ) (w : I → K)
    (L : List I) (mon : ∀ i∈L,(P i).IsMonicOfDegree (d i)) (last : K[X]) {k : ℕ}
    (irr : Irreducible last) (degree : last.natDegree=k) (gap : wordDegree d L<k)
    {c : K} (nz : c≠0) : relationValue P d w L last k c≠0 := by
  let Q := wordPoly P d w L
  have deg := word_degree P d w L mon
  have ne : Q.comp (C c*X)≠0 := fun zero => deg.monic.ne_zero
    ((comp_C_mul_X_eq_zero_iff (p:=Q) (mem_nonZeroDivisors_of_ne_zero nz)).mp zero)
  have dq : (Q.comp (C c*X)).natDegree=wordDegree d L := by
    rw [natDegree_comp,natDegree_C_mul_X _ nz,Nat.mul_one];exact deg.natDegree_eq
  have cop := irr.coprime_iff_not_dvd.mpr (show ¬last∣Q.comp (C c*X) from fun dv =>
    (show (Q.comp (C c*X)).natDegree<last.natDegree by omega).not_ge (natDegree_le_of_dvd dv ne))
  change resultant last (Q.comp (C c*X)) k (wordDegree d L)≠0
  simpa only [degree,dq] using resultant_ne_zero last _ cop

theorem relationValue_zero {K : Type*} [Field K] (P : I → K[X]) (d : I → ℕ) (w x : I → K)
    (L : List I) (mon : ∀ i∈L,(P i).IsMonicOfDegree (d i)) (pos : ∀ i∈L,0<d i)
    (roots : ∀ i∈L,(P i).IsRoot (x i)) (last : K[X]) {k : ℕ} (degree : last.natDegree≤k)
    (kp : 0<k) {c z : K} (rz : last.IsRoot z) (linear : (L.map (fun i => w i*x i)).sum=c*z) :
    relationValue P d w L last k c=0 := by
  let Q := wordPoly P d w L
  have dg := word_degree P d w L mon
  have upper : (Q.comp (C c*X)).natDegree≤wordDegree d L := by
    apply natDegree_comp_le.trans
    have one : (C c*X).natDegree≤1 := by simpa using (natDegree_mul_le (p:=C c) (q:=X) : _)
    simpa only [mul_one] using Nat.mul_le_mul dg.natDegree_eq.le one
  obtain ⟨u,v,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant last _ degree upper (Or.inl kp.ne')
  have qr : (Q.comp (C c*X)).eval z=0 := by
    rw [eval_comp,eval_mul,eval_C,eval_X,←linear]
    exact word_root _ _ _ _ _ mon pos roots
  have ev := congrArg (eval z) eq
  simpa [eval_add,eval_mul,rz.eq_zero,qr,relationValue,Q] using ev.symm

#print axioms relationValue_map
#print axioms relationValue_nonzero
#print axioms relationValue_zero
end
end Erdos478.AffineEndpointSets
