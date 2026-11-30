import CunninghamJonesOrderingResolvent
import Erdos478ResolventFrobenius

/-! Factor the universal resolvent on every fibre where the input roots are enumerated. -/
namespace CunninghamChain.JonesOrdering
open Finset Polynomial Erdos478.EffectiveResolvent
noncomputable section
variable {n : ℕ} {R : Type*} [CommRing R]

theorem elementary_at_roots (a : Fin n → R) (i : Fin n) :
    atRoots a (MvPolynomial.esymm (Fin n) ℤ[X] (i.val+1)) =
      C (signedCoeff n (∏ j, (X-C (a j))) i) := by
  classical
  let s := univ.val.map a
  have card : s.card=n := by simp [s]
  have eq : (s.map (fun x => X-C x)).prod=∏ j, (X-C (a j)) := by
    simp [s,Finset.prod,Function.comp_def]
  have v := s.prod_X_sub_C_coeff (k:=n-(i.val+1)) (by omega)
  rw [eq,card,show n-(n-(i.val+1))=i.val+1 by omega] at v
  have unit : (-1:R)^(i.val+1)*(-1)^(i.val+1)=1 := by rw [←mul_pow];simp
  rw [signedCoeff,v,←mul_assoc,unit,one_mul]
  rw [show s=univ.val.map a from rfl,Finset.esymm_map_val]
  simp [atRoots,MvPolynomial.esymm]

theorem resolvent_of_roots (a : Fin n → R) (M : ℕ) :
    resolvent n M (∏ j, (X-C (a j))) =
      ∏ σ : Equiv.Perm (Fin n), (X-C (∑ i : Fin n, (M:R)^i.val*a (σ i))) := by
  rw [←atRoots_universal,←express]
  let e : Vars n →+* Vars n := (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ[X] (i.val+1))).toRingHom
  let φ := MvPolynomial.eval₂Hom (Polynomial.mapRingHom (Int.castRingHom R))
    (fun i => C (signedCoeff n (∏ j, (X-C (a j))) i))
  have eq : (atRoots a).comp e=φ := by
    apply MvPolynomial.ringHom_ext
    · intro v
      simp [e,φ,atRoots]
    · intro i
      simpa [e,φ] using elementary_at_roots a i
  exact (RingHom.congr_fun eq (expression n M)).symm

theorem tag_sum {K : Type*} [Field K] (a : Fin n → K) (σ : Equiv.Perm (Fin n)) (M : ℕ) :
    tag a σ (M:K)=∑ i : Fin n, (M:K)^i.val*a (σ i) := by
  simp [tag,Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finsetSum,mul_comm]

theorem resolvent_fibre {F K : Type*} [Field F] [Field K] (h : F →+* K) (f : F[X])
    (a : Fin n → K) (hf : f.map h=∏ i,(X-C (a i))) (M : ℕ) :
    (resolvent n M f).map h=∏ σ : Equiv.Perm (Fin n), (X-C (tag a σ (M:K))) := by
  rw [resolvent_map,hf,resolvent_of_roots]
  simp only [tag_sum]

#print axioms resolvent_of_roots
#print axioms resolvent_fibre
end
end CunninghamChain.JonesOrdering
