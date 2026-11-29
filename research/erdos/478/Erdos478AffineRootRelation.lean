import Erdos478RootWordPolynomial
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! Integral elimination for three roots in one short modular arithmetic progression. -/
namespace Erdos478.ProgressionErasures
open Polynomial Finset EffectiveResolvent
noncomputable section

/-- A monic candidate for the values a*x+b*y at roots of f and g. -/
def pairPoly {R : Type*} [CommRing R] (f g : R[X]) (d e : ℕ) (a b : R) : R[X] :=
  weightedSum (g.scaleRoots b) f a e d

/-- Its vanishing detects a*x+b*y=(a+b)*z at three modular roots. -/
def relation {R : Type*} [CommRing R] (f g h : R[X]) (d e k : ℕ) (a b : R) : R :=
  h.resultant ((pairPoly f g d e a b).comp (C (a+b)*X)) k (e*d)

theorem pair_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (f g : R[X]) (hg : g.Monic) (d e : ℕ) (a b : R) :
    (pairPoly f g d e a b).map φ=pairPoly (f.map φ) (g.map φ) d e (φ a) (φ b) := by
  rw [pairPoly,map_weightedSum,map_scaleRoots _ _ _ (by simp [hg.leadingCoeff]),pairPoly]

theorem relation_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (f g h : R[X]) (hg : g.Monic) (d e k : ℕ) (a b : R) :
    φ (relation f g h d e k a b)=relation (f.map φ) (g.map φ) (h.map φ) d e k (φ a) (φ b) := by
  rw [relation,relation,←resultant_map_map,Polynomial.map_comp,pair_map _ _ _ hg]
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,map_add]

private theorem vanishing {K : Type*} [Field K] {f g : K[X]} {d e : ℕ}
    (hf : f.natDegree≤d) (hg : g.natDegree≤e) (hd : 0<d) {x : K}
    (rx : f.IsRoot x) (sx : g.IsRoot x) : f.resultant g d e=0 := by
  obtain ⟨u,v,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl hd.ne')
  have ev := congrArg (eval x) h
  simpa [eval_add,eval_mul,rx.eq_zero,sx.eq_zero] using ev.symm

theorem pair_root {K : Type*} [Field K] {f g : K[X]} {d e : ℕ}
    (hf : f.natDegree≤d) (hg : g.natDegree≤e) (hd : 0<d) (a b : K)
    {x y : K} (rx : f.IsRoot x) (ry : g.IsRoot y) :
    (pairPoly f g d e a b).IsRoot (a*x+b*y) := by
  let z := a*x+b*y
  let φ := evalRingHom z
  change φ (weightedSum (g.scaleRoots b) f a e d)=0
  rw [weightedSum,←resultant_map_map,Polynomial.map_comp]
  have lift (P : K[X]) : (P.map C).map φ=P := by
    rw [Polynomial.map_map,show φ.comp C=RingHom.id K by ext; simp [φ],Polynomial.map_id]
  rw [lift,lift]
  have sub : (C X-C (C a)*X : K[X][X]).map φ=C z-C a*X := by simp [φ]
  rw [sub]
  refine vanishing hf ?_ hd rx ?_
  · apply natDegree_comp_le.trans
    have small : (C z-C a*X).natDegree≤1 := (natDegree_sub_le ..).trans (max_le (by simp)
      (by simpa using (natDegree_mul_le (p:=C a) (q:=X) : _)))
    simpa only [natDegree_scaleRoots,mul_one] using Nat.mul_le_mul
      ((natDegree_scaleRoots g b).le.trans hg) small
  · rw [IsRoot.def,eval_comp,eval_sub,eval_C,eval_mul,eval_C,eval_X,show z-a*x=b*y by dsimp [z];ring]
    rw [scaleRoots_eval_mul]
    simp [ry.eq_zero]

theorem relation_of_roots {K : Type*} [Field K] (f g h : K[X]) {d e k : ℕ}
    (hf : f.natDegree≤d) (hg : g.natDegree≤e) (hh : h.natDegree≤k) (hd : 0<d) (hk : 0<k)
    (a b : K) (pair : (pairPoly f g d e a b).natDegree≤e*d) {x y z : K}
    (rx : f.IsRoot x) (ry : g.IsRoot y) (rz : h.IsRoot z) (affine : a*x+b*y=(a+b)*z) :
    relation f g h d e k a b=0 := by
  apply vanishing hh _ hk rz
  · rw [IsRoot.def,eval_comp,eval_mul,eval_C,eval_X,←affine]
    exact pair_root hf hg hd a b rx ry
  · apply natDegree_comp_le.trans
    have upper : (C (a+b)*X).natDegree≤1 := by simpa using (natDegree_mul_le (p:=C (a+b)) (q:=X) : _)
    simpa only [mul_one] using Nat.mul_le_mul pair upper

#print axioms relation_of_roots
#print axioms pair_map
#print axioms relation_map
#print axioms pair_root
end
end Erdos478.ProgressionErasures
