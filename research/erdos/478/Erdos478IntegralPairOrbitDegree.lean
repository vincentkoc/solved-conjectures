import Erdos478ReflectedWordDegree
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A bound on the genuine integral minimal polynomial of a linear combination of paired roots. -/
namespace Erdos478.ReflectedOrbit
open Finset Polynomial Equiv
noncomputable section

private theorem label_closed {K : Type*} [Field K] [CharZero K] {J : Type*} [Fintype J]
    (f : ℤ[X]) (a : J → K) (spl : f.map (Int.castRingHom K)=∏ j,(X-C (a j)))
    (g : K →+* K) (x : J) : ∃ y,a y=g (a x) := by
  classical
  have h : (f.map (Int.castRingHom K)).IsRoot (a x) := by
    rw [spl]
    change eval (a x) _=0
    rw [eval_prod]
    exact Finset.prod_eq_zero (mem_univ x) (by simp)
  have h' := h.map (f:=g)
  rw [Polynomial.map_map,RingHom.ext_int (g.comp (Int.castRingHom K)) (Int.castRingHom K),spl] at h'
  have prod : ∏ j, (g (a x)-a j)=0 := by simpa [IsRoot,eval_prod] using h'
  obtain ⟨y,_,hy⟩ := Finset.prod_eq_zero_iff.mp prod
  exact ⟨y,(sub_eq_zero.mp hy).symm⟩

theorem integral_pair_degree {I : Type*} [Fintype I] (r : I → ℕ)
    (a : (i : I) → (Fin (r i) × Bool) ↪ ℂ) (c : I → ℤ)
    (pair : ∀ i j,a i (j,true)=(c i:ℂ)-a i (j,false))
    (f : I → ℤ[X]) (mon : ∀ i,(f i).Monic)
    (spl : ∀ i,(f i).map (Int.castRingHom ℂ)=∏ j,(X-C (a i j)))
    (w : (i : I) → Fin (r i) → ℤ) :
    (minpoly ℤ (∑ i,∑ j,(w i j:ℂ)*a i (j,false))).natDegree ≤ ∏ i,2^(r i)*(r i).factorial := by
  classical
  let L := algebraicClosure ℚ ℂ
  let : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
  let : Normal ℚ L := { algebraicClosure.isAlgebraic ℚ ℂ with splits' := fun _ => IsAlgClosed.splits _ }
  let incl : L →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val
  have hi (i) (j) : IsIntegral ℤ (a i j) := by
    refine ⟨f i,mon i,?_⟩
    change (f i).eval₂ (Int.castRingHom ℂ) (a i j)=0
    rw [←eval_map,spl,eval_prod]
    exact Finset.prod_eq_zero (mem_univ j) (by simp)
  let b (i : I) : (Fin (r i) × Bool) ↪ L :=
    ⟨fun j => ⟨a i j,mem_algebraicClosure_iff'.mpr ((hi i j).tower_top (A:=ℚ))⟩,
      fun _ _ h => (a i).injective (congrArg Subtype.val h)⟩
  have su (i) : (f i).map (Int.castRingHom L)=∏ j,(X-C (b i j)) := by
    apply Polynomial.map_injective incl.toRingHom incl.injective
    simpa only [Polynomial.map_map,RingHom.ext_int (incl.toRingHom.comp _) (Int.castRingHom ℂ),Polynomial.map_prod,
      Polynomial.map_sub,map_X,map_C,show ∀ j,incl.toRingHom (b i j)=a i j from fun _ => rfl] using spl i
  have pb (i) (x) : b i (reflect x)=algebraMap ℚ L ((c i:ℤ):ℚ)-b i x := by
    apply incl.injective
    change incl (b i (reflect x))=incl (algebraMap ℚ L (c i:ℚ)-b i x)
    rw [map_sub,incl.commutes]
    simpa only [map_intCast,show ∀ j,incl (b i j)=a i j from fun _ => rfl] using pair_from_halves (a i) (c i) (pair i) x
  let z : L := ∑ i,∑ j,algebraMap ℚ L (w i j:ℚ)*b i (j,false)
  have hz : incl z=∑ i,∑ j,(w i j:ℂ)*a i (j,false) := by
    simp only [z,map_sum,map_mul,map_intCast,show ∀ i j,incl (b i j)=a i j from fun _ _ => rfl]
  have integ : IsIntegral ℤ (incl z) := by
    rw [hz]
    exact IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => (isIntegral_algebraMap (x:=w i j)).mul (hi i _)
  have bound := degree_of_reflected_sum r b (fun i => (c i:ℚ)) pb
    (fun g i x => label_closed (f i) (b i) (su i) g.toRingHom x) (fun i j => (w i j:ℚ))
  rw [←hz,←(minpoly.monic integ).natDegree_map (algebraMap ℤ ℚ),
    ←minpoly.isIntegrallyClosed_eq_field_fractions' ℚ integ,minpoly.algHom_eq incl incl.injective]
  exact bound

#print axioms integral_pair_degree
end
end Erdos478.ReflectedOrbit