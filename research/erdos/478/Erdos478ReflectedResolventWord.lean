import Erdos478IntegralPairOrbitDegree
import Erdos478RootWordPolynomial

/-! The sharper degree applies to every integer separator in the factorial-gap resolvent. -/
namespace Erdos478.ReflectedOrbit
open Finset Polynomial Equiv EffectiveResolvent
noncomputable section

theorem separator_pair_degree {I : Type*} [Fintype I] (r : I → ℕ) {N : ℕ}
    (E : Fin N ≃ Σ i,Fin (r i)) (f : I → ℤ[X])
    (a : (i : I) → Fin (2*r i) ↪ ℂ) (mon : ∀ i,(f i).Monic)
    (spl : ∀ i,(f i).map (Int.castRingHom ℂ)=∏ j,(X-C (a i j)))
    (v : (i : I) → Fin (r i) × Bool ≃ Fin (2*r i)) (c : I → ℤ)
    (pair : ∀ i j,a i (v i (j,true))=(c i:ℂ)-a i (v i (j,false))) (M : ℕ) :
    (minpoly ℤ (wordValue (M:ℂ) (fun l => a (E l).1 (v (E l).1 ((E l).2,false))))).natDegree ≤
      ∏ i,2^(r i)*(r i).factorial := by
  classical
  let b (i : I) := (v i).toEmbedding.trans (a i)
  let w (i : I) (j : Fin (r i)) := (M:ℤ)^(E.symm ⟨i,j⟩).val
  have fact' (i : I) : (f i).map (Int.castRingHom ℂ)=∏ j,(X-C (b i j)) := by
    rw [spl]
    exact (Fintype.prod_equiv (v i) _ _ (fun _ => rfl)).symm
  have deg := integral_pair_degree r b c pair f mon fact' w
  have rel :
      wordValue (M:ℂ) (fun l => a (E l).1 (v (E l).1 ((E l).2,false))) =
      ∑ i,∑ j,(w i j:ℂ)*b i (j,false) := by
    dsimp only [wordValue]
    let G (z : Σ i,Fin (r i)) := (w z.1 z.2:ℂ)*b z.1 (z.2,false)
    calc
      _ = ∑ z,G z := by
        apply Fintype.sum_equiv E
        intro l
        simp [G,w,b]
      _ = _ := Fintype.sum_sigma _
  rwa [rel]

#print axioms separator_pair_degree
end
end Erdos478.ReflectedOrbit