import Erdos478IndependentPolynomialImages

/-! A rational linear combination of separated polynomial images is rational only when every coefficient vanishes. -/
namespace Erdos478.PolynomialErasures
open Polynomial IntermediateField LocalSpacing Finset MultiplicativeErasures
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem separated_polynomial_affine {s : ℕ} (r k : Fin s → ℕ) (x : Fin s → K)
    (P : Fin s → ℚ[X]) (d : ℕ) (degrees : ∀ i,0<(P i).natDegree ∧ (P i).natDegree≤d)
    (large : ∀ i,6≤k i ∧ 2*d<k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (x i) (translatedGap ℚ (r i) (k i))=0) (a : Fin s → ℚ) (y : ℚ)
    (eq : ∑ i,algebraMap ℚ K (a i)*aeval (x i) (P i)=algebraMap ℚ K y) : a=0 ∧ y=0 := by
  classical
  induction s with
  | zero =>
    exact ⟨Subsingleton.elim _ _,(algebraMap ℚ K).injective (by simpa using eq.symm)⟩
  | succ s ih =>
    let E : IntermediateField ℚ K := ⨆ i∈(univ : Finset (Fin s)),ℚ⟮x i.castSucc⟯
    let l := Fin.last s
    have prev (i : Fin s) : x i.castSucc ∈ E :=
      (le_iSup₂ (f:=fun (i : Fin s) (_ : i∈(univ : Finset (Fin s))) => ℚ⟮x i.castSucc⟯)
        i (mem_univ _)) (mem_adjoin_simple_self ℚ (x i.castSucc))
    have rank : Module.finrank ℚ E≤∏ i : Fin s,k i.castSucc :=
      joined_endpoint_degree univ (fun i : Fin s => x i.castSucc) (fun i => r i.castSucc)
        (fun i => k i.castSucc) (fun i _ => by have := (large i.castSucc).1;omega) (fun i _ => roots _)
    have gap := scaled_prefix (2*d) k (fun i => (large i).2) sep
    have out := polynomial_power_outside (large l).1 (by decide : 0<1) _ (degrees l).1 (roots l) E
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (degrees l).2) rank).trans_lt gap)
    rw [pow_one] at out
    let tail := ∑ i : Fin s,algebraMap ℚ K (a i.castSucc)*aeval (x i.castSucc) (P i.castSucc)
    have inside : tail∈E := E.sum_mem (fun i _ => E.mul_mem (E.algebraMap_mem _) (polynomial_aeval_mem E _ (prev i)))
    rw [Fin.sum_univ_castSucc] at eq
    change tail+algebraMap ℚ K (a l)*aeval (x l) (P l)=algebraMap ℚ K y at eq
    have last : a l=0 := by
      by_contra ne
      have nz : algebraMap ℚ K (a l)≠0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr ne
      have val : aeval (x l) (P l)=(algebraMap ℚ K y-tail)/algebraMap ℚ K (a l) := by
        apply (eq_div_iff nz).mpr
        linear_combination eq
      exact out (val ▸ E.div_mem (E.sub_mem (E.algebraMap_mem _) inside) (E.algebraMap_mem _))
    rw [last,map_zero,zero_mul,add_zero] at eq
    obtain ⟨pre,zero⟩ := ih (fun i => r i.castSucc) (fun i => k i.castSucc) (fun i => x i.castSucc)
      (fun i => P i.castSucc) (fun i => degrees _) (fun i => large _)
      (fun i j h => sep _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun i => roots _)
      (fun i => a i.castSucc) eq
    exact ⟨funext (Fin.lastCases last (fun i => congrFun pre i)),zero⟩

#print axioms separated_polynomial_affine
end
end Erdos478.PolynomialErasures
