import Erdos478PolynomialEndpointSubfields

/-! Coordinatewise polynomial images of sufficiently separated endpoints have independent powers. -/
namespace Erdos478.PolynomialErasures
open Polynomial IntermediateField LocalSpacing Finset MultiplicativeErasures
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem separated_polynomial_images {s : ℕ} (r k : Fin s → ℕ) (x : Fin s → K)
    (P : Fin s → ℚ[X]) (d : ℕ) (degrees : ∀ i,0<(P i).natDegree ∧ (P i).natDegree≤d)
    (large : ∀ i,6≤k i ∧ 2*d<k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (x i) (translatedGap ℚ (r i) (k i))=0) :
    Function.Injective (fun a : Fin s → ℕ => ∏ i,(aeval (x i) (P i))^(a i)) := by
  classical
  induction s with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ s ih =>
    let E : IntermediateField ℚ K := ⨆ i∈(univ : Finset (Fin s)),ℚ⟮x i.castSucc⟯
    let l := Fin.last s
    have prev (i : Fin s) : x i.castSucc ∈ E :=
      (le_iSup₂ (f:=fun (i : Fin s) (_ : i∈(univ : Finset (Fin s))) => ℚ⟮x i.castSucc⟯)
        i (mem_univ _)) (mem_adjoin_simple_self ℚ (x i.castSucc))
    have rank : Module.finrank ℚ E≤∏ i : Fin s,k i.castSucc :=
      joined_endpoint_degree univ (fun i : Fin s => x i.castSucc) (fun i => r i.castSucc)
        (fun i => k i.castSucc) (fun i _ => by have := large i.castSucc; omega) (fun i _ => roots _)
    have gap := scaled_prefix (2*d) k (fun i => (large i).2) sep
    have before (a : Fin (s+1) → ℕ) : (∏ i : Fin s,(aeval (x i.castSucc) (P i.castSucc))^(a i.castSucc))∈E :=
      E.prod_mem fun i _ => pow_mem (polynomial_aeval_mem E _ (prev i)) (a i.castSucc)
    have nonzero (a : Fin (s+1) → ℕ) : (∏ i : Fin s,(aeval (x i.castSucc) (P i.castSucc))^(a i.castSucc))≠0 :=
      prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (image_nonzero (large _).1 _ (degrees _).1 (by have := (large i.castSucc).2;have := (degrees i.castSucc).2;omega) (roots i.castSucc))
    intro a b eq
    simp only [Fin.prod_univ_castSucc] at eq
    obtain ⟨last,tail⟩ := separated_power_cancel E (image_nonzero (large l).1 _ (degrees l).1 (by have := (large l).2;have := (degrees l).2;omega) (roots l))
      (nonzero a) (nonzero b) (before a) (before b)
      (fun m pos => polynomial_power_outside (large l).1 pos _ (degrees l).1 (roots l) E ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (degrees l).2) rank).trans_lt gap)) eq
    have inj := ih (fun i => r i.castSucc) (fun i => k i.castSucc) (fun i => x i.castSucc)
      (fun i => P i.castSucc) (fun i => degrees _) (fun i => large _) (fun i j h => sep _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun i => roots _)
    have pre : (fun i : Fin s => a i.castSucc)=(fun i => b i.castSucc) := inj tail
    exact funext (Fin.lastCases last (fun i => congrFun pre i))

#print axioms separated_polynomial_images
end
end Erdos478.PolynomialErasures
