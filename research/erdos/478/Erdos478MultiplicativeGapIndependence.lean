import Erdos478SeparatedPowerCancellation

/-! Every choice of roots of square-separated translated gap polynomials
generates a free multiplicative submonoid in characteristic zero. -/
namespace Erdos478.MultiplicativeErasures
open Polynomial IntermediateField LocalSpacing Finset
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem gap_root_ne_zero {r k : ℕ} (large : 6≤k) {x : K}
    (root : aeval x (translatedGap ℚ r k)=0) : x≠0 := by
  have h := endpoint_power_outside large (by decide : 0<1) root (⊥ : IntermediateField ℚ K)
    (by rw [IntermediateField.finrank_bot];omega)
  rintro rfl
  exact h (by simp)

theorem separated_endpoint_powers {s : ℕ} (r k : Fin s → ℕ) (x : Fin s → K)
    (large : ∀ i,6≤k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (x i) (translatedGap ℚ (r i) (k i))=0) :
    Function.Injective (fun a : Fin s → ℕ => ∏ i,(x i)^(a i)) := by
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
    have gap := doubled_prefix k (fun i => by have := large i;omega) sep
    have before (a : Fin (s+1) → ℕ) : (∏ i : Fin s,(x i.castSucc)^(a i.castSucc))∈E :=
      E.prod_mem fun i _ => pow_mem (prev i) (a i.castSucc)
    have nonzero (a : Fin (s+1) → ℕ) : (∏ i : Fin s,(x i.castSucc)^(a i.castSucc))≠0 :=
      prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (gap_root_ne_zero (large _) (roots i.castSucc))
    intro a b eq
    simp only [Fin.prod_univ_castSucc] at eq
    obtain ⟨last,tail⟩ := separated_power_cancel E (gap_root_ne_zero (large l) (roots l))
      (nonzero a) (nonzero b) (before a) (before b)
      (fun m pos => endpoint_power_outside (large l) pos (roots l) E (by dsimp [l];omega)) eq
    have inj := ih (fun i => r i.castSucc) (fun i => k i.castSucc) (fun i => x i.castSucc)
      (fun i => large _) (fun i j h => sep _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun i => roots _)
    have pre : (fun i : Fin s => a i.castSucc)=(fun i => b i.castSucc) := inj tail
    exact funext (Fin.lastCases last (fun i => congrFun pre i))

#print axioms gap_root_ne_zero
#print axioms separated_endpoint_powers
end
end Erdos478.MultiplicativeErasures
