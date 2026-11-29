import Green51AddressInputs

/-! # A high-weight data direction inside every large linear subspace -/

open scoped Pointwise

open Finset Green50Downsets Green50Sharp Green51TopLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51AddressPopularity

theorem high_direction {m : ℕ} {Y : Type*} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (H : Submodule F (Cube m × Y)) {b : ℕ} (high : m+finrank F Y ≤ finrank F H+b) :
    ∃ v : Cube m, (v,0) ∈ H ∧ (zeros v).card ≤ b := by
  let f := H.mkQ.comp (LinearMap.inl F (Cube m) Y)
  let K := f.ker
  have dim := f.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le f.range
  have total := H.finrank_quotient_add_finrank
  rw [finrank_prod,finrank_fin_fun] at total
  have ineq : m ≤ finrank F K+b := by
    change _+finrank F K = _ at dim
    rw [finrank_fin_fun] at dim
    omega
  obtain ⟨v,hv,w⟩ := max_weight K 0
  have kv : v ∈ K := by simpa using hv
  have inside : (v,0) ∈ H := by
    have z := LinearMap.mem_ker.mp kv
    simpa [f,K] using z
  refine ⟨v,inside,?_⟩
  rw [supp_eq_compl,card_compl,Fintype.card_fin] at w
  change finrank F K ≤ m-(zeros v).card at w
  have zle : (zeros v).card ≤ m := by simpa using card_le_univ (zeros v)
  omega

theorem balanced_pairs {m : ℕ} {Y : Type*} [Fintype Y] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F Y] (g : Y → Fin m) (h : ℕ)
    (balance : ∀ s : Finset (Fin m), (univ.filter (fun y => g y ∈ s)).card = s.card*h)
    (H : Submodule F (Cube m × Y)) {b : ℕ} (high : m+finrank F Y ≤ finrank F H+b) :
    ∃ w ∈ H, 2*(readPairs g w).card ≤ b*h*2^m := by
  obtain ⟨v,hv,z⟩ := high_direction H high
  refine ⟨(v,0),hv,?_⟩
  rw [pairs]
  have lookup : (univ.filter fun y : Y => v (g y)=0) = univ.filter fun y => g y ∈ zeros v := by
    ext y; simp [zeros]
  rw [lookup,balance]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right h z)

end Green51AddressPopularity

#print axioms Green51AddressPopularity.high_direction
#print axioms Green51AddressPopularity.balanced_pairs
